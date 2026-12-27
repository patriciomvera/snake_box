import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 113260301500446) (lf 155659) (lf 155659)) (lf 12416524425) (lf 114363102478478) (lf 139104933028053)) (node (node (lf 96217938927759) (lf 128655343566906) (lf 96217938927759) (lf 96217938927759)) (lf 92487031319405306755432466) (lf 12617996333166656897094) (lf 3227941)) (node (lf 118208171532435) (lf 11584825526706189451290) (lf 106994141370980030466244642) (lf 3391835)) (node (lf 18144022470673) (lf 98530627489893313900199942) (lf 110016382146554406048989228) (lf 3383707))) (node (node (node (lf 4765048839) (lf 13825064995) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 101553901283135817486237712) (lf 136905574121656)) (node (node (lf 7674566190327676371080) (lf 119860592590926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852236853) (lf 66526426882121) (lf 3359031)) (node (lf 828750302635262088) (lf 8389107771) (lf 128108608413863) (lf 3408231)) (node (lf 88521357631641) (lf 50033081294923) (lf 62129722695761) (lf 119856431841296))) (node (node (node (lf 5033287691) (lf 16912769148) (lf 5033287691) (lf 5033287691)) (lf 8707709976289488486540) (lf 102157552558725185994768402) (lf 3162371)) (node (node (lf 14161207443) (lf 126458467762266) (lf 14161207443) (lf 14161207443)) (lf 1396146124410372118) (lf 16980336853) (lf 3506497)) (node (lf 85232590957988797898440714) (lf 851282596235411612) (lf 136905372803303) (lf 3342701)) (node (lf 1417379) (lf 120410416439435) (lf 1085497268139327664) (lf 117657945423896))) (node (node (node (lf 112710479126669) (lf 113261912113206) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 1744981) (lf 3244303)) (node (node (lf 47832447000599) (lf 131957099724906) (lf 47832447000599) (lf 47832447000599)) (lf 8120639529) (lf 6376087639) (lf 3342667)) (node (lf 10537312397) (lf 581699) (lf 129207851638955) (lf 3252619)) (node (lf 6715398561535624495238) (lf 1679501) (lf 68727597867123) (lf 113260167282716)))) (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 5436465229) (lf 1135041812513849524)) (node (node (lf 113810124955787) (lf 138550948364346) (lf 113810124955787) (lf 113810124955787)) (lf 133603213631667) (lf 118211661586583) (lf 3162407)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 133056612294818) (lf 3539291)) (node (lf 2214846489) (lf 118211393151111) (lf 132507057873101) (lf 3506559))) (node (node (node (lf 13355835527) (lf 14631067738) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 7674638256168252833928) (lf 131955220676686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685090997) (lf 5973286937) (lf 3506487)) (node (lf 50029859676187) (lf 4094074909) (lf 127558852591782) (lf 3539303)) (node (lf 88521290514576) (lf 50033081278475) (lf 1657386792527921232) (lf 131951059927056))) (node (node (node (lf 13624254603) (lf 13825851470) (lf 13624254603) (lf 13624254603)) (lf 11745452199) (lf 133605092925651) (lf 3260675)) (node (node (lf 7748434236364146507923) (lf 136354072559706) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639127) (lf 16980336797) (lf 3195205)) (node (lf 120407060603027) (lf 1532063) (lf 131957033582760) (lf 3457393)) (node (lf 1482925) (lf 1053962173263995018) (lf 63228563054643) (lf 128653061865496))) (node (node (node (lf 17043571204103) (lf 126456051843126) (lf 17043571204103) (lf 17043571204103)) (lf 132503030800529) (lf 5973385237) (lf 3244315)) (node (node (lf 30238650327047) (lf 133057014022256) (lf 30238650327047) (lf 30238650327047)) (lf 136901614297257) (lf 6376054815) (lf 3260753)) (node (lf 17044242358287) (lf 630857) (lf 129758144315562) (lf 3449251)) (node (lf 1384489) (lf 44535523139599) (lf 68727329415221) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 136350046027806) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 7583965263) (lf 66528305946681)) (node (node (lf 113811198828687) (lf 827459) (lf 113811198828687) (lf 113811198828687)) (lf 8929061900174174208146) (lf 118211594469526) (lf 3244331)) (node (lf 31338296188951) (lf 12550824091) (lf 958565) (lf 3440993)) (node (lf 2214830105) (lf 126457663250566) (lf 130307900154029) (lf 86871082516496))) (node (node (node (lf 84122371432583) (lf 15704809578) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 1728595) (lf 1711436585663037500)) (node (node (lf 3422740499) (lf 119861129461846) (lf 3422740499) (lf 3422740499)) (lf 16443154581) (lf 50033349713947) (lf 3506491)) (node (lf 50029859659795) (lf 95509714816837451367415836) (lf 62129454243913) (lf 3342697)) (node (lf 417827) (lf 99740291179273090748661770) (lf 132507057856721) (lf 85772107743256))) (node (node (node (lf 11476885643) (lf 15436464230) (lf 11476885643) (lf 11476885643)) (lf 3288702993) (lf 133605361377491) (lf 3350935)) (node (node (lf 99516339658901) (lf 16107044965) (lf 99516339658901) (lf 99516339658901)) (lf 3825655861) (lf 119860996178076) (lf 3342661)) (node (lf 120409073868947) (lf 102266796621982) (lf 59930565173323) (lf 3391859)) (node (lf 56628540137479) (lf 7315529805) (lf 1666395090623021106) (lf 138548666662936))) (node (node (node (lf 43432789794823) (lf 136351656640566) (lf 43432789794823) (lf 43432789794823)) (lf 63225610018867) (lf 2007253) (lf 3490077)) (node (node (lf 84023517546404981246148614) (lf 138554706460786) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 833265998702641304) (lf 193520355442720) (lf 3359063)) (node (lf 10551960965571011592206) (lf 1736908) (lf 68727060930667) (lf 3375485)) (node (lf 3825606697) (lf 12322848423588720623630) (lf 112434676543674628493180980) (lf 136349911810076)))) (node (node (node (node (lf 2617368583) (lf 12214255651) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 5436448785) (lf 1693419988130136120)) (node (node (lf 82209907429036952849072140) (lf 16241279043) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852171315) (lf 66526426882133) (lf 3162419)) (node (lf 6789122479188201341064) (lf 1548349) (lf 1612345848116068390) (lf 3162467)) (node (lf 270365) (lf 5973352521) (lf 1080994218401956012) (lf 100065222246416))) (node (node (node (lf 1138699) (lf 16241680498) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 63228026216531) (lf 16980549821)) (node (node (lf 5570453523) (lf 133055269191766) (lf 5570453523) (lf 5570453523)) (lf 31339772698647) (lf 12765570287405265141786) (lf 3375425)) (node (lf 50031738707987) (lf 139100906021037) (lf 66528037642281) (lf 3506539)) (node (lf 1466531) (lf 113813212455051) (lf 132506990739632) (lf 11678187544))) (node (node (node (lf 9887797121271134789642) (lf 16644423800) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7583703057) (lf 1089990970954121427) (lf 3547567)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 8120639543) (lf 778331) (lf 3162443)) (node (lf 33537319477275) (lf 175925887434800) (lf 1630362445917274154) (lf 3178869)) (node (lf 127005875314855) (lf 15906480331) (lf 134156727894194) (lf 11678220316))) (node (node (node (lf 113809185431691) (lf 117660227125306) (lf 113809185431691) (lf 113809185431691)) (lf 63225610002451) (lf 48934106587207) (lf 3490079)) (node (lf 100615985504407) (lf 33539064487979) (lf 1859683) (lf 3539287)) (node (lf 10671579279) (lf 56630687948871) (lf 68726792478765) (lf 3473789)) (node (lf 12416524455) (lf 114912858267791) (lf 136905641320629) (lf 11678236702))))) (node (node (node (node (node (lf 548875) (lf 117658348077086) (lf 548875) (lf 548875)) (lf 15637881001) (lf 114363102445710) (lf 139104933028021)) (node (node (lf 113810124972175) (lf 131953878499386) (lf 113810124972175) (lf 113810124972175)) (lf 133602945179827) (lf 12617996333166656897046) (lf 3260709)) (node (lf 118209782145171) (lf 1414163272303001642) (lf 133606435250403) (lf 3440987)) (node (lf 2214846493) (lf 98531217785703672605851654) (lf 110016824868412175078228012) (lf 3408255))) (node (node (node (lf 13355786375) (lf 13825761358) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 132505178595533) (lf 16712106168)) (node (node (lf 7674638247921714299016) (lf 13825253454) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416622771) (lf 8120901717) (lf 3408183)) (node (lf 1269787) (lf 33539064504349) (lf 127008828350631) (lf 3424615)) (node (lf 88521357631633) (lf 58829174317131) (lf 62129722695729) (lf 9664503824))) (node (node (node (lf 2885902347) (lf 12215238710) (lf 2885902347) (lf 2885902347)) (lf 11879702699) (lf 102158438002440724053245970) (lf 3187075)) (node (node (lf 12013756563) (lf 128657491050586) (lf 12013756563) (lf 12013756563)) (lf 12416639155) (lf 14698586269) (lf 3522881)) (node (lf 87421711769747) (lf 1135011022429913260) (lf 132506789404841) (lf 3285391)) (node (lf 1482915) (lf 129206509461643) (lf 1990771) (lf 119856968712216))) (node (node (node (lf 918828891648401546) (lf 117659958689846) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849705) (lf 5973385299) (lf 3326223)) (node (node (lf 30238650327059) (lf 133056611369066) (lf 30238650327059) (lf 30238650327059)) (lf 8120639513) (lf 6376087631) (lf 3359055)) (node (lf 6936696433977169445004) (lf 614467) (lf 129758144512202) (lf 3375481)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 66528306159701) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 128653464518686) (lf 1335431) (lf 1335431)) (lf 58827831861259) (lf 62127843434573) (lf 1135043461982617780)) (node (node (lf 113811198697611) (lf 13825065027) (lf 113811198697611) (lf 113811198697611)) (lf 133602945163411) (lf 14430126278) (lf 3211559)) (node (lf 6715326495144419672198) (lf 12685107379) (lf 827491) (lf 3318163)) (node (lf 2214846481) (lf 127007486173319) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 11208417415) (lf 15435874339) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 131955422773452) (lf 2072701)) (node (node (lf 1204243) (lf 133054732320846) (lf 1204243) (lf 1204243)) (lf 12416622741) (lf 8120901657) (lf 3522871)) (node (lf 50029725442067) (lf 8389107765) (lf 127008761233574) (lf 3178857)) (node (lf 88521290481808) (lf 58829174300683) (lf 1657386792527921200) (lf 133050571571216))) (node (node (node (lf 10403045515) (lf 14362722390) (lf 10403045515) (lf 10403045515)) (lf 11745452175) (lf 118211795902611) (lf 3285391)) (node (node (lf 15944596496403) (lf 138553095848026) (lf 15944596496403) (lf 15944596496403)) (lf 12282388631) (lf 16980287645) (lf 3227973)) (node (lf 120407060603019) (lf 1499311) (lf 136355080093864) (lf 3482023)) (node (lf 98967590600866) (lf 1679437) (lf 1666395641519816786) (lf 131951596797976))) (node (node (node (lf 43431850270727) (lf 128655075131446) (lf 43431850270727) (lf 43431850270727)) (lf 797232803100295312) (lf 7852433429) (lf 3277083)) (node (node (lf 47830836371463) (lf 136355548954736) (lf 47830836371463) (lf 47830836371463)) (lf 136901614297241) (lf 6375989279) (lf 3162451)) (node (lf 10551960966121102983190) (lf 696393) (lf 1062978719843958954) (lf 3506553)) (node (lf 3288670247) (lf 44535523106831) (lf 68727597867093) (lf 128653330300956)))) (node (node (node (node (lf 89070240874630) (lf 138549069316126) (lf 89070240874630) (lf 89070240874630)) (lf 129205167038635) (lf 5436465169) (lf 66527500640313)) (node (node (lf 6420178585566483398790) (lf 15435874371) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1482805) (lf 14430027926) (lf 3309867)) (node (lf 84122774184073) (lf 12550758555) (lf 1892455) (lf 3490145)) (node (lf 2214830105) (lf 126458200121478) (lf 139104396091597) (lf 9663963152))) (node (node (node (lf 92919001391241) (lf 16107044899) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 50033618231379) (lf 208915598835772)) (node (node (lf 5570224147) (lf 14362124374) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 1558297154224275530) (lf 3522875)) (node (lf 32437673615371) (lf 103916399665309) (lf 62129454243881) (lf 3359083)) (node (lf 811043) (lf 99740291233316286277107722) (lf 132507057856689) (lf 86871619387416))) (node (node (node (lf 13624369291) (lf 15704899690) (lf 13624369291) (lf 13624369291)) (lf 7583703085) (lf 120410953375891) (lf 3449251)) (node (node (lf 117108525703317) (lf 16241279077) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136309) (lf 138553096568988) (lf 3162439)) (node (lf 120409073868939) (lf 4094107697) (lf 59930565173291) (lf 3424627)) (node (lf 10846928731713944436742) (lf 5436448781) (lf 134706483716307) (lf 86871887822876))) (node (node (node (lf 9961593089371192508422) (lf 138550679928886) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 63225878454323) (lf 1745045) (lf 3359007)) (node (node (lf 87421443301523) (lf 138555109113976) (lf 87421443301523) (lf 87421443301523)) (lf 1116994424628740248) (lf 193520355377184) (lf 3408215)) (node (lf 10805829787) (lf 1630279) (lf 62129722712141) (lf 3391869)) (node (lf 7046832169) (lf 12322848423588720590862) (lf 112434676557187076642734132) (lf 138548935098396)))) (node (node (node (node (lf 4764852231) (lf 12215148598) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 7583965257) (lf 1693419987324829752)) (node (node (lf 114908697059465) (lf 16643981379) (lf 114908697059465) (lf 114908697059465)) (lf 4094107701) (lf 5973401673) (lf 3277107)) (node (lf 720660063086346376) (lf 4094124085) (lf 1612345298024710182) (lf 3309923)) (node (lf 2214797329) (lf 7047094345) (lf 1135037413930401964) (lf 102264245534736))) (node (node (node (lf 1006739467) (lf 16643981347) (lf 1006739467) (lf 1006739467)) (lf 15906250925) (lf 50033618214931) (lf 16980484285)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828646) (lf 14698569931) (lf 3408193)) (node (lf 50031738707979) (lf 139100906021021) (lf 108807456308923179341512744) (lf 3178861)) (node (lf 1859747) (lf 129207314784459) (lf 1085497268139327664) (lf 100065759117336))) (node (node (node (lf 86321394720907) (lf 16912859260) (lf 86321394720907) (lf 86321394720907)) (lf 11216124826914660876304) (lf 981902380739747986) (lf 3383707)) (node (node (lf 17044108140563) (lf 133056342933606) (lf 17044108140563) (lf 17044108140563)) (lf 66524279136297) (lf 778327) (lf 3195211)) (node (lf 10478020867438799962132) (lf 175925887434784) (lf 1630361895557480490) (lf 3277173)) (node (lf 127004935774343) (lf 1712333) (lf 134156727763122) (lf 100066027552796))) (node (node (node (lf 87420906365063) (lf 119859250413626) (lf 87420906365063) (lf 87420906365063)) (lf 63225878437907) (lf 48934106587159) (lf 3522847)) (node (lf 118208171548823) (lf 33539064487963) (lf 63229100089443) (lf 3178841)) (node (lf 10671546511) (lf 47834057990151) (lf 68727060930637) (lf 3506557)) (node (lf 15637749927) (lf 113813078204559) (lf 139104664576213) (lf 100066161770526))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119857371365406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8560118009301034123400) (lf 113813011087502) (lf 136905641074869)) (node (node (lf 113811198713999) (lf 133053390143546) (lf 113811198713999) (lf 113811198713999)) (lf 133603213615283) (lf 12617996333166656798742) (lf 3309861)) (node (lf 118208171532423) (lf 1414163272303001626) (lf 128658297348258) (lf 3473755)) (node (lf 2214846493) (lf 98531217821732469624815622) (lf 110016824881924623227781164) (lf 3441023))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 114912858316945) (lf 136905574121656)) (node (node (lf 7674638256168252850316) (lf 126457662455886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058227) (lf 5973385241) (lf 3424567)) (node (lf 17044376608787) (lf 68723570860085) (lf 127558852821190) (lf 3457383)) (node (lf 88521357598865) (lf 58829979623499) (lf 62129722499121) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 12483674170) (lf 5033385995) (lf 5033385995)) (lf 97318524510351) (lf 102158438020455122562727954) (lf 3195139)) (node (node (lf 14161240211) (lf 131956025983066) (lf 14161240211) (lf 14161240211)) (lf 101717107957911) (lf 16980336845) (lf 3547567)) (node (lf 87421711769739) (lf 1532087) (lf 136904835915945) (lf 3375473)) (node (lf 1417385) (lf 129207314768011) (lf 64329148555347) (lf 10201374744))) (node (node (node (lf 1171471) (lf 119858981978166) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 7852433491) (lf 3457297)) (node (node (lf 47830836371475) (lf 136355146301546) (lf 47830836371475) (lf 47830836371475)) (lf 136901614297269) (lf 6376087583) (lf 3457359)) (node (lf 1302559) (lf 680003) (lf 129758144512170) (lf 3408249)) (node (lf 8486322021408760414342) (lf 1695823) (lf 66528306159669) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 131951999451166) (lf 1204363) (lf 1204363)) (lf 10994520700901422022666) (lf 5436465225) (lf 2039929)) (node (node (lf 113810124955783) (lf 14362001475) (lf 113810124955783) (lf 113810124955783)) (lf 133603213598867) (lf 118211594469526) (lf 3309863)) (node (lf 7896026205551422750854) (lf 12685107371) (lf 860261) (lf 3375457)) (node (lf 2214846481) (lf 127008023044231) (lf 139104127639757) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 15436374118) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 114912791199888) (lf 68727329366077)) (node (node (lf 1543675923) (lf 136353267253326) (lf 1543675923) (lf 1543675923)) (lf 16443187381) (lf 103972048106303450790821912) (lf 3359035)) (node (lf 50031738724379) (lf 8389107757) (lf 1908841) (lf 3211625)) (node (lf 319523) (lf 58829979607051) (lf 1657386792527724592) (lf 136349106503696))) (node (node (node (lf 11476787339) (lf 14631157850) (lf 11476787339) (lf 11476787339)) (lf 792729753094504590) (lf 133605361361107) (lf 3293443)) (node (node (lf 46731190542357) (lf 15435874405) (lf 46731190542357) (lf 46731190542357)) (lf 828762948696850582) (lf 16980222109) (lf 3260741)) (node (lf 120407194820755) (lf 1499295) (lf 136355549880488) (lf 3506545)) (node (lf 1368103) (lf 5436448843) (lf 1666395641519816754) (lf 133051108442136))) (node (node (node (lf 43432789811215) (lf 131953610063926) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 1745107) (lf 3293467)) (node (node (lf 47832447049751) (lf 138554572243056) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280857) (lf 5973352481) (lf 3277139)) (node (lf 10551960966121102983182) (lf 11953940565911115726914) (lf 129207784521898) (lf 3187075)) (node (lf 3825541159) (lf 43435743043599) (lf 68727597867061) (lf 131951865233436)))) (node (node (node (node (lf 1105927) (lf 1425443) (lf 1105927) (lf 1105927)) (lf 129204227498123) (lf 62127843434513) (lf 1693419988130267224)) (node (node (lf 1187857) (lf 15704342595) (lf 1187857) (lf 1187857)) (lf 3825639475) (lf 118211594469526) (lf 3326251)) (node (lf 101715094462613) (lf 102816351084699) (lf 1612345848116297798) (lf 3514795)) (node (lf 2214830097) (lf 5973286983) (lf 139104396091565) (lf 10939924496))) (node (node (node (lf 83572548509830) (lf 16107462768) (lf 83572548509830) (lf 83572548509830)) (lf 12684992683) (lf 63227757764691) (lf 208915598770236)) (node (node (lf 3422773267) (lf 128657222615126) (lf 3422773267) (lf 3422773267)) (lf 31339772796967) (lf 1558297154224275482) (lf 3277117)) (node (lf 50029859659787) (lf 139100906021045) (lf 66527500755017) (lf 3391851)) (node (lf 1368227) (lf 120410416455883) (lf 132507057660081) (lf 10200834072))) (node (node (node (lf 13624500363) (lf 16107552880) (lf 13624500363) (lf 13624500363)) (lf 3288670225) (lf 133605092909203) (lf 3482023)) (node (node (lf 117110136348821) (lf 16643981413) (lf 117110136348821) (lf 117110136348821)) (lf 3825655849) (lf 138553096503452) (lf 3211591)) (node (lf 6862900449933387776138) (lf 4094107681) (lf 1630362445917470794) (lf 3506547)) (node (lf 10847144904496058220550) (lf 14027432139) (lf 134706483585203) (lf 10469269532))) (node (node (node (lf 87420906365067) (lf 12482797626) (lf 87420906365067) (lf 87420906365067)) (lf 32439284424723) (lf 16443416725) (lf 3408159)) (node (lf 118207768879251) (lf 1116994424628641944) (lf 1585318751787155488) (lf 3424599)) (node (lf 10805829775) (lf 56630151028807) (lf 62129722712109) (lf 3416479)) (node (lf 7046897705) (lf 12322848423038629232654) (lf 139104933028083) (lf 10603487262)))) (node (node (node (node (lf 2617434119) (lf 12482723875) (lf 2617434119) (lf 2617434119)) (lf 6862972516324592599178) (lf 5436416017) (lf 136905641238713)) (node (node (lf 114909770817679) (lf 16912449603) (lf 114909770817679) (lf 114909770817679)) (lf 3825639445) (lf 8120901719) (lf 3309875)) (node (lf 828750302635278484) (lf 4094124077) (lf 128108608643271) (lf 3342691)) (node (lf 270361) (lf 7047159881) (lf 1135039063399170220) (lf 9664225296))) (node (node (node (lf 1812062219) (lf 16644333688) (lf 1812062219) (lf 1812062219)) (lf 15906349229) (lf 63227757748243) (lf 139104597409980)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (lf 1396146674501828630) (lf 120410684874907) (lf 3440961)) (node (lf 85231410240267290920763402) (lf 139100905971869) (lf 108807751456828358694338600) (lf 3244397)) (node (lf 10773348927599370633250) (lf 129206375243915) (lf 132506990543024) (lf 102264782405656))) (node (node (node (lf 112709673787531) (lf 102266795671606) (lf 112709673787531) (lf 112709673787531)) (lf 97318524526737) (lf 1089988771796639890) (lf 3178765)) (node (node (lf 30238650343447) (lf 136354877866086) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136281) (lf 778319) (lf 3244363)) (node (lf 10478020867438799962124) (lf 175925887369248) (lf 130307900334283) (lf 3309941)) (node (lf 127005875364007) (lf 15906513101) (lf 133605831098546) (lf 102265050841116))) (node (node (node (lf 96216999387271) (lf 12483076154) (lf 96216999387271) (lf 96216999387271)) (lf 92484965266054652776169490) (lf 48934106488855) (lf 3178789)) (node (lf 118207768879239) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3211609)) (node (lf 720663361889681550) (lf 56630151012359) (lf 68727060930605) (lf 3539325)) (node (lf 12416589993) (lf 114363102478534) (lf 139104664576181) (lf 102265185058846))))) (node (node (node (node (node (lf 1138823) (lf 10604027934) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 1712209) (lf 1117027414004367540)) (node (node (lf 96217938911371) (lf 136351925076026) (lf 96217938911371) (lf 96217938911371)) (lf 133602810945683) (lf 12617996332616565440534) (lf 3326245)) (node (lf 118209782210711) (lf 1414163272302936090) (lf 133056343859362) (lf 3490139)) (node (lf 2214846489) (lf 127008023109831) (lf 139104396091627) (lf 3473791))) (node (node (node (lf 11208351879) (lf 14630469667) (lf 11208351879) (lf 11208351879)) (lf 3020251149) (lf 132505178595473) (lf 16712007864)) (node (node (lf 7674638256168252850312) (lf 128656685744206) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16443154611) (lf 8120901705) (lf 3473719)) (node (lf 32437673631771) (lf 68723570860061) (lf 127558852821158) (lf 3506535)) (node (lf 88521223381137) (lf 58829979639883) (lf 62129454063665) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 1425475) (lf 5033517067) (lf 5033517067)) (lf 11879702695) (lf 120410953392339) (lf 3227907)) (node (node (lf 14161436819) (lf 133055537627226) (lf 14161436819) (lf 14161436819)) (lf 12416639143) (lf 14698520733) (lf 3178821)) (node (lf 120407194837147) (lf 1532079) (lf 136905372803241) (lf 3408241)) (node (lf 1482921) (lf 981897982156300426) (lf 64329148424243) (lf 126454038577176))) (node (node (node (lf 17043571204107) (lf 12214640694) (lf 17043571204107) (lf 17043571204107)) (lf 132503030833297) (lf 7852466261) (lf 3211543)) (node (node (lf 47832446984211) (lf 138554169589866) (lf 47832446984211) (lf 47832446984211)) (lf 101717107875993) (lf 6376054863) (lf 3490127)) (node (lf 18144022454287) (lf 811075) (lf 1062978719843958954) (lf 3424633)) (node (lf 8486322024707295297670) (lf 44535523139655) (lf 68727329415253) (lf 10469810204)))) (node (node (node (node (lf 1335435) (lf 133051511095326) (lf 1335435) (lf 1335435)) (lf 10994736873683535806474) (lf 62127843434569) (lf 66528306077785)) (node (node (lf 113811198697607) (lf 14630469699) (lf 113811198697607) (lf 113811198697607)) (lf 6863008549520194945170) (lf 14430126230) (lf 3162411)) (node (lf 1253401) (lf 12550824107) (lf 893029) (lf 3408225)) (node (lf 270367) (lf 117661570228358) (lf 139104127639725) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 15704342563) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 131955422757008) (lf 208915598835820)) (node (node (lf 1812127763) (lf 138552290541646) (lf 1812127763) (lf 1812127763)) (lf 16443220149) (lf 1794139) (lf 3391803)) (node (lf 32437673615379) (lf 8389107741) (lf 66528037642343) (lf 3309929)) (node (lf 352291) (lf 99739700883462732043010058) (lf 1657386792259289136) (lf 138548129792016))) (node (node (node (lf 13624270987) (lf 1425509) (lf 13624270987) (lf 13624270987)) (lf 1450033) (lf 133604958691475) (lf 3326211)) (node (node (lf 86321931657363) (lf 15704342629) (lf 86321931657363) (lf 86321931657363)) (lf 1515577) (lf 138553096569036) (lf 3293509)) (node (lf 120407194820747) (lf 1433759) (lf 1925227) (lf 3359091)) (node (lf 56628540153895) (lf 7315497035) (lf 1666395641519685682) (lf 136349643374616))) (node (node (node (lf 43432789794827) (lf 133053121708086) (lf 43432789794827) (lf 43432789794827)) (lf 32439284441139) (lf 16443416787) (lf 3391773)) (node (node (lf 47832446984199) (lf 136355683172466) (lf 47832446984199) (lf 47832446984199)) (lf 136901614182553) (lf 193520355442768) (lf 3342675)) (node (lf 10551960966121102950414) (lf 1745101) (lf 1941613) (lf 3219847)) (node (lf 7046766631) (lf 12322848423588720623686) (lf 112434528969722038816768052) (lf 133051376877596)))) (node (node (node (node (lf 1543626759) (lf 1425571) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 7583965261) (lf 1693419988130267192)) (node (node (lf 44532435656719) (lf 16107044931) (lf 44532435656719) (lf 44532435656719)) (lf 4094074931) (lf 5973401685) (lf 3211569)) (node (lf 101715094462601) (lf 846779546229620890) (lf 1612345848116297766) (lf 3539297)) (node (lf 2214830097) (lf 7047028807) (lf 132507057627309) (lf 11678122000))) (node (node (node (lf 92368641532038) (lf 16241279011) (lf 92368641532038) (lf 92368641532038)) (lf 15906218155) (lf 63228026200147) (lf 16980549869)) (node (node (lf 5570256915) (lf 131955757547606) (lf 5570256915) (lf 5570256915)) (lf 31339772796951) (lf 1558297154224209946) (lf 3350935)) (node (lf 50031738740763) (lf 103916399599773) (lf 66527500754985) (lf 3457387)) (node (lf 1400995) (lf 129206509478091) (lf 132506990739664) (lf 10939990040))) (node (node (node (lf 7453250302387237781643) (lf 16241770610) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7583703081) (lf 133605361344659) (lf 3514795)) (node (node (lf 954862087519248530) (lf 16912449637) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655833) (lf 138552693850268) (lf 3342663)) (node (lf 1286173) (lf 4094042145) (lf 1630362445917470762) (lf 3539315)) (node (lf 127005338443943) (lf 1679563) (lf 134156727894226) (lf 10940022812))) (node (node (node (lf 96216999387275) (lf 113262180548666) (lf 96216999387275) (lf 96216999387275)) (lf 63225878470707) (lf 1761367) (lf 3440927)) (node (lf 87421443301511) (lf 1531963) (lf 193519952724000) (lf 3490135)) (node (lf 10671579287) (lf 56630687899719) (lf 68726792478797) (lf 3441021)) (node (lf 11879653543) (lf 114912858300615) (lf 136905641320661) (lf 10940039198)))) (node (node (node (node (lf 4764917767) (lf 12483584058) (lf 4764917767) (lf 4764917767)) (lf 8633913990596238000266) (lf 7583965201) (lf 16712106216)) (node (node (lf 6493974569610265067656) (lf 117661569302606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852204085) (lf 5973401625) (lf 3326259)) (node (lf 828750302635278472) (lf 4094124061) (lf 128108608643239) (lf 3359079)) (node (lf 270353) (lf 1663051) (lf 1974385) (lf 113259361976336))) (node (node (node (lf 2885804043) (lf 16912449571) (lf 2885804043) (lf 2885804043)) (lf 15906218125) (lf 63228026183699) (lf 3129438)) (node (node (lf 12013723795) (lf 14630559834) (lf 12013723795) (lf 12013723795)) (lf 1396146674501730326) (lf 120410617757850) (lf 3473729)) (node (lf 85232590831888008332066826) (lf 139100905906333) (lf 108807751488355205353373736) (lf 3309933)) (node (lf 1384611) (lf 129207314800843) (lf 132506722107568) (lf 113259898847256))) (node (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 1089990970819895442) (lf 3211535)) (node (node (lf 47830836387863) (lf 138553901154406) (lf 47830836387863) (lf 47830836387863)) (lf 8120639541) (lf 778271) (lf 3293515)) (node (lf 86322065875085) (lf 175925618933792) (lf 130307900137643) (lf 3342709)) (node (lf 127005338427527) (lf 1941709) (lf 2007157) (lf 10469531676))) (node (node (node (lf 113809185431687) (lf 126456320278586) (lf 113809185431687) (lf 113809185431687)) (lf 92487031301390908245950482) (lf 47834326425623) (lf 3195173)) (node (lf 118209782161559) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3359067)) (node (lf 1318945) (lf 56630687883271) (lf 62129722466349) (lf 3359103)) (node (lf 15637815465) (lf 936862535504150670) (lf 134706483601589) (lf 10603749406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5a47ac4510915 0x13741f748f784b2 0x145a47dc41111f3 0x145247ec1ad0366) (w 0xdcc24548ff86e6 0x23de47b85ae9203 0x19ca481c7810e3d 0x241635c86738f02)) (q (w 0x5aa483c7810d71 0x13640c78909826e 0x242e4648811110e 0x1002049c04d0125) (w 0x243e042890d884a 0x1d9a361c6590d85 0x1af635e89118ed2 0x1c42489c5030a49))) (q (q (w 0x245e3b389158ed2 0x14bc30a491989ea 0x230409b887e9237 0x247e339870c923b) (w 0x1e2431f492182de 0x19e4492c6571247 0x18fa494c16f124f 0x1d8c495c65b0efe)) (q (w 0x24be3c0870c925b 0x24c638687810efd 0x24d627a89338c7e 0x1ab249bc9030ec5) (w 0x107c3c846ad8f02 0x1c2c3424939901a 0xdb449dc1bd0d9e 0x24fe4968618927b)))) (q (q (q (w 0x146c4a0c6550e49 0x2516496891a9287 0x100a4a3c1fb0a99 0x1e043a24949804a) (w 0x253621283709297 0x1cf233dc6590cf5 0xdb42c186cb0ec2 0x253e2e985628b07)) (q (w 0x254631f86590f15 0x1fb24a9c3730809 0x4dc0b64955863e 0x23da4acc18f12af) (w 0x137c40248f78a5e 0x127449a495b89b2 0x16ba4aec879110e 0x1d141af84f50c26))) (q (q (w 0x4a309c6b90e1a 0x1a624afc1b9051a 0x9fc33e86998eda 0xb6415d427f837a) (w 0x258e190835892c3 0x1c7e2d4894b0e3d 0xe444a5c42306e1 0x62406e816e92cb)) (q (w 0x25a6151828e92cf 0x25ae11a82370c79 0xc0c4b6c6ad0d71 0x25be0c7832106b6) (w 0x176a4b8c5870b6d 0x161c2b149738bea 0x1dcc3ba870e92eb 0x25e632d877092ef))))) (q (q (q (q (w 0x1b044bdc7150e25 0x25fe3a586e492fb 0x1a92373c7150dcd 0x247c27946a58ca6) (w 0x1dcc3ba86ba9303 0x261627088049307 0x261e0a4814b0025 0x1c344c4c7810dfd)) (q (w 0x263632b86b09317 0x19d44c7c7750d5d 0x26364c687069323 0x4a414c8290025) (w 0x207c00949939082 0x26561c383fc903f 0x1aaa4cbc7850c7d 0x25f41ae495192a2))) (q (q (w 0x227c048884a9333 0x13a444f499b89b6 0x139c401499d9002 0x4a4cec99d09d6) (w 0x1a824cfc14d029e 0x1af430c49a18f02 0x26964d086b89347 0x1aa24d3c26d0609)) (q (w 0x26a633c82bf0cae 0x19dc4d5c7690de9 0x26be3c086f0935b 0x4a33bc6a50ced) (w 0xb6445d481b9036 0x13141b848bb90c6 0x218c24e88709363 0x26d64d7870c9367)))) (q (q (q (w 0x19e24dbc7750ee5 0x1c4c27946798cae 0x192c34d46578cae 0xdb2325c6830502) (w 0x21040e549b98d8e 0x6f432886869083 0xdb414e893a8ca3 0x1a1e2fa8622853b)) (q (w 0x21e249dc4890809 0x114c24749bb89b6 0x2240438848937b 0x85e10b8568810f) (w 0x13ca4dfc5f50bb1 0x1e0437149c189b6 0x1c024e2c70d1387 0x17d430f49c78eea))) (q (q (w 0x272e2c985bc9393 0x273642484eb0ff1 0x22c24c2c9851005 0x26164c284e909ca) (w 0x273e190831f0fe5 0x18fc1ae89070efd 0x1fbc18f8884920f 0x1f64197885a93a3)) (q (w 0x2756297851893a7 0x4a4ebc8170025 0x137c40148239046 0x137c40449d989b6) (w 0x277627d880a93b7 0x278626f89df901e 0x159a4f1c4df0fed 0x27961db82110b22)))))) (q (q (q (q (q (w 0x78a4f3c44b091d 0x7ec2df41e3836a 0x152c2dc41f783ee 0x1e2638a878893d3) (w 0x21624f5c6550e91 0x15a24f6c84b093a 0x167211ec235047a 0xdbc21749ef87ba)) (q (w 0x1cce3c0873293e3 0x71c17949f38ec6 0x10c425f42f385ea 0x1d4e3b4875285eb) (w 0x1d3a4fac3d50791 0xf742cd49f78f02 0x27ee2df85b913f3 0x27f6319898306b5))) (q (q (w 0x1cce2aa87330ee1 0x1a8a4fbc9f70e89 0x1d3a4ffc7510eea 0x1734319874f92f2) (w 0x186a4bcc277064e 0x194c3bb4a018ec6 0x4a329c7670c66 0x100a3b3c1050202)) (q (w 0x25b41824777880e 0x1902502c35b1407 0x1433e8a078eda 0x17844084a09837a) (w 0x1d463ba87509417 0x204a506c2d911c9 0x19040024a0b9416 0x12ac27b46418c86)))) (q (q (q (w 0x190e4db874689ef 0x1f3a3a3c3930809 0x210a507c2d705b2 0x2f40094a1185b2) (w 0x19643594a13804a 0x28562b786348cb3 0x18ca50bc5e10c65 0x6ec2834a19864e)) (q (w 0x286e35687708a0f 0x287e3198a1d860a 0x16f2510c3bf0809 0x13c2b64a23885a) (w 0xb641af4a25809a 0x28062978a00944f 0x1afa514c5870ac9 0x137c40046558caa))) (q (q (w 0x256c1df8a2b89ba 0x281618f8a04945b 0x281232ac6550e91 0x137c3d94a0584ee) (w 0x28c626f87fa945f 0x26c2519c2770ba1 0x278c0094a358982 0x123607a848c93c7)) (q (w 0x202a51bc4df0ff1 0x1d2c39b4a3989be 0x28ee13b83048e6f 0x117239ac7750e69) (w 0x3cc009445d88de 0x13ec2ad4a3d81ee 0x290632c8302947f 0x16fa521c56f0b6d))))) (q (q (q (q (w 0x1db43754a45849e 0x1b62523c6c70dd7 0x178445746d98eda 0x23404889d69493) (w 0x292e1df84be811b 0x187a526c5710c69 0x11b41b84a4f8a5a 0x12fa529c48f14a3)) (q (w 0x15c42d64a5588a2 0x29663b4872294af 0x100252dc3870809 0x2f42474a5d8096) (w 0x16f40ff854a94bf 0xe2424a4a618b6e 0x189c156860894c7 0x1dd43794a658c3e))) (q (q (w 0x29a61ed8a5294cf 0x187a535c3f70915 0x14b43134a6d8bbe 0xbc615182f094df) (w 0x187c31182030a91 0x1cce399863494e3 0x18d23dbc7b70025 0x1b1a32dc65b0ee2)) (q (w 0x1b1e1b68005140e 0x281e13782751411 0x29ce31c82af0c15 0x212a0dfc1bf0025) (w 0xc1253ac84909ce 0x13844264a778cb2 0xb5c3dc4a799096 0x26642784a7b9086)))) (q (q (q (w 0x134c1b784d49333 0x135620f84f489a7 0x123a53ec7150e99 0x11c42eb4a7f88a2) (w 0xff2541c44d1503 0x80c3114a85877e 0x192c0de4a878c3e 0x2a26186863c8c97)) (q (w 0x48c0b5891f09e1 0xf5c25f4a8b94aa 0x2a3e2918506951b 0x5b2548c7750ce9) (w 0xc840c583051322 0x2a562f0893e9527 0x1e0a54bc93309e1 0x18fc2598a99938e))) (q (q (w 0x1b1a54ec4d91537 0x175a54fc3a10752 0x19dc0b74aa18a06 0xcbc1ad4aa3857a) (w 0x268e4d1835a954b 0x1bfa553c3df0b35 0x13ba554c4b30cb6 0x15c42aa4aab938a)) (q (w 0x2abe2a085be955b 0x2ac624289b509e9 0x12dc4848a910e01 0x10cc3634a91826e) (w 0x121424080e51567 0x2ace21d8ab2956b 0x146c28a853303a5 0x2ae63c3863e956f))))))) (q (q (q (q (q (q (w 0x1c963928abb8e96 0x2af61d38129096d 0x16fc2db823b154d 0x24964928706957f) (w 0x2b0627883550c31 0x186a561c12702d5 0x246629784ab1232 0x2972562c3870929)) (q (w 0x1e0c31f405380a6 0x1784560863294bb 0x1c543aa4ac1893a 0xda563c7070b96) (w 0x1adc37040378402 0x80600283b10c9e 0xedc370c58d0ac5 0x29f653e87129593))) (q (q (w 0x107c0cf84d511ee 0x95c2d544d58f2e 0x1c2c34281bd0a66 0xa84196836d0d9e) (w 0x1dc4317863508ce 0x106c2d44acb8e8a 0x114442645318a62 0x2b3e13685da959b)) (q (w 0x9b44a8c9510579 0x2b4e0cf879695a3 0x186415e85df159d 0x2b56493816a959f) (w 0x72a56bc6770579 0x29c41518ad98b16 0x13c256dc623150e 0x16a248ac6f5122a)))) (q (q (q (w 0x6643ec4add8822 0x2b862a1852695bf 0x1ee2571c40d09e9 0x1e2437b4ae58312) (w 0x2b9e24287898c7e 0x2114493c9271211 0xcec3ec4ae98ff2 0x2bae3ba8a5c8677)) (q (w 0x2bbe3178aed8ee6 0x1e0a578c18f0ff1 0xdb2579c7730eea 0x4743dc46d18da2) (w 0xb3c088817f15eb 0x1bcc30c84f1090a 0x1dcc3ba87650e1e 0x17ec23a885b0c5e))) (q (q (w 0x299c24241118bbe 0x44431780d90ee6 0x4462ef85fb10b6 0x72c2ce81db15c1) (w 0x176c165848e8ee7 0x13940c48ae894cf 0x1c9428a4ae18ff2 0x1ee2392c8550a5e)) (q (w 0x11c45334ae981fe 0x2a1c56c8a7094cf 0x188a57bc28515b3 0x2bde57b8af992d2) (w 0x17dc2ed848f017e 0x145449b861a95f7 0x24de42888550a5e 0xaf4278892f0d41))))) (q (q (q (q (w 0x2bf606e8189125f 0xd6c4c1c9830c69 0xd244228321033a 0x28440c7892e95ff) (w 0x9b43fc84d91086 0x161c57f885a925f 0x3ec3dc82dd126e 0xdcc421856f125e)) (q (w 0xb7624780d90916 0x1c34497c40709e5 0x1a8403287810802 0x28440c782bd1546) (w 0x1ee407d87f91086 0x123c06c82dd0956 0x9b42eb84f909b2 0x2bec42c84710bb6))) (q (q (w 0xb764268a67102e 0x14bc38fc71f0a29 0x299e0c78928926f 0x299a57dc5b10c3d) (w 0x10bc04187f901da 0x212c1b7806515f6 0x1882533c8430bee 0x1e421785b10586)) (q (w 0x176c533828b0026 0x10141b788170bee 0x18ba533c39307fa 0x17ec42d84ef12ee) (w 0x1a9c15e4aff8bbe 0x1d2407682cf0e96 0x26c2d487f90232 0x10bc2978083013a)))) (q (q (q (w 0x26e203885110aa 0x211204ec18d152d 0x1fe41a481198642 0x1dec31a809d0d4f) (w 0x1e5c27787130e2a 0x26c2c3842710b6 0x26e13684070ade 0x2fc00980870219)) (q (w 0x26c3dc4b01902e 0x4c4af80bb15c2 0x2b863fc80ed102e 0x1e43cb818d1269) (w 0x2b8620387f915c2 0x72c01a82f30409 0x162c2d885b50136 0x4c21780bb050e))) (q (q (w 0x2c0457080890106 0xf9440b884303ce 0xd64f688591096 0x1e43fc809d0f2d) (w 0xd41458013010e 0xf941b788170bb6 0x15bc20389ed15fe 0x299c1c983fd080a)) (q (w 0x16a455d8748806b 0xb7453c8034810f 0x293c28a4035909a 0x1e143b487230137) (w 0x2b6c2ed40bb8c7e 0x1c7a0f3c8170bee 0x1bda16ec52f0822 0x3b457342f38e2a)))))) (q (q (q (q (q (w 0x1dfc190865a8b63 0xd2432dc63f108a 0x16c43a4c7f90def 0x216c2718843149f) (w 0xde416e88550b0e 0x2bcc31a4a678ade 0xa2432d4abb8c7e 0x21542c3885b14ce)) (q (w 0x175c2ed84f905ba 0x15bc27183790222 0xb7610d895e8223 0x216442589ed0221) (w 0x1c9639288508cb7 0x1e2c09b832114ed 0x29de1a6863f0ff2 0xe4424581e70cb5))) (q (q (w 0x214442680351092 0x79e20383ee806b 0x18fc18486590f15 0xc1450d86348cb7) (w 0x4c0a98845064e 0x1f64091826d0186 0x216c2ed8817130e 0xd425f84c108e2)) (q (w 0xf0c00940358ade 0x122c2478391017e 0x286e4a28854930f 0x2a0256dc3490ff1) (w 0xd601a8ae18aba 0x186a552c6c31549 0x1aaa573c7631422 0xb424746ab8d8a)))) (q (q (q (w 0x29dc4224af38916 0x11c42ed826d0512 0xd44268af314f2 0x100401483fc94ef) (w 0x2c0649984ee95ff 0x2c1657f8b03880e 0x2c144248379149d 0x29e453b88430ade)) (q (w 0x214401a8af31096 0x17dc40b8af6949f 0x29dc175862294ef 0x127c2fb87b90bb6) (w 0x2bcc425800913da 0x1012527ca4f006a 0x29de5318389004a 0x216257bc58714e1))) (q (q (w 0x10141b98af7126e 0x2bfc203842f00fe 0x2154428836f0ade 0x2bdc42c49378b0e) (w 0x214449b884914ce 0x299e40b8ad8926f 0x1fc20283730e3d 0x14bc57f8407085e)) (q (w 0x1c7c08888488e3f 0x24dc1418a6710b2 0x2bcc42585db06de 0x21542fd85d709f2) (w 0x15bc42880350b0e 0x44453889ec8223 0xd42c385fb15e6 0x2b844268a4f10b6))))) (q (q (q (q (w 0xc4437b81548223 0x216c2b78009000e 0x2bcc2ed884b09b6 0x12fc26184c108e2) (w 0x2a0a01ac111006a 0xd608880350aba 0x4462d48a7d09dd 0x2a0237bc78115cd)) (q (w 0x122a01ac0350a06 0x1fe238fcaf30722 0xe4a49bc7970106 0x5b2527c3fd15fe) (w 0x107c0c684f3123e 0x1e43fc8797026e 0x2bfc03280130112 0x211426c88170802))) (q (q (w 0x2b660c784f094cf 0x2b8602682dd0439 0x1bde31f86f70efd 0xd601a83df06e1) (w 0x12d44c5c98b09e5 0x1fe4573c137031e 0x13641a2834d108a 0x2c160c687f895ef)) (q (w 0x1202583c0ed02d5 0xf7c5284b098f12 0x14bc28a4035806a 0x2c3616186229617) (w 0x151429381f90c4d 0x2c4616185d8961f 0x2c4e2a281d90a4d 0x2c562fc82830bb1)))) (q (q (q (w 0xdb258bc46d08b5 0x104458046cb8d96 0x16a4321862e9603 0x149c017838e8c87) (w 0x14aa58dc5251633 0x251c2954b1d8716 0x2bac35749478a4a 0x187a575c3070d5f)) (q (w 0xe7c5274b1f8a82 0x1c0c27784b3080e 0x1bd43c087690e1a 0xedc38f4b218de2) (w 0xc0a591c0350ac6 0xf6c2004b258642 0x2c9e1db8569009a 0x1684536ca6d0c5d))) (q (q (w 0xff41b985150a5a 0x1dc439184ef080e 0x1e143c087690e1a 0x2154428863f0efe) (w 0x25ac10e4b2989b2 0x2ca442d85f51512 0xedc2b48817164e 0x20c49487f892d7)) (q (w 0x13b4200879700ca 0x1fe2544c407083e 0x1d9c07a8ae595ca 0x2b4a593c8170026) (w 0x3410d8a67084a 0x1c3454484f3164e 0x136431f877f0f02 0x25ac24780d9076e)))))))) (q (q (q (q (q (q (q (w 0xd41db856914ee 0x25ae59184f910aa 0xd02533c39f0ad1 0x25ac38f4a89847a) (w 0x284c247496b86e2 0x1c7c40b840100a6 0x213454683bb07b6 0x12424b5c37112d6)) (q (w 0x63c2794a1386e6 0x1dfc3c0870d1647 0x1c344e04b298c7e 0x1dfc3cb8781033e) (w 0x293c31f8407084a 0x2cae42584db076e 0x2acc54f80e7090d 0x1c6c280851b03a2))) (q (q (w 0xea41b686cf0e16 0x13bc47d849b092e 0x1c3437a87230dca 0x1e1c3c087690e96) (w 0xde426d877f0f0a 0x2cac424863f0822 0x153c4278815108e 0x214442a83710796)) (q (w 0xea642584db1086 0x267c595c0310141 0x1943dc87f90f2e 0x127c0bf8185032e) (w 0x1b9427789c107e6 0x1e1c3c0874b0e1a 0x18fc26d88170efe 0x293c42483790822)))) (q (q (q (w 0x131c1f083db0fb2 0xea44268a8d0776 0x212c42a837109b6 0xedc52743a990a2) (w 0x2cb62ef8a70933f 0xea64b585c30751 0x140455b80190a35 0x1b3c385871b0d1a)) (q (w 0xfcc24d849706da 0x1c3439186e509de 0x1e1c3c087690e96 0x2054423877f0f0a) (w 0x10441bc84db109e 0x293c20389c0956f 0x1e04424870d076e 0x1fe43bf8ab7031e))) (q (q (w 0x153c2e1834d0c7e 0xacc42888550796 0x25ac1b8884b09b6 0x4d425b43a98752) (w 0x10cc0758ab5153e 0x1c0424084850876 0x1da437a87830eea 0x177c319496b8f0a)) (q (w 0x2ad627c85149383 0x13ba55bc137096d 0x14524dac485136a 0x1e143b487231202) (w 0xedc2b184f90c7e 0x240626c803506e2 0x182a597c8590a5e 0x30c10e85db0392))))) (q (q (q (q (w 0x2a34028801302a2 0x29dc2b48b2f109a 0xdc401a8817076e 0x1b3c1b64b2f8c56) (w 0x145438583751663 0x175c0de84f90d0a 0x177c2f585ed03e2 0x1d3448d861b0b5e)) (q (w 0x1c4c38a876b0e4e 0x14bc08884ef0afa 0x2cbc38f41118822 0x1d361d4885510a2) (w 0x205c3fc8767091d 0x1dae272863e8ecf 0x177c597c4f90bad 0x1d8c391891b0a2a))) (q (q (w 0x1dfc3c287810ed2 0xa9c3054b338a5e 0x293a59ac5d70bba 0x44442483b71606) (w 0x213c40a884713da 0x138442888590796 0xea442a83711096 0x27b40884b378e9a)) (q (w 0xf6c527884914ea 0x1d3459b884d0776 0x21444278815108e 0x216442a83710796) (w 0x2ccc31f41118752 0x1d3642a84d910a2 0x216429789010e3d 0x240642888550752)))) (q (q (q (w 0xedc527842509a9 0xde43a644d590a2 0x21444f684d51092 0x212c426885910aa) (w 0x240442d8a3514f2 0x44442d8a35109a 0x160a088c3a906e2 0x17e42ed43a9845e)) (q (w 0x151c11981cb15c2 0x100457f85b70b7a 0x13561db84230ad2 0x258c14f875d0bdd) (w 0xd24319870b108a 0x93c3fc86a70d9e 0x10cc2de896b06da 0x13bc2408407081a))) (q (q (w 0x18344278815108e 0x1dc438686b909c6 0x1da437a877f0f02 0x7bc29f45838f0a) (w 0x140437ac5150a36 0x1b3c385871b0e5e 0x160c24d849706da 0x18fc3c287690e46)) (q (w 0x211c38f884b06f2 0x153c2e1884f102a 0x2144306859f0796 0x44426a884909c6) (w 0x135640b803506e2 0x160e0c7819f126d 0x12ac24780f50f71 0xd42118a608d9f)))))) (q (q (q (q (q (w 0x1d3626a811106e2 0x1c7c4f68b0314c1 0x44401a84d90e9a 0x151c0e544d589aa) (w 0xf6c152823d0b6e 0x17d42ed863d07ae 0x28440cf835a8e9b 0xf6c5304901869a)) (q (w 0x135442d874d126f 0x4441b88035102e 0xfc44e284f289ab 0xcec422474d80da) (w 0x2a7a19dc1370252 0x14d400e843b0866 0x145428d83ef0902 0x1e0439386e30de2))) (q (q (w 0x26d4389870d0e2a 0x16f2371c37909de 0x1441ed821d0466 0x15a440b8a8d0626) (w 0x291c1b646f18776 0x1354378884c8e4f 0x44601a83710222 0x15a410d82cb15f1)) (q (w 0x2bcc05f89870026 0x29c226ac817091e 0x8c08d46f18bee 0x100c51e80d30726) (w 0x6642c187b90fb2 0x5fc0c787f9033a 0x11ec259496b902e 0x1e0435086ff057a)))) (q (q (q (w 0xb0c421835f0d72 0x25ac54b8623059e 0x293c127839f0786 0x1bc413685f70b7a) (w 0xd42578a791096 0xc3c59288448d43 0x210a4b5c26d040e 0x188c16782c3057a)) (q (w 0xe7c2598a9708f6 0x1ac437f896b0ad2 0x1c3438a87810d52 0x1e5c0cf84f30e26) (w 0x17dc3508407084e 0x29e442586f104da 0x16da350c035095e 0x15a4296839f03ce))) (q (q (w 0x1c8c372896b0a2a 0x1b143b4874b0d66 0x18fc3c587850f0e 0x1bc4350884906f2) (w 0x12bc53c88511096 0x1c5438346a1806a 0xc144c684b68dff 0x211411e812d073e)) (q (w 0xc2c54387d90396 0x18f42658319054a 0x8f613685f7102e 0xd411e86a110b5) (w 0xd426a84af14f2 0x17dc2ed85d709f2 0x54c25f423d8222 0xb244c3801315f2))))) (q (q (q (q (w 0x123c5798623017e 0x30c5868af889ab 0x1a862b484bf061e 0x2ea383cadb1089) (w 0xefc424837914ea 0x205c26a884b0d42 0x196c42240bb90a2 0x12fc1038123062a)) (q (w 0x213218ac26d0ad2 0x176c01a823d0176 0x4442fb85d709f2 0x8f607682bc8177) (w 0x44226aca1b10a1 0x4d455946a188e2 0x20c54e84b70ff2 0x293c2018797073e))) (q (q (w 0x13bc203841f082e 0x1e043ba870d0e02 0xddc1bf877f0f06 0x2154392863f06e6) (w 0x21444278815108e 0x1a9c48043779096 0x1c54360809d0ff2 0x109c27787970e26)) (q (w 0xd41bb8a61080e 0x25ac533409d90b2 0x101c35986e507de 0x1e1c53086c50e96) (w 0xde431f87250f16 0x1c1a1bbc85110b2 0x272359c129025a 0xd41bb884913da)))) (q (q (q (w 0x175c27c85db0176 0xc1204ec84b0d42 0x211435983778d5e 0x132c18c830b0fb2) (w 0xd404e885b0c7a 0x1a842ed826d0222 0x27a4213826a813b 0xa3c20081c70e4a)) (q (w 0x15a410d804d042a 0xb2c1b989870026 0x122c579871f017e 0xd440b809d091e) (w 0x13e42ed80bb10b2 0xfba04ec6a10bae 0x1c9453084071556 0x21641bc8315073e))) (q (q (w 0xc2e4f6884b10a2 0x8741a681c9051d 0xc3c02880c302aa 0xefc2618569097e) (w 0x212438f830a861f 0x205c04e884d061e 0x176c05d8111006a 0x27635085d709f2)) (q (w 0x213205dc71f14e9 0x2ec187830b89b2 0x205c35085db013a 0xf1a04ec111006a) (w 0x2ee2b2856300aa 0x44650882e315d1 0x213c40a88470dc5 0x1dac49884f2861f))))))) (q (q (q (q (q (q (w 0x1a8649984f2862b 0x1abe31f8a990969 0x1b16127852d0b71 0x23ea371c37907dd) (w 0xf5c1b846e586f2 0x140c2b18a810e03 0x122a04ec035013a 0x15042db4713870e)) (q (w 0x1da6036816c8e47 0xa42282c1bb0a09 0x6d40f042918372 0x14260dd850883c3) (w 0x87a10ec1b70439 0x6d40f2421f836e 0xa3e0dc828e83cb 0x2323b5c1b912d1))) (q (q (w 0x11c453940898112 0x83e0d7820e811b 0x17c229dc50d0a75 0xd841c245f18a22) (w 0xece1b183b2870b 0xeba1d8c3630761 0x143429e43af86c6 0x14fe286853e8a7b)) (q (w 0x17ba2f9c5110be5 0x6c414045ef8a22 0x9f60d8827c8503 0x16120e9c1ad03a5) (w 0x143c2c045858a1e 0x11161b284448b03 0x110a220c3650881 0x6bc106444386ca)))) (q (q (q (w 0x7560d681d4841b 0xe021c1c3610705 0x6cc27f438186c2 0x13f60d984fc89ff) (w 0x259a280c1b30a01 0x266c4ec477f89be 0x1e0e07a89e68f03 0x12da3c2c4e51211)) (q (w 0x137c4ac478789b2 0x9fe0d8827e902f 0x2ac2100c3630401 0xd8c54f490189b6) (w 0x24c626c8a969213 0xc524acc3651565 0x137c57e431589be 0x1dce005877292cf))) (q (q (w 0x12326c64d0009 0x1914002464f8c9e 0x191e32380048c8b 0x6f2002c6490009) (w 0x19fc0de46498cfa 0x19fe34081bc8cfb 0x6f2340c6830379 0x1b241b641bd8d0a)) (q (w 0xdb6366836c8d07 0x19ba31fc78b0c7d 0x1d2c332466f8eea 0x19c638a86708ccb) (w 0x1b4a342c76d0e31 0x1db434446c98eda 0x1a3e3b6868e8d13 0x1912366c76f0db5))))) (q (q (q (q (w 0x1dbc33e46458ede 0x1a0e3b786828cfb 0x19fa323c7610c8d 0x1d84365467f8ec2) (w 0x1b4e3a186e88d97 0x1a02002c7430009 0x1d0c1b646818e86 0x19b6385866c86db)) (q (w 0x193236dc70b0dbd 0x1c2c598464d8e16 0x198e35b86628dbf 0x1a7a34ac6b70d29) (w 0x1adc327469f8d6e 0x6d60da80128c9f 0x4a0e1c1c30025 0x6dc00941bb8376))) (q (q (w 0x6e60dc8012836f 0x4a0e0c1c10025 0x20b400946b78fee 0x1c2e41c80128dd3) (w 0x4a38ac8350025 0x20f400947198fae 0x1d2e41880128e87 0x72a009c7950025)) (q (w 0x3c0e5400b8016 0x4600881ca801f 0x13f20e5c36709fd 0xd9c28044fd86ce) (w 0x72e28581ca89ff 0x13fa27ec50b09f9 0x13743c044ff8a16 0x1d862748b068a03)))) (q (q (q (w 0x16c23b6c4e51521 0x26ec4ae45b189d2 0x1dd61eb85628edf 0x1e06200804d13ad) (w 0xfd23c5c37307f9 0x25fc25c848702d2 0x265c55c89c71356 0xf5c528479594ba)) (q (w 0x1b8e1d386e28faf 0x8ec0e2854b0b7d 0xb143b5454b8b36 0x18c41a986168fef) (w 0x27ac4db87630b56 0x20b655c8a5d1256 0x20c6007800b0371 0x176241ac31f06b5))) (q (q (w 0x16f241cc45b018e 0x164c530483d87be 0x14d429b893c92bb 0x25ae49586b892d3) (w 0x210a4c3c34d0ff1 0x193434e499b869a 0x26d609383048d3b 0xed452749bb863e)) (q (w 0x286e2368a8093d3 0x28f62ec846f0bb9 0x166a523c16d0ff1 0x29ce2db85bf0476) (w 0x215455687371571 0x3943274a7590a6 0x194253cc16f01d6 0x17dc58f4a81865a)))))) (q (q (q (q (q (w 0x2a6622487129523 0xd7a54fc431165d 0x260c1ae4aab92d6 0x4661a281189307) (w 0x14b41af86bd0c35 0x2ac62de85b7049e 0x275a559c64f0ddd 0x2b6e00780110016)) (q (w 0x2aea570c4310bb5 0x2ba642988550ae2 0x260a57cc541157d 0x16dc2df856f049e) (w 0x15c442a49838a82 0x40c08489d695fb 0x2c9621f8908960f 0x2cbe27184b5096e))) (q (q (w 0x18ca598c37307dd 0x15bc3174b3395da 0x25ae4b5835a966f 0x100a59cc97f07e9) (w 0x2cee02780070726 0xd6a59eca4f0792 0x171c3194b3f920a 0x2d0e2b786429683)) (q (w 0x16725a2c16b0ff1 0x2d262b68b47846e 0x1c4c1fb85070ac6 0xb8c57a4b4b8916) (w 0x124a57ac2cf0222 0x3842414b4d81b2 0x2d462ef85ca969f 0x1b7c3974b5389f2)))) (q (q (q (w 0x160436f873e96ab 0x1cb429d4b578462 0x13c4eb4b598cfa 0x246c4f98aac96b7) (w 0x25aa48dc5e109f6 0x15ec49e49f3863e 0x15c42d44b5d8afa 0x193c36b838296bf)) (q (w 0x2d8e2a08b1a96c3 0x188a5b2c431091d 0x2da61678b678bbe 0x177c3214b6b8c66) (w 0x2dbe190890696db 0x2dc61af86550b5d 0x16da563cac70965 0xe9c54d4b738a5a))) (q (q (w 0x2154580884896eb 0x2de6218848a96ef 0x16da5bdc4b306e6 0x25ec2c984ef080e) (w 0x144c29d4b7d9246 0x1a0c2eb872d0a0a 0x12cc1cd84090862 0xdc423085fb09de)) (q (w 0x185429681f516fa 0x24fc48889c712f6 0xe9c4cb8a5d1246 0x2124423884f10a6) (w 0xe6e2cf8857109a 0xc3a54dc39f1535 0x140c4288a61080e 0xc3e01a885909f2))))) (q (q (q (q (w 0xc3c54dca9b0ac5 0xe6c01a809d0862 0x215c426884910b2 0x8a42c2439b9096) (w 0x1cf45bec55b0aaa 0x10242eb86cb09f2 0x13bc2188433081a 0x271c39a897b0966)) (q (w 0x213c1d38a5d1246 0x2dfe2ef859f108e 0xc3c3bac7750175 0xe6c5bf8853006a) (w 0x216c42688491096 0x17ec2eb430f90ae 0x164c2aa837109f2 0x10c420385b70ade))) (q (q (w 0x185429684b309de 0x24444e3873512f6 0xe9c4cb8a5d1246 0x93c0cc89988737) (w 0x133418c85bd0fb2 0x26662c9863d07b6 0x270c4c48b7b07dd 0x2b6a5bfc4ef0e1a)) (q (w 0x16dc2de85430472 0x2dfe31e8b7f080e 0x10245c0c7270885 0x12dc27780b7081a) (w 0x1ce437f897b0966 0x215a39cc56f0aaa 0x140c49b439b8736 0x10c422483711536)))) (q (q (q (w 0x214c01a8937813a 0xe6e42b88590736 0x1ce431e82a516fd 0x214c27c8505074e) (w 0x112404e85d70bb6 0x177c4cc837108c2 0x2ddc18784770736 0x21344248847109e)) (q (w 0x13ba187c85710b6 0x25ec24084b307ce 0x297449189ab138e 0x1ce621c839b932e) (w 0xe1254dc8491096 0xfc447d83858036 0x7342934b778822 0x9dc30d89610a5a))) (q (q (w 0xd244218a11108a 0x1b1a5bfc7f9069a 0x7d429d4b8380e2 0x171429dc93f0c2a) (w 0x2df44cb891109f6 0x1a0c365872d0e7a 0x1cd41d38b75086e 0x444249472d94ba)) (q (w 0x14b45bf861b0a3a 0x161c2db8a61031e 0x1034204872d10a6 0x24444bd84ef080e) (w 0x265c4918a970d56 0x216c423884f0c7e 0x44642c8b0110aa 0xd3442282771085))))))))) (q (q (q (q (q (q (q (q (w 0x21240888a9a96fb 0x1b5a088c84d061e 0x10fc01e801b0c9e 0x12dc47d83f116ee) (w 0x123a187c4110966 0x13341b84a9b81f6 0x1940be4b778996 0xdcc25a83f30246)) (q (w 0x3ec54d84930862 0x13cc5c2c18f0ff2 0x271c25587b90822 0x248c4bd86e714ba) (w 0x2e2626587d8970f 0x10c454d87f9157a 0x161c1b8885316ea 0xac431e4b8b8b26))) (q (q (w 0xd741af831915ea 0x93c134826715b6 0x101c20985bd0f2e 0x13b45c242b189e6) (w 0x21545c582b115eb 0x12ac3dc8849170e 0x29744e3863f0d86 0x2e16491897b0dce)) (q (w 0x2e1e0948b770fb1 0x21644f68b851099 0x2a6c0b387f8970b 0x10c425b83f109e6) (w 0x2dd44e386e712f6 0x59e1d38a5d1246 0x1b9c4bd8af509e5 0x2bd652e8923138e)))) (q (q (q (w 0x2e2e2b1839f0965 0x2e3604e85030862 0x4460888b8510b5 0x177c3ec833d0c79) (w 0x14b456d86150332 0x16f42db826904ce 0x13bc20384130f2e 0x265c54b897b1222)) (q (w 0x29825c2c85b1246 0x99c56d4b8f971a 0x2e4e0ce87b89723 0x13bc20684090e59) (w 0x2e560ce835a8e5b 0x2bba5cbc9b70c5d 0xd442b8b998bc2 0x7c430b4b9b8ade))) (q (q (w 0x13f25cec5390b5e 0xa6c2e686170a5e 0x1c6c5ce81bd052e 0x18cc2be857b0dbe) (w 0x27ac25384a30c5e 0x2c043a98911136e 0x17844cb8a5d1572 0xb4c15e4b9d8822)) (q (w 0x24240de80af016a 0x15f41be81eb03a6 0x16a42d787250a2e 0x1a2c38d852f09fe) (w 0x12d434186df10a2 0x129c25183a1171a 0x1aac52c89c713d6 0x297455c8b01153a))))) (q (q (q (q (w 0x2e6c208863f132e 0x2e7442b809d0862 0x213c423881510aa 0x18ba5cfc85910a6) (w 0x17845ce8ba18ae2 0x4425d1ca5d136e 0x21645d184af07ca 0x2e8e4278847102a)) (q (w 0x23ea5d2c17f09e5 0x2e945d14b7b96f6 0x2e8e208892312f6 0x124c24580c108bd) (w 0x2ea60c786a6974f 0x4442f08bab8c66 0x2eb642c8a5d136e 0x1602158c5870561))) (q (q (w 0x2ebe31786330462 0x1cf4158885b0bc2 0x2eb427984090d96 0x21541f28847109e) (w 0x29744db863f0d86 0x216425184a713da 0x5c59742b190a6 0x1fe40948ad502da)) (q (w 0x1e5c0d381a50fb2 0x213c0bf84f30826 0x1cf42c041a5902a 0xfd4038864e8b03) (w 0x122c3fc8373026a 0x1b9c40a88471536 0x248c37f83a7096e 0x1b445ba843f0862)))) (q (q (q (w 0x69415881670812 0x129c25184ab0f72 0x12bc423884f13da 0x25ec37f86791746) (w 0x2e120d2c8591246 0x290a158c85b0b0e 0x1cf630a862f0a5a 0x265c48882b10bc2)) (q (w 0x13bc2038a5d136e 0x6f2158c92312f6 0x18cc14d81f50af2 0x2a5436f86150c5e) (w 0x2dd439684370bc2 0x103420482b110a6 0x24444db81a509de 0x248c4cb8a5d12f6))) (q (q (w 0x216440a8847109e 0x2bc20d2cba310aa 0x1b141af42b19536 0x21141a28a110c2e) (w 0x3fc0f046c58642 0x442597c02b0e5b 0xf94491897b174a 0x44642a8411095e)) (q (w 0x1ee44f68167173d 0x215420888590956 0x1bb422141118222 0x12dc1b687f90262) (w 0x10c44e384091536 0xe9c5ba8a5d02ce 0x214a0b3c847109e 0x12ac3dc8167006a)))))) (q (q (q (q (q (w 0x215c253849d0946 0xdc42148ad28887 0x1bb604e8b8f0892 0x59c429893710ad) (w 0x127425184ab0f72 0x27b40888443094e 0xfba088c859034a 0x2c020b3c3f1070a)) (q (w 0xd442b43858222 0x18bc2c9885a8887 0x15bc230846506e2 0x2dc20684091702) (w 0x26dc4bd84b709de 0x2dd452e8923138e 0x213c2218853074e 0x1bb2221c477108e))) (q (q (w 0x215c52e8a97138e 0x4441c288550886 0x2dcc30a46ed834a 0x10342048b8108ca) (w 0x12dc27780b7080e 0x248c48889c712f6 0xe9c5ba899714ba 0x11dc22186ed10a6)) (q (w 0x69442c8847109e 0xe161c288550222 0xfd2221c5031669 0x1bb61bd8485002e) (w 0xe6c218809d10ad 0x156c1bc81ca926f 0x190401e804307ea 0x1b7c4dc871b0dda)))) (q (q (q (w 0x12dc277840d0812 0x271c39a86e712f6 0x265c52e89231356 0x10cc49b8853074e) (w 0xe14425839b0876 0x69440a8847109e 0x63c4c341118222 0xe162818562834b)) (q (w 0xe6e30d829f0be1 0x24de2fd84490bad 0x193a1cdc39b0c29 0xfcc1f78041002e) (w 0x1214059844496e7 0x2dcc3774b858902 0x120424280b3088a 0x265c488853a971f))) (q (q (w 0x2e7e3938b848a77 0x2e8e1b8844d0139 0x11025d6c4310bad 0x2ec62e685cb0172) (w 0x158a5d9c4510139 0xeca5dac5890776 0xece1f983ef0082 0x2c9c08280fd15c9)) (q (w 0x2c9e22989d695cb 0x2d1606c80fb1689 0x2b7a5dbc5431721 0x2b045dcc85b0992) (w 0x2a5c48889b712f6 0x21644cb8a5d1246 0x2b064258111109a 0x2e8a5ddc6510e61))))) (q (q (q (q (w 0x2ef601a83850776 0x2efe4288857109a 0x1cc42bc829b0ca1 0x18bc319861503ea) (w 0x265c488893f0a76 0xd6229dca5d136e 0x6f4170861b03e6 0xf9c2aa862d0af2)) (q (w 0x1c6c37581cb170a 0x17b42f586df1372 0x213c5df88530a76 0x44442c8815108e) (w 0x1b0c5608b011096 0x265c48889ab0c7e 0x10242068a5d0e6a 0x14ee491897b09de))) (q (q (w 0x26dc49f83550c65 0x17ac5cf4bbf94ba 0x213c29d8379177e 0x212c0888859108e) (w 0x265c4d58a971582 0x25ec2778409081a 0x261c508453b9246 0x14ec5dc4987831e)) (q (w 0x14ee088884d152e 0x122a4c3c9870c31 0x11445d98abf0a3a 0x2b0404e85049583) (w 0x178442b84510bae 0x2a5c3158bbf0bbe 0x248c4bd84ef080e 0x2c0442a8a971772)))) (q (q (q (w 0x444426853b10b2 0x18cc4bb84f08a77 0xc9c13b8a1e92ef 0x52c0a987d9108a) (w 0xf1442184bf0246 0x123c57989d701fe 0x178425587b90d9e 0x2ebc3a78bb0943f)) (q (w 0x1c6c39f86eb09fa 0xdc239fc6df1372 0x287c223873f0796 0x129c423884f0a9e) (w 0x167c42684a3093a 0x1f6239fc5130bc2 0xdc432084c3024a 0xfd401c8a8d00e2))) (q (q (w 0xdcc4eb87f90246 0x122c5798a9b168a 0x205442386cf091e 0x1b12092c4ab0f72) (w 0x244431f86c30bc2 0x15440b384ed132e 0x26e436a86eb1762 0x18cc2b785770d06)) (q (w 0x1d4c4db86e70c5e 0x214c4cb8a5d1246 0x211c42785130e7e 0x1784251849d094e) (w 0x12ec50f416790ae 0x1784317856f0ac6 0x15dc3938bb08d8b 0x18bc362885309f6))))))) (q (q (q (q (q (q (w 0x265c52e8753136e 0x17840b388510a0e 0x2134423884f10ae 0x59e251849d094e) (w 0x13cc0b783e90249 0x2a6c3fc848f01b2 0x26e40c784ab0f72 0x211c427862f0aee)) (q (w 0x2a6c3fc84a3094e 0x18fc33d84ab0f72 0x25ec3738a5d136e 0x2b442ed41259246) (w 0x214c09285df0c22 0x36407f88431766 0x27b40b38451091e 0x12ac3dc8111109a))) (q (q (w 0x2aca092c8590a76 0x172c2e68bb10172 0x146c01c860f03a2 0xdcc4eb88430a2a) (w 0x123c2458af301fe 0x127440a88470d9e 0x59e25587b90946 0x444362ca351099)) (q (w 0x496092872790b6 0x2e7439fca3510b5 0x2054423884f0a9e 0x215442c8111109a) (w 0x2e8250fc857024a 0x3ec5784ac18bc2 0x214c560872695a3 0x29744db8857143e)))) (q (q (q (w 0x1c9e42c812510aa 0x1f6450fc14b14a9 0x1fe447d8185073e 0x122c54d8ae506e6) (w 0x13cc3938451091e 0x104449186e712f6 0x21344f6812510aa 0x14ec25587b90222)) (q (w 0xd41c2411190b2 0x14ee03786c6824b 0x140c1c283d70175 0x2e761c684928e4f) (w 0xd7a5cfc98102d5 0x3d44eb4ba18d72 0x33c0644baf81fa 0x95c17089629763))) (q (q (w 0x154e2a983029773 0x12025dfc0eb1211 0x18443194bc186f2 0x12cc0988bbe9787) (w 0x21425dfc4b5090e 0x95c1ac4bc59226 0x17b42f58b5d05c2 0x16a25e3c6350c66)) (q (w 0x102e2058bc98af6 0x1cf25e5c0d916c9 0x12d239ec9b71222 0xb3c1ad4bcd9796) (w 0x29925e7c6230d4e 0x81c1814bd18986 0x210c2b782770aca 0xd241a68749108a))))) (q (q (q (q (w 0x29744c787f90d4e 0x131c261837097a7 0x2f5e2838bd297ab 0x2f660cc8bd50fb1) (w 0x158c2b683df168d 0x2f6e2ef8620968f 0x26dc1ad8633059e 0x13cc38b870f0d86)) (q (w 0x83a4c1c983080e 0x2e72348c67f0d22 0x15044c14bdd820a 0x2f7e20886a09307) (w 0x26e25f0c1fd0c4d 0xc125f1c3b30db2 0x21144218277063e 0x13ca5f2c349069a))) (q (q (w 0x2d5429e4be78332 0x2fa601781e096ab 0x14925bec34916f9 0x24f25f4c52717d2) (w 0x2be442a4beb873a 0x2f3a5f6c4070822 0x18cc2ef863f0d86 0x2fbe52e89b70d4e)) (q (w 0x2fc642d811117b2 0x1044491897b17cd 0xd6c167862297cf 0x213451a8bf097e7) (w 0x189c1638be897e3 0x10b2163c527161e 0x16e42db81fd1722 0x162421485b697eb)))) (q (q (q (w 0x10f4072848697ef 0x240f182cc97f3 0x182422e8547054e 0xbac311862708de) (w 0x36407687b91086 0xde42408487093e 0x78e21888511096 0x14ea22ec5890ac5)) (q (w 0xfd421a840d0812 0x1bb45fc848107de 0x14410e453b86f2 0x2fee23c85ca8ddb) (w 0x13ba5fec4530915 0x1bc5c14bff892e 0x2fe429d83f5092e 0x14ee204840d06f2))) (q (q (w 0x63c4c18bd113a5 0x274e088854110b6 0x2c7c5c1c47114c9 0xc4c3764bd18a82) (w 0x158c2b684bf0b16 0x212c0f1853b073e 0x215c40a8847109e 0x1c7a0f1c50710a2)) (q (w 0x2ed41f281e314a2 0x265c4d581110a0e 0x2c8c4e98ab912fe 0xd6a0f1c92312f6) (w 0x1bb6190863316d2 0x2ca24d5c345108a 0x78c4e9c8550822 0x187a0f1c84d17e2)))))) (q (q (q (q (q (w 0xaa456d4a5196a6 0x30062c6837096a7 0x78e4268a3503c5 0xd6a593cb270915) (w 0x7cc5aa4c038642 0x16a42d6839d16ab 0x301e190835c980b 0x2b5405a806f0c81)) (q (w 0x9cc2e64c099252 0x1a54328820d0bd2 0x18ba34ac815109e 0x14cc34a86d10bce) (w 0x155c2d485ad0446 0x15c41d583a30a62 0x213c42a8a750822 0x1dc43a284fb108e))) (q (q (w 0x1cd44cb87531256 0xfba34ac85314ba 0xde417986e70a76 0x180c17286208a77) (w 0x74c326868c9817 0x12141d581ef003a 0x145428d8bf90b62 0x211c42783790a76)) (q (w 0x74e17984fb102a 0x30360888bed1651 0x125c36f872f0de9 0x14ec0e983a30936) (w 0x2054423884f06f2 0x36460441d389f6 0x26e41b9837d0926 0x14b41e5840d0a2a)))) (q (q (q (w 0x29941b884f30bce 0x11b40c285cb0ba2 0x2f5438f87d90862 0x29643a981d31096) (w 0x248c4cb859f0e1a 0x214427d86951256 0x2054423884f181a 0x215c088860d07ca)) (q (w 0x78c51a885b10a6 0x1b820e9cbf1109a 0x169431a41e38776 0x1924347820c8747) (w 0x265c3a985ca8a77 0x13f45be85d08d1f 0x1c6c5eb854f0a26 0x2a743a983a10dbe))) (q (q (w 0x10e4423884f132e 0x74c39c84970936 0x242234ac7f910ae 0x2efc25a837b0262) (w 0x2a7434a82f30dfe 0x10e440a884f1246 0x216c39c84970936 0x2a6a34ac85703a6)) (q (w 0x17443dc86f58862 0x2df45f784f9033a 0x265c3a987f917a6 0x216c08888570e5f) (w 0x2fd25dfc6951096 0x177c302836f166e 0x150458f8a650c4e 0x10445914b3790b6))))) (q (q (q (q (w 0x2efc1f28b3710aa 0x44449587710e1a 0x5420689089647 0x112c0c789d7062a) (w 0x86c31783710bce 0x15b4422856f0b12 0xe7c09b81310ac6 0x1c7c2188a9d096a)) (q (w 0x216c1f28815109e 0x248c37f892b0ee2 0x274c283885703a6 0x1a544258bbf1646) (w 0x1a565e6816a8bcf 0xdec2088b73090d 0x2d458f890910aa 0x13f42e585d10bbe))) (q (q (w 0x1b4421c88150a26 0x213c1d086df0e36 0xb94311437b908e 0x2c8e157860893a7) (w 0x299a59bcb0f15b5 0x2b6c5638a678466 0x177c30181fd09f2 0x2c7c2dc8627058e)) (q (w 0x2b1e21c85870a82 0x12cc24d849706f5 0x1bfc3a98739096a 0x248c4cb86e705e6) (w 0x215c0e981110872 0xf6c5fa437b8a9e 0x2c7c2db86270c06 0x4441f285870a82)))) (q (q (q (w 0x67457a87b88e73 0x1c34279817f1602 0x74c1bd884b1256 0x179c39c88550822) (w 0x151c5f085b886f7 0xcc08f47398b0e 0x161c3ba4af585de 0x2b6c1778b928eeb)) (q (w 0x14b430f86270c06 0x2efe2b7858f0b52 0x2f9c3ec84cd0175 0x104438684f3177e) (w 0x12bc283877510aa 0x74c495874507ca 0xdee08885e706f6 0x158a266c23304d5))) (q (q (w 0x71c30445e78a0e 0x15aa5e6ca710a92 0x1714321456b873e 0x215453a84110ae2) (w 0x215c0e98b75074e 0x15dc36345c590a6 0x15541be83750086 0x214427d85150ab6)) (q (w 0x1cd43c385c50a82 0x10dc21f86ff14b2 0x2dd4491899714ba 0x44440a8847109e) (w 0x74c42983a710ae 0x2fd442a45c58a5a 0x1814317856f0ae2 0x187c313836f0bbe)))))))) (q (q (q (q (q (q (q (w 0xf94495877114ca 0x216c2e288530222 0x101c32b45c586f6 0xcf419f8ada8c87) (w 0x10e41ca830e867b 0x215447d8b751602 0x205442385130a82 0x1bfc37383a70222)) (q (w 0x74c1bd88531246 0x2de45ba430f90ae 0x14541b983791096 0x2964187885109f6) (w 0xdec4298857132e 0x1fe2187c52d03a6 0x165459b4657970e 0x16a41cb8b54966f))) (q (q (w 0x215420888fb0b5a 0x211c427856f166e 0x2cc259bc5130c1a 0x21542db8525080e) (w 0xdc41e58b3716f6 0x1bfc21c84371096 0x248c5ba87450dce 0xe9c28488571256)) (q (w 0x18040e9837b10a6 0x444187861f0c06 0x1acc09e4b318b8a 0x1a4c18b866d0676) (w 0x9b417f8845041a 0x10c30f85df0b9a 0x156c09182070452 0x1cd421f84b70aaa)))) (q (q (q (w 0x29745ba86ff0ea6 0x214427d8923132e 0x4442e2830f1662 0xdec42983a710ae) (w 0x10dc59241d383a6 0xc3e20385be841b 0x297218bc19d09e9 0x10e45e0433b8ea2)) (q (w 0x101c2de437b8f12 0x1e262fc89d28b8b 0x104c2de82670f2d 0x2c3c5f449d3880e) (w 0x2cc622b85dc964b 0x13ca4c1c3211305 0x165c56d4b3794fa 0x270c4c48b7a96ab))) (q (q (w 0x2dee2b7863c96f3 0x14f219ec33d15bd 0xa3a1b5c5ef06d6 0xa8c06182c30622) (w 0x175c2b88b6c8587 0x2fb42a0851d10aa 0x214c1f2852d0e3e 0xdc2188c48b10b6)) (q (w 0x2db657c8adf87b6 0xbac3dc849f062d 0x2f062088b5e862f 0x13bc31784071485) (w 0x24ac521c70d0ee2 0x21542a08b1f0bbe 0x2e325ebc1111602 0x2f042d488530ade))))) (q (q (q (q (w 0x21543a286ff0822 0x14b42a0892b1246 0xfba5f0c1d30222 0x2dc5c0840d072a) (w 0x2dd42bb878708c6 0x15bc5c68853074e 0x1bfc30f85df0c5e 0x24ac49187710dce)) (q (w 0x74c2e18847109e 0x2f5e5f08bd70222 0x214c2828bad16e9 0xb144a8884297cf) (w 0x2b6c1768b92858b 0x216c5eb85489727 0x16f22a4c111150e 0x13cc5c9823307b6))) (q (q (w 0x15a427c851507ce 0x12cc1b8839f0ac6 0x27401a84310892 0x188c543854917ce) (w 0x1c34425811103a6 0x296449186ff1256 0x216c5eb8851132e 0x174c5c543e78a5a)) (q (w 0x2e2e04e85498862 0x214c5ba84310e3d 0x177c317856f1716 0x212c0e983e507ce) (w 0x248c37f892b0ee2 0x15221f3c85b17ae 0x214c2b789230dfe 0x1dc42ef862f0ae2)))) (q (q (q (w 0x214c04e81d31256 0x187c2ef862f0ae2 0x1dc408881d307ce 0x74a2a4c85b1256) (w 0xe545c04bd79716 0x2fb627783ef08c6 0x17043cb81fd1721 0x2fb45c8c4070826)) (q (w 0x2dd42bb8787016e 0x21545eb8853074e 0x17e4317856f0a92 0xf9c30f86270bbe) (w 0x1c343b886e70dfe 0x211c427892b1246 0x216c08881d30b86 0x125c1d086de87cf))) (q (q (w 0x10c424084b30936 0x153c27f85d70e36 0x1b1a2a4c4f90b86 0x1034204803d0032) (w 0x1e1c1fa84330876 0x1b9c1d38b750dc6 0x2fb61bc89230dfe 0x177c317856f1715)) (q (w 0x14645f688530a92 0x1bfc52c83790a2a 0x265c428877105e6 0x14b45f0892b1246) (w 0x74c40a8847109e 0x2e2e30f81108a93 0x177c317856f17ad 0x24ac3b885491716)))))) (q (q (q (q (q (w 0x79a5ebc9230dfe 0x15bc52185b708f2 0x15c442a87710c5e 0x2f5c42983a716ea) (w 0x1b9c5c585df0c5e 0x152449589230ee2 0xc420f3c85b07ce 0x2132188c4511766)) (q (w 0x74c0f383e79766 0x177413682c48a93 0x15c442a8b6d0a0a 0xb3c317854910a6) (w 0x187c31385df0bee 0x114424780d90622 0x79c426885b0222 0xb16495877103a6))) (q (q (w 0x2e8c1bc8ab51769 0xc46296854110a2 0xecc1bc8bbd10a1 0x2ffc24d86cb0dba) (w 0x21542088b010816 0x211c427854f0622 0x79c426885b0222 0x24ac3a2870d03a6)) (q (w 0x265c52c89230dce 0xc4629682c51096 0x2dcc19584ed06b5 0x210c0e780e70ca2) (w 0x88436887b905d6 0x126c24b849f0796 0x1204243837115b6 0xb3c218844d0546)))) (q (q (q (w 0x213c31185d70bb2 0x216c0888815108e 0xde40e981e7109a 0x15444e983ee8817) (w 0x17e43178adb0ade 0x145428c840b0bbe 0x151c428850506f2 0x214c5e088550a82)) (q (w 0x74c088852d0622 0x1dc43a286b910b6 0x248c17986e71256 0xb14425899714b2) (w 0xdcc1bc8bc48623 0x18bc2bd8be28817 0x2ffc24d861f0bbe 0x211c42784111602))) (q (q (w 0x1c340f3885b0222 0x248c373892b0ee2 0x212c188840b0a9e 0x2e4a0f3c1d3058a) (w 0x7f427983ef14ce 0x15bc2db85b9080e 0x187c31385df0c5e 0x44420581e710aa)) (q (w 0x1dc438681d310b6 0x212c49186e71256 0x29b20f3c311058a 0x1dc442d81110ae2) (w 0x79c42983111256 0x216c5d484f283cf 0x18bc319856f1722 0x187c31385df0bf2))))) (q (q (q (q (w 0x1dc418881e710aa 0x4440e9892b0e1a 0xcf45bd41e790b6 0x1c343a284f30b52) (w 0x2a1c208892b058b 0x74c2fa861f0a5a 0x18f2188c11103ce 0x2e4c19e840b8b2a)) (q (w 0x21542a08be68a93 0x74c2fa861f0622 0x2d4a521c11103ce 0x274e2c3863d13a6) (w 0x274c51a8a431099 0x21542a4893309e6 0x17d43118a870622 0x44608881d303ce))) (q (q (w 0xb1a0e9c8390bad 0xe7c3c541e78a06 0x262424084b3058f 0x160c2004311935e) (w 0x150428e8b468f17 0x20e61df8a4f07fa 0x2ba42b883570b55 0x5e452349d390aa)) (q (w 0x120421884bf0246 0x1c5c386867b135e 0xdcc2c1806509e2 0x44442483fd0802) (w 0x290e1c3852482f3 0x12042598407058d 0x1c3417986ff09de 0x444424892b1246)))) (q (q (q (w 0x291a536c43914cf 0xe0a523c0650112 0x193c10086d706d2 0x12d400f8045015e) (w 0x262424184810966 0x7e277870d135e 0x1fe4044810113cd 0x1004032837112ae)) (q (w 0x4dc218876693cf 0xe7c1e187870966 0x1c3433d898913ce 0x44442484f10e2e) (w 0x279e11b821c8ecf 0xf0c54e8ae516c9 0x145255ac78b073e 0x2d4e1b9885109f6))) (q (q (w 0x122a5b6c3fd132a 0x2d4e218871316a6 0x2dee5b6839f153a 0x265c52c8ab510a6) (w 0x215c08888491262 0x86c3c189d69717 0xdc43bf856d0f72 0x2bfc4ca80650a0e)) (q (w 0xcb4504421b8802 0xd6c13881cf03a2 0x1ee453d8967057e 0x123c42880d9175e) (w 0xf0c25984310e26 0x4d4098821b073e 0xd2442187f90d2a 0x19ec3558989068a))))))) (q (q (q (q (w 0x1c5c38688450d86 0x211c42784f10ece 0x215c0888849102a 0x1dfe2968b8a8ecf) (w 0x15bc2c48acb10a9 0x214428383cb0ac6 0x211c42789950436 0x17244a8421b902a)) (q (w 0x3645d7851514f6 0x122c247885106e6 0xf0c54e84310e26 0xd14421821b073e) (w 0x1a541cc8137108a 0x214c55a8bef09e6 0x14b4088884916f6 0x19e4495870d0efe))) (q (q (w 0x265c52c89230dfe 0x7ac49e421b90ae 0x259e30286228eff 0x96e12d867d0d2d) (w 0x1a5e1c489490925 0x145210dc21b10b5 0x168454e89510b92 0xb2418a839f1086)) (q (w 0x214c5e98563156a 0xb3c2db88550ae2 0x1c4c28388510c4e 0x122c1b981111092) (w 0x2994237848f01b2 0x18bc2b7899714b2 0x177c42b892b0ee2 0x86e42d821b0c3e)))) (q (q (q (w 0xdc418ac60114e1 0x158c2c685870b93 0xdc24a4c9950a0e 0x1acc3ec8a7b8996) (w 0x25241cf83b7096e 0xe7c5a984b28d67 0x8ac5f5494996da 0x63c1ad835f152e)) (q (w 0xb243fc884304e2 0x10dc1e5848f16fa 0x17341b881ef0862 0x13ec1b9851b0b96) (w 0x18041678851174e 0x187c3138a430bbe 0x214c28489490a5a 0x2054423884f0d66))) (w 0x86c25781111092 0x248c37f892b0d72 0x215c4cb875314b2 0x3df))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(15,144296673138196000615835450481984007585826),(26,133606569500846),(27,101714490368134),(41,114363102093451),(67,508966138500857936),(68,113810124980367),(70,16645005501),(73,6420237140058287759494),(77,13208990287230585815110),(78,133606435078318),(93,8707921672962785788108),(136,11677712463),(140,100616991907901),(146,1094503917571096750),(179,503677390357038353105453648501876542095449),(188,66196363379258399038046295),(210,12282347553),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(229,194621209362531),(233,9003105606939157643476),(234,1324114368224616454),(240,819750800968704134),(241,1139539913509396685),(242,1035927981128999046),(243,9187573052624995147950),(247,75264561463530622320099419),(251,132505111175335),(256,262466865186225991416331452422),(262,2332724719933924086383570313297926),(263,1342130966025822218),(267,1062978718233223343),(270,837765199746654346),(271,1053944578930204810),(286,11437373169657520209951),(301,277328793864097631546246447120),(318,11289668611578937106450),(319,282280554095039643588122443794),(320,11289920815357093109778),(327,837769598330101906),(328,1089973376486105234),(334,16617053857906804222971012032785301525),(344,968389380283768865),(353,12416606363),(354,8356979228115261837182263853039696),(355,114363101438023),(366,8966176068551625236614),(376,833265998635532440),(377,3514711),(378,120410080493651),(389,14631157855),(391,132506721845329),(392,1022601344229719502698173882450),(394,1139547611030405333),(395,871585050115298285863272374352),(413,3039326),(414,1139514621251878945),(437,7545947725658798511526516850327592),(438,14794739153262386675778),(443,423371354281492506),(445,34760417766588171598618703),(448,12027664488512367419398),(449,12027736546106405347334),(450,1094504467595583690),(461,931043344219167655751412547668),(465,14020088508100523819057),(468,2515288693821595292415957181939761),(471,12175256455500821782538),(472,12175328513094859710474),(473,6775141880085588885621298107613254),(499,1094503916497125466),(517,1139544862318100653),(544,12470404365078758055954),(545,76171477315286115515269330),(546,12470512453668838203410),(558,1085496717980836042),(582,968389381894381715),(614,797232803033186448),(617,16913219740),(618,72544035462844520277459032),(635,1585333594656866329),(638,194620672491619),(639,194621209395299),(640,14362468447),(642,15705358563),(643,16242229475),(644,16242262243),(664,1657386792527913033),(669,247605539200120032794440384522),(670,13282196222757367775272),(671,13282196226605859799080),(676,626472924513770006962043682849),(677,623996742093045890855978270924),(681,94904698711896048877920306),(693,1062978719843696715),(704,14610325769466728251436),(705,113811131588641),(706,13429788193594314162220),(728,396364600662482975),(738,132506990280785),(740,1139547611030405324),(755,1090000867968205002),(759,13724918087124272185396),(760,13724936101522781667380),(761,13724936103172250435636),(777,124523824041331083014701088),(799,3539038),(800,14351864145614343323654),(801,235859270680608),(802,14499438098204019736582),(803,14647012050793696149510),(804,14315123789751604543522),(805,2312442300355490579888528234397714),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,207266331394108),(810,3023169),(811,1139506373840298011),(812,3547451),(813,423370803921633306),(817,3350799),(818,3481873),(822,3318043),(823,3416349),(824,3514653),(825,3383583),(827,2547999),(828,3514655),(829,3547423),(830,14499591230488700059682),(831,14647165183078376472610),(832,14794739135668052885538),(833,14499591248083033849922),(834,3187043),(835,139104933011640),(836,3186983),(839,522480785271013458),(840,262473513392650549699564290058),(842,856740953314108936306192277530),(843,118211460325511),(844,3186995),(846,11326598117525976858630),(847,3350835),(848,6308888608),(850,3449143),(851,95665900724254),(853,3547447),(854,3383611),(855,51683154083866),(859,711649014735487006),(862,3088705),(865,3547457),(866,16979968090),(867,2028448957264014187361744988487686),(868,3187015),(869,14647165200672710262850),(870,3219787),(871,7933045803284232609881),(872,15052993570294320398402),(873,3285329),(876,3187019),(877,3318091),(879,14942313105852063088706),(880,1139539913509281994),(881,826976288808761382545797021775),(882,12322934004626561294410),(883,3514703),(884,1035908187906162790),(885,3187027),(886,14020966784797604536352),(888,1121529913986040021),(890,118208171548755),(891,6715398535692872826968),(895,3514715),(896,1736907),(899,11677417502),(901,1089951383434608754),(905,127008023134415),(906,1080944184179867760),(908,702641815480746012),(911,126458267320526),(913,1121528814205984976),(914,72544035462844519069499462),(915,8966180598543021719758),(918,64986183027920525952475270),(919,616565171888905383121242538014),(921,4612172466017593278524),(922,3416427),(923,3481963),(924,1139547611097555113),(926,1042471552487252477534620516440),(927,14698266748),(929,1116972981198831736),(931,8486466158039661658246),(932,783695061887729694),(933,1053922586415644778),(934,28412708595820633774088209),(935,3121523),(936,3416435),(937,3449203),(944,10551929453568162258970),(947,329432381613077724039401858954739835404320),(948,86441664446133808216096785),(949,837771247731761298),(950,3357640720225304567830),(951,9150548933140145455136),(953,623993417178057513059625566343),(954,9335137998015014060238),(955,113812742193233),(959,16617053857906804222948496783695994914),(960,62871780481830026556358790),(961,118211795427475),(962,10551947470165694996502),(963,190221619118106),(964,136905506611381),(965,936862535503953953),(970,232760233658150531925342208031),(987,684627416971264024),(1003,1728715),(1019,837771247530205330),(1035,1288079525166702606),(1037,819735405792378934),(1039,837749804301860922),(1041,927821796849270862),(1044,981864992377716826),(1046,37783396497502685851615326),(1048,810746350761476242),(1050,1441184320109936669),(1052,623997044103121842982836895951),(1054,132505111470256),(1056,1135006073687965820),(1117,1117010367546572857),(1146,133605361377478),(1147,111227595520068409375907920),(1148,1504246261309063238),(1149,1504264403250921542),(1150,196819561537571),(1151,1612398074985767010),(1152,3247018814125625311254),(1153,3383655),(1154,2629919),(1155,51681073430560),(1156,2028466290842674116885172300431366),(1157,86447346669393529881427990),(1158,932357836364718222),(1159,932357836364963985),(1160,3449209),(1161,1094503917638443206),(1162,188572553117728),(1163,3088737),(1164,299615645461918801333137440793),(1165,309521584070648513799190675530),(1166,8486484160886587252763),(1167,2892063),(1168,13023824671998182866958),(1169,3506270),(1170,2842718),(1171,3468397745861227175958),(1172,423355959239426062),(1173,3383390),(1174,3088478),(1175,193528073011232),(1176,6107627552),(1177,2891870),(1178,51682952740896),(1179,1139544311555875029),(1180,1080950781651853342),(1181,7933050325029493072014),(1182,2028448957264014187371642338213922),(1183,544999332895195192),(1184,3481959),(1185,1914086473058533414),(1186,4464634545523806421080),(1187,1117024664487215302),(1188,487341842902834687700838536808164980670555),(1189,132505379938511),(1190,116562259992721),(1191,9039999100585275711690),(1192,423369154989801494),(1193,113813010628679),(1194,1080949679992578107),(1195,86441664500191847218667534),(1196,2028466291749516060052333485178886),(1197,14631026783),(1198,9335169526511208890573),(1199,1094477525801844870),(1200,1396182408629731366),(1201,1441220604195176496),(1202,8892366588004559020166),(1203,136903493353653),(1204,20106703344301110340738612848971055138),(1205,51681073496096),(1206,2629947),(1207,4611951761595084128287),(1208,1139543212648366288),(1209,1139547611231568050),(1210,1139543212648317130),(1211,4612208487667115458592),(1212,37783212025550099502784541),(1213,3514721),(1214,2892097),(1215,3481935),(1216,157786227474464),(1217,75264524642054433837375520),(1218,119861130018911),(1219,13872735236292984111137),(1220,3383643),(1221,190771576307744),(1222,2842939),(1223,3416379),(1224,2580767),(1225,1134987379708313724),(1226,1040449725382910154),(1227,3440734),(1228,76473561187213487377203288),(1229,11678244918),(1230,117661569892447),(1231,8671005660219488985293),(1232,3383607),(1233,4464634531777025081376),(1234,2629943),(1235,1414228693312036890),(1236,1292563883072208918),(1237,114859759901093869917282336),(1238,2810143),(1239,3383639),(1240,16980336852),(1241,1117010367546597430),(1242,11584825526706189361181),(1243,3416445),(1244,14315123807345938333762),(1245,1414162721943052317),(1246,120410952876179),(1247,1139547611231699122),(1248,208923651973180),(1249,3383631),(1250,2892111),(1251,3416411),(1252,139104933011688),(1253,1139543210836205744),(1254,113261375897695),(1255,138548934582331),(1256,1089973374874959933),(1257,7464521016091252175946781970645025),(1258,13208413754460270542886),(1259,95667310641286),(1260,14362591327),(1261,126454441230431),(1262,8633787858466026315806),(1263,8929278060856559296542),(1264,8929278060856559296607),(1265,711649014735487071),(1266,8670987641972487217325),(1267,1067455377946534026),(1268,8486488679886492393677),(1269,3481969),(1270,136353804566617),(1271,1135039063399211180),(1272,131955691233424),(1273,423370804324204573),(1274,1053962173599539338),(1275,3039601),(1276,1135037413930442924),(1277,9298244509318241452204),(1278,563013729122713632),(1279,3039543),(1280,15200662114420902264888),(1281,1445688469694595098),(1282,34758794281953104350126106),(1283,16616688732438838669006218255830958086),(1284,2028404384168011861222355525255174),(1285,9298275992726473170974),(1286,1117021357562339383),(1287,136349642858551),(1288,100067236061241),(1289,118211594076231),(1290,208923115102268),(1291,1711436585998639164),(1292,1711436585662636061),(1293,16309305557),(1294,1715904447336824858),(1295,8966104026352293486731),(1296,1058466322848465038),(1297,8892393606303452627088),(1298,129207784038539),(1299,1441218404903419936),(1300,1139543212648317098),(1301,13825720415),(1302,129206240657503),(1303,86871619919896),(1304,100066162106422),(1305,13651108582383788974135),(1306,2072795),(1307,11678236767),(1308,128653464518751),(1309,11585073225236054728730),(1310,133605831123122),(1311,13355960682153647882282),(1312,1950091627960090666),(1313,1044962122311327951),(1314,132506722107441),(1315,708164270802527116120000036890),(1316,9298086821201158496334),(1317,1058466323049865370),(1318,1711436585461702716),(1319,1035945575999725770),(1320,13651712138410866925650),(1321,14430077078),(1322,1094495120404332698),(1323,13577366650333239574576),(1324,3449191),(1325,1040449725315760270),(1326,3407966),(1327,118211594117267),(1328,1117025214578606288),(1329,968389382498336903),(1330,1135044011537268948),(1331,6419890326049582145618),(1332,14430118038),(1333,968389382633021643),(1334,6419984903291225702487),(1335,16711614569),(1336,136905574187238),(1337,9298244509318241714380),(1338,72544183036799307769167946),(1339,968389382498762887),(1340,67962582286409492337299852447543574538),(1341,16980213917),(1342,3023201),(1343,133605361377430),(1344,123617277192007761833295906),(1345,133605831172309),(1346,1058466322915647686),(1347,16712106153),(1348,8670879545684550647964),(1349,4929167816411778621858430310408214),(1350,120410617782426),(1351,133056142303399),(1352,1121529914053157077),(1353,309513421755047010233657466894),(1354,4612231017210527285304),(1355,6308954144),(1356,1094501717474189519),(1357,118211594150041),(1358,6107578442),(1359,134156726853715),(1360,1099011915513651410),(1361,232749654376493142173167042574),(1362,1950127361886519325),(1363,138554371817644),(1364,37782916783065481228140604),(1365,51680804995104),(1366,13356005721448725102666),(1367,1121528813870252208),(1368,72846488431799447536992288),(1369,12507189738243388162054),(1371,12765570287404728147999),(1372,3473502),(1373,68726725263420),(1374,104576031423285595509874717),(1375,1135039612953886928),(1376,14020088512500852465771),(1377,86441664356061815668711446),(1378,1040449725517127830),(1379,42041886283447405597153564729530867799),(1380,1139539913509298381),(1381,560806112165320438492809479831884768231458),(1382,1094492921112412250),(1383,7626953607247376734258221497638934),(1384,968369587665166369),(1385,11678122017),(1386,423355959239458838),(1387,1292563883072307222),(1388,193520355442719),(1389,98967724851368),(1390,1657386792527921231),(1391,1736913),(1392,134156727500883),(1393,12986931214640310984736),(1394,968369587530842145),(1395,3468397758508832350239),(1396,8855491093359290466364),(1397,423371354281426970),(1398,3121246),(1399,68727262249054),(1400,11678236705),(1401,14430126215),(1402,9187239745015581425809),(1403,824254395427995728),(1404,9298280541963685781712),(1405,1121530463809020113),(1406,1080959576470036587),(1408,62128715923535),(1409,14026522712),(1410,95668115087377),(1411,968374536876777610),(1412,423386749323591750),(1413,13208413754460270772294),(1414,136905573720243),(1415,136904701657257),(1416,1099011914909294775),(1417,1121523315976364201),(1418,1121529913046130869),(1419,119861130453138),(1420,8560329705974331457735),(1421,1044962122311319758),(1422,1040455772629418119),(1423,136905574195431),(1424,849296388080537470112052740178),(1425,1135041812513849533),(1426,9187523510829667762350),(1427,8080642287067997487238),(1428,6308888607),(1429,62870046267194771252543623),(1430,136905305669749),(1431,7932883670400454828183),(1432,1094498968963268755),(1433,68727262134332),(1434,9298276039463033012434),(1435,202866204213280),(1436,15680155844453767626766),(1437,8486466158589753516171),(1438,70730646931632093585334476),(1439,157783945576480),(1440,14020088509200169664563),(1441,8744319704671007342672),(1442,708166688654197874973787553818),(1443,1135039063265132746),(1444,76171182140359338062610634),(1445,5111766455643455185869535104852172),(1446,14430027799),(1447,103366625961301253300871193),(1448,1666466560019808338),(1450,8892398109351713554600),(1451,2271899778577775247328590166507581),(1452,2271889873848535090615370251567138),(1453,914326391666892934),(1454,20771479616325677961960456857401491490),(1455,13577366650333239771216),(1456,2068998919981883390543564107759622),(1457,9187564043226314358990),(1458,14429634643),(1459,16711614581),(1460,16711065657),(1461,1711504755987546169),(1462,7261635015195971207121345381752936),(1463,563001634427633696),(1464,4169432579003828797472),(1465,67963555842068352477073370509482319890),(1466,481936843282726991),(1467,2072733),(1468,124829523484120598442532938),(1470,95668182868019),(1471,7626953603621189809933618831360030),(1472,2312442308819152052944432278290450),(1473,1135044011738677480),(1474,6937420966373282454330931436748870),(1475,1139506369343512603),(1476,139102516527132),(1478,856727958136946414661168513115),(1479,31243321877580584061201579937868077580969868541986),(1481,9187311810307475963937),(1482,175925887434777),(1483,229256563949676),(1484,563016481593196638),(1485,8744815132516660748382),(1486,127008022642823),(1487,3468348191421851975702),(1488,226503153811488),(1489,1094503916765806766),(1490,193524851785808),(1491,1089990971021230278),(1492,95665900724257),(1493,1711463524301963297),(1494,134156727894099),(1495,968369587665166474),(1496,63475173277808086433841299),(1497,1094503916765896878),(1498,1085496717980950733),(1499,72846377854950238275879057),(1500,11806479223655571611689),(1501,13318999609771288756258),(1503,7464553207068070204574869410676769),(1504,13577366650333239771215),(1505,14020088512499107201081),(1507,63144820480378256494269469948987801634),(1508,13577366650333038248013),(1509,14429085719),(1510,76171514204273412220436692),(1511,96723253146693016312086558),(1512,1135044011537342695),(1514,1794205),(1516,14698266657),(1517,136904768422005),(1518,127008022716551),(1519,62128715849760),(1521,3724368744495445259213762556098501381221564482),(1522,11585338992043653046298),(1524,8560329705972183711912),(1529,1441288786331271200),(1531,1085496718383489169),(1532,103367400751573946060759059),(1533,111829918476946138467065927),(1534,120410953269395),(1535,1585318751720087632),(1536,139104127639764),(1537,1441220604195176480),(1538,500915584819737903048603529145222177587266),(1539,1441220604195110944),(1541,1139547610493149365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ebc1cf80790809 0x2e9c24989f1153a 0x1c4c1c385410862 0x63c397421b895e) (w 0x215c495870d09e6 0xb2642d81ef080e 0x118436486fb0959 0xdcc1ca8ba70702)) (q (w 0x1ace28b85150042 0x14b410d885109f6 0x12bc30688571092 0x2eaa10dc7b908ee) (w 0x214a37dc61f0bbe 0x265c52c82c90436 0x67442d86fb09de 0x7bc203870d09e6))) (q (q (w 0x86e088892b0ee2 0x1c4c1c3846d174d 0xdc41fb86e08593 0x2a1c2a446e1974e) (w 0x1b8430083150c46 0x14aa370c2c90a0e 0x290c2a28493165e 0x11dc35946fb870e)) (q (w 0x63c5be87f88d67 0x14b430f85df0b9a 0x1bec42884fb0d66 0x215c37088530a12) (w 0x21240ce87b90c1a 0x1d4c27784f30436 0x24ac4cb870d14b2 0x44425781ef080e)))) (q (q (q (w 0x1fc03c89d683df 0x9404480928437 0x12cc1cf84050ace 0x122c24984310896) (w 0x24c1fb85628127 0x13cc38689890127 0x159e20381111092 0x159c387856f172d)) (q (w 0xec22b3c40709e6 0x1e5a359c9b90db2 0x34c0b1819f00be 0x188c54387d91726) (w 0xdc42ef831902b2 0x48c42d862f0c6a 0x14b4528415982fe 0x1b665df85a90ac6))) (q (q (w 0x215456385870bcd 0xf3427981590db2 0x153c35983cb079e 0x215c21c8847109e) (w 0x266a0acc045073e 0x2bc3fc864101de 0xdcc032848714f2 0x211c1fe84010f16)) (q (w 0x179e0888849102a 0x14b42a08b5f10a9 0x189c18b8b248db3 0xdfc28a46d98db2) (w 0x2d430f86410a5a 0x13ec2e585d10bbe 0x174414c85f286ff 0x18041b842998b96))))) (q (q (q (q (w 0x108c397cb1f0dc3 0xa642a88c0510aa 0xdfc42886d910b6 0xdb43ad85e7080e) (w 0x14241d289b90da2 0x211c427815910a6 0x18340888849102a 0x1d1438684970936)) (q (w 0xbcc33c892b0ee2 0x1ee44cb875314b2 0x1141cf8a6d093e 0x248c37f84b3096a) (w 0x1c1a0acc8570872 0xa664218277031e 0x17442ef8623062e 0xe7c3c5437f8b96))) (q (q (w 0xcf42c7863c874b 0x160c20145e79726 0x7bc0ac884a8e0f 0x63449084f282b3) (w 0x86c0bd87970ff2 0xff4202840700ca 0x3640888849077e 0xed44978b6c83df)) (q (w 0x14b43868a59033a 0x24ac4cb87b906e2 0x214c28486fb1486 0x114c223849303de) (w 0x215c4258713070e 0x187a37dc1111092 0x28d441c89219706 0x1d845f287f89073)))) (q (q (q (w 0x12fc5ea81230fb2 0x127c5a747d9877e 0x2f3c35389c0925f 0x1c3c4db87170d86) (w 0x121c03289529337 0x10c44cd80ed02de 0xefc4d588430fb2 0x19ec36181111092)) (q (w 0x1c344d787170cb2 0x216c5ec870f136e 0x56442688570df6 0x1f645ec84f28fb3) (w 0x212441c8407146a 0x213437d84770222 0xbac59247d982b2 0x95c32848398c4e))) (q (q (w 0x1b4411585e912a7 0x15c420b85ab0c5e 0x14b42a0885515d2 0x125c24f87b91072) (w 0x2054423884f0936 0x1c343a286d90ee2 0x274a36cc8531256 0x1ee441c852d0a82)) (q (w 0x1d1436c8a97033a 0x28d442d88531256 0x215c37d87d90a12 0x12fa36cc159109a) (w 0x275c10e84530626 0x1bee34b8401009a 0x2bec3ecc47106e1 0x20e651a83dd13de)))))) (q (q (q (q (q (w 0x158c2b682370df6 0x29cc57e46fb877e 0x29942ef836f0c5e 0x266e42d88530c3e) (w 0x14541e08373164d 0x26ae34b84fb16da 0x26ac2968a351335 0x193a4e9c85710a6)) (q (w 0x1744421803904f2 0x10c407f8ae50dae 0x8424584930702 0x145428b8373072a) (w 0x1b5e4258815108e 0x177c2e58ad116c9 0x1ee436b852d0c3e 0x212c27984ef033a))) (q (q (w 0x27c65728a9693df 0x1d4c4f7840713a5 0x265c386877114b2 0x1bec42984fb1256) (w 0x213408888491096 0xefc52746fb90ae 0x27be2388afa93a7 0x15b411b883913a5)) (q (w 0x20e628383bf0ac6 0xd7454b862d17f5 0x15bc2de824f0b06 0x100c1cf8a750aaa) (w 0x14b428a837307fa 0x444424885b1336 0x24ac3b886b909f6 0x1cd44cb875314b2)))) (q (q (q (w 0x18b642b885314ba 0x169418c833d06b9 0x15bc35c82c50c7a 0x18b651a862c867b) (w 0x18b219ec92b0679 0x141c37d84771072 0x444424884d10a2 0xc5c14c85cc8c5b)) (q (w 0x14b430f86270bbe 0x13bc1bf84790a2a 0x1d4c316840709e6 0x24ac4cb870d14b2) (w 0x11dc41c885309f6 0x1b6442885070df6 0x4444248159109a 0x2d6c201415990ae))) (q (q (w 0xa661c389950d2e 0x1fe218bc71308a6 0x101c350437f82de 0x1b661df8b468c5b) (w 0xe1c14c80c10925 0x27b453642998e26 0x56414c86fb9096 0x20e642b81111092)) (q (w 0x19406c817b06fd 0x27b421c801e86ff 0x20e420382c91096 0x212440a88470a26) (w 0x21342a781590222 0x112c600401f90ae 0x2e6c4eb848f10b6 0x15b43c5804d06fe))))) (q (q (q (q (w 0x212434b84010ac6 0x1b3c4f848398222 0x12cc4eb8431091e 0x1a5c41c839f0786) (w 0x1bfc33c81111092 0x2b9424948399246 0x158c1fb83c3132b 0x101c27985a90ade)) (q (w 0x25ec08888491072 0x1bec55c89eb1246 0x7c42885070a5e 0x215c0ac885910aa) (w 0xb24424401f909a 0x1cf438842c98222 0x134200470f8e1e 0x1cf61e1856d009b))) (q (q (w 0x123c3678ae50ecd 0x216c39e89d70896 0x29842c4858706e2 0x44442488590d2e) (w 0x17842b346cf8a0e 0x216c2c380928acf 0x13cc38689890ace 0x108c3cb8371033e)) (q (w 0x141c3678407084e 0x44442488590592 0x7c37d8857109a 0x7e42b8159109a) (w 0xc5c2838b9b0ac5 0x24e0888849077e 0x1c4c249845303dd 0x7be0888849070e)))) (q (q (q (w 0x141c2978b430ac5 0x24c20381ef10a2 0xefc42c88570bc2 0x1cfc42a81111092) (w 0x2c0c0bc884a8127 0x44442483bf13da 0x564049815902f3 0x2e6442d4093803e)) (q (w 0x141c2b1856f0b0e 0x215c0ac885903de 0x444424801f077e 0x56400f81790126) (w 0x44414c8848803f 0x124c5d787b88127 0xedc22e41798956 0x67c5c3869483df))) (q (q (w 0x18542f0885b16fe 0x4444248a430a5a 0x19ec35589891222 0x13bc38b870d0e22) (w 0x101c426885710b2 0xe1c4a384270f2e 0x7c284809302b2 0x1cb2049c1111092)) (q (w 0x5e424987b9000e 0x111c38942c98956 0xa644a3842306e2 0x14ac0fd82c90126) (w 0x56442c83871486 0x444424801f0a12 0xb26536884c8127 0x4444248583152d))))))) (q (q (q (q (q (q (w 0xc5e08888490802 0x24ac3b88ac10e7d 0x1176164885310aa 0x26dc3198ad90d4d) (w 0x14b438786150eca 0x28d442d8a730bc2 0x212418b83b508ba 0x215c42582c90222)) (q (w 0x216404989ed1606 0x13c2049c01f02b2 0x1b541c042c9922e 0x178c28b86830042) (w 0x1354297841b082e 0x211c42788550e4a 0x265c52c88510222 0x11762188494862f))) (q (q (w 0xe7c02784b315ca 0x15522b3c3fd0806 0xe96530856f074a 0x212454b84ef062e) (w 0x24ac38684fb0222 0x21644288a5d0e6a 0x14bc4a4431788ee 0x1bfc088884910aa)) (q (w 0x21444cb8a591246 0x123a34ac84d10ae 0x155421884b1168a 0x2984307856f0b96) (w 0x1ee434a83a51292 0x212442683170956 0x1bfc33c84fb0222 0x265c3a98a591246)))) (q (q (q (w 0x21644288a5d0e6a 0xf044ca43a590ae 0x183c4d5469587fa 0xc5c0b384310b96) (w 0x44442483a5095e 0x265c3a98a5909f6 0x59e42b885910a2 0x10c43cb8a9b1609)) (q (w 0x183c42a85cb084e 0x12ac3dc86d70a5e 0x59c20384ef09e6 0x13ec088884908ee) (w 0x1d4c52c892b0e1a 0x215c42c8851132e 0x16ac111855682cf 0x1b7c0f681bd0aea))) (q (q (w 0x178c2f2861b0a2e 0x1354297841b082e 0x2054423884f10aa 0x24ac3b1874509f6) (w 0x297439a899714b2 0x101c383431790a2 0x11c36343a589de 0x15bc2aa8557079a)) (q (w 0x7429685350b6e 0x121428a8435087a 0xe941b9851b0902 0x2a5c2778407062e) (w 0x213c0b3884b13da 0x4444248815108e 0xbcc495870d09f6 0x1cd44cb8a591246))))) (q (q (q (q (w 0x214c42c885114ba 0x56400f809310ae 0x11e1298952803f 0x24e29b81cf0a2d) (w 0x1e2a0acc0ed02dd 0x2e320b3c84d077e 0xe7c2004317806a 0x2a7426ac21b074b)) (q (w 0x15d604e843108aa 0x444424801f07ce 0x13bc20f8797080e 0xdc21f3c8551266) (w 0x275c2f1c09d089e 0x178c10d46cf8716 0x1cf41db86cf0806 0x23fa2f1c503024a))) (q (q (w 0x160c3a484030b42 0x1c6c27f8407031e 0x213c53384330dbe 0x21242a785c3108e) (w 0x106c20b84f10222 0x59c4cb8a5909de 0x13c442d83e71096 0x107c3cb85e310a2)) (q (w 0x24cc277840710aa 0x59e0888849003e 0x1944398875f06d5 0x16a42d681f30456) (w 0x1d742f7436b8542 0x2ea457443e78dbe 0x216c0b3893309e2 0x188c54385e682cf)))) (q (q (q (w 0x178e2fa893309e2 0xe7c20280890cad 0x1c344c484b3096a 0x10c422a8acd070e) (w 0x2a641b845e78e26 0x67c14c8797084a 0x101c14c8a708daf 0x444424893309de)) (q (w 0x7c42c81670bea 0x1c3e1a48af08df7 0x4dc0b8801b0705 0x248c33c80ed0b62) (w 0x1cb628e861e8707 0xe0c3fc80830806 0x10cc2eb86830daa 0x211c4278a670862))) (q (q (w 0x106c20b84070bea 0x1e5c0d288430a26 0x211442a84ef083e 0x13c408888490e1e) (w 0x2c221c1c6c51266 0x213425d83ff06e6 0x10c4063821b14ce 0xe0c28285d70bb2)) (q (w 0x13bc203841f0f2e 0x178c37d884b1266 0x212442c81670bea 0xe0e42a801f0222) (w 0x1bfc27784070acd 0x67454545678e1a 0x41c3dc83c10ff2 0x44442480ff160e)))))) (q (q (q (q (q (w 0x101c277410781b2 0x3ac3fc45e38d2a 0x20e1b98083090a 0x16aa34ac3bf0249) (w 0x1bee0de86350456 0x24ac4918567152d 0x159e0888849070e 0x1aac4888a11159d)) (q (w 0x1c3e42187170e22 0x41c38785e309e1 0x21342288ac501b2 0x7c1c183870ace) (w 0xc5a083c1111092 0x158a18bc70d1312 0x1c1c3678035076e 0x13c427784070e7a))) (q (q (w 0x4444248503062e 0x10040418958862f 0x15541cf83ad07fa 0x1d6c0e5839b0b42) (w 0x1e5c4dc836d0d0a 0x101c20f84170836 0x1d8c179873509de 0x248c52e84330e1a)) (q (w 0xc5c4298a671256 0x170c40a8847109e 0x2124289862b10aa 0x41c362884b0222) (w 0x20e00f81670706 0x24cc27881a50ded 0x20c42a88510a5e 0x105c1f340838706)))) (q (q (q (w 0x41e317836b0542 0xa6420386d709e5 0x72e2188a9c82cf 0x1a541cf884d013a) (w 0x1dc40834125824a 0x15c4574892b0e8a 0x211c427812510a6 0x144c42a85c3102a)) (q (w 0x59c42584970936 0x444424885b1266 0x4965b284b4820f 0xc5e150846707cd) (w 0x275c1b5c3c30801 0x107c34b87970436 0x17dc2eb436d880e 0x18ba1cdc4490707))) (q (q (w 0x15d218bc635062e 0xdb42798ad3129a 0x213404e84550892 0x444424884b1766) (w 0x2132219c855003e 0xe7c1df8567953a 0x14541b9847907fa 0x1b7c2d0871b09fe)) (q (w 0x213c2038417062e 0x125c24d854f108e 0x274378845a8aeb 0x109452745e3895e) (w 0x113c54e8371073e 0x1e5c2f1809d0862 0x178e0888849033e 0x86c20084251745))))) (q (q (q (q (w 0x115c04e4695877e 0x1e5c2f1884d0d2a 0x29642ba84f3033e 0x170c49589970ee2) (w 0x2124428885910aa 0x24cc21984770222 0x7c041885b020e 0x14cc11586808aeb)) (q (w 0x17bc2d485ad0eb6 0xc5c23382a1082e 0x1d143b885310c5e 0x214c2b8892b15d2) (w 0x216c08388510aea 0x170c40a8847109e 0x41e0418855003e 0x44442485e702cd))) (q (q (w 0x7520b3c01f020e 0xa5c15e82bb01de 0x1b7c36886510d1a 0x13b420b825706b6) (w 0x1d1416286a50b56 0x24ac4cb833d0d72 0xb3c40a8847109e 0x125c24d861f0a5a)) (q (w 0x2b6c11082eb1086 0x188c24f87b905da 0x144c0b3884b150e 0x41c2fa808310aa) (w 0x17d45388859003e 0x41e00f8859020e 0x101c07d8b290ff1 0x1ee41c382990926)))) (q (q (q (w 0x212430689ed0956 0x24cc21941678222 0xb160418107093a 0x1d142d484171595) (w 0xb1442985711256 0x2054423884f10b6 0x59c428852f094e 0xb1608388550106)) (q (w 0xdc419ec3b71219 0x67c59b44338436 0xdb4219879711ee 0x212404e844908aa) (w 0x841c0436d8222 0x12cc2a887250a2e 0x1a0c36a82b10862 0x213c27985a90ae6))) (q (q (w 0x2154428852f108e 0x1bfc49587450e1a 0x4444cb8a591246 0x5bc0e880728563) (w 0x1fe442180390a32 0x36407f8baf06e6 0x14c6247848b1536 0x10c422a84d50965)) (q (w 0x1e5c36886630a62 0x101c276841f082e 0x1274423884f0562 0x21441b688530a5e) (w 0x19e442a84a70946 0x265c52c89230dfe 0x18344f684ab0f72 0x21340b381111092)))))))) (q (q (q (q (q (q (q (w 0x20c08382c5146a 0xf642db4083803e 0x1c4c2e98a42820f 0x1e020b3c541163e) (w 0xdc42b484230d2e 0x27422a8449006a 0x2624259839f0563 0x1e5c0cf84f10e1a)) (q (w 0x10c422484550866 0xb165d9809d109a 0x2b941b6c455091d 0x275a219c0790436) (w 0x10041dc8ae506da 0x1e5c1b884d58866 0x101c34b819f0736 0x2a5c495870d09de))) (q (q (w 0x7c0b382c50a0a 0xb1608888490106 0x13c20f3c54103cd 0xdcc38684030b06) (w 0x212c59084810622 0x2e8c2188311909a 0x13b60f3899f013a 0x120c0768af71085)) (q (w 0x17dc36189af179e 0x1c340cf8431109a 0x2745d183710e2e 0x109c21184ef0f2e) (w 0x44442484ed080e 0x7f45aa44ed9096 0x16dc2df8a730bf2 0x14c62a08b1f0c4e)))) (q (q (q (w 0x2b6435389c103a5 0x175a2b9c36f13d2 0x293c59d83c9089a 0x15cc2bac3710bee) (w 0x1414495870d0ee2 0x44442484ed0a62 0x7c1628b0310b6 0xf0c15842c58106)) (q (w 0x27422a869713ae 0xac604e84491296 0x154421884510acd 0xdcc1bf8515091e) (w 0x2e02276c3fd0802 0x275c25980ab08c6 0xe7c1da83b9109a 0x15bc2db852d09da))) (q (q (w 0x213c2798399062e 0x1a5c23b85c3108e 0x19e449587710e1a 0x265c52c89230dfe) (w 0xac4429816710a2 0xf2c088884910b2 0x67c26a879689db 0x444424869709da)) (q (w 0xe6e1cd837089ab 0xac4282885b09aa 0x444424885902ce 0x1354211839a89ab) (w 0x21240b382b10a0a 0xd620b3c8590222 0xb3c361835f1752 0x93c25986230e12))))) (q (q (q (q (w 0x16f442685f7073e 0x2e8c1b88a4f0862 0x79c4cf809d006a 0x193a1cdc1111092) (w 0x1a9c421813503a2 0x74c2ef86330232 0x10ec23c852d0a32 0xf6425984b70b6e)) (q (w 0x293c368884d073e 0x213c1b783cb13d2 0x125c24d8815108e 0x29642ba88511096) (w 0x248c4cb87710dfe 0xe6c29885051256 0x212442c816710b6 0x67c35041678222))) (q (q (w 0x59c20384270f2e 0x444424801f058a 0x16fa0b3c08310b2 0x11b404e42c583fa) (w 0xe6c2828a1a8737 0x17d458f842306e2 0x2a1c2a48a968737 0x18f223cc5f50c46)) (q (w 0x2b6c26ac5bd0472 0x17641b882a30b26 0x188c1588505126e 0xe6c2fa8b1f150e) (w 0x2b6c2ca84d489db 0x212c24f87b905da 0x2a1c1cd847909da 0x21640b385f50c46)))) (q (q (q (w 0x4444248083003e 0x275c013852a82cf 0xdc4224809c8737 0x1356076878488f3) (w 0x1c4c14c84491295 0xe41e586c68533 0x275c1b8801d01c6 0x31c22482bb057a)) (q (w 0x17642eb884304da 0x18d42ef86110232 0x29842b787490c5e 0x183440a8847109e) (w 0x29744db89970d4a 0x129c25184070d2e 0x1c3428284f109e6 0x212414c82b11256))) (q (q (w 0xf642a541198222 0x10cc530840109db 0x4640cf8797084e 0x212415882990c1a) (w 0x100a08cc85b0222 0xdc4367844f0736 0x27428181ef0e7a 0x293c1df83108533)) (q (w 0x27421889ed0532 0x2e8c533884c8563 0x27421882b10846 0x27b442581111092) (w 0xa94147409d8c1a 0xc4632989868563 0x175c28e810714e5 0x100435383110bbe)))))) (q (q (q (q (q (w 0x41e42d8583031e 0x1a9c2968a4506b1 0x1d8c508818f0c36 0x120437c89af0d86) (w 0x1c1c1b981070862 0x4444248a97034a 0x27430689ed1096 0x13b4530410790b6)) (q (w 0x21240838a4f034b 0x27604e860d0222 0x272083c39f0809 0x27630689ed1606) (w 0x272188c9ed152d 0x59c041801f0232 0x22432b8a46813b 0x12542288455109a))) (q (q (w 0x13c438b867b06fe 0x100c1fe804f02f2 0xdc208cc1111092 0x5e62c98505126e) (w 0x4641c38a61006a 0xd630681111092 0x112449b87130a09 0xd4211837108f2)) (q (w 0x298201ac1111092 0xc4208cc5870532 0x123201ac60d006a 0x86e201821b08aa) (w 0x86c1c3817914c1 0x2eda08cc4270232 0x16dc2de8a610bfa 0x27b421385931332)))) (q (q (q (w 0xdc40cc8b8882f3 0x1ee43cb811902f2 0x183401a819d033e 0x59c04e81111092) (w 0x186a00fc01f0106 0x14b45394035925a 0x10041b983b50a2a 0xe2c20240838806)) (q (w 0x446105855a813b 0x46606280bd1589 0x189a0b3c4310e25 0x86e2a2817985de) (w 0x13d430d85a706bd 0x24ac4bd89110d72 0x16ba14cc923132e 0x10e4241431194fa))) (q (q (w 0xe2e1e089d686ff 0x28021cdc5e11345 0x263418344339256 0x16dc31b861e88f3) (w 0x13b63018622891b 0x14c62f685eb16b9 0x6d22a4c12d0969 0x124a2a5c02b0182)) (q (w 0x1bd425a45518712 0xf4c234829c8acf 0x5740ad81f1045a 0x50e0a1881a853b) (w 0x21aa234c31f120d 0xfec25f45738ae2 0x21c224ac453092a 0x3ec3dd457585c6))))) (q (q (q (q (w 0x160e43889b30956 0x10122e9c5030ad9 0x12f65318389097a 0x21920a1c1450285) (w 0x12ac54b45e3877e 0x4bc099864e8bcf 0xb7c195835a8ca7 0xd6c14f86328caf)) (q (w 0x4d432646638656 0x10a44e546958262 0x1b161db890e8d4f 0x2c008800f1035) (w 0x1b5604584048d9f 0x149a36bc5c3151d 0xc841cd46f183ae 0x17162b785c48737))) (q (q (w 0x79237ac0910805 0x140c5a446f783f6 0x257c5984707870a 0x17e42ec470f9036) (w 0x2a7c5564725850a 0x2f4029881a8e7f 0x4a4272816c8e93 0x278c0478a368ecb)) (q (w 0x4641c384050096 0x2762025ca2b13b2 0x287208cca2b0aa2 0x1d9e2ed863504da) (w 0x1e062b48b4b0ade 0x28dc0e6824f0499 0x240c4f5851b14ae 0x286c3b8877913c2)))) (q (q (q (w 0x1e0451c8505149a 0x54c02887fd064e 0x276c4f1837307f2 0x122c57988130fa6) (w 0x2f54091804b017a 0x101c25f8471146a 0xdc4223848f101a 0x29ac4ec8a2b12b6)) (q (w 0x27641b884471456 0x28ac212842712b6 0x28ac03c84008097 0x1fc1ff43f98096) (w 0x12fc4ad44258712 0x256c2298a5f0ef3 0xfe44f1478193b2 0x28ac4ec84250f02))) (q (q (w 0x1fc20143f98096 0xb3c552407f8712 0x69404186230e52 0x11c43e981930107) (w 0x27843c18a2f17aa 0x14141da83711506 0x204c1c389db145a 0x1fc4f18403146a)) (q (w 0x28ac1fc83c10096 0x122a0c9c95b13b2 0x278c229819307f6 0xf0402589d900fe) (w 0x64e515895b07f2 0x27620d2c07f13c5 0x297c4f144258916 0x1e2e51a895a8f03))))))) (q (q (q (q (q (q (w 0x2f54399832f0fa5 0x14141b88a8313c2 0xe7c4ec838713b6 0x15c4515895b076a) (w 0x64c406878b1026 0x64e1fc8a2d1472 0x203c2288a831669 0x204c40884ab1236)) (q (w 0x27645fe81a48e67 0x28ac4ad83c10096 0x12fa025c19307f2 0x256c4f1848f017a) (w 0x276451584250712 0x177c5f98a0a8327 0x1c8436189b71432 0x69640983270e52))) (q (q (w 0x25ec20384f7145d 0x28c43bd8abf01fe 0x14bc4bc8a19101a 0x14b449088111416) (w 0xdcc40981a50a2a 0x27645ea87d3032e 0x203c025879112b6 0x1ff41b88a1b13c2)) (q (w 0x14c0a983db091e 0x144c282895b0ef2 0x64c4ec8a2b084a 0x203453887328327) (w 0x1f4c4f080830a26 0x204c5ea8a1b08e2 0xe7c28985051472 0x28bc0cd83fb07ee)))) (q (q (q (w 0x278c1da83710f06 0xe244ad81930782 0x1e4451589d9084a 0x9dc2e640838096) (w 0x6965e68a648327 0x14bc2e589f70b51 0x28da1fcc8111416 0xee420083fb8116)) (q (w 0xe244f1896506e2 0x20c22384530a26 0x109651589d912b6 0xff41e0869713c5) (w 0x252c515895b13b2 0x111c2298a2b084a 0x10964ec895b0106 0x69208cc0250231))) (q (q (w 0x27644ad8451088e 0x1e4420f83f90a26 0x28e440985710096 0x203c4f08425101a) (w 0x10c44ec895b08a2 0xf7439e404b8106 0x27641c489e306e2 0x20e5168a2b0ac6)) (q (w 0x20c54283dd06e1 0x114422385070ac6 0x256c51589d908a6 0xc9c3b34083945a) (w 0x15a43fe85070ade 0x11c402881530ada 0xf6c05e837113c6 0x12fc0918a77091e))))) (q (q (q (q (w 0x27645ea87d3145a 0x1e021fcc95b1456 0x29dc25f83f900a6 0x204c0258a2d0106) (w 0x144c4ad8a2b13b2 0x4641fd89e28097 0x19fc36e4083880a 0x256c51a804a8233)) (q (w 0x12c38988088097 0x20a1fcc9d91456 0x28ac0258809070e 0x256c4ec83f908a6) (w 0x20e1da83708097 0x256c1fc84470096 0x124a025c9d91456 0x12a1fcc48b0a96))) (q (q (w 0x2fc0dc404b89be 0x12fc2368ade87f7 0x13de153828e884b 0x100a2a5c5dd0bae) (w 0x11442ee472193ea 0x175c15385dc8e53 0xa3c2ee473388a2 0x12a399c4510e66)) (q (w 0x7ec0f0473d869e 0x124a292c5250a56 0x6743e14767870e 0xc7c0ca835c8ef3) (w 0x1e06067811c832b 0x158a3c5c73d0615 0x21223cbc56d13ce 0x14aa3dcc4dd0e7a)))) (q (q (q (w 0x22402547c3870e 0x5ee0bd804a8113 0x1402044c0890f71 0x1e2c044814d092a) (w 0x2260bd804b0f72 0x2a6c08e844701ad 0x35e16782d70f6e 0x1c2c06b81991409)) (q (w 0x1c640dd81c30e66 0x212206bc81b103e 0x137439e80d7097a 0x51c0918349069a) (w 0x2243c5817d029e 0xdcc28d40d78096 0x1cf406b884a82f7 0x1cf442540d789b6))) (q (q (w 0x1094200449589b6 0x275c1e0814f097b 0x24ec25f4501820a 0x125428088488f6f) (w 0x1e2c39e804b01ae 0x212a06bc08909ba 0x35c0a6817d0202 0x1e2c39e804b0112)) (q (w 0x5cc025408989b6 0xf7c26840d78112 0x9dc2e741738c7a 0x1e2e53484008a03) (w 0x173a40ac3db085d 0xf043db48398ea2 0x275c39e830b01ae 0x12c39e8101020a)))))) (q (q (q (q (q (w 0x41613b82ba81af 0x123c3c584530715 0x35c26c8551109a 0x2c8a06bc7b90e7a) (w 0xa4295430b8c72 0x5d406b4027804e 0x12e24a80890096 0x149a044c4070749)) (q (w 0xc9418140d78a82 0x32c0ad417584de 0x13ec2e640cb8256 0x163c19c863c8257) (w 0x2a1c3b582a31062 0x17642eb80c70c46 0xf642b6426f8bea 0x273400f43258aca))) (q (q (w 0xe9607684828717 0x220c40681270fd9 0x120e2c5856487b3 0x7a24ac0ed1545) (w 0x1e2e1a3873d8096 0x175c06386230ed6 0x290431f47b78bb2 0x2c38547b98642)) (q (w 0x2c40f4845801e 0x1ada427c011001e 0x2146008800b001e 0x14aa429c2c90c31) (w 0x140c29348558a06 0x181e238860690b3 0x216e108858f0ac9 0x23de209841f1151)))) (q (q (q (w 0xfba47fc5870b71 0x2ce438243ef874e 0x22aa382c4b306e6 0x17d431e49039492) (w 0x243e48a837e921b 0x285248ac4fb10d1 0xf7c2cc4917936e 0x246e2ef8ae08b33)) (q (w 0x42a2ccc5990c79 0x2142496c48f15e6 0x28d42684933846e 0x24ee2388b7707b6) (w 0x120a4a4c58b0ad1 0xdbc21644838422 0x254e0fe85b8885b 0x21424adc41109e5))) (q (q (w 0x19224afc26704d2 0x24ec31e46c98d92 0x25962a085b89277 0xcd630183350c79) (w 0x155411583cd0efd 0xd7c1ad84f30a2e 0x1b0c38689410e6e 0x18fc4958ab90952)) (q (w 0xbb43d98199152e 0x1c9431189df059e 0xa4c40387ff0fea 0x187c296880b0096) (w 0x118458f88090a0a 0x1f4c0ab84af09a2 0x180c51a8b77100a 0xcd42c3856f07be))))) (q (q (q (q (w 0x1dfe301861e866b 0x1ecc2e0819d0c59 0x189c31b82ef03fa 0x18b60258547150e) (w 0x1732162c5470589 0x214219dc9df0676 0xcea19ac3350c5a 0x149c3fd880904ee)) (q (w 0x189c28481f905d2 0x203c2ef85470e72 0x12c19a87fd0bea 0x127c5c042e9950e) (w 0x9dc1e980cd0732 0x5740ad84f309e2 0x25ec18285490196 0x1b0435689890cde))) (q (q (w 0x4b41ad86b90d76 0x2ddc40287d3063e 0x1fec025819d146a 0xb3c17682e50f66) (w 0x180c31188070ffe 0xcd43fe82e910a2 0x3361d384b68197 0xe42174c9b70de5)) (q (w 0xcd622f8ba70012 0x1762043c571010d 0xcee2ae87b7161a 0x15762818b110f6d) (w 0x75c147800d0f2d 0xb7442881d983b2 0x140c2eb85dd0bf2 0x18de58788508c5b)))) (q (q (q (w 0xe12337c5450a4d 0x149a4bcc3b707be 0xb74428854303b2 0xe142b68707046e) (w 0x286c1b841d98a06 0x25e628189790e0f 0x261e4bc855f0e4d 0x140c4c383bb0e0d)) (q (w 0xe3c004845a930f 0xe3422a86b6932b 0xdc41dd89949333 0x115c1e286b69337) (w 0x1c1e1928706933f 0x7624c3c503130e 0x112449b85d70bfe 0x766281836f147a))) (q (q (w 0x261c2b682190ff1 0x300459a49a38a06 0x140c1c6899903b2 0x2cd20ecc987070a) (w 0x140c1b889950b1a 0x26542818a1a932b 0xe144bc89a303b2 0x17ec3b94995930e)) (q (w 0xdbc22685d70bfe 0x126425086ca9347 0x26bc1d984810dba 0x10542d487451386) (w 0x7fc21880a30f22 0x1634406854d166a 0xf2c5da83e307ba 0x9c01189a306e2))))))))) (q (q (q (q (q (q (q (q (w 0x267458d838f0a5a 0x153c40387ff1006 0x20444bc880106e6 0x15b41c282370ade) (w 0x26542578503130e 0x295402881d88047 0x261c2b689950046 0x151449940238a06)) (q (w 0x266c58d8325070a 0x25e4281899906e2 0x9e01185f90bee 0x1514293802f0c59) (w 0x140c1c2823710a2 0xdc419283d70046 0x140c01185f90bee 0xa0c3db4027804e))) (q (q (w 0x76628180a38bb2 0x17640638b0d051d 0x1eda1f1c5030bae 0x17640ec83e30512) (w 0x9e0118503004e 0x8542b2833b0ad9 0x7662818023004e 0x764144c5f706e1)) (q (w 0x2c4c4288215064a 0x140c01180270506 0xcee192837083b3 0x17dc2fc828f05ba) (w 0x9c00680070a06 0x7643db81d90046 0xcea0ecc0230a06 0xb7628181d9147a)))) (q (q (q (w 0x17e416e82150c6d 0x8c01381d90bb2 0x16241b840238a06 0x17e40ecc54d004f) (w 0x214414185d9147a 0x86410a83850a4a 0x14ac0fd800700aa 0x85601189130a06)) (q (w 0x87406381df0d6d 0x17e439285d70bb2 0x1adc0ef821c8507 0x175c2ec80c7050a) (w 0xa142ff81d8850b 0x7ec11b88510506 0x8c48985030a56 0xd1410e41d9842a))) (q (q (w 0xb6430b41dd83ba 0x261425987031222 0x1adc4cf8455100a 0x7743fd87f903be) (w 0x17fc2fe8b350862 0xa0c14288110bbe 0x14b4281852b0392 0xe7c10a80231226)) (q (w 0x1fe20ecc1d9070a 0x7ec0ec88510422 0x8c48985030a56 0x7663af85f08047) (w 0x8e28180230e0d 0x2aaa0eec3bf0801 0x2ae210ac19d05ae 0x1f3a141c4fb1286))))) (q (q (q (q (w 0xa42142c49d093e 0xa4615385d5018e 0x200a16ec1190761 0xb2c27b433b81fe) (w 0x112424785d7017e 0x8c40742cb947a 0x10562a389fa87c7 0x12660c7819f0f21)) (q (w 0x1286436841110c1 0x58a27bc0d10241 0x13dc08d82a902ee 0x3dc40d452781a2) (w 0x11c4185454d81e6 0x3e607c854c8617 0x20c22a6c4e5156d 0x13a41d245a98022))) (q (q (w 0xdfe270837e874b 0x2af2270c2111291 0x138c37145d589c6 0x17f627587688be3) (w 0x255a316c4db17fd 0x13a45fc463789ca 0x56627481588d97 0x2e0236ec4df1245)) (q (w 0x14441f346e386ca 0x1ace1b186b287cf 0x10521bdc4e306f5 0x6842934415838a) (w 0x1c0e2878b5c8a4f 0x25a2298c50f0a61 0x13ac3ca47078a1a 0x136e26d892e89d7)))) (q (q (q (w 0x2c02392c4dd12b5 0x138c5ba476989ba 0x191c33080728f2b 0x28f430585d88cc3) (w 0x1c00481548ff3 0x244c2818b189063 0x24ce27d8516925f 0x1bda4a1c3bf0979)) (q (w 0x1eba017c02f0a42 0xf1a4a4c8af0826 0x14bc479495787aa 0x15410e495b91be) (w 0x14f24b4c5650ac6 0x22c35b453d9776 0xc942ce4979811e 0xe3c29549878aca))) (q (q (w 0x26661d3855a932b 0x1eca164c2c90c35 0x10e42e5433b8676 0x181e303840a9337) (w 0x2c00780110375 0x6d600881b4933b 0x14ea237c46f0c11 0x1a0435a499f844a)) (q (w 0x69623881a48d6b 0x2724d1c52f0c2d 0x11442eb409d811e 0x27062288af29357) (w 0x285a4e5c0470da1 0x2bb450b474f8e9e 0x12d448d8632939b 0x24ac37f87711237)))))) (q (q (q (q (q (w 0xde440049d79246 0x276e1bc8b8e93b3 0x8e40780231015 0x29524efc2770579) (w 0x1d2a4f0c05100aa 0x278e008800f0016 0x279e008800b036d 0x44007800b1045)) (q (w 0x27ae09387e49047 0x27aa4f6c54117d1 0x3743e049eb826e 0x179c3de47c181da) (w 0x65c00945e78096 0x3c008800b0e32 0x4b409b87d2832f 0x1eec06f886293e3))) (q (q (w 0x2c37440df8f82 0x2112374c00f0022 0x109c2df47c18022 0x27d607682be908b) (w 0xd6a4fbc3fb091d 0x6f2500c2d7030e 0xa7e28881ed053e 0x281607a80fd036d)) (q (w 0x28460b18061099d 0xa3a280c4390a01 0xb645554a15801a 0xbb417788229433) (w 0x28ae23c84b6943b 0x8fe11f823b0149 0x2e52516c6c3180d 0xcac5404a2f85c6)))) (q (q (q (w 0x28de20b8bc89463 0x15b21d1c3a30d41 0x129c5714a39878a 0x290e0ef8b1c9483) (w 0xa02522c01d03a9 0x81c0ba4a478162 0x292602d816282eb 0x293e324868903a9)) (q (w 0x1002528c7370aad 0x190252fc0790782 0x15043104a638266 0x137c45d896a8c43) (w 0x75c33748bb831e 0x19fc2c0466f8a06 0x19fe17686228b03 0x299e2b88a511571))) (q (q (w 0x25aa4f4c9e906e1 0x1ee2534c4df031e 0x29a440147b98096 0xc8445d4a6b8642) (w 0xedc2b44a6d9006 0x12c5994a738b12 0x188c53ac5df0642 0x29ae5368a6b059e)) (q (w 0x29b62c483bb0ad1 0x116a535ca6b10f1 0x1a8222dc5dd147a 0xd3c5354a778826) (w 0x26dc4e3891a94d7 0x29e620f84f29237 0x93253ec0e90c81 0xe643634a81840e))))) (q (q (q (q (w 0xec23580ad002e 0x13c4279863307a6 0x5740ad816d02d6 0x19c433c897b0ee2) (w 0x49c18286b10d5a 0x2e7a056c4df064e 0x23fa0adc4df026e 0x2ddc45e43d38a86)) (q (w 0x105c4e5446b94d6 0x22ee2fa88ba9517 0x176a547c0651501 0x249425a84311176) (w 0x200c4588137130a 0x26162fa8a869177 0x22f418f8a351175 0x21e423587e314d6))) (q (q (w 0x22ee23285f288d7 0x22e2344c6890c91 0x21e4136827708d6 0x49c501446b90c6) (w 0x3a401d86409407 0x49c561816d01c6 0x19e40ae822d0c92 0xb4418286b10ce2)) (q (w 0x22341ae835b05aa 0x49c43188251166 0x200c5bb87e31406 0x2ddc3f1403b8096) (w 0x21e4235803b063e 0x200c0c78a6b117a 0x57613b83768077 0x100201dc34f0075)))) (q (q (q (w 0xe5c29f422d902a 0x24a1cbc5170a36 0xec425446b89fe 0x14fe0978a628077) (w 0x38c53e47e38c92 0x209625384ee902b 0x218e2e688bb0ba1 0x1944342875f09fa)) (q (w 0x140c13748bb8c92 0x13f42f285cc84df 0xa3a27ec71b037a 0x161c2de4a03818e) (w 0x29ae06f880294c7 0x766328846703b1 0x12f248dc1371235 0x28962b68a2500a2))) (q (q (w 0x246e09b89a71235 0x12b24d3c3a70a99 0x15a2256c6830dfa 0xdc237ec2330476) (w 0xdc22cbc5bd0b2e 0x2a662cb8a7d8852 0x212a54fc05f0149 0x18f2552c03b0696)) (q (w 0x174255ac2ad0552 0xf3c2c24ab789f6 0x2af63018598879f 0xe5a560c2cf0c4d) (w 0x13c1e34ac58e62 0x2b1e16c87da809f 0x1b3a140c69d0501 0x502199c333066e))))))) (q (q (q (q (q (q (w 0x21b20a0c6470cd2 0x121a19bc6cf0a8e 0xa0234ec36106ca 0xd7a140c1b1016a) (w 0x2b3616a8acb84aa 0x2b3e0768ad70ec1 0xa5c198c6b50661 0x16462c885688d6b)) (q (w 0x502568c2d10c91 0x1642569c06f00e2 0x10443d442138426 0x16fa2c8c8f70f3e) (w 0x1e7e213854704d2 0x15d650785750f75 0x11dc06f80e10f65 0x279e00789e691ef))) (q (q (w 0x12d233fc6030cfd 0x248c56a86ff08f6 0x104449a447b952e 0x1eb416c8798941f) (w 0x2b6616c896a95af 0x1c92187c52d061d 0x1cea188c4110622 0x1e5444a473b8c82)) (q (w 0x1942570c365111e 0x2b8e1ad86d10652 0x2b663fd8ad91021 0xdda23dc13708f5) (w 0x4b43f04ae584da 0x15043134ae99142 0x22c4076886495e3 0x1d9633c87649163)))) (q (q (q (w 0x18bc31983d116ad 0x2bf6176899c95ef 0x12da54fc267153d 0x297435089c7079a) (w 0xa9e15385a895ff 0x217254fc427153d 0x199c0784b01826e 0x163c19f890c81e3)) (q (w 0x2c0e068811c8ccf 0x4f2582c05b0141 0x4f605b86470cd2 0x1e3a323c72510d9) (w 0x2092334c199033e 0x83425a478f881a 0x17e4311420d896e 0x127430d44b785da))) (q (q (w 0x11cc08d482585b2 0x2c261bc851a960f 0x22a2586c03f0c99 0x1fc2588c8a70ae2) (w 0xb644564ac7958e 0x34c0904b1390c2 0x11a60cc84689633 0x174258dc1990fc1)) (q (w 0x90258ec2770872 0x10d4363405f80be 0x10d62c987228483 0x2c8609a83ad0971) (w 0x7fe0ff823313cd 0x8ce44085d50fb9 0x2c8e2d4801108b5 0x21fc44189a3110d))))) (q (q (q (q (w 0x116e2d4845a964b 0x2c9e44486371025 0x16f2597c1851585 0x6743e54917922e) (w 0x63c0ce87b29663 0x444ce845a966f 0x1efc25588ac88b7 0x1eb4255878c9673)) (q (w 0x13c42798b390826 0x1f4425588f29673 0x6340cd87b28957 0x1e440c4878c8337) (w 0x2c4431a419b8336 0xefc3cb478d915e 0x2c462d489be8f2f 0x232a59dc58712d1))) (q (q (w 0x4dc4654b27964e 0xf6c2674b439112 0x251e1c38946968b 0x6d6007800b0369) (w 0x1f9252bc41f14ad 0x2bba5a4cac30f0a 0xeec5a34b4b8ae2 0x2d3e52688c4968f)) (q (w 0x127e3de849f10f1 0x25e25a9c5e7110d 0x6b414f40918122 0x23de15988f6853f) (w 0x15221f7c4e307dd 0x137c597497989b2 0x13962728b20965f 0x29e2520c4dd1481)))) (q (q (q (w 0x143429e4a7989b2 0x181e0e486068a7b 0x267a29dc1af0a75 0x13a424a499f835e) (w 0x13a62878580892b 0x2b226fc4df173d 0x6c450340ad830a 0x243e26c890e8b03)) (q (w 0x1e3a48dc4d91235 0x138c06644dd89ba 0x1e3e1338a98819b 0x2d1a26cc4d91665) (w 0x138c1064a07976a 0x138e27389da841b 0x2022273c23713cd 0x1a7444649d993b2))) (q (q (w 0x21e624e887893b7 0x221a45ec49d1179 0xdcc5a642c98592 0x15a412284009533) (w 0x18be381862e848b 0x22da4dac3271369 0x221a590c8eb093a 0x27ac402487990f2)) (q (w 0x6dc4c34b3393e2 0x2d360ce87bc968f 0x220c3e58321145d 0x11c42ed4a2f91da) (w 0x2d5e1a5801e96ab 0xdaa524c1a71491 0x86451c436b80f2 0x36456a833a9473)))))) (q (q (q (q (q (w 0x2d6e22485da8677 0x1f4a5aec1a702c5 0x20025afc199031e 0x63c4044b65831e) (w 0x2dd60c786b696db 0x2c360de80171619 0xb7c170822302da 0x11a45348aeb0cf2)) (q (w 0x2dee18f892315aa 0x106c23182951395 0xd6c54b8aff06ee 0x11a409686a112f2) (w 0x1bfc49586b9063e 0xc841d149cb9246 0xe8e495877116de 0x4925bec4c90fe1))) (q (q (w 0x2b5406c89230dfe 0x6c40d985d0824b 0x13602a804c96ff 0x2b2a55bc439156d) (w 0x25741b84acb85c2 0x28a411a860692bb 0x28a43fc46079676 0x6ec0db81c30372)) (q (w 0x9fe111827e8373 0x7a59dc2e104b5 0x3142ee4b81869e 0x109c1b540c38186) (w 0x1c660cc87189707 0x133a4ccc4fb1331 0x10f41204b879436 0x297e2138a5e8483)))) (q (q (q (w 0x2e264c783211235 0x2d6a5c5c10314fd 0x112424745fb8bf6 0xa2c22a85dc96b7) (w 0x2e3e223871e971b 0x2e741c6802b0a55 0x23de47b8a6a8057 0xdb20d2c1a514e1)) (q (w 0x7045a34a6b8202 0xbc42ec4b478376 0x1c7a178c623150e 0x19541ac4b918892) (w 0x2e4e025892a8cab 0x2b625a7cb4f1185 0x942494b958096 0x1e5440540298052))) (q (q (w 0x12d25cbc8051002 0x1eba5ccc04b026e 0x10c43ca4b9b80da 0x2e8e1908a4c973f) (w 0x2ce2492c9251731 0x12c60386c112f6 0x93c48b86ba9673 0xc842ba8b3906b6)) (q (w 0x2ce60148390922f 0x2e925d4c42d1689 0x67c2794ba58096 0x4dc0924bab8096) (w 0x29de53b87a0975f 0x1ea25d9c3211729 0x2ede190819f149a 0x1e9a5ddc19f0f41))))) (q (q (q (q (w 0x2f7c4624bbd833e 0x2f160c78804977f 0x2dba5e4c18f1015 0x61c3d84b6f8096) (w 0xbf617e8a4c979b 0x1bfc3b88559019a 0x2ae4491892b0e6e 0x2d3a2acc04b0ae2)) (q (w 0x12c54b4b4f8642 0x23144d3880c979f 0x12c57289d6934f 0x2e025e9c12d13af) (w 0x2d5c5894b818096 0xc844eb4bd78096 0x2f7e1278b6e97b3 0x123a5f0c5f9163d))) (q (q (w 0x2f7c2de4b9f973e 0x2f9626783db07be 0x25264a48bab0f5d 0x123c28e80f50a95) (w 0x10c44924bab8916 0x2eac38f49258096 0xbdc5d98917124a 0x245e5c084991752)) (q (w 0x16f4384824f1459 0x133c5cb83df1732 0x141438f8a1b0862 0x126455f891715f2) (w 0x228248bcba91702 0x2e0424c891714ee 0x12c00f834b0096 0x249609b89d6922f)))) (q (q (q (w 0xc8457c8a2d9766 0x133c5488a2c94ef 0x28b61908a7707b6 0x28b42828a1b17c9) (w 0x29de0258b56945b 0x2f0a516cb81145a 0x297454b8a69136e 0x9941c54ba98096)) (q (w 0xf6c1ef85bd0717 0x260c2828a1b099e 0x28b44028ba91192 0x12c48b8b810642) (w 0x16f42b78aba9307 0x15dc3714a2d8096 0x25ec09c855509ba 0x248c4eb8b970e6a))) (q (q (w 0x2a4427c881114ba 0xf6c26784611436 0xe9c40385c3145a 0x11dc132804b1016) (w 0x3fc5cf4a2d9702 0x202c59b8a2d06a2 0x260c5b2891705ee 0xd42516c3211702)) (q (w 0x2984132895f162a 0x133c1ed83df0b7a 0x63c51685051436 0x2e044c1891705ee) (w 0x245e5c08983178a 0x1c9c28183df170d 0x12c5ab8bb29307 0x103433183e6945b)))))))) (q (q (q (q (q (q (q (w 0x1b0c4db84670812 0x297426c89310d42 0x214255dc04b0c7e 0x16fc2de85470b16) (w 0x28b43068aba962b 0xc842e187ff1002 0x28b61908b81124a 0xdf411781eb1411)) (q (w 0x13e428a83590a2e 0x13bc05d860f0c22 0x15bc530840707b6 0x4ec09c85ed0c6a) (w 0x1b0c4db897b14b2 0x248c4cb89d709b2 0xc84408863f14ba 0x20243fa87ff100e))) (q (q (w 0x1e241a841398096 0x9321bec26512be 0x8440e68569009e 0x16f4428851707b6) (w 0x15bc176852d09f2 0x188c30f8a870f6e 0x26dc52c85df0c6a 0xd2c52e899709b2)) (q (w 0x13e02589831012 0x1e2426783db1629 0x13c38f835108da 0xbdc59b813906fa) (w 0x126419089171306 0x24945c08a2d16ca 0x26042fe404f8642 0x153209cc04b0826)))) (q (q (q (w 0x26dc5b5437d87d2 0x1e260258a5d14d2 0x232241ec3db1079 0x2f141908ba90f12) (w 0x13e5c0804f100a 0x11e609b84791731 0x1e2657c8a911689 0x245e1ed83df14c1)) (q (w 0x19ec4e3837d164d 0xbdc31f8a5d0d42 0x63c02588131196 0x13c5c08813115e) (w 0xdf6190878c809f 0x1fac2acc3a70ab1 0x2bb45a7478d8fda 0x1a845db8bbc924b))) (q (q (w 0x12c52e89b70b22 0x10c454d8b308b23 0x2f1a4afc7950ae2 0x20bc47088e509ba) (w 0x28ba4c0c6350a1e 0x10c440688eb1536 0x18d44c087950ae2 0x4dc1be8ae10642)) (q (w 0x2f6436189b712f6 0xbdc31f8a5d1246 0x12c02789250096 0x26061938bd2924b) (w 0x21a2acc559134d 0x10443b48b4b0c1e 0x2ce40be40878096 0x3ec0d089a78926))))) (q (q (q (q (w 0x28b617b880d145e 0x14c216ec82105b9 0x2a1e4158a2f89ba 0x2a1c29788fd145d) (w 0x10c4259836305ba 0x17b4287813b0e3e 0x2ee4025857b0afa 0x18cc0918137145a)) (q (w 0x18fc36189d70c6a 0x25ec52e89b7138e 0x12c4cb8a591246 0x3ec4d3413b8642) (w 0x48c40887cf05bb 0x275c5c4817f033a 0x12c1908a5d0746 0x134c4c1813b11d6))) (q (q (w 0x4ee492854f009e 0x1f3e16d81cf057d 0x230436d83750765 0x15f42f68727037a) (w 0x18cc1b4840f0ade 0x1b9c5dc8bc70c6a 0x297449186c3136e 0x22fc447854f0c7e)) (q (w 0x12c19088a1104e 0x249409d88c9118a 0x257c55d413b809e 0x26dc31a85c311c2) (w 0x1d2a1b4c04b14ba 0x3ec5ce817d00ea 0x15c41d1819d0f92 0x18d453581a306d2)))) (q (q (q (w 0x12c52e89b70642 0xda42ac880a86d3 0xdf4570878d0b22 0x48c09b89c7136e) (w 0x13c5ec8a5d1302 0x260c025813b0c1a 0xc84596863286d3 0xda452e89b70276)) (q (w 0x1fda09dc04b009e 0x263c48d4369817e 0x14742eb43758cea 0x11c4245837d8c3e) (w 0x1c941a78bc48747 0x2d3c3bd897b003e 0x13c46288a11306 0x1a821d9c04b0276))) (q (q (w 0xa4595440f8096 0x3ec24983910053 0x5fc5e28bbb0ef2 0x133c1ed83e1081e) (w 0x10441d9871f08da 0x13c09d88c51142 0x63c4c5854c8277 0xb5c43943b38096)) (q (w 0x964361834d06be 0x2e943e887af0e2e 0x204c0bf81a10346 0x104447383a70766) (w 0x2de20d0c8cb115e 0x3ec3e841a38096 0x1c9403a819d02fa 0x6840d1870d1292)))))) (q (q (q (q (q (w 0x29ac5ee8993028a 0x239c1d383b31026 0x22bc26989830822 0x13c09d88ed1196) (w 0x1f4409182dc8343 0x271c0bf819d096a 0x68e0258a5d0d42 0x10c40d18ae71025)) (q (w 0x22bc465871f0822 0x684027813b11da 0x60c5e6404f8096 0x68615a851a8277) (w 0x23120d1cbad0f29 0x1faa16ec8a10822 0x271c02587950a92 0x27ca1d9c04b14ba))) (q (q (w 0x22b43f087bf05c6 0x3645a443e18096 0x334218880b091e 0x29744e389f10766) (w 0xece02589230cf2 0x146e45089790fc1 0x27c44008b650249 0x2d7c1d941258096)) (q (w 0x17ea092c1250767 0xe2c35384d115ca 0xc7c4f581390f42 0x22843f288050332) (w 0x2e04027804b024a 0x2d944e588a8824b 0x228c44588210fc2 0x228209cc3b30096)))) (q (q (q (w 0x4945af8139177e 0x1772092c04b1702 0x4e6247854b017e 0x4960278b770249) (w 0xe2e02589a902d5 0xece06780f50235 0x2dec56a80b106ed 0x15664f5804b063e)) (q (w 0x12c574856707c1 0xd6c171833a87c3 0x1f4c408831f15b2 0x10c424780d9124e) (w 0x18fc4e386c3096a 0x12c4f8847714ba 0xf7c49b84d085c7 0x1fb219dc7270a06))) (q (q (w 0xf842a4872512ba 0x297449189c712f6 0x10c423684d107b6 0x23121f0c04b0e3e) (w 0x1b044bd895d0e4a 0x219418f82d906b6 0xf8445088c90fca 0x11b426883db069a)) (q (w 0x13c092833b0e3e 0x1f942ac880487c3 0x223c45f88271192 0x13c5bb83e105c6) (w 0xf860258bae85c7 0x156640084111019 0x13422b3c2df0c91 0x1c9c38f891708da))))) (q (q (q (q (w 0xea42d7457d8b0e 0x1da429784a315ba 0x1fb43f484dd0822 0x146c3f887e70fbe) (w 0x1c343a286ff0a92 0xea6025892b1246 0xf2c1d481990fc9 0x1c7c218846d09a2)) (q (w 0x153c315857d0676 0xb8e027812505c6 0xb8a1d4c07716e9 0x1572171c04f16ee) (w 0xaa4544451b8bea 0x17d417b81730fae 0x1c7c5bb846d0d0e 0xb8c34381250a36))) (q (q (w 0x1dac27b404f809e 0xcec48b4125851e 0xb8e025890682e7 0x1f4a17bc04b12d5) (w 0x4ee09d87b30322 0x1e5439a85df0e7d 0x6461d38a5d1696 0x64227bc46d0e3d)) (q (w 0x253c53841918096 0x1526209874c8a37 0x2d522aec34710f5 0x1ac09e457d88da) (w 0xfc425980cd007a 0x13cc38689c31312 0x1ae02583a70826 0x33209ec04b0a91)))) (q (q (q (w 0x1bfc20486e30262 0x1a843ca84a3094e 0x152602589310dba 0x1ff42a48789110d) (w 0x21f42e18477069e 0xd3c3fe45499102 0x13c43b8549031e 0x1526027855d068e)) (q (w 0x1b8a2c8c4311425 0x10c438245fb8946 0x1a9e025848f0926 0x15260258549003d) (w 0x1e6c0cf813d00d5 0xe9c267883d04ca 0x207443b888110ea 0x286c2698157009e))) (q (q (w 0x7c1a385490a0a 0xd1c426406b8096 0x1ae027806b10f6 0x14aa09ec347003d) (w 0x14a20efc38d03be 0x22020edc38d03b6 0x222444188770322 0x12c035804f027a)) (q (w 0x2134027855d00d7 0x11ac518406b80d6 0x128c4dc86d10d0a 0x29a43508a970812) (w 0x13741a787fd031e 0x248c4cb897b14b2 0x153c2e1885d05b2 0x21d443e8877103a))))))) (q (q (w 0x260c43f8889110e 0x4f6025804f00d6 0xd7c27f81eb0a2d 0x1b4430886851462) (w 0x128c3838af71372 0x2a5c32b8409065a 0x29643508a411752 0x63c4db897b0d72)) (q (w 0x2974491892b132e 0x21fc09e834d0ffa 0x1ac2a785c31306 0x21d443e8877103a) (w 0x167c0278889110e 0x1918096 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(15,1425502),(17,1040418382992457758),(19,132507057873108),(20,64987437370481044064665735),(21,127008761372807),(23,128106460790951),(26,544992735825428536),(27,101714490368134),(29,117660227911766),(35,15089945614031377539106),(37,95),(38,114363102224523),(39,1094494570648551483),(41,114363102093451),(47,71333560125763489681875089),(53,9298253516516556988622),(63,968388282986668167),(65,120410752016587),(67,563016481458970703),(68,113808983597131),(70,16645005501),(72,932341339932188702),(73,13208413748962376736809),(77,13208990287230585815110),(78,1040445326933483655),(81,1121530463943147701),(86,309515235402071392051897032733),(93,8707921672962785788108),(97,133605830647955),(101,9335174030106943537182),(102,1558304301049831450),(107,1121528813870399654),(111,963870386016215063),(120,118477903405421912725274630),(124,716156463526002742),(130,11437499272096421175334),(131,113812742193227),(136,13355924648406880313355),(140,12212194965348715659298),(146,460568707343608968540253733000),(149,13651113095330943262770),(156,8966135551550222188726),(157,86871888822305),(158,5111781311829993785843099083653295),(160,1825580289944514897476308764278790),(161,6715331001493094449206),(172,10551929453568162258958),(173,3357667741823068790806),(174,4243174508307478405146),(179,127008023109715),(185,42041866005991375639126249782017368220),(186,11585325462549315379253),(188,136904768299161),(189,1612398074918617126),(200,5111781311830842349586237749674159),(201,13651113095330338922551),(202,1441184319573041169),(203,6641602578040793202721),(205,86871620321313),(208,108202661326179745518772275),(209,9003105606931707551823),(210,1135044011537334502),(218,98967590600871),(219,94018043199622),(220,74962367019223544285446278),(221,124804368777350),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(229,14160715850),(233,9003105606939157643476),(234,1324114368224616454),(236,2515308503280075520234416035397666),(237,1044962121572753543),(238,1058466322915647630),(239,1040455773166362759),(240,819750800968704134),(241,1139539913509396685),(242,1035927981128999046),(243,9187573055923731357870),(247,1085496717980852429),(251,132505111175335),(255,128105185681579),(256,262466865186225991416331452422),(262,7017998479299016757760075512365062),(263,1342130966025822218),(265,1058458625931436205),(266,51680737886233),(267,1062978718233223343),(269,136904701190297),(270,837765199746654346),(271,1053944578930204810),(278,1080977723579564174),(281,856725236208822013031818412063),(286,11437373169657520209951),(287,8744693534779314937998),(288,19109680895795185690677187267669344262),(290,71335294263840300300902575),(301,277328793864097631546246447120),(311,9335174031210683621558),(318,11289668611578937106450),(319,2312442299146564760276648040136722),(320,282270278373146871828672757766),(321,4243233078744483151910),(322,136349643120727),(324,136905641320652),(327,837769598330101906),(328,134704335896755),(332,4464621024278556901408),(334,25942769221037435847080815516898551768567796441114),(335,1819518574713471015),(339,134702188298408),(344,851282596369686674),(353,12416606363),(354,1121528812326559913),(355,114363101438023),(356,614074478373506850685553410080),(357,1094498968695120058),(366,1080983771161509969),(369,4026925088),(372,3121495),(376,9187577560622265974936),(377,3514711),(378,120410080493651),(379,4026990624),(382,114852565058373784709718043),(389,16443654333),(391,132502963167313),(392,508963937799503904),(394,1139547611030405333),(395,63140865398124028221031240494364557378),(402,129207784546474),(408,2515266397298923014271456770277404),(409,6973711533059362496566),(410,73148498570861901959028942),(411,75264229273503114548084790),(413,626471110792954173839929622684),(414,1058459725644046478),(436,102266997989527),(437,1058460275534078091),(438,133605092409491),(442,86749393237969451354644511),(443,423371354281492506),(445,4243215057748501389391),(446,9187577560622601748679),(447,12618090910408166268950),(448,12027664488512367419398),(449,1121529913046376658),(450,1094504467595583690),(453,16926990787607296603275286),(459,891425031574052344718489354278),(461,37783396492985339040170016),(465,9187573050424830894290),(466,12617969311018801094687),(468,52896334436872588398477345),(471,12175256455500821782538),(472,12175328513094859710474),(473,7932820613957418115208),(487,13429788193594314154028),(489,9335137998015349260457),(492,8855274911783164182555),(496,968323951623405599),(497,1058472916629209118),(499,297140974714950986839901093940),(503,12322906976431257542726),(508,118210788909194),(509,98416425255046),(517,1139544862318100653),(519,655392),(522,9298280541963685331113),(530,120410550648986),(534,117112015798416),(537,4464621029226762141752),(538,9335174030110903369933),(544,12470404365078758055954),(545,76171477315286115515269330),(546,12470512453668838203410),(557,8966099522201434030248),(558,118210788769875),(564,51681006321693),(567,1135041812513841332),(572,3357676749573891375135),(573,3468397761256201912351),(577,1085496717980590253),(582,1139547611097530576),(586,26296202859679909463449614),(588,10604380193),(591,963872585039945786),(592,1080977172481056822),(597,1135043455740772441),(598,2434136767347830231678982132613144),(603,136905506594969),(606,986402131404865678),(614,797232803033186448),(617,16913219740),(618,86441553801713007995387935),(620,68727262109756),(621,1540278906819895321),(622,193522167308361),(623,360305564456271894),(624,1085496716369977517),(625,3813882065134531181969828853543102339344777250),(626,12765628834200420605963),(627,130304208887976),(628,277331515939561726010775109666),(629,27506272499040244306853919),(630,139104932528309),(635,126458267345102),(638,549957784193497929607120731413282958934050),(639,194621209395299),(640,111829918476942290041921591),(642,15705358563),(643,16242229475),(644,16242262243),(653,616567590663161099722824507594),(658,8523413684433464967302),(659,6678437513345541177480),(664,2535600817311215543840439949131810),(669,30225285546889652440727562),(670,297137347494716228791800496162),(671,117570471193471488694116358),(677,8966135548799832473746),(678,1558295503815794719),(680,118211392749703),(681,94904698711896048877920306),(684,1080977170870444062),(691,117270269065076169429549090),(693,1062978719843696715),(697,8633895950355312517174),(698,136351656902713),(702,16309199026),(704,2028404386284037923462673126735878),(705,9150404803113427607606),(706,13429788193594314162220),(712,118207566995527),(715,1085484072388919469),(716,9335151511563211866284),(724,98968060395688),(728,396364600662482975),(738,132502963200081),(740,1139547611030405324),(745,1094503917571096746),(746,12765628834200219279389),(753,8670902071378999722038),(755,837753101695270944),(759,13724918087124272185396),(760,100949254004974105169363023),(761,13724936103172250435636),(765,2454453842597238586166346861051922),(766,10551893412126692425745),(771,626472622208528154501192302766),(777,124523824041331083014701088),(784,1121530463808970936),(790,193519885656144),(791,63140865388220204789723465664258441250),(795,10551947470165694996494),(799,3539038),(800,14351864145614343323654),(801,235859270680608),(802,14499438098204019736582),(803,12987588791862953426976),(804,14315123789751604543522),(805,2312442300355490579888528234397714),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,123615100291544634567647238),(810,202863922315312),(811,1441220608355901472),(812,3547451),(813,423370803921633306),(816,193138594659002634868287946758),(817,1711543788650274848),(818,3481873),(819,9335174031210683146397),(820,10470162465),(822,3318043),(823,9187573052624927580329),(824,3514653),(825,3383583),(827,2547999),(828,3514655),(829,3547423),(830,14499591230488700059682),(831,139104932503705),(832,14794739135668052885538),(833,14499591248083033849922),(835,139104933011640),(836,10884029392041627942946),(839,522480785271013458),(840,262473513392650549699564290058),(842,122407096840658888262115334),(843,118211460325511),(844,3186995),(846,1540282755446235158),(847,3350835),(850,3449143),(851,7932775541672294039566),(853,3547447),(854,3383611),(855,51683154083866),(857,262473514573395310948597170186),(858,2515266397298923009767857142906908),(859,711649014735487006),(862,3088705),(865,3547457),(866,1058459725644292241),(867,2028448957264014187361744988487686),(868,12064621012759039246370),(869,12618090908207934595091),(870,3219787),(871,819754099772031030),(872,15052993570294320398402),(873,3285329),(874,932356186829086859),(875,124807925784691),(876,9298240006267967594703),(878,3506207),(879,14942313105852063088706),(880,139104933028044),(881,282280555275775397087943393298),(882,12322934004626561294410),(883,3514703),(884,1035926881885814886),(885,3187027),(886,14020966784797604536352),(888,1044962122311000233),(890,936862535235526815),(891,1049465169229701254),(893,549959450738272593770551726788949766897698),(894,129206173704365),(895,3514715),(896,1736907),(897,2535581007851665260734022372622370),(899,2454431560583041301546289728946210),(901,1089951383434608754),(903,601707171482019217629267410998),(905,127008023134415),(906,1080944184179867760),(908,702641815480746017),(911,126458267320526),(912,70730204160228680669446282),(913,1121528814205984976),(914,193521630437408),(916,1094498968963571890),(918,1121530463137849543),(919,1139547611097522380),(921,73450582456316567458594962),(922,3416427),(923,3481963),(924,1139547611097555113),(925,13466420430076284846086),(926,174),(929,1116972981198831736),(931,8486466158039661658246),(932,62871780391747587306209334),(933,1053922586415644778),(935,1670904189352304700),(936,3416435),(937,3449203),(944,10551929453568162258970),(946,15827716260403152658446),(947,127008023109782),(948,7584022607),(950,3357640720225304567830),(951,9150548933140145455136),(953,623993417178057513059625566343),(954,9335137998015014060238),(955,113812742193233),(959,139104932921525),(960,6789122481387425939603),(961,118211795427475),(962,10551947470165694996502),(963,190221619118106),(965,187),(967,132505379643537),(970,58829979664463),(971,71032730817082911062605962),(975,1121528812259319953),(987,1121530463943147702),(988,68723436568618),(992,1089970077414260850),(993,1040455773166624934),(999,11437526317883373985814),(1004,2007244),(1009,16616688732437931716369072554770653190),(1020,9298276039463032750258),(1034,117570471175457090184601610),(1035,1288079525166702606),(1037,819735405792378934),(1039,837749804301860922),(1041,927840490828922958),(1042,1693419987324821559),(1044,981864992377716826),(1046,37783396497502685851615326),(1048,837756402579759239),(1050,1441184320109936669),(1052,1878064824006098994),(1054,16174915760),(1056,1135006073687965820),(1058,1085495067438088337),(1063,837768498281513018),(1064,810742502202261534),(1065,4464634535077439012896),(1066,1094503917571063974),(1068,1094503917638443174),(1069,1139539913509036205),(1073,921139219441970303187357696050),(1084,1117010367815032890),(1112,8043744286519219970071),(1117,4125806661722910743014263376384913609589063714),(1118,1135024762164027481),(1146,133605361377478),(1147,7896026205551489114135),(1148,1504246261309063238),(1149,1504264403250921542),(1151,1139543212648366256),(1152,3247018814125625311254),(1153,9298248997517256466510),(1154,2629919),(1156,2028466290842674116885172300431366),(1157,86447346669393529881427990),(1158,1139547611231781052),(1159,4243161012903637942294),(1160,3449209),(1161,1094503917638443206),(1162,8486321992267675230262),(1164,299615645461918801333137440793),(1166,8486484160886587252763),(1167,2892063),(1168,138555177189608),(1169,3506270),(1171,3468397745861227175958),(1172,423355959239426062),(1173,3383390),(1174,7933045807683017572498),(1175,8966176093294126874830),(1176,6107627552),(1177,13208386729564038815782),(1178,51682952740896),(1179,1139544311555875029),(1180,1080950781651853342),(1181,139104060317884),(1182,2028448957264014187371642338213922),(1183,544999332895195192),(1184,3481959),(1185,1058466322848104590),(1186,4464634545523806421080),(1187,9150666051479267893455),(1189,132505379938511),(1190,116562259992721),(1192,423369154989801494),(1193,1085497268139139241),(1194,1080949679992578107),(1195,981899631557959818),(1196,2028466291749516060052333485178886),(1197,9298276032309361516649),(1198,9335169526511208923344),(1200,1396182408629731366),(1201,1441220604195176496),(1202,1121528814205984944),(1203,136903493353653),(1204,8707921672960638042284),(1206,2629947),(1207,4611951761595084128287),(1208,1139543212648366288),(1209,1139547611231568050),(1210,1139543212648317130),(1211,4612208487667115458592),(1212,1558295504352665629),(1213,3514721),(1214,2892097),(1215,3481935),(1217,9298253517067185242318),(1218,139104933011625),(1219,9298240006267967209642),(1220,3383643),(1222,2842939),(1223,3416379),(1224,2580767),(1225,1134987379708313724),(1226,8523413693231168536710),(1227,3440734),(1228,109412029908202684592807978),(1229,13651113095330339184727),(1230,124806650757288),(1231,30225396254380090508771338),(1232,3383607),(1233,13872496542763753201720),(1234,2629943),(1237,1099011914909573335),(1238,2810143),(1239,3383639),(1240,16980336852),(1241,1117010367546597430),(1242,11585118260681968443421),(1243,3416445),(1244,14315123807345938333762),(1245,1414162721943052317),(1246,120410952876179),(1247,1139547611231699122),(1248,133605361377415),(1250,2892111),(1251,3416411),(1252,139104933011688),(1253,2292159901633610199596233245589533),(1254,563016481593081916),(1255,138548934582331),(1256,1089973374874959933),(1257,8671005662968670716111),(1258,13208413754460270542886),(1260,8486430102296889712670),(1261,1540348726613663766),(1262,8633787858466026315806),(1263,11437499272096421175318),(1264,1094495120404078731),(1265,1053941280395296874),(1266,8670987641972487217325),(1267,98967590625448),(1268,8486488679886760837327),(1269,981870484633411611),(1270,75264524642109965081100456),(1271,1121528814272946385),(1272,711654509138894875),(1274,11437373169657520111647),(1275,968389380619190406),(1276,1135037413930442924),(1277,9298244509318241452204),(1278,563013729122713632),(1279,3039543),(1280,1441184869798633497),(1281,950361788171845811),(1282,968367938397724810),(1283,1135036313882026189),(1284,2028404384168011861222355525255174),(1285,9298275992726473170974),(1286,1117021357562339383),(1287,508958440845598752),(1288,5111707026057354508643886771110033),(1290,837769598330101899),(1291,1711436585998639164),(1292,544987235649716256),(1293,16309305557),(1294,9187406391946964574286),(1295,8966104026352293486731),(1296,1058466322848465038),(1297,8892393606303452627088),(1298,8670987648569691422859),(1299,1441218404903419936),(1300,1139543212648317098),(1301,28413114401664562478006298),(1304,15089999657227509891106),(1305,13651108582383788974135),(1306,2072795),(1307,1657393389933232205),(1308,1058470171944280203),(1309,11585073225236054728730),(1310,133605831123122),(1311,13355960682153647882282),(1312,1585333594590093344),(1313,1040455772629491847),(1314,1324114368224616471),(1315,11289920815357093109783),(1316,56825306493165181198278795),(1317,1058466323049865370),(1318,1711436585461702716),(1319,252569993078367505851036745734),(1320,1914089222441812010),(1321,14430077078),(1322,1094495120404332698),(1323,13577366650333239312401),(1324,3449191),(1325,1040449725315760270),(1326,3407966),(1327,1085487920612253835),(1328,1117025214578606288),(1329,1139543212648169648),(1330,1135044011537268948),(1331,4612194984015730294826),(1332,4026990623),(1334,1085496717511073962),(1335,16711614569),(1336,136905574187238),(1337,1085496716705767594),(1338,16442695739),(1339,183),(1340,1585329197348552721),(1341,16980213917),(1342,132505379938449),(1343,133605361377430),(1344,792729752825872427),(1345,133605831172309),(1346,1058466322915647686),(1349,2292159898610926742703633380810786),(1350,120410617782426),(1351,792729752825061391),(1352,1121529914053157077),(1353,309513421755047010233657466894),(1354,4612231017210527285304),(1356,14428987415),(1357,118211594150041),(1358,6107578442),(1359,72845418363038630533013646),(1360,1099011915513651410),(1361,232749654376493142173167042574),(1362,14362820694),(1363,138554371817644),(1364,37782916783065481228140604),(1365,51680804995104),(1366,13356005721448725102666),(1367,1121528813870252208),(1368,72846488431799447536992288),(1369,12507189738243388162054),(1370,139104060121269),(1371,111829881547431942942285874),(1372,3473502),(1374,76473745650166568704188588),(1375,1135039612953886928),(1376,16712007737),(1377,86441664356061815668711446),(1378,1010267275345448851108805279782),(1379,1116992773615460380),(1380,1139539913509298381),(1381,1441218403963764753),(1382,1441182120080048145),(1383,26296202859679909463449626),(1384,117269494108169190139822114),(1385,14955417426364607916704153666395979791),(1386,423355959239458838),(1387,1116992772810154000),(1389,98967724851368),(1390,1657386792527921231),(1391,1736913),(1393,3568255358670103675185909465260822270727946269),(1397,423371354281426970),(1399,68727262249054),(1400,136905372786872),(1401,14430126215),(1402,9187239745015581425809),(1403,63140865388219903370051411937302478914),(1405,1121530463809020113),(1406,9187500967539139477657),(1407,423388397919535130),(1408,6863008500583537827867),(1409,6789217058629136621718),(1410,62870046285209169762017416),(1411,959354691829022856),(1412,13208332681419566997542),(1413,13208413754460270772294),(1414,16616688715104353277841031299877453839),(1415,136904701657257),(1416,76473745663672969002844328),(1417,1117005969499996217),(1419,119861130453138),(1420,7859141725703172726920),(1421,113260167282721),(1422,111829881506892948957519927),(1423,136905574195431),(1424,1117024663345430617),(1425,73450582451812417672675496),(1426,931005871798895159290219675704),(1427,708177872841491411418101317646),(1428,6308888607),(1430,136905305669749),(1431,1288061931101593622),(1433,981871590654828571),(1434,9298276039463033012434),(1435,10604445729),(1437,2454448890835900699883448677187600),(1438,70730646931632093585334476),(1439,157783945576480),(1440,14020088509200169664563),(1441,9298140900131283918875),(1443,9298240006262598221958),(1445,563013732679901278),(1446,102264782405665),(1448,1666466560019808338),(1449,1116994972370288672),(1452,2271889873848535090615370251567138),(1453,133605092925590),(1454,56825306493165181198278796),(1455,10604478497),(1456,2068998919981883390543564107759622),(1457,9187564043226314358990),(1458,113260301500449),(1459,16711614581),(1460,16711065657),(1462,126454441230369),(1463,68723436552224),(1464,4169432579003828797472),(1465,67963555842068352477073370509482319890),(1466,711649014735487009),(1467,2072733),(1470,1139547059864403996),(1471,203417369329699),(1472,159),(1473,1085496716705276043),(1474,6937420966373282454330931436748870),(1477,1094495120404177043),(1478,1094498968694874259),(1479,1035948325248606414),(1480,1094501167718375630),(1481,413),(1482,9150404802557564420126),(1484,1558295504352665631),(1485,9297807599670978142223),(1486,127008022642823),(1488,226503153811488),(1489,1711436585461702715),(1491,1089990971021230278),(1492,563016477901586463),(1496,63475173277808086433841299),(1497,74960116142587303669530654),(1498,1085496717980950733),(1504,13577366650333239771215),(1506,119857371365409),(1507,63144820480378256494269469948987801634),(1508,128653464518689),(1509,14429085719),(1511,720928),(1512,1135044011537342695),(1514,1794205),(1515,136353266909241),(1517,136904768422005),(1519,97315168149536),(1520,1121529914053157045),(1521,3724368744495445259213762556098501381221564482),(1531,1085496718383489169),(1537,1441220604195176480),(1539,1441220604195110944),(1541,1139547610493149365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10441a68b290ff9 0x21dc0c88883027a 0x179a09ec04b009e 0x4f400f4191969a) (w 0xf5c10b413d8096 0xd1c09e421787be 0x220a09ec04b003e 0x63c41e838d8e4a)) (q (w 0xd3c2b487fd0486 0x1c7a235c3d707be 0x11ac00f451b8a36 0x24ac386804b10ee) (w 0x260c27b84cf009e 0x2aaa235c04b00d6 0xb3c1558a1102fe 0x279c2fc86230096))) (q (q (w 0x151c1868313099a 0x16dc1098569049e 0xf5c1ef83db107a 0x134c28d84cf042e) (w 0x11ac1eb83df027a 0x1ac4c184f7099e 0x13c420485fa80d7 0x2a6c3fe818f09e6)) (q (w 0x1bfc26e80cd016e 0x248c0c884310e1a 0x11dc44387951256 0x12c43b888110fa) (w 0x1c9458f8882819b 0x1ff42ea89890e1a 0x14140d1413d869e 0x4f400f41919102)))) (q (q (q (w 0x17d443d87dd0332 0x17d40c88b770096 0x21ec03585c3019a 0x7e027888110ee) (w 0x128c25386c315c5 0xb2438b825304ae 0x220c29787250622 0x21dc40e83cb02e6)) (q (w 0x664443887510fa 0x1ac19d887f0fba 0x1342066c04b009e 0x1ac19d80cd09ee) (w 0x221c42e82d9003e 0x2ddc03540cd809e 0x190c53140cd819a 0xd041ad82390d82))) (q (q (w 0x161c4868ab50632 0x6643438a71059e 0x2ddc02585f50fba 0x13c00f80cd04de) (w 0x265a00fc78b00d6 0x12c50c404f8096 0x3361a3884280d7 0x204209ec3471091)) (q (w 0x63c3fd4173831e 0x68e02586ae8323 0x7a109c99d1621 0x13dc19a401f94ee) (w 0x22b210bc01f0e3e 0x73412642c99206 0x5bc15f824f00ca 0x1b0c33d86ab06be))))) (q (q (q (q (w 0x12c429430d8096 0x5ae025816a8623 0x12020b7c04b02dd 0x12c27a43138096) (w 0xd0602584f08677 0x5c20b6c04b02d9 0x12c25a41718096 0x120602584b288d7)) (q (w 0x13ba259c04b09e5 0x12c24244b58096 0x121e0258486890b 0x184a25cc04b0971) (w 0x12c1f844cd8096 0xfce02583f287e3 0x24a21fac04b07e9 0x12c55144cf8096))) (q (q (w 0x134e0258aa889a3 0x2a5226ec04b1525 0x12c56144ef8096 0x13ce025891889e3) (w 0x24fa27ac04b12a1 0x12c416451b8096 0x1526025863e8a53 0x248a2aec04b14b9)) (q (w 0x12c55c45d58096 0x17ee0258b728bcf 0x2e12309c04b0cb5 0x12c56a463f8096) (w 0x196e0258be28c87 0xa0a342c04b1269 0x12c34742838096 0x85602582148d1f)))) (q (q (q (w 0x2bba350c04b1289 0x12c4e646af8096 0xdde02583768db7 0x299a382c04b1455) (w 0x12c23d47278096 0x1cfe0258afe88f7 0x1a723a6c04b15d5 0x12c234469d8096)) (q (w 0x576025815c88d3 0x2d2a219c04b0865 0x12c01a476b8096 0x1de602589da806b) (w 0x283a3c4c04b12ed 0x12c14c478d8096 0x1e8602589268533 0x1752025c04b1395))) (q (q (w 0xbcc24247658eca 0x37c47b87fa8f7f 0x74c2fc8b2281bf 0x162c37e85bc83a7) (w 0x1f5e12f873c8f93 0x1c123fbc2430e79 0x26b4243412d825a 0x20b6006892c8e0b)) (q (w 0x213633a89c708d5 0x10041c9882d0791 0xe7c24043938806 0x20b6036816e8793) (w 0x16bc2d682310a79 0x14241fc87c28463 0x1cf21fcc387077e 0xf041fc47c3849a)))))) (q (q (q (q (q (w 0x214e54c83f287f3 0x11ba47bc91f0965 0x23f658f8af1055a 0x1b42481cbcb0971) (w 0x5b2483c4a50952 0x24160938195120a 0x1c2a48bc0790805 0xd1414849198782)) (q (w 0x12ca148c623059a 0xf5421542cd8812 0x246e093816c868b 0x2c7a06dc0db0c9d) (w 0x2714259491f8c02 0x1c8c11d8aae9247 0x24962c589648477 0x1c3229ec1f50a79))) (q (q (w 0x215a25ac4b51726 0x249e0c7880f069e 0x152225ac49d0969 0x4dc46349298cf6) (w 0x1b0c3b88bc69257 0x24b619085491726 0x1ae249ac0791609 0xd661ac893f9726)) (q (w 0x12a4a2c9b70ab9 0x1c84202404b8332 0x25264e384808e43 0x20424a7c4390971) (w 0x1cec2c249518196 0x1cee2e189208b0b 0x279a490c3d7078d 0x2cf24afc2ef05da)))) (q (q (q (w 0x298c2de8aaf0b26 0x16cc30e863c92d7 0x9dc441461d92d6 0xb16162862692ef) (w 0x161610582090b09 0x11624c0cb1f0e3d 0x180457d4335866a 0x5e62a3817888b3)) (q (w 0x272458787390a11 0x97c42447398a8e 0x1ce4411859512ca 0xdc239ccb1f0c06) (w 0x1ce44a587230b26 0x2e4c5d04739923e 0x145416385549047 0x13c2ae8a590e6a))) (q (q (w 0x1ba44df87c109f6 0x161c4ce85a913c6 0x151c296856f0b2a 0x62c06542c7891a) (w 0xad41b9835f0dea 0x1d4c28b85150b9a 0x2e4c02786b914b2 0x188c2ef834b066e)) (q (w 0x26fc3e084fb0a5a 0x2c3a58adb0b52 0x444f3899d1452 0x1bd62cf8547001e) (w 0x1bd4167819f1045 0x1ba456d82650026 0x151c008800f0016 0xb1c2de824f091a))))) (q (q (q (q (w 0x1ba63eb85bc8017 0x11aa005c2c70016 0x19426742c78872 0x2e04065813b0726) (w 0x11b44b5848f01b2 0xb940e48a3516ee 0xdc42d986030c46 0x2c33f85870b26)) (q (w 0x187434b8ab5091a 0x180c31182a9146a 0x121a005c48d0016 0x1ce4005413b8872) (w 0xb96203840e8017 0xe4e49d84591295 0x2c213849905c9 0x11ae154862288b3))) (q (q (w 0x12362a389530c51 0x11ac5bb8197081d 0x18e42468407084e 0x19a420741978c76) (w 0x101c2138197067e 0x161c49d41978726 0x2e0cb800a8727 0x65e2b183d50175)) (q (w 0xf56005834b1091 0x36423f8491113d 0xb3c28a84f506e6 0x296430f86230a5a) (w 0x17442ef8431009e 0x1d4c45282770b9a 0x1ce41ea8861009e 0x4f443b446b8016)))) (q (q (q (w 0x4f600588ab08d6 0x31c2058339051d 0x175c2ec867f143a 0xf5434385f505e2) (w 0x13ec09e42f18016 0x153c28282f11156 0x4f639c800b114a 0x158c02a8a351241)) (q (w 0x229c178ca290b0e 0x2c6a19cc00b027a 0xb3c18c835b16ee 0xce42838687121a) (w 0x1ae409e88a70b0e 0x4f639c800b1726 0xce62d78b930e89 0x15721eac9c70ab9))) (q (q (w 0x9dc27a440b8ea2 0x11fe179848688d7 0x1752246c9450c61 0x20e42ae449185e6) (w 0x6bc0d9855a8b67 0x5c41f684868bb3 0x25fc2f343ed8972 0x18761a48802890f)) (q (w 0x29a314c4270b79 0x2a9231cc07d0062 0x1cf230ec18f0c3a 0x150c2df46398c72) (w 0x18421480a88c77 0x1bd639b85e68153 0x179a39cc5710919 0x20c200474b9282))))))) (q (q (q (q (q (q (w 0x107c25947c1929a 0xa5c058864a9007 0x1aac1ad82bb057e 0x152412b82530d86) (w 0xa5c32548399046 0x227e208833a9093 0x295a490c1c91579 0x7cc5ac495384b2)) (q (w 0x260e15a839692d7 0x2c7a4c5c2d905ed 0x265e2a08627055a 0xee01d83471095) (w 0x21ac21c83a70971 0x18d2425c86510c2 0x10436349a7928a 0x25e42a680b308c6))) (q (q (w 0x5b400b86ff0e7e 0x49c32185d50cf2 0x1b1e2078bcf0732 0xfc00b82091411) (w 0x19e4321816d060e 0x25e62ae898f0baa 0x26a624b849b0da1 0x15722f8c4870be1)) (q (w 0x96417149c3931e 0x1efe3df85d4938b 0xc844d349cb86f2 0x1abe2f086ae934f) (w 0xd6c12882550acd 0x2564189456786ba 0x27360c1883492b3 0x40e08181090e29)))) (q (q (q (w 0x221a084c6f50ab5 0x4dc44146f585b2 0xc8439c49d7918a 0x276e13b86128e73) (w 0x300a4c8c9911369 0x22524d2c9df134a 0x26d61b183670aaa 0x236c0e88a7710dd)) (q (w 0x11e18d804693c7 0x221416c806b14d2 0x1b441a7880f068e 0x20dc4698899082e) (w 0x128c253886f124e 0x1e0c38049f391de 0x1c06200804d0e16 0x160425e892b0c25))) (q (q (w 0x1c2c01c805500a2 0x81c380894d0f06 0x93c12987cd049a 0x234c44c8b7109e6) (w 0xd1c4428085124e 0x14bc16c834f101e 0x144c4f181cd11de 0x1561a5886f039e)) (q (w 0xb6449389f30531 0xd2c02a886f11de 0x3f427987cc80ab 0x249c03f8551080e) (w 0x48c1e084bc8e03 0xe2e3d0838b118e 0x2054324831b14d1 0x1e0c38580390716))))) (q (q (q (q (w 0x20dc4698899129a 0xd2c4378085124e 0xd3c4078347110a 0xdcc3a589d48717) (w 0x1f341c5870b8806 0x94c042805509e6 0x21bc16c8b7104ae 0x23bc29789270696)) (q (w 0xe2c203870a8717 0x1c04477808500aa 0xd2c43788ef05b2 0x4dc0b384b880ab) (w 0xefc18688c70e12 0x14241cf856101b2 0x236c4a38a5b0ece 0x249c47782d900aa))) (q (q (w 0x22141a5886f010a 0x167c1a7880f068e 0x271c21884b880ab 0x1e1409b86750e26) (w 0xe7c1fc80d9118e 0x2144938a5b0ece 0xd3c4078347110a 0x253418a81a482cf)) (q (w 0x1e1409b8902861b 0xc5439c88f08717 0x7741da88e306e2 0x29c42ef838b118e) (w 0x10041cf859f124e 0x15742a489c70cf6 0x167c02a8167061a 0x203c1a38885010a)))) (q (q (q (w 0x157c10f4055869e 0x59e126804d046e 0x16fc2de83870dee 0x99403f84010806) (w 0xd1c02a88e9084e 0x23c202ac0850696 0x77447184c91746 0x135409388c70fde)) (q (w 0xd3c437880f0ec2 0x300a0eec9270696 0x11ec45c421f927e 0x2e04407892707c2) (w 0xc8447884c9118e 0x249c171888513a2 0xc3626187ee846f 0x3b44a688c709e2))) (q (q (w 0x21445c81dd09aa 0x2e04407892700aa 0x6f202ac34b10de 0x1c9445541dd8636) (w 0x1c343b8867b00aa 0x1eac4938b930a92 0x221411b825910ae 0x100c017816680ab)) (q (w 0x21442286290802 0x59e213834b04ca 0x1cf211bc9290c6d 0xe2e02a88e902ce) (w 0xc741dac7e302d9 0x19ec07482d105aa 0x1524267882305c6 0x12f4229891887f3)))))) (q (q (q (q (q (w 0x231c091848f0aa2 0x3b431b816d1172 0x1524267867b01b2 0x13ce5c0880f124e) (w 0x2054182831b0c91 0x14fc568455f82d2 0x16042af864309ea 0xb8a2afc5490cb2)) (q (w 0x2b342af8251063a 0x19c0348b930d72 0x20dc469889909e6 0x13ce5c0880f124e) (w 0x19ec074853f02d9 0xc6c3248549099e 0x22641af835b04a2 0x2e04407883711a6))) (q (q (w 0xed22c0c927159a 0xfe433d80e904a2 0x22641688549099e 0x203c493883711a6) (w 0x249c56685811702 0x19449f834b10de 0x1cf41a5886f09e6 0xe2e1c587ab110a)) (q (w 0xed61e182190ad9 0xb5403780710abd 0xd741af83f9063a 0x231a1fccb930d72) (w 0xc3609b8127061a 0x1d8406c848f1171 0x19ec236830d02d6 0x2e04407886f0a92)))) (q (q (q (w 0x93c41e430d924e 0x249c5c0880f07f2 0x13ce44c88d3106e 0x7c415d82f906b5) (w 0xc341b8458183d6 0x215c1a5886f09e6 0x154474838b1156 0xefc5124055910a)) (q (w 0x3b43828158861b 0x20345e088128717 0x4ea279c80b1002 0x4ac461413b86f2) (w 0x18a6548878e8257 0x2e6237bc99109e1 0x271c4db83051682 0x18dc09b8675131e))) (q (q (w 0x1c1604284028e03 0x16fa384c49d0681 0xf94005470b8a8e 0x1ce62648b5e8017) (w 0x281a2ebc5f50bad 0x6bc34841e383c6 0x1eae063848e8d23 0x25aa3e6c1831209)) (q (w 0xd9412047e38a1a 0x16160d785848483 0x5bc33986b906b9 0x1eae05f87aa8fdf) (w 0x2594557862913f1 0xc4624e83108c53 0x1fea407c3df1219 0x25f4384483785b2))))) (q (q (q (q (w 0x1fa437c35b107b 0x2e6c409407f929a 0xda61b485da910b 0x205a1bec5f706f9) (w 0x16da1bac32106ea 0x16240cb85bd03fe 0x4dc43b4197864a 0x8720ffc8011142)) (q (w 0xa342ee45b7942a 0x104c207428d88aa 0x63c4064899831a 0x22e641b88109157) (w 0x23aa37ac6f510b9 0x300a463c86d05b2 0x238e46488db85b2 0x2222474c0f50191))) (q (q (w 0x23be4e787dd065e 0x15b2359c3cd0d65 0x23c2273c56309ce 0xc1c184832104ee) (w 0x75c131820491e3 0x21a407688089207 0xf161e28a1e920b 0x139a48cc4111105)) (q (w 0x1c2a493c503161e 0x17e4051470b84c6 0x17e612e84988147 0x18d4331822f0c91) (w 0x24ae1ae835b03e2 0x10c49fc2230d21 0xa724a3c3050606 0x2704552429d8732)))) (q (q (q (w 0x984428496b893a 0x12441bf425d84ba 0x123c290829084c3 0x3fe07f82eb0926) (w 0xa464358a2711c9 0xaae08f82ab0235 0x21ec09489f10fb9 0x21340b542eb93d6)) (q (w 0x148618f87e08923 0x2192426c18b0f31 0x261410949919602 0x261613183d28427) (w 0x60e40681830fd9 0x155232ac6550b59 0x145a4e7c3cd07a2 0x2aba0fac1f503da))) (q (q (w 0x188a28bc96507ba 0x17dc22685db0586 0xb0e1df894b084a 0x28f2061c5030185) (w 0x65a212c44913ee 0x6643d84197976a 0x13ec43f47b1833a 0x245443549d19102)) (q (w 0x278e24e8684922b 0x20320b8c92902e1 0x1fea3d4c7a90316 0xf0c36a484d909a) (w 0x27c61c9897093d7 0x3de03d80f702f9 0x20c64a18bd51061 0x22ca4f9c1370971)))))))) (q (q (q (q (q (q (q (w 0x142c45f88d31336 0x2adc40548b38a22 0xdc2469c809100a 0x116223ac62308ea) (w 0x1342b4445987ca 0x2f4525499b8786 0x13402b40bd8182 0x1e402983b900ba)) (q (w 0x103c2d289a680af 0x964411405d96de 0x2f3c30884d893ef 0x1941c549f985ee) (w 0x12742194a0786e6 0xb7c170862e9413 0x219c42f897885bf 0x6bc05882b70c5f))) (q (q (w 0xddc3218255052a 0xc845b782f70e9a 0xac404685da852b 0x51403a817c811b) (w 0x2a34144898092f3 0x5de2288a7f02ee 0x6d60da899d01ad 0x17dc24783690c45)) (q (w 0x91410e42898892 0xedc2c487c90b7a 0xb1210ec42314e6 0x1cb424542c58a8e) (w 0xda61b486248a8f 0x4e21d1c3a306e1 0xa32396c48b0a3a 0x1cb6245872d0a3a)))) (q (q (q (w 0x14fa3e4c571134d 0x283e0b7816b00d2 0x155a4fbc18b13ed 0x152508c1af0366) (w 0xc343cb4055868e 0x5860b081208f2f 0x4c432180b30971 0xfc225cc5d50dfe)) (q (w 0xfc625f839f1246 0xfc409188f702d9 0x15602a885687e3 0x37432182fb0579) (w 0x103a25fc5490d56 0x3941f648578822 0x36c48343ed8876 0x10ee518898a81b7))) (q (q (w 0xe6425182a11279 0xd6c01a86170456 0x2e4c35c804f1222 0x1b7c2518bce920f) (w 0x94420e8419037a 0x2e4c35c86571596 0xe4e1c98a62883b 0xefc1c4808f0809)) (q (w 0xe2624383ee811f 0x190c17b82fb09e9 0x248e2b786ae87df 0x62e12c818b16dd) (w 0x20b249ec691060d 0x2112416c06d10a6 0x215402a484584ca 0x203e407805490a7))))) (q (q (q (q (w 0x269a144c28906e1 0x1ca402a48558ade 0x1e6403688608e53 0x1eb403688ac9317) (w 0x285639583969427 0x24ee2c9893b0b79 0xc122eec5dd00a9 0x152191c32304e6)) (q (w 0x1aac2a4497392e6 0xdb61b680549433 0x220c4aa818305c5 0x68c3b88b40943b) (w 0x6d250fcb9306ee 0x972512c23b17c2 0xbb44b3425d831e 0x204c4b187fc92cf))) (q (q (w 0x28ae11784e8944f 0x21fa1f6c13107d9 0x2a82516c8831616 0x251a2ffc4430bfe) (w 0x28be0f8827705a2 0x15252bc5030145 0xa1c02a445188a2 0x176e2ed8054850f)) (q (w 0x1822281c50300a9 0x170c28446098b86 0x117e2e1845e8a13 0x1522fac5f500a9) (w 0x113402a44498892 0x113e2278054889b 0x15222bc45700a9 0x17dc02a445588aa)))) (q (q (q (w 0xa2e14580548bef 0x141a52aca5500a9 0x170c53245078b86 0x2996541805494bb) (w 0x152533cb3500a9 0x170c5d344438886 0x24de49b805494d7 0x152489c91300a9)) (q (w 0x28f402a4a1b9436 0x29ce2e18bd0947b 0x1520f3c1e700a9 0x23d402a4385870a) (w 0x1cce399805491eb 0x1523dbc7b700a9 0x170c185470f8e1e 0x26fe4df80548617))) (q (q (w 0x1523fcc7f900a9 0x270402a492f925e 0x26ae4d580549383 0x152486c90d00a9) (w 0x152c02a42cb8596 0x27864f080548a97 0x15253fca7f00a9 0x9bc02a46878d0e)) (q (w 0x174e2e9805484df 0x152337c66f00a9 0x2e3402a4a839542 0x181e2e18606950f) (w 0x1520dcc1b900a9 0x7c02a4a899716 0x4e609c8054803f 0x692333c66700a9)))))) (q (q (q (q (q (w 0x170c16441a58b86 0x23f62e188fc8593 0xcd222dc45b00a9 0x74c02a43358b86) (w 0x175e2eb805483a7 0x11ba4e4c9c900a9 0x216402a446f8b86 0x18a6314805490b3)) (q (w 0x1521bec37d00a9 0x84c02a43838706 0x249e49380548427 0x23c2051c0a300a9) (w 0x25ac02a48f18b86 0xf161e2805492d7 0x152161c2c300a9 0xdd402a428d851a))) (q (q (w 0x30e061805486eb 0x1520bbc17700a9 0xe8c02a408d811a 0x170e2e188b28747) (w 0x1521b4c36900a9 0x2d6c02a4425884a 0x2a465c880549167 0x152396c72d00a9)) (q (w 0xa2402a457d8afa 0x289651280548513 0x15225bc4b700a9 0x295c02a45ff8bfe) (w 0xc04111835c80ab 0xb4415b8649063a 0xc0632c86c305aa 0xbda52bc9551105)))) (q (q (q (w 0xb5c17b4a93863e 0x1ae44d089de952b 0x179c27d8a50952f 0x2a6624e88c894a3) (w 0x21fa54dc3210c61 0x24ca550c8810506 0x1943bb4aa38a5e 0x2a2e20d8a8a8eef)) (q (w 0x2aa6441878d10ed 0x1f2c43682d708d5 0x2ad63c6886c9557 0x253a55cc2cf09dd) (w 0x6743dd4abb8082 0x1eee5bb87da833b 0xd3c4214abd8332 0x1f6a568c7fb1587))) (q (q (w 0x58405041998332 0x4820b0c19902fe 0x12d44384ad582fe 0xf6c07d84750076) (w 0x11d6203817f02fa 0x11d40a280f9023d 0x5fc0b08ad50322 0x1ec40d411f8332)) (q (w 0x33c03dc19100ea 0x47e08f819915aa 0x33c0af80f71035 0x16c0bf80f90236) (w 0xd0a07bc1910332 0xd242938b5d0472 0x3e403a8145013e 0x66455e817f0322))))) (q (q (q (q (w 0x45608f811501ee 0x255c32a86fd0ae5 0x5f442e81470642 0x21b40c8834912f2) (w 0x101c4a68a7d0d9e 0x27c050824f03fa 0x47c1678abd10e6 0x46c06982ab01ee)) (q (w 0x1ec0cc817f022a 0x5fc08a811b019e 0x204421407b8332 0xf6c05240818322) (w 0x17dc36783710472 0xac42ed808d055e 0x285c174837e8143 0xc2c31188710b06))) (q (q (w 0x2f544328b170142 0x3e4079803b00b6 0x5f406c811701f6 0xc6419981910286) (w 0x66455e887302fe 0x20403d80330062 0x44c52480f88143 0x6640bf814302fa)) (q (w 0x284040807b0062 0x2b0c426407b8322 0x208a03dc19d00f6 0x37c3d04081859e) (w 0x21ca050c07b0ff6 0x3ce42e807b043e 0x3de35d89b70c61 0x12d207cc49d179d)))) (q (q (q (w 0x2043134115880e 0x2e045af4117849e 0x10e42d9411f96ee 0x27d408287fc8287) (w 0x57e0768642828b 0x5863f08a9310ed 0x1d6c398898310c5 0xb4416a86810ca2)) (q (w 0x1b044bd84b28323 0x185c35e835a8333 0x47c207419d85b2 0x1f5c2ca85bd080e) (w 0x8e612782e283fb 0x2c1a155c2cf0d0d 0xde239811d006e 0xabe15e8a450575))) (q (q (w 0x217443282370ff5 0x4e0c680128563 0x2d7a0c6c2650e79 0x2e0459b42e996ee) (w 0x1ca405f8a7e8617 0x2a341b843338e66 0x1c3a1a1c45114ca 0xd0c19981531382)) (q (w 0x101c26f87fa8687 0x48c40d8749029e 0x1c4c2828a4b017a 0x27041a1845100f6) (w 0x1c7a1bfca7f01b2 0x11441bf83430a06 0x19d44db863288eb 0x21b40bb85828a4f))))))) (q (q (q (q (q (q (w 0x25ec27887250ff6 0x1e243be877b0cf6 0x29fc06c807b0c66 0x1f6c193837f10c2) (w 0x5de51a887317aa 0x2b43fd8583179d 0x177c2ed836904da 0x2064433885d02ee)) (q (w 0x29fc228807b10be 0x21cc5ea87db0a3a 0x23d41a18505146a 0x103a056c0cd08ea) (w 0x5b2066c41100f6 0x1bac037863f135a 0x1b444dc86530c9e 0x1c220bbc0e501d6))) (q (q (w 0xc9e056803b00f6 0x140c5da84c106e1 0x1854296892e8687 0xc4c2188a830bbe) (w 0x1c3438889af1222 0x2d8c43889b3064e 0xf94056803b0a06 0x290420481768627)) (q (w 0x219c43889b313c6 0x12bc03d885f1032 0x17544bd80ad0076 0x17dc27c809a82ef) (w 0x118422681770706 0xfca04dc04f14b2 0xf9420384291316 0x5dc5ef85c082ef)))) (q (q (q (w 0x162427c85150a5a 0x26c1b8807b176a 0x175402786e714b2 0x21b4189886910e6) (w 0x26e51a885d019a 0x11f4436807b0f19 0x33604d80ad0076 0xa9c00484830a49)) (q (w 0x113451e8a830a96 0x7ec0668bb506e2 0x21a428188531226 0xec04d837306f2) (w 0x2ad4430409b815a 0xbb442740cd80f6 0x4144ff8b1c82ef 0xa9e24d890883f7))) (q (q (w 0x2bc458f82ad0369 0xd6a12fc26304be 0x11fc2ea42ad85b2 0xc9e4a28a4c8627) (w 0x29421bfc83d0559 0x14dc30b43f38ae2 0x11d64be835e8853 0x11fe16c849d0531)) (q (w 0x16b2260ca8b081d 0x2dd229bc41f04b2 0xffa2b9c49900f2 0x1cf21ffc079129a) (w 0x22f447945838daa 0x8e611c824c8b2b 0x9401684bb0809 0x2c5c53b80c1021a))))) (q (q (q (q (w 0xe7c54e402d8182 0x1fc48b83fd1052 0x12240608431129a 0x1cf203fc02d0892) (w 0x252433a45ad8116 0x4c2b6816f073e 0x22c0db81bb1052 0x10c406c873d0122)) (q (w 0xb407e807f0182 0x1e2c40f409180ca 0x1adc41480130f42 0x3f404884050786) (w 0xb424480c101b2 0x66c207409180fe 0xb434b840700fe 0x30453b80910216))) (q (q (w 0x2462368a6a80ff 0x1fe016848900fe 0x15b2085c9eb0e79 0x9408581b70376) (w 0x30403f8a21077e 0x5ba03fc02d0912 0x19401286b716ea 0x19e420280c101b2)) (q (w 0x160c01684890baa 0x21d2085c02d0912 0x12ec08543c3868e 0x1adc01287208217) (w 0xb408584890182 0x41c240458380fe 0x1bfc40284890862 0x16b4016810b0baa)))) (q (q (q (w 0x122404841078b06 0x12ca048c10b005a 0x1c340328403080e 0x41c06c8b93099e) (w 0xdc2259c02d0912 0x12cc24c83ff0772 0xb404884490912 0x4c07e819a8773)) (q (w 0x133c03287208027 0x122406080d90026 0xee4083807f0216 0x12242014013805a) (w 0x2442248013129a 0x942b94013805a 0x2e0425980c10026 0x182c09285da8027))) (q (q (w 0x58c239811301a2 0xb622f801e804b 0x185c30d85e10b29 0xdbc263802c80ff) (w 0x3060f781968123 0x1112068c3db157d 0xc4c23180b71566 0xf403883791396)) (q (w 0x1de205bc4cf0c86 0x1d9a083c88d01da 0x26d2085c7130026 0x1b9c39a88f90b8a) (w 0xd8c1b085d50aba 0x1c8c44d41138a9e 0x101c04b856f00d6 0x1cd41fa88f9136a)))))) (q (q (q (q (q (w 0xd842ea855d0dce 0x9943ce854f06c6 0x1ffa04bc113049e 0x25c39e41138692) (w 0x42c08340979116 0x25c2ea82f30ffe 0xd3c3ff41258692 0x1d8417d835a832f)) (q (w 0x226a0cdc23d031e 0x66c16782d915e2 0x1be4361867b0d56 0x1ffc0cdc0ed0d3a) (w 0x49609288751702 0x25c092810b1119 0x4960768312812f 0x1be433d84f10785))) (q (q (w 0x24f21dcc0ed0d3a 0x273418f825105a2 0x263c35c8195159a 0x49c48d86750ce6) (w 0x1b40c0834710ea 0x2a0a001c0031122 0x67422385df0bc2 0x226c2968027113a)) (q (w 0x2abc2df85bd14c6 0x137a0c0c097112a 0x29f4223848f01b2 0x61418f8181080e) (w 0xd1c43a812704ca 0x68c44741818fbe 0xd1c43a81270302 0x1f7c001879d06ca)))) (q (q (q (w 0x6141dc888d012e 0x81c23c40038fbe 0xdc44478321064a 0xd9428182cb0666) (w 0x301a0c0c34710ea 0x6561908c03145e 0x17443ab86c30cb2 0x22441b3818104ee)) (q (w 0xd1c43a82b306ca 0xe4a0c0c097112a 0xd7c156824f0632 0x2ddc44e419d85b2) (w 0x28ca001c0030302 0x21d40c0c36506ce 0x236c557889a8727 0xd0c532889d14fa))) (q (q (w 0x135444783930a06 0x1e74132834710ea 0x1b4361867b0ea2 0x1a741c586f90de6) (w 0x63c001888d01da 0x25c44a836506c2 0x42c0cd888c8007 0xe1e180031116)) (q (w 0x1b61b2836313e5 0x26aa0c0c40b0301 0x66e2818bb50fb2 0x44c001c003108d) (w 0x3040e489688227 0xd3c16583710b12 0x225428180030ffe 0xdc21c5c113012e))))) (q (q (q (q (w 0x25a40e480c11436 0x22541a781130a06 0xe4e00187ff012e 0xe3c42c83f703ed) (w 0x16a429285d30a86 0x140c3fc87730b6e 0xe3e2c585890b0e 0x9c22684d3111d)) (q (w 0xc840f3838f0bfe 0xe4c2b78587113a 0xacc1b28363069e 0x25c44a80030ffe) (w 0x6041c5811310ea 0x9c1a48874804f 0x1d1a001c0030ffe 0xfd2013c3bf1062))) (q (q (w 0x2f543ef4097890e 0x1b0c03689cd111e 0x1ffc2ea85490dfe 0x44e1a38875069e) (w 0x65a0f3c3d500d9 0x60443a434980da 0x44e08988468717 0x13c52c8a6f0a29)) (q (w 0xd9c1b082d91136 0x44c16780031126 0x44e0c787fe8007 0x1f7c029818505c9) (w 0x292c05e8bd502aa 0x14e0b2845114fe 0x14c0aac1e7111d 0x14e423834710ea)))) (q (q (q (w 0x1b20f3c347108d 0xccc0aa406d8dfe 0x14c28281e710ea 0x14e42381970566) (w 0x1ffa0aac34f108d 0x14c4468155024a 0xe2a029c36506c2 0x14e029812583ce)) (q (w 0x2272083c107032d 0x14b42d089c9134e 0x2c2c28a88f91136 0x13c2f38a5912fe) (w 0x222c1b3836306c2 0x225c449818100a6 0x14e0f388750006 0x1ffc4e684c90fbd))) (q (q (w 0x55642382d9069e 0x44c17185a5081d 0x226c486834f0632 0x1cdc4da856f02aa) (w 0x21d42a485e70d86 0xc44b884703ce 0x21d403687fe8227 0x1b61a3834f0baa)) (q (w 0xd244478333020d 0x140c2ea86ff05e6 0x14c092834710ea 0x223a029c2b3108e) (w 0x2ab444e811300da 0x14c44a85e70e6e 0x225c1b38363024a 0xcca001c8470006))))))))) (q (q (q (q (q (q (q (q (w 0x217a029c503068e 0xe42380030696 0x5b2036c44f0705 0x13d2083c06f026a) (w 0x16f2089c5b316d2 0x2cfc0b5412594fa 0x14542c885d082ab 0x65e22383708303)) (q (w 0x6da0f3c93706e1 0xefc52a434988aa 0x65e0cb848e86c3 0xd8e0cf84751005) (w 0xd5e00183570981 0xdcc1c385b10075 0x123c5ce834886cb 0xc942c68385077a))) (q (q (w 0xd26281893706e2 0x3422a84250885 0x22cc1b843678a06 0x6dc10c873c870b) (w 0xe141928b9d06ce 0x28c49343878a06 0xe1c2818385077a 0x7142db43498692)) (q (w 0x2164143824903c2 0xa34543872d0bba 0x2e741a481b708aa 0x7162818385064a) (w 0x50e14b82a10285 0xf4098801b16c1 0x133c32183130936 0x786001843904c2)))) (q (q (q (w 0x14d428a83950c29 0x17e19f805e84c3 0x6b40d98b091055 0xa3624e833a850f) (w 0x5aa192c42d14b9 0x120219dc2bd0cee 0x295c17b433f88c6 0x7c4586891a8693)) (q (w 0x287433c82730446 0x190c1bb874d0692 0x203446888330baa 0x60c52b87ed1106) (w 0x57c45b43878006 0xd2415b83768717 0x21b452b88830c86 0x544091873d0696))) (q (q (w 0x5340a48183101a 0x2fc3ec85da829b 0x115c0a68a8d14fe 0x190c5ea83d8817f) (w 0x2e0440680ed101a 0x2fe43680bf116e 0x2fc0a8cb811155 0xa2c53a85da817f)) (q (w 0xd2644188ed08ae 0xd244b98b21179d 0x115c05f828b1512 0xa2c1a688aa8517) (w 0x1a1205fc78b017e 0x1bda145c7bf07d6 0x9b45ea87ed0306 0x28d44764183901a))))) (q (q (q (q (w 0xd3c40680ed0306 0x29dc39e886d1106 0x341fd848f116e 0x1932063c0c70012) (w 0x8f4160829f03a2 0xe1a0c1c00301da 0xd1c063426d87b2 0x12ec25e43498e7a)) (q (w 0xe1e0a68065069b 0x133a1a6c14d0699 0xd3404283870f52 0x20341a5886d01da) (w 0x1cf422988b7069e 0x250c5038a84869b 0x640c784ce870f 0x14fc02786a50582))) (q (q (w 0x20cc16a82d10c92 0xc441880d11a2 0x2384104827708d6 0xc1418188831496) (w 0x2fc13b80d91386 0x132447683211702 0xe3e441814d069a 0xb5c06e81871349)) (q (w 0xe3c06480cf0f96 0x2e044068883017e 0xd3426488ed018e 0x2ac5c0826d029a) (w 0x29dc43640c7817e 0x123a063c0c70193 0xd1c063418781ea 0x263c4dd40c78e7a)))) (q (q (q (w 0x1024207434d8cea 0x1c4145864f1352 0xc32184cf0266 0x20cc055818f071f) (w 0x220c06388a911a2 0x203445b80ed0f16 0xd361a68b2e8727 0x123a064c3930191)) (q (w 0x324229800d0206 0x1f2c06e8aaa8207 0x9b21c9c86d101a 0x40c1c988e9019e) (w 0x1e2c441814d0156 0x3242298349017e 0x2a5c41a40bf9702 0x40e0cc8c028193))) (q (q (w 0xcea0a6c0f506d9 0x66644189d704ee 0x21b446380ed02a9 0x21b40c7838a84db) (w 0xd265c0880d14ee 0xdb6339870d0681 0xdb40b5438b8ec2 0x271c1e6878686db)) (q (w 0x124426f86750dc6 0x62425284a902d6 0x123c06c80f50f96 0x203446288d10156) (w 0xd2422a84771702 0x3741b6416b817e 0x61c3e541898312 0xd2422a816b0312)))))) (q (q (q (q (q (w 0x2e044068a7710da 0x16001800482d7 0x193a0c4c0030c99 0xc36f43498006) (w 0xe4e00189b886db 0x1a0a1cac0030da1 0xc32043b98006 0xf3600186448787)) (q (w 0xc5a1eac0030bf5 0xc1f343178006 0xfae001865a87cf 0x1a521fac0030e05) (w 0xc29843f78006 0x102e001865287ff 0x138a212c0030e0d 0xc40a44438006))) (q (q (w 0x1126001853e888b 0x2bda0a0c0030281 0xc140444f8006 0x117e0018ad28503) (w 0x24b2025c0030095 0xc2c244638006 0x11d6001855e88e7 0x12b21fcc00307f1)) (q (w 0xc4d444798006 0x121e00186c68903 0x2a2a248c0030cc1 0xc14e44a58006) (w 0xb7e00182de853b 0x241a254c003141d 0xc20e44ad8006 0x36e00180da883b)))) (q (q (q (w 0x2032001c003016d 0x291c15f40b7869e 0x59e1a38166869f 0x2c5a175c16505d5) (w 0x614243402d805a 0x121e093874c830b 0x1fec435807b0c5d 0x5740d8827304f6)) (q (w 0x79455081e906ee 0x8e41b98007039a 0x48c36a8507061a 0x2d7c1a38a3511de) (w 0xf0452d8a7700a2 0x9ee0a5814f0116 0x7942ce85b50499 0x15f414781c70392))) (q (q (w 0xf6c28284d70ad2 0x52c51a827b0666 0x1004006800700a2 0x22c1e08a5b068e) (w 0x22c1e084bd14ee 0x1cec0178238838f 0x54c0a588ef00a2 0xbc226837c805f)) (q (w 0x29dc20086d515be 0x1c04581c70e8e 0x52c0a78b5f0782 0xa14480402f946a) (w 0x252c0d4803701be 0x101c36a837314be 0x4341e0808b0802 0x53c5af8007001a))))) (q (q (q (q (w 0x29dc0e3803b005e 0x554405400d8296 0x2c842ca8327141a 0xde01d89011366) (w 0x43645c886f1021 0x3b4435832710e5 0xec01b810d04da 0xbc51a88ef001a)) (q (w 0x100420386d506e6 0x29dc0e383c10116 0x53c5af81530246 0x28d42ce400d8296) (w 0xf7412685b50dfa 0xc342b485d30dae 0x1d1c20086d5001a 0x1c02883c10116))) (q (q (w 0xf0404584bd038e 0x220446d88e4800f 0x1cf2006c8e710d6 0x101c47b4007800e) (w 0x1f8a017c38702b2 0x208c20682a10456 0x278c28d803514d2 0x63c4094037831e)) (q (w 0x22e1e1839280a3 0x872086c74b1265 0x52e21185891336 0x19220a9c28b099d) (w 0xb8c411832d05c2 0x5565c986b90cae 0x2da088c3ab0221 0x220c18d8649088a)))) (q (q (q (w 0xc1205bc83311a2 0x190a0d4c3030086 0x6420e3c377056e 0x13ec18e89410ea6) (w 0xb8c2f3804f1046 0x2344470806b16de 0xfc34841e59066 0xddc4ed8237063a)) (q (w 0x87616882d504ee 0x1aac105858108e9 0x15244ed82370d72 0x23640f282399726) (w 0x9b6470883311a2 0x42c454823907f1 0x238441988d104da 0x8e418e82f68473))) (q (q (w 0x2a940cc80e9118a 0x220c13b89d7159e 0x9b61e186488473 0xea213dc5030a95) (w 0x63c3fe407d80fa 0xa2e0ae807a850b 0x2dd2090c2ef0241 0x18140da405b80b6)) (q (w 0x139a0bccb1f02f2 0x1abc1b3428f933a 0x1442b78219036e 0x25d42b1856d03be) (w 0x138459b817902e6 0x934291848a83bf 0x123c07e81c30432 0x77c3c1807d08da))))))) (q (q (q (q (q (q (w 0x2cdc2708265051e 0x86412641c38932 0xecc0ed807d037e 0x70c01981d70a86) (w 0x9945af8b3702fe 0x127455c41bf8932 0x187402888591206 0x6fc0eb83d30a86)) (q (w 0xcc069812102e6 0x2cdc24c826316be 0x1fd451541bf82fe 0xd644d384090bda) (w 0x12d428d85b10642 0xb9c03d8347050a 0x23fc1028051059e 0x12740f4854f0b3e))) (q (q (w 0xcc069812102e6 0x5fc59b826316be 0x12640428b6506f2 0x80c0df8b6d0c3a) (w 0x2cdc0198b1903f2 0x6fe0bf849916be 0x4840b98115014d 0x12640198b5f01a6)) (q (w 0x29e131817f166e 0x1dc5ea83c7037d 0x2d7c01980a9010a 0x5fc59b849904c6) (w 0x27a03bc61d014e 0x46c03e80fd00b6 0xcc06980770766 0x12641318b5f166e)))) (q (q (q (w 0xcc054837102fe 0x98c24c8b3716be 0x2634163405b82fe 0x10441f84077860e) (w 0x126c24b890880fb 0xdec21c83ed09d6 0x1bfc179867906f2 0xde404b409f8baa)) (q (w 0x29e4bb886c812f 0xa6c054c39d0a79 0x1c341ae835f113e 0xfc24841218d72) (w 0x28ec4b682ac837f 0x75e3f186168387 0x29a417186710539 0x76e36e8bcf081e))) (q (q (w 0x10fc1ca83ad0691 0x68c39f8787002e 0x1bfc09487650c86 0x10fc10041298baa) (w 0x20843c381a30082 0x18ea0efc5d50dfe 0x1c410641e984d2 0xf3407841f982da)) (q (w 0x41c31b878500e2 0x2f3c251839281e3 0x175433c8107088a 0x19e420681f88403) (w 0x96a101c5d50dfe 0x258418d831d03d6 0x5ca102c2ad00d6 0x524525420d8db6))))) (q (q (q (q (w 0x1841b8421988a6 0x12640bf802884c7 0xa65c08b371702 0xc408d80d304c5) (w 0xa418580fd0932 0x2e045af8b8102fe 0x9a65c084988053 0x2e041348031166d)) (q (w 0xa3e2b48bc88063 0x24579809106e1 0x3f408d80d3129a 0x2d7c59b803102fe) (w 0x260148b810932 0x142014cbd516bd 0x26f2018cb5f0992 0x1d438c40918202))) (q (q (w 0x1ec433480fb02fa 0x5fc048800917aa 0x51c38c40758052 0xa40488075029e) (w 0x253420040758012 0x34e19086da8123 0x3ee0ae835508d5 0x9dc2f0874f0b9d)) (q (w 0xc8424781c50862 0x1224069827a8203 0xa1459b810101ea 0x34e5c0805100f6) (w 0x29cc080c3db0855 0x5cc07a848904f6 0x241c88a7701a6 0x40208dcb81166e)))) (q (q (q (w 0x46c24781c511fa 0x241c880d302e6 0x2f22069cb8114ee 0x2f1420380d30712) (w 0xdcc5c08b6500ea 0x11b424540d3823e 0x46e06c846a8203 0x1d4069802d0915)) (q (w 0x124a016c0d30202 0x2cdc069802d01ea 0x2ddc028402d9702 0x14bc01a84a708c6) (w 0x2d7c0b98a771172 0x22ac0c787f5100e 0x2cb426c40d396da 0xc5402881018642))) (q (q (w 0x25340858bc501a6 0x1d424c8285084e 0x1cf2016c02d1702 0x1e0c13140d3810a) (w 0x1341218b75014a 0x2145af800902fe 0x15c5ba404d8932 0xb2c09c837108aa)) (q (w 0x15bc2b28bc909f6 0x134126824f0b56 0x2c2c0e684f90696 0x59c455852f13aa) (w 0x24042840306e6 0x13c52c8b930e8a 0x2db40b9802d0932 0x29dc1a8404d9702)))))) (q (q (q (q (q (w 0x2e0459b804d1702 0x4e62f08528809b 0xef45ba8a050f01 0x15bc2b180bb0aca) (w 0x14bc4d182cf0272 0x141c185800902fe 0x1d45c9876316be 0x5cc2f0804d16da)) (q (w 0x178454d40bb9702 0x2ec53088aa8273 0x14409c856f005a 0xa140b98b930ee2) (w 0xd2c03d40bb9702 0x173413b81478e7a 0x15743a88bc909f6 0x14405d81730bc2))) (q (q (w 0xba45c0828516da 0x1d4026801f1702 0x22ac2ef876a809b 0x2ddc54f805114e2) (w 0x24d45e48033001e 0x2cdc0bf807906d6 0x2dd2007c49916be 0x7c25b800f029a)) (q (w 0x4203ccb370012 0x1e0c08e878f05da 0xdc205dc0f5019e 0x2dd4007805712ce) (w 0x2ddc0d2879f0176 0x2cdc24c8b5f0012 0x1d410b807902fe 0x3e0268b81005a)))) (q (q (q (w 0x4411a8795051d 0x10c406281630552 0xecc247811d0066 0x2f1406780f502fe) (w 0x42c5c08b6500ea 0xdc403083df07ae 0x2e0424c800f0f06 0xa2a008cb8116be)) (q (w 0x4dc106873b01fe 0x1441428321178a 0x1d4085801f16ee 0xb65c08b5f001e) (w 0x8a42f482570d21 0x136419383390f72 0x3fc03d8277134e 0x201c190873b0a5a))) (q (q (w 0x5cc53988ab0ab2 0xa14190802d0db6 0x445ba8039178a 0x7c5bb80510012) (w 0x2d7c00780750216 0x97439e40099702 0x2e040048b36801f 0x119c1f340098f16)) (q (w 0x287c4fc8663081a 0xc8420789310c66 0x1ae42ae89b70e7e 0xdb437d40119726) (w 0xb62f58a3707fe 0x1854016841b0969 0x1d143b182db05a6 0x15745c98035136e))))) (q (q (q (q (w 0x2e045e4402d893a 0x190c5e581a28067 0x1e841668200809b 0x120202bcb930e1a) (w 0x1c420540758692 0x2ee06c8a7e80f3 0x316342830f0069 0x14b42d385bf11c1)) (q (w 0x33e203824f0c2e 0x36431e859314a5 0x22d42a486ab057e 0x178447385df093a) (w 0x12b420c825a81ff 0xd5c47080ff03d6 0x103c067860f0bca 0xa4417b83190456))) (q (q (w 0xacc467882f0946 0x18345c987630d72 0x6400d8282819f 0x10c022810881ff) (w 0x47613b82c08087 0x53e072847d07a9 0x5f641380031181 0x2ac20d1c3211529)) (q (w 0xc741ae420d880e 0x10e021816c842f 0x21ea114c44d0705 0x6243464235921e) (w 0x10e443d424383aa 0x9362e685cb04ee 0x277c12ec353145d 0x2abc132879084f7)))) (q (q (q (w 0x200420385590826 0xa3e1768b028517 0x472148c5411089 0x9ec1fc411d81da) (w 0xa64406429b81da 0x124214ec8111172 0x17440942c79006 0xd22169c80d0597)) (q (w 0x1cfc24080e501d6 0x204216dcbcf03c2 0x127443c8a9908f6 0xf0c39542e7954a) (w 0x2e4c35c819485db 0x22220cac55d131e 0xc1e465887309aa 0x2aec11b430b868e))) (q (q (w 0x1bfc42e899105b6 0x15743a88b7f0baa 0x3b40f042db8872 0x1d442e18b7f05b6) (w 0xb6e01d84390aba 0x1f6a186c7611095 0x219c40c885d030a 0x2a9432180ed1162)) (q (w 0x14bc016430f85d6 0xce63e48050805b 0x4921a3c939081d 0x13743d6436784ca) (w 0x21b21b5c8871022 0xdee42e886b0f92 0x26e076809b10c1 0xaba1bec49d02a5)))))))) (q (q (q (q (q (q (q (w 0x53c24043838d12 0xe1e5d98812829f 0xe2627f83490e39 0x21743ed818510c9) (w 0x1e1a0c2c8671032 0x19e40b6840f07d2 0x15742ea89c70727 0xbac0b28b5f0753)) (q (w 0x1b0c18f82ac8767 0x152443d88c90fca 0x5945af81850766 0x1c404543b394ee) (w 0x80406284cf0946 0x221c4118a41049e 0xb3443e881d0dea 0x25ec09b81311322))) (q (q (w 0x22e2ea8679020e 0x221c42e8a410401 0x17544bd82cd10fa 0xe4e1c985d48403) (w 0x75a1dec2770409 0x22c1c941d7865a 0x1cf42ae89c70696 0x1e1c1f484b48117)) (q (w 0x4dc03d80ed02e2 0x5940b9855d138e 0x1cf41a580090c3a 0x1ee0b2808b050a) (w 0x2192045cb770765 0xc8436182ad14ee 0x232404588cb0a92 0x59403d8bc510f6)))) (q (q (q (w 0x23cc1908a3a80f7 0x219c49f408b90e2 0xece19081c282e3 0x36407681c51549) (w 0x22b40ce88608783 0xf4e08582da878f 0x1b0c03d8513078e 0x11d21e3ca770a92)) (q (w 0x3a418e81eb0416 0x70c03589db020a 0x218458987a1046e 0x21dc0ff88ad114e) (w 0x1aac0b288a31042 0x144c1e943d58a92 0x29dc1e383d507bb 0x42c55243c780f6))) (q (q (w 0x218446d88ae87e3 0x22221ffc877115a 0x100e44386f509de 0x152436183d307fd) (w 0x1ec28983c714ee 0x2b2c18e81dc878f 0x7761e181890ace 0x29dc5898b7702c1)) (q (w 0xa5c14043d380f6 0x190c27a806700d2 0xc3a204c2f7099e 0xf4c53b810b16ee) (w 0x29dc58982f6861f 0x1ec43b88af0642 0xd021e9c10b061e 0x7cc325442790f2))))) (q (q (q (q (w 0xcb41af823d104a 0x17b436186ab1222 0x1c5c388837f0262 0x21e4213838b0622) (w 0x221c40e887d154a 0xf1c444885d0dea 0x2a92188ca77061e 0xf4c188837f88f6)) (q (w 0xe2e08588b08623 0xb64187821f1195 0x21ec4648a7710ca 0x5945b2421f8622) (w 0x59e0b3873c861f 0x59424c807b061e 0x174457407b843e 0x9c41ab421f9152))) (q (q (w 0x1ac10082f709ea 0x217437a88830946 0x20745548877110e 0x1114324430f90fa) (w 0xc6c01f82570623 0xfe411b87a1063a 0x23ac13b83770c26 0x4dc46a883b10e2)) (q (w 0x15c2538bce878f 0xea609b83a880af 0xecc2908b77115d 0xea445688610386) (w 0x1ec53b830f026e 0x228442b88c4861f 0xc3e03d830f07a7 0x1332213c6db10e5)))) (q (q (q (w 0x21e2215c259083e 0x1bd414c443f8216 0xf941ee444d910e 0x11321eeca77061e) (w 0x11fc1f8443f887e 0xf7446488c510ca 0x63c53b830f00f6 0xf7607683f0861f)) (q (w 0x29dc1f8c05710d9 0x234441988831152 0x118e03d88eb118a 0x48620881210b5d) (w 0x118a023c0470729 0x1394248446b90ae 0x38c37186ff114e 0x17544fb80170782))) (q (q (w 0x228c11b87a10e7e 0x129c25188771042 0x2184589847f0532 0x59423581ff115a) (w 0xf4c187846314ee 0x10fc441430f80f6 0x1ee53b830f00f6 0x1ec187810b06fd)) (q (w 0xf0623f8aa480f7 0x219416c838b07dd 0x29dc03d887b1192 0x1b6a03dc18f061e) (w 0x21da187c88911de 0x2b5a1c5c79b1132 0x29dc4118b131132 0x13142c38a23049e)))))) (q (q (q (q (q (w 0x89c02c443f80f6 0xc0c04c82cd0cba 0x1ab4332897b088a 0x1ae435f86c10266) (w 0xc84603836b0fde 0x23cc13b84130f9a 0x20ec43887ad1426 0x1ac439405982ca)) (q (w 0x16602c809996de 0x16602c80991159 0x19e4113c4450951 0x97416886b10c92) (w 0x1a4a231c25504a2 0x3a4107c20f0312 0x4bc23189a512de 0x9dc128836b0266))) (q (q (w 0x21c43d68a1311e6 0xdae0b288d51076 0x175433d86e71059 0x27fc15744638a92) (w 0x264a157c68d09fa 0xe45ce848f08a6 0x38c07482af0312 0x12542688aa501b2)) (q (w 0x9dc16c825104aa 0x21cc41f88d70f5e 0x2f543ed42558a26 0x29dc03d85271236) (w 0x114e2f0838b0642 0x178422982d913f9 0xdac03d82550642 0x29dc1c5843f00b2)))) (q (q (q (w 0x5a44d242558a9e 0x262c44282d90766 0x1641b5816504aa 0x153c53b838b087e) (w 0x9560ca88ae80b3 0x153c02c88a310c2 0x16621f838b14ee 0xdae19085e113f9)) (q (w 0x75a1c5c06b110d 0xbdc3b184a70656 0x1bd440e8b930806 0xe2c44388890bc2) (w 0x1ec289885d146a 0x6520ebca770b3e 0x21c447988d50a9e 0x1aec4db8a168717))) (q (q (w 0x96c117848c8767 0x195c6038c0303e2 0x21cc19085e10766 0x1fca1d9c8671032) (w 0x1ae435689bb17aa 0x10fe16c827706be 0x96c0f58a190209 0x2542cf831d0636)) (q (w 0x114e46b883f05b2 0x7ac1118189055d 0x25844ef8303003a 0xab435c89a10d5a) (w 0x144c099812f08a6 0x20fc16c82770a9e 0x1bc10742af91ae 0x19e44c7816d11e2))))) (q (q (q (q (w 0x7ac08286a90d46 0xc6c07180e904b6 0xabc0e1833b063a 0x153c41f88d7087e) (w 0xb6413b80950b3e 0xe2c1d982d906d6 0x16404a81d7146a 0x16603d859f14ee)) (q (w 0x22bc157c32113f9 0x28d402c8b130592 0x16603d8a7703ae 0x75e441885710ed) (w 0x1d1409042c980b2 0x22ec18d82f68243 0x95c32c875104ba 0xfe42a4855d04a6))) (q (q (w 0x20ec43888eb04ee 0x13241ec433b91aa 0x13244aa438b82ca 0x1ec436838b0386) (w 0x144c2a7862b0676 0xb2402c8a7710ae 0x26ec26487e08677 0x14821c5c2770d5a)) (q (w 0xe2c35c82ad0992 0x22b439e834b10c2 0xcee164807b0676 0x2354438819511e5) (w 0x231c1b588ec8717 0x21ca1b5c54f0716 0xb64308881905be 0x235c18d83828767)))) (q (q (q (w 0x300c17b8277107e 0x94c12b83b301e6 0x128c35c87710d56 0x2e4c2a48099094e) (w 0x29dc1c5836b0f1a 0xb2402c854f0a26 0x65443040598676 0x228c457873d0696)) (q (w 0xb242a7833b00b2 0xc6c12b838280b3 0x1bd401b42c9863a 0x66c552887914ee) (w 0x16403d85130b3e 0x1dba19dc887103a 0x104439e834b00a6 0x16403d833b1106))) (q (q (w 0x102c166848080a7 0x2e4c32180710e1a 0x20ec0a9c4cf02a6 0x29dc04d837d11aa) (w 0x16403d819b154a 0x1c423a433b80a6 0x133c129825700de 0x85c090436b87f2)) (q (w 0xdac47541218d72 0xdf446a883b10e2 0x29dc1998aa50136 0x164281807b0676) (w 0x20f4601405380a6 0x66c4578aa517ae 0x22b443b807b0686 0x218419983c08337))))))) (q (q (q (q (q (w 0x22b40cd88a914ee 0x1ec02c850300a6 0x194218802e80a7 0x1665ea87f0805f) (w 0x42c55280ed069a 0x66e443887104ee 0x42c07cc0f91549 0x27604e873c842f)) (q (w 0x14c53b82170335 0x30c525419b80f6 0x1e5c52181b708ae 0x1c0cd85030ba6) (w 0x63c03d8053077e 0x221c51a830e80a7 0x28ec213808a8187 0xbdc32c8ac7024e))) (q (q (w 0x30c51a88ef0a92 0x54a061ca7700f6 0x20ec438819b81da 0x1c341ff870911aa) (w 0x30a187cb930d72 0x30e0c7807b17aa 0x26ea19dc4810681 0x221c43887f104ee)) (q (w 0xdf620984628687 0x21cc41f88d70779 0x14342878adc8767 0xb2616482ac877b) (w 0x29041ca84a30681 0x8241814341859a 0x6c43dc883e872b 0xc7c0e389cc8783)))) (q (q (q (w 0xf665c986b9024e 0x5940b9807b00b2 0x16653b8871110e 0x104e0768a7f1549) (w 0x269c31983d107cd 0x2e4c3b88321081e 0xb445e7849b092e 0x25821e8c0ed07de)) (q (w 0xd040f5869f069e 0x8ac4bd86a504b6 0x1b74027837d0656 0x28d4444806b14d2) (w 0x21dc40e887d0b3e 0x21e401b434f90ba 0x21dc37a834f154a 0x29dc02c8513103a))) (q (q (w 0xde2cf80c300f6 0x2b416c80bb07dd 0x109e074816e869f 0x29dc01b834f01f1) (w 0xde03d80c300b2 0xc3e5528a77061d 0x220a21fca3500f5 0x21dc4408889010e)) (q (w 0x21c1a7830e810f 0x164061807b087e 0x63c029803714ee 0xdc10b8058806f) (w 0x1e43214037831e 0x2143e04059899e 0xf405a849080f3 0x21ec119887680f7))))) (q (q (q (w 0x21e53b885c810b 0x219443089910725 0x30e2ea86ff14ee 0x85e283834b0c0d) (w 0x2cea119c31f090d 0xc8c11982230bfa 0x1f6c2348127139a 0x175433c8b930d72)) (q (w 0x219c43085490cb2 0x29dc264881910e2 0x21e2cf80c3010e 0x30e01b850705e1) (w 0x6bc3f287e700ad 0x28ec4ed83d90a42 0xacc17580850686 0x152432c85d50dfe))) (w 0xaf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2312449737668424247267662166745110),(2,1805962143481282566),(3,14698537099),(4,1761313),(5,139104932995279),(6,792357796619918102712984354848),(7,810745250310135841),(8,4612095889428147601434),(9,14161666199),(15,119861197521010),(17,1040418382992457758),(18,188591442872195216207427061292494920106301537737867378),(19,581901339779394358797111902350),(20,14698135585),(21,127008761372807),(22,309521583996816497658714054690),(23,39050514746358367654208947192691163167),(24,120407127457825),(25,15704342561),(26,66527433523256),(27,136354945515551),(29,14362787926),(33,86442144147048117584379915),(35,2292159898610742275260147975987234),(37,4169414570652834480157),(38,968323949811458074),(39,420),(40,138549069316129),(41,1117021915707818015),(42,1121525515335147634),(43,41210814492983770221924595971439984671),(44,123615579906890551083130902),(45,8892389085659046068257),(46,68727060520992),(47,76473265746556739791331473),(53,66524144861216),(54,1121520566324584562),(58,247614909666638241569009909766),(59,34759975013188160801030170),(60,986404880519651473),(61,23575935203518019092471814),(62,66196436765362096076742670),(63,931007081019790585770514645048),(64,12415533088),(65,120410752016587),(67,5132063720828739693947536885940255),(68,113808983597131),(69,777502516148259315945191202842),(70,74961149299900563212877938),(71,8670956121173276352647),(72,954876934013198478),(73,13208413748962376736809),(75,463918595677175822),(76,9297978734806208741408),(77,4766908536861892264854642502131735),(78,127007486197895),(79,2332732150294538076734308196016134),(80,64684246675877801239207990),(81,136904365744242),(83,8855274924974552252467),(84,297137347494792792734781767714),(86,986406528108871734),(91,39880612835046621321395870992745816074),(93,120410952581143),(94,1058466322848080019),(95,131956093378672),(96,1085496717980836020),(97,626472622171607628810405437471),(98,8892123343588780605472),(99,1080984320984899696),(100,34758794281953104350126102),(101,9335174030106943537182),(102,1080977172481114166),(103,579392512634829878631049125920),(104,1135039612953886925),(105,13892722831),(107,1121528813870399654),(109,2028461336663004930983957629059078),(111,963870386419859479),(120,389298149470488493894053819065873750753298),(121,1135009372893020214),(123,1445724207648178236),(124,117660227412000),(125,4243016879569996300310),(127,517972787932028935),(128,9187559539070152171579),(129,562993937846304800),(130,11437499272096421175334),(131,10551947481160811274251),(132,58830449360938),(133,15503909071),(134,517972787999858726),(136,13355924648407215857675),(137,9186996507748172447766),(138,14026743895),(139,136904768364576),(140,12212194965348715659298),(141,680106769611423799),(142,93695994163116321102151711),(143,2072609),(144,8356649896469834601653363630424096),(146,1085497266796888209),(148,19109822904851270420577158891187724317),(149,916146359274931756155043266610),(150,3357640720776872411165),(156,14020088512500852424763),(157,103367400792108542871592982),(158,139104932995150),(160,222846737750257574251306500102),(161,517963990765641781),(162,767579045237236939775961128998),(163,442401),(165,1085496716705767610),(166,118207768846450),(167,55497297285360226941985524556241297431),(168,16107044897),(169,247614304908503967882344128534),(170,117270416733627991049125920),(172,10551929453568162258958),(173,3357667741823068790806),(174,517946946456313882),(175,391843406298734618),(176,7600896313666168094752),(179,16174932113),(181,1080944732324888602),(182,1288047087694594062),(183,1288047087694561294),(184,450642212826580781818586660874),(185,136350046027809),(186,11585325462549315379253),(187,75262495293066586417733690),(188,9187564043225441599641),(189,1612398074918617126),(190,4665493985154719288114523450630166),(192,7505377983404543734616880419979314),(193,421969577030705656456758333513648002187274),(194,8043618185734082969631),(195,118211594100883),(196,1823976541990764550),(197,563012079787958289),(198,16174686353),(200,33801217365467661710479232388333880489371964375074),(201,13651113095330338922551),(202,37783175091530654948974624),(203,120410953318550),(204,39881261899389527615064919489227513878),(205,247614304908503979427350446111),(206,96723400707168341942788128),(208,108202661326179745518772275),(209,562982392705581081),(210,1135044011403034739),(212,1414163272303001611),(218,9187564043223227007144),(219,94018043199622),(220,74962293205176722878677106),(221,124804368777350),(222,14905419600110310195234),(223,23575640055607891937320966),(224,95117554827398),(225,36574249064727902658232346),(226,1058472920454709362),(227,18136064266755552825303066),(229,14160715850),(233,616562451916671906465533198450),(234,1324114368224616454),(235,1080977172749303840),(236,2515308503280075520234416035397666),(237,30225359252794556111101978),(238,53171574250564517535711672885842100230),(239,4178461136601171623328002953306118),(240,2332729671694228797331117286088726),(241,129207784661197),(242,4868357695575536308212293714706464),(243,1139534964968751218),(244,1085494517749325969),(247,1085496717980852429),(250,1612345298024603689),(251,132505111175335),(252,470998318052152864109543248671212799516698),(253,284755831075917288663650066470),(254,16980517037),(255,8043708259925788049435),(256,41209840848156351547838317052777717783),(257,2332724719933850299384732802342938),(258,435612939698086789559169020407340656230416),(262,72846488039968137544138784),(263,32038157726939636452900870),(265,1139547607003398258),(266,3691380761),(267,626472622171607642004545527923),(268,8670956121173276205203),(269,136904701190297),(270,19109802622441665846501988808920391706),(271,9298239990315115569184),(275,7890565455356656166736593024065546),(276,1121520566727778418),(278,1080977723579564174),(280,500915584819723041118006952914951292125218),(282,539798076422185381665695858710),(283,409860003831472142),(284,39881586497192807100286866479332458527),(285,1121528813870252205),(286,11437373169657520209951),(287,8744693534779314937998),(288,2332724718724998253256490438705158),(289,30829084315358019092299782),(290,71335294263840300300902575),(294,916141522391061676920597569591),(298,5111677286176934997575028611407904),(301,277328793864097631546246447120),(302,777461105199692869254003482673),(303,1121528813869998255),(304,113652235457531251960594505),(305,116558769823885),(308,1179681),(310,247603725516224686323537100806),(311,9335174026812368273522),(317,6369444173131509922946491580030998),(318,11289668611578937106450),(319,2312442299146564760276648040136722),(320,34456525915544701768908806),(321,517972787932479526),(322,102265185058849),(323,1612415116274950179),(324,1121514518406971506),(325,75264155594610461047922718),(326,1585333595127021600),(327,9187293788211378331798),(328,9187564043225038971025),(330,450647957179610338971116322833),(332,544997683224838176),(333,3501638965414092419356260011880152476537847839),(334,74962256073004388922425374),(335,1819518574713471015),(339,16617195866965004942089304557700136966),(341,139104931954745),(342,1441218405239021600),(343,563013729055604768),(344,65893320177534707198853134),(353,75264524660120517112094834),(354,136905372598441),(355,7139687978509574490378925498253318),(356,29233489526839273614888698357685578835960189435936),(357,9297870644017105207326),(358,193519348719648),(361,9298239963925561212958),(365,36225803781362843976263949142540419103),(366,1080983771161509969),(367,7707625170971742303089255634116642),(369,4026925088),(370,1712160),(371,74961444560395731638886432),(372,16979836961),(373,981886983817388059),(374,1625818158386462726),(377,3514711),(378,120410080493651),(379,4026990624),(382,114852565058373784709718043),(384,71952335094390630085134960507564015639),(387,5801393134317497750423480742182943),(389,5801393134317350144945693674176543),(390,470998320466051795553780915749505871372314),(392,2028377149487147582856308617043978),(393,47834259308566),(394,1139547611030405333),(395,7707625170669437038700102599409736),(402,76171514159220371703857267),(403,68727060914236),(408,2515266397298923014271456770277404),(409,8338914727845095194738),(410,8486484175187554713715),(411,75264229273503114548084790),(412,9297870644020326653985),(413,15054128486197249015840),(414,1058459725644046478),(415,1558295504822640714),(416,15054128497742993547296),(417,777501304935043455967577399327),(418,131955422773451),(419,1080950781651451934),(420,1841990940500246534),(422,265739867886166038),(427,34155844131263923389603874),(428,4026990640),(432,8670956121173276180594),(433,62126165458961),(434,69823103931107737904537631),(435,1085497266796880017),(436,75264635327069211141005426),(437,2292159897098957734867316498489366),(438,1824012830304206920),(442,4612199478816646881294),(443,32989308665882),(445,8855491099960185692214),(446,968317352741691409),(447,7896044183110117752863),(448,12027664488512367419398),(449,51509653890049997393332488773183012898),(450,118211191423090),(451,76171477040524195503800350),(452,34458297014635613919461382),(453,623996739915803103572584259616),(454,12987588794061976715296),(455,2028456385810464504892163100950546),(458,11585037196439035723821),(459,891425031574052344718489354278),(461,37783396492985339040170016),(465,9187518998432873807986),(466,12617969311018801094687),(468,409871000759697439),(471,12175256455500821782538),(472,12175328513094859710474),(473,435612942355255766498880383385895665139728),(474,1058470171138973835),(476,1769969634775760968),(478,202317723639887),(480,138542424866851),(481,1751918947952836614),(482,8670956121169920614514),(483,41210936098283714778547633101478297631),(484,190229135450194),(486,1769933346462318598),(487,13429788193594314154028),(488,309521281802183002012665511967),(489,1080983771161509920),(490,337598992326523045658965520909663547424799),(492,265742616732360733),(494,8523328109434951163927),(496,968323951623405599),(497,1058472916629209118),(499,36272091640008665385730100),(501,55497419007053436558229603100800909382),(502,856757880895007686586643243027),(503,2176968032515577339926),(504,326701314635453922598103384828266613571615),(505,4612203994514123972650),(506,309519165997517732022256468002),(507,14942272545964605792262),(508,247611886318976968973818789919),(509,98416425255046),(511,792357796619792001923417751584),(513,76171477058551791911370810),(516,282267860447734166629275320337),(517,15089702383366206349318),(519,655392),(521,66195551488298987227963415),(522,9298280541963685331113),(526,309521583517102044509360095249),(530,299613227610234533879222730786),(531,10551785325735635435527),(532,13872496542763081728041),(533,1855549574513688593),(534,117112015798416),(537,544997684231733304),(538,9335174030110903369933),(541,1012672735531866478068896120864),(544,12470404365078758055954),(545,465561775529117575924051373723523234783266),(546,14351814606019314769930),(548,14351832620417824284678),(550,74960263824619689279438880),(551,7707625169460437423101978996252744),(552,120410953375858),(554,118211661160562),(556,1139547611097325726),(557,8043744285425212391538),(558,118210788769875),(559,1825612476385536330874805383479311),(567,1135041810433212531),(569,2515296122368783587787465577086982),(570,136122750940485778154724214206602305159174),(572,297135835857889432578000748568),(573,409875398806208543),(575,544997683157721120),(576,1837523629521952844),(577,1085496717980590253),(578,1540279456911376406),(584,23575307942155871548686342),(588,10604380193),(591,963872585039945786),(592,1080977172481056822),(594,34155844131274918505881634),(597,1135043455740772441),(602,8120885328),(603,136901345615986),(604,409868250168680467),(606,986402131404865678),(607,18438295717155610491609113),(615,17594266599438),(617,4612172457220426514492),(620,68727262109756),(621,1540278906819895321),(623,360305564456271894),(626,12765628834200420605963),(628,277331515939561726010775109666),(630,139104932528309),(631,563016481593032760),(633,911200040096166714917453103134),(634,30790016974870),(635,126458267345102),(639,194621209395299),(640,111829918476942290041921591),(641,129208120270962),(642,15705358563),(643,15436898419),(644,15705333875),(651,1121528813870227632),(653,66528238829624),(667,202317723697169),(669,30225285546889652440727562),(675,9187577554025263587538),(676,432),(678,1558295503815794719),(680,118211392749703),(681,94904698711896048877920306),(684,1080977170870444062),(686,416),(693,1062978719843696715),(698,136351656902713),(704,792375319070627035314632597536),(714,1135043459901522009),(715,1085484072388919469),(716,9335151511563211866284),(729,63779392602162),(737,1666451723256750181),(740,1139547611030405324),(746,428),(747,1139547610090717298),(748,199018785882147),(750,124258908258418),(753,8670902071378999722038),(759,13724918087124272185396),(760,3948067152569081397327),(761,13724936103172250435636),(762,139104933027954),(763,136905641074802),(764,797233352923136033),(766,10551893412126692425745),(772,1135041810500321395),(782,14362001441),(784,1121530463808970936),(788,623997044324487282061497999474),(790,193519885656144),(796,7674638256168789745799),(801,17594266632214),(803,12987588791862953426976),(804,14315123789751604543522),(805,2312442300355490579888528234397714),(808,15089887040847405711394),(811,1441220608355901472),(812,3547451),(817,1711543788650274848),(819,9335174026808475754610),(822,3318043),(823,9187537021625127215218),(828,3514655),(829,3547423),(830,14499591230488700059682),(831,139104932503705),(834,5906235424),(835,139104932528242),(839,63779392733266),(843,118211460325511),(844,3186995),(847,3350835),(848,544999334170386520),(850,3449143),(851,7932775541672294039566),(853,3547447),(854,3383611),(855,68727597850732),(857,262473514573408822846990909450),(858,2515266397298923009767857142906908),(865,3547457),(866,1058459725644292241),(868,12064621012759039246370),(869,12618090908207934595091),(870,3219787),(873,3285329),(876,9298240006267967594703),(878,3506207),(880,139104933028044),(882,12322934004626561294410),(883,3514703),(884,132506990543021),(886,14020966784797604536352),(888,1044962122311000233),(890,1116994974383554617),(895,3514715),(896,309519769796236659144075239438),(898,936862535235526801),(900,193522167373856),(901,1121528812326477993),(906,1080944184179867760),(911,126458267320526),(912,8634058125027579117706),(914,193521630437408),(915,563012083009732650),(919,1139547611097522380),(922,3416427),(924,139102919049249),(926,174),(927,50032946708506),(929,1116972981198831736),(931,8486466158039661658246),(934,32989308600346),(937,3449203),(944,10551929453568162258970),(948,7584022607),(949,68727262290027),(950,3357640720225304567830),(954,9335137998015014060238),(955,113812741693455),(959,139104932921525),(961,118211795427475),(962,10551947470165694996502),(963,190221619118106),(965,187),(967,132505379643537),(971,8670987648569691291822),(976,409860003831472150),(981,14429872275),(987,1121530462801936498),(988,68723436568618),(989,139100435169308),(993,96768433111182),(996,68727060914235),(999,11437526317883373985814),(1003,16174686381),(1019,1450155),(1031,1139547608681250930),(1035,1288079525166702606),(1037,819735405792378934),(1039,837749804301860922),(1041,3758489632),(1042,1693419987324821559),(1044,981864992377716826),(1050,1441184320109936669),(1051,819742001720664094),(1052,2312474499490454489182211777249312),(1056,1135006073687965820),(1060,2312442301262406305528384630046738),(1063,837768498281513018),(1064,810742502202261534),(1066,15905824827),(1067,7583948832),(1069,1139539913509036205),(1073,921139219441970303187357696050),(1100,5301854225),(1103,1585329197147611168),(1109,131951999451169),(1112,8043744286519219970071),(1113,118211795402866),(1116,1116992773749678110),(1117,4125806661722910743014263376384913609589063714),(1123,1117024661197946937),(1129,7505070978810781734718419558088734),(1133,11806479223651947700256),(1137,792356586586802898517040226336),(1143,138550948626493),(1144,94909974516707936260407322),(1146,120410953269362),(1149,1504264403250921542),(1151,1139543212648366256),(1154,8486322015906839584791),(1156,2028466290842674116885172300431366),(1157,86447346669393529881427990),(1158,1139547610761625714),(1162,8634112154473641828406),(1164,1080966170586767418),(1166,8486484160886587252763),(1167,1139547611097522389),(1168,9335174029561348718773),(1169,130300517490803),(1170,9187564045425672847533),(1172,287),(1173,960756330244797695200460029984),(1175,8671014676764995207282),(1176,6107627552),(1179,1139534964968824946),(1181,1139543210634739888),(1185,1058466322848104590),(1187,6368939089060312379133258705018920),(1189,132505379938511),(1190,116562259992721),(1191,12765664862997775466522),(1192,9335137963375833579550),(1193,1657393389933256721),(1196,465522895143708307142464802077541291606022),(1197,9298276032309361516649),(1198,9335169526511208923344),(1199,1121498023584948377),(1200,1396182408629731366),(1201,1441220604195176496),(1202,1121528814205984944),(1205,8080511648040630501465),(1208,1139543212648366288),(1210,1139543212648317130),(1213,3514721),(1214,2892097),(1216,9187577559522016379086),(1218,9335137998015349252265),(1219,9298240006267967209642),(1220,3383643),(1223,3416379),(1224,8043618185727237677083),(1225,1134987379708313724),(1226,8523413693231168536710),(1227,136905372786869),(1228,109412029908202684592807978),(1230,124806650757288),(1231,30225396254380090508771338),(1235,8389492795),(1240,16980336852),(1241,1117010367546597430),(1247,1139547610090455154),(1248,120410952753266),(1250,62126433763345),(1252,139104932921458),(1254,1441184320109928477),(1255,1630361895557537869),(1256,8634112156672665083962),(1257,8671005662968670716111),(1259,8855419042361449373723),(1260,8486430102296889712670),(1261,517946396431958042),(1262,8633787858466026315806),(1263,11437499272096421175318),(1264,986406527370879090),(1266,8670987641972487217325),(1267,98967590625448),(1268,8486488679886760837327),(1270,75264524642109965081100456),(1271,1121528814272946385),(1272,1139543212648366268),(1274,11437373169657520111647),(1275,62126165319697),(1277,9298244509318241452204),(1280,1441184869798633497),(1281,950361788171845811),(1284,544997684231725112),(1285,9298275992726473170974),(1288,199018853261347),(1290,960749673774033640112840310822),(1295,4612203982416341590042),(1298,9187564043225106022514),(1299,96723363565939879458504734),(1300,1139543212648317098),(1301,277331515939561726011110653986),(1302,886437612163849164542370693178),(1304,15089999657227509891106),(1306,2072795),(1308,1058470171944280203),(1311,13355960682153647882282),(1312,1585333594590093344),(1313,1040455772629491847),(1317,1058466323049865370),(1318,1711436585461702716),(1319,252569993078367505851036745734),(1320,517973337956999210),(1322,986406529451376754),(1324,3449191),(1326,1135044010866016371),(1330,124259512524914),(1331,9298276030116244635762),(1332,4026990623),(1333,981902930495455347),(1334,1085496717511073962),(1336,136905574187238),(1337,1135044011470151795),(1339,183),(1340,1585329197348552721),(1341,16980213917),(1342,132505379938449),(1343,120410952876146),(1344,792729752825872427),(1346,1058466322915647686),(1350,120410617782426),(1351,792729752825061391),(1352,1035946126091075698),(1358,6107578442),(1361,108203325485551235583762470),(1362,14362820694),(1363,138554371817644),(1366,13356005721448725102666),(1367,1121528813870252208),(1371,111829881547431942942285874),(1376,16712007737),(1378,1010267275345448851108805279782),(1379,1116992773615460380),(1380,1139539913509298381),(1381,1441218403963764753),(1382,1441182120080048145),(1384,12214255646),(1390,1657386792527921231),(1400,136905372786872),(1402,9187239745015581425809),(1406,9187500967539139477657),(1413,13208413754460270772294),(1415,136904701657257),(1417,1117005969499996217),(1422,111829881506892948957519927),(1423,136905574195431),(1426,931005871798895159290219675704),(1427,708177872841491411418101317646),(1430,136905305669749),(1433,981871590654828571),(1435,10604445729),(1441,9298140900131283918875),(1443,9298240006262598221958),(1448,1666466560019808338),(1449,1116994972370288672),(1455,10604478497),(1457,9187564043226314358990),(1458,113260301500449),(1459,16711614581),(1460,16711065657),(1462,126454441230369),(1463,68723436552224),(1467,2072733),(1470,1139547059864403996),(1471,203417369329699),(1472,159),(1473,1085496716705276043),(1479,1035948325248606414),(1481,413),(1482,9150404802557564420126),(1492,563016477901586463),(1496,63475173277808086433841299),(1498,1085496717980950733),(1506,119857371365409),(1508,128653464518689),(1511,720928),(1514,1794205),(1517,136904768422005),(1531,1085496718383489169),(1537,1441220604195176480),(1539,1441220604195110944),(1541,1139547610493149365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c27a82230d69 0x80403582ad1332 0x220437a887f13a2 0x21f440e8877110e) (w 0x2e4c35c82b310f6 0x157439a804f14b2 0x15e02b8157006e 0x22fc46488990409)) (q (w 0x2e4c35c83a9104e 0x21613b804f0d4a 0x214102c3d51141 0xdb202bc2b300ae) (w 0x21619481bd059a 0xcc42f282970b99 0x8ac25180850467 0xab45208bcf0126))) (q (q (w 0x221c43f89d100d6 0x18ac43e881d10ee 0x29645c9870d0d72 0x9b2042c04f0ea6) (w 0x73c0e8811101c6 0x13ec1f7831b063a 0x1f9c56382ad12c2 0xd0c3f487eb0faa)) (q (w 0x1a945c986b90566 0x9dc2a48659009e 0xf6426487e107b2 0x157439a8057010a) (w 0x18ac01b80870186 0xbac3c340858b3e 0x1ae44c48b7710f6 0x221c10b885d033a)))) (q (q (q (w 0x141c4ba83bf073e 0x4b2043c085006e 0x21943dd80c3863e 0xefc1cf8a29040e) (w 0x4b610b850712ea 0x67446480c30fe1 0xbac18486ad0d72 0x21c096827716ee)) (q (w 0x25d4103839f077e 0x21401b85071452 0x21f409487dc810f 0x8ca061c87b103a) (w 0x128c25380c302ae 0xab4127822b018a 0x217437a806b0126 0x207443e862b14ee))) (q (q (w 0x1b0c4e8887f1102 0x1d4c52c88870a92 0x28d401b8087009e 0x155425c84728187) (w 0x1e8411b80170212 0xe7423b84788253 0x118428a82e701b6 0x101c4a583730d0a)) (q (w 0xe7c1d68401080a 0x5c52c87350252 0x13c2ae873f00ca 0x4dc11b87a109f6) (w 0x20ec46488dd11ca 0x167c01b816511aa 0x4b6172840081b7 0x1cfc39a8129073e))))) (q (q (q (q (w 0x245415880650aba 0x29dc432899110d6 0x167c315803702ca 0x4a60618087010a) (w 0x19410bca810e79 0x4dc11b823393b6 0x13ec307818085cf 0x33c17388c10256)) (q (w 0x25840628aa5039a 0x1d4c12780d901da 0x1ac1f786a514b2 0x36c16c8277009e) (w 0x21c042862b006e 0x2df2042c0c30252 0x13241a14087824e 0x3163848aa48187))) (q (q (w 0xd5a042ca350109 0xab459284a30bca 0x217437a844d00d6 0x1ae43b18a7701b7) (w 0x207444388831726 0x4a6042803710fa 0x2182178ca7710e1 0x21439e834b0c8e)) (q (w 0x22b2184cb930e1a 0x1922187c8c9078e 0x7fc4eb8449077a 0x2a3c4ed432382ca) (w 0x740f5832302da 0xc6c18e81cd035a 0xab44b0824f07de 0x1cf4187806b05b2)))) (q (q (q (w 0x21418482b304ee 0x19e45c987450d72 0xc2602786a50baa 0x38c01f831d041d) (w 0x29dc43889db02ba 0x242c09b8237002e 0x19e40b2883b1192 0x1042a6430f8baa)) (q (w 0xec2020c5d50dfe 0x1cc25c865f0d9a 0x5c02083238922 0x8dc3d0873f0856) (w 0x2064432899110da 0x22fc32440419726 0x5b2194c1370892 0x740f583290466))) (q (q (w 0xc6c18e81cd035a 0xab44b0824f07de 0x10413b806b05b2 0x2e4c35c830f14ee) (w 0x13c35285d50cf2 0x153c042830907ca 0x1bc0b6401d8252 0x4a61a588708083)) (q (w 0x293a119c25906c5 0x94c12b80e90636 0x1ac1b582ad12c2 0x2334415886904ee) (w 0x1a945c986b9114a 0xd2c3cb4309809e 0x28d400e430f8a0e 0x18ac02b886c803b)))))) (q (q (q (q (q (w 0x814392801d010a 0x745c9870d14ee 0x221c06d888280af 0x1d8c35c887d103a) (w 0x2b3423a40db9726 0x276c104820b0922 0x4dc11b80e901c6 0x2324472890b10e2)) (q (w 0x1ae40b288d51076 0x8162ea86791726 0x8e6463823910d9 0xe41cf84b90921) (w 0x1941f28721080a 0xac458580ff06e6 0x21a440c8865122a 0x13c52c816510d6))) (q (q (w 0x36c10282390856 0x2e4c02b83e514ee 0xac60428037003a 0x276c0b6820b0921) (w 0x3a407180cf0652 0x95c14c831b035a 0xab44b082bd04a6 0xac413b806b05b2)) (q (w 0x36c10282390856 0x1ae402b83e514ee 0x1a942ea86791726 0xdc042801d009e) (w 0x23ac39288ac80af 0x2da06dcb930e1a 0xbdc0498111063a 0x231c43684fb07de)))) (q (q (q (w 0x296445488d911c2 0x1cf42ae8735009e 0x1c9443040b7806e 0x602102cb930e1a) (w 0x2a9406c80cf09f6 0x11fc15e80cf8532 0x14bc102827705b2 0x75c06d80b70612)) (q (w 0x1d4c52c86a514ee 0xdc042801d009e 0xa843648380816f 0x2c94253802104a6) (w 0x24c03582ad08fe 0x1bd42268a2d1546 0x220c43f89d110ba 0x21f440e88871102))) (q (q (w 0x29645c987630d72 0x19640614021809e 0xb6416440c38a92 0x20ac434827700d6) (w 0x2e4c35c88d9119a 0x2a9206dc04f0d4a 0xfbc11e80d90aa2 0x231c053886d0e2a)) (q (w 0x1c02786a5018e 0xb94382873c814f 0x1e6448a8b0b06e6 0x296406d8b930856) (w 0xfba063c037009e 0x9dc16c847f019e 0x36c053852f018e 0xf9453b80210186))))) (q (q (q (q (w 0x13c3a98a59016e 0x15c01b8085003a 0x1bd4214843a803b 0x17841a08a7710ba) (w 0x221c444887f10ee 0x1d8c386887d103a 0x8601b801d1726 0x96c32484490bf9)) (q (w 0xc6c18e81d103d6 0x20fc13b82ad12c2 0x15e46f887311ae 0x18c440c82e11455) (w 0xb341908c030cae 0x26402b85e111b6 0x8453b83ff0716 0x1dc438686b90b3e))) (q (q (w 0x1a942ea86791726 0xdc2a7801d009e 0x232409b8a1e8043 0x654094405791e6) (w 0x23cc19080570f2e 0x15e2a788d5110e 0x24c425184a7089d 0x2165c98771081e)) (q (w 0x21ec1df89230ac5 0x21f444485e1010a 0xc42042c54f0a0e 0xc6c18e803f0b02) (w 0x26443982ad11e2 0x20fc59387a114ee 0x5944658b4311ae 0x175433c8b930d72)))) (q (q (q (w 0x152432c804f0d4a 0x2de1908ba8814f 0x112432440c3814e 0x94418d80e9018f) (w 0xab413d88f11596 0x235c41f88730766 0x2642b782070272 0xefc18785630ada)) (q (w 0x141c02b80850186 0x2e4c3b886b90a9e 0x152432c804f0d4a 0x842cf801d006e) (w 0x864047881e8043 0xb7c30b4057800e 0x1d8c3b884a3094e 0x14bc2f08b930d42))) (q (q (w 0x221c441888910fe 0x1b640534085903a 0x2e4c3868725115e 0x21428388f311da) (w 0x23540ca82f0814f 0xdc04280a7016e 0x86010854f003a 0x103c2bb841d0841)) (q (w 0x1b4c1a081550d5e 0x29e34d869f0d32 0x128c21289cf081d 0xab42018617065a) (w 0x29c13e82b305b2 0x195c13085cd0172 0x1d8c52c87530e6a 0x15742cf86c312f6))))))) (q (q (q (q (q (q (w 0x17543478b93009e 0x274404285490bc2 0x221c440888910fe 0x1102042c87d103a) (w 0x119432882e70dde 0xc6c18e81cd01c6 0x13d411e85d10b9a 0xab40828093049e)) (q (w 0x21cc04c827705b2 0x1aac52c875314ee 0x152427d804f0d86 0x23cc46b883f11ce) (w 0x74010808511be 0x15e42ab4093806e 0x89c12d40a78412 0x22c16881330c92))) (q (q (w 0x29c39e834b10e2 0x19e432c873503e2 0x15242ae8b6f05ee 0x237447285d509f6) (w 0xc842cf88d51076 0x7401080850126 0x21404980b7006e 0x22e01b801d0042)) (q (w 0x174403f80d908b9 0x21cc13b82d909ea 0x256c585837314ee 0x23cc47388ed09f6) (w 0x29645c9876311be 0x23aa03fc04f0ea6 0x2e4c3b888e5149a 0x22c03f83211752)))) (q (q (q (w 0x8400e8037010a 0x155c1e78108803b 0x1d043af886305f2 0x1d4c18d831d0ca2) (w 0x8bc2ab4021809e 0x7ac086407f8412 0xbdc411802103e6 0x3dc1ad408589f6)) (q (w 0x93c10b408b8ade 0xc6449d8a7a8127 0x217403582ad049e 0x1ae444382eb14ee) (w 0xa841ab40b79726 0x1bd403582ad164a 0x2f3c2518a7710ba 0x21f45a180b713ae))) (q (q (w 0x1d8c35c8887103a 0x264205bc0371726 0x73c4b040b994ee 0xbec07483290187) (w 0xab41f7822b0636 0x4dc413806b05b2 0x13c3528b930d72 0x4dc46488c10172)) (q (w 0x222205bc037016e 0x21c47940b9946a 0xccc0ce8504810f 0x1ae453b80c5015a) (w 0xfba067cb930e1a 0xdc06740db81da 0xf140dc40cf803a 0x12ac4b58505030e))))) (q (q (q (q (w 0x11442618bcf14ce 0x3dc2ca8bce81ef 0x21c09380cf0fe6 0xdc00e80b70172) (w 0x3de51a80b6819f 0x69c04680490049 0x295407a8a771326 0x25ac3d7845114fe)) (q (w 0x2f3c21585950956 0x5a4001402591da 0x943f94049812e 0x21c5c980cf01ee) (w 0x7405b80b9024e 0x24ec1b840258246 0x2a9418c88b3010f 0x1ac3b082ad049e))) (q (q (w 0x222439e834b10ba 0x175433c8b930d72 0x762046c64301b2 0x2c9412b82530542) (w 0x1bd403582f70866 0x2344418a7710ba 0x9400e8b930ec6 0x21fc443881d10fa)) (q (w 0x252c4ae408d806e 0x11d205bc505126e 0xfe4037825704a6 0x19c22283008173) (w 0x33e321854913ee 0x21c41ec8b770fe1 0x3de04688f314ee 0xab41278319010d)))) (q (q (q (w 0x21e5c986b900d6 0x26cc39f8a4112b1 0x2064430837900de 0x22c43b0890510ce) (w 0x1c340b2801f154a 0x5b400b82f31726 0x29dc32185d50cf2 0xe12084c037003a)) (q (w 0x77205bc0b70296 0x2dc062412780ce 0x190c38680d90212 0x2de00e80371726) (w 0x20cc46883f11189 0x3165c9870d0e4a 0x208c25184a7008d 0x20845e7873f05ee))) (q (q (w 0x22a44508b131146 0x3dc05b8a77018a 0x1242023c025011a 0x1c540718039024e) (w 0x20cc468886d02d6 0xe12062c01707ca 0x3643d28109867a 0x13e456481e68253)) (q (w 0x31421581291616 0x1ae4249855106e6 0x1940278a591726 0x3642ea867902da) (w 0x154406241298c86 0xf5c04840c581b2 0x139441440918f4a 0x197c27f80730072)))))) (q (q (q (q (q (w 0xee421884550e36 0x128c253848f06da 0x244585850b179e 0x124c1b883730796) (w 0x175437f83e50aa2 0x5c032804f14b2 0x3145c9842b01b2 0x740948505126e)) (q (w 0x11c04680f7016e 0x5b45c986b90c86 0xdc53b85d50cf2 0xe607b80f9004a) (w 0x7c4a682630149 0x1f443d788b3034e 0x93c55287f3024e 0xc1c1ec80e301ba))) (q (q (w 0x36453b88730132 0x19400b86b90cf2 0x8dc5c985d50c86 0xe446b883f1196) (w 0x234012801d01ee 0x36420988708073 0x11c53f80f8808f 0x190c06c801d0072)) (q (w 0x1cf2012c02514ee 0x71c17b403986ce 0x232409b8a7710e2 0x11e01288870642) (w 0x2ec2039c3e5003d 0x6e422a80f50f56 0x12943cd88831706 0x128c203841d0d2e)))) (q (q (q (w 0x195c498840f16a6 0xbac0918b930d72 0x7fc43d881d10fa 0x264403588db00e6) (w 0x1ae5c986b902ca 0x1ce40e820110f5 0x236c3a682e102e1 0x1cc19080991806)) (q (w 0x1ae432b854f00de 0x1ac0b686431726 0x175433c801d008e 0x1ce012862b14ee) (w 0x22cc1b883b70259 0x19403983ff01b2 0x19e4035864302da 0x29dc5c985d50d72))) (q (q (w 0x11c00e80250c56 0x4d40e8828080d7 0x1bd43b089f5047a 0xdc43f887b10ba) (w 0x39413f4073803a 0x219c32183770e9a 0x300c46d82e11322 0x29dc03983210132)) (q (w 0x1ae433c86a50cae 0x2a945c985d5009e 0x18ac00e804700d6 0x212415e4047804a) (w 0x30c324406b8f9e 0x1ac07484450502 0xcb402681350262 0x217437a8657055a))))) (q (q (q (q (w 0x2074443887f10f6 0x1ae402786a510fa 0x29dc01280371726 0x4dc471406b803a) (w 0x3c4432408d9322 0x2c401f80170922 0x1d340b681c70362 0x23414a864306ee)) (q (w 0xc846018575021e 0x175433c847700d6 0x18ac5c986b9001a 0x3653b8047004a) (w 0x11e443865700e5 0x1d84035c47b10c9 0x345528047011a 0x13c35c86790d4a))) (q (q (w 0x9453b8b930baa 0x504197892a801b 0x11405780eb0786 0x1ae425780490006) (w 0x18c2022cb930ee2 0x117a023c5110a1e 0x55c27a84cf016a 0x217440e862b09ae)) (q (w 0xd8427b887701b2 0xccc53f8a8d0a0a 0x12bc012803708a2 0x29dc37a801d001a) (w 0x1f3c42440498246 0x13d4352832d016a 0x2a94076804f05ee 0x21f400e80250092)))) (q (q (q (w 0xdc43f8887103a 0x12653b86f510ba 0x3400e80bb0c86 0x2360af8aa480e7) (w 0x29dc42e804900e6 0x3f407a87428093 0x141456383c514fe 0x2b419983d911b6)) (q (w 0x2e4c35c832105ee 0x2a941e8887080e7 0xc8417b857500e6 0xdc0128a770092) (w 0x1c34384801d001a 0x15d40398aa51726 0x29dc024832105ee 0xdc00e8025001a))) (q (q (w 0x7606c8384801b 0xf1453684f709ad 0x1944a1402593c2 0x1d840ac80498246) (w 0x56c044876c80e7 0xc53b809a8123 0x63c0064099895e 0xb8c18c89f0801b)) (q (w 0xc9204dc8ff049e 0x45c55740af8a82 0x342a0809b015e 0x187c3008a7c8163) (w 0x29cc00640b592e2 0x150405880b5016f 0xf6c21a40b1801a 0x9aa05ac00d0e5e)))))))) (q (q (q (q (q (q (q (w 0x8ec55781f7048e 0x142406b80b5015e 0x27b2057c00d0162 0x7a40da82651816) (w 0x2d62a0823b155e 0x2dc05a891f14f9 0x340588509015e 0x341628a24815f)) (q (w 0x2d612f873c8163 0x2be05782e50161 0x22a441988d10405 0x132058c2dd13ae) (w 0x594058841103fe 0x2c205bc0af05ba 0x1cf41a582db0822 0x2bc05b851305ba))) (q (q (w 0x95c1af40b1881e 0x21b4190815c816f 0x2ee4eb88ed1106 0xdfa061c91910ed) (w 0x7c04640c5803e 0x128416e80c3026e 0x37653b808d881e 0x109a05bc2d5016d)) (q (w 0x2c406e40f180e2 0x72c38f40dd815e 0x4ec2678aa507d2 0x3d62ea82f3081e) (w 0xe4423080151211 0x1c7c24986a7066a 0x2a94075809e81ef 0x3d406c816901ee)))) (q (q (q (w 0x1bfc20681f90262 0x21dc2ea840f0cf2 0x27e43e881d10fe 0x29f42de85890511) (w 0x27e04f887a81eb 0x22fc43281951195 0xc1c1f08aa481ef 0x5c39f81df0022)) (q (w 0x3dc3d08237026e 0x141c2a78775013e 0x2182008c5d50cf2 0x125c0728b7f054e) (w 0x10e4076894f179e 0xf8400b8aa50b86 0xf4c3d08237026e 0x1bfc3a9801103ae))) (q (q (w 0x29dc06e85d5009e 0x1e6c13280f48023 0x39643b8a9106fa 0x2a941f68075179d) (w 0xb3408380f101ca 0x1c3433c82f30dfe 0x21dc42e8b930baa 0x1d643e881d10f6)) (q (w 0x11ec07ac8b102f9 0x2a9207bc01f154a 0x1e8407680f9809a 0x3dc45081ff10c2) (w 0x3740b2835100ea 0x234008800d14ee 0x3e2008ca770022 0x1bfc33c8137061a))))) (q (q (q (q (w 0x23604f80758baa 0x60a07bc4311301 0x177c07b8aa5087a 0x44403f812b0ba2) (w 0x230c1fc827709f6 0x209c45f88a110ca 0x1a9404f808d1182 0x157439a804f0ea6)) (q (w 0x1d41e9407f801a 0x29dc06e807f03ae 0x120424240758022 0x7c552837901da) (w 0xb3408380f10692 0x1c3433c82f30972 0x22045c985d5074e 0x207443f887710ba))) (q (q (w 0x236062807f90fa 0x228400f80f51549 0x4403a801f811a 0x123a008ca7701ba) (w 0x2d8a03acb1f08de 0x2362a0809b0a12 0x27e60182cf15e1 0xb34075840b0675)) (q (w 0x31641988d102a6 0x1e6c0c682e5155d 0x29ca07ac87706fa 0x3d600680f5011a) (w 0x35c12385170e5d 0x15041a8809b0a12 0x177c04589648137 0x2c7c12f8321059e)))) (q (q (q (w 0x46a045c87315e2 0x2bc44cb8075059e 0x59404d83510116 0xa6a03ac0f5001a) (w 0x235c41f88af0a9e 0x2d8c04f850910e6 0x23435c86a50cb2 0x2a945c9804f0a92)) (q (w 0x1d600680f500ea 0xc4c03782cd0481 0x3b40ac80f10936 0x21dc42e8bcf06f2) (w 0x1c3443e881d10fe 0x1be2ea86791726 0x1d7c1c7850b10c5 0x8f402c812f05a2))) (q (q (w 0x19e413b80ed0ec2 0x13c3a986a50baa 0x26e51a8010811b 0x267c29d822305c5) (w 0x155408683ab039e 0x15bc296829314a2 0x4943c785bf109e 0x29f443e82650e16)) (q (w 0x1e6c44089d10e7a 0x21741b8837d176a 0x2e3c283887f10ee 0xcdc149825a813f) (w 0x2dbc05381f50f1e 0x3cc3cc891514ba 0x219c40c887310d6 0x13c52c859f10d2)))))) (q (q (q (q (q (w 0x3d6168825a81af 0x300c27d80a703e2 0x1e8c3c987a716de 0x2e4c35c87af0f4a) (w 0x233c0ca88e681ef 0x214104819081f3 0x237c46b8a5109f6 0x2844027875314b2)) (q (w 0x7c411180f481fb 0x2dbc60187b9008e 0x3e450880fd0642 0x3dc13281250ade) (w 0xdc45da80d704ee 0x1dc435c859f0c1a 0xdf439e85071726 0x173206bcb8f013e))) (q (q (w 0x13ec13b8c0316d2 0x229c4528861115e 0x27c1b88bb501ae 0x1d4c5c986b9171e) (w 0x54a04fc507009e 0x3b40468321008e 0xd22046cb930ee2 0x1b2c075840b0082)) (q (w 0xde416681530902 0x2344348867179e 0x19e45c9870d050e 0x13c52c85d505e6) (w 0x1940e680928083 0x56408e8b6f0f72 0x10443088af04ee 0x26c04f8aa500de)))) (q (q (q (w 0x157433c86a50e6a 0x183403a85d5009e 0x10653b8011001a 0x1be538843116a1) (w 0xdc422384710a8d 0x2e4c386838c80eb 0x20bc393883e8127 0x21da04fc1af0366)) (q (w 0xb340a740d7843e 0x206406684a102a6 0x1c34430886710ba 0x3362ea86e71726) (w 0x24c08e81ad0119 0x21b2075c04f0d4a 0x3d642e887300ba 0xb541688223018d))) (q (q (w 0xc8460187b902ba 0x20cc46888ed07f2 0x19e40788b930d72 0x24c42b82770baa) (w 0x10404d80d701ea 0x3441d140c794ee 0x140c51a84510a82 0x48c26f40d18666)) (q (w 0xda42fb8371151a 0x29fc47a80d90a3a 0x30e061833308a2 0x1fb207bc9c10375) (w 0xef405c40fd97aa 0x3c407e807d013e 0x17541ec87450cf2 0x140c51a84511726))))) (q (q (q (q (w 0x22a43e488a680fb 0x344061807d115e 0x2b41998a350a06 0x340638a770022) (w 0x994497862880fb 0xb3c4e640c38a82 0x34626486870fb6 0xf02066c0cd1549)) (q (w 0x3141de80b9035e 0x190c26780710126 0x2e4c3a2870d01da 0x2bc0668a3501ae) (w 0x29dc008807d154a 0x1f6068885c80e3 0x217403e86ed10e5 0x1f65c987710d72))) (q (q (w 0xb040f681ad0485 0x24e13b89df025e 0xd9426787770d09 0x2e62fb8622815f) (w 0x4e00983fb0bb9 0xfca062c2cf0479 0x14cc13640cd85fa 0x17340c080b30542)) (q (w 0x1d4c52c83050ba2 0x3642a48659009e 0x2e4c3b880cc8167 0x173428880b2819b) (w 0x276c27d82250416 0x13c3a9815d04ee 0x103a059c64301d2 0x89410740d1882e)))) (q (q (q (w 0x276c07181af007e 0x230200bc01702ba 0x6cc1c4403f809a 0x24016861c81af) (w 0xccc03f887a805b 0x141442e80ed154a 0x3f61728a8480ff 0x220a083c4391539)) (q (w 0x43643d879b14f2 0x2032087c559081d 0x173208bc8010e4a 0x29c440485df13ba) (w 0x46e02787530216 0x4964df8a030bad 0x602093c3331549 0x277413b89df01b2))) (q (q (w 0x1d4c52c85490d56 0x282c0c94129809e 0x4ae3fe880913ba 0x1cf2096c56f0ad5) (w 0x92439e41398422 0x506125873c8277 0x1cf20a7c9e50e79 0x120c39e41538d8a)) (q (w 0x56e337873c82ab 0x1cf20afc2450e79 0x216c39e41699472 0x5c61da873c82d7) (w 0x1cf20bec6f10e79 0x290c39e408f811e 0x61e148873c8303 0x1cf20c9c28b0e79))))))) (q (q (q (q (q (q (w 0xc2c39e41a78bf2 0x16e02d873c8367 0x1cf20dcc9850e79 0x39439e40c38186) (w 0x22e045873c81cb 0x1cf203cc0790e79 0x2430e405780ae 0x1fd401688128377)) (q (w 0x10e4089402d900e 0x72e37086228227 0x76627c8b1d0a05 0xdb412982a10379) (w 0x2dc30b82ad01a2 0x6ec25184a706be 0x282421986b90ec6 0x14bc40387f51726))) (q (q (w 0x202415988b9101a 0x672068c00d1022 0x3445c986b905d2 0xbda068c00d1022) (w 0x1ff44098321005a 0x101c42a85ba805b 0x93c412852d096a 0xbdc1ac87630376)) (q (w 0xc84016880d1726 0x202445c80d11026 0x3415987fd1022 0x834146402d9702) (w 0x4544b840d1893a 0x45624e80350a5a 0x84a0b6c01702d9 0x17220eec667096e)))) (q (q (q (w 0x1ea0efc5071592 0x1d840ac823d03a2 0x1ff443f888313ee 0x6b42a486ab0cf6) (w 0xc4c00d82c680f7 0x250c43d81310872 0x3b4091803d00ca 0x1ff4441876102b2)) (q (w 0x19ec5c9870d103a 0xacc01d83e50a92 0x12042bf85368263 0x170c5e7832913ae) (w 0x644a1840b0922 0xf40978065035a 0x1d840ac811d0246 0x79e159803b07ca))) (q (q (w 0xa220f4c1df0059 0xaac17b41ed901e 0x7b60f6831903eb 0x21f4441807b1071) (w 0x125c1ab407b903a 0x201c4068bcf03ef 0x1ec18d80db0fea 0xec15582f71046)) (q (w 0xacc1f281e903da 0x26c08b407b805a 0x1ee03d8b930e1a 0x45e1478af510a1) (w 0x36439c81131789 0x9dc0dd817f022e 0x1264283818f02d6 0x1ec5af8285166e))))) (q (q (q (q (w 0x2cdc5af81dd005a 0x1ee5c0802d00f6 0x44e288850b0b99 0x129208bcb810ff9) (w 0x54c207837108c2 0x208c4fb832b0f36 0x222443e881d14d2 0x107c20b832283d3)) (q (w 0xf44a1840f10f6 0x133c32180650246 0x20742a782b903a2 0x2f6a0fcc3e510fe) (w 0x10c428c85b30a5a 0x364249848f06e6 0x29642a486ab0582 0x118423c41ff809e))) (q (q (w 0x105c0a983711262 0x103c086887b0836 0x190c03281231286 0x7e40ff82b7099e) (w 0x11dc0f482cf05ae 0x18343fe80c70262 0x1ec2ea897b10fa 0x2e04441887f005a)) (q (w 0x1924224816c8263 0xfbc115831b01d2 0x152433d8a691046 0x9dc02787530226) (w 0x744224864282db 0xc740ff86490572 0xb4412e81e705c6 0x31c05b816d059e)))) (q (q (q (w 0x204c41f88df11da 0x19643a98113032a 0x1ae43a2867b0d56 0x153c5c98549009e) (w 0x4c413b807b005a 0x81c09641319702 0x10e43dc8a9d134e 0x9dc02881bb178a)) (q (w 0x81c42a8564825b 0x9dc0f4c0510f72 0x4c4283807b050a 0x5c32141319702) (w 0x6544098b271686 0x13c33d87530226 0x76a00bc2770a92 0xd8447787dd0246))) (q (q (w 0x76e43e881d00ae 0x76c0fcc0730075 0x19e409882b303b7 0xcfa0ffc07b0baa) (w 0x100418b83f5073e 0x101c20d84170cc6 0x21ec069840f1262 0x4c430681ff021a)) (q (w 0x25ec37f887d103a 0x1dc403d88890baa 0xb45c986b9016e 0x7fe3fe81d71106) (w 0x1c10c808f1325 0x204c1ec87f303f2 0x7e62a4867b0566 0x1260e38049099d)))))) (q (q (q (q (q (w 0x124404817b01f9 0xb444a382b5056e 0x2dbc601804703e2 0x1b6427c81f90642) (w 0x2e4c3b886b90a9e 0x13c52c85490cb2 0x36408487ae8093 0x19432180cf0076)) (q (w 0x23b45938b43060e 0x1ec409883f11ae 0x152433d81310566 0x42600d851881fb) (w 0x27144d384910b46 0x71c01e89d7123a 0x2dbc0278a59099e 0x2e4c35c8c030642))) (q (q (w 0x80602e880c82f7 0xad415b827502f6 0x7c416889470362 0xc845b78c03008e) (w 0x153c1f2804901fa 0x1dc435c81ff00f6 0x1262a486591726 0x1c344768725115d)) (q (w 0x42445240fd9726 0x269c1b584910b46 0x2dbc0278a590316 0x4cc2678771008e) (w 0x2e4c35c8c03038e 0x35c56241098642 0x236445480f100b2 0x19ec0e381330212)))) (q (q (q (w 0xad40d8804f14b2 0xb444a38275056e 0x2dbc0f885490cb2 0x1dc402386b91806) (w 0x3f410083211726 0x4408740598a9e 0x1834024805881fb 0x7fc098802d00f6)) (q (w 0x250c0178a4a8093 0x1265c08048805f 0x2424c80d3004d 0x4045e240599702) (w 0xb403d828500a2 0x1665c0804900b2 0x126c4d3857b07d5 0x22ac2ac862d0886))) (q (q (w 0x11c0dd8379031e 0x1c342a784af0642 0xbcc3738b930ee2 0xa1c5b680510baa) (w 0x6ec0278a5916ca 0x15a40ba83e68203 0xe7c1d0856f0936 0x1b944d387690c5a)) (q (w 0x63c455855909b2 0x19645c9870d0376 0xc842ea86e70a92 0x1445b28101178a) (w 0x1ec3068b6d050a 0x16401680490262 0x23bc31a40499702 0x15bc039803b00ae))))) (q (q (q (q (w 0x28d41df88890ac6 0x19ec5c987710566 0xaa40b140578a92 0x1e0c0d580630c46) (w 0x207c0b3860501aa 0x5540b88371109e 0x48c175869703de 0x101c162887b009a)) (q (w 0x141c3fe8057081e 0x1aca02cc049005a 0x1d8424b8a9d026a 0xe6402c803b0872) (w 0x15c43d840f1262 0x153c159887d0ffa 0x141c2a4867b07ca 0xf9409e81f880af))) (q (q (w 0x2c2a78017032a 0x1d4c13b81130092 0x2e0402b802d009e 0x1dc435c86ec8017) (w 0x19ec0ed40579726 0x1241f2813d0a92 0x1663fe82b3005a 0x13a4196822f05c5)) (q (w 0x198c1cc8419062e 0x16443d840f1262 0x153c0b3879b159a 0x1dc435c859f0c1a) (w 0x222443e881d1726 0xf94024802d027a 0xea02cc00b1702 0x2d0c0d98643003a)))) (q (q (q (w 0x152433d881303f2 0x1241f2814b027a 0xdc200ec2b3005a 0x300c16780638172) (w 0x52c5c986b9003a 0x164005802d0092 0x57c2de400b9702 0x762c48423076e)) (q (w 0x158c1b889ef13a5 0x1ba202cc507077e 0x2f4247407b8b16 0x23c223856d036e) (w 0x134a047c007077e 0x15b42b2839f0ade 0x127c0708234817b 0x356159803b0f7a))) (q (q (w 0x1ea070c2c313a5 0xbbc081845b080e 0x1ee25b8063059e 0x4061ba80650121) (w 0xa12081c16704d1 0x41c43d4109825a 0x124081800a820f 0x10602087fc8017)) (q (w 0x232081cb8f06e1 0x6544578813107e 0x44c51a81030076 0x153c159804f0ea6) (w 0x9dc2838bb50c1a 0x124005802d0082 0x9dc51a81e8811b 0x236283808d050a))))))))) (q (q (q (q (q (q (q (q (w 0x1dd42a780170081 0x2c0248507011a 0x12404687750212 0x2365c085070016) (w 0x13c3a9811304a9 0x26401d410384ee 0x21fc43b87fd01ca 0x1f8204ccb81103a)) (q (w 0x2c40083d917aa 0x940a680f681cb 0x2102012ca350666 0x18c16782ef1806) (w 0x28d40518155176a 0x237c076800281ef 0x13c52c82871026 0x20244ec81a08007))) (q (q (w 0xb54168819b128e 0xc845b78c03008e 0xa1c07b84f90006 0x1ae42a780250076) (w 0x152432c8b930ee2 0x394257804f14b2 0xacc51a800b0132 0x23401680491702)) (q (w 0x2dbc10a87d0804b 0xb5c25f8a00808f 0x2e4c35c88130fa2 0x35c15a8a1481ef) (w 0x251c099812f0892 0xb5416881c701e2 0x1f1c3da87c50f66 0x3dc0d183211806)))) (q (q (q (w 0x18342a78025008e 0x19ec5c986b90b3e 0x13c52c85490cb2 0x28d4005809901ca) (w 0xb40248b810566 0x440654025811a 0x15c409404783fa 0x11c00887fd0133)) (q (w 0x1245c0800b004a 0x143354025805a 0x6a407380ef027e 0x152432c84f506ee) (w 0x28c0aa8850800b 0x162c57e40479702 0x14b45fb85b900c6 0x16c02384f90a2a))) (q (q (w 0x29640c68b81031e 0x2cdc5b28379009e 0x940dd8b6d0932 0xb4024808d1702) (w 0x127414e400b8016 0xec5c080259022 0x42c159800b00a6 0x14c087402d8016)) (q (w 0xb60168b810016 0xc6c0f581ad0705 0xbdc4118105063a 0x1d4c08985490d56) (w 0x6a2023c277009e 0x1a2c1e6867d063a 0x14e42f2814503aa 0x263c35580ef01ce))))) (q (q (q (q (w 0x152427a80350a36 0x144c24e82770aba 0x204441b802d0376 0x1fd43fe880d0566) (w 0x2e040058053100e 0xd64be80d0805b 0x2ddc4098a0b055d 0x1261598811106e)) (q (w 0x204c2c380350339 0x65a01ac49d0736 0x1ab4181820714da 0x70c35c80d91666) (w 0x1f4c18f88350192 0x20dc01a803b0092 0xd613b82b31022 0x127408a84ef1025))) (q (q (w 0x204441b80350376 0x2c02987fd0566 0xf8a016cb81005a 0xb400580531702) (w 0xd602387fc805b 0x126005810b0135 0x21f443d814303ed 0x29a44118bcf103a)) (q (w 0xec0058513008e 0xec07681990566 0xd4029c2b30092 0xd60058513146a) (w 0x1d4c16d81e710f5 0x19e41f287450d56 0x2c45c98549009e 0x2c28982b30dba)))) (q (q (q (w 0xb4416a804900b7 0x12427688508093 0x5ac01a82cf146a 0xd6016800b161e) (w 0x126005810b0161 0xdc4300846d0a8d 0x1ae405b89d6811b 0x3b45c9805b0c86)) (q (w 0x14c16882b30076 0x11a024ca350092 0x144c33f87b305ae 0x1514560804680a7) (w 0xf5c2b4405b8a26 0x26742c78139011a 0x15a2029c05300b6 0x26742c781390792))) (q (q (w 0x136c3d9867f0436 0x10e43aa82f30dfe 0x2014029803b03b2 0xd451a80490ffa) (w 0xd6159802d0016 0x7f40dc877f0369 0x2c01680350a82 0x63c42840359702)) (q (w 0x2c3c0b58b370cfe 0xd4005802d1702 0x163c09c805e8093 0x19fc007821b133a) (w 0x2e0424c8b3716be 0x12401a800b005a 0x13c3a9824c801f 0x1ff40758876806b)))))) (q (q (q (q (q (w 0x22ea024c02d0c1a 0xc74023883f05aa 0x9dc0898303032a 0x2c289854f0092) (w 0x152432c800f0c1a 0x14e016804f0ea6 0x2fc5ea88fb02c1 0xac3118b47059e)) (q (w 0x1b6415980530076 0x2c1b98169001e 0xae01685d50dce 0x126459b86391329) (w 0x1814015817f0012 0x14ac149834506e2 0x4ec3fb839f13ce 0x81c2b18b81161e))) (q (q (w 0xb436c89870b3a 0xb4539800b001e 0xae0f1800b001e 0x276c2e8812305e9) (w 0x14e027875304ee 0x1ca02dc0c70ff9 0x2e0402fc7fd050a 0xefc2b4820700a6)) (q (w 0x122039c5490cf6 0x3ac4094049850a 0x18342a78103032a 0x12413b8113001e) (w 0x236016804f0ea6 0x13e4103856100a5 0x86c57e862280a7 0x9dc59b85cd0bbe)))) (q (q (q (w 0x1cc5c08049011a 0x1d401d859d09f2 0xacc005800f0056 0x126016804f0ea6) (w 0x122039c28500b5 0x2c016800f14e6 0x54c0a0822c8093 0x1d602483bb0ad2)) (q (w 0x14e004805303ad 0x131c5c08b5f0119 0x15a403a80530076 0x1241dd802b0566) (w 0x14e5c0805a8057 0x29cc02483df0055 0xae007800b005a 0x3c00bc54f002d))) (q (q (w 0x4b203acb810093 0x2e045e2408d9702 0x2c03a808d03b2 0x1d60278753001e) (w 0xff420280d3085d 0xd42ef86250a3a 0x15a43de84f912be 0x10e41cf84db0ac6)) (q (w 0xbcc03a887b020e 0x3c2ce802b0baa 0xb4005810b0076 0x2e0414240758566) (w 0x3c00b81d6811b 0x1d401580179702 0x2fe5c080728147 0x6ec09681d91789))))) (q (q (q (q (w 0x13c3a98b810193 0x2fc007802b0016 0xfda03ac0750146 0xf7426f816f00d2) (w 0xcb45c081bd0ffa 0xb54361867b06ba 0x8cc12c871705a2 0x21ec3cd810d083e)) (q (w 0x207443e88831112 0x1d40a980490016 0x9a45c0800f0056 0x23b2034c07502a6) (w 0x65412e883f0242 0x11c32c87530226 0x2e4c2a4804f0206 0x1d4c064407584ee))) (q (q (w 0x2e04007800b009e 0x1a400b80a3817e 0x86c0bb40178056 0x42c01580d515e2) (w 0x1a6005802d002e 0x1a4015c02b0091 0x2c0c382691702 0x1a6039802d002e)) (q (w 0x103c20380b5155d 0xac5c08068816b 0x15040bc8a5c8057 0xae5c0802a80d3) (w 0xac5c08069166d 0xb40058017001e 0xae494805e802f 0x3b40a4834d0fe5)))) (q (q (q (w 0x9dc4d38813005e 0x2e040e0803b0056 0x15a404e856f0216 0x2c1598007077e) (w 0xae00b8139001e 0x2e0408582db0ff9 0x2c28982b310f6 0x122017c02b07ca)) (q (w 0xae5c0802f0056 0x1834029854f00e9 0xb4007802b0a26 0x204310402f8016) (w 0x93c133842d0c12 0xac017823b124a 0x724007800b005a 0x2e04014402b802e))) (q (q (w 0x2b040fd40298056 0x73405e84f90a3e 0x10e406983210f86 0x2f1424c8051034e) (w 0x2345c081390376 0x5c007802d0016 0xaa007c0290056 0x3e00780290146)) (q (w 0x1b40e9814f06e1 0x5c45a38013038a 0x140c36c815b0302 0xacc016801384de) (w 0x8c038800b001e 0x2e04005800f0a9e 0x153c0c78022802f 0x2e0400b800b001e))))))) (q (q (q (q (q (q (w 0x3042fb8370802f 0x140c00b80550f6e 0xacc005802d001e 0xec29781288017) (w 0x1ff445c8025101a 0xacc00688111012 0x28d40d2400f8016 0x82451f4017801e)) (q (w 0x1d1c23a8093073e 0x47403281330032 0x19ec07681590ec2 0x157439a85490d56) (w 0x9dc08982b30076 0x218a011c04f0ea6 0x1d6423a84fb014e 0x1124099809305a2))) (q (q (w 0x3b40ac8761047a 0x1cd42a486ab0cf6 0x1d4c13b81130aba 0x27c05b82cb009e) (w 0x9607c8b930d72 0xbdc014c3571045 0x1a3c15a8271086e 0xdcc2ef82830b9a)) (q (w 0x17241b78a6b14e2 0x21f440e804f0ea6 0x2c44089d110fe 0x17ca015c87b1106) (w 0x119c07f83f70eba 0x5643b08271074a 0xec55b8439006a 0x19ec159862b0056)))) (q (q (q (w 0x1d4c2ea82f30a92 0x21fc40e860d009e 0x21ec005888113a2 0x2ab406980888057) (w 0xac444810d081e 0x274444088830ffa 0x157439a8b930e1a 0xae00b800f0016)) (q (w 0x5b446181370439 0x1d4c13b8113105e 0x2cb42e6402d809e 0x13c3a9827709f6) (w 0x38c07481be805f 0x1e1440b89db019e 0x19ec01788c1123a 0x1d4c13b81130a92))) (q (q (w 0x1ae405b802d009e 0x276a017c00b1726 0x2dfc2ec88270962 0x2dc016802f035e) (w 0x13c3a98b930d72 0xb6005855d0e6a 0x275c042835302b9 0x20cc46c88e103ca)) (q (w 0x9dc089855d0e6a 0xbe005804f0ea6 0x18ac01783e50059 0x46c01d402d8c1a) (w 0x3c159802d11a6 0x1d4c0158277002e 0x2d0a016c00b009e 0x2c04f80b3019a))))) (q (q (q (q (w 0xbc48e803e805f 0x8c00a8024805f 0x27c05b802f0076 0x1ae415980f90176) (w 0x3c306800b1726 0xb4c016802b002e 0x5c07e802b005a 0x60c09980fa801f)) (q (w 0x1aac076811d035a 0x5613b81bb0a92 0x29c00a87c91019 0x10f42e6855d0e6a) (w 0x13c3a984fb0ba2 0x2f1401881bb04ee 0x2db404684fb163a 0x1d4c00781bb1792))) (q (q (w 0x2a2007c00b009e 0x2e04007401784a6 0x4cc00c8092801f 0x47407681590ec2) (w 0x3c085805a8047 0x21ea015cb81004b 0x3b41f281e1146a 0x3c28987fd00b6)) (q (w 0x2e04159803b103a 0x2e0445c402b8056 0x144c02382b3006e 0xbe51a80b0805b) (w 0x2b7409083530aa5 0x177c2e6880d0e8a 0x1fd4400880b0c46 0x42c560852d005e)))) (q (q (q (w 0x1d4c2a486591726 0xb641678277009e 0xb40058513008e 0x1402017c00f0056) (w 0x1d4c262880516ce 0x72c159803b009e 0xacc017803b0046 0xb3c2a486ab0cf6)) (q (w 0xac0168513008e 0x2e041748b81001e 0xc4c2e3876a8057 0x124400c801b0582) (w 0x21ec003881f0156 0x5643b081e1007a 0x604012803b01da 0xacc039895307ca))) (q (q (w 0x19ec3a285130a12 0x220440e85490d56 0x2e4c441802b1112 0x1e00787fd0016) (w 0x227a00cc071001d 0x20045b784f3002e 0x6440987f5101a 0x1d14386800f0a26)) (q (w 0xb4416c800b1726 0x15c45b38630802f 0x8c409880d0642 0xacc00b810b0076) (w 0x1aac33d8b930ee2 0xac00580f90a92 0xb42898047059e 0x1e5c0800f000e)))))) (q (q (q (q (q (w 0x2c01983391155 0x2e04003808d0056 0x3e0068116800f 0x26fc09282a51241) (w 0x5e003800b0566 0x42c34380c50075 0x429d40198566 0x88414b88490aae)) (q (w 0x24342cc80190ade 0x207403881f50632 0x1524355888110fa 0x1ae405b855d0e6a) (w 0x141427c85f51726 0x2c441800f002e 0x17ba000c117000e 0x1d7c3b58bcf08ce))) (q (q (w 0x1834193832b1462 0x2dc43e881d001e 0x22240038b930d72 0x2c44088830002) (w 0x2e044064001811a 0xa200cc00d001f 0x1fd440384a30636 0xa745ca88b91022)) (q (w 0x2e04159800d0002 0x6e08f80198032 0x141400083dd07dd 0x1c155800b002e) (w 0x372012c01b0047 0x5c2828025146a 0x1e2012c01b0016 0x20d440282cf0172)))) (q (q (q (w 0x1fd45bb87d30096 0x2e045c986b9100e 0xa40c9840e8053 0x40128b81068e) (w 0x1c00580170a0a 0x8c40640258036 0x945c0880d00e2 0x6c00580170a0a)) (q (w 0x204a00bcb8105d2 0x2e0419c401b9702 0x400b80190066 0x6600c81510016) (w 0x232a011c4c300f1 0xacc1998b43009a 0x2c00b8505000e 0x299404184bc804b))) (q (q (w 0x1d8418380650246 0xacc012803b02b2 0x152433d8505000e 0xea012c00b002e) (w 0x22bc25783330006 0xacc01280110007 0x2c2828017000e 0xf44093402582ca)) (q (w 0x300c0e3805d13ae 0x1c15980250642 0x141400c860d0002 0x960058b930d72) (w 0xa601280170035 0x4014805d001d 0x8c41714025804a 0x126c3d78259083e))))) (q (q (q (q (w 0xc1c05782d10046 0x1fcc01d80ed01b6 0xacc03883d90216 0x144c00c860d0002) (w 0x19ec3a2883f004a 0x2e4c35c80b70a92 0x5c00d801711da 0x183400383d08037)) (q (w 0xec00780010032 0x9402e82b30216 0x3a003c0010036 0x9402e800700e2) (w 0x142003c0010036 0x1f240a8400f9702 0x5c0038033001e 0x21a000c0010016))) (q (q (w 0x2e5418f87d30996 0x343fe88110566 0x1e08f8b810002 0x26fc09282a30d0d) (w 0x73c042816c801f 0x1aac0828047035a 0x44c2ae87350a92 0x5e027875304ee)) (q (w 0x26a00cc3950321 0x18340fe895108b2 0x6200dc001000e 0x152432c84fb0042) (w 0x44c2ae873514b2 0xb54027875304ee 0x6e5c0801a8033 0x5f40da8603163d)))) (q (q (q (w 0x15040fe800b0a12 0x6a010c001000e 0x2e040654023811a 0x1aac00081fd047a) (w 0x6c0dd80070a92 0x2db2012c02304ee 0xc0c5c081af0032 0x8c13b802506aa)) (q (w 0x42cf85490cb2 0xcc003860d0c56 0x1414007801b0016 0x6e003800b0566) (w 0x6c2a089c90042 0x4aa003c001000e 0x13c3a9800d1702 0x10a00dc00b000e))) (q (q (w 0x862a4867b00ce 0x624222827909e9 0x1924398839703a2 0xcac1968a31037a) (w 0x29645c986b906b6 0x2d9c2e64023809e 0xa60278753004b 0x5bc1cb80ff05d9)) (q (w 0xa413c82b7056a 0x2b340108023059e 0x1ff402081670f36 0x19ec5c986b90b3e) (w 0x18340278a590a92 0x21f440e80010036 0x21fc00589d11102 0x8e5c080071112)))))))) (q (q (q (w 0x1ae460180171025 0x6446f40179726 0x3e400b8057107e 0x8c5c0860d0b3e) (w 0x6c00580070002 0x4fa00cc08d002f 0xa0c0ae829f0cda 0xde41908015000a)) (q (w 0x2d9421e82870222 0x59c05385cd0ba2 0x126427d8ab702ae 0x2e040288b6d16be) (w 0x5c01981bb0002 0x1cd4027875314b2 0x9dc00580070aba 0xfdc02640058032))) (q (w 0x7ac19981bd10f6 0x8f415d80e90076 0x1aac28282b309ea 0x1443e881d0a92) (w 0xd6c196832b1046 0x22240058b930d72 0x15800e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107651127),(1,2810206992347559017934477883863157941295570976),(2,126456320385079),(3,16980066359),(4,1761313),(5,15772106807),(6,16644522015),(7,9335174021861546049650),(8,981897980946939935),(9,75264487766638966628335730),(10,569508635261961551079587184671),(14,132506923425997),(15,4746653365566620219455362654535711),(16,3948044602131592912907),(18,13651712112015071526962),(19,581901339779394358797111902350),(25,15704342561),(28,132506990575761),(29,14362787926),(34,2442101759366151978968425057591092927604711451),(39,420),(40,138549069316129),(43,136897586749472),(44,5050916749441079879894717387341939),(46,68727060520992),(49,136902889373810),(53,65893172175685727096668191),(55,111834825873892274584051810),(59,34759975013188160801030170),(61,338961285213533793600521621701396613521440),(62,616560335115751791075000582175),(63,38884584341005147117950902971840847895),(69,623997044324473744316728524832),(70,12482723873),(71,8670987648570228383951),(72,62567150450233997135175702),(75,463918595677175822),(76,9298280496322207547422),(80,64684246675877801239207990),(83,13356005718149585920045),(86,986406528108871734),(90,136905372786720),(92,136903493353586),(94,71032730596361442968617020),(97,623997044324473761918780317810),(99,927843785537486879),(105,13892722831),(109,3209999211993493667871),(111,963870386419859479),(112,616566986015756821276210618482),(121,1135009372893020214),(122,9298239979326978572320),(123,76168156491464247265910816),(128,512544959402277899779556237334),(133,15503909071),(139,12482723870),(140,12212194965348715659298),(158,139104932995150),(160,1400975),(163,442401),(179,16174932113),(184,129207784562827),(185,136350046027809),(194,8043618185734082969631),(195,1121528813870243985),(198,16174686353),(221,704545),(238,9335174026807401980018),(239,76473745650167121278787699),(246,9335174015814231539744),(276,1121520566727778418),(281,7583760401),(287,8744693534779314937998),(301,277328793864097631546246447120),(308,1179681),(324,1121514518406971506),(330,450647957179610338971116322833),(341,139104931954745),(354,136905372598441),(365,36225803781362843976263949142540419103),(394,1139547611030405333),(409,8338914727845095194738),(445,8855491099960185692214),(451,76171477040524195503800350),(471,12175256455500821782538),(503,2176968032515577339926),(516,282267860447734166629275320337),(522,9298280541963685331113),(573,409875398806208543),(588,10604380193),(603,136901345615986),(642,15705358563),(643,15436898419),(644,15705333875),(653,66528238829624),(676,432),(680,118211392749703),(686,416),(715,1085484072388919469),(753,8670902071378999722038),(760,3948067152569081397327),(801,17594266632214),(805,2312442300355490579888528234397714),(812,3547451),(853,3547447),(896,309519769796236659144075239438),(922,3416427),(937,3449203),(965,187),(967,132505379643537),(976,409860003831472150),(1003,16174686381),(1037,819735405792378934),(1041,3758489632),(1042,1693419987324821559),(1056,1135006073687965820),(1063,837768498281513018),(1113,118211795402866),(1116,1116992773749678110),(1162,8634112154473641828406),(1189,132505379938511),(1201,1441220604195176496),(1224,8043618185727237677083),(1235,8389492795),(1240,16980336852),(1268,8486488679886760837327),(1277,9298244509318241452204),(1299,96723363565939879458504734),(1306,2072795),(1320,517973337956999210),(1330,124259512524914),(1339,183),(1362,14362820694),(1363,138554371817644),(1382,1441182120080048145),(1384,12214255646),(1455,10604478497),(1457,9187564043226314358990),(1458,113260301500449),(1462,126454441230369),(1472,159),(1481,413),(1506,119857371365409),(1539,1441220604195110944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2b3420480e30c95 0xafa00bcb930d72 0x96c0b381cf00fe 0xcb400a80170f36) (w 0xacc1ad88230656 0x2e4c35c80050b3e 0x207400585490d56 0x1c444887f10fa)) (q (w 0x1f5c2cb40158002 0x5c25b884e802f 0x1ef405c894b058a 0x1400a82cf05ae) (w 0xea00ac00d0002 0x21dc3218333008a 0xacc00a807f003e 0x2074002800b0a0a))) (q (q (w 0x1c444887f10fa 0x341c34015822e 0x210200cc0070566 0x252c00bc4b7002e) (w 0x105419988b3003e 0xfbc127803b01b2 0x1414159882301b6 0x400a80050016)) (q (w 0xb1400b401b800e 0x2e400380630846 0x7a00bc0050002 0x6c16780170006) (w 0x141400382b301ee 0x5400c80050016 0xc02b80148007 0x6404c80150032)))) (q (q (q (w 0xe5c08015000e 0xa00ac94b13d1 0x15e44d34017811a 0x7cc28d85ed04b6) (w 0x254412849d12c6 0x5cc45c87f5100e 0x167c159849900a2 0x6ec5c987630d72)) (q (w 0x1c0008b810066 0x5c00680030016 0xe43c78aa6802f 0x166a00dc4990452) (w 0x19411f80a500c2 0xe9c20380970b7a 0x2d9400d8bc50be2 0x12645b68167031a))) (q (q (w 0x6ec0bf850516be 0x140008b810066 0x5c001800b000e 0x3400c87fc8007) (w 0x8844fd40059702 0x7cc30c85ed04b6 0x67c412849d0a5a 0x6ec5c987630b3e)) (q (w 0x201c4098a27049e 0xacc45c88110fea 0x45c986b9001a 0x2e04002800b000e) (w 0x9a40c380c2800b 0x1405a8000802f 0x61c24c40198006 0x640048b8116c6))))) (q (q (q (q (w 0x14001800b0a12 0x2400b400b8002 0xc003800b0032 0x1fea000c0050002) (w 0x34001c00114ee 0x21ca003cb81000b 0x407a400980ba 0x29dc00381df0017)) (q (w 0x1c18a89b0802f 0xec037848e8033 0x21943d080d908f6 0x1d4c48a885d0032) (w 0x1fec00b8007009e 0x29dc5c0800b0002 0x6140ee80a0802f 0x21740f6802710ca))) (q (q (w 0x5c00785050ff6 0x8ca00cc0070002 0x6406987990556 0x44368007002e) (w 0x2e5c08a770016 0x264368a350011 0x42c00482db10c9 0xf94000885d0ff6)) (q (w 0x2e0453b800b0a26 0x2a9451a806a8013 0x2c000885d0216 0x5c1bd8872802f) (w 0x1c00580090026 0x29dc0008ad10002 0x260008146800f 0x1e0008147000d)))) (q (q (q (w 0x206a005c01d00b1 0x3642a8848f0896 0x4e04788650122 0x10e403b82070179) (w 0x2a9400588651322 0x217443983210026 0x4f41b8850702e2 0x3400e800107ca)) (q (w 0x178c2b6400b800e 0x2c03281410e02 0x4f443983210a0e 0x1c3fd800d07ca) (w 0x402005c00110ba 0x384432807b01be 0x21cc42e800b0512 0x341f2801d027a))) (q (q (w 0x2e0400080070ff6 0x4e09e808a8017 0x442e800707ca 0x34568400b8016) (w 0x2e000800b002f 0x15dc1d782730231 0x29c528855b0606 0x6417f80248033)) (q (w 0xa5416781f1026e 0x1d4c39a8c070642 0x1ae443980f30cb2 0x1524027855d0042) (w 0x217448a8b93027a 0x21a443588671032 0x5200cc00d0002 0xa544c88a65015a)))))) (q (q (w 0x1e6400c800f10e6 0x1c1f2800d02ce 0x4282886b10ba 0x2e0008ad10016) (w 0x1c1f28013002d 0x29dc005800110ba 0x1f2003c001028e 0x453b8011018e)) (q (w 0x240018005000e 0x78b1702 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h48 h55 h59 h61 h95 h96 h97 h100 h108 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3969,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1010 82),(R (R Z2008 u111 111) u119 119),Z3003⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,Z1260,(R Z2191 u59 59),Z3491⟩,⟨Z551,(R Z1468 u31 31),Z2513,Z3735⟩,⟨Z779,Z1768,Z2776,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3993,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,Z2034,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z401,Z4104,Z401,Z401⟩,(R u18 Z1306 18),Z2231,Z3572⟩,⟨(R Z617 u108 108),(R u32 Z1504 32),Z2630,Z3786⟩,⟨Z804,Z1854,Z2871,Z3908⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4016,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1126,Z2086,Z3317⟩,⟨⟨(R u65 Z447 65),Z4127,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1367 u31 31) u59 59),(R u110 Z2361 110),Z3618⟩,⟨Z643,(R Z1547 u96 96),Z2678,Z3817⟩,⟨(R u82 Z902 82),Z1893,(R Z2911 u128 128),Z3929⟩⟩,⟨⟨⟨Z288,Z4038,Z288,Z288⟩,Z1214,Z2117,Z3385⟩,⟨⟨Z522,Z4158,Z522,Z522⟩,(R u32 Z1412 32),(R u63 Z2394 63),Z3670⟩,⟨(R u110 Z715 110),(R u34 (R u1 Z1663 1) 34),Z2745,Z3854⟩,⟨Z964,(R u110 (R u98 Z1949 98) 110),Z2966,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R u48 Z2013 48),(R Z3016 u114 114)⟩,⟨⟨Z341,Z4064,Z341,Z341⟩,Z1274,Z2211,Z3498⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3741⟩,⟨(R u48 Z784 48),Z1790,Z2782,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2053,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z405,Z4110,Z405,Z405⟩,(R u82 Z1325 82),(R u48 Z2241 48),Z3578⟩,⟨Z622,(R u32 Z1512 32),(R (R Z2645 u119 119) u123 123),Z3792⟩,⟨(R (R Z827 u96 96) u112 112),Z1867,(R (R Z2880 u55 55) u64 64),Z3914⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4022 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u95 Z1166 95),Z2093,Z3323⟩,⟨⟨Z455,Z4131,Z455,Z455⟩,(R u95 Z1373 95),(R u110 Z2365 110),Z3633⟩,⟨Z651,(R u127 (R u95 Z1595 95) 127),(R (R Z2696 u100 100) u114 114),Z3829⟩,⟨(R u82 Z910 82),(R Z1903 u97 97),Z2932,Z3935⟩⟩,⟨⟨⟨Z305,Z4044,Z305,Z305⟩,Z1227,(R u34 Z2132 34),Z3445⟩,⟨⟨Z529,Z4162,Z529,Z529⟩,Z1429,(R u63 Z2401 63),Z3692⟩,⟨Z735,(R u34 Z1719 34),(R (R Z2750 u119 119) u125 125),Z3861⟩,⟨Z970,Z1962,Z2972,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3979,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,(R u48 Z2019 48),Z3087⟩,⟨⟨Z346,Z4087,Z346,Z346⟩,Z1286,(R (R Z2220 u108 108) u123 123),Z3521⟩,⟨Z571,(R u95 Z1485 95),(R u34 (R u18 Z2561 18) 34),Z3760⟩,⟨(R u32 Z789 32),(R (R Z1795 u97 97) u100 100),Z2789,Z3897⟩⟩,⟨⟨⟨Z172,Z4008,Z172,Z172⟩,(R u18 Z1094 18),Z2064,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4114,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1334 82),Z2294,Z3595⟩,⟨Z631,Z1525,Z2653,Z3800⟩,⟨(R u18 (R u1 Z838 1) 18),Z1875,Z2897,Z3918⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4028 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1196 32),Z2102,Z3328⟩,⟨⟨Z497,Z4145,Z497,Z497⟩,(R u32 Z1395 32),(R (R u110 Z2377 110) u112 112),Z3641⟩,⟨Z663,(R (R u95 Z1600 95) u96 96),Z2706,Z3835⟩,⟨Z937,(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨Z318,Z4048,Z318,Z318⟩,Z1239,(R u110 (R u98 Z2160 98) 110),Z3456⟩,⟨⟨Z536,Z4166,Z536,Z536⟩,(R Z1441 u96 96),(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3716⟩,⟨(R Z750 u31 31),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z2755,Z3873⟩,⟨(R u18 Z981 18),(R Z1982 u55 55),Z2990,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3983,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,(R u48 Z2026 48),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z377,Z4097,Z377,Z377⟩,(R u18 Z1297 18),Z2226,Z3553⟩,⟨Z612,Z1500,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1810 34),(R Z2802 u114 114),Z3901⟩⟩,⟨⟨⟨Z194,Z4012,Z194,Z194⟩,(R u82 Z1113 82),Z2076,(R u110 Z3222 110)⟩,⟨⟨(R u1 Z426 1),Z4121,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1349,(R Z2302 u61 61),Z3614⟩,⟨Z637,Z1535,Z2665,Z3808⟩,⟨(R u82 (R u65 Z864 65) 82),Z1882,(R (R Z2907 u119 119) u128 128),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4032 u23 23),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u32 Z1202 32),(R Z2111 u97 97),Z3339⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,(R u32 Z1401 32),(R u63 (R u48 Z2385 48) 63),Z3661⟩,⟨Z674,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),Z3842⟩,⟨Z952,(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z330,Z4054,Z330,Z330⟩,Z1251,Z2172,Z3465⟩,⟨Z544,Z1452,Z2488,Z3724⟩,⟨(R u95 Z764 95),Z1763,Z2762,Z3877⟩,⟨(R u82 Z998 82),Z1991,Z2995,(R Z3963 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3970,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1011 82),(R (R Z2009 u111 111) u119 119),Z3004⟩,⟨⟨Z335,Z4061,Z335,Z335⟩,Z1265,(R Z2193 u59 59),Z3493⟩,⟨Z554,(R (R Z1469 u31 31) u61 61),Z2525,Z3737⟩,⟨(R u32 Z780 32),Z1769,Z2778,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3994,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),Z2040,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z402,Z4106,Z402,Z402⟩,(R u82 Z1316 82),(R u48 Z2235 48),Z3574⟩,⟨Z618,Z1506,Z2636,Z3787⟩,⟨Z805,Z1855,Z2872,Z3910⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4017 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u95 Z1157 95),Z2088,Z3318⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u95 Z1368 95),(R u110 Z2362 110),Z3619⟩,⟨Z645,(R Z1548 u96 96),Z2680,Z3823⟩,⟨(R u82 Z903 82),Z1894,Z2912,Z3930⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4039,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1215,(R u34 Z2119 34),Z3390⟩,⟨⟨Z524,Z4159,Z524,Z524⟩,(R u32 Z1413 32),(R u63 Z2396 63),Z3680⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3858⟩,⟨Z966,(R u98 Z1950 98),Z2968,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,Z2014,(R Z3017 u114 114)⟩,⟨⟨Z342,Z4079,Z342,Z342⟩,Z1277,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3500⟩,⟨Z559,(R u95 Z1474 95),(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨(R u32 Z785 32),Z1791,Z2783,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4005,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),(R (R Z2058 u100 100) u112 112),Z3177⟩,⟨⟨Z406,Z4111,Z406,Z406⟩,(R u82 Z1328 82),(R u48 Z2242 48),Z3579⟩,⟨Z625,(R u32 Z1513 32),(R (R Z2646 u119 119) u123 123),Z3793⟩,⟨(R (R Z828 u96 96) u112 112),Z1868,(R (R Z2881 u55 55) u64 64),Z3915⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4023 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u95 Z1169 95),Z2094,Z3324⟩,⟨⟨Z460,Z4132,Z460,Z460⟩,(R u95 Z1379 95),(R u110 Z2374 110),Z3635⟩,⟨Z653,(R u127 (R u95 Z1597 95) 127),(R (R Z2697 u100 100) u114 114),Z3830⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1905,(R (R Z2933 u59 59) u61 61),Z3936⟩⟩,⟨⟨⟨Z307,Z4045,Z307,Z307⟩,(R Z1229 u96 96),(R u34 Z2137 34),Z3446⟩,⟨⟨Z530,Z4163,Z530,Z530⟩,Z1430,(R u63 Z2402 63),Z3697⟩,⟨(R Z747 u31 31),(R u34 Z1720 34),(R Z2751 u125 125),Z3863⟩,⟨(R u18 Z971 18),Z1965,Z2977,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3980,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1058,(R u48 Z2020 48),Z3091⟩,⟨⟨Z347,Z4091,Z347,Z347⟩,Z1288,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3524⟩,⟨Z593,(R u95 Z1487 95),Z2594,Z3762⟩,⟨(R u48 Z790 48),(R (R Z1796 u97 97) u100 100),Z2793,Z3898⟩⟩,⟨⟨⟨Z184,Z4009,Z184,Z184⟩,(R u82 Z1103 82),Z2065,(R (R (R Z3200 u46 46) u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4116,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1341,(R (R Z2297 u46 46) u61 61),Z3596⟩,⟨Z632,Z1532,Z2654,Z3801⟩,⟨(R u18 (R u1 Z840 1) 18),Z1877,Z2898,Z3919⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4029 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1197 32),Z2103,Z3333⟩,⟨⟨Z498,Z4147,Z498,Z498⟩,Z1398,(R (R u110 Z2378 110) u112 112),Z3642⟩,⟨Z664,(R u32 Z1617 32),Z2707,Z3837⟩,⟨(R Z938 u23 23),(R u34 Z1918 34),Z2946,Z3940⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4049,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1242,(R u110 (R u98 Z2161 98) 110),Z3460⟩,⟨⟨Z539,Z4167,Z539,Z539⟩,(R Z1443 u96 96),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3718⟩,⟨(R u95 Z753 95),Z1746,Z2756,Z3874⟩,⟨(R u18 Z983 18),(R Z1983 u55 55),Z2991,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3984,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,(R u48 Z2028 48),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z386,Z4099,Z386,Z386⟩,(R u18 Z1299 18),(R u48 Z2228 48),Z3559⟩,⟨(R Z613 u108 108),(R u32 Z1501 32),(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨(R u48 Z795 48),(R u34 Z1811 34),(R Z2804 u114 114),Z3902⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4013,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1115 82),Z2077,(R u110 Z3223 110)⟩,⟨⟨(R u65 Z440 65),Z4122,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1363 u31 31) u59 59),(R u110 Z2307 110),Z3615⟩,⟨Z638,Z1536,Z2670,Z3810⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,(R Z2908 u119 119),Z3923⟩⟩,⟨⟨⟨Z275,(R Z4033 u23 23),Z275,Z275⟩,(R Z1205 u23 23),(R Z2112 u97 97),Z3341⟩,⟨⟨Z513,Z4155,Z513,Z513⟩,Z1403,(R u63 (R u48 Z2388 48) 63),Z3663⟩,⟨(R Z694 u46 46),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2726 u55 55) u61 61),Z3847⟩,⟨Z953,(R u110 (R u98 Z1942 98) 110),(R (R Z2961 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨Z331,Z4055,Z331,Z331⟩,Z1254,Z2174,Z3467⟩,⟨Z545,Z1453,Z2499,Z3725⟩,⟨(R u95 Z767 95),Z1764,Z2767,Z3878⟩,⟨(R u82 Z1000 82),Z1997,Z2997,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3971,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1021,(R (R Z2010 u111 111) u119 119),Z3007⟩,⟨⟨Z336,Z4062,Z336,Z336⟩,Z1268,(R Z2195 u59 59),Z3495⟩,⟨Z556,(R (R Z1470 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3738⟩,⟨(R u48 Z781 48),Z1770,Z2779,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3995,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),Z2041,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z403,Z4108,Z403,Z403⟩,(R u82 Z1319 82),(R u48 Z2236 48),Z3575⟩,⟨Z619,Z1507,(R (R Z2641 u119 119) u123 123),Z3789⟩,⟨Z808,Z1860,Z2875,Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4018 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1158,Z2089,Z3319⟩,⟨⟨(R u65 Z450 65),Z4129,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1370,(R u110 Z2363 110),Z3620⟩,⟨Z646,(R u127 (R u95 Z1592 95) 127),Z2682,Z3826⟩,⟨(R u82 Z906 82),Z1898,Z2920,Z3932⟩⟩,⟨⟨⟨Z300,Z4040,Z300,Z300⟩,Z1218,(R u34 Z2125 34),Z3395⟩,⟨⟨Z525,Z4160,Z525,Z525⟩,Z1424,(R u63 Z2398 63),Z3684⟩,⟨Z724,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3859⟩,⟨Z967,Z1958,Z2969,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3977,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1044 u23 23),(R u48 Z2016 48),Z3071⟩,⟨⟨Z344,Z4081,Z344,Z344⟩,Z1280,(R (R Z2218 u108 108) u111 111),Z3505⟩,⟨Z564,(R u95 Z1475 95),(R u34 (R u18 Z2557 18) 34),Z3758⟩,⟨(R u48 Z786 48),Z1792,Z2787,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1088 18),(R (R Z2059 u100 100) u112 112),Z3195⟩,⟨⟨(R u1 Z408 1),Z4112,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1329 82),Z2247,Z3589⟩,⟨Z628,(R u32 Z1515 32),Z2647,Z3794⟩,⟨(R u18 (R u1 Z833 1) 18),Z1872,(R (R Z2883 u55 55) u64 64),Z3916⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4024 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1178 u119 119),Z2096,Z3325⟩,⟨⟨Z472,Z4141,Z472,Z472⟩,(R Z1391 u123 123),(R u110 Z2375 110),Z3637⟩,⟨Z657,(R u127 (R u95 Z1598 95) 127),(R (R Z2699 u100 100) u114 114),Z3831⟩,⟨Z917,(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61),Z3937⟩⟩,⟨⟨⟨Z309,Z4046,Z309,Z309⟩,Z1235,(R u110 (R u98 Z2148 98) 110),Z3447⟩,⟨⟨Z531,Z4164,Z531,Z531⟩,Z1436,(R u48 Z2453 48),Z3703⟩,⟨(R Z748 u31 31),(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z3866⟩,⟨(R u18 Z972 18),Z1971,Z2978,Z3957⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3981 u23 23),Z88,Z88⟩,Z1059,Z2021,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z353,Z4093,Z353,Z353⟩,(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3525⟩,⟨Z594,Z1490,(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨(R u32 Z791 32),(R u34 Z1801 34),Z2794,Z3899⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4010,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u82 Z1107 82),Z2067,(R (R (R Z3201 u46 46) u61 61) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4119,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1343,(R (R Z2299 u46 46) u61 61),Z3602⟩,⟨Z633,Z1533,Z2655,Z3803⟩,⟨(R u82 (R u65 Z859 65) 82),Z1880,Z2901,Z3920⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4030 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1199 32),Z2106,Z3335⟩,⟨⟨Z504,Z4149,Z504,Z504⟩,(R u32 Z1399 32),(R (R u110 Z2379 110) u112 112),Z3644⟩,⟨Z665,(R u32 Z1618 32),(R (R Z2721 u55 55) u61 61),Z3840⟩,⟨(R Z940 u23 23),(R u98 Z1932 98),Z2948,Z3941⟩⟩,⟨⟨⟨Z328,Z4051,Z328,Z328⟩,Z1247,(R u98 Z2163 98),Z3462⟩,⟨Z542,(R Z1445 u96 96),(R (R u48 Z2460 48) u64 64),Z3719⟩,⟨(R u95 Z758 95),Z1752,Z2757,Z3875⟩,⟨(R u18 Z985 18),(R Z1984 u55 55),Z2992,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3985,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1070,(R u48 Z2029 48),Z3112⟩,⟨⟨Z388,Z4101,Z388,Z388⟩,(R u18 Z1302 18),(R u48 Z2229 48),Z3560⟩,⟨(R Z614 u108 108),(R u32 Z1502 32),Z2623,Z3774⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1813 34),(R Z2805 u114 114),Z3904⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4014,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1120 82),Z2080,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4123,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1364 u31 31) u59 59),Z2320,Z3616⟩,⟨Z639,Z1545,Z2671,Z3813⟩,⟨(R u18 (R Z900 u2 2) 18),Z1888,(R (R Z2909 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨Z277,Z4034,Z277,Z277⟩,Z1211,(R Z2114 u97 97),Z3372⟩,⟨⟨Z518,Z4156,Z518,Z518⟩,Z1404,(R u63 (R u48 Z2390 48) 63),Z3665⟩,⟨(R Z695 u46 46),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2732,Z3848⟩,⟨Z961,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z3945⟩⟩,⟨⟨⟨Z332,Z4057,Z332,Z332⟩,Z1256,Z2179,Z3488⟩,⟨Z547,Z1455,Z2511,Z3726⟩,⟨(R Z772 u111 111),Z1765,Z2768,Z3879⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z2998,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3973,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z2011,(R Z3015 u114 114)⟩,⟨⟨Z340,Z4063,Z340,Z340⟩,Z1271,(R Z2196 u59 59),Z3496⟩,⟨Z557,(R (R Z1471 u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3739⟩,⟨(R u32 Z783 32),Z1789,Z2781,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1082 18),Z2047,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z404,Z4109,Z404,Z404⟩,(R u82 Z1323 82),(R u48 Z2240 48),Z3577⟩,⟨Z621,Z1510,(R (R Z2642 u119 119) u123 123),Z3791⟩,⟨Z814,Z1866,Z2878,Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4020 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u95 Z1160 95),Z2091,Z3321⟩,⟨⟨(R u65 Z452 65),Z4130,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u95 Z1372 95),(R u110 Z2364 110),Z3632⟩,⟨Z648,(R u127 (R u95 Z1594 95) 127),Z2691,Z3827⟩,⟨(R u82 Z907 82),(R Z1900 u97 97),Z2922,Z3934⟩⟩,⟨⟨⟨Z302,Z4042,Z302,Z302⟩,Z1224,(R u34 Z2131 34),Z3424⟩,⟨⟨Z528,Z4161,Z528,Z528⟩,Z1428,(R u63 Z2399 63),Z3686⟩,⟨Z726,(R u34 (R u1 Z1669 1) 34),(R Z2749 u119 119),Z3860⟩,⟨Z969,Z1959,Z2971,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3978,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1046 u23 23),Z2017,Z3085⟩,⟨⟨Z345,Z4083,Z345,Z345⟩,Z1282,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3517⟩,⟨Z565,(R u95 Z1484 95),(R u34 (R u18 Z2560 18) 34),Z3759⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z1794 u97 97) u100 100),Z2788,Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),(R (R Z2063 u100 100) u112 112),(R (R (R Z3198 u46 46) u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4113,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1332 82),Z2276,Z3591⟩,⟨Z630,(R u32 Z1516 32),Z2652,Z3799⟩,⟨(R u18 (R u1 Z836 1) 18),Z1874,(R (R Z2884 u55 55) u64 64),Z3917⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4026 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1182,Z2100,Z3327⟩,⟨⟨Z486,Z4143,Z486,Z486⟩,Z1394,(R (R u110 Z2376 110) u112 112),Z3639⟩,⟨Z659,(R u127 (R u95 Z1599 95) 127),Z2700,Z3833⟩,⟨Z926,(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨Z315,Z4047,Z315,Z315⟩,Z1236,(R u98 Z2151 98),Z3452⟩,⟨⟨Z532,Z4165,Z532,Z532⟩,Z1440,(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3706⟩,⟨(R Z749 u31 31),(R u98 Z1739 98),Z2753,Z3868⟩,⟨(R u18 Z974 18),(R Z1979 u55 55),Z2989,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3982 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,(R u48 Z2025 48),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z362,Z4095,Z362,Z362⟩,(R u18 Z1293 18),(R u48 Z2224 48),Z3546⟩,⟨Z599,(R Z1498 u125 125),(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨(R u48 Z792 48),(R u34 Z1802 34),Z2795,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4011,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u82 Z1109 82),Z2070,(R u110 Z3220 110)⟩,⟨⟨(R u1 Z424 1),Z4120,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1344,(R (R Z2300 u46 46) u61 61),Z3613⟩,⟨Z634,Z1534,Z2656,Z3806⟩,⟨(R u82 (R u65 Z862 65) 82),Z1881,(R (R Z2906 u119 119) u128 128),Z3921⟩⟩,⟨⟨⟨Z244,(R Z4031 u23 23),Z244,Z244⟩,(R u32 Z1200 32),Z2109,Z3337⟩,⟨⟨(R Z510 u66 66),Z4151,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1400 32),(R (R u110 Z2381 110) u112 112),Z3651⟩,⟨Z671,(R u32 Z1620 32),(R (R Z2722 u55 55) u61 61),Z3841⟩,⟨Z950,(R u110 (R u98 Z1936 98) 110),(R (R Z2959 u123 123) u125 125),Z3942⟩⟩,⟨⟨⟨Z329,Z4053,Z329,Z329⟩,Z1248,Z2170,Z3463⟩,⟨Z543,Z1447,(R (R u48 (R Z2461 u46 46) 48) u64 64),Z3722⟩,⟨(R u95 Z762 95),Z1754,Z2761,Z3876⟩,⟨(R u82 Z997 82),Z1985,Z2994,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3986,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1074,(R u48 Z2031 48),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z400,Z4103,Z400,Z400⟩,(R u18 Z1303 18),(R u48 Z2230 48),Z3561⟩,⟨(R Z616 u108 108),(R u32 Z1503 32),Z2624,Z3784⟩,⟨(R u48 (R u32 Z797 32) 48),Z1852,Z2859,Z3906⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4015,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1121 82),Z2083,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4125,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3617⟩,⟨Z640,Z1546,Z2673,Z3816⟩,⟨(R u82 Z901 82),Z1892,(R (R Z2910 u119 119) u128 128),Z3928⟩⟩,⟨⟨⟨Z287,Z4036,Z287,Z287⟩,Z1212,(R Z2115 u97 97),Z3384⟩,⟨⟨Z519,Z4157,Z519,Z519⟩,(R u32 Z1407 32),(R u63 (R u48 Z2392 48) 63),Z3668⟩,⟨Z702,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2736,Z3849⟩,⟨Z962,(R u110 (R u98 Z1948 98) 110),Z2965,Z3947⟩⟩,⟨⟨⟨Z333,Z4059,Z333,Z333⟩,Z1259,Z2185,Z3489⟩,⟨Z548,Z1464,Z2512,Z3733⟩,⟨Z777,Z1766,Z2769,Z3880⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),Z3001,Z3967⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
