import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 113259898847256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026554891) (lf 114912858284177) (lf 2007157)) (node (node (lf 3154239499) (lf 138550143057966) (lf 3154239499) (lf 3154239499)) (lf 11879653521) (lf 103971162662587912732344344) (lf 3227907)) (node (node (lf 47832446984199) (lf 126458870415456) (lf 47832446984199) (lf 47832446984199)) (lf 102816283967642) (lf 70925010313297) (lf 3440955)) (node (lf 10805780625) (lf 58829979639883) (lf 8855486620552901755048) (lf 3244397))) (node (node (node (lf 10134560903) (lf 548892) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 6107619411) (lf 2039991)) (node (node (lf 44533509398541) (lf 117660227125306) (lf 44533509398541) (lf 44533509398541)) (lf 837769598330101922) (lf 136904298930329) (lf 3375377)) (node (node (lf 7969714099905612644488) (lf 131956831289446) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 680003) (lf 1013430876934635680) (lf 3162443)) (node (lf 1417385) (lf 7315529805) (lf 68727060930667) (lf 3309941))) (node (node (node (lf 110512261243017) (lf 12482723875) (lf 110512261243017) (lf 110512261243017)) (lf 26941189349415) (lf 16443416787) (lf 16712114409)) (node (node (lf 1812127763) (lf 16107044931) (lf 1812127763) (lf 1812127763)) (lf 1396146674501828646) (lf 68725718605909) (lf 3490079)) (node (lf 6107127819) (lf 47834057990151) (lf 57731273482311) (lf 3277145)) (node (lf 88859811084653856798556166) (lf 43435743043599) (lf 139104396091565) (lf 3359103))) (node (node (node (lf 13624270987) (lf 16644333688) (lf 13624270987) (lf 13624270987)) (lf 26941189365777) (lf 1777753) (lf 16980549869)) (node (node (lf 117108257235091) (lf 15369683030) (lf 117108257235091) (lf 117108257235091)) (lf 12416639145) (lf 138553499295956) (lf 3457327)) (node (lf 10551960966120767406094) (lf 7047159881) (lf 62129454243913) (lf 3359079)) (node (lf 12416524455) (lf 53331750412361) (lf 132507057856689) (lf 117657408552976)))) (node (node (node (node (lf 1204363) (lf 10201374744) (lf 1204363) (lf 1204363)) (lf 90068884532266470469812234) (lf 132506252353741) (lf 8389566549)) (node (node (lf 5301985295) (lf 117659958689846) (lf 5301985295) (lf 5301985295)) (lf 8855234388183685070992) (lf 119311441764505) (lf 3350935)) (node (node (lf 118207768879239) (lf 138553498501216) (lf 118207768879239) (lf 118207768879239)) (lf 16980074677) (lf 106389051217826615441096736) (lf 3350935)) (node (lf 123156108083344) (lf 99740291233316286277107722) (lf 1630362445917470794) (lf 3408241))) (node (node (node (lf 11208351879) (lf 15033171996) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 102157552558725185994768402) (lf 136354878636214)) (node (node (lf 82209907429028706310520840) (lf 15369453626) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3825639475) (lf 51133398278171) (lf 3424531)) (node (node (lf 7969822190145161560200) (lf 136355146301546) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1679561) (lf 1053968771944571042) (lf 3457359)) (node (lf 1876141) (lf 14832738507) (lf 68726792478765) (lf 3408249))) (node (node (node (lf 2885787659) (lf 14362001443) (lf 2885787659) (lf 2885787659)) (lf 1360113478899417126) (lf 14832803989) (lf 136905641238745)) (node (node (lf 5570256915) (lf 13825163342) (lf 5570256915) (lf 5570256915)) (lf 12282290327) (lf 68725718605853) (lf 3260709)) (node (lf 12483518610) (lf 98531217785703672605851654) (lf 1612345848116297766) (lf 3473755)) (node (lf 100617059360903) (lf 12322848423038629232654) (lf 1974385) (lf 3473791))) (node (node (node (lf 15944059559947) (lf 102266258800686) (lf 15944059559947) (lf 15944059559947)) (lf 62125695639569) (lf 53332287348809) (lf 1056863)) (node (node (lf 1677910035) (lf 136353804124246) (lf 1677910035) (lf 1677910035)) (lf 16711622837) (lf 6510338135) (lf 3162419)) (node (lf 1288081172219478030) (lf 13490512009) (lf 66528037642313) (lf 3506535)) (node (lf 11879653513) (lf 62127843434513) (lf 132506990739632) (lf 126453501706256)))) (node (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 132506252353681) (lf 112434676557187076642734132)) (node (node (lf 113811198713999) (lf 15369420854) (lf 113811198713999) (lf 113811198713999)) (lf 3959857203) (lf 136903762043081) (lf 3514795)) (node (node (lf 963870385950048390) (lf 15705350250) (lf 963870385950048390) (lf 963870385950048390)) (lf 138550948823212) (lf 123709890961617) (lf 3227973)) (node (lf 811043) (lf 113263389532298) (lf 130307900334283) (lf 3539313))) (node (node (node (lf 13356032135) (lf 15704342556) (lf 13356032135) (lf 13356032135)) (lf 1417387) (lf 5973385299) (lf 66528306077785)) (node (node (lf 114909770817679) (lf 136351925076026) (lf 114909770817679) (lf 114909770817679)) (lf 1515701) (lf 12765570287955625000986) (lf 3375389)) (node (node (lf 3959660571) (lf 138555109113976) (lf 3959660571) (lf 3959660571)) (lf 1876173) (lf 860261) (lf 3277139)) (node (lf 30239724216359) (lf 15906513101) (lf 110016824868412175078228012) (lf 3539321))) (node (node (node (lf 5033385995) (lf 15033172003) (lf 5033385995) (lf 5033385995)) (lf 97318524510351) (lf 48934106488855) (lf 70926889558125)) (node (node (lf 12013707411) (lf 126457662455886) (lf 12013707411) (lf 12013707411)) (lf 66524279136309) (lf 53332555702301) (lf 3309863)) (node (lf 10478164982626875818004) (lf 127008023109831) (lf 15638257863) (lf 3318163)) (node (lf 1384489) (lf 114363102478534) (lf 70926084153425) (lf 83572547584016))) (node (node (node (lf 112161729912970) (lf 11677679662) (lf 112161729912970) (lf 112161729912970)) (lf 11879702697) (lf 48934106505241) (lf 8658067553)) (node (node (lf 5838675991) (lf 1876058) (lf 5838675991) (lf 5838675991)) (lf 9150418326558640242840) (lf 6376087631) (lf 3424567)) (node (lf 6509830173) (lf 15638143177) (lf 136905372803303) (lf 3309929)) (node (lf 15637749897) (lf 53331750363153) (lf 7852548179) (lf 138548129792016)))) (node (node (node (node (lf 4764917767) (lf 1335324) (lf 4764917767) (lf 4764917767)) (lf 6862972516324592599178) (lf 50033618231379) (lf 1117027413064843444)) (node (node (lf 927820697673220230) (lf 136351656640566) (lf 927820697673220230) (lf 927820697673220230)) (lf 3691405331) (lf 123709622493337) (lf 3326217)) (node (node (lf 48929945346057) (lf 16644874360) (lf 48929945346057) (lf 48929945346057)) (lf 12416589985) (lf 123709823844560) (lf 3162439)) (node (lf 1859747) (lf 6241755211) (lf 1062978719843958954) (lf 3473779))) (node (node (node (lf 9740205152083657170950) (lf 11677319203) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1417357) (lf 6241853525) (lf 13872528070710125199448)) (node (node (lf 7674638256168252850316) (lf 737347) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 31339772796967) (lf 53332555817045) (lf 3359007)) (node (lf 50031738724379) (lf 47834058006599) (lf 1908965) (lf 3473751)) (node (lf 56628540203047) (lf 15906480269) (lf 132507057873069) (lf 3391869))) (node (node (node (lf 11476770955) (lf 15704809578) (lf 11476770955) (lf 11476770955)) (lf 96768768688270) (lf 12617996333166656798742) (lf 1711438235534524508)) (node (node (lf 7748434236364146507923) (lf 138552290541646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524279119897) (lf 105181121517887267174711324) (lf 3326251)) (node (lf 2214780943) (lf 5436416071) (lf 15504007335) (lf 3514795)) (node (lf 3825606697) (lf 113813011087502) (lf 13577312604388730732592) (lf 95667175669776))) (node (node (node (lf 25839664226311) (lf 126455514972206) (lf 25839664226311) (lf 25839664226311)) (lf 16174686383) (lf 66526963769417) (lf 14167680481138641338464)) (node (node (lf 5838659603) (lf 16643981402) (lf 5838659603) (lf 5838659603)) (lf 172627285327898) (lf 778319) (lf 3211577)) (node (lf 18143888220177) (lf 1663051) (lf 136905372803241) (lf 3457387)) (node (lf 58827026571307) (lf 132505178595533) (lf 203417436569682) (lf 95667712540696))))) (node (node (node (node (node (lf 1138823) (lf 117657945423896) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 132506252353743) (lf 8389599349)) (node (node (lf 5301723147) (lf 102266795671606) (lf 5301723147) (lf 5301723147)) (lf 16174686377) (lf 103972048106303450790821912) (lf 3260675)) (node (node (lf 100615582834835) (lf 128657893703776) (lf 100615582834835) (lf 100615582834835)) (lf 1532085) (lf 53332555735073) (lf 3473723)) (node (lf 123705863905425) (lf 50033081278475) (lf 9150634525732254580904) (lf 3342701))) (node (node (node (lf 11208302727) (lf 13825064988) (lf 11208302727) (lf 11208302727)) (lf 3288703019) (lf 50033618214931) (lf 1892567)) (node (node (lf 44533509398537) (lf 12482986042) (lf 44533509398537) (lf 44533509398537)) (lf 819754100241744018) (lf 136903761928345) (lf 3457297)) (node (node (lf 7969822190145161576596) (lf 136354877866086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 811075) (lf 1859683) (lf 3342667)) (node (lf 1482921) (lf 7315628109) (lf 62129722712141) (lf 3342709))) (node (node (node (lf 900812294115631238) (lf 12483584058) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189349391) (lf 14832836821) (lf 16712114393)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828630) (lf 51133398294557) (lf 3522847)) (node (lf 6107389979) (lf 56630151012359) (lf 57731273482279) (lf 3359067)) (node (lf 100617059377319) (lf 12322848423588720623686) (lf 8855504637150434525356) (lf 3383707))) (node (node (node (lf 11476885643) (lf 16912449571) (lf 11476885643) (lf 11476885643)) (lf 26941189333009) (lf 53332287348821) (lf 16980549853)) (node (node (lf 116560313360530) (lf 126458199326806) (lf 116560313360530) (lf 116560313360530)) (lf 12416639129) (lf 138553499295948) (lf 3506479)) (node (lf 1288081172622163990) (lf 14027399367) (lf 62129454243881) (lf 3408231)) (node (lf 11342766217) (lf 44535523123217) (lf 132507057660081) (lf 9664413712)))) (node (node (node (node (lf 1335435) (lf 15369175064) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 123709085556881) (lf 8389566517)) (node (node (lf 81605370723237347941498886) (lf 12214550582) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1466419) (lf 123709622509769) (lf 3416479)) (node (node (lf 963853893275631750) (lf 15435874405) (lf 963853893275631750) (lf 963853893275631750)) (lf 16980074669) (lf 106390194929471084095537184) (lf 3547567)) (node (lf 319523) (lf 129206509478091) (lf 1630362445917470762) (lf 3441009))) (node (node (node (lf 13355835527) (lf 827420) (lf 13355835527) (lf 13355835527)) (lf 7315234829) (lf 14363033811) (lf 2039929)) (node (node (lf 82209907429036952849072140) (lf 126456320278586) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852171315) (lf 51133398212635) (lf 3277077)) (node (node (lf 1269787) (lf 138554169589866) (lf 1269787) (lf 1269787)) (lf 1745097) (lf 126459139874978) (lf 3490127)) (node (lf 1876149) (lf 15906480331) (lf 59930564993069) (lf 3424633))) (node (node (node (lf 1812062219) (lf 14362632278) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417102) (lf 1761367) (lf 136904835801273)) (node (node (lf 5570453523) (lf 123159127523406) (lf 5570453523) (lf 5570453523)) (lf 828762948696850582) (lf 68725987057749) (lf 3309861)) (node (lf 12483518602) (lf 118211393167559) (lf 1612345848116068390) (lf 3490139)) (node (lf 127005875364007) (lf 114912858300615) (lf 62129722695761) (lf 3506559))) (node (node (node (lf 24740957921293) (lf 11677491246) (lf 24740957921293) (lf 24740957921293)) (lf 11216124826914660876304) (lf 66526963769431) (lf 25636634718)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 12416524441) (lf 6510338127) (lf 3277107)) (node (lf 1318945) (lf 14564335817) (lf 66528037642281) (lf 3539303)) (node (lf 15637815465) (lf 62128917192781) (lf 132506990543024) (lf 128652524994576)))) (node (node (node (node (lf 1543626759) (lf 136349643374616) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 8265082710607389065360) (lf 139104933028053)) (node (node (lf 113811198697611) (lf 126456051843126) (lf 113811198697611) (lf 113811198697611)) (lf 3557187603) (lf 119311441666201) (lf 3547567)) (node (node (lf 1253401) (lf 16107044965) (lf 1253401) (lf 1253401)) (lf 1515697) (lf 123709890961569) (lf 3260741)) (node (lf 1368227) (lf 128656552321162) (lf 130307900137643) (lf 3359091))) (node (node (node (lf 13745036271623) (lf 16107044892) (lf 13745036271623) (lf 13745036271623)) (lf 15906218155) (lf 6241820755) (lf 66528306077753)) (node (node (lf 114910844559497) (lf 138550948364346) (lf 114910844559497) (lf 114910844559497)) (lf 1482901) (lf 12765570287955624935450) (lf 3391773)) (node (lf 6107144219) (lf 1876181) (lf 893029) (lf 3359063)) (node (lf 56628003282983) (lf 14027432077) (lf 110016824881924623227781164) (lf 3187075))) (node (node (node (lf 5033517067) (lf 15033720928) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 47834326425623) (lf 68727329366109)) (node (node (lf 10403111059) (lf 128656685744206) (lf 10403111059) (lf 10403111059)) (lf 31339772715033) (lf 68725987057693) (lf 3162411)) (node (lf 10478164982626875817996) (lf 118211393151111) (lf 15638257831) (lf 3375457)) (node (lf 3825541159) (lf 936862535504150670) (lf 70926084153393) (lf 9663905808))) (node (node (node (lf 1171471) (lf 123156980039726) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 66526426882073) (lf 8658034801)) (node (node (lf 47830433718279) (lf 15435874394) (lf 47830433718279) (lf 47830433718279)) (lf 1531963) (lf 778331) (lf 3473719)) (node (lf 2214797329) (lf 14564270217) (lf 132506789404873) (lf 3342697)) (node (lf 8560118009301034123400) (lf 62127843385361) (lf 7852548147) (lf 10200776728)))) (node (node (node (node (lf 4765048839) (lf 11677319196) (lf 4765048839) (lf 4765048839)) (lf 8633913991695816810658) (lf 5839167571) (lf 1135041811574325428)) (node (node (lf 927837190347636870) (lf 138550679928886) (lf 927837190347636870) (lf 927837190347636870)) (lf 3959840787) (lf 136903762026649) (lf 3391755)) (node (node (lf 84628054252200188107210772) (lf 16912449637) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12349472928) (lf 123709823844512) (lf 3211591)) (node (lf 434221) (lf 7315497035) (lf 129758144315562) (lf 3506547))) (node (node (node (lf 92918464454791) (lf 11678277678) (lf 92918464454791) (lf 92918464454791)) (lf 1941677) (lf 7852466261) (lf 13872528070710125199416)) (node (node (lf 7674638256168252850312) (lf 15033172035) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 31339772796951) (lf 53332555817037) (lf 3408159)) (node (lf 3959644179) (lf 56630151028807) (lf 1941733) (lf 3490135)) (node (lf 56628003266567) (lf 1695823) (lf 139104127639757) (lf 3416479))) (node (node (node (lf 13624254603) (lf 16107044899) (lf 13624254603) (lf 13624254603)) (lf 96768768655502) (lf 12617996332616565440534) (lf 1711438235534458972)) (node (node (lf 15944596496403) (lf 14362034262) (lf 15944596496403) (lf 15944596496403)) (lf 66524279021593) (lf 139103322218709) (lf 3457325)) (node (lf 1812127759) (lf 5973286983) (lf 1044962122311188646) (lf 3539297)) (node (lf 7046832169) (lf 1712209) (lf 13577380161132188794928) (lf 100065222246416))) (node (node (node (lf 3154255887) (lf 128654538260526) (lf 3154255887) (lf 3154255887)) (lf 11879686289) (lf 66526963769369) (lf 3162371)) (node (node (lf 3691175943) (lf 16912449626) (lf 3691175943) (lf 3691175943)) (lf 1414162721943142426) (lf 1843297) (lf 3326265)) (node (lf 53328528777241) (lf 50033081294923) (lf 132506789159081) (lf 3506539)) (node (lf 58827831877675) (lf 114912858316945) (lf 203417436569650) (lf 100065759117336))))) (node (node (node (node (node (lf 1204359) (lf 10201284632) (lf 1204359) (lf 1204359)) (lf 90067113590792198824411146) (lf 123709085573265) (lf 8121131093)) (node (node (lf 3154239495) (lf 12214362166) (lf 3154239495) (lf 3154239495)) (lf 132503030800529) (lf 123709622509781) (lf 3293443)) (node (node (lf 118207768879251) (lf 131956428636256) (lf 118207768879251) (lf 118207768879251)) (lf 1532077) (lf 53332287299617) (lf 3506491)) (node (lf 15100813465) (lf 58829979607051) (lf 1925227) (lf 3285391))) (node (node (node (lf 13355786375) (lf 14362001436) (lf 13355786375) (lf 13355786375)) (lf 3020251149) (lf 5839151123) (lf 1892535)) (node (node (lf 82208726765350394861289480) (lf 123157785346106) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 837768498751226002) (lf 8265118743802991411352) (lf 3490065)) (node (node (lf 7969822186296669536392) (lf 138553901154406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 630857) (lf 7181492323) (lf 3408207)) (node (lf 1876137) (lf 7315496973) (lf 62129722712109) (lf 3252619))) (node (node (node (lf 900812294652502150) (lf 13825064995) (lf 900812294652502150) (lf 900812294652502150)) (lf 26941189316623) (lf 16443449557) (lf 16712016089)) (node (node (lf 5570224147) (lf 16912449603) (lf 5570224147) (lf 5570224147)) (lf 1396146674501730326) (lf 68725718605901) (lf 3178789)) (node (lf 85232590957988797898440714) (lf 56630687883271) (lf 56631493189671) (lf 3391835)) (node (lf 96218610196615) (lf 12322848423588720623630) (lf 9298226494919463764140) (lf 3408255))) (node (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (lf 62125695688721) (lf 66526426882133) (lf 16980484317)) (node (node (lf 116560313385109) (lf 128657222615126) (lf 116560313385109) (lf 116560313385109)) (lf 16711622839) (lf 138553297895628) (lf 3522863)) (node (lf 1288081172622163982) (lf 14564270279) (lf 66527500755017) (lf 3424615)) (node (lf 15637749927) (lf 62128917192783) (lf 132506789224625) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 132506252353737) (lf 68727597867093)) (node (node (lf 96216999387271) (lf 123157516910646) (lf 96216999387271) (lf 96216999387271)) (lf 32439284441139) (lf 136904298930391) (lf 3449251)) (node (node (lf 963870386017198226) (lf 15436914790) (lf 963870386017198226) (lf 963870386017198226)) (lf 2072757) (lf 106390194929471084095471648) (lf 3178821)) (node (lf 352291) (lf 113813212455051) (lf 1630362445917274154) (lf 3457393))) (node (node (node (lf 11208417415) (lf 1875996) (lf 11208417415) (lf 11208417415)) (lf 11068532859376786292748) (lf 14228807826) (lf 70926621122665)) (node (node (lf 82209907429036952849072136) (lf 128655343566906) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852204085) (lf 50033349713947) (lf 3424537)) (node (node (lf 1946378259) (lf 136355548954736) (lf 1946378259) (lf 1946378259)) (lf 1876169) (lf 128658163130530) (lf 3539279)) (node (lf 1026919682631073954) (lf 13758980237) (lf 68727060930637) (lf 3449251))) (node (node (node (lf 5033287691) (lf 737315) (lf 5033287691) (lf 5033287691)) (lf 1360113478899384334) (lf 48934106587207) (lf 1121530463204868280)) (node (node (lf 82814444134824463330082835) (lf 13825253454) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1515577) (lf 53332555767837) (lf 3326245)) (node (lf 51129505521691) (lf 127007486189767) (lf 1612345298024710182) (lf 3539291)) (node (lf 8486285992611741450374) (lf 114912858300559) (lf 62129722695729) (lf 3539327))) (node (node (node (lf 42333143965709) (lf 113261375242286) (lf 42333143965709) (lf 42333143965709)) (lf 11879702701) (lf 53332287348761) (lf 8658067577)) (node (node (lf 1677910023) (lf 15033172058) (lf 1677910023) (lf 1677910023)) (lf 16711622825) (lf 794719) (lf 3309875)) (node (lf 2214830105) (lf 15638077641) (lf 108807456308923179341512744) (lf 3178857)) (node (lf 12416524425) (lf 62127843418129) (lf 132506722107568) (lf 131951059927056)))) (node (node (node (node (lf 2617368583) (lf 138548666662936) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 8855378520966094717072) (lf 139104933028021)) (node (node (lf 113811198697607) (lf 128655075131446) (lf 113811198697607) (lf 113811198697607)) (lf 32439284424723) (lf 136903762043033) (lf 3383707)) (node (node (lf 31337759301653) (lf 16108003440) (lf 31337759301653) (lf 31337759301653)) (lf 1515681) (lf 123709890896033) (lf 3293509)) (node (lf 1400995) (lf 1679437) (lf 129758144512202) (lf 3391859))) (node (node (node (lf 22541666230281) (lf 16643981340) (lf 22541666230281) (lf 22541666230281)) (lf 1450157) (lf 7852433491) (lf 66528305946681)) (node (node (lf 6493974569610265067656) (lf 13825065027) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 2007221) (lf 12765570287405265141786) (lf 3490077)) (node (lf 50029725442067) (lf 125358554317000) (lf 958565) (lf 3408215)) (node (lf 56628540153895) (lf 15906611405) (lf 139104396091627) (lf 3219847))) (node (node (node (lf 80396297311661228071944203) (lf 15435874339) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 792729753094504590) (lf 12617996333166656897094) (lf 14020102025498824900700)) (node (node (lf 12013723795) (lf 131955220676686) (lf 12013723795) (lf 12013723795)) (lf 66524279136297) (lf 68725718556701) (lf 3244331)) (node (lf 2214813719) (lf 1035941177416278150) (lf 128108608413863) (lf 3408225)) (node (lf 2751782921) (lf 114363102478478) (lf 13577380161132188991568) (lf 9663963152))) (node (node (node (lf 1140973579) (lf 11677769774) (lf 1140973579) (lf 1140973579)) (lf 132503030849705) (lf 66526963769429) (lf 8658034785)) (node (node (lf 47832447000599) (lf 15704342618) (lf 47832447000599) (lf 47832447000599)) (lf 172627285393450) (lf 6376054863) (lf 3506487)) (node (lf 6509830169) (lf 15638012041) (lf 132506789404841) (lf 3359083)) (node (lf 1400875) (lf 62128917192721) (lf 7852417075) (lf 10200834072)))) (node (node (node (node (lf 79187223900077411688054791) (lf 12214255644) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8633859947400709554314) (lf 6107603027) (lf 2040039)) (node (node (lf 1187857) (lf 12482797626) (lf 1187857) (lf 1187857)) (lf 92484965266054652776169490) (lf 136904298930377) (lf 3244301)) (node (node (lf 84628054252200188107210760) (lf 16913309820) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 581699) (lf 123709823778976) (lf 3293511)) (node (lf 10773348927599370633250) (lf 5167996941) (lf 129207784521898) (lf 3539315))) (node (node (node (lf 92919001391241) (lf 12214255651) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 7852499029) (lf 13872528070710125068344)) (node (node (lf 7674638256168252833928) (lf 15435874371) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339772698647) (lf 68725987057755) (lf 3440927)) (node (lf 6107127827) (lf 56630687899719) (lf 2007269) (lf 3539287)) (node (lf 56628540137479) (lf 44535523139599) (lf 139104127639725) (lf 3441021))) (node (node (node (lf 10403045515) (lf 16107462768) (lf 10403045515) (lf 10403045515)) (lf 96218677297294) (lf 14564384967) (lf 1711436585663037532)) (node (node (lf 29139004497941) (lf 123159664394326) (lf 29139004497941) (lf 29139004497941)) (lf 11511025036863824265240) (lf 139103322218701) (lf 3408175)) (node (lf 6375563287) (lf 7047028807) (lf 1908841) (lf 3309923)) (node (lf 7046897705) (lf 53331750412365) (lf 13577380161131920359472) (lf 102264245534736))) (node (node (node (lf 5301739535) (lf 131953073193006) (lf 5301739535) (lf 5301739535)) (lf 16174686381) (lf 66526426767385) (lf 3187075)) (node (node (lf 5838659591) (lf 15033213024) (lf 5838659591) (lf 5838659591)) (lf 12550824107) (lf 53332555800657) (lf 3359035)) (node (lf 53328528777233) (lf 58829979623499) (lf 136904835670185) (lf 3539307)) (node (lf 32438747488267) (lf 123709085573321) (lf 203417436438578) (lf 102264782405656))))) (node (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (lf 90068884478223274941366282) (lf 132505178595473) (lf 8121131061)) (node (node (lf 5301723143) (lf 113261912113206) (lf 5301723143) (lf 5301723143)) (lf 16174686353) (lf 136903762043093) (lf 3326211)) (node (node (lf 100615582834823) (lf 136354475212896) (lf 100615582834823) (lf 100615582834823)) (lf 2072763) (lf 106390194929471084095537232) (lf 3522875)) (node (lf 15100813457) (lf 99740291179273090748661770) (lf 59930564976683) (lf 3375473))) (node (node (node (lf 10134610055) (lf 737308) (lf 10134610055) (lf 10134610055)) (lf 7315234859) (lf 6107586579) (lf 1761463)) (node (node (lf 82209907356971112272592904) (lf 12483076154) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1482805) (lf 9150562459341049888920) (lf 3522833)) (node (node (lf 7969822190145161576584) (lf 131957099724906) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11953940565911115726914) (lf 106993846205060452603936802) (lf 3440975)) (node (lf 1482925) (lf 14027432139) (lf 68726792478797) (lf 3375481))) (node (node (node (lf 1138699) (lf 13825761358) (lf 1138699) (lf 1138699)) (lf 25841409253391) (lf 16443482325) (lf 16712016057)) (node (node (lf 3422773267) (lf 117661569302606) (lf 3422773267) (lf 3422773267)) (lf 1396146124410372118) (lf 51133398229021) (lf 3195173)) (node (lf 10403070090) (lf 98530627489893313900199942) (lf 1612345848116297798) (lf 3440987)) (node (lf 127005338443943) (lf 12322848423588720590862) (lf 9298240007367613317292) (lf 3441023))) (node (node (node (lf 13624500363) (lf 100067235512366) (lf 13624500363) (lf 13624500363)) (lf 62125695672337) (lf 48934106603545) (lf 139104597410012)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 12416622745) (lf 6510338139) (lf 3178801)) (node (lf 1288081172622131214) (lf 15638012103) (lf 66527500754985) (lf 3457383)) (node (lf 12416589993) (lf 53331750412305) (lf 132506990739664) (lf 15369109520)))) (node (node (node (node (lf 89070240874630) (lf 128653061865496) (lf 89070240874630) (lf 89070240874630)) (lf 129205167038635) (lf 123709085524113) (lf 68727597867061)) (node (node (lf 113809185431687) (lf 12214640694) (lf 113809185431687) (lf 113809185431687)) (lf 3691421747) (lf 123709622509721) (lf 3482023)) (node (node (lf 963870386017198214) (lf 15704342629) (lf 963870386017198214) (lf 963870386017198214)) (lf 2072749) (lf 106390194929471083827036192) (lf 3195205)) (node (lf 417827) (lf 129206509461643) (lf 1630361895557480490) (lf 3482023))) (node (node (node (lf 13355901063) (lf 15435874332) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 1744981) (lf 70926621122617)) (node (node (lf 97317584773263) (lf 131953878499386) (lf 97317584773263) (lf 97317584773263)) (lf 1482931) (lf 12765570287955625001034) (lf 3244315)) (node (node (lf 1946378251) (lf 138554572243056) (lf 1946378251) (lf 1946378251)) (lf 1745101) (lf 827491) (lf 3162451)) (node (lf 1368103) (lf 14832771277) (lf 68727060930605) (lf 3473785))) (node (node (node (lf 2885902347) (lf 1335386) (lf 2885902347) (lf 2885902347)) (lf 1360112928808026126) (lf 48934106587159) (lf 2072701)) (node (node (lf 10134659219) (lf 15369617486) (lf 10134659219) (lf 10134659219)) (lf 31339772813337) (lf 68725987057741) (lf 3211559)) (node (lf 10477894764999764770828) (lf 113812943986823) (lf 128108608643239) (lf 3244381)) (node (lf 8486322021408760414342) (lf 113813078204559) (lf 62129722499121) (lf 3309953))) (node (node (node (lf 9887797121270329483274) (lf 117659421818926) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849709) (lf 66526426882121) (lf 8658067569)) (node (node (lf 3691192343) (lf 827482) (lf 3691192343) (lf 3691192343)) (lf 16711622809) (lf 6376087639) (lf 3408183)) (node (lf 2214830097) (lf 14027399305) (lf 108807751488355205353373736) (lf 3211625)) (node (lf 15637881001) (lf 62128917192777) (lf 1085497268139327664) (lf 136349106503696)))) (node (node (node (node (lf 4764852231) (lf 286748) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 1728595) (lf 136905641074869)) (node (node (lf 783705509597364358) (lf 131953610063926) (lf 783705509597364358) (lf 783705509597364358)) (lf 3959873587) (lf 136904298930389) (lf 3522823)) (node (node (lf 31337759301641) (lf 16643981413) (lf 31337759301641) (lf 31337759301641)) (lf 1450145) (lf 123709622460577) (lf 3342661)) (node (lf 1466531) (lf 5436448843) (lf 129758144512170) (lf 3424627))) (node (node (node (lf 40133852274697) (lf 16912449564) (lf 40133852274697) (lf 40133852274697)) (lf 15906250925) (lf 5704933397) (lf 70926621024313)) (node (node (lf 7674638247921714299016) (lf 14362001475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1499191) (lf 1810525) (lf 3522845)) (node (lf 50029725442059) (lf 1630279) (lf 1876195) (lf 3424599)) (node (lf 30239724199943) (lf 14832738445) (lf 132507057873101) (lf 3375485))) (node (node (node (lf 9597722763) (lf 15436374118) (lf 9597722763) (lf 9597722763)) (lf 96768768688294) (lf 12617996333166656897046) (lf 1711438235534524524)) (node (node (lf 14161240211) (lf 136353267253326) (lf 14161240211) (lf 14161240211)) (lf 66524279136281) (lf 68725718491165) (lf 3309867)) (node (lf 2214813711) (lf 1035945575462789254) (lf 15504007367) (lf 3490145)) (node (lf 7046766631) (lf 114363102445710) (lf 13577380161132188991536) (lf 10939924496))) (node (node (node (lf 25839664226315) (lf 15369355310) (lf 25839664226315) (lf 25839664226315)) (lf 11879702673) (lf 66526426865689) (lf 8657969249)) (node (node (lf 3691175955) (lf 16107044954) (lf 3691175955) (lf 3691175955)) (lf 172627285393434) (lf 778327) (lf 3522871)) (node (lf 6509830161) (lf 8560262142083443769480) (lf 136905372803273) (lf 3391851)) (node (lf 32438747504683) (lf 123709085573325) (lf 6644457523) (lf 10939990040)))) (node (node (node (node (lf 9597689991) (lf 12482723868) (lf 9597689991) (lf 9597689991)) (lf 8633913990596238000266) (lf 5704933395) (lf 2040023)) (node (node (lf 26939175837705) (lf 113262180548666) (lf 26939175837705) (lf 26939175837705)) (lf 102816485367955) (lf 123709622395033) (lf 3244303)) (node (node (lf 6789122479188201341064) (lf 128658296356966) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 614467) (lf 123709555343520) (lf 3342663)) (node (lf 1417379) (lf 6241787981) (lf 1941613) (lf 3277173))) (node (node (node (lf 110512261177481) (lf 12215148598) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 14832804051) (lf 13872528070709319761976)) (node (node (lf 1204243) (lf 15704342595) (lf 1204243) (lf 1204243)) (lf 30239992635415) (lf 53332555816989) (lf 3473695)) (node (lf 3959644171) (lf 56630687948871) (lf 1892455) (lf 3211609)) (node (lf 88858040197222780681601030) (lf 44535523106831) (lf 139104396091597) (lf 3506557))) (node (node (node (lf 11476787339) (lf 16643981347) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 972895731106496662) (lf 139104664527069)) (node (node (lf 10182981059645284720658) (lf 14362124374) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12416639157) (lf 123160135106764) (lf 3440943)) (node (lf 1288047087359016974) (lf 5973352521) (lf 66528037642343) (lf 3342691)) (node (lf 11879653543) (lf 62127843434573) (lf 132507057856721) (lf 113259361976336))) (node (node (node (lf 43433863553039) (lf 136351119769646) (lf 43433863553039) (lf 43433863553039)) (lf 132503030833297) (lf 103972048137830297584173128) (lf 3195139)) (node (node (lf 5838921751) (lf 15369764960) (lf 5838921751) (lf 5838921751)) (lf 12550758555) (lf 53332555800609) (lf 3391803)) (node (lf 53328528744465) (lf 58829040082955) (lf 9150666052579048063144) (lf 3178861)) (node (lf 58827831894059) (lf 132505178595529) (lf 203416228479026) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ce3f2826510e5 0x24d618e83230a8d 0x24de0c581910a91 0xf5249cc36b0669) (w 0x92a49dc3d906c6 0x1f0c3b0493d80f6 0x1ae63e186b88ec3 0x24fe3b287ad0dbd)) (q (w 0x2506480855f120d 0x20424a1c47b1019 0x2516496890508f6 0x25a4a3c14302c5) (w 0xfec1ea494980be 0x248c4a189009297 0x25363d687aa9287 0x253e3d587ad0f15))) (q (q (w 0xcd24a8c1431149 0x13b428744938926 0x25562af863892a7 0x255e47981431155) (w 0x19aa35cc6b90ea5 0x1d4a34ac6950f82 0x1f0c3e049598f86 0x19ac4aec75312b7)) (q (w 0x1e9a4b0c50f12bf 0x157c4aa85470ec2 0x1bf63e186fc92c7 0x259649083f50fd1) (w 0x15344b3c68f0ecd 0x25ae03d87e892d3 0x19ac4adc95b0f4d 0x25be3d3863a92db)))) (q (q (q (w 0x1e1a4b8c3a71271 0x17744b9c7c10f86 0x100419a49758cd6 0x1a4c36143fb87f6) (w 0x1c443d287808803 0x1a922d8c3270b62 0x84c12e46a58eb2 0x25e60dc824892ef)) (q (w 0x25ee47b84bf1065 0x1f324bec7cb0cd5 0x1b0e361866b0d26 0x25fe370878f0d7d) (w 0x5924c0c33707ad 0x13cc47649838286 0x7fc125498589da 0x1ba63d986e8930f))) (q (q (w 0x262612c80610b35 0x179a4c5c97f02c9 0x1eec3aa498d8b6a 0x100c28f498f8f72) (w 0x1d5e3ac87569323 0xc6a4c9c78f0e51 0x103428f49958506 0x1cae3ac872a932f)) (q (w 0x1a3437849998dc6 0x1d0e3e187428de3 0x1bfa4cdc6910e09 0x267e35d899d8f76) (w 0x3a4cdc99b0e95 0x1d0c3db484f909e 0x268e432800e9343 0x3a429c853001d))))) (q (q (q (q (w 0x1a2438b48439086 0xcd24d2c6cd064e 0x147c26e84db07fa 0xd441e849a78a36) (w 0x1f1e3e3866a9353 0xcd426e83f70a39 0x26ae4d3849f0932 0x26b626e84db0669)) (q (w 0x95a244c4890925 0x13d446d44938396 0x1a3c37049af89e2 0x26ce16682c49363) (w 0x5260a580090291 0x231a0a5c3f70669 0x1bd24d7c9af09ee 0x26d636082c50d22))) (q (q (w 0x26de29d853d0ccd 0x1af44dcc7ad0e6d 0x1cca4dec4591377 0x1bc435e47338f86) (w 0x18641d88666937f 0x20fc00749c1866a 0x270e3c787c8907f 0x9344e2c66b0dc2)) (q (w 0x1b9634986e4938f 0x1c9a4e4c73d049a 0x270428e47279372 0xa5c16349c1936e) (w 0x222423588989397 0x1eec3dc49cd911a 0x1a4634886c0939f 0x21bc18182710359)))) (q (q (q (w 0x8d445088e11096 0x221c4d5889a93a3 0x9b40d649d39122 0x275648e88651102) (w 0x27564ea82711101 0x212e470884b0359 0x6b24ebc70d064d 0x1b32432c91d10ca)) (q (w 0x17f2344c19d0d12 0x95a345c68b0f2a 0x84c2cd46cd8426 0x276e4ce86ee93b3) (w 0x277e16389dd85ee 0x1d124f0c29705ed 0x279639a89e38f76 0x24ba4f3c34b07ad))) (q (q (w 0x26b24f4c8d90806 0x27ae201840d119e 0xf1c4f6c9930d7d 0x19c4336890693df) (w 0x19cc33b890693e3 0x223433a889893e7 0x27de4b3873893eb 0x27e640a866f1021)) (q (w 0x27ee159844901c5 0x1b8434786bf02cd 0xf4403080968dc3 0xea419a49fd87ae) (w 0x59a4ffc51d07a2 0xfdc4ff4a01937a 0x280e06789fa93ff 0x281627b84f311b5)))))) (q (q (q (q (q (w 0x23e2503c42111e5 0x157c2a54a0989e6 0x11641e388c69417 0x1a3434787370e52) (w 0x1a360b386bd0d7e 0x3a394c83b001d 0x14944814737908e 0x20a409988ec9077)) (q (w 0x240433a8922908f 0x283e370824c941b 0x160a0e6c1930399 0x28462f585e906da) (w 0x284e0e1827104b5 0x1b043e5c7590f95 0x285636181668d83 0x27cc48286751259))) (q (q (w 0xdac1b885ec93e7 0x1e36347878c942f 0x2866437846b10fd 0x20a448484c911d9) (w 0x14ec1d885c69437 0x1dd63e18774943b 0x7fc17c4a1f8f4e 0x288e20b845e9443)) (q (w 0x1c043cbc7ad0f2d 0xf641d38392944b 0x17c05a4a2787ae 0x1f0c3c9405980b2) (w 0x1f0e2cf85e88f27 0x17b42f483b10b89 0xf5a514c1a503de 0x180c32c4a2b86a6)))) (q (q (q (w 0x222c0dc88f2945b 0x1bbe3dd86ee945f 0x18fa518c2b10621 0xf6c1eb4a338f4e) (w 0x28de29d85c4946b 0x19ea51cc9cf0f51 0x43628a3b8f66 0x7e41008a3d833a)) (q (w 0x29061e685ec947f 0x10a521c7bb0f29 0x188c4744a4586e6 0x187c4714a479246) (w 0x291e5238a498c3a 0x19ee33e867b0001 0x1d8a33ec36306ad 0x273c3c44763933a))) (q (q (w 0x292e30185fc8f13 0xb1a526c29705e9 0x293e14b82f513b6 0x19f61ec867d07a9) (w 0x87a528c5250b1d 0x1eec36e4a53845e 0xb0a52bc6ff14ab 0x68c1884a59852e)) (q (w 0x7fc43f4a5b8342 0xffc19a4a5d9162 0x1a4e349870694bf 0x1c1e463861f11ad) (w 0x14aa530c1b90a99 0x1eda531c1990a6e 0x134c32a46fd8dfa 0x1a3e34786f294cb))))) (q (q (q (q (w 0x19603180650b39 0x1672533c59f0cad 0x1772534c05f00c2 0x18fa535c3f504ca) (w 0x16d42cb4a6d8abe 0x29c6109825894df 0x1772539c2971149 0x276c1604a7587ea)) (q (w 0x29e62da866694ef 0x29ee310861f1111 0x14aa53ec2970bfd 0x18942954a7f8c3a) (w 0x1224082845e9503 0x1e5652a87948913 0x1c0c541c78f0ef1 0x2a1e15a8666950b))) (q (q (w 0x2a26118823504b1 0x1d9a545c1df04b1 0x7fc2c6468f8d1e 0x2a1654282f8951b) (w 0x1eec3bb4a8f8b1a 0x2a4e2f185c29523 0x179a54ac69305e9 0x6bc2ad4a978ae6)) (q (w 0x1dde52a87769533 0x17b252ac59f0bcd 0x1ecc3974a9b84be 0x1c863d987208e5f) (w 0x146254ec60311b1 0x97c2ed4a9f8806 0xda41b381f29543 0x2a8e3348a6c83e7)))) (q (q (q (w 0x1d92552c5a10cb5 0x110c19a47658f5a 0x17ac0f58582954f 0x122c19a4aa98bce) (w 0x100c2f54aab890a 0x2abe24e8334955b 0x1d12558c3650669 0x11cc31e46ef8dde)) (q (w 0xa2c1804ab38c06 0x1bfc3dd8724956b 0x1a3e34782c48dff 0x163255bc43f0859) (w 0xff40a54ab99506 0x2aee11d8a1c8297 0x3a55ec40307a1 0x97c18d47f78fee))) (q (q (w 0x2b06158831a957f 0xc9c0008a3b0e19 0xa3414a8a3c8e1b 0xa5618384e4851b) (w 0x146a206c40d0669 0x129c51dc51f075e 0x672561c329065e 0x8d418d49a5934a)) (q (w 0x14741b5851a958b 0x11162228666958f 0x2b2646d81391049 0x2b2e43784ef10e1) (w 0x14a20f9c1f306ad 0xfc19a45298a6e 0xcbc271403f834a 0xfd428744e189c2))))))) (q (q (q (q (q (q (w 0x2b3603d87da89c7 0x1ae42854acf90ce 0x3c40b14ad182c6 0x1eec35d4ad389ee) (w 0x61c205851c95ab 0x19ac4ad863c95af 0x142a56cc60312b7 0x278c3e24adb92be)) (q (w 0x2b7e33584af15bb 0x2b862738671097a 0xb0a295c6230a55 0x108414b84b10dde) (w 0xdec1c1870c8ddf 0x2b964cf82f895c7 0x59a573c13115a6 0x1712574c2c3137e))) (q (q (w 0xa0c2f445c5876a 0x2bb62d0858895d7 0x1d12577c5710bd9 0x12cc4a3874595aa) (w 0x10643864ad58286 0x126419a44198846 0x125c5574af1893e 0x1036204840c955f)) (q (w 0xe04579c1330965 0x1de43c7874895eb 0x1de61c0858f095e 0x26f257bc13102c5) (w 0x2be656980f108da 0x2bee3e8816f0fe5 0x2f405c801f0089 0x2e614789a4803f)))) (q (q (q (w 0x97257ec4bd0965 0x1b040b24a8b9516 0x1d643cd46c18cd6 0x10a57fc74b0bf2) (w 0x1c243914b0183da 0x2c0e00083870d0e 0x2c162b083ef0ba9 0x58c4dfc9bf0585)) (q (w 0x21f42da8880960f 0x59a584c6730cda 0x58a585c4571376 0xf8428749bd937a) (w 0x2c36140831a8a1f 0x1cea587c1df0399 0x11643e5c66b0f96 0x2c4e3e2866a9623))) (q (q (w 0x2b6a58ac4d315b5 0x1eec3e24b17897a 0x1f1633587b98f72 0x1c5c1934b198caa) (w 0x2c760f6831a9637 0x1d9a58fc7b70cad 0x151c3b3c66b1386 0x26aa4e1c87d0abe)) (q (w 0x256428349ab830a 0x1d6439d47c18f82 0x19ac3dc865a8e77 0x256607f8b108f73) (w 0xbec588c6930f99 0x1c2c37b4b218cd6 0x19ac16187cd0def 0xf5401583d09647))))) (q (q (q (q (w 0x2c9e166831a964b 0xa0c2f681ef0635 0x1eac3d687469653 0x2cae37b82c68f57) (w 0x2cb61e88b2506ad 0x2552597c48d0a31 0x3fc0b14b3192da 0xed41d885189667)) (q (w 0x25ce4b9866a966b 0x115a59bc55f0a8d 0x1c441934b399372 0x17543c486548e23) (w 0x2cf601483d69677 0xcd40a5838b1659 0x2d060a184b2967f 0x19aa38ac715064d))) (q (q (w 0x8a42d84b4389e6 0x15340eb856e8b63 0x1f043354b458a8e 0x2d1e099881a8f83) (w 0x1d2a5a4c2870fb1 0x2c44335474b8eb2 0x2d2e598887c9623 0x21e24e1c9c310f1)) (q (w 0x19c1c84b4b9696 0xbda5a6c5970b2a 0x16b41934b4f9622 0x257428647178e2e) (w 0x12c24aec4bd1686 0x147a56ec66b15ba 0xf0a5a1c51d0886 0x157431c4b51867e)))) (q (q (q (w 0x2d562b885e696a7 0x4cc5abc07d02c9 0x1f44f7816496b3 0x2d6e03e87d893df) (w 0xa92294c1990a51 0x14f430c42a5832e 0x186e29e861a8c33 0xa8a296c1990a59)) (q (w 0x65410c42a3832e 0x86e0ca821a8433 0x87210fc195043d 0x64c0e7421d832a) (w 0xa860cb82a0839f 0x15fa2e1c53b0b85 0x14e42c0457f8a72 0x171e29d85c68b03))) (q (q (w 0x29fa2c1c5390b05 0x6545294a7f8332 0x2a060cc8a8094a7 0x81a295c1990a55) (w 0x19cc4aa4207831a 0x15b6298856c92ab 0xe1a1c4c31f0711 0x6341044387863e)) (q (w 0x15be298856e8413 0xa72308c5350c21 0x62c0df429d831e 0x16ce29985b2837f) (w 0x812214c3210851 0x62c0e04205831a 0xd2618e83488383 0x149a1a3c31d068d)))))) (q (q (q (q (q (w 0x14ec54945278322 0x251e27989469527 0x258a57ec4e715f9 0x19dc27149638ce6) (w 0x2c0e18f8b0289c7 0x2b8a51fc18d147d 0x139c58b4ae3863e 0x2be62768af8962f)) (q (w 0x27ba20cc3210831 0xca44ff49ef89f2 0x2576276895c93ff 0x2346c9af0d19) (w 0x1a1c00046858d0a 0x19fe33f80008d0f 0x2340c6810001 0x1a5c00e40018d06))) (q (q (w 0x15634d8054803b 0x672066c6a90199 0x1b1c0ce46838d8a 0x1a6e364819c8d2f) (w 0x8b20cec6cb0339 0x1c3c193422d8db6 0xc9e38983268d53 0x19aa362c7cd0cd5)) (q (w 0x1f3c33c466b8f92 0x1ace3dd86b28cf3 0x1ab202ac7bb00a9 0x1eb406646ad8f5a) (w 0x1a8e3c786a2819b 0x1ad2116c78f0459 0x1c2c35346b58eb2 0x1ade38586b68d4f)))) (q (q (q (w 0x1c6200ec70b0039 0x1ecc36946c78f66 0x19fe3da867e8d93 0x1aa234bc7b50d2d) (w 0x1e9434046a98f6a 0x1b2e3d287108d03 0x1a6a000c7850001 0x1e14193469b8f0a)) (q (w 0x1b4e3a8871c864f 0x1c52342c7510d09 0x1c2434c46db8ea2 0x1b6638486d88d33) (w 0x1a1a37dc7090df5 0x64c00746878e12 0x6660cc800e8327 0x3a0cac195001d))) (q (q (w 0x67c0074197832e 0x1c2642b800e833f 0x3a385c85d001d 0x2184007470f9032) (w 0x1c4e42c800e8e23 0x6b2007c7d7001d 0x2c0d64007800e 0x3600681ac8017)) (q (w 0x6b629783230a4d 0x2a4a293c5370a59 0x13dc599452d8762 0x1c662798ad48e2b) (w 0x2c5a38ec16d15cd 0x5d457c47518ce2 0x1e1627b89588eb3 0x1bba3c7c33113fd))))) (q (q (q (q (w 0x19c44ae46ef89de 0x1eb64fb85468f4b 0x1ece23784650db5 0xf223dac33707a1) (w 0x264c25a845b02b6 0x1f1c33589e31372 0xe045a847bb9626 0x1c964f187248f93)) (q (w 0xf6c20187c910d9 0x6842c185ec8f9b 0x2aa43e7ca37046e 0x206609c82f68faf) (w 0x215e0058007032d 0x12dc25881391035 0x21761da85ea90b3 0x21862b285671349))) (q (q (w 0x256618082310439 0xf224aec9730bb5 0x4cc38a49f78e4e 0x2a4e2df8aa893ff) (w 0x12d256ac9ed02c9 0x1d2c57a4ae793ca 0x1841c94af992fa 0x2cce1eb83d1162f)) (q (w 0x179c2f68237146d 0x2d7611d85c296a3 0x59c07e80f90d0d 0x196c4d084b296bf) (w 0x1c325b0c4c90272 0xf125b1c3410672 0x2d6e1ed841116b6 0x8725b2c4c915e9)))) (q (q (q (w 0x1e2432b4b6780be 0x3400387288f13 0x2b541e24b698016 0x2d1e5a3807d15ab) (w 0x2b525b5c2d712b5 0x2b4a56ac07d07d2 0x1fe440d8b6d8266 0x2b525b7c16b030a)) (q (w 0x11cc59c4b7182e6 0x16844ae4b398d7a 0x2dce3618ad292bb 0x58a5bac4030a39) (w 0x19625bbc97d0d22 0x21c25bcc7430f6e 0x13cc2ca837915e6 0x298c40d8abb16f2))) (q (q (w 0xf6c59d85a110f6 0x220443e84b710e2 0x157c43b833509b6 0x136c440860310fa) (w 0x2de643c8877066a 0x2b8a5bdc16f13dd 0x13c425884b3084e 0x2dfe2cf8b1896fb)) (q (w 0x298c43f8603169a 0x21c4201886d09e2 0x2e0e39284ae9703 0xe0427884210f9a) (w 0x21ea3e6c40310da 0x206c25b8b8115f2 0x21b427884db1102 0x21c443f8b790806)))))))) (q (q (q (q (q (q (q (w 0x25525bcc877066a 0x108423984b10f56 0x219c0778b768f57 0x1eac5c0c86f0c4e) (w 0x5ac0c287f90266 0x13cc44086031036 0x21c425b887d1686 0x21e443b833509b6)) (q (w 0x2e164d084b08f57 0x3c425889e508ad 0x2aa25c3c42108e6 0x220430184b716fe) (w 0x1eac43b833509b6 0x21c4279887f16f2 0x2de60998adc8f57 0x21bc210881b096e))) (q (q (w 0x2e2643887ab0c46 0x2de25c5c6231595 0x2e364378b798842 0x1eae3d58b8b1711) (w 0x206c25b861f1719 0x2b2a5c4c7ab10e2 0x1eae3d58b890c3e 0x21dc17482ed16d1)) (q (w 0x2b4c3a284b09597 0x5ac0c287f90266 0x2c9e12f8b269713 0x2e1609c8b850cb1) (w 0x2b725c5c5a11631 0xd5c1eb4b8f8272 0x2e461c980610006 0x196440c85f50961)))) (q (q (q (w 0x2e562fa86589727 0x582550c59f1541 0xa5c58341619376 0x2e5e11985c6960f) (w 0x10845b780f11671 0x2e0459cc1850ff2 0x61440d87f90266 0x3d422b4b8182d6)) (q (w 0x1eac5c0851a9733 0x167c2ea4b8190fe 0x2e7601481929737 0x3c44be873b08ad) (w 0x12643fc8461173f 0xcd4242886f0842 0x115a5c0cb8110ee 0xce45714ba181e2))) (q (q (w 0x18042fc4ba38682 0x3c40b98b0a974b 0x1eac28d4ba788e6 0x2ea62da8b4c8f57) (w 0x206c03e81330d81 0x2a0c39c46c182d6 0xcfc29284550b12 0x2bb239cc4210702)) (q (w 0x180c2928955143e 0x11640398980943f 0x1afc4c98b5a9303 0x1b0c5ab4b5b96ae) (w 0x10445ad87d89757 0x2eb61ed851c96b7 0x21c25d7c17315a5 0x13cc4384b819702))))) (q (q (q (q (w 0x2c0a5c0cb811763 0x13245c24bb38736 0x16bc2d689a4970b 0xc6c12f85dc976b) (w 0xa22319c2cd0c66 0x18fa5dbc31b046a 0x18e43c387a70c66 0x25cc2ea46338f4e)) (q (w 0x2e0424b87aa9773 0x21ba3d5c877066a 0x13245c44bbb8842 0x3c450a4bbd9036) (w 0x1a1c38f8348977f 0x2d765ae86669783 0x21bc362840116dd 0x1eac5c088710c3e))) (q (q (w 0x2e062dc85e88f57 0x2e4e26481391725 0x12c23d5cbb10f55 0x1f625e1c1330992) (w 0x61c2008b5996b2 0x2f1640d816b0d8a 0x28ea30cc2b50c31 0x21c443687ab178a)) (q (w 0x2bfe57f84ae978b 0x179c2ae896d0c71 0x17f24b6c6030b6e 0x26e43cb84570576) (w 0x18943e38ad910ce 0x2b7a5e3c6031696 0x21ec25b8bc98702 0x2f1c204896d0a3a)))) (q (q (q (w 0x25b643f87ab0842 0x189c3fc8b6b10cd 0x11844b6886f091e 0x25b6436887f0c06) (w 0xec430cc6190ccd 0x25b444084dd0a3a 0x2f1443887ab065e 0x2dae1d4859492db)) (q (w 0x163c2c482270b65 0x2da643b8b68978f 0x21cc5e5c4bf1035 0x1f061f287c0979b) (w 0x256c31c81dd0ad9 0x1f1c4a685250be2 0x1b2c3b78781178e 0xe045e4841d0d52))) (q (q (w 0x16222f8cb131522 0x16d443d83810a4a 0xa1c2f54bc78b3e 0x17c43ec887b0b6a) (w 0xf6c1f083dd07ce 0x21d44be87570a0e 0x1f0443e888110d6 0x21b44398bcd10fe)) (q (w 0x5c440d4bcd90e2 0xf9c5a485ea979f 0x2f462868b4987b6 0xc3418d82eb16d1) (w 0x2f4e2ee825f061e 0x2f425eac3e50abe 0x2f5443e8bc7179e 0x1d5c3c3862310f2)))))) (q (q (q (q (q (w 0x2c4c4be86951522 0x2f2c23d87f910da 0x2f3443f8a1910e2 0x1e0a5e6c88110e6) (w 0x2d2428347838d12 0x11125a4c97d0eae 0x2f3e30c84458886 0x141c1f083dd0be1)) (q (w 0x2c4c4e786588be3 0x168432a4bd18c06 0x2f5e25e8bd097ab 0x2f5c27d83bb1799) (w 0x2f2c2864bd790fe 0x25f43ab8bd702d6 0x13ec5e64bd787ca 0x21fc58989cf145a))) (q (q (w 0x4c5be4bcd8776 0x206c0998b7702ca 0x2f6641c887502d6 0x2f325edc6231551) (w 0x1a4423c847517b2 0x2f3643f897d0e96 0x2d2644085b51691 0x18e432a855d14a9)) (q (w 0x1f1c4a68b490c06 0x141c1ed8b13139e 0x17c25a4c97d0eae 0x2f345a4887b145a) (w 0x25f45898757139e 0x21f443f886b10ea 0x179a2f8cbcb17ae 0x17a21b1c36706c6)))) (q (q (q (w 0x17b25a4c5eb06da 0xaec14e4bcd850e 0xc341408b688577 0x1b2c3a784d897af) (w 0x17e4065842889b3 0x1d740d6474f8bf6 0x2f76143831a97b3 0x16c22f8c5f110e1)) (q (w 0x157c2ea85dd0746 0x19644c7850a8b63 0x2f563018bd497bf 0xc045f0c2af0545) (w 0xdac1b8898c97c7 0x424082872897cb 0x2f9e206851c8e53 0x4a25f4c33f08a9))) (q (q (w 0x146a501c1271406 0x265a5f5cbe7090a 0x25b25f6c96d0916 0x2b5c3ec88710d82) (w 0x17c443987ab0776 0x25b42898bc48d83 0x17c443983bb0d82 0x2d5c09988708d83)) (q (w 0x5ac0c3881b0fb2 0x1a442f88873158e 0xcac27286c112fa 0x25b2360c6c10652) (w 0x2e6c5a6496d958e 0x19ac57c878d10f6 0x21e453183db0abe 0x2fb4311851f10fa))))) (q (q (q (q (w 0x21c45bc886f0916 0x12dc4d684dd1036 0x1b041dd887712da 0x1b0643f85f110e6) (w 0x2d624b6c5bf0c31 0x25f4348881b030e 0x5ac2f8887310e2 0x15cc53145f18d82)) (q (w 0x1b062da898d169a 0x33c0714af990f6 0x21e2067c1270252 0xed45cb41278c3a) (w 0x14325acc5950b3a 0x263c32d4b7992be 0x2e5e2db8594931f 0x121e24884870669))) (q (q (w 0x1246251849b0669 0x24e224dc2ef0635 0x179a49cc443075e 0x4640b34b9b8b6e) (w 0x1b241024119815a 0x1e5c2fc4bc58d06 0x187c4374bed8f8e 0x2fc62ae854a97df)) (q (w 0x1eaa30dc2b50c35 0x116a5f9c32b065e 0xcfc4be873b01fe 0x1874310887910ce) (w 0x2fbc2f888710842 0x10344c645f18be2 0x2fde2108bee97eb 0x17b25fcc33f17dd)))) (q (q (q (w 0x10845f44bfb87b6 0x2e6e2068b9a97d3 0x21bc3fc8421173d 0x58a5cfc48d0942) (w 0xf6c52a4bfd81de 0x1d4c3db85070caa 0xde43da4a55897a 0x115c0aa84b097ff)) (q (w 0x2cb2600c73b0e96 0x2b6a601c3d106ca 0x3006210897d1802 0x151a602c2330431) (w 0x26a419b88790a4a 0x50c2584c0787a2 0x275c39083869813 0xcdc0aa845a8e43))) (q (q (w 0x298c2ca4c0b87a2 0x17fc1558610981b 0x11b45cc4c0f8bf2 0x14341f587209733) (w 0xde42588c0b00a2 0x5940978b5e9817 0x1d4c60584ae96bf 0x26e44f1846908c6)) (q (w 0x1f1c5898c010d2a 0x21b4435887510fa 0x25a605c4210be2 0x2c942bb805f179a) (w 0x21b4596859d07aa 0x7ac5b44c118be2 0x8c410c83030bce 0x196c2cf85970bd6))))))) (q (q (q (q (q (q (w 0xe3c25787430f6e 0x17c44368c1106f2 0x302c210887714fe 0x187430f886f0b0a) (w 0xc245b44c119102 0x15e41c782310432 0x16d44c685950b2e 0x17c44368c0b1822)) (q (w 0x187c437887714fe 0x2a8418d4c0b8b0a 0xde4177816b0b2a 0x1d4c25787f90a1a) (w 0x1a544f1878d08da 0x21f4589866b1802 0x196c4404aa18842 0xde42ca859f0b6a))) (q (q (w 0x1d543a189cf095e 0x29fc0bb850d0ea6 0x2a8420387d910ee 0x17c44368c0b07b6) (w 0x21bc210887714fe 0x40422d47438c3e 0xe144eb867b068a 0x17fc257829906fa)) (q (w 0x1e5c4f1846908c6 0x1f1c5898c011372 0x10843a1887b0a4a 0x21e441c886b10ea) (w 0x21bc31088670c3a 0x2e9432641018c3e 0x182c14785fa8e87 0x21cc08088709543)))) (q (q (q (w 0x115400c83488203 0x16ec30c4ba588ae 0x2d4c52a4c0b866a 0x180c3e38695129a) (w 0x2d4e02f83d494ab 0x21c25cbc38b172d 0x286650c886f1802 0x300638d83eb0d51)) (q (w 0xd1a608c6a90e35 0x2da2600c50d1802 0x9ec5eb4c13861a 0xb343ec8bd78636) (w 0x2204283863f07ea 0x180c3a987a702d6 0x157c5a5869515b6 0x304a31fc87910fa))) (q (q (w 0x29544408c13861e 0x141c1ed8b2910e2 0x1a5456d875302d6 0x21fc31fc6230c7e) (w 0x2f5a52ac8730202 0xbac6094b298302 0x14341fa87d91652 0x5ac2828bd29653)) (q (w 0x28b44408b290a0b 0x1a543a987870f6e 0x21f42af847b0ff2 0x2202594c62310f2) (w 0x2f6a5e9c87f17a2 0x2b7a5ebc34b0796 0x1ca45eb845f082e 0x16544388379071e))))) (q (q (q (q (w 0x1fe42308bd30b6a 0x21fc52a8b2908f6 0x21dc29588730202 0x3002394c5f110da) (w 0x1524440801b0a0a 0x21f44e1855f17aa 0x112c2f8886b10ea 0x1edc3c387530a4a)) (q (w 0x11e43e387650d2a 0x18fc23d87f908ea 0x1522282c62310f2 0x2e22b3c567036a) (w 0x19542fd85a90b4e 0xae431d40b98c06 0xa5c183886894ab 0x159c05c88810bf6))) (q (q (w 0x18fc23c84750eca 0x1a543db87c70f2e 0x219c31188790a4a 0x21d443588390c4e) (w 0x1cc05487d88173 0x88c1e883d9080e 0x162c1bc8397073a 0x1a642d580390b12)) (q (w 0x1c6c38f86a90d2e 0x152419b801b068e 0x2e430386310a8e 0x11d423d85050ace) (w 0x1d94548863f08f2 0x1a543e38b130d42 0x21e4394887b0a4a 0x112c313862310ce)))) (q (q (q (w 0x21b441c886b10ea 0x40443f88730be2 0x2a607f81668073 0x21cc08080391431) (w 0x2e61bc83d48073 0x2a9a080c3370a8d 0xe2c4a5439d8752 0x16ae1d585e68a0b)) (q (w 0xcd231fc3f914bd 0x1a662da8be5088a 0xd444d48b1707ad 0x252e07f89468e53) (w 0x1f3a50cc34b1665 0x16ac5a847cf8756 0x1f3e3e78aa88b57 0x206a52fc57515d5))) (q (q (w 0x187c43f4b1782fa 0x21c45e580389653 0x1cec3cd403990e6 0x25b6197896c8f37) (w 0x12d25e5c42108ad 0xf5c1bc83511776 0x108422a4bbb87aa 0x2f5e3018b4a97a7)) (q (w 0x2c2e07884211615 0x108425789e508b5 0x9c216845e9803 0xd2c60ac9fd000a) (w 0x1f2e3e58bd2982f 0xd4443f8aa917ad 0xe45f9814b091a 0x118443b85f110da)))))) (q (q (q (q (q (w 0x2f5c3e5886e97af 0xca43c783b5066e 0x147c28e846109ca 0x21b401c8bf30296) (w 0x220443888770be2 0x21fc3118b4a8f1f 0xf441d58bda8f97 0x2d2c5bf8bd69697)) (q (w 0x2aac43f86030f96 0x2fcc0a5848d0916 0x21dc2f8886d0072 0x206c44088710992) (w 0x10845c447cb88c2 0x1f2c5bfc86f1697 0x220443884c90072 0x2ca23e5c78f1036))) (q (q (w 0x273c2ca887b17aa 0x21c4264887d1626 0x298c59a881b1102 0x146427283a91352) (w 0x21dc5f9814b0f96 0x2ca62f8886d0072 0x2fcc0a589a91819 0x17c443688770072)) (q (w 0x21ec3b38c069713 0x2ca42f3855d1712 0x146427283a9166a 0x21dc5f9814b0f96) (w 0x1d9e01c85f110da 0x2dfa3e5c99b05f1 0x21c4264878f0ece 0x1d9e440881b0072)))) (q (q (q (w 0x1e3e2308b9f0071 0x2c2a594c9ad1815 0x1fe4230851d02d6 0x1cc245886f093e) (w 0x2fcc0a5836507ae 0x21dc2f8886d0072 0x2e2425b8ade9713 0x21bc1e8842106f2)) (q (w 0x52c594848b06ca 0x21dc2f8886d17e6 0x2b7e3c780390ece 0xcdc43c85251385) (w 0x2fcc0a583d71776 0x21dc2f8886d0072 0x206c099816500e6 0x52c4d6851d02d6))) (q (q (w 0x21dc2f8886d17e6 0x1b1420080390ece 0x1e3c43f897d0e96 0x270e1b28b328f1f) (w 0x2b7c43d878f0652 0x21b401c8bf30296 0x1e3e43888770be2 0x17ac2f381eb1825)) (q (w 0x2fcc0a58aaf0b7e 0x21b401c876710ee 0x26b44b64adf8be2 0xe43b388770f56) (w 0x2f9459947ab95be 0x1eac56fc32906ca 0xe45f9814b0f1e 0x1d9c43b85f110da))))) (q (q (q (q (w 0x25f43a58af28f1f 0x21c41a583d106f2 0x146440d89ad096e 0x21dc5f9814b0f1e) (w 0x1d9c01c85f110da 0x206c25b8871171a 0x2fcc0a5878f0a32 0xe42f8886d10ee)) (q (w 0x17c62bc8c128073 0x1d9e2f682831825 0x1ce443c478f8be2 0x21fa3d5c86f0c3a) (w 0x19dc43e86750f1e 0x19323c7c6711102 0xa0c5658b690c2a 0x18562f385ed0b82))) (q (q (w 0x3bc38c4af38be2 0x2e365758c129713 0x16d424387ab10f5 0x17c45c6859f0b7e) (w 0x19d443f887708c2 0x19c4440867710fa 0x2b2c330864c8f57 0x1eac2f88b8d0b82)) (q (w 0x21f433a887f10da 0x21cc33888810cee 0xc0c43447ab90e2 0x278c5b7851d10b2) (w 0x2fa439e87350802 0x1184246886f0842 0x15e45b4857110f2 0x19bc43e866d10fe)))) (q (q (q (w 0x19bc43e827d0072 0x187c5bf48598072 0x146425b8b7f9036 0x19b443f88590a3e) (w 0x1ce443d48598072 0x2abc24685b710de 0x19bc43e887708c2 0x2e7e2cf866d10fe)) (q (w 0x1aec4f18bf70961 0x206c3ec813316ae 0x14640b58187096e 0x21642f58b9f0a3e) (w 0x21f4436857110f2 0xe4336887f0cde 0x21fc5cf812690b3 0x185c27241278cda))) (q (q (w 0x49c28c864d166a 0x9f41418acb16d2 0x21c442c85e70bda 0x19bc43e87ab10da) (w 0xe4440866d10fe 0xcec4f18b7c824f 0x2d5c4f786bb0686 0x5ac40d84c90266)) (q (w 0x2fba30bc83910ea 0x12dc5a6887b0f9a 0x21e453186170a36 0x21b443885df0ae2) (w 0x103424b842f07b6 0x1f64336887f10ee 0x1eac09384090822 0xe4440866f10fa))))))))) (q (q (q (q (q (q (q (q (w 0x2b2c2dc8b4c9073 0x111c3e6864d10f6 0x21bc30b851b096e 0x187430f8a7f10f2) (w 0x10bc24b87d91072 0xf6c20684090822 0x19b443e887f024e 0x21c443b88810cde)) (q (w 0x49e01c87ab10da 0x206c3ec813316e1 0x185e0c281870ff2 0x147c28e849d1359) (w 0x144c2dd86668f9b 0x21e2324caaf0c92 0xfa44f7861d17f2 0x61c40d87d90266))) (q (q (w 0x21c443b87cd02d6 0x21fc09387ab10da 0x199a41cc0390ce6 0x2abc49c83b10c86) (w 0x29fc2ca464390ee 0xde41c08b3510f6 0x146c0c38617082a 0x190c4368877135a)) (q (w 0xe443e867310fe 0x21bc19f89ee8c2f 0x187430f813310f2 0x2ba242cc16b1036) (w 0x2e0c3e44b7181de 0x2b2c3264b7d8702 0x21ec5a685bd0cbe 0x21e4437842116fa)))) (q (q (q (w 0x12dc30e861f14fe 0x103c3ec88590a36 0x190c30b832906da 0x19cc43f883907b6) (w 0x21b4438887710fa 0x16f609380390f56 0xcfc5f485250f59 0x15c4324887910f6)) (q (w 0x16fc43785e70aba 0x21dc2308aaf091a 0x26b42bb86148c2f 0x21dc3e686170a32) (w 0x18563d5886d10e2 0x2aac2df83170bd5 0x26b428e8b3910de 0x1d9c43f887706e2))) (q (q (w 0x278c57a8af88c2f 0x1f640998b570d76 0x12dc4d684dd1036 0x147c28c816b030e) (w 0x21c443b86150c2e 0x49c01c87ab10da 0x5e45a346158b7a 0x1a6443d881b0702)) (q (w 0xf6c43684990ff2 0x1f6443b840d0812 0x1cac3bd46178822 0x2f1c43d87c90c87) (w 0x187c3338a7910de 0x21b4309861d10f2 0x21dc20684db07b6 0x304c2ba8a628c93))))) (q (q (q (q (w 0x21ec5848b4d171a 0x206c0998b5b0702 0x146c0b5864910fe 0x103420484db0c2e) (w 0x21dc09385bd0c2a 0xe43d5886d10e2 0x16f634982f8824f 0x185619a83b50bcd)) (q (w 0x1d4c21087331731 0x12fc310850910ce 0x2c5c43787f91036 0xfe43ec84870922) (w 0x11843c783db080e 0x19d443f887110ee 0x1bba243c67710fa 0x1704565461781ea))) (q (q (w 0x184c2f88b8d0c9a 0x2bcc1fc83ff066a 0x21fc43e8881090e 0x21dc33a86770ce2) (w 0x2ef2243c1270072 0x21fc246886f0842 0x300a2f8c0390cda 0x14741d483b516aa)) (q (w 0x21dc557848d0be2 0x100c336887f10e2 0x49c01c866f10fa 0x206a2f8c48710e6) (w 0x2dfc43846499696 0x12dc336887f0cbf 0x100c2f8851f153e 0x2204093866f10fa)))) (q (q (q (w 0x17c624388730072 0x2dbc35e89b91741 0x1fe428e84210d33 0x12844d683f710de) (w 0x21dc24e8aaf091a 0x121c439812710e2 0x2aaa377c4610be2 0x21dc59c886f12da)) (q (w 0x100c28e85f110e2 0x21fc093867310fa 0x121c43980390dde 0x21f42018adf135a) (w 0x21dc377887f0ce6 0x121c43981270072 0x197c4d346ef8be2 0x17c425b81270dde))) (q (q (w 0x1464243887310ee 0x197e24388730dde 0x21bc1a58c1707ad 0x26b426d88711672) (w 0x1bbc4d381870a32 0x121c43985f110ee 0x197e093865f10fe 0x15143b3c29713bd)) (q (w 0xc1c43c886710d2 0x1e7c607861d0c42 0x26e4238845b064e 0x1af426386991486) (w 0x192407884210d76 0x21d430f886f16de 0x21fc217864f10d6 0x6143fc814b0ce6)))))) (q (q (q (q (q (w 0x21f440d88710266 0x269c01c865f0806 0x49c2f888770dde 0x2aba01cc48710e6) (w 0x263c285412787ee 0x134c0be8bde890f 0x183c3068bb48be3 0x183e15981228c1b)) (q (w 0xc02324c1390961 0x7d412c465f8426 0x15a42b58bb48d33 0x1bbe30188988ad7) (w 0x1e3e09e81410d09 0x20fa3cfc2af0601 0x1eae448800d0016 0x1eaa3d6c27904ad))) (q (q (w 0x154c12b47ab800e 0x206e046825a8aa7 0x96241cc71d1039 0x24c1ec483f84de) (w 0x2a2c0e7825c90b3 0x21b60268b0290d3 0x972438c03104b9 0x2802439c25b14a6)) (q (w 0x2e6c557487581e2 0x27dc5f44877892e 0x2b9c5f4498f867e 0x279422a49f78842) (w 0xeac1c84a01896a 0x1eaa529c59d0b2e 0x101428e47ab9122 0x2b9e175831a9597)))) (q (q (q (w 0xea45584af38502 0x2072558c3d507ae 0x24412d4af982da 0x2cb430f85829613) (w 0x7a2a8c55106ce 0x7e05e81f106ea 0x255258bc1e5039d 0x71c12b4b39929a)) (q (w 0xc1418187aa968f 0x1d4c3998bca9697 0x4e45104b5b8a12 0xb9c17587aa96df) (w 0x4cc279816496ff 0xd4c04783d69707 0x2e663b28548971b 0x28425cfc59f0b15))) (q (q (w 0x104a5d0c1a104de 0x3540cb4bbb874e 0x2f1e1088be2977b 0x2f5e0ca819304b9) (w 0xbe25efc2970581 0x7fc4814bef94ae 0x29dc17b4bf3914a 0x295e52b82f494ef)) (q (w 0x2fde2ce8c050b29 0x15325fcc7770b19 0x6cc51e4c05866e 0xa5c44a41b38376) (w 0x302e13287dc980f 0x2ad2606c2970bf9 0x2ad612482c703ea 0xd1a60bca630b31))))) (q (q (q (q (w 0x922608c31d1822 0x1a740374c198dca 0x28e431d406f8d02 0x306e331861a8d3b) (w 0x93a60ec23b0b8d 0x28e432b4a5794ae 0x307e0dc89009473 0xffc5a8836707ad)) (q (w 0x30861ce851c87ff 0x26b2611c1270f99 0x270c4d64c25869a 0x49c28e4c279272) (w 0x30a61b38356824f 0xa92615c5a10cad 0xd941ab42a5855e 0x1a40358a3c985b))) (q (q (w 0x30be29285fa80d3 0x30c62cb83ab0b39 0x30ce044807b0fbd 0x177261ac33f078d) (w 0x22450a4c3787d2 0x307e60f888c9873 0x115a61dc0ff141d 0x4c44114c3d81fe)) (q (w 0x20ca620c89f187f 0x142a621c8af0262 0x16e42cb4c4589a6 0x2ba607f8ae8988f) (w 0xf12624c66f0ba9 0x30742cb4c4b87ca 0x2a543624c1d9862 0x220c31088b0952b)))) (q (q (q (w 0x81434286d6989b 0x9c41368006989f 0x2c003884298a3 0x1c42748439152) (w 0x1c941e24c538016 0x6540c982568e4b 0x222a62ac00b000e 0x1745ce4c57897e)) (q (w 0x210a02ec25904ae 0x8440ca4843801a 0x31560068c54973b 0x17a42f683b1146d) (w 0x10843018b8498b3 0x2e162108b8498b7 0x31760f381e104ad 0x9525d0c5c11741))) (q (q (w 0x235262fc1e703c2 0x20da630c3e707ea 0x2842631c4bd097e 0x17b2632c1a90b72) (w 0x12fc40f4c67881a 0x16d42f44c69914a 0x31b60f081ce98d7 0x2aaa637c3810785)) (q (w 0x134c47d4c718756 0x1fc2639cc63104e 0xa8c1804c758c06 0x146c51d84e498ef) (w 0x31ee19f888698f3 0x1c263ec5251125 0x2d605a80bb0766 0xece1c1837b0831))))))) (q (q (q (q (q (q (w 0x9b413883030019 0x32061098a5298ff 0x3152641c2130b39 0x3216182830318ba) (w 0x321e194832b09c9 0x2b1a50dcc731435 0xbb418d4c89990e 0x3236264888a9917)) (q (w 0x323e25b84610a35 0x324612b821318b1 0xcd240dc1c51035 0x96a205c40b081e) (w 0x311a016c027005a 0x19bc32b4c93841a 0x325e1f2850c992b 0x326612d805f043d))) (q (q (w 0x79c0f081a118ba 0x32762af85d69937 0xaee15480c30575 0x17a253cc2b514f1) (w 0x1cc12c4c9f8ae2 0x328e20685189943 0x12ca652c33d1349 0x16845dc4ca78702)) (q (w 0x7fc2c54bb98cde 0x26664cc824c9953 0xd601b80351349 0x32ae202809107a9) (w 0x27c448486751261 0x2db435c850893e3 0x11b433486b9897e 0x14944b4866a995b)))) (q (q (q (w 0x22c423987fc92d3 0x21fc239886e995f 0x219c3fc86210c4e 0x1fec313880290cf) (w 0x32ce21086489963 0x32d62358473100d 0x32d4409846d120d 0x237423d8802996b)) (q (w 0x32e6170831a996f 0xcbc20a4cbb84e2 0x32dc47444158656 0xe044954cb7996a) (w 0x200423688c6997b 0x330602f8256997f 0x10a661c3db0a31 0x8544c44cc586de))) (q (q (w 0x2626660825a842b 0x33061948af1132d 0x331e20184111865 0x10845e5879b0bfd) (w 0x7ac0f2825a8f37 0xffe19483fe9993 0x24ee19483931275 0x2ff2665c57918b1)) (q (w 0xcfc5034bfd82da 0x1c8a503c45708b2 0x9f43d546d98db2 0xf944434ccd8506) (w 0x16c0384ccf912e 0x334e555851e99a3 0x1fea66ac089110d 0x2043434cd781e2))))) (q (q (q (q (w 0x14dc53f4cd99636 0x2a0629b8a8094ff 0x2812295c5370a55 0x8dc2964cdb8896) (w 0x111e2238c1a8a5b 0x171206bc0d7156d 0xb8c5bf45c58a76 0x2dfe0c08af2956f)) (q (w 0x215a5a0c4f31681 0x19b45164857801a 0x2a963378aa4945b 0x2f2a60dc4f71879) (w 0x6a45d04bcb89de 0x20fe106883e9743 0x1f2257ac4f115e9 0x13cc5e147c989e2))) (q (q (w 0x2d5e27c8b569787 0x260a5b2c4f116c9 0x13c45f4498389e6 0x2db60b68b6c97d3) (w 0xe256fc36b15bd 0x13dc0544c3d930a 0x325e33b8c968153 0x2f6a5c3c4ef170d)) (q (w 0xc7c3904bdb8c3e 0x2ac62218ab08e43 0x32b2627c18d189d 0x6846324cad82da) (w 0x33760d08cca98cb 0x2b62598c6731661 0x13c43bc4ad98cda 0x2cee3378b3a8ef3)))) (q (q (q (w 0x2b523e0c6770f81 0x13dc5d34ad589f2 0x2ed62998bb4974f 0x28024fbc4f113ed) (w 0x14c42b54a0189de 0x17c633885f08ad7 0x2c2a306c5330c19 0x62c0d94b0b89e6)) (q (w 0x218629888608367 0x2dca43ac4f710e9 0x13e43dd4cdf89ee 0x18ce33986328f77) (w 0x4360868005021d 0x2f4a087c6771609 0x13ac6254b0589de 0x312e2758c9697a7))) (q (q (w 0x2f1a5eac67317a9 0x13ac3e04bc78012 0x2f262788bc88f83 0x263a360c3290d81) (w 0x13d45be498f89ea 0x30062778c0096fb 0x16c239cc4f50e71 0x1a7c04545b18ce6)) (q (w 0x5c441b408b8d02 0x22a4421469f9212 0x325e2648a2c9087 0x2692670c5250a91) (w 0x155458b45a38b46 0x1d5c28545558062 0xc3462a4ce389a6 0x23641f387f099cb)))))) (q (q (q (q (q (w 0x1f4c1f3882299cf 0x2624119821e99d3 0xb7c62a4ceb84ae 0x321c6514ced85c2) (w 0x33c61948a3699df 0x33ce03981af04b5 0x2d324c7c381131d 0x33d629b83310a76)) (q (w 0x33de17082df16d1 0x17a22f8c6030be1 0x249267cc5390a76 0x284267dc8d9067e) (w 0xb2a67ec1cb0386 0xa960028027054a 0xd5a678ccf10b05 0x19c33e4cff9276))) (q (q (w 0x27de1c089f69a03 0x24c202ec06300b9 0x1f8a031c9250abe 0x12dc5164d03897e) (w 0x165403382189a0b 0x12dc5f34d078b2e 0x106619e84189a13 0x342e2cb8c310b8d)) (q (w 0x3144005800d17ad 0x1c225ebc26d04e2 0x9b4628800b001a 0x343884d0d84e2) (w 0x343e48c80070016 0x3446001838f0cf9 0x344e4768bcb11b9 0x163a68ac60311d5)))) (q (q (q (w 0xf6c3e44d178702 0x346e00281469a33 0x95a069c0d3028d 0xdd40224d1d841a) (w 0x101c2018188808b 0x347e1dc807086eb 0x3486182830318a9 0x348e2f583cd0b29)) (q (w 0x2e1a692c4210bf1 0x14dc6764b878992 0x2464301891c99db 0x1c4430189a29a4f) (w 0x349c003800b001a 0x2c00681989a4f 0x24ba694c537000e 0x132447c4d2b8c06))) (q (q (w 0x157c31d4d2d906a 0x36c06e80689a5f 0x1a1a698c15302a2 0x2f2a699c12f025a) (w 0x8dc2cb4d3588e6 0x33c462c42379a16 0x2f463368bd099e3 0x2ab269bc3750bd9)) (q (w 0x9c45a34d398506 0x29a41e680989a77 0x7a45014d3d8b3a 0x7a60c2831b0a36) (w 0xc6a69fc2131a75 0x350e1758d41830a 0x351622385130c99 0x20126a3c0b10131))))) (q (q (q (q (w 0x343fb4d4989e6 0x202c003880b0016 0x2c00387128fef 0x652389c911001a) (w 0x1cda6a5c00d000e 0x233c006800b000e 0xa0c0e282568e6f 0x17b42df84129a9b)) (q (w 0x6e44434d4f8bd2 0x4c44134d5191a2 0x35560b289831aa7 0x2fe60ff8bf9130d) (w 0x92266bc0ff19ad 0x17fa3cac5fb0f2a 0x1e5c2a682c708a6 0x1c0c38089670de2))) (q (q (w 0x2da40ff81b905ea 0x29bc38985250f5a 0x34a40c981950e12 0xc1c1878843052e) (w 0x1ec61d47ad861a 0x261447f81b902fa 0x9e428887e71826 0x19342f3825f050e)) (q (w 0x33e44db890d105a 0x1c29e85390a76 0x1eac30f884b0c3a 0x304e187830d0c42) (w 0x10c2528111023d 0x179c14383170a22 0x33e44db80e30c9a 0x14f419985390a76)))) (q (q (q (w 0x18743d6800b065a 0x18843d5861f1096 0x446609830f061a 0x19342f3851109bd) (w 0xccc29c853b136e 0x444006853d0662 0x353a088c30d061e 0x2282251c64d0946)) (q (w 0x22b445588a3131e 0x263e3308aea894b 0xa0c64581890946 0x1932251c1110af2) (w 0xfe42f486610922 0x6940c484a30bda 0x4442bc82831916 0x2a3e0ff8a8e8947))) (q (q (w 0x23b2609c52511e5 0x263a61dc8cb0702 0x1d624c7c1110af2 0x34dc47288d3067e) (w 0x4c430e861f123e 0x240c4568831101e 0x128c0c08c6b060e 0x44414185791916)) (q (w 0xe0425f8b889a9f 0x1d645c4c8db14f6 0x27dc4014d578c3e 0x355c41249f7900a) (w 0x23b23acc61f0eb2 0x20926abc8dd0e72 0x355c3ac833f1712 0x20023acc61f13ee)))))))) (q (q (q (q (q (q (q (w 0x232441187070d72 0x261431587591196 0x23cc6568cde8d73 0x20bc5238901101a) (w 0x354a35cc62b0d72 0x1ae635c87078286 0x228c4508739113d 0x167c1ed86b91156)) (q (w 0x11842f485ed1a6e 0xc1c30e864d0c3e 0x322c251818102d6 0x353c08882830af2) (w 0x145c32644a3931e 0x128c2f485ed0cc2 0x44414185791916 0x1eac3d6884a8223))) (q (q (w 0x1704005800d000e 0xbb417282e90a76 0x128e30e861f0222 0x191c25183130bd1) (w 0x33e462a41118222 0x191e0fa82568947 0x1ae607a846d16b5 0x1ce607f80ef1005)) (q (w 0x1d6644181ff1129 0x213a3d6c67516f1 0x1c3878853097e 0x214a4c7c00b001a) (w 0x27de005800d000e 0x2d6e0be817b0fa1 0xc014821f04b1 0x32b627c83c69713)))) (q (q (q (w 0x228266fc133103d 0x222269bc7fd01e2 0x353e39c87fb01e2 0x354e0dc80ef1019) (w 0x260a6abc9e315e9 0x3a6acc24b12fe 0x23fc4fb4d5b8016 0x34003870893ef)) (q (w 0xe2384c90d0016 0x6e45074d5d9762 0x1f7445580ef00f6 0x1a444c14d5f8ffa) (w 0x356603d8d589ac3 0x248a60ccc190d89 0x17b26b1c8990372 0x3fc1624d65880e))) (q (q (w 0x35a60988bfc9acf 0x171a6b5c1f50491 0xab40ce43b98772 0x6526b6c53503a6) (w 0x232a082c1050212 0x1d145e14d6f8112 0x35ce04086849ae3 0x30326bac73b1a25)) (q (w 0xe0448f4c0d8842 0x35de1e383c5067e 0x12ca6bcc82d15e1 0x353c58347cb8f96) (w 0x71412d4b079112 0x35ee03d8164838b 0x7fc6ac4d7d8286 0x35fe26586da9ab3))))) (q (q (q (q (w 0x2cc26c0c6030cad 0x132c58d4d838c06 0x11e42874d85899e 0x35fe2678d7e8a1f) (w 0x36026c3cd150cad 0xb443444d898b42 0x1cc05c4d8b85aa 0x3636541858a8173)) (q (w 0x2cc26c7c4bd0a19 0x134c4124d919a2a 0x365604481649b27 0x28526cbc13f0cf5) (w 0x10442f54d9981ce 0x16f62de86c49b37 0x367613a826f1095 0x147a3e1c55d0f85))) (q (q (w 0x2b245a74d9f880a 0x368e14b8da1940a 0x12ca055c0690155 0x1a622c3c65b0b0e) (w 0x1a660b282f900e6 0x2d1a6d2c07304b5 0x272a64cc1c71932 0x7d40d782f913b6)) (q (w 0x95a6d3c25904b6 0x1a4c34c4da9835e 0x61424d46998802 0x1a4413c89471a9e) (w 0x1c1446e88e911ce 0xbdc338866d0cde 0xa5c46d81431b42 0x6bc12a4dab9112)))) (q (q (q (w 0x36ae6d588a09b5b 0x28c416082311b51 0x20926d7c31b059a 0x267c0b44db182e2) (w 0x5bc4124db385f2 0x36de13b8db58fc2 0x20946d7813113b9 0x36dc14b88a10c9e)) (q (w 0x22844448dab02d6 0x19bc1fa8d8e93bb 0xfd42698b789b1f 0x36ae337898511ba) (w 0x236a6d7caaf0c99 0x3ec33d4db78992 0x36ee1fb8af09b73 0x29126dec57518d5))) (q (q (w 0xacc091811f0046 0x1d1457a40238562 0x1a6634c86c4948b 0x36a26dfc029162d) (w 0x52c28c4dc183ea 0x371621a86109b87 0x22826e3cda31111 0x319a6e4c889052e)) (q (w 0x125c28d45778aee 0x12642054dcb97ce 0x2d3a6e6c51b0a3a 0x37464448dcf852e) (w 0x212a6e9ccb715b5 0x37561368271061a 0x326a6ebc9dd11d6 0x37426ecc1ef18d6)))))) (q (q (q (q (q (w 0x209409888e90cea 0x3746450898511ba 0x5b44508131160d 0x350c40182d7104a) (w 0x23ac186830f1096 0x23a46e88dd713ba 0x34ba583ca051112 0x261434c4dd78ce6)) (q (w 0x44447388dd0cee 0x209409888dd1b62 0x26744f046999142 0x375434c4db18d76) (w 0x1a664ee88eb160e 0x376e44489e11141 0x1a440af80731b4d 0x4c44448ddb0e0a))) (q (q (w 0x1a646a18d4f104a 0xc3c4258c8b02d6 0x23ac5838dd5061a 0x212a0afc8a113ba) (w 0x15f43264699861e 0xc3c331884b05da 0x23844d6849d061a 0x15341ae856e8afb)) (q (w 0xed419a46638a92 0x17ba4eec5eb142e 0xa1c6b24b07803e 0xb540d882c09b4f) (w 0x19c46e388a09bab 0x365a6edc8eb11ba 0x3dc6dc4d978276 0x6dc0d8828c9b73)))) (q (q (q (w 0x367a6eec1f703fa 0x1f840c38505155e 0x1cc044807b118e 0x281454a4ddf91c2) (w 0xa5c475866d1bc3 0x93c0dc8a489bc7 0x292644487031362 0x61c6cf8c2107a9)) (q (w 0x331c46387e107fe 0x1cc044807b1bbe 0x239c56482fb1492 0x2926444829711c2) (w 0x23a4524866f1bc1 0x222414b88eb1bc6 0x23ac3368da29493 0x147c224840c9b47))) (q (q (w 0x128417781230a36 0x5940738d4f02d6 0xbda6f0c8e102d2 0x37846f1c6bb133a) (w 0x371c33788e71592 0x23a46ef829711d6 0x7fc47288891b46 0x376c502886f1492)) (q (w 0x1962524c15f1142 0x7fc54a4da3897a 0x376e56488a0952b 0x6b42fd8dc50bfd) (w 0xc3434c4dc58f46 0x6b430385fa8d33 0x36826efc75d033a 0x222445082970cee))))) (q (q (q (q (w 0x29246e8811111ce 0x2146b94da191ba 0x1d7e3af8dc49ae7 0x1a0a6e2c5b50bd5) (w 0x61c5654dd19b72 0x277622189dc9bc3 0x5a26f2c4610a31 0x377a6f3c9af0d86)) (q (w 0x375416086850372 0x3dc0ff81fd03ee 0x2c8452186f701f6 0x375658986c51646) (w 0x37426f4cd430d31 0x212c0fe81f7054e 0x97c141827d0496 0x26ac46380891bd2))) (q (q (w 0x26c437882c31a9e 0x29dc38187010362 0x19cc47388e113c2 0x22245648a051baa) (w 0x23a445b88df1092 0x37ae20185ec9bab 0x37a66f482830d31 0x37426eacdd510dd)) (q (w 0x2c846f381fd03ee 0x26bc42488df116e 0x239a4d7c8c70112 0x2b244d786731bd2) (w 0x200c4d582d505a2 0x375447088e905ae 0x21bc44488a11b92 0x57e6d08a4902be)))) (q (q (q (w 0x146a4d7c9ad0a35 0x15f625081850afa 0x15f44018bfd1049 0x22244f087050d22) (w 0x57c6e386691592 0x57e6d08a491142 0x120e354873f0905 0xe2419d83e10785)) (q (w 0x1f821c4c7231636 0x9d46ec457d80f6 0x1c8e67e82568d53 0x95a39fc5250bfd) (w 0x70c524c989043e 0x2fee12f8bfa9593 0x16ca67ec62102bd 0x157c4ba47838f06))) (q (q (w 0x2c4c548858e9b43 0x1dcc3314dc78a4a 0x37460f785e89b93 0x2b24c1c0891305) (w 0x15ec19a40ad806e 0x2a361c08a8c9bab 0x16326ecc0610721 0x103c4d640b98172)) (q (w 0x37360c18dcc9bcf 0x2fbe0ff8bef130d 0xabc0d180230595 0x124115806e9bd3) (w 0x196c07480ed074a 0x273c57b815305f2 0x1d5420086b70d26 0x1a62037c1310eb6))))))) (q (q (q (q (q (q (w 0x1a62115c15f05c2 0x8ae115831b0502 0x292a1d2c603106d 0x12f447c46b78842) (w 0x15d46b247559262 0x1a0435781448eb7 0x59c4bf824e828b 0x257c50d850a8d5f)) (q (w 0x25fe04a825a92bf 0x292e3d58579112d 0x37b618e832108b5 0x6bc122825b0071) (w 0x1f8a122c25f00e6 0xcdc1e94def80f6 0x37ce1098cdc9be3 0x29826fac0931515))) (q (q (w 0x8d464f4df7867e 0x10845e14df98476 0x27fc35d89e31bf7 0x37fe04a825c9bfb) (w 0x1fb2700c07b1429 0x380e63087df07ca 0x28543958451078d 0x31521e3c97d12c2)) (q (w 0x4cc5684e0597ae 0xfd4235892c95a3 0x1e3a703c50d0a16 0x11ac47c4e09810a) (w 0x383633789049c17 0x101c2bc82850bd9 0x384642681449c1f 0x59a709c7511191)))) (q (q (q (w 0x385e0788e158112 0x2c6a6a5c00b1a95 0x113c2584e199a66 0x2c0a34e1b8e96) (w 0x1ec3f64e1d801a 0xc2c18489f69c3f 0x271e0dc89c69c43 0x10c41cb808519b1)) (q (w 0x12c42598b83084e 0x2b6c4f1835f0802 0x12fc5898b790d8a 0x388e4128cd98266) (w 0x245c42f8cd91069 0x386c5bb4e259186 0x2b4270dcadb12fa 0xf944b04ad1897e))) (q (q (w 0x38a65af8b1a9c4f 0x38ae3f884bd0fc5 0x23da716c40102c9 0xc02717c8330266) (w 0x2e0a718c8571a96 0x133458d4a45948a 0x10045c144d189a2 0x38d60a18b769c67)) (q (w 0x30d271bc13116ed 0x30324ccc1b91332 0x386a71cc9e1144a 0x16f270dc143097e) (w 0x14c431c4e3b9882 0x3fc4454e3d8a6a 0x4f43864e3f91b6 0x390e3488b829c83))))) (q (q (q (q (w 0x2de44f183970965 0x236a722c4bb1626 0x22dc46f88491c46 0x346e0018d1a9c47) (w 0x356a723c20f0b2d 0x226a6adc007001a 0x50c4414e498ea2 0x297652e89289c97)) (q (w 0x93a4e2c9c5049d 0x1d6a726c18d0316 0x10845704285850a 0x110c22481208eb7) (w 0x234c2d088d495c3 0x1c006870e9c9f 0x343854e518016 0x17fa729c00b000e))) (q (q (w 0x269272ac2970842 0x395e42d89131182 0x39662f4823b18b1 0x396e49584bd11e9) (w 0x1c3272ec29714ed 0x106422c4e5f8836 0x289417d441988ae 0x168459d4a258bfe)) (q (w 0x398e11d85e89cc3 0x39960a083850969 0x8be0f5822f1a95 0x3102733c171103d) (w 0x30cc7018165078e 0x1b14200816b0302 0x39a60dc8ce0878f 0x247a735c4b715e9)))) (q (q (q (w 0x5925f4c8d317d2 0x38cc3a64e6d8262 0x249c08889289c67 0x4cc56a4e6f9256) (w 0x35f43f54e718702 0x35f43ef4e73915a 0x2240b88d549ceb 0x39de45188c9104e)) (q (w 0x22ac4578d2f1161 0xc3c1868d289cf3 0x5c40bb87d29cf7 0xc3c1868d0e9cfb) (w 0x20d45b788f89cff 0x39da5b7c8b11252 0x19c44974e779706 0x261c4694e818cee))) (q (q (w 0x7fc4934e83913e 0x69c1444e85915e 0x6045ee42898346 0x3a26044889e9d0f) (w 0x22ba52bc1ff14ad 0x4c45ab4c0b9816 0x3a363618d549d17 0x207a747c17115ed)) (q (w 0x341a73bcd551cee 0x36ac3f04e918a76 0x36ae473882511d6 0x16f2749c16f1051) (w 0x14945124e958262 0x39ce73988f4944b 0x314a74bce010fc1 0x386c4794c53801a)))))) (q (q (q (q (q (w 0x1fca70dc8ab105e 0x297a74cc17502e2 0x24547294e9b8b6a 0x231c6ed8d949ca7) (w 0x200423d88d69b2b 0x23e40a188b09d3b 0x314e4788c529d3f 0x46620086a70231)) (q (w 0x1f4a6adc7e71ab5 0x5fe5ad87f302fe 0x11ee40a847b1261 0x2b4a4afc4fb12bd) (w 0x23625adc8011882 0x59a750c82309a6 0x134c4194ea380f6 0xa1c7294ea5925e))) (q (q (w 0x3c47514ea784f6 0x2b4c03d87d09d47 0x35ec3f04ea982ca 0x3aae1ba85ea9af7) (w 0x20544758b6d106d 0x3a741f289449d5b 0x251627d850b0a1a 0x26526e9ca1b1ba5)) (q (w 0x393c46c4e9d85c2 0x219456c8d0e9d5f 0x23a468a86589d63 0x1d146534eb391d6) (w 0x9f47014eb582ca 0x26e44c04eb784f6 0x18e24c0c7c7142a 0x1f1c4a68b190b96)))) (q (q (q (w 0x5d461c88d88b97 0xf6c4c04eb981e2 0x3aee0ba898192c2 0x341a75ec33f10e9) (w 0xc3c5318ebf8b6a 0x251a761c6251d83 0x227c4648bcb1376 0x3c423681751872)) (q (w 0x3b165348d109377 0x26ec078846d1d75 0x11b47098eb89377 0x260407881751872) (w 0xc1c078846d02ea 0x50c47d49bb9376 0x1f8c0a187dc9c27 0x3ae60b3816300f6))) (q (q (w 0x232275dc3e51d49 0x238a73ac89f1cea 0x23a465b88e71b22 0x3b1e56c892e9b23) (w 0x3b261d28955105d 0x3b2e45981ff1255 0x3b36313862111d1 0x3b3e7298e270e6d)) (q (w 0x25943f68c7512a9 0x1a5451949658fde 0x22461f8e889467 0x3b460b38163187f) (w 0x231a769c55f1465 0x228a76ac8e71c4e 0x189c7114c6998d2 0x1c124ddc9bb02ea))))) (q (q (q (q (w 0x15d462c4ce399c6 0x3b660d082831daf 0x25f43ab85cb0a0d 0x20cc6718a208b97) (w 0x24bc45789271886 0x3b6e6ed8d7a99c7 0x228a73bcc331ced 0x2dba76ec81f0266)) (q (w 0x157c5354b119622 0x3b7e01881cc94d7 0x39b2770ce7d12bd 0x22c43f7883500f6) (w 0x1b0c73e8edb08d6 0x1b0e31086271dc2 0x32dc56d84d30fe5 0x39b627d88151d32))) (q (q (w 0x34440448e3b1d11 0x86402f86e50496 0x9ec11b86c503ea 0x604743831b04be) (w 0x1b0c3138a811cda 0x18944dd823f0c42 0x1fb42d08c9c80bf 0x30ba10cc7f10fd6)) (q (w 0x247a688c9271a56 0x362649089251b12 0xe6c2d4841b10c1 0x2fb42fd86390552) (w 0x180c56c8dc71952 0x32dc40981ff0a4a 0x2054407880d1962 0x1e9c3fa87ff0ffa)))) (q (q (q (w 0x2c4c5218a910d2a 0x22cc7658e949b8f 0x2b6c6718ec909a6 0x20ca671c6950f4e) (w 0x1e9c67181711d92 0x134c4754ce38d2a 0x338c23588251d66 0x371c58886c31d0e)) (q (w 0x189c31086950f6e 0x13ec15b862500be 0x134c5e8405f9376 0xb9440a88130fe6) (w 0x17e4dd805f05c6 0x1fd44048cd91009 0x26ec3f98e990ffe 0x2c461408e508d87))) (q (q (w 0x6041154cd9861a 0x2bdc4a3882699c7 0x188471288f89b8f 0x1ec0c087ee9c4b) (w 0xc341408ece9c77 0x258418d8e031d6e 0x1a446ca846b078e 0x24d438643c792fa)) (q (w 0x2042af843d126e 0x355470d895507de 0xe7c07e80f912f6 0x2b6c4b08e3d1302) (w 0x1a4434a87a708d6 0x36563e3876512fa 0x2b6a671cce31db5 0x338c2358d9518d2)))))))))) (q (q (q (q (q (q (w 0x13ec4be8691078e 0x17c11f8ec30c4e 0x189471286c305c6 0xde40ff8a50878f) (w 0x1ec1ea87eb0fd2 0x38a2528cd5500e6 0x1f74266807b07e2 0x2944420889d103e)) (q (w 0xfc61cf83db1cee 0x2dfc187830d131d 0x38f425b89b707e2 0x338c2358adb12c2) (w 0x1e9c3488a910c4e 0xf1c34a897d1626 0x17c27d8e250c4a 0xc3c66c43c78d86))) (q (q (w 0x5c473e831b105a 0xb8c02f83c702d6 0x3a9456d405f8d86 0x5c43108834878f) (w 0x32d465843f19c4a 0xadc3f984d315b6 0x26ec40a862b09f6 0x2c32266ce9907e2)) (q (w 0x11ac71146c38302 0x262c125495f92be 0x189c4af83f09317 0x257e4168e5087e3) (w 0x25844b283f51d49 0x259634a87a715b6 0x13ec4b2846b1b55 0x39f41f8498f8c56)))) (q (q (q (w 0xc0c1828b109377 0x5c4528c82d0636 0xb8c1f8816b1376 0x17a1f8c05f099a) (w 0x33a202fc3f1060e 0x2b6c4b08ce709a6 0x1f4c1fa883287e3 0x26ee55288f6899b)) (q (w 0x2c463f9846d1049 0x209c4188a8d1045 0x336613e8e62951b 0x347a022c1f10089) (w 0x8f41dc4ce3847a 0xee60c58d6c847b 0x3a9a66bc2b719ad 0x24346864ce78502))) (q (q (w 0x30d627a8c3499d3 0x3a3a637c4f118dd 0x13cc73244ed89da 0x2e6e1988b9a9a1b) (w 0x7a2152c0290549 0x13ac28741e985d6 0x29963388a648a1f 0x363a64ec6731939)) (q (w 0x68c0114d1f89ce 0x29ae3398a6a8047 0x2f12508ccf91421 0x13dc5744bc5831a) (w 0x35b61588de895d3 0x37722bbc32b0aed 0x13d470b4d8f831e 0x365645c8e1089eb))))) (q (q (q (q (w 0x1e0a6d5c16f1ce1 0x60452847838a66 0x35de2778d7694a3 0xa3235cc4e90d71) (w 0x139c568428d831e 0x2b4627c8c3889cf 0x2eaa274c4e91c0d 0x13dc5af4bab89f2)) (q (w 0x4660b9811889ef 0x34c220cc4ef0831 0xcb46604b5f82f2 0x143e33a850e9873) (w 0x329a660c6711b45 0x13cc6be44f189e2 0x13be277879a994f 0x27723cdc66f12b9))) (q (q (w 0x5c4273495d99f2 0xe26275838889cf 0x3c38885f11345 0xebc2f744eb8e1e) (w 0x168453245f1876a 0x394c4328d2712be 0x2a744aa49a38e26 0x24824eec8d511a2)) (q (w 0x22da688c92d1a22 0x23da698c31d160a 0x8cc6a54d7d993a 0x13341fa8d028467) (w 0x25ee56d896112f6 0x23da65cc2811971 0x23cc3f188f914d6 0x340e2d0890294d7)))) (q (q (q (w 0x18e46d1c56b0cad 0xb644a689cf09aa 0x2b643e38b1317a2 0x15042fc4ddd8c06) (w 0x1e4c4a68b050c72 0x10843db87bd0e66 0x380e2d2819c9bd3 0x21404084251781)) (q (w 0x15a40b3845708b2 0x2cc431c80f109ea 0x241c45d8cb5100e 0x100434a87a710a2) (w 0x13d63e389b90d8a 0x3274232846f0e2d 0x1ec48084f71662 0x1f9449988290c4a))) (q (q (w 0x1e1c20084f50302 0x5ac11f86950d8a 0x180c47e88511176 0x218227ac05f120e) (w 0x169c2d4841b0522 0x14946548bed0bf6 0x1e5c3358a830c06 0xa0c4fb441b8f8e)) (q (w 0x2294182830318b2 0x214445d89030836 0x1e9c30186390aba 0x106e02f89090d2a) (w 0x17ec1048543049d 0x1bac16e82bb0336 0x1a0400086f90daa 0x3c4414812f0cfe)))))) (w 0x28540b280f901fa 0x26c442888bb02d6 0x1e5c36284010cd6 0x15dc1dd0f8e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,130868802688602808906743815),(15,70427603630808318149271692),(17,6678473543791827665040),(22,96768768532615),(26,16617053857904990317674203731435069449),(28,11677712430),(31,954875282531164297),(34,128103306305670),(42,126033247002113479417102347),(44,6494024117452704669832),(46,792729752087707787),(47,824229107063308335),(49,9298276032309361516649),(50,129207784136843),(52,16616688715103144019930474951534026758),(55,3936255772883612713417317975465829871642681360),(69,1582191371073917348503010435743750),(84,1288077325875019790),(85,203543699298603833271004418297796624095009789440016390),(86,673463562581079987266189926414),(90,53199082463660704275710088),(92,109415461452963107158966287),(102,127242468005662085500534803),(103,65289816507438526505361544),(105,10403111050),(107,14832787611),(128,1612398074985767010),(130,968367938397724810),(134,117659959230615),(135,13577312604388663763017),(136,16980582641),(140,1072084487061781021328693927950),(147,75264044999739154682732704),(162,1825580289944514897476308764278790),(164,1523867),(165,1026944424327389391),(175,117660227911766),(176,12654889790523656290318),(191,83572548182049),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(206,14905419600110310195234),(207,95117554827398),(214,194620672491619),(217,2089335797133173826439968242941962),(223,10846928735012546469894),(224,10847144907794660253702),(226,792729753027199111),(230,1035923583082487942),(231,1035927981128999046),(244,123709555024025),(249,569517102945257209550647640198),(258,10994520702001000833034),(259,10994736874783114616842),(260,10994736881380184383498),(266,1062978716488294539),(268,61149599567608196705190767746540240912),(269,1053944579064430763),(270,1053937981860438154),(271,1053944578930204810),(277,9335016373882610393174),(278,15680218877804174196748),(279,1049464069583937707),(281,1067478468093370536),(283,9298240006267967250602),(286,138554573168781),(290,51680335159311),(322,1085494517682217105),(324,1080963428250927248),(326,2028404386284037923462673126735878),(330,121510263619771),(334,11289668611578937106450),(336,102266796671155),(337,100067639189650),(338,837770698042761351),(349,1373236490812111564244342205494982836488642644335273566222),(403,14794739153262386675778),(419,12027664488512367419398),(420,12027736546106405347334),(433,132506990485703),(442,1085482423054246040),(451,12175328513094859710474),(452,4549806655356813774617112663118893514687528970),(462,1026942225639629000),(466,138546586230812),(473,2028466291749516073564784185065478),(476,1819518574713471015),(483,623994320071879475660174589984),(504,623984044792780619264933167136),(509,1026937277300465809),(511,9298244509316563935374),(512,3547423),(517,1026944424327389329),(518,1085492869623087313),(522,1080981022584717456),(524,465523393786755840861655188370248951742470),(525,2810221966101032890097030921339415500751036463),(532,12470404365078758055954),(546,139104060383445),(547,2007261),(573,9298275989428407902297),(577,2434136767347830231678982132613144),(579,316950432973853928304224698400),(580,68916704763853643288092819),(584,1121521666105114777),(585,1040432131049119914),(589,136901010129049),(593,8892141388229699272872),(594,579425459516229991292528443406),(614,1080943081916342300),(616,123314123386407213708361757),(620,2515266406971510306941989988876316),(624,16913268957),(625,106389641527148872540094481),(627,4722803382067185033238),(628,7140022271285145518106149774426129),(629,5111781282510812195248672883851352),(630,1288082823701569558),(631,3615971714397513334806),(632,12765628834750780792858),(634,41210611582218328399811147442122580015),(635,1012721393541574235948188934158),(642,1058459725644046478),(647,12987052816778052313120),(659,1917155),(660,15705358563),(661,1859799),(662,130307833077937),(680,8597119600884155211944),(681,1049465718582927530),(682,128106460790951),(691,13208413748962376736809),(693,2535600816102142132265419658395682),(694,13282160193960348811304),(695,13282196226605859799080),(699,9187564041576979701936),(702,963849490866233359),(703,1117024664621465768),(704,1080992019110232232),(705,1117020816129196200),(707,63145347830456800377844449370605707290),(721,153825742750172195952898288667683769876514),(725,9298244509318241714379),(728,4103505916690493054526937070523963172245274690),(729,13429788193594314162220),(734,576512433309696026),(737,1080994218401956012),(738,1135037413930541228),(739,1135039063399170220),(741,2596457950851521356261696612302936),(760,1085495068377850032),(774,2535600817311215543840439949131810),(775,7969822201690503454870),(776,13724936103172250435636),(778,72846340947973834312122568),(779,227808473500905415388657041433),(780,1139547061006074068),(781,16913440980),(793,124525262923408076350095440),(799,1085492868750647503),(801,2974031),(803,96768768655403),(804,104575551798932480008347677),(815,1058448728716075162),(817,891425031574052344718489354278),(821,28455207006),(828,14905550244087023403104),(829,14351864145614343323654),(830,8486466158039661658246),(831,14499438098204019736582),(833,14315123789751604543522),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,229255959691314),(838,529900599740840194487447896078),(839,1616823056242884630),(840,3514655),(841,3547451),(842,27717009502),(843,14499591230488700059682),(844,139102583586902),(845,14794739135668052885538),(846,14056995511447220715576),(847,138553498501153),(849,3481873),(850,3514641),(851,3547409),(852,9335137971074227364009),(854,3449113),(855,28411490944058791521599502),(857,3416349),(858,3514653),(859,13651153631025050607666),(860,240188176272914188368324329497),(864,9335137998013806002377),(865,101166412406929),(866,28992077918),(867,3187015),(868,3186987),(869,14647165200672710262850),(870,1058448728581857446),(873,3318087),(876,2711851),(877,14942313105852063088706),(880,1364642366287429646),(882,3547439),(884,3186995),(887,1116992771535577142),(888,3449143),(891,3547447),(893,3350841),(894,3121467),(895,2744635),(899,483355),(900,1035926881885814886),(901,1080944184179867760),(902,2028448957264014187361744988487686),(903,80273610948636),(904,1116972981198831736),(905,1053941280395296874),(906,1288077325875019802),(908,3394610777814538125334),(910,391845605993062425),(912,262473514573395310948597170186),(913,614091105974070521880817033386),(914,12802463769505168965646),(915,2810191),(916,8634116676221453066444),(917,3514703),(919,3187027),(921,3383639),(923,927840490828922958),(924,117657945169943),(925,3514711),(927,1666390692912054322),(929,111834825837855779171614802),(930,2842911),(933,3514715),(935,111838108835818465202454612),(936,563003285842886688),(938,1135043453593067613),(939,3514721),(940,8633913996085943459883),(941,563003285842878538),(943,1010270902270517678032560750642),(944,3383655),(945,2941243),(946,3449191),(947,265742617134972950),(954,3383659),(955,2973999),(956,32342381650910976496230442),(961,307042983687456028022492430370),(962,576509136654090295),(964,1661898639633449068),(966,3481969),(967,14942272563556993163270),(969,3383667),(970,35062464555869065940647974),(971,3449203),(973,4612194984015461744688),(975,102816485294234),(978,563003285842821152),(981,819754099772031030),(982,4464548966684787605536),(985,122408203798455938494070850),(986,114363102478407),(988,576529479028686940),(989,38688983926947801589170246),(992,508960090381549647),(993,132502963200105),(994,25569525854),(995,28186771550),(996,100949254004974105169363023),(997,28413151371721600143802394),(998,9335174022963675136160),(999,5111781311226121239412233716981960),(1003,5111781311226121239412233716990152),(1019,810742502202212376),(1036,1414180314733232157),(1037,792729753027223687),(1052,6715006688437075263513),(1053,1053965465020031072),(1055,1085496714558021774),(1057,837768498281513018),(1059,15033171995),(1061,963869287847886934),(1063,80273610948698),(1065,1008886590141939808),(1067,1026919683100868776),(1068,932356186829086859),(1070,1085489020191482032),(1074,1135006073687965820),(1075,783709904019308590),(1076,8486322025257252274310),(1078,262466865186225991416331493382),(1080,896312544523829383),(1081,8633913992245169733770),(1082,3247018808625516978190),(1083,75264524660127665212891353),(1177,8264925050529462878257),(1178,196819561537603),(1179,196819561537571),(1180,125359158403281),(1181,1053956125748215946),(1182,1360113478899417105),(1183,2941231),(1184,9150621011627119288416),(1185,9150621011629736509529),(1186,58491062446391488167112047417361137696),(1187,1288079525166710806),(1188,783720353071489158),(1189,10551947485560669921312),(1190,3449209),(1191,3088753),(1192,1008908577555570715),(1193,12987084341976047943712),(1194,13872496542763753201752),(1195,126456320278555),(1196,8633918497494601515146),(1197,4722911482202540408888),(1198,1085489020795486384),(1199,98967590600732),(1200,4722803383716452892704),(1201,36574286196931022469922886),(1202,41875712499087293015584241759552208928),(1203,3481959),(1204,4722848424660931493926),(1205,1035907085977903119),(1206,1139547061341618381),(1207,15200693644017212915768),(1208,1026940026280878283),(1209,24764219486),(1210,4722875446808451612720),(1211,1058448728514674830),(1212,11142297321521979711530),(1213,72540862415685063759560736),(1214,28723642462),(1215,932341891634348167),(1216,512545865469466838990804221974),(1217,10551947481162623344672),(1218,1835103),(1219,11142315338119512449038),(1220,96768768655499),(1221,28411527860067136100843534),(1222,1139543212648366288),(1223,41875550215046827313234799361201520672),(1224,1085491219751624864),(1225,3481935),(1226,132503500562592),(1227,1085491219751575712),(1228,2089320948200596116642836349575182),(1229,2842939),(1230,3416379),(1231,2580767),(1232,3121499),(1233,7707939646129690899962174459150433),(1234,2028448957264014187371642338213922),(1235,9335079445721628926112),(1236,1040449725382910154),(1237,1139536065151492249),(1238,1139536065151606984),(1239,9335079445721628868768),(1240,3481903),(1241,1396217593001721878),(1242,1292563883072208918),(1243,16980418780),(1244,3449175),(1245,14020606428656486285402),(1246,28413003779752411122581526),(1247,1292563883072307222),(1248,626472621581244267756764168352),(1249,8634053621978312048841),(1250,4722789847075960176654),(1251,38689426680315922522431502),(1252,1544761063621574670),(1253,1396148323769171990),(1254,9150593984536427307062),(1255,3416445),(1256,963867632808181806),(1257,68008792688825782694953014),(1258,1135006074023149614),(1259,14315123807345938333762),(1260,1062978718233223343),(1261,2580791),(1262,931007080724714784914846449742),(1263,2176963526167573512214),(1264,172627285434394),(1265,3416411),(1266,2842967),(1267,968388282987126926),(1268,9298172437973059895374),(1269,9335137992517120303182),(1270,2744607),(1271,2951834874649145196561),(1272,138555109933185),(1273,136355549806721),(1274,1117015865105063990),(1275,1008905284121591904),(1276,1135039057694302232),(1277,14832279698),(1278,7674777888649368436870),(1279,10551947485560401297437),(1280,27506309415048039130251290),(1281,8154433759264942268552),(1282,1753183),(1283,103371643502711450154688534),(1284,16643981407),(1285,13208413754460270542886),(1286,1117019166458519654),(1287,28411527860064937077555214),(1288,9150670557827942449320),(1289,100617059377294),(1290,576512431497592846),(1291,132505715417264),(1292,8634044614779057307849),(1293,16913268829),(1294,1135039063399211180),(1295,37783396483988588098945098),(1296,1414189110826229786),(1297,972895730300797011),(1298,32342566073298122984210458),(1299,1053956125546889354),(1300,76171219020309195453202601),(1301,968388282986643591),(1302,208915598876764),(1303,1035927975893524519),(1304,138550948864172),(1305,4722911475605470642232),(1306,113812742193233),(1307,1135037413930401964),(1308,1697927436652413036),(1309,123709555318944),(1310,2028404384168011861222355525255174),(1311,2170465435547780508135207559380998),(1312,8892375592454631850127),(1313,3416435),(1314,32342160285471891928621070),(1315,8053899350),(1316,8633913992795529773222),(1317,75264229273503114548084790),(1318,172627285434410),(1319,265742617403506710),(1320,842274295656882204),(1321,1058470171071824010),(1322,930969599633468175430514532391),(1323,3947868971642804027406),(1324,1396148323836420118),(1325,16912957609),(1326,9150639005139001606187),(1327,132506990731433),(1328,13208332681418425950255),(1329,1884387),(1330,14020088509751603503133),(1331,1711498159119638644),(1332,129207784038539),(1333,911198831170329051800814698543),(1334,113643749955255696299327544),(1335,1139543212648317098),(1336,1058448728581857422),(1337,1008908577555275827),(1338,111225898279992692725645329),(1339,2176968032516785356826),(1340,1139543212648267957),(1341,16710811702),(1342,1666385743700254775),(1343,2040035),(1344,1859767),(1345,3481963),(1346,199565320208410),(1347,139104060407989),(1348,11745468558),(1349,96218677321870),(1350,109416420679151337207095324),(1351,3984978645767281827866),(1352,3416427),(1353,626472622171585122908373622984),(1354,4722848419710780194863),(1355,1085497268072218825),(1356,1044962122311188519),(1357,132506722107441),(1358,1135020363916157006),(1359,1085491220020134095),(1360,1666400588180938805),(1361,113643491664804369251631160),(1362,1711436585461702748),(1363,1026942225639637192),(1364,74962293209726508034818248),(1365,1026944424662982860),(1366,1085497267669557424),(1367,1121521666642092236),(1368,8412710712440176369806),(1369,113643749973274491781316633),(1370,6288294749438710112992674367979542),(1371,101716369547318),(1372,1914089222441615402),(1373,138554573168849),(1374,1085491219147604166),(1375,12349341745),(1376,12148146336),(1377,9150598488137598763160),(1378,12349448352),(1379,123709823721632),(1380,70729023460506727251017897),(1381,1013430876330262673),(1382,819734300642893839),(1383,819750799357165583),(1384,576504186167099414),(1385,1288077324331466777),(1386,4169319985712998858769),(1387,123709823754385),(1388,563016480183746616),(1389,4722803383716721393696),(1390,4722789871818260496410),(1391,1139543211440201929),(1392,8154420235271450837128),(1393,2028466290842674116885172300431366),(1394,157783878352922),(1395,96768365953177),(1396,3209985700644520198158),(1397,132506990739625),(1398,13356005721448725102666),(1399,1121528813870252208),(1400,1026944424662892697),(1401,92919471218833),(1402,12765628834750780792861),(1403,10551960980964577091606),(1404,100059182276633),(1405,83572547657752),(1406,12765709902292852490266),(1407,35062464754051641753878602),(1408,900821639964467334),(1409,262466865186225991416331452422),(1410,1540281106246066246),(1411,596758433233548811791408177292),(1412,932341891634348177),(1413,3357703786013250494478),(1414,101166412464273),(1415,1035925232752582790),(1416,963853889651286044),(1417,27918336094),(1418,38690238350587407785787421),(1419,1049465169229701254),(1420,4722929496601989464156),(1421,15052993570294320398402),(1422,96768365953161),(1423,1855553423610380396),(1424,4722789853673566847002),(1425,4722789852024635015190),(1426,114363102478471),(1427,10737885233),(1428,76473708734157127096631496),(1429,1950088878576943126),(1430,8486466158589753508040),(1431,1121520017039089872),(1432,4464634545523806421080),(1433,1053956675907190982),(1434,130307229155533),(1435,13208413754460270772294),(1436,15532703509397612847192),(1437,37783212016548400826384464),(1438,936862535235461255),(1439,581901340111485295569820836040),(1440,1558296054712582203),(1441,123709354016928),(1442,7302553858654636807934968194465862),(1443,1040428282691272873),(1444,132506990485680),(1445,102816552386614),(1446,1062978719843991756),(1447,576512433309761562),(1448,9298244509318241714380),(1449,936862535503929483),(1450,1121528814205984976),(1451,1288072926284955665),(1452,9298240006267967611082),(1453,86445796998757453740490784),(1454,9335151511563212128460),(1455,386577386038278509654456906192164514570246),(1456,316950432973840415854866948125),(1457,16617114724944771795730637837180223498),(1458,12765709907790410670109),(1459,1053937981860438159),(1460,810743601982406702),(1461,1062978719844114637),(1462,1288079527045734425),(1463,11585672299652529979439),(1464,28411823044005510519136270),(1465,4722789869065521545241),(1466,1085491220020060320),(1467,576512431497625622),(1468,4722803383716721328160),(1469,2951834874648943869969),(1470,264950301641537240492568870991),(1471,11342651537),(1472,1085496718383251629),(1473,1288079523354746894),(1474,316950433268988321035092189213),(1475,37783396384898396213952537),(1476,70729023428980979902242951),(1477,38690238436166247341867100),(1478,968388282986668167),(1479,38689094629935189986861085),(1480,579425459516329135913662243016),(1481,7708172398800220013483082117505053),(1482,14020102025497214083123),(1483,1085496717980852429),(1484,1896072624640639014),(1485,8892389116998885998797),(1486,842269349062525062),(1487,1630433364417462314),(1488,9335169526511208620205),(1489,2028466291749552967052931537059858),(1490,6937391252185562137352696987500616),(1491,4464503924086947323918),(1492,9335137998015013961932),(1493,576504185160417297),(1494,123709823385681),(1495,1288077323928805393),(1496,11677720622),(1497,269902967976462551764787347462),(1498,2535581007851665260734022372622370),(1499,8855265913380808163472),(1500,4612194984016132948048),(1501,8265082710607321956496),(1502,98416425255046),(1503,4722789869065521537038),(1504,2068998919981883390543564107759622),(1505,1558314196654506013),(1506,247605539200129040543652315146),(1507,842273197621723275),(1508,4722848418613416312911),(1509,1540281106246066198),(1510,132506722107537),(1511,1139547061006074073),(1512,68727597678684),(1513,12322934001327489499150),(1514,14020088512500718198876),(1515,1026919682966675598),(1516,222108463186019),(1517,8892393618398818992328),(1518,132503500488849),(1519,1396148323836420134),(1520,12215279762),(1521,842273197286178962),(1522,1139543212648243401),(1523,8892357587952868163744),(1524,846821717518077637547577245783),(1525,8892357587952868188320),(1526,576524530555273298),(1527,3947868970543292301326),(1528,1612416766616059942),(1529,8634085135073625366571),(1530,76473450479742294387597524),(1531,8670987639222433071242),(1532,32644945066125572801159182),(1533,132506721067057),(1534,10551960978765352484889),(1535,114363101438023),(1536,3394610784962370650134),(1537,8486479672687237652682),(1538,1612398074918617126),(1539,1053942375476846643),(1540,12765570287955625001019),(1541,8855274904080005603375),(1542,13651113082135461191735),(1543,112443752373287389384835154),(1544,247614002861602096447494873094),(1545,126451018653786),(1546,4381532852686396742554808529059983),(1547,1062978720112394410),(1548,4722789847626051567654),(1549,1540279456911474743),(1550,1135039063265132714),(1551,8486511180284925698087),(1552,68917073730262514229903520),(1553,76473745596118427319787680),(1554,76473081513331774044364999),(1555,626468390451578603943990255820),(1556,1049465171377447046),(1557,14020102025498824941675),(1558,1035947225669755014),(1559,1666395640982986802),(1560,129207784546474),(1561,113259361722383),(1562,12322888959833724805134),(1563,111225898279992691517685777),(1564,1085491218744606873),(1565,1008919573410086987),(1566,15033810990),(1567,927843780974043151),(1568,113262180548635),(1569,131953878499355),(1570,871548477895258300936769241117),(1571,1085496717980573866),(1572,13577366650333306880080),(1573,12987016787981905813536),(1574,102262634922038),(1575,163425616307353245215308726278),(1576,1026919682966675591),(1577,98967590600794),(1578,8412526042313250930856),(1579,819708464736944157),(1580,9298244509318241452204),(1581,316950433453455761772187705373),(1582,101716571013289),(1583,833262149740863630),(1584,1080977166776803345),(1585,138544975421531),(1586,9150670557278186635437),(1587,8892375604000980631728),(1588,123157785321530),(1589,1139543212648366256),(1590,1035929631335964806),(1591,12322906976431257542726),(1592,8744783635362990448843),(1593,16912228445),(1594,1134986279055695888),(1595,6899902037667010003090),(1596,1135030815652741280),(1597,7600878270131204579382),(1598,1035927977034801206),(1599,1026923531257372819),(1600,8670987641421523443850),(1601,1058470170803527855),(1602,8412557572458511982762),(1603,16913244361),(1604,138553566240928),(1605,136901010202784),(1606,819723857899733021),(1607,123705796304985),(1608,623994626140594960057253593254),(1609,1085496717980590253),(1610,1711436585663078508),(1611,1711436585998442525),(1612,70730683680984159992774825),(1613,1053944579802652841),(1614,13577348635934797389872),(1615,1121528814205984944),(1616,96768768688143),(1617,8892357587952868196564),(1618,140212952286151590811827214222322659819554),(1619,10551947470166701637649),(1621,1013423729169260689),(1622,1504246261309030414),(1623,9150422813659485626426),(1624,83568655515672),(1625,104575551798932480343891997),(1627,1117015867252736089),(1628,100616656650385),(1629,100617059377312),(1630,9298212923638247186507),(1631,7896134288640320413774),(1632,1711436585662947419),(1633,123709823844433),(1634,941344690761965702),(1635,1085491219280551951),(1636,128104850071694),(1637,76171514199766510232502441),(1638,1085467577835462710),(1639,8855364996965891448886),(1640,112163810541709),(1641,8412728725739174199456),(1642,927841582420713487),(1643,83568722632727),(1644,16175136941),(1645,778327),(1646,9298280541963685331113),(1647,102260688764955),(1648,1612347497450889254),(1649,15905955978),(1650,9335079418780842295464),(1651,98967925956720),(1652,1035926882221416550),(1653,8744810635517526139046),(1654,8375655076012326510764),(1655,76171218993309590606217417),(1656,5111781311226231937892171847663784),(1657,96768767614991),(1658,15772459214),(1659,833266548055834670),(1660,16175112368),(1661,9298194954321929101383),(1662,136903560478806),(1663,579425459516324627911827079302),(1664,69521130766643865874161798),(1665,8634085101539662078048),(1666,208922041360505),(1667,8707921672960638042284),(1668,8892357587952330866781),(1669,9298240006267967209642),(1670,1558304301049856011),(1671,1116991675178483832),(1672,916151800548483178192161341490),(1673,12618581870388051640342),(1674,1135024761962668118),(1675,13355924648408021327914),(1676,100953017158786137765634127),(1677,1269895),(1678,1058442681200779430),(1679,106390084321065885076029457),(1680,1026923531190263976),(1681,72846488553454369823391887),(1682,1666395640378908759),(1683,9298276004824792498293),(1684,124806650757288),(1685,1135039055613829232),(1686,136347831435357),(1687,113643749955257346237980728),(1688,1540348726412509251),(1689,15089733908563463725062),(1690,12618117932005862875158),(1691,963872585039691799),(1692,1085497267669557417),(1693,127005338452137),(1694,71032730772026571004960902),(1695,1058472918575866025),(1696,123707407597721),(1697,123706870669465),(1698,9187523507530797351073),(1699,7711666852854114631814),(1700,10201325592),(1701,1026919682631098536),(1702,1085463728873611399),(1703,117659959230487),(1704,8486430115490425069607),(1705,8486186851289478258711),(1706,1288081174434152462),(1707,15385066493217537122333),(1708,32342123247851515010088977),(1709,810742502202146832),(1710,1425454),(1711,38219077783379907297194162266996858912),(1712,1932094271880691726),(1713,9150620988537844391975),(1714,1085495067438088337),(1715,1396163716999208998),(1716,10551960980966120595481),(1717,1360181098931675174),(1718,6752323570481449058448),(1719,1008919572671488015),(1720,1292601818639646749),(1721,14942159963120948363279),(1722,15828315339213513621526),(1723,827014676888993628745944915982),(1724,1013429226861436956),(1725,708166385315672578778623901722),(1726,111230030386696200110424112),(1727,122408351372412926619615298),(1728,1711438235534565484),(1729,4612231016111619686488),(1730,123315045737123898500644930),(1731,940910600079307723588930207830),(1732,940910601039015854707158491238),(1733,123617129618052973334986786),(1734,1914089222441812010),(1735,247607957310063223079140941863),(1736,5111781310923742183526688642285654),(1737,963839046244343894),(1738,27202970889757340920266758),(1739,14351864159359312551942),(1740,680113918785617934),(1741,1085497267669303441),(1742,8892294512816187367510),(1743,1013428677307007121),(1744,38690090848697360352673840),(1745,517250467903359840127279935138233382764578),(1746,96768768655375),(1747,132506722099345),(1748,96768768688167),(1749,4169446095851568209937),(1750,792729753094307879),(1751,75264635327079109363335352),(1752,157783878459418),(1753,3468253621326899757070),(1754,117657408552993),(1755,963839045975851037),(1756,14351864157160289263626),(1757,8412728726838752960665),(1758,9335137998015349260457),(1759,1049465169229701263),(1760,96768767647783),(1761,8412728728488490205391),(1762,1139543212648169648),(1763,1288081174434152470),(1764,1010267275345448851108805279782),(1765,9187564041576979857568),(1766,1026944424863801489),(1767,576512433309802522),(1768,1085497264984948905),(1769,5111781306087448284951357376151584),(1770,8892380107599735521449),(1771,13872496542763753201720),(1772,113263389532303),(1773,117660227125275),(1774,21270183533374755555114285081439739929),(1775,67133518578305132504567109716080394274),(1776,123709823770769),(1777,157783878418458),(1778,123709823778905),(1779,9335079445721964486801),(1780,943349000026321977632166182999),(1781,1085495068646301872),(1782,1540282755446235158),(1783,79170877382671),(1784,936862535503691847),(1785,623997044324275582642374926505),(1786,932341341543014539),(1787,108202661326189092844003375),(1788,136905372786861),(1789,1558314196654546973),(1790,4612095893825925677085),(1791,932341341542989959),(1792,4722789847075288956945),(1793,1000289707918863523600560095266),(1794,8412526041763293757582),(1796,122407096840666035289022479),(1797,1116946039942357079),(1798,1080987064529297504),(1799,1121528812259319953),(1801,138546787082267),(1802,10551960991960700026902),(1804,2028448957264014187361745726824454),(1806,1026919682631073947),(1807,1080943082922696719),(1808,1139533863577780320),(1811,38689795628729638756933664),(1813,1134986277444886544),(1814,1950110317845626894),(1815,16107044891),(1816,8412557569709464420506),(1817,1562799100624347150),(1818,4722789871266356789270),(1819,4722789853672358780950),(1820,4280054500499422371866),(1821,9150310224220637224975),(1822,1693423836756484184),(1823,117659958722583),(1824,16617195854582279560451134473835200518),(1825,1932094270068727822),(1826,38689205319406831163146266),(1827,1062978719843836077),(1828,76169041687463665823301664),(1829,837769592356388891),(1830,166029410197518),(1831,8855491110951476633678),(1833,1080962878159519856),(1834,13651032017342168522807),(1835,594245071879327059109264850984),(1836,1135039612953886896),(1837,1135035756072149085),(1838,265743168031735834),(1839,16617114722467984875198678134427828230),(1840,37783212016547851070570576),(1843,102261091418145),(1844,13208350699117684908079),(1845,12766142253354638237725),(1847,1053910490579599466),(1849,708172431494522345095738810400),(1850,708163969013785036093372358688),(1852,7626800101776549144912080545464376),(1853,16980402344),(1854,9664471073),(1855,139104865288312),(1856,138554572284001),(1857,747786513489713412628992614414),(1858,8855491099955487432747),(1859,132503500431505),(1860,927843781712404495),(1861,10551893426970166534161),(1862,576512433309614094),(1864,8671001163215454716076),(1865,123151745032209),(1867,529881862866438752823887003670),(1868,10201341985),(1869,1139543212648358057),(1870,132503433453728),(1871,136351925075995),(1872,1135020362305347662),(1873,86441664482170851639369745),(1876,708147646965468552576171769882),(1877,8892393606851329269912),(1878,10552672634925906624603),(1879,9298240005716868702286),(1880,623996739842250343594622386232),(1881,114857251139413285133844566),(1882,264947581558443103175523385358),(1884,86445058939811432486928406),(1885,9298239930392738668623),(1886,31133086873890274567987214),(1887,76473450479738993033724076),(1888,9335137998015282233518),(1889,9335137998012329418926),(1890,8671005666816961405067),(1891,76171181617874152463204408),(1892,113648325238682734369112092),(1893,9298212957725321977899),(1894,12281905238),(1895,39881018495636232582884395811708010528),(1896,86445796998725565218553878),(1897,38690090848697360352739384),(1898,4868308205477617558042116084121632),(1899,76171219020334484220641449),(1900,1135039612953878697),(1901,708166386865424265352258641952),(1902,12482723867),(1903,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500260,get4 s2500260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec4658da70fc9 0x4c441445a78112 0x169c0b282bb0d03 0x18e42ae841b0b0a) (w 0x180c0b582b712b6 0x1b1420086950f4e 0x2f4215dc05f1212 0x1ec27b8b1b09ae)) (q (w 0x11bc0c087e51052 0x100415d8cb708ca 0x241431289010d8a 0x23f446e890909ea) (w 0x17c45d890710a2 0x2efc40a42bb82d6 0x106e63a860300f6 0x13d64088ea30fd9))) (q (q (w 0x1fcc27bc07b177d 0x13dc40645a78fa6 0x2cc431286d58fd2 0x1b1420d840109ea) (w 0xb6c03480a48e2f 0x45c07680e905b2 0x1a5474b8ad90d42 0x1f84473807b04ca)) (q (w 0x212446f88b7104a 0x1a8638b880311d6 0x1fbc40984f711d1 0x2012350c6a109ef) (w 0x1ec36284011706 0x1c5e23987f30fa2 0x3b41f68e191af5 0x1b1474b81190802)))) (q (q (q (w 0x11dc23e807b04ca 0x22dc41287e111ce 0x1c5c401884911be 0x29a08cc4f70d42) (w 0x2852053c0a517f6 0x1bb40008d7301fa 0x63c154829d0dd6 0x1e5c5f685fb0642)) (q (w 0x98410446a18f8e 0x1f44127824d0dae 0x3f4078815b0d0a 0x14942a0854308b2) (w 0x1b5435081910646 0x4b409781310c4a 0x256c31c85a71d52 0x1e9c4d884011372))) (q (q (w 0x19ac36287c70836 0x23ea20dc2b70d2a 0x2e1c40645419616 0x255c4798925105e) (w 0x1d2c5e188048a87 0x1ec50a897d089e 0x2012227c4730fa2 0x113c40a46a1970a)) (q (w 0x106e20d84730fe6 0x35ec130812f1479 0x1a943488069014a 0xb6c07680e9022e) (w 0x2b6450a897d05b2 0x1ec45b88df1092 0x135c75940a58fc2 0x11f46bd8d331636))))) (q (q (q (q (w 0x3b434887b708ee 0x28544be8695014a 0x22dc41287e100f6 0x200c475884911be) (w 0x61427b80a58836 0x3b60b582bb030e 0x45e3f784730fa1 0x59215dc4731029)) (q (w 0x25f4348816b108e 0x201c0788d128837 0x1ec3f28181196e 0x23744be873b0836) (w 0xc1c076441b80be 0x34dc70087dc81db 0x3aa42d3844f8262 0x3b44be86911db6))) (q (q (w 0x5ac20d8187030a 0x5ac340816481db 0x3aa220dc97d0d22 0x25f42d38691089e) (w 0x3b631080ec889f 0x330a26bc0f115ed 0x2e0c46d45a7896e 0x3a1413287ea8d03)) (q (w 0x25cc64e46d583fe 0xc0c4fb46eb8b42 0x23d2376ce9d060a 0x1bac4e78831192e) (w 0x1bae30189550f52 0x23dc2648de91459 0x1bae30186eb1066 0x1c5e28f8b43094d)))) (q (q (q (w 0x21865e88c8f15b1 0x1fca4b9ccaf1141 0x180c2398caf0d42 0x2e165c988f68d43) (w 0x236c41284c917a1 0x207a5c3c8eb11d2 0x2e3a5dfc8a30992 0x23e469688b10842)) (q (w 0x212c239895a971f 0x2fee3fb8d271a1e 0x2e3e41a8b8f1261 0x147c2f783710e2d) (w 0x3c46ba897c9953 0x32d646e8cb7100e 0x330e5198ad900c5 0x1fbc409817309ed))) (q (q (w 0x35ee75688fa89ef 0x37a63f181731009 0x1fcc700c1730fa5 0x4646f48bd10992) (w 0x25f43488d7b09ee 0x212c5b6895e8233 0x46465c8c530fee 0x25f434883050606)) (q (w 0x286c5e84de981da 0x3622703c9071212 0x7d42cd86eb0c4a 0x26c46dd8c330496) (w 0x1a543db84610cd6 0x2e0a375c49912e2 0x20dc03d897182de 0x2092708c7f111f6)))))) (q (q (q (q (q (w 0x167c37588db0992 0x180c25b86570a3a 0x384434a87b717a2 0x23e2375c97d0d22) (w 0x1bac47488351bf6 0x2edc0d281e91c22 0x278c171831b04be 0x381c4be86911626)) (q (w 0x17c0768de9047e 0x21946fd884a8dd7 0x1bac65c8a5118a6 0xc141718b1313c6) (w 0x1bae0768de90606 0x228446d8173194d 0x2fea528c8030fc2 0x208a5fdc2cd05c2))) (q (q (w 0x641ae881715c6 0x13245a784b50186 0x50c2108bcb160a 0x21342b48bb4994f) (w 0x10bc65388f71172 0x195c0ee851b094e 0x38f431c84b7177e 0x21845e88603080a)) (q (w 0x35ec15387170d42 0x1edc3d383111912 0x278c3e389b90d2a 0x22e64be86911626) (w 0xc6c6bd82cd10c1 0x25f434888b904f6 0x3b408c8b87171e 0x46602f8cb50dd6)))) (q (q (q (w 0x8d411f82890621 0x46407682e30636 0x2b5c6bc42898dd6 0x2f4425b84c90a36) (w 0x373425b864890c3 0x108443088b3106e 0x2f4425b8dcc90c3 0xc440d5886111f6)) (q (w 0x2e1c5c78b1313c6 0xc6c11a8e070512 0x1bac08c80ed05c6 0x5b441b411980be) (w 0x1bae0b688328513 0x3ac43fb84731095 0xc141818d0e90c3 0x2e1e0b68af69173))) (q (q (w 0x341a5dfcaf10a3d 0x20a2653c1a11502 0x3c44be8691170e 0x23743768807114a) (w 0xb7c4308d0e970f 0xa1c0524861859a 0x257c68787f702da 0xc14430831b0606)) (q (w 0x218607681191d3a 0x32d657d816d1c01 0x46414380a5814a 0x13de08c828709ee) (w 0x204c3f78173089d 0x32a420880a511d2 0x2b0418d8bfb0476 0x17c5c3886109ee))))) (q (q (q (q (w 0x2bda052c11901da 0x20a4073869102de 0x27dc4528d6d12fa 0x3a1c74e86ed0fca) (w 0x113e171831b046a 0x343c5e884c918a5 0x13de181895f10ca 0x146c376c49917cd)) (q (w 0x38446848bd090c3 0x41c02181290932 0xc440d582b31ada 0x25f43488c391d0e) (w 0x3a7418d823509ee 0x294171805f089e 0x2852227c0ed0232 0x1ec41a80e702de))) (q (q (w 0x113c68787ef1ada 0xb8c743831b046a 0x4640768e9d014a 0x1dc0d940a58c42) (w 0x169460c829b0522 0x240c0ff8a95130e 0x26c464e859f194e 0x19ac3f289010f0e)) (q (w 0x27dc65c86250d2a 0x241c47e8905114a 0x97c02f823f1176 0x309c5e740778636) (w 0x346440241198b86 0x11cc28f880f101a 0x5cc27a444f88c2 0x176a27ac7ed1022)))) (q (q (q (w 0x13de2cf8665175a 0x23d208cc119134d 0x113c252898717d2 0x30cc1258e8314ba) (w 0x13dc6538119047e 0x264c3488a5109ea 0x25f43c389b91362 0x69434a87c70cd6)) (q (w 0x97c561823f0c4a 0xc6c65c830f00ee 0x2940768307061a 0x12644d689c08233) (w 0x69408c81e9093e 0xc34183830f00ee 0x146a08cc0ed014a 0x108432484b7179e))) (q (q (w 0x1e1c4f184f718a6 0x394c4af86951626 0x1dc08c86991086 0xc6c183830f04be) (w 0x1de07680a5061a 0x26b44d3814b1385 0x634386411989b6 0x3cc2de84c700a6)) (q (w 0x34c432484b501d6 0x11cc2108d350272 0x2c4c4f187c71372 0x14c42b4860518a6) (w 0x257c2398a3312b6 0x1a6472987f71086 0xb8c183830f1cfe 0xc3403b82cd05c2))))))) (q (q (q (q (q (q (w 0x4e46294077814a 0x1c4c0ff85bd01d7 0xc1c761884312be 0x8fc03b830f1d3a) (w 0x188407680a5061a 0x2961f48c3480ef 0x203a076cded116d 0xe2079c8e508e6)) (q (w 0x253c4aa444f84e2 0x366416544f5993a 0x87c2e1c2fd09ef 0x284c4c4825700e6) (w 0x6840b58c3d0386 0x253e1708077089e 0x16844c3ca3912a9 0x220443c88670c06))) (q (q (w 0x219e43e887f10f6 0x170a0b0c13302c1 0x70c509825700e6 0x350c18888670b87) (w 0xadc312844f129e 0x6840d1816b00ee 0x1dc227486785c2 0x21e60e186cc889f)) (q (w 0x68c03b83110072 0x113e22788670342 0x13d62d0860309e9 0x2592433ccc31d8d) (w 0x240243dccb702d6 0x220648489051b06 0x253e450846b1149 0x23b44528c5b1051)))) (q (q (q (w 0x25964c7890911ba 0x270647384731021 0x270e47184731019 0x205251cc6031af5) (w 0x11cc27a4a518c06 0x228445988af1156 0x2b4a27ac8ad0ffa 0x345440a8ac38262)) (q (w 0x2e1e64e8b310b42 0x2cc45c386031255 0x23aa5c3cec91b12 0x270c64e85a10576) (w 0x2b4a15dcb8701e6 0x2b4e47388111886 0x1e9c3db86910576 0x13d434a897d0f0e))) (q (q (w 0x20d40788e368577 0x23a440988b109eb 0x1ccc5e588a2970f 0x11cc30189550f4e) (w 0x22cc45788ab1a6e 0x1cce45887fd1142 0x2cc44be86911471 0x28e42a188e29473)) (q (w 0x278c4e78b848a87 0x20cc5d786bb133a 0x239c3f688111886 0x20522a1c543125e) (w 0x11cc7594b85945a 0x146425b8b85970a 0x1e1c3db85dd07b6 0x2eb6230855f0d2a))))) (q (q (q (q (w 0x1ccc2a189c31382 0x23a427a88128a87 0x201c6ee882889eb 0x22ec4288909120a) (w 0x134c23585ca97d3 0x212c69388651ca6 0xc0c18289f712be 0x205456188b28b97)) (q (w 0x2fee7648b310c06 0x36445fd83c71209 0x25f434887a7196e 0xf1e34a87b71b12) (w 0x240c30185a11929 0x6044c78909120a 0x5ac34a87b7078e 0x3b3c0788980878f))) (q (q (w 0xf1a4c0c9f70fee 0x1d543dc43c78b96 0x24a42d08931120e 0xf1e1e38931125a) (w 0x172e18282131a15 0x21ee65b887b17d1 0x22ec4288ddd100d 0x135c40a4be9962a)) (q (w 0x1e9c3488ec917d2 0x142a5f4c69512fa 0x204441984d300de 0x241442d88c1125e) (w 0x21ec04e873317d2 0x1be0b58cb71b22 0x5ac037818112c9 0x21ee5c788e880df)))) (q (q (q (w 0x298c1e385cb00de 0x113c03b8c3d0c4a 0x25344aa870880df 0x168423986570f7a) (w 0x349c4328e530fee 0xc0c18287131096 0x32bc3018986878f 0x22cc45788ab0b42)) (q (w 0xb724b2c8ad1142 0x99c34b86f909ae 0x76468a8c75055a 0x330c5988e3d1d92) (w 0x25f434886950f4e 0x1f1c3b2855f126e 0x14942288b368df3 0x261e23987f315ee))) (q (q (w 0x261c68a8c2b11d5 0x1a543db86f901e6 0x25f434887c70eca 0x204426b883281e7) (w 0x362407988e7130f 0x1a544be87b70d22 0x3ce1e382bb12ca 0x3c445c8e371161)) (q (w 0x3cc47488351026 0xc142e58b6881e7 0x377440642bb8606 0x1be442a88bd124a) (w 0x1be634a87a71d92 0x1a8623986a11029 0xb6423b847d1769 0x200c32b863b04d2)))))) (q (q (q (q (q (w 0x24d468a88eb0fc2 0x270c2af86a1126e 0x1e9c3db87650df2 0x9a639986950f8e) (w 0x239c4088c4316e5 0x1ccc27a854304d2 0x3ce53180f30576 0x1bc0c281870c4a)) (q (w 0x5ac03b82b7089e 0x33e42e18d2080df 0x1bc0b580770072 0x2842134c317062a) (w 0x360448442bb99e2 0xfc634a83f10f6e 0x241c4988755090d 0x1edc1d28656889f))) (q (q (w 0x22921d2c695162a 0x237440388290e3a 0x167c12c81f5074a 0xe9420d88a4890f) (w 0x167c0b5848700e6 0x3c427388fa874b 0x24244758837102a 0x28442cf844f074a)) (q (w 0x1dc01c831702d6 0x1bc1348a5b196e 0x13ac42943a58c4a 0xb2c1528103090f) (w 0x19f2273c25b1312 0x10aa275c2590b26 0x17b406c85830656 0x40c2ce83cd0292)))) (q (q (q (w 0x94c049848714c6 0x139c0e483f109d6 0xacc15d859f089e 0x1894508823b0622) (w 0xfc63e28eb28207 0x381c23587b91261 0xabc0818a1b07e2 0x28442cf823b0622)) (q (w 0x18941d2818114b6 0xc5418b82690072 0x40e037816b00ee 0x26455e83750f9d) (w 0xbf4165802d03e6 0x316412b89890af6 0x189443c81c31426 0x61418a83051a42))) (q (q (w 0xb613c8cf9030e 0x2af41ba8c290bd9 0x26242c982a50132 0x33ba0f9c25704b6) (w 0x9a62c1832b142e 0xe9667c83750bda 0xfc634a87b71b01 0x236467d807d10e9)) (q (w 0x113e47587f1102a 0x20d4409871d1161 0x11cc227448791d2 0x121c1f888eb102a) (w 0x2621f8c59f03ea 0xe941f8825914d2 0x8ec15d81f30392 0x189452d8a631422))))) (q (q (q (q (w 0xe413c802d062a 0x1bc0818185030e 0x22e2016c07702d6 0x298c13885cb078e) (w 0xb341708eb080df 0x1bc560831b060a 0x11ac59c406f996e 0x343c6938ce90f7a)) (q (w 0x274472989f71346 0xc1413883030b96 0x298c03782e30636 0xb431282f3187a) (w 0x5fc4c7406f80ee 0x32dc13b887b1102 0x22943488af68207 0x5fe4c7897d1052))) (q (q (w 0x72673e8e930fc9 0x35b4073887b02fe 0x9b431281030622 0x3a646e9410384ee) (w 0x36445c78cb71102 0xc4417182310926 0x1bc0818ac10636 0x1be0168077187a)) (q (w 0x3272081c0770071 0x172c38985a10f12 0x394c12f8a6319d2 0x189411a830304e2) (w 0x40c13888b91a4e 0x1dc11a830313aa 0x18942e583c682ff 0xb8467b8ced1a1e)))) (q (q (q (w 0x2b0418d830505c6 0x5fe016807702fe 0x2eb428d8d05125d 0x5b441741f388c2) (w 0x3cc57d86eb1472 0x189415b827104ee 0x3ce03780770072 0x3cc4e187c503e5)) (q (w 0xb4312825f00de 0xe72079c17f10f6 0x147428f8c03093e 0x18cc61b83db13ba) (w 0x1a5463a87870f4e 0x2dda0f9c55f1662 0x1fb462183a582de 0x4a20f9c1f31066))) (q (q (w 0xe921e3c51f198a 0x7cc41787e912ae 0x39c08383c708c2 0xc440d582b31ada) (w 0x9b413b827104be 0xe4312806f05c6 0xb4079807702fe 0x39c0b78e3683e7)) (q (w 0x343c3f78d6d106a 0x9b407981f3189a 0xb415b827104ee 0x3ce03b817f0072) (w 0x146c25b87c51709 0x1bc43d886708c2 0xc6c17182cd02fe 0x1be312802d01e6)))))))) (q (q (q (q (q (q (q (w 0xe413c8ac10945 0x8c439140f39d3a 0x6a413e80390476 0x1dc016806f01e6) (w 0x203426b882e805b 0x22ba037c8e31156 0x20d203bc8e7130e 0x23a440988b109ae)) (q (w 0x7ce1f986da82ff 0xe9645284e30fb9 0xfc6484846b11d5 0x30421f9c6eb1021) (w 0x20a2227c5490036 0x189c016448782da 0x7ce1f681f2805b 0x2e0a249c13105ed))) (q (q (w 0x228c40f87dd00f6 0x13ae6be88f889cf 0xb2081c6270205 0x9c456444f5860e) (w 0xe961d288ae8a87 0xc342e1c9811095 0xc3c2a1816b196e 0x1a8627a8103005a)) (q (w 0xb741f786fb09a1 0x181c49a854903a6 0x157c76989610a16 0x27dc2928e3d12aa) (w 0x1c4c7298d0f0e12 0x25344be875712be 0xadc18687c70eca 0x40c016830f0a86)))) (q (q (q (w 0x11ac4fb42dd89ea 0x1a1a37cc84b1a1e 0x3f407c84d100ea 0x4c427684e902ca) (w 0x22c441a87ef08d2 0x23a442f88c3122e 0xb7418686f889d3 0x150c0b586a10226)) (q (w 0x13d4081802d061e 0x210c26b87f685bb 0x135e186869912be 0xc3c2a182dd030a) (w 0x1a440b58103005a 0x1ba16ec4f512fa 0x5fe03b817f1da6 0x13b60b58ebd16b5))) (q (q (w 0x201a34cced511b9 0x2d6c2768c3507ca 0x2c24039806f0d32 0x70c50986910e56) (w 0x32dc0b585c312fa 0x1da037c18904ee 0xc344be806f0d22 0x13d4081830f02d6)) (q (w 0x284c62a406f805a 0xc5c20d8073061a 0xe94081897b11fe 0xb4187897d0eae) (w 0x13d40b5806f0302 0xfd42d887ac80ef 0x22dc46f88e30fc2 0x13a423a847908d6))))) (q (q (q (q (w 0x1e344be87570d22 0xfb42ee43a58cd6 0x19ec50589d7048a 0x4c03a845101f2) (w 0x11bc2328af708a3 0x20a43f289410836 0x241c47e88bb10a2 0xe9445288dd1202)) (q (w 0x1d944be869102d6 0xe96335878d0f8e 0x24b4473846b1209 0x60403b83a50837) (w 0x161427a864f00de 0x34d2037c2dd005a 0x34dc50a407782c2 0xbd414584f682c3))) (q (q (w 0x95c03981f502c2 0xc5c26b81c31426 0x1a44349817f059a 0xc3c0b5897d0d8a) (w 0xb408184f5030a 0x11440b2416180de 0x1a443b2878d16ee 0x25f43e3866b0262)) (q (w 0x1fd43ff87f30fa2 0x270c239855f1012 0x135a0bfc46f08ca 0x1a440b280731426) (w 0x2e1c0bf8ddb12fa 0x24b20bfc97302d6 0x61c0b0817f1382 0xb4187806f030a)))) (q (q (q (w 0x22c2037c10309ea 0x9c418d4161929e 0x9dc73e897a82ff 0x343c76982cd0636) (w 0x32ec4fb8e530e12 0x1bc1868103061e 0xc3c18686f9005a 0x40c0378cbb005a)) (q (w 0x12dc6598c5285bb 0x18cc1ed851d12be 0x210c4be86950e96 0xc3465d884b0abe) (w 0x97c4ba43a5861e 0x1fdc1ed82e30636 0xe9423084730a3e 0x343c384855f05ba))) (q (q (w 0xc3c65d8e531096 0x13d4016806f061a 0x351a037c6270206 0xa942da8dc51a46) (w 0x70c50985431312 0x31540798a6305c2 0x9e45d08cf9061a 0x13d40378103047e)) (q (w 0x138a037c625005a 0x29d410c410382ee 0x70c4c442198abe 0xe960ca8d0a85bb) (w 0x2322228c3db1be1 0x17fa237c89f1c6a 0x2d4a26bc18f0322 0x108439f44e380ce)))))) (q (q (q (q (q (w 0x13b6549833489d3 0x2aa216ec27505b9 0xf4419483310756 0xfe427644f59666) (w 0x70c12b44f7865e 0x8c475f45c384ea 0xda4092463394de 0x18fc1e8436986ca)) (q (w 0x1a861e683908d33 0xf5a37dc5251a2d 0x109472f4723880e 0x1c8e19b8722884b) (w 0x13e627984f91191 0x30ba399c5e31581 0x13cc479473f953a 0x1ee627988fa8f13))) (q (q (w 0x23c23e2c6271409 0x6a4748485189e6 0x13cc42748538a6e 0x219e27988f6909f) (w 0x21ee4338a1f0f11 0x1f8a440c4f311e9 0x253e433826509e6 0x2556242848b09d9)) (q (w 0x1f3e3e785390b55 0x1f5e5a885390fad 0x2596201848d12a9 0xd2c55483b50fad) (w 0x14ec2f3497589ea 0xec45e7497b8a72 0x222a1d8c48d1556 0x2aa23e2c7c509e6)))) (q (q (q (w 0x1ea44e7862314ce 0x122c6a482d70c7a 0x19a454f8461091e 0x214427c8a05130a) (w 0x18f650486030f8a 0x13e443d8bff12c5 0x1e2429288670c06 0x261431e86231bca)) (q (w 0x18f64408a09140a 0x25342a48a55185d 0x1e1c3c587610f26 0x1e242af85250baa) (w 0x100c43386230b42 0x19a4440863d07b6 0x1f1427c8a05130a 0x2aaa31eca090c06))) (q (q (w 0x16dc555478b8716 0x122c3c589a91552 0x11741e8487b953e 0x214450289850f16) (w 0x13cc451496389f2 0x26144b1851889e7 0x26124b1c7b90c7a 0x26064288a051556)) (q (w 0x35224c3c6231409 0x1f144c282d7030a 0x6bc5ef84f2931f 0xf342cb821304b6) (w 0x97c4a78bb10b2a 0x1e342ea85dd0b3e 0x18ec3d887af0dee 0x1f14334851b131e))))) (q (q (q (q (w 0x1e242af8a631302 0xf6c20283f7130e 0x28243dc86030c7a 0x26144b1840310ce) (w 0x18f6502861f09f2 0x1a5a4b1c9651309 0x9c438d800d054e 0x17741ac834704da)) (q (w 0x16940fa825704be 0x16242c7884f0a66 0xf5c1bc838d012a 0xcdc5d88b3307a2) (w 0x159c0d781b9037a 0x1e3449b8549166e 0x1e9c3d787610eea 0x258c4338aa30abe))) (q (q (w 0x263c31187890a4a 0x19a428c851d08c2 0xeec4288a0519b6 0x261431e87c509f2) (w 0x26145978a091102 0xc1c279438d940a 0x1e4c6178297109f 0x2d74300863b0f4e)) (q (w 0x269c4c787c50cd2 0x214431e83f71556 0x188c3c4855f1102 0x100c4338a09140a) (w 0x187c27c8985071a 0x122c594438d940a 0x26145978519090a 0x1a4c52684f2926f)))) (q (q (q (w 0x7d42ea8791060e 0x19a42ca859d0b3e 0x157c53183db0f8a 0x219c50489870f12) (w 0x18f41c689370806 0x13e44c28a0510a2 0x27840ae8a5892c7 0xc1c37b869309e6)) (q (w 0x199c2cf85d50f22 0x1e242af87c50cd2 0x269c504898f130e 0x26141d8840310ce) (w 0xe34428893707b6 0x57650284f90c7a 0x6e412f8a711761 0x296416285dd09e6))) (q (q (w 0x1ebc07386f70f1a 0x110431d845f0f62 0xf341e5815d0c02 0x261c3c4855f12c6) (w 0x1f143348a09131e 0x100c433814b07b6 0xe3449b83b1134e 0x2614428863d140a)) (q (w 0x576502861f09f2 0x202a1c6c2790bd9 0x30141e84441830a 0x2bb42fd83790572) (w 0x1edc3b087750f26 0x168429286690caa 0x26a41d487288c7b 0x5744c2840312ea))))))) (q (q (q (q (q (q (w 0x1ca642884f9140a 0x1ca427a834b1359 0x13e40ae89850806 0x1ca6502862310a2) (w 0x180c5ea863d0d39 0x13e40ae84b70cd2 0x286231ec55f0f8a 0x18f43dc89ad09ba)) (q (w 0x13e4502815d130a 0x398231ec88110a2 0x145408c87b90c06 0x157c31e83db07ee) (w 0x2614440872910ce 0x214427c815d096e 0x281431187891412 0x157418b85ec8233))) (q (q (w 0x19543de894d0c76 0x2f6c3dc859f0c06 0x57425b8669135a 0x2aac4c8898f0806) (w 0x2814428852b172e 0x5721fbc98509f2 0x2bc60a463d990e 0x18f46e28a6f04a2)) (q (w 0xfdc195834b07ae 0x100c5cb8aab1322 0x14ac42884f9130a 0x273c51640af940a) (w 0x147c4c7863b0f52 0x1ee45ac8603073a 0x12dc4c28669135a 0x219c2af885102ba)))) (q (q (q (w 0x6e45ef884e87ef 0x288a32ac6f70f8a 0xa5c52c85fd01ce 0x165a2fec7c5140a) (w 0x1ca6109869d8cca 0x19545d885fd09e6 0x1ec43d386f70f26 0x5742af86690c76)) (q (w 0x9340c3894e8bfb 0x29623b0c6f31362 0xbd438086f101de 0x26ac6a4869d03ea) (w 0xa5c31e815d10a2 0x147c4c784f90f8a 0x46405783f70916 0x1e2450489850a56))) (q (q (w 0x1a762798a050c46 0x15242f987610581 0x26140dc86550ed6 0x1ca45d846558f8a) (w 0x18f42fe869d0caa 0x147c1eb898f00e6 0x26141fb848b0696 0x157c29584f902ba)) (q (w 0x1e2408c80af10ce 0xfde5048a050c46 0x13cc0dc82131761 0x1ec437b8a59058a) (w 0x4146a482d70c76 0x167c22f859701ce 0x180c59d838f0796 0x269c21f87b916b2))))) (q (q (q (q (w 0xf6c28a85110296 0x2bc433855f07ee 0x14ac31187890232 0x57425b89850cd2) (w 0x1f1442884f9140a 0x2be502861f1412 0x4160cc819f0749 0x46c08e80dd0069)) (q (w 0x3761088868806b 0x46629b853b0b29 0x57652c89db13c1 0x24ba0ccc0af0d29) (w 0x23d20cfc6730cda 0x33ac2f543a59376 0x19b4337892c8797 0x285403e87e287ef))) (q (q (w 0x2bc23780af1c6a 0x13ce0578c0888df 0x13ca27cc07d0fe1 0x1f2a2fec9470e8a) (w 0x18f605783810286 0x195605781390f95 0x7fc31e46698702 0x1a561418c8a8c7b)) (q (w 0x1a7605781b91389 0x2aa2394c3af10b9 0x13c23b0c3af076a 0x7a3bacaa51342) (w 0x24c200fc3af076e 0x340c482419f833e 0x1e261388c8a876f 0x1e4646483e511ed)))) (q (q (q (w 0x2bb20bfc2eb02fd 0x103c28f47938702 0x103c0c1851e8f53 0x2bc4da81628f5f) (w 0x1ee62da8b488f63 0xbea3dec1ff05f5 0x19cc46a47c5933e 0x19cc493484f91ae)) (q (w 0x19cc47b48519252 0x19d446b485d91f2 0x19d468748679196 0x5bc007488193ee) (w 0x297433a8902801f 0x2bc179803903fe 0x23e433a88ec8073 0x1ea60c387a8926f))) (q (q (w 0x253e49186731241 0x258e33983e90fdd 0x26b24bac14305ed 0xa0464549818916) (w 0x261e7198bc2930b 0x20020cfc3f7033d 0x24aa1fbc82302da 0x263e46c883715ea)) (q (w 0x20d444c813317f9 0x139a4d1c0af1026 0x228c459881f1ae2 0x26ee5e1882289cf) (w 0x1f6a4e0c0890d39 0x3b5a4e1c7e90372 0x2bc75a49c58342 0x232c33888d893ab)))))) (q (q (q (q (q (w 0x234c727858a93b7 0xedc48449dd91b2 0x281612f8d6a876f 0x282649081b9112d) (w 0x270649089c1112d 0x28667408e0d1211 0x3bc05789b51c29 0x288e0578adc943f)) (q (w 0x2bc1c08725095d 0x325c37e88188e4b 0x58e05781628dfb 0x11520b3c0af02cd) (w 0x2bc2854455815e 0x59605781648a17 0x12ca0b4c0af02d1 0x2bc25844b3815e))) (q (q (w 0x12be05784ae8963 0x1422286c0af0a19 0x2bc2834509815e 0x116605784588a0f) (w 0x115a22dc0af08b5 0x2bc25a4457815e 0xf1605783c4896b 0xf221e1c0af0785)) (q (w 0x2bc37043c9815e 0x28560578a148dc3 0x2b6a507c0af141d 0x2bc56c4a39815e) (w 0x29d60578af694ab 0x256a549c0af1645 0x2bc362495b815e 0x1f1e05787c68d8b)))) (q (q (q (w 0x25f254ec0af1625 0x2bc335497d815e 0x2a8e0578afe8cd7 0x2dda56cc0af1641) (w 0x2bc5c94adb815e 0x2bde0578b6095bb 0x258257dc0af1749 0x2bc3244961815e)) (q (w 0x2bfe0578bb88c93 0x2fb24b4c0af12d1 0x2bc5bc4b09815e 0x2c860578b309627) (w 0x2c62591c0af17f9 0x2bc6aa4b19815e 0x2cc60578d5e965f 0x2d3a59cc0af17a1))) (q (q (w 0x2bc3e54b3b815e 0x2d260578d688f97 0x161a3d6c0af0f59 0x2bc54a4587815e) (w 0x1e6e057879a952b 0x30625a7c0af1b65 0x2bc4e34b51815e 0x26660578998938f)) (q (w 0x3912122c0af0489 0x2bc2de4b53815e 0x251605789448b7b 0x2dc25adc0af1c59) (w 0x2bc6e74b5d815e 0x2da60578e7296c3 0x17a4c5c0af1315 0x2bc769405f815e))))) (q (q (q (q (w 0x2dce0578b8a96e3 0x381a5bbc0af1ce9 0x2bc3574b79815e 0x2e160578e8c8d5f) (w 0x371a503c0af140d 0x2bc75c4b87815e 0x2e3e0578c449717 0x28ca079c0af01e5)) (q (w 0x2bc7684a33815e 0x2c560578b149727 0x1ba076c0af01d9 0x2bc016406f815e) (w 0x1de0578076805b 0x36825d2c0af1c4d 0x2bc4de4bad815e 0x2ec60578e34937b))) (q (q (w 0x25f2057c0af0205 0x1d2c4be41039c86 0xeac5c84bb596ca 0xeae20185eb165a) (w 0x26f25dcc1b9141d 0x9646ae49bd81e2 0x2f6e039807f17a3 0x220a5f4c73b08b1)) (q (w 0x272422c4b319662 0x35724e4c0f50372 0x17142f74bed84b6 0x116a5fdc1a103ce) (w 0x291440f4bfd867e 0x2916451889f115a 0x301612c8029039d 0x302619f807f1391)))) (q (q (q (w 0x208c400871d113d 0x22ac38e882e982b 0x8c46908b889833 0x33e40e7802904b2) (w 0x309e0888cdd0c3a 0x95c1188d21043d 0x44466e8c271312 0x177c5a64c2799f2)) (q (w 0x30644064c2b8812 0x30be3838b4e9833 0x30de35d89e30961 0x220c4ff84210266) (w 0x12dc61788a3103e 0x57c6a78c2b0a32 0x5ac0fa861f0c8a 0x3aac2c98b2c985f))) (q (q (w 0x21dc3264c3d8806 0x201456188a2988b 0x1cec22d8421104e 0x152c3b587690802) (w 0x30bc039825b035e 0x3054622833f0aba 0x57c6a78c19187a 0x61418882b50c3e)) (q (w 0x15dc088831b02d6 0x7d430e8a6319f2 0x315260acc270426 0x3202617c2ed05d2) (w 0x2c5c52d8deb14d2 0x95c12c8029039e 0x33e40888c2f182a 0x29a6613861d14c6))))))))) (q (q (q (q (q (q (q (q (w 0x305612b8dbf04b1 0x29a42dc820d0bd2 0x26ea534c61d184e 0x231c46c88c90842) (w 0xe046bb88e49377 0x23cc61a88da984f 0x20644cf8b82987b 0x206646d88251142)) (q (w 0x139e451842109cd 0x26744f086211115 0x209c4028ac30d76 0x2b0e0b581850e0e) (w 0x31160b1894719bd 0x33ec19f8bc3105d 0x3136210844b1376 0x2af425b8379095d))) (q (q (w 0x118419b8c4d153e 0x278c4dc8bcb08b6 0x187462286bb0d7a 0x316e0b581110842) (w 0x353a561cac31145 0x112c5618c5b0c42 0x3542561ccfd030a 0x26c44c9824f195a)) (q (w 0x2b0e30f8ac298b7 0x33f264ac1b90ecd 0x2ee44714ca78c3e 0x38747184ca99112) (w 0x30d462688f2995f 0x35444f1899318b6 0x59c35786bb0d7e 0x1940048c76989b)))) (q (q (q (w 0xf6c62681f514a6 0x33746f585ed1866 0xc0c67c8caf0af2 0x4440c3816b062e) (w 0x61456186211a9e 0x313630e8a7f0c3e 0x3132370c6e10495 0x198a626cac3060a)) (q (w 0x2f0c163876f0bee 0x1bc43b282cf0d2e 0x1abc111826313c6 0x32a435d86bd0f62) (w 0x15f40998b830372 0x1f84401888911c6 0x212446f88db104a 0x18ac30e8c4d11d6))) (q (q (w 0x4442e4818702d6 0x187c0c286211a9e 0x9e453448499aba 0x2192424c6211092) (w 0xba4534ce530cde 0x18740e74c4d85da 0x73e12c82570052 0x239c4c3c421130d)) (q (w 0x316e33788f71066 0x1aec2308a430e85 0x10845c18b0b0a4a 0x205447589251256) (w 0x298c68588fb106e 0x31340e781e50c3a 0x9640398c5b04ae 0xc1c424818502d6))))) (q (q (q (q (w 0x37f44734743860a 0x19bc47b8833112e 0x16941558ca498ef 0x17fc22d84c7087a) (w 0x1494258858b0bf2 0x278c5488a431372 0x187435d86bd124a 0x10840998b6d03a2)) (q (w 0x23ac497892b10ca 0x246c47d8837102a 0x31dc1818863118a 0x84c10583071a9e) (w 0x21240b5874303ea 0x1f4052443d830a 0x2db603e81668e87 0x147a21ec3170879))) (q (q (w 0xe8c2ed4c7792ba 0xfac3a987870a1a 0xf7425d850c994b 0x32ce4f68cac9953) (w 0x1b8265bc13102c9 0x3243864cbb80f6 0x74c12440c98866 0x25f43ab85069987)) (q (w 0x1b12662c67508d6 0x337e0b48cdb8802 0x932676c6650bdd 0x273c54e4cef9b1e) (w 0x176004805c99e3 0xb267ec1ff15b1 0xe9c350402d8c42 0x24f6132893c8d43)))) (q (q (q (w 0x340e23883450e19 0x36621580e501b1 0x2e7a072c4211445 0x1d14591442b8a4a) (w 0x2e6c2ba84ec973f 0x13b6194832f0812 0x12d25facdd517e9 0xfa45bd4d058842)) (q (w 0x342607f876696f7 0x12d268cc5251251 0x1cc43a47458e8a 0x351e55e83d5066e) (w 0x1cb26a4c3a90721 0x20fc7024d5596b6 0x1f46598b6c907f 0x2dc02d8ce29967))) (q (q (w 0x24c680405b87aa 0x86e10d821f0006 0x338e4f1812b0961 0x8745b380031a01) (w 0x30966128b3296cf 0x95a680c2571ab9 0x29fc2cb4c05980a 0x35a61bc8d049abf)) (q (w 0x1d16099874513fd 0x4d409b84c71a05 0x12d42578bcb08b6 0x1aec35e89e31372) (w 0x10843a24d038842 0x35ae12e8d5c8e8b 0x280621081391401 0x1e526b6c74b09e1)))))) (q (q (q (q (q (w 0x2f9a3cac1b9052e 0x1c9c69a4d77888a 0x35ee26e896c9af3 0xf12392c4210e49) (w 0x26e44c984570766 0x1af435f83410672 0xece03e81671966 0x482659c42108b5)) (q (w 0x184c32640e381c6 0x26be4cb89ae8243 0x1f2461a8bdb0fc5 0xcfc2a387690e56) (w 0x145436047698a4a 0x27b45ab47c9935a 0x35541e249ed878a 0x35565318ba897b7))) (q (q (w 0x14646bec3db0789 0x275435f84b71326 0x5926c1c38102ca 0x10842584d8980f6) (w 0x28526ccc9e31b23 0x30044514da180e6 0x36ce0cc87529803 0x2e1e5c38c451145)) (q (w 0x31162ca83a71699 0x2bea070c0e10251 0x132459c4afb8842 0xe1c36c82069b7f) (w 0xe1e33788d8840f 0x2b6a36cc73b08b5 0x309c1e24dc781fe 0x1a2e3458a9c984f)))) (q (q (q (w 0x130425a8d0d1c81 0xd0419c89e3098a 0xe043dd8a9d1792 0x70c4c480989a1b) (w 0x14bc5844dcf9426 0x6442c74dd38a6a 0xc746864dd5831a 0x375421087bb1ba6)) (q (w 0x1eee1c08a9d1522 0x2db2686c08902d1 0x6143e987f301e2 0x116a6e9c16b030e) (w 0x375625a81690782 0x12ca6edc1331645 0x264c33549a19342 0x379620385ea9bbb))) (q (q (w 0x84c13c8c850635 0x19bc6788aa4990b 0x153c5c0884a99e3 0x84c6ce8257168e) (w 0x2b9e5738d209b3b 0xb8c6f4c16d1005 0x57c14388250636 0xbac6f44ded82d6)) (q (w 0xc6c4258de9904a 0x5ac14383051582 0xb40af4ded9bda 0x8ac47388eb0cde) (w 0xc0c016cded02d6 0xa046f4831a8457 0xb4182822b1096 0x2ae4335402d82d6))))) (q (q (q (q (w 0xb60168db48457 0x2ae646d84bd11d5 0x35726dac4bd0a15 0x15d42f641c5838a) (w 0xcac1b580e29bd3 0xc0c182884a81c7 0x37b6541866a86d7 0x19bc58fc199163d)) (q (w 0x4cc56d4df18b42 0x1b9437b8ab49bfb 0x3806140836a956b 0x6044128d4f1bf9) (w 0x381e700815e9bfb 0xb47038dfd0635 0x61c700831a9bfb 0x100434088249c03))) (q (q (w 0x15f4016866f0d8a 0xc1c475468190de 0x1a060af86811c0f 0x237433b8dfd11b5) (w 0x1a060af86811c02 0x1eba6fec3f50a19 0x37344d687af893e 0x3836183815e9c03)) (q (w 0x20944748db71671 0xc4c18a836b1916 0x3834475868102be 0x345c2fb84b48d03) (w 0x36dc5524e158702 0x2094472830711d6 0x36de0cc87b702be 0x57c11f82f313a1)))) (q (q (q (w 0x57c3378e0693a3 0x34fc5314db79b6e 0x84c183836b1a16 0x1cc5ad4d0b860a) (w 0x17246858db696b7 0x319a340c15f0d02 0x15ce4d684db0ae6 0x27445a3836b02bd)) (q (w 0x25ba633c15f0426 0x6643d3496f8332 0x27444e2836a9a17 0x1a04473815f18ce) (w 0x15744b749c59c1a 0x19b4109820b18b2 0x34f24b7c27911d6 0x17b462c831b0162))) (q (q (w 0x9640d08d4d18ba 0x274613c8c05182a 0x2374633c4d31671 0xb5c4018d43104a) (w 0x84c105896f0576 0x57c444827913a2 0x18ac475868111ce 0xdaa401c9c51c1a)) (q (w 0x274413c821319ba 0x57c40188e912df 0x2714706868111ce 0x239c4b7815e9007) (w 0x200c30188e90d02 0x200e70688eb138a 0x298c6ce81a306d5 0x200c293868111ce))))))) (q (q (q (q (q (q (w 0x19b458f452782be 0x167c4748d151007 0x57c1b58a5f0c3a 0x23ac531868111ce) (w 0xc1c55c496f9c1a 0x57c20888dd1626 0xf6c34088e7005a 0x23746c98b12938b)) (q (w 0x15b24e8c3db005a 0x1a74125863b04c6 0x12040fa8d1505ae 0x1dc43a0859d08fe) (w 0xe0436d832711ca 0x103421788db06f6 0x237c47589d109f6 0x1e9c47388e1116e))) (q (q (w 0xde436286e50332 0x1fc656835b078a 0xf6c4be872b0fc2 0x238a193c307118e) (w 0x7d434e824f1532 0xe04472859d1856 0x231c3f0807f11b6 0xc9c4b0437b86f2)) (q (w 0x32b419b837b11ba 0x27143f0807f078a 0x1b144be86e50e56 0x2224016815f118e) (w 0x149c437868111ce 0x2092193c3db12de 0x236c20188dd097e 0x23741ed802d1626)))) (q (q (q (w 0x1a0447383270806 0x15e46c388e8864f 0xdee2cf88eb06d6 0x17b40af828306d5) (w 0x11fe193868111ce 0x239c23f857506d5 0x1f1a240c15f0d02 0x1d064728e690eca)) (q (w 0x231e6e28a0514dd 0xdec2f58a050b2d 0x1b143db86e5118e 0x238c0dc87410332) (w 0xc9c23f855d0902 0x1a04473888902be 0xc9e4b7852710de 0x2374424869506d5))) (q (q (w 0xdae336867111d2 0x239c0af83271c0e 0xe04115415f8d02 0x59c07d8d328457) (w 0xde41e2432782ca 0x96402e809886f7 0x10841c084b480bb 0x11fe4458887112a)) (q (w 0x306c52c86351819 0x26e43a686f701fe 0x120621087470f2e 0x36f469c84091aa9) (w 0x225c44d85b51b8a 0x1f46c1888a8a4f 0x1f6c0b585170262 0x7bc20888870636))))) (q (q (q (q (w 0x20742f485eb1a72 0x149c44a83071106 0xc34666830f0f56 0x19cc33688971136) (w 0x360a31ac9f51132 0x17b43ed851700fa 0xc6c0f2816b030e 0x2a3c6ae86a919d6)) (q (w 0x220c40e83810272 0x221c445859f112a 0xc3c3d58527060e 0x225c4fa830d199a) (w 0x19b444d86350ce6 0x37a41d546819132 0x2a7c2018a171556 0x18d42df86650d02))) (q (q (w 0xc3c66687ab0a4e 0x19b444b889b061a 0x226444889f50ce6 0x188c22e84f48a4f) (w 0x1f6c745881c8c6b 0x2e42340c16b030e 0xf423a0cb2d0752 0x13438647478752)) (q (w 0x19245a080c50862 0x594009874b16a6 0x4c456d897d0d22 0x21be5898a3906be) (w 0x14a455485911659 0x14a62958a7f0a6e 0x164623184691635 0x224a444c07d13d9)))) (q (q (q (w 0x231e44c867314da 0x25be1878ab70635 0x226a4e2cbcb1115 0x2b940b249d18222) (w 0x281618d816b13db 0x2c4a536ccdb02c9 0xdda547c67109a6 0xdde28a89ad0a26)) (q (w 0x25f2289c95d0a39 0x180c58c4a9997d2 0x27662da89d89573 0x352a58fc3650739) (w 0xc6c5608a8903c2 0x21f413b825904b6 0x245403e80890fda 0x2c7c28f4b9180e6))) (q (q (w 0x23541ea83d70a3a 0x2c7e03989151722 0x24b42398e2f1379 0x22bc38c88f69723) (w 0x3c45c88621087a 0x20440b5834b11ce 0x2e4625b8337030a 0x10f46a78719115d)) (q (w 0x67c47b86210c3e 0x245425b8b91135a 0x1c661bc818502d6 0x38bc4de845d11cd) (w 0xcdc38c851908c2 0x21f446a83d507ae 0x1fb4408807b00fa 0x2c7c0b58187030a)))))) (q (q (q (q (q (w 0x67a22ec07307b6 0x1c6648a848d1302 0x23da43ec3450cf5 0x20cc3758b1f80ee) (w 0x1bae49680f108ba 0x3fc3f68ce712dd 0x25be0b2816902de 0xc344b78d990d75)) (q (w 0x117425b88f71c5e 0x204428e819f1066 0x1f32375c3db0dd6 0xfcc62d496f922a) (w 0x25bc497851f0942 0x1bac22583db08ba 0x147438c851e8dd7 0x1c6437588e68e33))) (q (q (w 0x22ba375c90507b6 0xb5c5ae8297060e 0x189c58f88e68e33 0x67c38c8897125a) (w 0x25be22e8833125a 0x3c458fc62711cd 0x204438c889712de 0x5ac0c2819f125a)) (q (w 0x3c403b445d88ba 0x241422e86ea80ef 0x1c66183819e88bb 0x2e46310896f80de) (w 0x2fa649584c91061 0x1162606cded0b1d 0x3082615cb051c7e 0x207a610c405093e)))) (q (q (q (w 0x367a62dc8271682 0xc0c6574c219842 0x8ec33285c499cf 0x2cae59586c49a2b) (w 0x1ba699c0ff058d 0x17045084d4d8c42 0xa5c56c4d878342 0x1f4416b87ee9b27)) (q (w 0x35c66b88dda9b33 0xa5c5a4899f0925 0x36de13a8b469b3b 0x124c098899f02d1) (w 0xc8c2c488be9b7b 0x9944e34ded863e 0x15c0384e0780f6 0x147202bc0bb017a))) (q (q (w 0x2632038c9931afa 0x262a05dcdc503d6 0x77c4bb4d7d80f6 0x2a9a0efc21304b2) (w 0xdce08f812306e6 0x2ca2350c0610d41 0x314a24fc499093e 0x283a4bbc2e105be)) (q (w 0x60405e4aa780f6 0x257649c895c9c1b 0x215a5cccb990f8d 0xf943cd4e1784de) (w 0x20ee41d89008f37 0x32ca70ccad11195 0xeb46684cb3867e 0x308e61189a6875b))))) (q (q (q (q (w 0x23221c9c4dd0725 0x281e39d8bcb140e 0x17a668c2130b2d 0x27dc6878cf70cea) (w 0x25f267bc2e105be 0x32dc41b4d619ac2 0x3c40b34e1b9166 0x2f6e1c08bda9c47)) (q (w 0x297401c86751149 0x219c08889da9c4b 0x389e1f48cac90cf 0x38a60c382770635) (w 0xfe434c85570a51 0xca41978b970716 0xc60188a2687f3 0xf5a294cac918a9))) (q (q (w 0x283a1d3c3d9074e 0x2a9234cc9051266 0x1ec71149339436 0x2a963e987f3104a) (w 0x2b2672986731a1d 0x38b61868e23861e 0x27cc0cf81871972 0x38c66a686211973)) (q (w 0x24f21c3c38711a9 0x13aa49ecd5d14ba 0x3b142cf8bf71ad2 0x357449e8d0704ca) (w 0x1cc0fa8b4e89d7 0x70c1388a1304ae 0x278c3c689b109d6 0x3c45d786bb0d7e)))) (q (q (q (w 0x18945408ecd129e 0x204c41a81310c4e 0x19cc45887ef1356 0x67c4f981a50342) (w 0x7d47178b4e89d7 0x9c4509825700e6 0x2c2c42e493d8386 0x3c449e8d5d00f6)) (q (w 0x239c23988af02e6 0x27cc4d588110c4e 0x1fb449681a5033e 0x3534310884f09d6) (w 0x3c42fe44eb9c62 0x19cc73f493d8842 0x34d442e4bf7833e 0x2b4c07886bd1372))) (q (q (w 0x26ac40888e7125a 0x5e448a819f13e6 0x1fb441989ab1022 0x67c3138bf7122a) (w 0x38c46a6884f13e6 0x2192275c62109d6 0x2fde6878ad38cda 0x2cf2687ccb71549)) (q (w 0x20120e6c1cd1dbe 0x21d43fe87f31402 0x1c1c4de4a019032 0x1ec2be87dd0fa2) (w 0x45c2be49bd9402 0x378c597411780f6 0x25cc38381170afb 0xc64165828b137a)))))))) (q (q (q (q (q (q (w 0x2cfc5a1816b030a 0x160c3e78da70bda 0xcdc4bd802f069e 0x100c1ea837907ae) (w 0x321c54f402f93e2 0xbc08bcc2d06ae 0xbe4f8840307ae 0x15f2015c02b022d)) (q (w 0x45e40c84e70e0e 0xb7c18c8c65000d 0x9c08b828b0596 0x357401584f513fa) (w 0x1cc20181cd12f6 0x9e4f8818702d6 0xae0b38d0f1a6d 0x14746018c890739))) (q (q (w 0x73401780271322 0x35344f8840312f6 0x357431386210c4a 0x27c46a6402789d6) (w 0x9a08bc621005f 0x19d43f7402794b6 0xc3444041cd8fca 0x3a74273c30f06af)) (q (w 0x2a04537457d8222 0x206608881f514ba 0x23e24dec1311af9 0x19d473f4a018272) (w 0x204a59ec11100de 0x4c438e8a051c76 0x206459e82831d9a 0x357433a88b1106a)))) (q (q (q (w 0x44467b806f0afa 0x1ec0c087e49033 0x4c438e8a05100e 0x15f4141862711ba) (w 0x13ac452811100de 0x2cf618689f691bb 0x33dc40c882911ba 0x1bc7618e251aba)) (q (w 0xc3c27580270222 0x18942c14819804e 0x27f246ec3d706ce 0xe4e1c983cf1bc2) (w 0x23741c985511579 0x17ac2e080070016 0x100c4bd81111bd6 0x129a1c9c2e105be))) (q (q (w 0x269c5a1863515be 0x26ac08883930632 0x26b218cc40312f6 0x25ec4d3851d15be) (w 0x2aac1d543938806 0xc5c2f585bf0c4a 0x100c4bd89ad153e 0x351a2dfc3931d86)) (q (w 0x23e446d880508e6 0x356447248dd8806 0x10045974c2d8fc2 0x50c3a684b0990f) (w 0x30b66168421190e 0x1ff445089731615 0x18446e8d5d185a 0x2d0447a48dd80e6))))) (q (q (q (q (w 0x25ce6438bf90e9a 0x100434987bd16d1 0x37bc0a184b30e9a 0x300445047bd92e6) (w 0xf541bc87bd1a6e 0xb2c145819711ba 0x42e2018d5d0216 0x42c00480971275)) (q (w 0x17b42cf8b0f04be 0xd8c1a6834f0696 0x12dc599833706ce 0x16fc1948adf153e) (w 0xc641c9816b030e 0x2064201897b1356 0x13ac01381111d86 0x310451088d2804f))) (q (q (w 0x5ac65b86bb133a 0x61c619889f1046 0x13ac76180271aba 0xc3c18687368217) (w 0x9c275810b1d3a 0x65e33688d68217 0x2364310831980de 0x17a085c0270216)) (q (w 0x9c08588cb10ce 0x3532013c4eb1aba 0x373a02fc4eb10ce 0xc3462a8a13054a) (w 0x2b0c18c88d9061e 0x9e467c831b1c52 0x17e02f84eb004e 0x315446c86251b0d)))) (q (q (q (w 0xb7c17282e10632 0x9c13c8cf900be 0xc3c672405f89d6 0x9e467c81170217) (w 0x27c42da8d22822f 0x14a43108a6300de 0x45c0d181a11426 0x45e13c862519f2)) (q (w 0x68c52d85b50a51 0x9a2152c27919f2 0x42c6f58cf90c42 0x100c2f5823b054a) (w 0x33e402f8625022e 0x9e275802704f2 0x9a02fc9f31a99 0xc1c017410b9722))) (q (q (w 0x9a63108027022f 0xb861818ad31171 0x10bc47c83791a05 0x1ec19a8b2d02ce) (w 0x20d449180f10af6 0x217c46187ef1026 0x100c5cb8deb122e 0x1bc18c866d06d6)) (q (w 0x9c31386250c42 0x1502172c10b19f2 0x2054475807b08e6 0xb8417289310fe2) (w 0x6140c3816b062e 0x188403780270c4e 0xd36201897a85cb 0xc14134830705c9)))))) (q (q (q (q (q (w 0x18945318d5d004e 0x189c2bd83aa85cb 0x188418c834f9bd6 0x42c141862504d2) (w 0xc641a788d88633 0x18840378bf70506 0x9a6085862504d2 0xc141728303060e)) (q (w 0x21e413442e5804e 0x9e4183830305c2 0x42c013830505ca 0x1cda134c62100de) (w 0xb84186857d0726 0x1bc1348e9d060a 0x9e310810b004e 0x8ca085c46b0a15))) (q (q (w 0xcbc5cd42338a76 0xb96196857684d3 0x37f218cc671171d 0x19c46da434f8cee) (w 0x13ae0d0854286d7 0x19a2294c2f30da9 0x19b455945418992 0x15de33b8ca48a87)) (q (w 0xb822dfccf912b9 0x25ec5544669860e 0x1ef6201887a8dab 0x2fea194c3290ec1) (w 0x6945fa476183de 0x13b619884ec9033 0x18d2071c36f01c5 0x128424f46358c3e)))) (q (q (q (w 0xfe619883f8893f 0x2dca152c1a10549 0x19c458a48798cde 0x22863398bac90f7) (w 0x30aa064c3210191 0xc8421248dd8896 0x24ee65a8aa4884b 0x8624aec66d1b01)) (q (w 0x5e401a42198cea 0x25ce626819e806b 0xca2552c67316e1 0x19b455c43298662) (w 0x1de0b680769553 0xec2559c6771749 0xb9c00343b18a22 0x3fc5fe400785d6))) (q (q (w 0x16343bb824e9573 0x4e45428d169587 0x229441484eb0072 0x9c186830713ee) (w 0xc3c5d4883b1206 0xeec4768a6312da 0x1894017806f004e 0xe603789f30cea)) (q (w 0x5ac39684011305 0x14040a189d49307 0x2241c0816b078a 0x2c45dd45019306) (w 0xa9405d87b90b2a 0xb742e18307043e 0x2a041868c551426 0x9c1dd82791742))))) (q (q (q (q (w 0xbc037857d0c4a 0x24a428088f8854b 0x2464152887f1d86 0xbc2be89071162) (w 0xbc183802700de 0x30ec32a42dd80be 0x3894481882911da 0xa9408b8ec3114a)) (q (w 0x1bc017867511fe 0xb7401c84b700be 0x17ba017c0270776 0x258c22e40398af6) (w 0x310c3398e9e80bf 0x1fbc33987ec822f 0x20dc03b88ea854b 0x22c216ec931102a))) (q (q (w 0x204c4748d2d127a 0x23ea280c2dd0cda 0x1b6a2bec8f90cda 0x1fba261c4c70986) (w 0x23a22e1c7f10cda 0x5ac3368835130e 0x170c03e86270afa 0x9c017818700de)) (q (w 0x170c03e862705ba 0x614013806f0afa 0xeca43fc02f030e 0x244c42d847301e2) (w 0x3c633982a51022 0x3c42da8a810b29 0x5ac01383c506f2 0x21fc0178187030a)))) (q (q (q (w 0x17c18b8dc481e3 0x61c27d802707b6 0x374a1d9c87f005e 0x3c439684011706) (w 0xecc017816b004e 0x11745ed892681e3 0x3c458f43b39c5e 0x2ea2078c67310ba)) (q (w 0x3c422ecd7b1502 0x21fc01780270776 0x257c03b87f681e3 0x30f2396c84b18a6) (w 0x1dc47a493d984e 0xbe40ff88e5101e 0x12942cf8707151a 0xeec28c8461179e))) (q (w 0x1dc33285ea80ef 0x2a444c9893d07b6 0xac35d86bf133a 0x61c0c2816b004e) (w 0x35741418625005e 0x3c443f830709d6 0x778c4e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026922431410020487),(5,1026919682631073931),(6,1026919682631073939),(7,5387097863744825597981),(14,130868802688602808906743815),(15,70428083376767420421308561),(17,6678473543791827665040),(19,1499214),(21,708166386865460321634450931726),(22,14362001441),(23,16644833463),(24,8634008563437687357575),(26,25577393810344079191474197003519500690074068238353),(28,8892393607402762928297),(31,954875282531164297),(34,128103306305670),(42,126033247002113479417102347),(43,62871669684270893737582728),(44,6494024117452704669832),(45,71636529590043331395698824),(46,62266173752290751940788358),(47,74962255901851660701016143),(49,9298276032309361516649),(50,129207784136843),(52,16616688715103144019930474951534026758),(55,16644497536),(56,128456670359767403364696078),(59,614091104018449925591807238158),(69,1582191371073917348503010435743750),(82,100949475365900790123339790),(83,673512227711312025688995889160),(84,1288077325875019790),(85,203543699298603833271004418297796624095009789440016390),(86,673463562581079987266189926414),(87,1585329197751664657),(90,53199082463660704275710088),(92,109415461452963107158966287),(93,1139543212648169641),(100,2028471242300489109506482273075206),(102,127242468005662085500534803),(103,65289816507438526505361544),(105,10403111050),(107,14832787611),(108,529902416524211924944792240275),(110,69520134529876093897367686),(112,65289853400915678338375816),(113,63173790476717909743943826),(114,576511335945920538),(117,6641602578034282700827),(118,188030850195478),(120,74962071610068903473913870),(121,1085468127054266414),(128,1612398074985767010),(129,576510782230208526),(130,9298240006262598221958),(133,106390195037559124419862560),(134,117659959230615),(135,13577312604388663763017),(136,16980582641),(139,1117024661466521627),(140,15772459210),(144,9335174025162094452920),(147,75264044999739154682732704),(162,1825580289944514897476308764278790),(164,1523867),(165,1026944424327389391),(174,265743168031637526),(175,14362787926),(176,9150593984536695742522),(177,157232310468630),(178,157232310468622),(179,157232310435854),(180,157231907782670),(191,96218610139289),(201,91819019944070),(202,94018043199622),(203,1117005965943611470),(204,3383424),(206,14905419600110310195234),(207,138555110064257),(214,194620672491619),(217,2089335797133173826439968242941962),(223,10846928735012546469894),(224,10847144907794660253702),(226,792726452680319022),(228,15033565217),(230,1117015862554927120),(231,9187298300608306823336),(239,1058448728514699406),(244,123709555024025),(249,122407908650548009959440401),(258,10994520702001000833034),(259,262466865186225998015146319882),(260,10994736881380184383498),(266,1062978716488294539),(268,61149599567608196705159238151102537776),(269,70730646913613845308473515),(270,1053937981860438154),(271,1053944578930204810),(277,4722852930459380867114),(278,15680218877804174196748),(279,1049464069583937707),(281,130304208887976),(283,9298240006267967250602),(286,138554573168781),(290,3288653839),(308,1085496718383653069),(322,1085494517682217105),(324,138546786869273),(326,2028404386284037923462673126735878),(330,121510263619771),(334,11289668611578937106450),(336,102266796671155),(337,100067639189650),(338,1117024658647949328),(349,623996742093032377854448730280),(366,76171477184636089407332366),(368,9298276008673083195521),(370,1121528813467541680),(396,12987070831177165439005),(403,1012721392766761445256486690830),(404,1117025214175879373),(419,12027664488512367419398),(420,12027736546106405347334),(422,132506520920271),(423,12987016787981905428497),(427,9335169517161467412609),(433,132506990485703),(436,7416487435122425118868),(437,12987070831177367224352),(441,564567458592767445992035500180),(442,1085482423054246040),(443,626467785988668796628127457416),(445,1504313881341321230),(451,1135039061318180942),(452,4549806655356813774617112663118893514687528970),(454,132506722107567),(457,1139543211977072800),(462,1026942225639629000),(466,14020606488581077958746),(467,113813212414094),(469,596757829582516449792287637680),(470,13624508557),(472,9335079445721696100561),(473,41210936227032198836663374760921792526),(475,9298240005718076661856),(476,1819518574713471015),(481,1504246261309063238),(482,1504246261309063182),(483,4564077006535383658608659358941318),(484,1504245711217672206),(485,72846414644858892733243558),(504,9298167937122211668057),(505,131951596797985),(507,113259898847265),(508,132506923425997),(509,1026937277300465809),(511,9298244509316563935374),(512,3547423),(517,1026944424327389329),(518,1085492869623087313),(522,1080981022584717456),(524,465523393786755840861655188370248951742470),(525,9150666047630171045977),(530,247614305056154502556540813318),(532,12470404365078758055954),(533,1630433364417503274),(542,616562149537521436536150958209),(544,125909182193688),(546,139104060383445),(547,2007261),(551,487301631484064890391735115939970007236679),(552,932356183070220359),(554,1540279456911474758),(555,1540279456911474710),(556,1540279456911376406),(557,1540278906820018198),(558,76473708761182573151502519),(567,62266542547537541495783446),(573,9298275989428407902297),(575,104580717400733504317603866),(576,12802585372742958669879),(577,2434136767347830231678982132613144),(579,123151745032217),(580,68916704763853643288092819),(584,1121521666105114777),(585,172627285393437),(589,136901010129049),(591,9335110972568892022937),(593,8892141388229699272872),(599,1558296054712647754),(600,1558296054712647706),(601,1558296054712582170),(602,1558295504352788506),(609,122407429003680743806222365),(614,1080943081916342300),(616,123314123386407213708361757),(619,24830951459),(620,2515266406971510306941989988876316),(624,16913268957),(625,114363102224523),(627,1139547060200341633),(628,13651072556336153288754),(630,76473708761182573151494313),(631,3615971714397513334806),(632,12765628834750780792858),(633,1558296054712647739),(634,74962293200719307437891782),(635,626472622171585122908306514120),(636,1134986279256711183),(640,5111781303064100718247206057148430),(642,1058459725644046478),(643,12987084341976316444752),(644,12986944727638820388896),(645,12987084341976316444704),(646,12987084341976316379168),(647,12987052816778052313120),(649,8892344072755133939872),(659,136351656714294),(660,72544182901655031775617067),(661,1859799),(662,130307833077937),(672,37782879876059936313393181),(673,13872514559909296537625),(680,8597119600884155211944),(681,1049465718582927530),(682,128106460790951),(691,13208413748962376736809),(693,2535600816102142132265419658395682),(694,13282160193960348811304),(695,13282196226605859799080),(697,76473450461725696653500592),(699,15200626076826045120544),(702,138555109154906),(703,1117024664621465768),(704,1080992019110232232),(705,1117020816129196200),(707,7708172342585058639872490431930394),(712,123314123386405015691821122),(721,153825742750172195952898288667683769876514),(723,123709554401361),(725,9298244509318241714379),(728,4103505916690493054526937070523963172245274690),(729,13429788193594314162220),(734,70372703944730),(735,132505983983792),(737,1135043455203942416),(738,1135037413930541228),(739,1135039063399170220),(741,9298240006267967332527),(760,1085495068377850032),(766,3394610782212584636438),(774,2535600817311215543840439949131810),(775,7969822201690503454870),(776,13724936103172250435636),(778,72846340947973834312122568),(779,227808473500905415388657041433),(780,1139547061006074068),(781,16913440980),(793,9335137998015013798062),(794,8892384605152250298575),(798,3948017612972643278895),(799,1085492868750647503),(801,2974031),(803,96768768655403),(804,12765561280206010277917),(810,3394610777814538207261),(815,1058448728716075162),(817,891425031574052344718489354278),(820,1116995523469181057),(821,3473536),(828,14905550244087023403104),(829,14351864145614343323654),(830,8486466158039661658246),(831,14499438098204019736582),(832,86446497957022803459268662),(833,14315123789751604543522),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,70376529477682),(838,529900599740840194487447896078),(839,1616823056242884630),(840,3514655),(841,3547451),(842,136905372278944),(843,14499591230488700059682),(844,39881383564145352704094190535471972366),(845,14794739135668052885538),(846,4722830383870988599310),(847,138553498501153),(848,14027415695),(849,3481873),(850,3514641),(851,3547409),(852,9335137971074227364009),(854,3449113),(855,1734183115005916004366),(857,3416349),(858,3514653),(859,13651153631025050607666),(860,240188176272914188368324329497),(864,9335137998013806002377),(865,101166412406929),(866,3539072),(867,3187015),(868,3186987),(869,14647165200672710262850),(870,1058448728581857446),(873,3318087),(874,9150670557827942711496),(876,1932092074401251350),(877,14942313105852063088706),(880,1771099123350495215630),(882,3547439),(884,3186995),(885,8855157802246981025873),(886,72846193360509896332935321),(887,1116992771535577142),(888,3449143),(891,3547447),(892,74961665921321318558793817),(893,13355924651156800397354),(894,4612231004014038630429),(895,2744635),(899,483355),(900,1035926881885814886),(901,1080944184179867760),(902,2028448957264014187361744988487686),(903,80273610948636),(904,1116972981198831736),(905,1053941280395296874),(906,1288077325875019802),(907,74961702814824861019668632),(908,136355549503617),(910,391845605993062425),(912,262473514573395310948597170186),(913,1085481319381712967),(914,32342160285476293196767246),(915,2810191),(916,132505983885488),(917,3514703),(918,64684172951960701371359246),(919,3187027),(921,1085497816351416480),(923,927840490828922958),(924,117657945169943),(925,3514711),(927,916151798998420677817390448690),(928,70730646945142892467445960),(929,12322934004626561294353),(930,3357699275268341104669),(931,995409880751382726),(933,3514715),(935,111838108835818465202454612),(936,563003285842886688),(938,1135043453593067613),(939,3514721),(940,8633913996085943459883),(941,563003285842878538),(943,1010270902270517678032560750642),(944,76171219020328988810092713),(945,2941243),(946,3449191),(947,265742617134972950),(948,3570125033381328601697597996531791),(954,37783101309053563839307802),(955,2973999),(956,32342381650910976496230442),(961,307042983687456028022492430370),(962,576509136654090295),(964,136900943093920),(965,71032804631086303169601739),(966,3481969),(967,14942272563556993163270),(968,1080977166776877137),(969,109412398870107956041179215),(970,287233222569890881542723854378),(971,3449203),(973,4612194984015663063088),(975,102816485294234),(978,563003285842821152),(980,123709555286161),(981,819754099772031030),(982,544988887400448032),(983,123708548259985),(984,2066283055127843782678),(985,122408203798455938494070850),(986,114363102478407),(988,1139543212648112304),(989,4722929491653046231119),(990,614091105937177056826095231183),(992,508960090381549647),(993,132502963200105),(994,1292565532004139034),(995,3440768),(996,626470506330030859575153508513),(997,3394610777814538207258),(998,9335174022963675136160),(999,623996742093032377856596467912),(1003,623996742093032377856596476104),(1019,810742502202212376),(1025,68727597858924),(1036,76473450479738445022986409),(1037,792729753027223687),(1052,6715006688437075263513),(1053,1053968771675086944),(1055,72846451628415734097707150),(1057,837768498281513018),(1059,15033171995),(1060,136905372737697),(1061,963869287847886934),(1063,1117024662808698958),(1064,1117024664687747178),(1065,129207985717422),(1067,1026919683100868776),(1068,932356186829086859),(1070,136355549028442),(1072,8892357587952867737753),(1074,1135006073687965820),(1075,1085490669324083278),(1076,8486322025257252274310),(1078,262466865186225991416331493382),(1079,21269676413707195406322908919482286109),(1080,896312544523829383),(1081,8633913992245169733770),(1082,3247018808625516978190),(1083,75264524660127665212891353),(1084,563013732679901276),(1085,563003285641101341),(1086,963148483613934191257938182154),(1087,138555109597345),(1088,9150593965844059193473),(1092,2951834876848168452113),(1104,544997684231667760),(1116,136351992578168),(1123,931005871429744064899861381174),(1134,1540331134025130054),(1177,14020660526279048437867),(1178,196819561537603),(1179,136354475286618),(1180,125359158403281),(1181,10552501464054668582940),(1183,2941231),(1184,9150621011627119288416),(1185,9150621011629736509529),(1186,7140022271288023457899419850735648),(1187,1288079525166710806),(1188,783720353071489158),(1189,10551947485560669921312),(1190,3449209),(1191,1117024664419311718),(1192,1008908577555570715),(1193,12987084341976047943712),(1194,5132063720829625326874743373750480),(1195,126456320278555),(1196,8633918497494601515146),(1197,576527280542253112),(1198,208915598876780),(1199,98967590600732),(1200,576514084523606048),(1202,626470506145563418837789630671),(1203,3481959),(1204,576519583088295974),(1205,1035907085977903119),(1206,1139547061341618381),(1207,136355549503671),(1208,1288079523153321998),(1209,1135039059909247105),(1210,172629432950834),(1211,101717107900506),(1212,11142297321521979711530),(1213,16175112400),(1214,3506304),(1215,932341891634348167),(1216,9335079445721964552407),(1218,136900540366993),(1220,96768768655499),(1221,1771099123350495248398),(1222,1139543212648366288),(1223,104581381609634144050708571),(1224,1085491219751624864),(1225,3481935),(1226,132503500562592),(1227,1085491219751575712),(1228,255041945181199821217651351566),(1229,2842939),(1230,3416379),(1231,2580767),(1232,1715922041670549530),(1233,10552654602935211065435),(1234,2028448957264014187371642338213922),(1235,9335079445721628926112),(1236,1040449725382910154),(1237,1139536065151492249),(1238,1139536065151606984),(1239,9335137994166656237728),(1240,3481903),(1241,1396217593001721878),(1242,1292563883072208918),(1243,16980418780),(1244,3449175),(1245,1558384023898275918),(1246,17833426938439130822189073),(1247,1292563883072307222),(1248,594280738806801738289658585130),(1249,8486322008206566809616),(1250,12618392649933865271318),(1251,4722830383871055749134),(1252,2089306092919755649107823954173966),(1253,1396148323769171990),(1254,9150593984536427307062),(1255,3416445),(1256,1121528810581229622),(1257,68008792688825782694953014),(1258,32342160285471891928596494),(1259,14315123807345938333762),(1260,9335137998013403193519),(1261,1135030265225158734),(1262,896344759624742151614636867626),(1263,2176963526167573512214),(1264,172627285434394),(1265,3416411),(1266,2842967),(1267,968388282987126926),(1268,9298172437973059895374),(1269,9335137992517120303182),(1270,265735469906739214),(1271,2951834874649145196561),(1272,138555109933185),(1273,136355549806721),(1274,1117015865105063990),(1275,1008905284121591904),(1276,1135039057694302232),(1277,14832279698),(1278,7674777888649368436870),(1279,10551947485560401297437),(1280,1116958682245210139),(1281,8154433759264942268552),(1282,6789194485097944006670),(1283,15828342356412694454294),(1284,8855473083357954695207),(1285,13208413754460270542886),(1286,1117019166458519654),(1287,1771099121151471960078),(1288,9150670557827942449320),(1289,100617059377294),(1290,70370891841550),(1291,132505715417264),(1292,138554573062273),(1293,16913268829),(1294,1135039063399211180),(1295,23878351220449002249256985),(1296,1414189110826229786),(1297,576511335945879578),(1298,32342566073298122984210458),(1299,1053956125546889354),(1300,76171219020309195453202601),(1301,968388282986643591),(1302,208915598876764),(1303,1035927975893524519),(1304,138550948864172),(1305,576527279736946744),(1306,113812742193233),(1307,1135037413930401964),(1308,576514084792107040),(1309,123709555318944),(1310,2028404384168011861222355525255174),(1311,2170465435547780508135207559380998),(1312,8892375592454631850127),(1313,3416435),(1314,70729761343734287173943310),(1315,8053899350),(1316,8633913992795529773222),(1317,75264229273503114548084790),(1318,172627285434410),(1319,265742617403506710),(1320,1134990677102207000),(1321,1058470171071824010),(1322,68727597629496),(1323,3947868971642804027406),(1324,1396148323836420118),(1325,16912957609),(1326,9150639005139001606187),(1327,132506990731433),(1328,13208332681418425950255),(1329,1884387),(1330,14020088509751603503133),(1331,1711498159119638644),(1332,9298239976027773534337),(1333,911198831170329051800814698543),(1334,70370891874318),(1335,1139543212648317098),(1336,1058448728581857422),(1337,1008908577555275827),(1338,1288061931168702486),(1339,2176968032516785356826),(1340,1139543212648267957),(1341,16710811702),(1342,1666385743700254775),(1343,2040035),(1344,1859767),(1345,3481963),(1347,139104060407989),(1348,11745468558),(1349,96218677321870),(1351,563003285104230429),(1352,3416427),(1353,576491542320398358),(1354,576519580135342127),(1355,1085497268072218825),(1356,576509136654090262),(1357,132506722107441),(1358,3408000),(1359,1085491220020134095),(1360,1666400588180938805),(1361,4280086028447740739658),(1362,544997684231733304),(1363,1771099121151471960081),(1364,68727597793372),(1365,1026944424662982860),(1366,1085497267669557424),(1367,1121521666642092236),(1368,8412710712440176369806),(1369,508960090113040416),(1370,1072112596985051201050039861270),(1371,101716369547318),(1372,12618036865013211848759),(1373,138554573168849),(1374,1085491219147604166),(1375,12349341745),(1376,12148146336),(1377,32644945066118975328665614),(1378,12349448352),(1379,123709823721632),(1380,9150666023438097121409),(1381,1013430876330262673),(1382,819734300642893839),(1383,819750799357165583),(1384,576504186167099414),(1386,4169319985712998858769),(1387,123709823754385),(1388,576493191252230170),(1389,70370891874326),(1390,940939013525417482114432458781),(1392,8154420235271450837128),(1393,2028466290842674116885172300431366),(1394,157783878352922),(1395,8412557567510642426009),(1396,3209985700644520198158),(1397,132506990739625),(1398,13356005721448725102666),(1399,1121528813870252208),(1400,1026944424662892697),(1401,92919471218833),(1402,12765628834750780792861),(1403,38690238400125353480118301),(1404,100059182276633),(1405,846849518089044367295929499720),(1406,12765709902292852490266),(1407,563012083009781840),(1408,900821639964467334),(1409,262466865186225991416331452422),(1410,1540281106246066246),(1411,596758433233548811791408177292),(1412,70376529608786),(1413,3357703786013250494478),(1414,101166412464273),(1416,963853889651286044),(1417,576514084792041504),(1419,1049465169229701254),(1420,576529479565672540),(1421,15052993570294320398402),(1422,96768365953161),(1423,131953677172822),(1424,544999334170386520),(1425,1288059731944095769),(1426,114363102478471),(1427,10737885233),(1428,76473708734157127096631496),(1429,576490992228941846),(1430,8486466158589753508040),(1431,157234122457102),(1432,4665414777546231610184400822984736),(1433,1053956675907190982),(1434,130307229155533),(1435,13208413754460270772294),(1436,8389599324),(1437,70372704010266),(1438,1139533862571147360),(1439,581901340111485295569820836040),(1441,123709354016928),(1442,7302553858654636807934968194465862),(1443,1040428282691272873),(1444,1288061932712206361),(1445,102816552386614),(1446,1062978719843991756),(1447,265735469504053262),(1448,576487143736950822),(1449,4722803382066446860314),(1450,1121528814205984976),(1451,1288072926284955665),(1452,9298240006267967611082),(1453,238053864243226),(1454,2066283061724913541134),(1455,386577386038278509654456906192164514570246),(1456,70372704051226),(1457,16617114724944771795730637837180223498),(1458,12765709907790410670109),(1459,70730646913613844503167147),(1461,1062978719844114637),(1462,1288072926284922897),(1463,11585672299652529979439),(1466,1085491220020060320),(1467,86445796998753055089745952),(1468,138555109933152),(1469,4169319983513774276625),(1470,264950301641537240492568870991),(1471,11342651537),(1472,1085496718383251629),(1473,1288079523354746894),(1474,70372703862798),(1475,157242645282838),(1476,70729023428980979902242951),(1477,10552375358860546015254),(1478,968388282986668167),(1481,10552465453942837608470),(1482,14020102025497214083123),(1483,1085496717980852429),(1484,576517933821083686),(1486,842269349062525062),(1487,1562779309213696025),(1489,2028466291749552967052931537059858),(1491,4464503924086947323918),(1492,9335137998015013961932),(1493,576504185160417297),(1495,1288077323928805393),(1496,576510784042172438),(1497,269902967976462551764787347462),(1498,4722929491653046165533),(1499,8855265913380808163472),(1500,31131869213123432084062222),(1502,98416425255046),(1503,8412728721890614706329),(1504,2068998919981883390543564107759622),(1505,1558314196654506013),(1506,247605539200129040543652315146),(1507,842273197621723275),(1508,4722848418613416312911),(1509,1540281106246066198),(1510,132506722107537),(1512,96768432914478),(1513,12322934001327489499150),(1514,14020088512500718198876),(1515,1026919682966675598),(1516,222108463186019),(1518,132503500488849),(1519,1396148323836420134),(1520,12215279762),(1521,842273197286178962),(1522,1139543212648243401),(1523,8892357587952868163744),(1524,1135035756072116315),(1525,8892357587952868188320),(1526,96768164479022),(1527,3947868970543292301326),(1528,1612416766616059942),(1529,8634085135073625366571),(1531,9298276004824792498305),(1535,114363101438023),(1537,8486479672687237652682),(1538,8486322025807343861928),(1539,1053942375476846643),(1540,2089306092920087690501150726103057),(1541,8855274904080005603375),(1542,576519582752784426),(1543,112443752373287389384835154),(1544,247614002861602096447494873094),(1545,126451018653786),(1546,8597218666330316988586),(1547,1062978720112394410),(1548,8486340027006814183466),(1549,1540279456911474743),(1550,1135039063265132714),(1551,8486511180284925698087),(1552,68917073685223766291062929),(1553,9335174022963675127968),(1554,5132029055486136986701179913887948),(1556,1049465171377447046),(1559,9187505471139035340972),(1560,129207784546474),(1561,113259361722383),(1562,12322888959833724805134),(1563,1292583676697788442),(1564,1085491218744606873),(1567,927843780974043151),(1568,113262180548635),(1569,131953878499355),(1570,1062978719844016334),(1571,1085496717980573866),(1572,13577366650333306880080),(1573,12987016787981905813536),(1575,163425616307353245215308726278),(1576,1026919682966675591),(1577,98967590600794),(1578,8412526042313250930856),(1579,819708464736944157),(1580,9298244509318241452204),(1581,1558347731826196508),(1582,101716571013289),(1583,833262149740863630),(1584,1080977166776803345),(1585,138544975421531),(1586,9150670557278186635437),(1587,68727597703197),(1588,123157785321530),(1589,1139543212648366256),(1590,1035929631335964806),(1591,12322906976431257542726),(1592,8744783635362990448843),(1593,16912228445),(1594,1134986279055695888),(1595,8892344074954157195424),(1596,1135030815652741280),(1597,7600878270131204579382),(1598,1035927977034801206),(1599,1026923531257372819),(1600,8670987641421523443850),(1601,1058470170803527855),(1602,8892389114797312303264),(1604,138553566240928),(1605,136901010202784),(1606,819723857899733021),(1607,123705796304985),(1608,623994626140594960057253593254),(1609,1085496717980590253),(1610,3800295021801906585622),(1611,1711436585998442525),(1612,70730683680984159992774825),(1613,1053944579802652841),(1614,13577348635934797389872),(1615,1121528814205984944),(1616,96768768688143),(1617,8892357587952868196564),(1619,16711630934),(1620,106390194929469433955590176),(1621,1013423729169260689),(1622,1504246261309030414),(1623,1026923531458674856),(1624,83568655515672),(1625,12618036867212570648598),(1626,10201727009),(1627,1288061931168702478),(1628,1117024661265326209),(1629,1771099123350495215633),(1630,9298212923638247186507),(1631,7896134288640320413774),(1632,1711436585662947419),(1633,11142090152090762821673),(1634,544988887400505424),(1635,1085491219280551951),(1636,128104850071694),(1637,76171514199766510232502441),(1638,1085467577835462710),(1639,8855364996965891448886),(1640,1062978719843836079),(1641,8412728725739174199456),(1642,927841582420713487),(1643,83568722632727),(1644,16175136941),(1645,2351232),(1646,9298280541963685331113),(1647,70370489188366),(1648,1612347497450889254),(1649,1878086262939410514),(1651,125356876333224),(1652,1035926882221416550),(1653,8744810635517526139046),(1654,9335137996365410992304),(1655,50180385245266858240042181398203031566),(1656,68727060914268),(1657,96768767614991),(1658,15772459214),(1660,16175112368),(1661,9298194954321929101383),(1662,4722848400468722704410),(1663,579425459516324627911827079302),(1664,96768433111086),(1666,1558295504688332826),(1667,8707921672960638042284),(1668,391845606865551386),(1669,3088512),(1670,1288072927291588630),(1672,916151800548483178192161341490),(1673,12618581870388051640342),(1674,15906717917),(1675,13355924648408021327914),(1676,1117021358502240355),(1677,1269895),(1678,1058442681200779430),(1679,106390084321065885076029457),(1680,1026923531190263976),(1681,72846488553454369823391887),(1682,1666395640378908759),(1683,9298276004824792498293),(1684,124806650757288),(1685,1135039055613829232),(1687,113643749955257346237980728),(1688,1540348726412509251),(1689,1396163716932059174),(1690,12618117932005862875158),(1691,963872585039691799),(1692,1085497267669557417),(1693,127005338452137),(1694,71032730772026571004960902),(1695,1058472918575866025),(1696,123707407597721),(1697,123706870669465),(1698,9187523507530797351073),(1700,121509860958346),(1701,1026919682631098536),(1703,117659959230487),(1704,8486430115490425069607),(1705,8486186851289478258711),(1706,9335137998015282397388),(1707,15385066493217537122333),(1709,810742502202146832),(1710,1425454),(1711,136905037275306),(1712,576510784042172430),(1713,9150620988537844391975),(1714,1085495067438088337),(1715,1396163716999208998),(1717,93469629595694),(1718,15827788350986566361114),(1719,1008919572671488015),(1720,4612095891077146583065),(1721,14942159963120948363279),(1722,15828315339213513621526),(1723,626470506366924347722505592992),(1724,12359863514973929152534),(1727,122408351372412926619615298),(1729,557138303620693416452831789070),(1730,123315045737123898500644930),(1731,9335169526511208628397),(1732,1288055334098911249),(1733,123617129618052973334986786),(1734,1914089222441812010),(1735,247607957310063223079140941863),(1736,1558296054712688666),(1737,576493191587774490),(1738,27202970889757340920266758),(1739,14351864159359312551942),(1740,9150269686871960772624),(1741,1085497267669303441),(1742,32439284244505),(1743,1013428677307007121),(1744,78623671582742),(1745,517250467903359840127279935138233382764578),(1746,96768768655375),(1747,132506722099345),(1748,96768768688167),(1749,4169446095851568209937),(1750,792729753094307879),(1751,75264635327079109363335352),(1752,157783878459418),(1753,2891904),(1755,1085494515534741673),(1756,14351864157160289263626),(1757,8412728726838752960665),(1758,265739867751890958),(1759,68727597654045),(1760,96768767647783),(1761,8412728728488490205391),(1762,1139543212648169648),(1763,576508584750481434),(1764,1010267275345448851108805279782),(1765,9187564041576979857568),(1766,1026944424863801489),(1768,1085497264984948905),(1770,7018560560291902968519433935601686),(1771,13872496542763753201720),(1772,113263389532303),(1773,1288079524898250777),(1774,2744448),(1775,67133518578305132504567109716080394274),(1776,123709823770769),(1777,157783878418458),(1778,1085497266461343889),(1779,9335079445721964486801),(1780,1085494517749383337),(1781,1085495068646301872),(1782,199027308986435),(1784,68727262290027),(1785,623997044324275582642374926505),(1786,932341341543014539),(1787,108202661326189092844003375),(1788,136905372786861),(1789,1558314196654546973),(1791,932341341542989959),(1792,1139536065151049873),(1793,1000289707918863523600560095266),(1794,8412526041763293757582),(1795,4722875446256078282769),(1796,122407096840666035289022479),(1797,1116946039942357079),(1798,7674638252319962136712),(1799,1121528812259319953),(1800,1288168041557753903),(1801,138546787082267),(1802,896373164474025087224644976666),(1803,72846193157825370428661928),(1804,67707446533491134134747158),(1805,10552672619530864033806),(1806,1026919682631073947),(1807,1080943082922696719),(1808,1139533863577780320),(1809,9335169525958097305729),(1810,74962034901242087692312619),(1811,12322933991431280402446),(1812,123707407589521),(1813,1134986277444886544),(1814,1139547061274083457),(1815,16107044891),(1820,4280054500499422371866),(1823,117659958722583),(1827,1062978719843836077),(1828,76169041687463665823301664),(1829,837769592356388891),(1830,166029410197518),(1833,1080962878159519856),(1834,13651032017342168522807),(1835,594245071879327059109264850984),(1836,1135039612953886896),(1837,1135035756072149085),(1838,265743168031735834),(1843,102261091418145),(1844,13208350699117684908079),(1845,12766142253354638237725),(1847,1053910490579599466),(1852,7626800101776549144912080545464376),(1853,16980402344),(1858,8855491099955487432747),(1859,132503500431505),(1860,927843781712404495),(1868,10201341985),(1869,1139543212648358057),(1870,132503433453728),(1871,136351925075995),(1872,1135020362305347662),(1877,8892393606851329269912),(1879,9298240005716868702286),(1885,9298239930392738668623),(1887,76473450479738993033724076),(1888,9335137998015282233518),(1889,9335137998012329418926),(1893,9298212957725321977899),(1894,12281905238),(1900,1135039612953878697),(1902,12482723867)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc313830d0e59 0x21fc0178185061e 0x1dc1d9885c80ef 0x13ec013867301e2) (w 0x167203bc02f02d6 0x214456a83791502 0x1fbc013892d1b56 0x22c417c81f5030e)) (q (w 0x1aec4ce887f060e 0x20d4099816b1706 0x3c603b88f9005e 0x21fc01383bb08b9) (w 0xf8c26143b3805e 0x4cc1c089d51112 0xf8c1d9892887c7 0x23e407885c90cf2))) (q (q (w 0x230c48b88350fde 0x5ac27d802700ee 0x21fc327802f030e 0x72c6c3407780de) (w 0x284c1868c5504b6 0x1f9c03782a504f2 0x1cc044807d0fb2 0x9c0c3887f00ee)) (q (w 0xc3c0794077805e 0x3c603b85c3054a 0x3c465c8a8901e5 0x9c044807d1aba) (w 0x356a078c07300ee 0x3c403741cb80fa 0x3b0c31e871281e3 0x19a45fb84b71086)))) (q (q (q (w 0x3a74013806f0a3a 0x25dc560802f0822 0x3cc11f82870636 0x8ec58343b380ee) (w 0xc6c17183b30472 0x1dc0178411050e 0xb8e11d85ea8473 0x19b445943b384fa)) (q (w 0x189450843e39162 0x1dc74e827d0476 0x384c336883488bb 0x8a252c57d0272) (w 0x237c0d940238592 0x2f2c126829b11c6 0x26e44d88d3112ea 0x1af435f8461133a))) (q (q (w 0xf1c0fb81fd0d76 0x39c0838b4f02d2 0x189c31280230596 0x3cc11c80f1005e) (w 0xacc16f82a70afa 0x2fdc560825f055e 0x3a7417083e3094a 0x8e037845d00ee)) (q (w 0x3c465a86270a01 0x3a74170857d0472 0x8c037845d00ee 0x1c0c25b80708047) (w 0xe040ff82f90caa 0x210c75f81390e26 0x314c694895f060e 0x3c40178023061a))))) (q (q (q (q (w 0x1174079823f1d3a 0x209a011c02700ee 0x8c4b7407182de 0x23dc05288f280ef) (w 0x20ca078c8db0fc6 0x22c2079c8350ce6 0x3b32083c8af0ce6 0xa943398b7b067e)) (q (w 0x18944a780f30272 0x1dc0138cb9020e 0x8e6037802310ba 0x5bc4f7833f163d) (w 0x253c0798139054a 0x32e402f81070c4a 0x1dc013802f09f6 0x8e4037802310ba))) (q (q (w 0x19bc41940238c42 0x1c9c22c4027906e 0x249403f8cfb014a 0xeec33787f111d6) (w 0x17e0448a56805f 0x2e62037c18717b9 0x201a03bc9011076 0x2d3211cce99090e)) (q (w 0x8dc12c42af8b8e 0x17ac11785e6846f 0x8be61885b7188a 0xace40280ef1115) (w 0x241c16b80ef1525 0x263c47d42c9900e 0xb26164888c8597 0x23e216fc70713d9)))) (q (q (q (w 0x83460242e185ae 0x2cbc76e8164841b 0x121e07786ae88bb 0x13ae00280090131) (w 0x23ea280c1331039 0xf9c58945c7997a 0x12f443c43e782ee 0x19e625f886e8c7b)) (q (w 0x2512117c22f1751 0x190c1e2472d9b66 0x1f6604488d48c87 0x3aba13ac2751c2d) (w 0x21be2ee85d707ca 0x21fe2ca82330b39 0x222636a848b0a31 0x224a471c1af1395))) (q (q (w 0x6e46b548eb81fe 0x104067493d835e 0x110c49c86148083 0x1856011815e8887) (w 0x248249cc3e5115d 0x23aa4a2c8d51332 0x115c22a8c1b18f6 0x254c1f08d8492c7)) (q (w 0x317408f496f8a16 0x35606a80d105fa 0x32aa4bac6031be1 0xa5c37e49779842) (w 0x3e007870e8dfb 0xc346ad816f12bd 0x2bc402089ac8e1f 0x136c0d181a505d6)))))) (q (q (q (q (q (w 0xc3c387404189ba 0x1602387ccb50082 0x22521b6c36d0bca 0x225c40e87db1b56) (w 0x230c2d189288b03 0x157c2b1856110be 0x168e2ee85db0a62 0x179630f862102bd)) (q (w 0x31224c1c3810789 0x1846a449878b42 0x263e0e5873680c3 0x26b24e5c82d1359) (w 0x1c1c76e49d59152 0x1fac0b7883093db 0xa0401f805693df 0x15e61b8162807f))) (q (q (w 0x23cc47c833f166d 0x221c5ab87da867f 0x2b6c4be80ff0d22 0x295e1418de89427) (w 0x2c22540c3db0a41 0x392c4454a85835a 0x2b4e6648d5c951b 0x236c19f8c1311e9)) (q (w 0x236e0c28c38867f 0x2aaa56ac849004d 0x113c2a34adf84d2 0xb5c011881c889f) (w 0xd140de854c960f 0x2f2c4f28648837b 0x2c1c3f946498842 0x1f943388bb4960f)))) (q (q (q (w 0x1a541818d5a961f 0x170c33787ed060a 0x2d9258ac64f176a 0x6143e88133173e) (w 0x8c3ed8b0f162a 0x2bdc2b885c2961f 0x17ac2f6859f182a 0x964039898307b6)) (q (w 0x1fb43a482791326 0x7fc3ba84f11aba 0x1f742a0813903ea 0xe043278023161e) (w 0x187459f45718992 0x16223bac497093a 0x15221cbc3970742 0x22aa57bc1dd03a6))) (q (q (w 0x2252587c8ad0a4a 0x1dcc2b74b1598fa 0x82636b82088adf 0x1b5e2da8b6b1751) (w 0x345c02783430e19 0xe5c1ac8427083a 0x2f2429284f10792 0x2a0c4c983811306)) (q (w 0xe5e4be874b0cd6 0x1076210848109e5 0x18421c7c38f10b1 0x60c6cf44818f46) (w 0x4062ae81008307 0x13ce21081430969 0x15fc2c183711321 0x23bc69288de8aff))))) (q (q (q (q (w 0x1fc2308c5350a5e 0x1ade3f187ef0d6e 0x1c364be89611ae9 0xebe1d783a91649) (w 0x1e8e33a86711cdd 0x24e001809301b9 0x368c26584750f81 0x1e9c31c87b705a2)) (q (w 0xaa46ef40dd8332 0x16842d7856b10b3 0x7742b48d7f0cae 0x205c4158b210c72) (w 0x1e9c26586031042 0x1f1c3cb81990f6e 0x362c40e48df8ce6 0x361432b85af0046))) (q (q (w 0x6643db88df08f2 0x19cc41088171056 0x295441a48df8c06 0x1d3c6f881ac963f) (w 0x1e9c69787c70f2e 0x275c3ae872f0332 0x2c7c23584791afe 0x318c26584cf11be)) (q (w 0x193c33988211056 0x1d3e41488350c06 0x1d3c415cb391069 0x209c260856a8e9f) (w 0xb4432b8821102e 0x146c2308a550c72 0x6643db87a7096e 0x207430181850ce6)))) (q (q (q (w 0x20d4415874f0046 0x34bc311882e9043 0x180c33981990f4e 0x29543f98473104a) (w 0x208641a8821160e 0x146a412c9e50961 0x147a415c51d1b76 0x3bc4a348df891a)) (q (w 0x1f8c2b887d2928f 0x1d743048a848ae3 0xe0c1c0868515c6 0x2a1618b8d2093cb) (w 0x29c413c8a63046d 0x188c6a742378426 0xc140f78c5495c7 0x2c1e67c831b1582))) (q (q (w 0x20d258fc6230c29 0x6442c54a019402 0xb5c50f4191831a 0x2d5e03d86ae9683) (w 0xd601a84370235 0x3bc59182d7137d 0x10de0b78d888237 0x26fe28d8ad7155d)) (q (w 0x7a25b4c2651975 0x33bc4de4b6b8942 0x2dc665b86bf1362 0x19ac50a8a830171) (w 0x144e28989908173 0x12d25b9cc770a39 0x1d2c09e8adb018a 0xb5c1624b7b92fa))))))) (q (q (q (q (q (q (w 0x2e3e2ac8c929707 0x124e249899f196d 0x894024806d040d 0x278c0a982f90966) (w 0x2a3a024c6b3133a 0x614415415387ca 0x896558851e840f 0x2922415c2311809)) (q (w 0x37525c8c1a103ca 0x289a211c42301f2 0xf5a033c3d900ce 0x17b42aac25b0aaa) (w 0xa458b8a409733 0x1b363668a711906 0x10242018dd90b31 0x153e2f485eb0a9e))) (q (q (w 0x197a2ccc185177d 0xf5c3e44a418516 0x2f9412883671946 0xcac6e28a6f131a) (w 0x1f262f08c1486cf 0x17fa4c6c17316d9 0x19ec3658293083e 0x16cc3c1877f0f02)) (q (w 0x5c11481db0b9a 0x93c5a8835d009a 0x259c36286e519c2 0xe6c54e8a430cd6) (w 0x28b2149c525181a 0x2944590414d829a 0xe6e409880b1652 0x11841c589a9101a)))) (q (q (q (w 0x12144058aab0916 0x2cda20fc801091a 0x19cc33589670f6a 0x121440588010296) (w 0x200a2d9c48d1026 0x1b5440a859f0c06 0x13de409880b09ee 0x168c12f82411a01)) (q (w 0x7d411381af06b2 0x30342a48b370b12 0x1e1c4b38a83089e 0x19ac303860506f2) (w 0x157c59085b30332 0x149427b88110ce6 0x11842258809101a 0xe5424688130916))) (q (q (w 0x202c400814b1556 0x906311880f090a 0x2042227c3290f79 0xe2c4d4844f083e) (w 0x1234400814b0482 0x906242880b1556 0x121424584610735 0x22221cdc48d101a)) (q (w 0x204420683290b6e 0x202c555848d0736 0x342c31c4329890a 0x2ca440a86030cda) (w 0x1234409848b08c2 0x121455582690aba 0x1b6c42c439b9016 0x195c26085af0ad6))))) (q (q (q (q (w 0x20243ff87f50cb2 0x1e5c0cc87b70c06 0x15a40ee86730f8e 0x6643d38639100a) (w 0xe54230860314aa 0x14fc2c2880b1556 0x123440986730652 0x2052194c39b1022)) (q (w 0x123424283291652 0x2aa2194c48b1016 0xc1c40a439b8992 0x11845908603083f) (w 0x203424688131022 0x7ec2c5444f8c46 0xcec58d86890b4a 0x2bdc3028a83166e))) (q (q (w 0x2c843358765055a 0x113c3fe87c71466 0x2044339855f0a4a 0x118440487ff0fea) (w 0x203c4058aab072a 0x188c40682410652 0x2552194c48d1026 0xca4206848d0c46)) (q (w 0x271a19dc80b090a 0x97c13c87f900fe 0x17ba227c0230ff6 0x15743e8844f14ce) (w 0x1edc166863900de 0x11840cc895b0f4e 0x1034311880d0482 0x19b440584850652)))) (q (q (q (w 0x1234409833b102a 0x204c19d88150c06 0x180c4094241891a 0xcee13c8e588653) (w 0x19643f984c91009 0x204c33681990f6e 0xca630f88150652 0x2bd2227cddd18dd)) (q (w 0x167c2c4877b0e96 0x14943f984b706c6 0x1b044078381101a 0x2014400840d135a) (w 0xca440582411946 0x61c275893c86c7 0x18b40fa89670a92 0x2a8c3bc8bc90e92))) (q (q (w 0x149420b842d095e 0x2db43e844178702 0x5ac3a68401030e 0x105c22f80e715ea) (w 0x2004360880f06c6 0x12dc206880d135e 0x328c3f98805135a 0x204c194880b0482)) (q (w 0xd8e2258cb10c3e 0x97c3fc81331315 0x1ee41b3807303ea 0x13d41eb85b50b2e) (w 0x1fcc30f83630696 0x103465189ad100a 0x202c19489af02d6 0x1fca1b1ca630482)))))) (q (q (q (q (q (w 0x2ea44078d830266 0x202c4d7816b100a 0x1f4403e832f14c6 0x2a7c40085190822) (w 0x904194836309b6 0x14943c943298c46 0x261c2d38bd486c7 0x6643c387b7083e)) (q (w 0x157c3398241101e 0x20444098623101a 0x381c3fc43678652 0x20341b383070b96) (w 0x8c3fd86230a56 0xca440888130ce6 0x26b459c881486cf 0x61c3d4851b096e))) (q (q (w 0x1f4220bc2411016 0x187c409841706ce 0x105e099880486cf 0x205220fc66f1675) (w 0x146c4d688050dfa 0xcac20a81870fe6 0x1fec19482411016 0x204c1b387fd0046)) (q (w 0x1bf43f9432b8c3e 0x202c4d38815100a 0xd9c3fe80230ff6 0x10b6120861f1026) (w 0xbd40f086471ab9 0x2b043e882f104ca 0x10b4195840b0636 0x1b1434982971016)))) (q (q (q (w 0x177412f80230ff6 0xd9c3fe81990f0e 0x188c40683db0abe 0x204430f88130ce6) (w 0x2a2c602432b8652 0x35746c9807303ea 0x1f441328131196e 0xcac0b581870fe6)) (q (w 0x1e1c20085dd04be 0x20342af81990d8a 0xd9c3fe83db0c46 0x204c19488110ce6) (w 0xcae01187fb0c3e 0x32dc4d6807313cd 0x1b1420f8401102a 0x204c339880b052e))) (q (q (w 0x146401187fb0c3e 0x147c3f9813102d6 0x90419583670ffa 0x200220fc3291022) (w 0x1f44098841f1756 0x147c0b581870fe6 0x187c40986730656 0xca440883670ffa)) (q (w 0x370417a42418482 0x1bdc3498bdf0653 0xe043e5432b852e 0x12ec4eb441f83fe) (w 0xa5c54a442d8972 0x204c08888108977 0x19c440a86750cee 0x1f6c03e888689d7))))) (q (q (q (q (w 0x225c33b888c89ef 0x13ae27588068b47 0x169647b8b690fc5 0x169e47b867711d9) (w 0x16be40880f5112d 0x1084402847311f1 0x344a22cc45908b6 0x1a622d9c80701ea)) (q (w 0x307c3f280ff00f6 0x7fc4de45cd911a 0x20743ed88951106 0x19dc5f946059aba) (w 0x357471281111d0a 0x5a40a188f48c0f 0x1f341c988508c5b 0x234c3f58405030e))) (q (q (w 0x191e488808900f6 0x1a0c6cb8de302d1 0x6c412381f7031a 0x22fc4878d8f036e) (w 0x3574179875903fe 0x19dc3d146998046 0x20c44f784928d83 0x234c044851f0822)) (q (w 0x240c42484a11322 0x3d40af46cb8d82 0x20c409c861f13be 0x1874407891f0372) (w 0x225414b86cb11ea 0x46a365c9270046 0x8c44a88310286 0x26bc4c08bea8237)))) (q (q (q (w 0x225414b811a8dab 0x1bb208dc8f50046 0x61461c89af135a 0x19b4765811b101e) (w 0x8fc45686cb14ba 0x249c36089031222 0xc1418187128237 0x19b449488490d2a)) (q (w 0x249c08d83071256 0x1a6208dc6c11206 0x283c5ae8699859e 0x14a432380ef16e2) (w 0x61c40788310fd6 0x225411f816b030a 0x22b445f890f0046 0x1724337892b060e))) (q (q (w 0x14a636089030236 0xc1c4568023180d 0x1b9608d866f1256 0x1b9416386990585) (w 0x3bc31686bd0de2 0x8c44a823f0c8e 0x19bc4958307115a 0x203c36089030236)) (q (w 0x146c0208bb68c5b 0x18b417784a11c02 0x19bc428892b0a52 0x1b04481811b0b92) (w 0x3b2a08dc23f1222 0x8fc30388a50ce2 0x207a294c11b03fe 0x181e25b8a4502da)))))))) (q (q (q (q (q (q (q (w 0x1fc07a8d791305 0x104424c87dd0ffa 0x26bc28e8be707b6 0x1b540af8393113e) (w 0x18b645488a30046 0x181a323c28719d9 0x1ff432387dd00fe 0x26b42888af106e2)) (q (w 0x26bc44f862d09ba 0x8fc52e81070726 0x7fc45480230eb2 0x1c940af46078236) (w 0x102c3ee861f00fe 0x22a425b84db1146 0x1c9c5e5462d87b6 0x1ff407a88a31306))) (q (q (w 0x1234250807f02be 0x26fc28d87dd08c2 0x1f3444f83db0c5a 0x1d6445486071846) (w 0xc1c08d81ff0046 0x6ac0d28bf68c0f 0x191e14186688c5b 0x10345f583b50bd6)) (q (w 0x67c182862d1556 0xed6303848d090a 0x2fdc14187610635 0x14440cf83050606) (w 0x1cd46718ab48d33 0x314c2108bcb0e7a 0x1fdc38480f50372 0x8c34a8ccd16aa)))) (q (q (q (w 0xe1a372c25f096e 0x57c2108b7d0e82 0x46c49084b70046 0x1bac30e866f11ee) (w 0x127428884fb0cde 0x1bb630383b50d32 0xd1436f89b90831 0x6e407a89c9049a)) (q (w 0x1fc448d892500f6 0x1874011889b02be 0x2054557839511f6 0x29a40d282810dda) (w 0x2b1412f85c50dca 0x46c100818d0636 0x1444011815f08c2 0x181c1da86990942))) (q (q (w 0x25ca189c313072b 0xc4c1828d150bde 0x1a6428883950c96 0x28a2189c3030c0e) (w 0x67c1828bf70506 0x1cec5e58c52872b 0x1c240dc82c50dea 0x1fdc3d5861d01ea)) (q (w 0x12842308023060a 0x49e09383868833 0x225c3f6807f1289 0x3d440a45118776) (w 0x57c337802f1136 0x1bac288402f8046 0xbe011815f005e 0xb341ca82ed0831))))) (q (q (q (q (w 0x8c1da815f0606 0x187401744198c0e 0x29a40d28281024e 0x128412f846109f6) (w 0x30245ba8736824f 0x1fdc6ad861d0e12 0x49c34a806f199a 0xc4c18184610942)) (q (w 0x181c01183b502be 0x106418d825f158a 0x67c1418bf6824f 0x106418d8ac5024e) (w 0x2362093c6070606 0x28a418d4197832e 0xc1433443138506 0x3d43478df6876b))) (q (q (w 0x1c243fb85250372 0xb3417482ef0f56 0xdb428f44198046 0x144618d84470c9a) (w 0x1fc2888a811331 0xc0c5a58d5b0e12 0x106418d806f04be 0x1cda2f7c3050046)) (q (w 0xed430e85ef0606 0xc14303811b0626 0xc6a189c1271322 0x187c1da82831ba2) (w 0xc4c0af8a3b146e 0x49c3038023060a 0x17be30f815e8627 0x19322f2c5e5033d)))) (q (q (q (w 0xc6c288844703d6 0x67c30e830512e6 0x1fc433787ec83d7 0xa641478a3e888f) (w 0xb1416181b1036e 0x226c33788968c97 0x7ac28d468f8046 0x181c093831303d7)) (q (w 0x227c2308990824f 0x259c39d8df71796 0x1daa189c6f30dea 0xcc0de8345003a) (w 0x1bc51f87dd00f2 0xb3416782d30532 0x3d418982c5058e 0x6e40ff889d114e))) (q (q (w 0x1fc1ed8998803b 0x14443ee889f0a42 0x1284743825f1322 0x743fe849b05de) (w 0x22ac1f188a30d2a 0x187458785ef03fe 0x3b2c1f1866f115e 0x8c30381270eb2)) (q (w 0x219200ec11b03fe 0xc0c03cc9f70ce2 0xc140888695024f 0xc4c18389f08627) (w 0x181e1838a18868b 0x7600e8529068a 0x59c35e86f10c95 0x244c337891a868b)))))) (q (q (q (q (q (w 0x353c07783668d33 0x24941328bb88dcb 0x198a375c07b125e 0x1a243b986ed8a4a) (w 0x282449082c5059e 0x1874375866f1022 0x1a6431581f9031a 0x1af43b286f103a2)) (q (w 0x1b94223807b02ce 0xc0c1828a690d1e 0x46c0b58185030e 0x8c00e8607060e) (w 0x225c33988988c0f 0x181c38c46f38046 0x7cc05686da8c0f 0x53c0a8806d0866))) (q (q (w 0x28fc06d812d019a 0x6345ae82cf033a 0x6dc0d886bd03f2 0x1a8c35d86b3141e) (w 0x1ec07781670d7e 0x1b415c864a80db 0x59c50786bd0de2 0x1f7460580ef00f6)) (q (w 0x6140c387fd103e 0x229c44e85291d0a 0x7fc01186070eb2 0x1b600e816b0236) (w 0x297403d82d70689 0x61c42487fd0fba 0x229c44e8529030a 0x5ac08d81ff047e)))) (q (q (q (w 0x46a056c06d003a 0x59c35e86f10c96 0x4b600e816b00f6 0x8c6b186ed1245) (w 0x7cc76c866883e7 0x59c35e87650b92 0xb5c00e816b00f6 0x1dcc03680ad060a)) (q (w 0x46c0fc82cf0d12 0xc1c0c6812d05a6 0x19c4492412d815a 0x21240c441f39202) (w 0x274036801d025a 0x19c445d409d8226 0x4b60888849118a 0x230c33683071189))) (q (q (w 0x4b6036801d025a 0xae633683071235 0xd1648d867111f9 0xae448b81111092) (w 0x74096806d013a 0xaa434b409d815a 0x198c16382b98ede 0x240441d8c1f15ee)) (q (w 0x634011864b0c3a 0x1bc42e4811b03f2 0x21241a2862b0eca 0x10ce0368111003a) (w 0xb1c0ee82b90cc5 0x24940dc8e690a4a 0x7e40c6864b0c3a 0xd1431585c90236))))) (q (q (q (q (w 0x1b4088801d1092 0x1d9437884330ce2 0x205433688128573 0x181e4f881850867) (w 0x181a1b3c18506cd 0x4b404e82b9060e 0x5ac03d81670d7a 0x1f9204ec0ad003a)) (q (w 0xa0c665412d8ce2 0x27c4182830300f2 0xae603680ad060e 0x170a096c12d0fe1) (w 0xc1c15c81871092 0x1b400e80ad013a 0x8c4248526813b 0x27d433889d0815b))) (q (q (w 0x2b601180ad111a 0x10a15cc61f13e1 0x117c0928369004a 0xd9c18382b8824b) (w 0x27407f815f01de 0x8c00e806d015a 0x14a40c287fc86cf 0x2b404e80ef06ce)) (q (w 0x46c0ff801d00da 0x1b61828126803b 0x39a204ec6c11205 0x226a056c979127e) (w 0x46e011888d0ce2 0x153430f845302bd 0x290c01185250bfe 0x1bc416387650dba)))) (q (q (q (w 0x49e0dc89790dbe 0x22620ffc0ff0235 0x3bc1b3c89b0cda 0x212430385c31976) (w 0x20521b4c02302d6 0x5b41f984538cde 0x3bc1204529804e 0x1a5e0b789bc8c97)) (q (w 0x1b064f687c508b9 0x181c03d8b5d06cd 0x61c0b580230b86 0x147426e803e8db7) (w 0x5bc16f403f8816 0xa9407981070ddb 0x249433789208e33 0x1c9e03d84468e4b))) (q (q (w 0xae0b581850055 0x1e21b3c02306cd 0xa1c7078de50476 0x22403d89db025a) (w 0x19d4458473593e2 0x19c44594675914a 0xae40af4741914a 0x25e45938bde8573)) (q (w 0x1c0c38089b10de2 0x1d260dc829705ea 0x20a215cc0a90571 0x1aba3a6c8370ce2) (w 0x7cc0dc87350472 0x3bc00e89f10c3a 0x2d223acc11b09d6 0x1d343b0c13115ca))))))) (q (q (q (q (q (q (w 0x1d6408d83030e82 0x1d323acc01d09d6 0xc4c09687410d2e 0x27c412f8317050e) (w 0x57c0988d088ed7 0xc0c3a0861f0e9a 0x18740f981b90046 0xae23b7c9f10236)) (q (w 0x1b8c348831b02d6 0x1dac3b78735049e 0x7cc0dc875905de 0x8c4f8811b0c3a) (w 0x1d241b342b9803a 0x2ab44434735803a 0x8ec40e888b0a82 0x1b2c3a487ab1136))) (q (q (w 0x74011873505da 0xac418a82b90b92 0xf6c3b4889e8e6b 0x17ac2ae815f0756) (w 0x8c72c82e50c3e 0x8ec1f188ad0a7e 0xf8c17688430462 0xb9615c82b10e6a)) (q (w 0x170c0dc807b090d 0x5ac424860706ce 0xeac172831a8757 0x2932172c01d0572) (w 0x16fc6e54487933a 0x1b945ab45bf99f2 0x1fdc0dc81790046 0xbb45a5895f1ab6)))) (q (q (q (w 0xc0c182802305de 0xae41d582e50636 0x1b941624735803a 0x1fc12786df0de2) (w 0x350c0f78deb032e 0xd9c33485c30372 0xc1418d82cd0e6a 0x7401183ab05ca)) (q (w 0x19b449142e58572 0x19a476c8735924a 0x18743844669860a 0xc0c33488490d2a) (w 0x16fc4c84749860a 0x23442a0882e8b7f 0x22ac48f88f30b7e 0x74424861d124a))) (q (q (w 0x1d6615c82e50e92 0x65c41a85410af9 0xae43a483e3003a 0x1d64336892905ca) (w 0x144e20185128a83 0x2d3a2a0c2b90a82 0x1da603d813101de 0x19b42a08607106a)) (q (w 0xf8c2e18367003a 0xae417287490eb2 0x181c3b488368a83 0x1ec376460786ce) (w 0x1fc37f83c48ed3 0xf6c4f4838105f2 0x2fdc1d9857d094a 0xf8c30385c91582))))) (q (q (q (q (w 0x1cd476c85411256 0xb943a487590b86 0xc42172c2b9003a 0x57a1cac1a1072a) (w 0xc6c39b841911be 0x2fdc38985bf15de 0xae420881870046 0x10660c38ac08767)) (q (w 0x10641d9823b1b35 0xe521d9c2b905ca 0x10640c3831b0d2a 0xb961d982b905ca) (w 0xf521cac29707c5 0x1a5c41743b38806 0x74172825f1156 0x1c2418184198c3a))) (q (q (w 0x18744e1827d0506 0x150617282870046 0xc0c44186971039 0x270c2a081b9199a) (w 0x74172828704be 0x221a2a0c0230c3a 0xde41c08337157a 0x2c542c7854d1116)) (q (w 0x16fe01188951126 0x1c4c36583031159 0x1cdc68b8c528c0f 0x110c6e546cb8606) (w 0x6ac15a864d093a 0x19443ca46ff85d2 0x1b2c37f88651086 0x15741bc8337157a)))) (q (q (q (w 0x2b42c7858b0a9a 0x1d9436e8a910a4a 0x1062056c2490dbe 0x181c05687e90e92) (w 0x1b7c54887650b7e 0x18742a082490dba 0xda413e82830b92 0xb9414382b904be)) (q (w 0x19b449440ad803a 0x9f432342499256 0x13c220cc0ad05ca 0x150625b857d094a) (w 0xd9c0a180ff02d1 0x15045f5815f0afa 0x1b7437189e30d22 0xda4011807f0496))) (q (q (w 0x9f4316801d04be 0x92417282870b86 0xae4056841907c6 0x12940398bee8a83) (w 0x100c4c8851d1562 0x10641f18541032e 0xda4056862d0492 0xb9412f828704fa)) (q (w 0x18a2056c01d0572 0x8c5998c250696 0x2b426e89ad0222 0x97c2b98d508573) (w 0x30cc07786e10d5e 0x26b44d787a902d6 0x16644008023110e 0x227a172c9eb09ba)))))) (q (q (q (q (q (w 0x57c18380f50c92 0x200417284611302 0xae444388c91046 0x12dc00e80230b32) (w 0x25ec05689eb09ba 0x37aa15cc0ad13d6 0xb960568393062e 0x30cc0778a9b0dc1)) (q (w 0x5ac0c281871002 0xd2e01188870a3a 0x188c0af84730d19 0x162c291855b066e) (w 0x35442f48a910b3e 0x1abc12f86bb035e 0x20040778cbb02ce 0x8c443816b030a))) (q (q (w 0x335c5a7889e86d3 0xc1c57884199882 0xda436a89af02be 0x44446b89b71866) (w 0x10241ed8023110e 0x234c1a584110fbe 0x2b415c801d05ca 0x1264663841885cb)) (q (w 0x14745f3815f060e 0x221c4db86d5135e 0xdfc02a434b8046 0x47401a828d013e) (w 0x11cc5d3889f1882 0x233445a815f060e 0xb5c5ae8823108a 0x59c35e86ad0d76)))) (q (q (q (w 0x188c011888701de 0x98413181b71aa2 0x30cc0778cbb0d5e 0x6140c388010fbe) (w 0x221c469834b02d6 0x44400e802311ae 0x259201ac0ad0572 0x15654f89b70c46)) (q (w 0x116439e84011715 0x2b40888b33066e 0xc1c6a784a7065e 0x5ac1b8805502be) (w 0x26ac2018de1153e 0x26dc17280350726 0x2b408880230572 0x4442e08356806b))) (q (q (w 0x2a1c11a888080ab 0x15404fc1110bd6 0x10ac04f405594ae 0x2ffc561409f8506) (w 0x17ac2ae859f0a96 0x2a443b2809f0bda 0x6e412786dd0dbe 0x27400e8055141a)) (q (w 0x8c056811113ea 0x220202ac03510ce 0xc3c575809f950e 0x39a42c5855d0b3e) (w 0x1b7c54887650a4a 0x28340dc824f0dba 0x8c4fa809d003a 0x2b408881cd00f6))))) (q (q (q (q (w 0x297c04f428d806a 0x1c1c502409f8222 0xa5c0e48ae9059a 0x188c0af83070cea) (w 0x74187809f0a5a 0x154146802313ea 0x2b408881cd00f6 0x36c40b14055806a)) (q (w 0x73618680ac813f 0x3bc357807300b5 0x1b0c18d84eb02d6 0x7bc0f88a0d0372) (w 0x17040e68881050a 0xa1c6d38de5080e 0x4444fa801d00aa 0xd44338023015a))) (q (q (w 0x33843b182f480ab 0xa1633a81cd852e 0x139a146c62302bd 0xae601a80ad0222) (w 0x283418381b90509 0x27d45758a5f0aba 0x27468a81110046 0x2b401a80550572)) (q (w 0xa5c02f4035803a 0x283401189f50372 0x274183867514be 0x1560568111006a) (w 0x162a02fc6430b19 0x6e4292824f0eee 0x17c1c08936850b 0x28346f483db0222)))) (q (q (q (w 0x1542cf8089050a 0x27401a801d0506 0x8c056811113ea 0xa16210828c80ab) (w 0x2b4088805509cd 0xae609c841e80ab 0xb96371869108b9 0x356c0778e010fed)) (q (w 0x2240988769169e 0x210c01187ab136e 0xae4629434b92be 0x210c4af834b096e) (w 0xc1c187830d0e26 0x15401a80ad003a 0x26b420680388573 0x69402a84db1a2a))) (q (q (w 0xe605682b90506 0xf6c0dc8a571155 0x3a241c0805f1586 0x8c45688831146) (w 0xae401a83bb003a 0x14740b582de8697 0xda64f782de86af 0xe043f186ed104d)) (q (w 0xf6c208836900be 0x741a5808906ae 0x167c1838055006a 0x17e05680390cce) (w 0x17c33081110c31 0x22b201cc0ad0072 0x28bc4f682df1b06 0x26bc0b582e5049e))))))))) (q (q (q (q (q (q (q (q (w 0x297c0448039088a 0x74011805f0cc2 0xae40d28055006a 0x149a01ac0ad060e) (w 0x1b0201cc0230222 0x27b44c58c0b052e 0x181202ac035003a 0x225c3ed8265060e)) (q (w 0x17e01a823f0046 0x2b645786771149 0xae641986771051 0x22ba172c1390b4d) (w 0x9c70d8cb70cde 0x19bc493434b82d6 0x1a441a543579256 0x93c35786e30dca))) (q (q (w 0x2864347801d0046 0x29a21a5c03502d6 0xc141818973161a 0x23da1b4ca19030e) (w 0x119c4d243718cde 0xb1422b82d3059e 0x114a169c0f5067a 0x1a3c01185af01ea)) (q (w 0xdfe09c885c867b 0xe4e729867713ed 0x92c4e182651411 0x740118419849e) (w 0x19dc70f441f806a 0xe4a215c07b0fca 0x114e50c8c8b061e 0x2482093c297024d)))) (q (q (q (w 0x116630e89010cee 0x5ac598812712d5 0x36c44a344678046 0x379c4df44998286) (w 0x17a296c1870f9a 0x14b401187db02de 0x8c44885a3103a 0x1874486405f806a)) (q (w 0x22a43f38265024e 0xd400e8911122a 0x107a2a0c05f060e 0xbd438189b10c3a) (w 0x1636619801d052e 0x119c2e98e690fd1 0x187420f8e1f00f6 0x259c2c68c231356))) (q (q (w 0xa5c17a87031362 0x17c1838035003a 0x5bc02a44678a82 0xc1c40f87dd00f6) (w 0x1da43f5405580be 0x7402a84671062 0xd4215841e80ab 0xbd438189b10c3a)) (q (w 0x7402a80ad052e 0x15602f8307006a 0x1a445a48b7f09d5 0xae414b82f50e0a) (w 0xd400e80ad0726 0x17c183830d061e 0x174c0e6439380aa 0x22a448681b9024e))))) (q (q (q (q (w 0x742968911122a 0x15402f8307006a 0x2b2202ac61d0726 0x17e0d581a50352) (w 0x3fc0af8e010481 0x27cc379802302d2 0x49e01a805500be 0x73620282251bc1)) (q (w 0x49c0398089109e 0x2d2421b82a5030e 0x45c17d87050d22 0xa5c02f89f3003a) (w 0x15407986f3020e 0x1c9202ac307006a 0xd2c093c1b90c3a 0x67c0c281870e4e))) (q (q (w 0xd402a8a190d1e 0x28844cf8b2285f7 0xd2e62188af1022 0x19bc40a87611165) (w 0x29a418280270696 0x745608c8b0936 0x1541ab868f033e 0xe1a1a5c2fb006a)) (q (w 0x2fbc0398089039a 0x740988697088e 0xd402a83571432 0x7361a5825f05f6) (w 0x5bc37080ff0bc9 0xbee1b484470e4e 0x7448e81cd1166 0x97c01a80550d1e)))) (q (q (q (w 0xbec45743578696 0xd5c3378915039a 0xd402a868f003a 0x154013834b04be) (w 0x6a4534401d806a 0x144201ac1ab034a 0x19bc45940558c3a 0xdc447d41cd915e)) (q (w 0x50c09389de85f7 0x2782093c68f052e 0x49a1a5c99d0286 0xba093c2fb067a) (w 0xb3418d825f06d2 0x1cf41c386f7058a 0x125c24e8bcb167e 0x1c940dc81eb08c2))) (q (q (w 0x57c19e868f09f6 0x8c00e80350c3e 0x49c0e682fb0c3a 0xbe011861f02be) (w 0x16ec55786650a35 0x298c3e68c23188a 0x49e017801d0c3a 0x6a429d83071a0d)) (q (w 0xbc30e8a63024e 0x294a017c01d047e 0xba42dc82330016 0x264451d8511169a) (w 0x49e30e8a630d2a 0x372c093864510ed 0x25ec2018cf4824f 0xbe00e802f024e)))))) (q (q (q (q (q (w 0x26740988b7105ed 0x2a418386bb0ffa 0x27e40af807b04ca 0x9043e887f31022) (w 0x8c3fd87ff1012 0xbc424818702d6 0x198c2918c1c824f 0xb1415486890ee6)) (q (w 0x7d43788765058e 0x1af442d826304c2 0x59c3378a0f0d5e 0x1c9407786eb0372) (w 0x7434c84470e4e 0x8c6058b3083d7 0x1c1c6d88b868467 0x8cc011861f1a9e))) (q (q (w 0x18ac09381eb060e 0x5ac0c388490c3a 0x109c06641eb805e 0x4c4074829b01b6) (w 0x36e14882f6819b 0x22140d980cd1115 0x1a5c0fe81f7111e 0x1f6c132824d1106)) (q (w 0x336011823f159e 0x36c066861d1125 0x1af435f899d1362 0x220c65b81310d76) (w 0x1a3c40e8acf060e 0x8fc01181eb112e 0xbc424818702d6 0x2f0c41a402f824e)))) (q (q (q (w 0x33621082dd1a6a 0x8c5fb82f11589 0x3bc0b98aa6824f 0x67c14385c303d7) (w 0xd9c2198ac104be 0xc0c1ca41fd805e 0x1af437882c70467 0x170c03d80ef02ce)) (q (w 0x10cc0fe816b030e 0x20420fec02f06ce 0xc340fe42638ce6 0x2a5c31184a683fb) (w 0xa46017851f1686 0x1cf414c86a70155 0x3d42398bcb09de 0x20dc0bc862302be))) (q (q (w 0x2d3403f857d0a46 0xf6c204840313d2 0x742e480230522 0xd9c336891b118a) (w 0x170c12f802f0866 0xa461538ac1005e 0xa4214dc2871b35 0xc0c1f182970db6)) (q (w 0xb5c0db81b10316 0xd9c0dc87350866 0x2dca148c29b005e 0xf8a16ec2870822) (w 0x8cc1b342f78606 0x2dca17dc6db0467 0x1c5a19ec5df0bc2 0x2b042f1851f06ca))))) (q (q (q (q (w 0x15f21abc55b0c46 0x57c07a823309de 0x8c28f8cd308c2 0xbc21983670356) (w 0xcf41ab85230e66 0xb5c14885b705f6 0x1cd4219801d035e 0xbc0fe83670372)) (q (w 0x3342be41fd861a 0x20d46ce82f6819b 0xc340fe843306ce 0xc340cf41fd805e) (w 0x388c0fec02f03fa 0xc1c75f4233805e 0xa4600e823f1a52 0x8ce0fe8233061e))) (q (q (w 0x1b6c16b84931069 0x1fc14b8ac502d6 0xf8c2e18403032e 0x16e4182829b0bd6) (w 0xd9c2198bf704fa 0x7f41788233033e 0x1fe017801d0046 0x7d44c9837b182d)) (q (w 0x5cc5b686af0d7e 0x1cd42e183db0372 0xa6c2f581971866 0xa0c00e8d3914be) (w 0xd9c077807f033e 0x16720fec02f0866 0xc0429180650722 0x1a243b98a5b0cc6)))) (q (q (q (w 0x217c13081f50516 0x1abc16382cf122e 0x6e450f8b4103d6 0x1fc2e481d10e6a) (w 0x740cf81fd0b6e 0x59c35e87650de2 0xbc219836701de 0x278c06641fd8776)) (q (w 0x59c35e89b90d76 0x57c219836701de 0x170c0fe86230046 0x61c5b940cd805e) (w 0x346c4fe41fd8822 0x152c14583370602 0x6e452d81f5058e 0x2dcc2ae87350756))) (q (q (w 0x1d942018deb14ae 0x33435e81970de2 0x3bc0b9807b02ce 0x170c2198367047e) (w 0x67c03f828303fa 0x98c40940cd805e 0x167c2228b2883fb 0x12dc1168ac70a36)) (q (w 0x1a245af81f700d6 0xb3c16b875f122e 0x62c0db80ed0586 0x1ad439d86f10f2e) (w 0x1c1438080f513be 0x27840af82970e06 0xc5c152837f0c46 0x1614011825f0502))))))) (q (q (q (q (q (q (w 0x14fc32781d1034a 0x1bcc0fe8307020e 0x33474d802f01e6 0x572035c01d00fe) (w 0x1bcc18d837f059a 0xac08b8db082bb 0x57c07a815d00f6 0xc1c08380230c46)) (q (w 0x1ac07986f303fa 0x33474d802f054a 0x572015c01d00fe 0x146c555815f01ea) (w 0x61c01f832f09b6 0x1bcc079806b0056 0xc1c74d810703fa 0x68400e802f0046))) (q (q (w 0xae066807f034a 0x1bcc0158c95129d 0x3cc183810706fe 0x1bcc07780cd005e) (w 0xc1c760406b805e 0x1fc03581fc80ff 0x8fc01780cd0056 0x127c28d402b803a)) (q (w 0x3fc0af402f8082 0xbc716819e80d7 0xac0c2819f00be 0x35dc4d7402f803a) (w 0xc1c61c8853135a 0xac0c2823f0b6a 0x218203fc01d005e 0xbc01580cd830a)))) (q (q (q (w 0x1d2c14284b0822f 0x8c25289e10e0a 0x297c1da83e306ce 0x12dc03f802f0afa) (w 0x39540af4117822e 0x8b60d4862c82bb 0x7a42f18ac117ed 0x8b457881850b32)) (q (w 0x9861418d428467 0x45c2db85b90465 0xbc015801d045a 0x841e3407f80fe) (w 0x2fdc17381230252 0xcd414d8449030a 0x8b411980cd15e2 0x45e0c28c3904c2))) (q (q (w 0x336408b830d0521 0x61461c858304d2 0xbc130807f003a 0x27ec091402f8056) (w 0xdbc02180050042 0x146c28f8a030166 0x12840c2849b03d2 0x86015802f05de)) (q (w 0x224096840710cd 0x1d9a015c02100f6 0x19c4476402f8262 0x9f45c0404391f6) (w 0x44c06f815080ff 0xdd409586ab1436 0xa3c43383010d36 0xb1c61a828b0532))))) (q (q (q (q (w 0x7d435986f11326 0x1af435f8223031a 0x2a450786af0d76 0x10bc1ed83450056) (w 0x1d3408d81b902d6 0x1ae447d402b8042 0xac0af40df9212 0x7cc18880ff0046)) (q (w 0x1e40e886950c3a 0x44408d82b50c36 0xae011815f0042 0x45e17682e900f1) (w 0x1e4141802b0bd9 0x84320807f056a 0xae30f8111003a 0x16dc1fc8c450bcd))) (q (q (w 0x2bac0368d0680ff 0x840888a7f047e 0x14242d94151803a 0x118439d87571436) (w 0x8408d802302be 0x23b42fa8d708467 0x286c06f86710cba 0x1d340b5802302be)) (q (w 0x1bd43df82c70236 0x178c18d816b0466 0x18740f981b907b6 0x124427580f50b3e) (w 0x29fc03f81510a76 0x187c0af864d003a 0x46c011802b022e 0x4b206fc0210222)))) (q (q (q (w 0x17b45e6825f03d6 0x14ec24884eb01be 0x193453f807f02a2 0x18740f981b9003a) (w 0x44408d802b022e 0x1784683402b8042 0x7411f83130936 0x1fe0108a7f0056)) (q (w 0x1d0406fc1311b61 0x5ac03d81670606 0x3a1c096874d00fe 0x187c0af81ff0236) (w 0xac2bc80790046 0x1e60108111022e 0x46c3a084990085 0x8e4010806d0042))) (q (q (w 0x15e403c802109d6 0x311a015c1110056 0xac00e80438462 0x16e413e8c9f14c6) (w 0x1aea015c01d0056 0x277a03cc94b0696 0x6e414b80ff0286 0x187c18380ad02be)) (q (w 0x8401585a31432 0x8401584590046 0xae01580210b4e 0x744f88e9b09cd) (w 0x1fe010802b13e6 0x7411f83070c65 0x8401589f113e6 0x59200ec07f14c6)))))) (q (q (q (q (q (w 0x185c0af402180e6 0x1fe32587388057 0x11842468bcb02bd 0x27b46d88b48825b) (w 0x222c41388a3100a 0x1cc16f41518046 0x7ce53f859483d7 0x137439483a913e6)) (q (w 0xb7c33a41ff8cca 0x1c62119c073060e 0xc1c11984db1032 0x315453f807302d6) (w 0x4642ca830d061e 0x746ae866503fe 0x1a846e287188233 0xae2119c073060e))) (q (q (w 0x8c2d185a70e8a 0x136c08680d884c7 0x6540af8263030a 0x18404a861f0292) (w 0xde411981110542 0xc1c18680230232 0x746ae8665042a 0x351206cc1f502d6)) (q (w 0x357401185150aaa 0xae2086c315003a 0x4342d380ad0caa 0x12dc18383790722) (w 0x746ae8665042a 0x43608881f503fe 0x364086866503e5 0x27cc6648c6a821b)))) (q (q (q (w 0x3574186830f1102 0x12435d4119803a 0x7f409c894700fa 0x3cc08382a510ba) (w 0x14546e285270e32 0x3640868119030a 0x1614183802303ea 0x1260b5801d096e)) (q (w 0x1844f983cf06ed 0x29fc0f281e30bd2 0x166c2cb85371a52 0xc34187825704b2) (w 0x18600e8d5d0cca 0xc1c08c81eb0ce9 0x357471481f502d6 0xc540308049003a))) (q (q (w 0xae438e85ee81b3 0x13ac06c8111015a 0x7d40248e290302 0xc1c011831500c2) (w 0xaa024c01d1aba 0x314c3fb861f0272 0x126c4af87ab1086 0xc3418780231916)) (q (w 0xc6c16684b7060e 0x1e5c0ae402b8092 0x165438085230a56 0x96c0fa823305f2) (w 0x78462e803f06fe 0x17c71680f310ba 0x1994024831b061e 0x746ae852709b6))))) (q (q (q (q (w 0x284201fc0230056 0x357467c86a90ae6 0x17e3328307003a 0xc1c02f803f020d) (w 0xfe01580490636 0xfc44086a913e5 0x3574024831b0056 0xc1c186830f003a)) (q (w 0x298c69184128057 0x1ee42da8dc512da 0x1aa474d831b0162 0xc1c08c89f31b8a) (w 0xc3c01589b718aa 0xfe186801d1aba 0x16d474d8d391aa9 0xac4db8c5509da))) (q (q (w 0x357401f830d061e 0x17440554049803a 0x17e2a481bd0ba6 0x3cc0118d9d0a4d) (w 0x1240fe8307020e 0x26dc62a803f1a86 0x3574186830f0056 0x1a44054403f803a)) (q (w 0x95c0fa82f50e0a 0x26dc62a8c8b02d6 0x746ae830f0056 0x8c30f815f061a) (w 0x12601f829700e6 0x193455784910311 0x7946af8c310cc2 0x3154645804904a6)))) (q (q (q (w 0xac4db8c2f061a 0x29fc00e8d5d061e 0x15146074049807e 0x131c26182d30f42) (w 0x15c22d847104ce 0x15742108b0b0bb2 0x19342cf815113da 0xf3421786130b2a)) (q (w 0x1dd428c8dc307b6 0x1e344c980a5113e 0x1afc52186f11372 0x1ff40b386bb0d7a) (w 0x1f744558b6b1a6e 0x22bc4538841113a 0xc1c3278049015a 0x5ac61781110c56))) (q (q (w 0xac4db8c551916 0x57c30e830d061e 0x29fc03980230c3e 0x12600e8d5d007e) (w 0x30c40f286611b5d 0x28140fa82571abe 0x1242d188830262 0xc3462a83070046)) (q (w 0xac4db8c2f0222 0x29fc00e8d5d061e 0x209a024c073007e 0x12440e881f00f2) (w 0x3154645816b060e 0x3574187802b136e 0x187c0af830d003a 0x13aa024c03f0046)))))))) (q (q (q (q (q (w 0x168c05682b91b3a 0x35740118e290302 0x1aa030c307003a 0x1e6011806b8c3e) (w 0x227c3ba81211b85 0x2e1c35f89930e86 0x18740b58b6b1832 0x22bc664802302be)) (q (w 0x7d403c8a4f0fba 0x12412d81af04b2 0x30bc30f8061060e 0xac4db8c551916) (w 0xc3400e8d5d061e 0x293c056803f0222 0x96c0d7830700f2 0x184024825903ea))) (q (q (w 0x26dc62a8c8b185e 0x444186830f0056 0x29600e8d5d007e 0x220c5b588390ff5) (w 0x9640fa80a50b46 0x187c0af80610092 0x322c08883070046 0xfc617830d18aa)) (q (w 0x3574187802b136e 0x266c682402b803a 0xde40af813913c2 0x210c43f861f18a6) (w 0x38b473d895f0f56 0x8c015827904e2 0xc34187801d1aba 0x13a4629402b860e)))) (q (q (q (w 0x187c30e815f19d2 0x38b401587130046 0x746ae827904e2 0x278201fc30d061e) (w 0xfc3ce869301d6 0x3574138895f052e 0xfe186830f003a 0x7d421081391449)) (q (w 0x73c0af8c530e12 0x257c011861f0c3a 0xc34187802b0e26 0xfc14b801d1aba) (w 0x6bc38389de8093 0x746ae866719d6 0xa5c01f802b060e 0x1c1c71c815080c3))) (q (q (w 0x57c0308601060e 0x2e446a2861f00f2 0x2dac01583070046 0xfc0248c8b05da) (w 0x64a024c01d1aba 0x86c12b8df51712 0xc1c187801d1aba 0x128c71640618056)) (q (w 0xc34187801d1aba 0x1fc098809e80f3 0x326c6ae409f81e6 0x1e40158307003a) (w 0x277a052c03f0092 0x33ac0d7870700fe 0x5ac04f8b910bd2 0x350c14b80a50636))))) (w 0x746ae804900f2 0x12601f802b060e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026922431410020487),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413281),(14,1056815),(15,70428083376767420421308561),(16,157239759601690),(17,183),(19,138554572283932),(21,16980467841),(22,14362001441),(23,265742617134997526),(24,8634008563437687357575),(26,138554573103233),(28,139104395206710),(31,1139508021161320503),(32,9335065932720569057433),(33,132506923581613),(34,128103306305670),(36,1139534409440387127),(42,75263934301258112677773472),(43,3394610782210772647958),(44,6494024117452704669832),(45,71636529590043331395698824),(46,62266173752290751940788358),(47,9884217459863967570400274165447175591117849563902339632694009392206585870),(48,626467181009169065715422085249),(49,9298276032309361516649),(50,129207784136843),(51,1053956125547126926),(52,16616688715103144019930474951534026758),(53,136901411921943),(54,1135030263950409857),(55,132506252148881),(56,6040068113),(59,70730646958606405369331750),(63,123705259122711),(69,1582191371073917348503010435743750),(73,8486434621845811880075),(78,128657893892202),(83,673512227711312025688995889160),(84,1288077325875019790),(86,1080987068354535482),(87,1585329197751664657),(90,53199082463660704275710088),(92,515045622976736181873918869526),(93,1139543212648169641),(100,2028471242300489109506482273075206),(102,1085492869623152793),(103,65289816507438526505361544),(105,10403111050),(106,463043680580281599574408323208),(107,14832787611),(109,172627285418010),(110,1427417853996346825854662404796845204219289634),(111,157783878459421),(112,65289853400915678338375816),(113,63173790476717909743943826),(114,576511335945920538),(118,188030850195478),(120,827016490278277024780626026510),(128,1612416773058781282),(129,576510782230208526),(130,9298240006262598221958),(131,1117024661466521658),(133,106390195037559124419862560),(135,13577312604388663763017),(136,16980582641),(139,9298280532614548127873),(141,138553498542134),(146,4381532852081048213366829793575056),(147,76171477031522500586176641),(150,103372345069028727178616854),(162,1825580289944514897476308764278790),(165,1026944424327389391),(166,14020088512495348850715),(169,4612194978516896579613),(175,14362787926),(176,9150593984536695742522),(177,157232310468630),(178,157232310468622),(179,157232310435854),(180,157231907782670),(191,96218610139289),(193,1013428677306949777),(200,199018853261347),(203,1135043459364692046),(204,3383424),(206,14905419600110310195234),(207,138555110064257),(214,194620672491619),(217,2089335797133173826439968242941962),(223,10846928735012546469894),(224,10847144907794660253702),(226,792726452680319022),(228,15033565217),(229,6641602578039987363855),(230,1135039059976003642),(239,1058448728514699406),(244,123709555024025),(258,10994520702001000833034),(259,1026944424864243865),(260,14905446625006609326090),(262,71032878224385271357874344),(268,61149599567608196705159238151102537776),(269,70730646913613845308473515),(270,1053937981860438154),(271,1053944578930204810),(274,68917073748276913007493262),(277,4722852930459380867114),(278,138555109974145),(279,76473450479740095229968564),(283,9298217485518434066574),(284,15033630753),(286,138554573168781),(288,123709487775768),(290,3288653839),(292,1135043461243740266),(304,132506252026009),(314,8892357563211104788655),(324,138546786869273),(326,15503638614),(329,1427416490872854581979107158318139087715090466),(330,121510263619771),(334,11289668611578937106450),(337,100067639189650),(343,76171182131347189663367340),(345,100065759412247),(348,131956428775452),(349,623996742093032377854448730280),(356,74961665777190734366769202),(357,12766281934769792974940),(366,132506251952273),(368,1116942189436788761),(369,132505111232685),(370,8855446032619575418907),(396,12987070831177165439005),(403,1012721392766761445256486690830),(404,11585348008035242885159),(405,15975673097578116218935),(413,1135039612953886895),(414,1085497817962389664),(415,886440030163260555902298308687),(419,12027664488512367419398),(420,12027736546106405347334),(422,132506520920271),(423,12987016787981905428497),(433,109412398870107956376723535),(435,138555109154870),(437,12987070831177367224352),(438,1049465171041722536),(441,564567458592767445992035500180),(452,4549806655356813774617112663118893514687528970),(454,132506722107567),(455,1058459725174530187),(459,21269818405432119328085758242747334670),(461,563016481123295261),(462,1026942225639629000),(466,14020606488581077958746),(467,113813212414094),(470,13624508557),(471,121509928083591),(472,9335079445721696100561),(473,1085491219147604110),(475,9298240005718076661856),(476,1819518574713471015),(481,1504246261309063238),(482,1504246261309063182),(483,4564077006535383658608659358941318),(484,1504245711217672206),(485,72846414644858892733243558),(497,1135043458022514746),(499,576514084792033297),(504,9298167937122211668057),(505,131951596797985),(507,113259898847265),(509,1026937277300465809),(511,9298244509316563935374),(512,3547423),(517,1026944424327389329),(518,1085492869623087313),(522,1080981022584717456),(523,83564830089240),(524,747788327763868571996120236046),(525,9150666047630171045977),(526,4464526447037047595063),(529,856757880895007686586643202067),(530,247614305056154502556540813318),(532,12470404365078758055954),(534,117269494288334069109948482),(537,1135043455740813336),(542,616562149537521436536150958209),(544,125909182193688),(545,8892375604000712237256),(547,1135039057157431312),(551,4722848418062922276934),(552,932356183070220359),(553,75264487717071331100196993),(554,1540279456911474758),(555,1540279456911474710),(557,1540278906820018198),(558,157242645282830),(567,62266542547537541495783446),(573,9298275989428407902297),(575,104580717400733504317603866),(576,15053101676479338151988),(577,2434136767347830231678982132613144),(579,229252134264874),(580,68916704763853643288092819),(589,136901010129049),(591,9335110972568892022937),(599,1558296054712647754),(601,1558296054712582170),(602,1558295504352788506),(605,576519580135383087),(614,1080943081916342300),(616,123314123386407213708361757),(619,24830951459),(620,2515266406971510306941989988876316),(624,16913268957),(625,114363102224523),(627,1139547060200341633),(628,13651072556336153288754),(632,12765628834750780792858),(633,1558295504688332859),(634,74962293200719307437891782),(635,927841588460568591),(636,1134986279256711183),(640,100061665476635),(642,1058459725644046478),(643,12987084341976316444752),(645,12987084341976316444704),(646,12987084341976316379168),(647,12987052816778052313120),(648,616563661100777465523861782688),(649,1085491219147391136),(660,1135039057694302241),(661,1859799),(662,1139547610225057937),(673,13872514559909296537625),(679,4888645093211510583189242364878991),(680,8597119600884155211944),(681,1049465718582927530),(682,70427603770432002836521102),(691,13208413748962376736809),(693,2535600816102142132265419658395682),(694,13282160193960348811304),(695,15053083657681976754216),(696,648587072999383056),(699,15200626076826045120544),(702,138555109154906),(703,74961998034796980729086112),(704,72544183072838549678710838),(705,1117020816129196200),(707,7708172342585058639872490431930394),(712,123314123386405015691821122),(716,1026944424058912921),(721,1080987068086100022),(722,72540862244520786638667798),(725,9298244509318241714379),(728,4103505916690493054526937070523963172245274690),(734,70372703944730),(737,1135043455203942416),(738,1135037413930541228),(739,1135035757279961163),(741,9298240006267967332527),(742,39881505382408466216070057238125207584),(759,16711598166),(760,1085495068377850032),(766,3394610782212584636438),(774,2535600817311215543840439949131810),(775,7969822201690503454870),(776,24832032869),(778,1753174),(793,9335137998015013798062),(794,8892384605152250298575),(798,4612208498113751294043),(799,1085492868750647503),(804,27808651554922486080708630),(810,3394610777814538207261),(815,1058448728716075162),(817,891425031574052344718489354278),(820,76171477306278363551244390),(821,3473536),(826,1117015865373499450),(828,2596396046595079620666413895909405),(829,14351864145614343323654),(830,8486466158039661658246),(831,14499438098204019736582),(832,86446497957022803459268662),(833,14315123789751604543522),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,70376529477682),(839,138554572283958),(840,3514655),(841,3547451),(842,136905372278944),(846,4722830383870988599310),(847,138553498501153),(848,14027415695),(849,3481873),(850,3514641),(852,9335137971074227364009),(854,3449113),(859,111834936590338226538299408),(866,3539072),(867,3187015),(868,3186987),(870,4888642615820090189410923829395631),(873,3318087),(875,9335137998015014084814),(876,1932092074401251350),(884,3186995),(887,1116992771535577142),(888,3449143),(889,136355549028406),(891,3547447),(892,74961665921321318558793817),(893,13355924651156800397354),(894,4612231004014038671389),(900,1035926881885814886),(901,1080944184179867760),(902,67707741681391917655654422),(903,9335065932719964946465),(904,1116972981198831736),(906,1288077325875019802),(910,391845605993062425),(912,262473514573395310948597170186),(913,1085481319381712967),(914,1135039062928793702),(917,3514703),(918,614090802635468669987398058016),(919,3187027),(922,1135043460975304806),(923,927840490828922958),(925,3514711),(927,916151798998420677817390448690),(928,1135030263882981434),(929,12322934004626561294353),(930,3357699275268341104669),(931,995409880751382726),(933,3514715),(935,1117015861279727644),(936,563003285842886688),(938,1135043453593067613),(939,3514721),(941,563003285842878538),(946,3449191),(962,576509136654090295),(964,136900943093920),(965,71032804631086303169601739),(966,3481969),(967,14942272563556993163270),(968,1080977166776877137),(971,3449203),(973,4612194984015663063088),(975,102816485294234),(978,563003285842821152),(980,123709555286161),(981,819754099772031030),(982,544988887400448032),(983,123708548259985),(984,2066283055127843782678),(985,122408203798455938494070850),(989,4722929491653046231119),(990,614091105937177056826095231183),(992,508960090381549647),(993,132502963200105),(995,3440768),(996,72846525437937515333279914),(998,9335174022963675136160),(999,623996742093032377856596467912),(1003,623996742093032377856596476104),(1004,1080977167783157775),(1037,792729753027223687),(1040,136347831377948),(1042,1544785255830536218),(1045,8486322025807343886504),(1055,72846451628415734097707150),(1057,837768498281513018),(1059,15033171995),(1060,136905372737697),(1061,963869287847886934),(1067,1026919683100868776),(1074,1135006073687965820),(1076,8486322025257252274310),(1078,262466865186225991416331493382),(1079,61149599567608198992587028488545640496),(1080,896312544523829383),(1081,8633913992245169733770),(1082,3247018808625516978190),(1084,563013732679901276),(1085,563003285641101341),(1086,963148483613934191257938182154),(1087,1058470170803470504),(1104,544997684231667760),(1116,136351992578168),(1123,931005871429744064899861381174),(1133,132506252288153),(1134,1540331134025130054),(1137,1396207697665646614),(1141,1035927976699158551),(1177,14020660526279048437867),(1178,196819561537603),(1179,136354475286618),(1180,8855274878243026100282),(1181,10552501464054668582940),(1182,765690008891220007),(1184,9150621011627119288416),(1185,9150621011629736509529),(1188,783720353071489158),(1190,3449209),(1192,1008908577555570715),(1193,12987084341976047943712),(1195,126456320278555),(1196,8633918497494601515146),(1198,208915598876780),(1199,98967590600732),(1200,576514084523606048),(1201,103371644007166285533864018),(1203,3481959),(1204,576519583088295974),(1207,67797767510161627584789409332214644768),(1208,1288079523153321998),(1209,1135039059909247105),(1210,68727597834347),(1211,68917073685208373128274065),(1212,11142297321521979711530),(1213,16175112400),(1214,3506304),(1215,932341891634348167),(1216,9335079445721964552407),(1217,12322906976431257542670),(1218,136900540366993),(1220,96768768655499),(1222,1288072925815160849),(1223,7600869300870537412623),(1224,1085491219751624864),(1225,3481935),(1226,132503500562592),(1227,1085491219751575712),(1230,3416379),(1232,1715922041670549530),(1233,10552654602935211065435),(1235,9335079445721628926112),(1236,1040449725382910154),(1237,1139536065151492249),(1238,1139536065151606984),(1239,9335137994166656237728),(1240,3481903),(1241,1396217593001721878),(1242,1292563883072208918),(1243,16980418780),(1244,3449175),(1245,1558384023898275918),(1248,594280738806801738289658585130),(1250,12618392649933865271318),(1251,4722830383871055749134),(1253,1139534415615557660),(1254,9150593984536427307062),(1255,3416445),(1257,68008792688825782694953014),(1258,9335065932722649645114),(1259,14315123807345938333762),(1260,9335137998013403193519),(1262,896344759624742151614636867626),(1263,2176963526167573512214),(1264,172627285434394),(1265,3416411),(1266,11693407034073954409168349163387526339981811531782),(1267,968388282987126926),(1270,1523739),(1271,128652524994593),(1272,138555109933185),(1273,136355549806721),(1274,1117015865105063990),(1275,1008905284121591904),(1276,1135039057694302232),(1279,10551947485560401297437),(1280,136347495391259),(1283,15828342356412694454294),(1285,13208413754460270542886),(1286,1117019166458519654),(1288,9150670557827942449320),(1289,62266394973584953698418714),(1290,70370891841550),(1291,132505715417264),(1292,138554573062273),(1293,16913268829),(1294,1135039063399211180),(1297,576511335945879578),(1299,1053956125546889354),(1301,968388282986643591),(1302,208915598876764),(1303,1035927975893524519),(1304,138550948864172),(1305,576527279736946744),(1306,113812742193233),(1307,1135037413930401964),(1308,576514084792107040),(1309,123709555318944),(1310,2028404384168011861222355525255174),(1311,2170465435547780508135207559380998),(1312,1058448728514576435),(1313,3416435),(1315,8053899350),(1316,8633913992795529773222),(1317,75264229273503114548084790),(1319,265742617403506710),(1322,68727597629496),(1324,1396148323836420118),(1325,16912957609),(1327,132506990731433),(1328,13208332681418425950255),(1329,1884387),(1330,14020088509751603503133),(1332,9298239976027773534337),(1333,911198831170329051800814698543),(1334,70370891874318),(1335,1139543212648317098),(1336,1058448728581857422),(1337,1008908577555275827),(1338,1288061931168702486),(1339,2176968032516785356826),(1340,1139543212648267957),(1341,16710811702),(1342,1666385743700254775),(1343,2040035),(1345,3481963),(1346,1026923531123097761),(1348,11745468558),(1349,96218677321870),(1350,102266795638811),(1351,563003285104230429),(1352,3416427),(1353,576491542320398358),(1354,576519580135342127),(1356,576509136654090262),(1358,3408000),(1360,1666400588180938805),(1362,544997684231733304),(1365,1026944424662982860),(1369,508960090113040416),(1371,101716369547318),(1372,12618036865013211848759),(1373,138554573168849),(1375,12349341745),(1376,12148146336),(1381,1013430876330262673),(1382,819734300642893839),(1383,819750799357165583),(1384,576504186167099414),(1385,128104447197230),(1386,9298280533162692976668),(1387,123709823754385),(1388,576493191252230170),(1389,70370891874326),(1390,940939013525417482114432458781),(1391,72846451646456524242100439),(1392,8154420235271450837128),(1393,127005808066583),(1395,8412557567510642426009),(1397,132506990739625),(1398,13356005721448725102666),(1400,1026944424662892697),(1401,92919471218833),(1403,1612345298024603689),(1404,100059182276633),(1405,846849518089044367295929499720),(1406,12765709902292852490266),(1407,563012083009781840),(1408,900821639964467334),(1409,262466865186225991416331452422),(1410,1540281106246066246),(1411,8892380085057330995360),(1412,70376529608786),(1415,1053968769124950074),(1416,963853889651286044),(1417,576514084792041504),(1418,1053968768856514614),(1420,576529479565672540),(1421,15052993570294320398402),(1422,96768365953161),(1423,1892438),(1424,544999334170386520),(1426,114363102478471),(1429,576490992228941846),(1430,8486466158589753508040),(1431,157234122457102),(1433,1053956675907190982),(1434,130307229155533),(1435,13208413754460270772294),(1436,8389599324),(1437,70372704010266),(1438,1139533862571147360),(1441,123709354016928),(1442,7302553858654636807934968194465862),(1443,1040428282691272873),(1445,102816552386614),(1446,1062978719843991756),(1448,576487143736950822),(1449,4722803382066446860314),(1452,9298240006267967611082),(1453,238053864243226),(1456,70372704051226),(1457,16617114724944771795730637837180223498),(1458,12765709907790410670109),(1459,70730646913613844503167147),(1461,136904298537113),(1462,1288072926284922897),(1463,11585672299652529979439),(1465,1085491219214500000),(1467,86445796998753055089745952),(1468,138555109933152),(1469,576510785048805395),(1471,11342651537),(1473,11437526291493953937430),(1474,70372703862798),(1475,157242645282838),(1478,968388282986668167),(1479,8892389116445774422183),(1480,8634125667475641458857),(1481,10552465453942837608470),(1482,14020102025497214083123),(1483,1085496717980852429),(1484,72845455409661261185933454),(1486,842269349062525062),(1489,2028466291749552967052931537059858),(1493,576504185160417297),(1495,1288077323928805393),(1496,576510784042172438),(1497,269902967976462551764787347462),(1502,98416425255046),(1504,2068998919981883390543564107759622),(1505,1558314196654506013),(1506,247605539200129040543652315146),(1507,842273197621723275),(1509,1540281106246066198),(1512,96768432914478),(1513,12322934001327489499150),(1514,14020088512500718198876),(1515,1026919682966675598),(1516,222108463186019),(1519,1396148323836420134),(1520,12215279762),(1521,842273197286178962),(1523,8892357587952868163744),(1524,1135035756072116315),(1525,8892357587952868188320),(1526,96768164479022),(1528,1612416766616059942),(1531,9298276004824792498305),(1537,8486479672687237652682),(1538,8486322025807343861928),(1542,576519582752784426),(1543,112443752373287389384835154),(1544,247614002861602096447494873094),(1545,126451018653786),(1546,8597218666330316988586),(1549,1540279456911474743),(1550,1135039063265132714),(1551,8486511180284925698087),(1556,1049465171377447046),(1559,9187505471139035340972),(1561,113259361722383),(1564,1085491218744606873),(1567,927843780974043151),(1568,113262180548635),(1569,131953878499355),(1570,1062978719844016334),(1573,12987016787981905813536),(1575,163425616307353245215308726278),(1576,1026919682966675591),(1577,98967590600794),(1578,8412526042313250930856),(1579,819708464736944157),(1580,9298244509318241452204),(1581,1558347731826196508),(1582,101716571013289),(1583,833262149740863630),(1584,1080977166776803345),(1586,9150670557278186635437),(1587,68727597703197),(1588,123157785321530),(1590,1035929631335964806),(1592,8744783635362990448843),(1593,16912228445),(1594,1134986279055695888),(1596,1135030815652741280),(1599,1026923531257372819),(1600,8670987641421523443850),(1602,8892389114797312303264),(1604,138553566240928),(1605,136901010202784),(1606,819723857899733021),(1607,123705796304985),(1608,623994626140594960057253593254),(1611,1711436585998442525),(1612,70730683680984159992774825),(1613,1053944579802652841),(1614,13577348635934797389872),(1616,96768768688143),(1619,16711630934),(1620,106390194929469433955590176),(1622,1504246261309030414),(1623,1026923531458674856),(1625,12618036867212570648598),(1626,10201727009),(1627,1288061931168702478),(1631,7896134288640320413774),(1632,1711436585662947419),(1633,11142090152090762821673),(1634,544988887400505424),(1635,1085491219280551951),(1636,128104850071694),(1638,1085467577835462710),(1639,8855364996965891448886),(1640,1062978719843836079),(1641,8412728725739174199456),(1642,927841582420713487),(1644,16175136941),(1645,2351232),(1646,9298280541963685331113),(1647,70370489188366),(1648,1612347497450889254),(1651,125356876333224),(1653,8744810635517526139046),(1656,68727060914268),(1657,96768767614991),(1658,15772459214),(1660,16175112368),(1662,4722848400468722704410),(1663,579425459516324627911827079302),(1664,96768433111086),(1666,1558295504688332826),(1670,1288072927291588630),(1672,916151800548483178192161341490),(1675,13355924648408021327914),(1676,1117021358502240355),(1677,1269895),(1678,1058442681200779430),(1679,106390084321065885076029457),(1680,1026923531190263976),(1683,9298276004824792498293),(1684,124806650757288),(1685,1135039055613829232),(1689,1396163716932059174),(1690,12618117932005862875158),(1692,1085497267669557417),(1693,127005338452137),(1694,71032730772026571004960902),(1695,1058472918575866025),(1696,123707407597721),(1697,123706870669465),(1700,121509860958346),(1701,1026919682631098536),(1703,117659959230487),(1704,8486430115490425069607),(1705,8486186851289478258711),(1707,15385066493217537122333),(1709,810742502202146832),(1710,1425454),(1712,576510784042172430),(1714,1085495067438088337),(1715,1396163716999208998),(1717,93469629595694),(1718,15827788350986566361114),(1719,1008919572671488015),(1721,14942159963120948363279),(1730,123315045737123898500644930),(1732,1288055334098911249),(1734,1914089222441812010),(1736,1558296054712688666),(1737,576493191587774490),(1738,27202970889757340920266758),(1740,9150269686871960772624),(1742,32439284244505),(1743,1013428677307007121),(1744,78623671582742),(1746,96768768655375),(1747,132506722099345),(1748,96768768688167),(1750,792729753094307879),(1755,1085494515534741673),(1756,14351864157160289263626),(1758,265739867751890958),(1759,68727597654045),(1763,576508584750481434),(1764,1010267275345448851108805279782),(1766,1026944424863801489),(1771,13872496542763753201720),(1773,1288079524898250777),(1776,123709823770769),(1778,1085497266461343889),(1781,1085495068646301872),(1782,199027308986435),(1785,623997044324275582642374926505),(1786,932341341543014539),(1788,136905372786861),(1789,1558314196654546973),(1791,932341341542989959),(1792,1139536065151049873),(1793,1000289707918863523600560095266),(1794,8412526041763293757582),(1796,122407096840666035289022479),(1797,1116946039942357079),(1798,7674638252319962136712),(1799,1121528812259319953),(1800,1288168041557753903),(1802,896373164474025087224644976666),(1804,67707446533491134134747158),(1806,1026919682631073947),(1807,1080943082922696719),(1808,1139533863577780320),(1811,12322933991431280402446),(1812,123707407589521),(1813,1134986277444886544),(1815,16107044891),(1823,117659958722583),(1827,1062978719843836077),(1828,76169041687463665823301664),(1830,166029410197518),(1835,594245071879327059109264850984),(1836,1135039612953886896),(1837,1135035756072149085),(1838,265743168031735834),(1843,102261091418145),(1844,13208350699117684908079),(1845,12766142253354638237725),(1852,7626800101776549144912080545464376),(1859,132503500431505),(1860,927843781712404495),(1868,10201341985),(1871,136351925075995),(1872,1135020362305347662),(1877,8892393606851329269912),(1879,9298240005716868702286),(1885,9298239930392738668623),(1900,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec06282ad1479 0x17ec29880190406 0x162c0c88ded0bfe 0x2a0c3cb8ce10a9a) (w 0x277c381870112ce 0x167c0e889e114ee 0x2742928297035e 0x17a467581c7141a)) (q (w 0xac18389f31722 0x139c00e8d5d007e 0x18dc50040798092 0x120204fc96719c2) (w 0x14d431782ad0d12 0x17ec0c681fb086a 0x1c0c3cc82f50bfe 0x27e292864f013e))) (q (q (w 0x16242ff84ad126d 0x27c195877d0f3a 0x27414b852500f2 0x28340d7859f03a2) (w 0x2e442f48ceb038e 0xfc015830713e6 0x124273801d1aba 0x8c38a85ee80f3)) (q (w 0x5ac4f087050d22 0x124088803f08a6 0xae4172830d00f2 0xfe02480790222) (w 0x8c4fa81110b45 0xe453d86f28093 0x21f42a64079807e 0x2c5406d81af0d06)))) (q (q (q (w 0x221c0308257017e 0x1d944c988930e86 0x1af435f8b47133a 0x7d410181fb0d76) (w 0x1fec38e8baf0896 0x14b43ed813100f2 0x350c01c88970de6 0x20740e882710092)) (q (w 0x223c44888950f56 0x8c01f883d110a 0xc34187801d1aba 0xa3c02f40398056) (w 0x1cc0d78525058e 0x1845458257017e 0x22ac3a1889f0436 0x229c40f802b115a))) (q (q (w 0x22bc0e8889d1082 0x1fc0c387dd02d6 0x35741388c8b030a 0xc341878843003a) (w 0xe44418111015a 0x1bc422583070046 0x264c35186bd0eca 0xac64c403f8d7e)) (q (w 0xc3c01c884304e2 0x746ae8307061a 0x1cc10d8a8a8093 0xfc5b680a9113e) (w 0x5ac024802b0896 0x61403f81870fba 0x746ae82711916 0x2b4186830f1086))))) (q (q (q (q (w 0x8c01c88830222 0xfe01185ef060e 0x6bc03f89b502cd 0xb5c44f8ceb00fa) (w 0x1ff46f585e902d6 0x350c5c8831b0fba 0x19d445886a900de 0x210c138803f020e)) (q (w 0xc1c01580391106 0x3574011830f061a 0xe652d802b803a 0x321401fcb071cb1) (w 0xac0cf8279045a 0xb1a024c01d1aba 0x6bc014805d1482 0x32446f58a710426))) (q (q (w 0x1af437881a10676 0x67c13c8d4300fe 0x61c1b3801d1aba 0xac4f880390092) (w 0x1af43b28ce08093 0x84c12487350aba 0x35740118279182a 0x1242ba8039003a)) (q (w 0x15f202ec02b033e 0x15f202fc02b1a2e 0x17c2a283c90702 0x264c35d8a9100ba) (w 0x332403987350d7e 0x3054109824903ea 0x8c0cf82790aea 0xe400e8d5d0092)))) (q (q (q (w 0x18d459a405d8056 0x1f3c3eb8b2d00bf 0x1740cb84031a72 0x15ec2ba8c150426) (w 0x27c401180390092 0x3574015819f04f2 0x1fc0b34039803a 0x155419e807302d6)) (q (w 0x8c2018deb1a72 0x9e44f88d4306ce 0x746ae802b033e 0x1fc5b640498072) (w 0xc6c714816b0b86 0x9e44f88d4306ce 0xe400e8d5d033e 0x1760158049032e))) (q (q (w 0x10442e1807f1319 0x65c02e81ef0bda 0x350c21980390092 0x67c13c836713e2) (w 0xe600e8d5d0056 0x67c13c8ac1024d 0xe400e8d5d0056 0x65c2018b988093)) (q (w 0x27c4011807300fa 0x3574015819f04f2 0x31c44d4405d803a 0x1b4c1a4887502be) (w 0xcc29f81c10da2 0x4742c181d5006e 0x8b40118461142e 0x100c35684330072)))))) (q (q (q (q (q (w 0x9e40cb8eab1bd6 0xb1400e8d5d033e 0x1740b386bd0de2 0x27c403f81870b86) (w 0x1240b5802b06ce 0x164c2a883d08067 0x95c01985190b8a 0x1bc401c82c5035e)) (q (w 0x170c02e81670d7a 0x5ac1b3807f030e 0x37ac20180491d56 0x35740cf827913e2) (w 0xce0158197003a 0xc0c41a8d9d1161 0x10cc0d3803305ae 0x2fda019c02b06ce))) (q (q (w 0x3aac01980378476 0x35740cf8279032e 0xac0248039003a 0xe401580368067) (w 0x1864718256806f 0x746ae819f04f2 0x1740b386bd0de2 0x27c403f81870b86)) (q (w 0x1240b5802b06ce 0x59c24386ba80df 0x1fc0c385c300ba 0x5ac015836713e2) (w 0x7d403040798092 0x9e418183e300f2 0x1bc400e8d5d033e 0x170c02e81670d7a)))) (q (q (q (w 0xd9c4f8807f030e 0xdc024816b0056 0x9244c1857c806f 0x59c35f89930426) (w 0xdc2f583db00ba 0x746ae819f04f2 0x27c403f81870b86 0x5ac019802b06ce)) (q (w 0x1e41f140338092 0xce01581f50066 0x1bc2a7866907c5 0x14fc019825704b2) (w 0x9e44f880371422 0x746ae802b033e 0x6bc72e40338072 0x15f4118814304ae))) (q (q (w 0x2b0416683e317ee 0xcc0c28d4115ce 0x9e4116836713e2 0x746ae802b033e) (w 0x15428d40338072 0x37e460240378066 0xc6c34a8c2f0073 0x2c453f8d3c8093)) (q (w 0x305460285ed19ba 0xa4019802b0046 0x357413c825904ae 0xa6019861d003a) (w 0xc6c34a8039022d 0xcc01580230052 0xa600e8d5d04f2 0x33e401488490091))))) (q (q (q (q (w 0x746ae802304f2 0x36a43d840298066 0x9c29481cd0262 0xb344b9807f060a) (w 0x746ae831b0936 0xa43478a190066 0x187c21e40398056 0x68c0d080498622)) (q (w 0x746ae8023180a 0xa450c80390066 0xa5c0e640558056 0x1af437882c7150a) (w 0x9640d7807302ce 0x1fc02a8b4704ae 0x357401c816b030a 0xd43478a19003a))) (q (q (w 0x73201cc02b0052 0x1a3c1818027005e 0xe4138826d14d2 0x12346a7801d1aba) (w 0xac0148a190942 0xca017c0230066 0x37c65b40558c3a 0x24f40e6805d80e6)) (q (w 0x9b4534868f0606 0x9dc223802702de 0x9c4015802f0e4a 0x15400e8d5d0072) (w 0xad4326402f8052 0x9b453489730066 0x746ae803904e2 0x186017802b0052)))) (q (q (q (w 0xdb418b85110a41 0x25cc02a802f00c2 0x286401c827104da 0xac00e8d5d0052) (w 0x36740e640298066 0x124015868f0606 0x8c0c28ad513f2 0x2864019801d1aba)) (q (w 0xbe01580290462 0xbc18d8271006d 0x746ae823112e6 0xbe0158a190052) (w 0xcc18d8231185d 0x357413c8cf90052 0x33cc5274037803a 0xbd438286910152))) (q (q (w 0x9e401481f5052e 0x3fc0b5801d1aba 0xcc01b88490236 0x37cc03640398056) (w 0x187c0af80390e82 0x9e4014802b0046 0xdc424801d1aba 0xbe019802f006f)) (q (w 0x9e013871d0399 0x746ae831b087a 0x8c0af802903ea 0xbc50c84a113f2) (w 0x9a01cc02b0066 0x57c01481f50606 0x286425089f90046 0x9e0158033005e))))))) (q (q (q (q (q (q (w 0x25ca01bc0370065 0x286424680390462 0xa4019802b006e 0x9c6a54037805e) (w 0xd4136802904e2 0xcc0178a19091a 0x746ae803704f2 0x9e66d801d8056)) (q (w 0x594011807310d1 0x14fc002897d0d22 0x1fba014c12b003a 0x5bc409890712ee) (w 0x24640b5816d02e2 0xa6014802b906a 0x2262013c0270e29 0x188c31288e91b8e))) (q (q (w 0x4ac01580291246 0x1cc0b34029803a 0xbe00e8da08057 0x1c4448c8c7f04ad) (w 0xce5458df5012a 0xd647c81031069 0x3bc40980d502d6 0x47c4094037803a)) (q (w 0x1a44015816b02e6 0x34401b82c70dea 0x3174180828b177a 0x6bc04887ef00e6) (w 0x254388802903c6 0x70c44c8df51516 0x2f82014c8b90066 0x3282015c0050046)))) (q (q (q (w 0x194c496839704ea 0x217c48b88c306c6 0x1f1c3cb85fb1232 0x14941c085890516) (w 0xce00e866b1506 0x24c43338e6b1069 0xe042c4859f0066 0xac388829f11ae)) (q (w 0x19ac541897d0e96 0x248c29285fb0c02 0xa2c01487c70f2e 0x320449488f9003a) (w 0x2f1a015ca630052 0xae180802b0046 0x25f434889711069 0xce039801d11f2))) (q (q (w 0x24640118ae71345 0x23e44be869102d6 0x7401987ef04ee 0xcc00e80348067) (w 0x1edc5ca403380e6 0x740cc8b3b1446 0x22453640358992 0x9dc24d4037803a)) (q (w 0x12600e8ad08073 0x285202ac01d12f9 0x1c5423f4061803a 0x1be00e8baa80db) (w 0x2c2203cc8211065 0x27600e84210c06 0x7426285ad1631 0x5041c184b4813f))))) (q (q (q (q (w 0x2ae09e8422814b 0x3472056cba30789 0x91c59540b184de 0x2fe00e8d93052e) (w 0x142a068c01d12a5 0x7431c40d5803a 0x37e00e863a81b3 0x1752075c01d0bb5)) (q (w 0x7432d40f3803a 0x43600e85d6820f 0x143208bc01d0cad 0x742834119803a) (w 0x47600e86588237 0x28e208fc01d0bb9 0x745494121803a 0x52600e8784824f))) (q (q (w 0x1b120a8c01d0331 0x743e3415d803a 0x62600e8a9c82e7 0x2b620c9c01d0cd5) (w 0x7456d4195803a 0x66600e8adc832f 0x25a20cfc01d12c1 0x7458441a3803a)) (q (w 0x6f600e8b12834f 0x2a520e1c01d0b0d 0x745a841cd803a 0x74600e89c6839f) (w 0x16f20eac01d16a5 0x7473c41e3803a 0x7be00e8b6083d7 0x28ca0f9c01d1709)))) (q (q (q (w 0x745d841fb803a 0x7fe00e869c83fb 0x11ba101c01d1445 0x744e04215803a) (w 0x8ce00e8ca8845b 0x1eea072c01d01c9 0x74081423b803a 0x92600e8c0c8207)) (q (w 0x19e2115c01d0455 0x740854263803a 0x99e00e8cde8217 0x3862134c01d1531) (w 0x7403b427d803a 0xa1600e868a80ef 0x1cb2148c01d1425 0x7467e429b803a))) (q (q (w 0xa8600e82c8853f 0x25ba152c01d1ac1 0x7443742ad803a 0xae600e8396856b) (w 0x2792164c01d07cd 0x7406e42cf803a 0xb4e00e870c81bb 0x2dea05cc01d0171)) (q (w 0x7414942df803a 0xb9600e844e8527 0x5ca00ec01d0975 0x9e401f42f78de2) (w 0xbee23d8908807f 0xc462648d6d00a9 0x4e426481c305f1 0x64c2928d8c8387)))))) (q (q (q (q (q (w 0xc4e46888d305f3 0x2a0c1158c130b15 0x382c476422b8326 0xcae2f98116862f) (w 0x22aa19dc2971a65 0x1fa19ec8ad0346 0x157c6704345830a 0xd5e39d80548697)) (q (w 0x220a1b1c0731469 0xd9645688ab1cd2 0x22bc4528ab3113d 0xda60b8883086cf) (w 0x117a14fc297053d 0x5ec090436d81ae 0xdbe09c80e482f7 0x260444681710241))) (q (q (w 0x224444c8b391136 0xdc640e8461096e 0x12343fd817b1119 0x12dc1b8817b892a) (w 0x5ea1b8c81d08c2 0x5ee40e8461096e 0x22641838b391135 0x31620bdc4b702f6)) (q (w 0x25d444b8279060a 0xdd62ae889b112a 0x17a41bbc59f022d 0x34fc5a5437b84f2) (w 0xdd41bd85cb14c6 0x1e9c3db80d90aba 0xc1c44d86ef02a2 0x4821bac89908c2)))) (q (q (q (w 0xdee40e846118ae 0x123444684950472 0x5c41bd437586ea 0x2b5c3ed437b903a) (w 0x40c445417982f2 0x9040bc8ad7159e 0xdec4468aab091e 0xdd40bd881d1122)) (q (w 0xdd662b881c82f7 0x2aac40e837102f1 0x5e624782411122 0x36426a82d90ad5) (w 0x1bbc59c8a55022e 0x20742308885107a 0x5443db87a71132 0xb641d8889a85b3))) (q (q (w 0x12145f3851d112e 0xdc4246848f0482 0x7d412442d99122 0xe2c4348895162a) (w 0xe9c1ea835306f2 0x32dc0398acf0c46 0xb6428b8681110e 0x1a440bc837115ae)) (q (w 0x20744488aab00aa 0x3520bcc17b1106 0x5443a98c5702e2 0x20742308179111a) (w 0xdbc183888282f3 0x57c40e83751116 0x38043ed417b82f2 0x26ac24f847e85b3))))) (q (q (q (q (w 0xc1c44181391a9e 0x15439d874b1796 0x207423088911116 0x5ec446817902be) (w 0x1cec23089c48273 0x5ee0bc815f00aa 0x1184446817110f5 0x353a1b8c89b103a)) (q (w 0x4e40bd83710942 0x3234516417982f2 0x22640a887b7103a 0x4e609c889b02f2) (w 0x34120bcc3571795 0x2ce444c417b809a 0x5bc16c888c86e3 0xb6640e889102e2))) (q (q (w 0xb6616c8af90ff5 0x1fec4468dcd0fb5 0x22440b6817102de 0xb642704375903a) (w 0x2adc094437b86ea 0xdc2059c27b0166 0x11240598d4105de 0x2244247851f0816)) (q (w 0x12dc16c889b02d6 0x12dc072815e8167 0xdd444581330166 0x5b43fd816f0fb6) (w 0xdca059c81d06f6 0x64a094c32f0892 0x31a40de427b9326 0xdce09881ee86e3)))) (q (q (q (w 0x30121bac07b03a1 0x2b821bdc1a10416 0x48e22481231602 0xdfe44182a51115) (w 0xe0e17382eb0015 0x20d205fc0bf04cd 0xe1e413881f083a 0x5b43fe86491009)) (q (w 0x1ea43e68461070e 0x1fc65a816b081e 0xb411c802305b2 0x8e425b89ad060e) (w 0x202c0b6882c870f 0xe1c2058cd28717 0x8e426d84dd0716 0x228a1c3c16b196a))) (q (q (w 0xe2e0938179052e 0x5f66ad817d12bd 0xe460e4816b0e1d 0xc1c421813303dd) (w 0x38040d581a911e2 0x8c16c816b0082 0xe441c387af1396 0x10844128bca8083)) (q (w 0xe1e1b988a485b3 0x7dc0d683b90bf5 0x1a143ae82f5039a 0x4fc09d81b9036e) (w 0xa5c05f8127058e 0x1e5c0ae86930dee 0x5540f741b782e6 0x39244464155836e)))))))) (q (q (q (q (q (q (q (w 0x7363cb8172836f 0x241a0fbccbf1195 0x1b6402a42f58eaa 0x389c1f480ac8723) (w 0xe562648d908727 0x1394183836f13a9 0xcc419688f1105a 0x146a1b7c4b70666)) (q (w 0x187c0af836f062a 0x14f429c864d0c42 0xdbe09980e4862b 0x3d41cbc17911e1) (w 0xc5423084a11016 0x187c310815f1122 0xc5459c8918862b 0x6ac0d481a510ca))) (q (q (w 0x2f0c41643a7896e 0x278c43288f10842 0x6a40d281ab0312 0x1184220851a8757) (w 0x1c246eb8b2105ae 0x25341d588e10c46 0x6940d58d2702e6 0xe9c18a89190352)) (q (w 0xe9c0118890874f 0x23c40e58982874f 0x64c4c98cf51222 0x10441a683db119e) (w 0x6ac1d389150bce 0x14ec29c81a9034a 0x272c6ab81888397 0x23c44db84b7065a)))) (q (q (q (w 0x87a1d3c9110396 0x97c6028989060e 0x357459983db023e 0x2cdc73481af066e) (w 0x1c24292855f0696 0x6ac31386231122 0x246419881a9034a 0x1e340b98765062a)) (q (w 0x233c1a689150326 0x87e0e58911074e 0x6ac10f836f1095 0xcb44e581a9034a) (w 0x72c47889b7096e 0x195418388a8843f 0x21fc2cb837903ea 0x69429b81ab043e))) (q (q (w 0x12dc29d832d1396 0x72e0e588f1136e 0xcc419989b709be 0xc562d082f8843f) (w 0x21fc1bc875b11e1 0x21940e588ff0a6e 0x6a40d281ab043e 0x23fc3d288f08663)) (q (w 0xcce10f88650396 0xd360d281ab0352 0xde41f28b2d119d 0xcc4488852515da) (w 0x72c47f832d122a 0x2a44425870910ca 0x6940d5821f0312 0x25ec196c3db0352))))) (q (q (q (q (w 0x187430f834d07b6 0x273c27e8a2c8663 0x219469381891642 0x6ac0d481a5043e) (w 0xf6c4bd89151232 0x69438481cb11fe 0xd3619881ab0352 0x188c37c875111e1)) (q (w 0x21940e588ff069a 0x6ac0d481a5043e 0x6940d483330662 0x330447843318356) (w 0x23fc6938189139e 0x69410f88650396 0x46a199c1ab0352 0x5f42698e87065a))) (q (q (w 0x21940e588ff105a 0x1d4c30f861d0662 0x6940d5821f02a2 0xbbc32684610352) (w 0x46e29e85390666 0x202c07a846d072d 0x188442588910236 0x6940d583330c3e)) (q (w 0x46e0e588ff0352 0x38020bec26506e9 0x166465a41a58236 0xfc449841a98236) (w 0x1f9471581188357 0x5d60ba87fc8397 0xc6a10fc9ed032d 0x10fc0a542659366)))) (q (q (q (w 0x46c0c282070a3e 0xcc60dc81a2865b 0xcce6ae8c3304cd 0xcd21a6c2eb1329) (w 0x46c4d343358236 0xdd608d89ac86df 0x52a1cbc11b0911 0x46c555414b8236)) (q (w 0xeae08d840c874f 0x321d8c11b15e1 0x46c005400d8236 0xed608d8bea8017) (w 0x26aa1dcc11b10ad 0x46c62843c98236 0xf4608d863e879b 0x31fa1cec11b0739))) (q (q (w 0x46c62a43e38236 0xfa608d8bd687cf 0x37321f8c11b1a41 0x46c70e43f98236) (w 0x102e08d8d4a8813 0x1e2a206c11b0f79 0x46c41f440f8236 0x107608d8e048827)) (q (w 0x26ba20fc11b195d 0x46c67344238236 0x10ce08d8cd28857 0xfea21bc11b1909) (w 0x46c00343fb8236 0x10f608d8442800f 0x9d2220c11b15bd 0x46c11742758236)))))) (q (q (q (q (q (w 0x89608d8224845f 0x2a12221c11b15cd 0x46c10344458236 0x33608d80cc840f) (w 0x1662223c11b0a59 0x46c094444b8236 0x46e08d83828253 0x2cf207ac0f51705)) (q (w 0xe0e187831b04e2 0x20a41828d9d1149 0xbbc176880713ee 0xba6011888d05d2) (w 0x20a44fb8303070d 0xba418d827104da 0x29ca174c023111a 0xe1e011888d060e))) (q (q (w 0x57c6eb86231285 0x24242a1860314aa 0x5cc150894d070e 0x8c48282e7100e) (w 0xa8616682e9120e 0xc3c1c3c9751211 0x240c48282a113ee 0x182150c2e9120e)) (q (w 0x7840f38da50472 0xa84175880701de 0x32720f3c023111a 0xe0c1c342a184be) (w 0x2414174890703ce 0xc1c01f41e79206 0x20a40988e5c807f 0x22941668023111a)))) (q (q (q (w 0x27dc1188257035e 0x2b0418d803f1936 0x20a20f3c1e704f2 0x111412bc8a506e6) (w 0x8c446811119ba 0x37a088c27903ce 0x59c3018077057a 0x3324348894d00e6)) (q (w 0xaec02a81730aba 0x5ac44689091cb2 0x241c011827903ce 0xc1c12b40778222) (w 0x3052088c023111a 0x44472c80770462 0x20a203bc02304f2 0xc1454488a500ba))) (q (q (w 0x79c0b58023111a 0x17602e82588223 0x1740f1c1f503c5 0x111445288290262) (w 0x79c0b5888d1db2 0x17603b802304f2 0x27dc52f81c719d5 0x44402e830d060e)) (q (w 0x33c202ec27900ee 0x241418389091436 0x229202ec90300ba 0x2234414813103de) (w 0x17602e88a50046 0x22da03bc0ad1959 0xc8c53e40ad8c46 0xe42088c1cd0642))))) (q (q (q (q (w 0xc8418e81cd81fe 0x1f241c640ad815a 0x44444e821319a2 0x79e0568a63056e) (w 0xf0a088c1111139 0x178c36688b504f6 0x298c18f831d19a2 0xadc0f3811107b6)) (q (w 0x259c0c94111815a 0x21ac0dc854d03cf 0x22f4191831d0222 0x187c0764111815a) (w 0x167c13c85e881db 0x2a0c2a385890aba 0xc740b981930eca 0x44445f8323063e))) (q (q (w 0x21aa13dc0ad117a 0x44445f827b0662 0x44618e80ad117a 0x17fc46182bf01d9) (w 0x1d943cb8b370a9a 0xc8c18e81731372 0x22f408888c10642 0x189444240ad815a)) (q (w 0x189c44240ed815a 0x18c449a4111815a 0x5cc39d876508aa 0x18844618055034e) (w 0x3b445e8111116e 0x22141908323063a 0x75c0df40ad815a 0x20c0a0816481db)))) (q (q (q (w 0x2a243cf841c8223 0x2e320dfc21303be 0x68410641d7880e 0x83606484568343) (w 0x57a13dc6030c79 0xade19b83510292 0x36e2174cad7074d 0xc760568037009e)) (q (w 0x2b40b38e0902c5 0x4f400b8bc0863f 0x65c1c884690096 0x2b4210817900c2) (w 0x3ec57b82c28643 0x16241138c4f178a 0x14942fa84ad0492 0x1d9437881891522))) (q (q (w 0x2b409e814102e6 0x151c1ad80d88587 0x1b5c53c43238aca 0xe60c080388663) (w 0xf840888db90859 0x1540cf81210d22 0xd6c1724351815a 0xe0e05684fd085a)) (q (w 0x2d8a117c331045d 0xefc0cf4331815a 0x1494493438784d2 0x1543958076871b) (w 0xe9e717819680ef 0x118424782d911cd 0xf863ec8266877f 0x110c49686fd115d))))))) (q (q (q (q (q (q (w 0xf846ae82770072 0x24bc26483bf1b3e 0xfcc0b787ed034a 0x20cc47b83a702d6) (w 0x14ac5ac43a79c5e 0x69400483f91a92 0x6944978311124e 0x1fc717883311ee)) (q (w 0x23541d380ff11ce 0x5bc03e8102877f 0x23dc46a83bf0fda 0x187c49643bf9066) (w 0x387c08143e18dfa 0x113e3f6816f1aba 0x187c0d182bf1a21 0x1cc5218a27066e))) (q (q (w 0x172c49381030312 0x23dc49783e1115e 0x298c49080ff11ce 0x1fb40b7844f0792) (w 0xefc311883311ee 0x3fc473800900fe 0x123c1df8183074e 0xe9c07f807f11ce)) (q (w 0x60c01188968307 0xefe0568a3e874f 0x21f0c0ad0f65 0x2b43424001815a) (w 0x114e0568686889f 0x136222ac0ad0b61 0x2b44eb4459815a 0x11be0568b1a88cf)))) (q (q (q (w 0x19fa238c0ad0cf5 0x2b43c74473815a 0x1206056860c88ff 0x6ca242c0ad189d) (w 0x2b403441b3815a 0x121e0568d8480d3 0x35ca1c4c0ad0711 0x2b46dc4489815a)) (q (w 0x124e05684d08923 0xc9a0a2c0ad0289 0x2b42414327815a 0x125605685908907) (w 0x22a131c0ad04c5 0x2b4156408b815a 0xae605682b8855b 0x372167c0ad059d))) (q (q (w 0x2b414940dd815a 0x10b6056842c8527 0x3332056c0ad02a9 0x8c34041558046) (w 0x98e0b88262892f 0x2c210cc5c90431 0xbcc10a40b1971e 0x22341a787da842b)) (q (w 0x17346ae4499912e 0x127e07f8060893b 0x2b3c3f5829f0fb9 0x15434881651b12) (w 0x89c242429f9aba 0x89e1c08d170b12 0x3220f3c1e719c1 0x182250c359073e))))) (q (q (q (q (w 0x178c6224387870e 0xb5c40044a38806 0x11c434142d791ae 0xa4e14982f8894b) (w 0x55c5e584ff01c9 0x31b412d415982b2 0x129e01182771c52 0x109c237838508a5)) (q (w 0x80c0ea84b30026 0x1d2c0998103032e 0xe640de420380aa 0x15439583dd078a) (w 0xd6c238842c870b 0x12ac1e183c5002e 0x4821e1c111027a 0x119a213c46708ea))) (q (q (w 0x444248835108ea 0x2ca255c0550d22 0x201a056c023015a 0x26a42bf44b18482) (w 0x123421e839d0506 0x26441da8b730916 0x1324410439d8806 0x1fa21dac62b1672)) (q (w 0x12240ce443d9142 0x12ee3008116891b 0x5b41ba88210511 0xa2674c84b10472) (w 0x146a245c48b0f51 0x187c14442e985d2 0x8e4245816b05d2 0x10cc00f85f08513)))) (q (q (q (w 0xa241f982870822 0x7e0b5823905d2 0x32d2144c4730e35 0x1e441b401f803e) (w 0xfce67889ee80f3 0x2aec1f98e470855 0x146c02084b703d2 0x1f74531816b0a3e)) (q (w 0x1fbc3f187f10dfa 0x188c03c816f0fda 0x123c28d80410c3e 0x5ac01180b3003e) (w 0xc08d83c687e7 0xd541cb800e8237 0x1c0848124801f 0x160c66c811b001e))) (q (q (w 0x30e451d81e90c46 0x112421f839d0c3e 0x146c28f83f30756 0x3e0b5801f091e) (w 0x2fe05f8e8904cd 0x5743498b3916dd 0x42602a874b0596 0x38a413b882b1461)) (q (w 0x367c01181091aba 0x424182842a8213 0x14ac5bf8abb169a 0x12dc51d86230c3e) (w 0x147c2088d9f0a36 0x146c0208109891e 0x5ac00f848f001e 0x5ac579801e801f)))))) (q (q (q (q (q (w 0x257c0b889f68083 0x10600780410237 0x399c092c9ed03dd 0xc1401180b304ae) (w 0x3a1a020c041001e 0x7e00f804105ce 0xb2e48281711065 0xc3434f861f0e9d)) (q (w 0x3c00f82cb0082 0x8c059825702e2 0x7240208303001e 0x60c385400f801e) (w 0x10612a8d5c803f 0xdb20c1c0911ab9 0x140c083425586aa 0x3ca12bc48101e6))) (q (q (w 0x95c1f78cc50ca6 0x1e1c3d382d501b2 0x6240a881fb139e 0x319c41840d988d6) (w 0x22b2079c9291256 0x22544188373060e 0x3ce30f80f30046 0x20c20fdcabf03a1)) (q (w 0xc1c72d80570266 0x8c44a80ff06d2 0x3cc47288f50842 0x17f425f883080af) (w 0x23d42108057115a 0x3cc47280ff06d2 0xd2202bc023112a 0x65a079c4670d8e)))) (q (q (q (w 0x5c0d14257827a 0x14412442cb802a 0x7646614355809e 0x82e1058d5c83b3) (w 0x35720efc1df1ab9 0x14040cb41bf837e 0x37452a43699116 0x12c1cf820c81bb)) (q (w 0x48439d8359002e 0x154134819700c2 0x213447782d311da 0x2114250420d82f2) (w 0xe1c090819f119a 0x65c030804b002e 0x9a402a873b08ae 0xdb600b808a85a7))) (q (q (w 0xd6457d86c70859 0x4840cf873b160a 0x9b40d0435980aa 0x113c36841a18046) (w 0x2544476426d8382 0x20c09f826686e7 0xb540e086cf08e6 0x1bdc14b8a59058e)) (q (w 0x3f422941c182ba 0xc840ea849501f2 0x9bc1bd435986b2 0x23cc475832084df) (w 0x15dc212437b90aa 0xe5e1f7819e870f 0xeae4458dfb1039 0x205c4f682cf1a09))))) (q (q (q (q (w 0x2f0c39d86910156 0xb3e02a874b0842 0x2a341ac817b0549 0x1543a5888d1106) (w 0x10840c48a4309ae 0x1c54190837282f7 0x184426b817b01fe 0x1540c486911486)) (q (w 0xf9a0bdc15f0842 0x157c06c43218462 0x312c08588d681b3 0xdce00e88f486b3) (w 0x220c40e82631115 0x98e446888f107a 0x22c4441850f0955 0x1543ab8233114e))) (q (q (w 0x1d1c59943c7914a 0xfce311816087df 0xf8422783411609 0x2ac05281ad0eba) (w 0x180c11d809d013e 0x22cc200873b0e96 0x1ff40d2815d00aa 0x210444f88b10fba)) (q (w 0x3ca0d6c421114e 0x5a41ad801708ca 0x1004686839102f2 0x1d2c25a839902ba) (w 0x5e072842100aa 0x462079c0ff163d 0x1eb208cc3dd099e 0x22c445288af07ca)))) (q (q (q (w 0xd644964169913e 0x11d4156410b8216 0x8ee08c850f08de 0xc4a156c0fb02cd) (w 0x31a425943598456 0x21b21eec8a313da 0x39427980f90732 0x11e422a43e18026)) (q (w 0x5a4559878708ea 0x227c1f288a702a2 0x1edc6604169915e 0x1d40b2442582a2) (w 0x10ce24786148857 0x312a224c37907b1 0xf5a1e1c3e50786 0x279c19a445787a2))) (q (q (w 0x2346ae433587f6 0xffc3e783b2811b 0x14cc08b43fb8806 0xe7c22a446f8a6a) (w 0x24e444f4325864a 0x21e04382ac873f 0xd0c16f811108e1 0x6f41c086910706)) (q (w 0x22b402a819f05ca 0x2104455889f073e 0x134c41742ad914e 0x146c1a28b8685cb) (w 0x29641668e288687 0x8560b986f1042a 0x188c30a80ff170d 0xdd21c1c0550d22))))))))) (q (q (q (q (q (q (q (q (w 0x13dc28d889b0f52 0x117424b8c9708ab 0x222c4438883103a 0x1a441c188990272) (w 0x8c0a880550f6e 0x74c0c5826c8903 0x9b630e848083a7 0x120646981c31045)) (q (w 0x346068836b0f21 0x70202ec05d1ab9 0x310409d884d002a 0x7f45c982c71d3e) (w 0x1543488061032e 0x5614b81730de2 0xc3c13b830d07cd 0x520e0c18102fe))) (q (q (w 0x5630e853f01e6 0x95c238842d084d 0x8cc0438111078e 0x2294451889f0a1e) (w 0x5445388411162 0x1543a986910c3a 0x56136802302a2 0x54079c02304c5)) (q (w 0x74c163401584da 0x44614b8a590276 0xadc0308363033d 0xeac0c289d28277) (w 0x1543a5888b02f6 0x14fc57180230c2a 0x8c00a86230776 0x29d440e40158706)))) (q (q (q (w 0x1543488883002a 0x120200ac0230706 0x5ee4e789e3133a 0x74e45183f302f1) (w 0x2b619d818b0159 0x3c01681730de2 0x62e01180150166 0x22c445189ed002d)) (q (w 0x5cc3cb86110316 0x8c05980ff0a7e 0x357400a800f005a 0x9dc0e441fd8c3a) (w 0xb34119c16b0636 0x3fc14b812704c7 0x3c01680230166 0x74c1318a58824f))) (q (q (w 0x2cc07f81730de2 0x54007802d0046 0xbbc11c41d383fa 0x540e982638466) (w 0x49405941d383fa 0x892136c023002a 0x24415bcde1080a 0xbbe0b7881e8123)) (q (w 0x1c43f143638fba 0x244092836280e3 0x2cc0b581fd03a6 0x3220fec0150046) (w 0xce41a08c1b0732 0x15439d81490f82 0x18740b0433980a2 0x1543958bd30672))))) (q (q (q (q (w 0x22bc74488a5017e 0x62c4538841113e 0xb401180b301fe 0xce60fe8015001e) (w 0x704459860301b9 0x5840bb81750fba 0x227c45788a51162 0x2cc00781271082)) (q (w 0x98c0fe8023002a 0x37619c8d5d002a 0x4f423283930359 0x1cec45181791a6a) (w 0x14fc05f80550e56 0xb401180b301fe 0x229c06e8015001e 0x3a24457889f1082))) (q (q (w 0x18740c588b103fa 0xf6c6568822817f 0x6c13484610a3e 0x4c409f833b0222) (w 0x7bc39586f102ae 0x3fc0b5805502e6 0x8c059800f005a 0x3740fe80150a7e)) (q (w 0x27b40724111817e 0x228c230851b096e 0x1f7471482cd0716 0x2fc6ae811105de) (w 0x2cc07f816b01ba 0x54007802d0046 0x3760a182d8817f 0x1cc06e8dbd104d)))) (q (q (q (w 0x147423084b7044a 0x3fc0b584031322 0x2cc14b800f005a 0xd0416740dd8046) (w 0x2644211889f1166 0x5e41c8846106b6 0x2cc07f816b0a7e 0x228c21088a70046)) (q (w 0xb413680bf03a6 0x144a00ac015001e 0x2fe0b58363050e 0xb1a088c14306e5) (w 0x1a4c0b986f10652 0x11846cf412782ba 0x7468688d28263 0x15434880ff0222))) (q (q (w 0xfda088c00f005a 0x240a09fc9ed1a1a 0x2b4059405780ae 0x2b6011800f005a) (w 0x76011801d0165 0x5861ec887110d1 0x17fc2fd84350851 0x21e43018a4682eb)) (q (w 0x23cc4928921097a 0x3ce09280f28317 0x6b61f583250379 0xacc166818103f5) (w 0xb1c5ef87e302b6 0x255c6218a2f02fa 0x1bc46ae80230286 0x70614b801502e6)))))) (q (q (q (q (q (w 0x2b20e9c479072d 0x9620fecd5d05ee 0x36401641e383c6 0x1f0c17c40d9801e) (w 0x3fc13c812684d3 0x8c059800f005a 0x8c059829703fa 0x326c1908c04824f)) (q (w 0x8c13c82331582 0x124a0fec16b002a 0x312c0a28cad06b6 0x227c156839f06ce) (w 0x5443a988a5114e 0x56c45780550e56 0x220c07b80fb08a6 0x21044568b0f06aa))) (q (q (w 0x33841ae83468467 0x9b645688ab067a 0x12b40cd84850491 0x17ec2ff81750586) (w 0x8cc1dd826d057e 0x423987310e36 0x229c07f80fb01ee 0x1d9444188ab1082)) (q (w 0x2c3c1aa81730f2e 0xab44514001915a 0x5d600a80f3114a 0x12e42168479181d) (w 0x2bc1a78d1f0952 0x95c3d0808b08e2 0x5d41dd88a308fe 0xd5400080610596)))) (q (q (q (w 0x22ac42088a7161e 0x5443a988ad114a 0x5401181730f2e 0x611f80f3115e) (w 0x22ac1a5861f1161 0x113c7014175915a 0x7d402382a705f2 0x96c12e887307d2)) (q (w 0x229c0ba81af036a 0x1d9445688ab1082 0x3dc07d88af02e6 0x220c38a8615032e) (w 0x1a44000816500e6 0x5401180f300aa 0x3dc14483468003 0xa4a023c0ff01f6))) (q (q (w 0xa3c1df4175862a 0x18416380850532 0x329a0cdc1730de2 0x22c40ba819b01fe) (w 0xd9419e834b0ac6 0x1d944568841114e 0x8c44181b902e6 0x46ae80151156)) (q (w 0x229473380f3115e 0x50414f400181e6 0x21041dd8da7008e 0x260a0bac0231106) (w 0x3a241a882b909fa 0x21044538175113e 0x15439588ad114a 0xd742ae823f0002))))) (q (q (q (q (w 0x22ac44181b9067a 0x8c0b9876506ca 0xa7a0bac0f3002a 0xeec6d3804706aa) (w 0x8fc58788ad1082 0x6e419e835d0aba 0x1d941b288ab1106 0x66e00a802302e6)) (q (w 0x1b9c13584930591 0xc740ed814508a6 0x7fc0e8835503f2 0x66c44f8e89006e) (w 0xd9419e835d02ea 0x22ac42088a70372 0x5cc3b288ad114a 0x5458780010b92))) (q (q (w 0x3cc44180f701f6 0x2a3c45941458046 0xf2c52483db061e 0x124c029845282eb) (w 0x167c0de82f90b12 0x15742f685e907b6 0x6bc19e8ce106ba 0x357413c881f02ea)) (q (w 0x229c07d80f7028a 0x229444188ab1082 0x2a440b98765115a 0x2c3c00080230312) (w 0x1f720a2c0f3002a 0x3a2403d855d1b4e 0x5d600a802306ca 0x6bc0fa826919c1)))) (q (q (q (w 0x357413c825b04b2 0x514030807302ea 0x5cc3b288ad1156 0x516000801501e6) (w 0x357414381b904c9 0x5dc0fe80ff0fba 0x5140b5800f005a 0x22ac0b986f10002)) (q (w 0x22940118883002a 0x113c104400181e6 0x7fc0e8804f0446 0x13e07b80fb02b6) (w 0x75445881d308cd 0xcd4451842f0c3e 0x20474485050922 0x1f74027816500e6))) (q (q (w 0x22ac42088a702fa 0x22bc0008585114a 0x185400a80550d22 0x3cc011888301fe) (w 0x74c0238a0a828b 0x228a0bac1730eca 0x22c40ba81778282 0x22ac42083bb0c3e)) (q (w 0x18544578015114a 0x3cc011888301fe 0x14422983888337 0x2f4c1c283c30872) (w 0x66c44f83671896 0x22ac42088a702b6 0x22bc0008585114a 0x1cac34881510ea6))))))) (q (q (q (q (q (q (w 0x3dc07d801500aa 0x66e01180f31106 0x22c40ba804d07b9 0x22ac42083bb0c3e) (w 0x18543a588af114a 0x66c0b2888301fe 0x8c07980550d22 0x8ec0b44175802a)) (q (w 0x1f7422980391162 0x5d444f806f0106 0x2104453819b02ca 0x42c288a51156) (w 0x15434881510ea6 0x1ff407b80fb002a 0x3cc011888301de 0x6b201cc1451aba))) (q (q (w 0x1f72037c1510f0e 0x1cc03a825b04ee 0x119c248817702ca 0x2a9421d860300de) (w 0x187c45881eb03a6 0x22944558841114e 0x5443d388af0b0a 0x185400a80550d22)) (q (w 0x40a28d5d01fe 0x220c01c82bd035e 0x2f4a01cc02301e6 0x146041816500a2) (w 0x22947338039043d 0x4bc215403981e6 0x2e641ed837080df 0x229413c845d00e6)))) (q (q (q (w 0x8c02a86910072 0x204581408381e6 0x22cc0b281d515fa 0x3574319804f1146) (w 0x22ac42083bb0106 0x298c0008585114a 0x1543a586910072 0x220c07b80fb002a)) (q (w 0x104a041c02301e6 0x1f740c08b7f1582 0x9e422e807300fa 0x15434880390002) (w 0x8c44180ef0ffa 0xe60798083113e 0x4be6ae804f006d 0x2104041889f0072))) (q (q (w 0x3cc44180151156 0x87c00085850046 0x607988a51cce 0x48a01cc245023d) (w 0x117c644808386a6 0x4242478c79065a 0xd1430a83c9040e 0x407380ff00fe)) (q (w 0x2e1c079c0231106 0x183a08fc0550d22 0x5fc0d0884305ce 0x123c1a280e7002a) (w 0x220c03f80ff0c2a 0x161409780010046 0x220c00a88ab1082 0xac41f3412f8046))))) (q (q (q (q (w 0x38a413b81a11036 0x1cc6ae87dd094e 0x4bc030804916da 0x154348811f113e) (w 0x117a097c0150002 0xcb41fe814b0106 0x244247851f0a36 0x3fc03f83450c2a)) (q (w 0xe2041c0e70002 0xd1c2338a0b07da 0xe62af847d08ee 0xb6c08a8069029d) (w 0x11cc38d8039118e 0x3a43ed807508e2 0x187c3fd89a3030e 0x185444d83c906de))) (q (q (w 0x4c1f080db0332 0x1a443a587650d26 0x1ac43c387a70f6e 0x1540b9815d03e6) (w 0x222c546881d02a2 0x223c41e8139112e 0x161400080831126 0x5401183bb025e)) (q (w 0x10f43f74039843e 0x90c1ed861f0fda 0x147c6cf8d8902ca 0x7040ca8615091e) (w 0xa5c07f807f068a 0x1a446ae812f0002 0x1a600a803900aa 0x7cc56781871b3d)))) (q (q (q (w 0x65a03ac0230272 0xe403a81c100d2 0x38a01cc12f0002 0x1a61868375001a) (w 0x39c0bf81a1055e 0x1fc2478a3b0a3e 0x69408440db868a 0x35740e0803716ee)) (q (w 0x1854247834301b6 0x407f807f068a 0x1543488a63025e 0x115206dc039002a) (w 0x221c0f98199092e 0x36c09c888b103a 0x1edc348874b0d26 0x8c0a8805502ba))) (q (q (w 0x36e01c812f0002 0x65c54682150381 0xe406d80010046 0x1cc5cc4039825e) (w 0x8c03a82a504f2 0x8c03f82b30806 0xe4201844b023e 0x2e5c4f681970002)) (q (w 0x1d601c801514c6 0x4a40918c65000d 0x187c28f8c790946 0x236c066848f0212) (w 0x87c073807f068a 0x54531822f0002 0x3572003c03900ea 0x8540cb8061187e)))))) (q (q (q (q (q (w 0x4003861501fe 0x226a003c12f00ea 0x222c546881d006a 0x8bc011812f000e) (w 0xe403a801514c6 0xd8c0988178800f 0x3c016816b1146 0xb407f8001024a)) (q (w 0x8c00380b3001e 0x228c659889e806b 0x3c462040399156 0x7bc71481570286) (w 0x296405682cd1aba 0x1cac39d86f70072 0x401a805502ba 0x3c01680ff002a))) (q (q (w 0xd601180070166 0x1c00080dd017d 0x49c1ab803880eb 0x3fc00a803500ea) (w 0x1c059800f005a 0xc43440078046 0xe0118a2700ce 0x10ca01acd990589)) (q (w 0x89201cc07f01fe 0x1a440798b2f00e6 0x10146f08055032e 0xa7a03ac9ed0002) (w 0x8c00381970106 0x226c09c836e8107 0x2254445881d0386 0x1a4c3db80f30106)))) (q (q (q (w 0x5740a881970e96 0x4011800700aa 0x151a03ac07513da 0x1b4458a81a301da) (w 0x3a4001844f066e 0x1bc0398013159e 0x20743ed87fb1b12 0x224c41e889506fe)) (q (w 0x65c04186910eca 0x1c00a805502e6 0x61c0c289ed0046 0x2012001c0750002) (w 0x12cc62d83b102da 0xcdc1e983790752 0x378423084b70292 0x1cc0b584051b3e))) (q (q (w 0x2cc07f89ed04ce 0x3c02a874b005a 0x582037c0010046 0x12cc54483790436) (w 0x81c00e84b71aba 0x1c465a89ef06c6 0x154039874b00de 0xb405980ff04ce)) (q (w 0x8c4f68003001e 0xe00380150002 0x3fc0d281090c29 0x27b4000819700fe) (w 0x12dc1748d4e803b 0x1d2c44d84f1034a 0xda401180550622 0x22544458887103a))))) (q (q (q (q (w 0x1c0008023003a 0x1a200ec9ed0006 0x5fc20a84e5061e 0xa7c1a1851f1476) (w 0x1a44073807f0072 0x40118055032e 0x744f68003000e 0x222c2c0888680d3)) (q (w 0x8c00e806900df 0x65a00ec003000e 0x1bc034c001068a 0x4011801d030e) (w 0x764f68003000e 0x28c416282311b59 0x1be7148277059a 0x1bc6ae81111d11))) (q (q (w 0x99c039815d0dee 0x3c4f6802d01fe 0x1c00080230166 0x317c02c80b480df) (w 0xc3c15882f103da 0x4fc6ae8e2904ee 0xc0378447034a 0x1cc02a869102d6)) (q (w 0x27b401680ff04ce 0x8c00e80b3001e 0xc3c4c740598002 0x2362037c17f061a) (w 0x13e203ac8c902f6 0x1bc03a807d0ae2 0x32d44f783630666 0x3fc0c4826700b2)))) (q (q (q (w 0x5ac007802d0166 0x1c00189ed003a 0x78c1b1401d8046 0x1666198d5d04f2) (w 0x1be00e82dd0001 0xfbc11283cf1805 0x100c1ce89910a3a 0x48c012845e80eb)) (q (w 0x108c63c843f15c2 0x18543488343132e 0x154073803900fe 0x27b401181970522) (w 0x1c000801d00ea 0xa92012c06f002a 0xe6441888b09ee 0x1d4011806f004a))) (q (q (w 0x540038001003a 0x1184166838a804b 0x1044143851f0636 0x3fc133807300b2) (w 0x94007802d0166 0x8c003801500ea 0x1e4f6801d0002 0x61c00180690071)) (q (w 0x8c4f6800702d6 0x2acc49740018002 0x3a8417a846b01a2 0x1cfc46b40038216) (w 0x1e94445400791a2 0x2a3c23d40159136 0x286c06a401d833e 0x3572012c0550eae)))))))) (q (q (q (q (q (q (w 0x84c6ae403984ee 0x1a604a8d5c80b3 0x2522037c23f012d 0x9e46ae4075847e) (w 0x20e11f821c80fb 0x357204ac2111ab9 0x94c6ae409784e2 0x26e11f809a815b)) (q (w 0x357205fc2511ab9 0x9cc6ae40cd838e 0x3565458d5c81a3 0x357206dc5531ab9) (w 0x2f1c6ae40dd90d2 0x3a61e68d5c81c7 0x3572076cc911ab9 0xf8c6ae40f19902))) (q (q (w 0x42e1f48d5c81e7 0x3572088c3f11ab9 0x8fc4ac41159bfe 0x48e60a8d5c823f) (w 0x3572092c23f16cd 0x197c6ae4127883a 0x4be0bf8d5c8253 0x3572098c4371ab9)) (q (w 0x27646ae413f99a2 0x5166db8d5c8287 0x35720a4c2751ab9 0x110c6ae414b9036) (w 0x2c60588d5c829f 0x35720abc4451ab9 0x172c6ae40938126 0x5d611b8d5c82d3)))) (q (q (q (w 0x35720bbc97f1ab9 0xac6ae417b8f92 0xce0198d5c8057 0x3572014c0291ab9) (w 0x9bc6ae417f973a 0x6661c78d5c832b 0x127201fc03f1ab9 0x129c6ae419b847e)) (q (w 0x68669d8d5c833f 0x35720b0c1611ab9 0x2446ae41ad84c6 0x6d63c48d5c8123) (w 0x1472016c00f0059 0xdec48041c1844a 0x14d429785fa8387 0x78e1c68920838f))) (q (q (w 0xf5419b8bf10b55 0x289a0f5c3d108ae 0x6f45bc41ed99fe 0x100c0e041ef9436) (w 0x7ce2d583d48383 0x146a0fec5a91cad 0x281c02a4207896e 0x84617980008413)) (q (w 0x124a109c3070001 0x85662583c1064e 0x86e49183151261 0x14cc44d88630429) (w 0xc544ee8249166e 0x5443a9852505f2 0x2a0c4b3815d0802 0x234210ac1d30326))))) (q (q (q (q (w 0x8540a9c92502a6 0x9241de8326842b 0x24bc0f1823b151e 0x225c42d891311aa) (w 0x10040a88753042a 0x86c496421582ba 0x24041db82f88437 0x60c12f8218843b)) (q (w 0xd2c0d78d6b1a02 0x3041aa84848433 0x104039816500c2 0x6bc00d825f0446) (w 0x157c1a58b37056a 0x10040a887870a4a 0x8440c9896702ba 0x7f200dc21502a6))) (q (q (w 0x159c1478a6508ea 0x34ac08c850f0632 0x248449781e31a22 0x1d4c00d889711aa) (w 0x64c4b381510f6e 0x240a00dc1730f2e 0xc0c0004041843a 0x7f6107800082a7)) (q (w 0x2107c2170001 0xc04000405980b2 0x876108829c842f 0x2102c2110409) (w 0x254000420b8416 0x87e1828000812b 0x2112c2fd0001 0xa54000422f85fe)))) (q (q (q (w 0x38e07180008467 0x2076c0ed0001 0x3cc00040f181e2 0x446088800081e7) (w 0x211bc2111b29 0x22e4000423b9c42 0x47e08f8000847f 0x2122c41f0001)) (q (w 0xc2400041298252 0x4c6098800084a3 0x209fc13f0001 0x77c00041438286) (w 0x94e5f1800083bf 0x212cc30b0001 0x55c000414f829e 0x24e049800082af))) (q (q (w 0x20b4c1690001 0xac000417582ea 0x96e3cf80008057 0x2019c0330001) (w 0x5fc00040298052 0x6560ca800082ff 0x201fc03f0001 0x8441134001837e)) (q (w 0x13e108804e837f 0x17fa06ac0d5024d 0x3dc06180c5162a 0x316068814a8187) (w 0x235a068cb5b02b9 0x273423589231572 0x17e207bc15f12c6 0x52e58a889b0dde)))))) (q (q (q (q (w 0x248a108c07d0575 0xc40bb42279a32 0x11d4101417780d2 0x218c47d891b08f2) (w 0x31cc03c8a2d0242 0x15c10d81510f6e 0x298c0b481f50082 0xbac205425d8426)) (q (w 0x9ec492426385ce 0xc5444d426591e6 0x5c403c42699126 0x7d4020825d04d7) (w 0x106531821302d2 0x168422c86fb1249 0x74c11584750746 0x71c0038ab31896))) (q (q (w 0x2a0c0a887531a22 0x86c0b987970326 0x108471f8208838f 0x3c01680f708d6) (w 0x82610c826483a7 0x23dc6958cc1125d 0x5a402b805d0412 0x1edc3c3802b14c6)) (q (w 0x8660c9896702a2 0x5a400dc01b00f1 0x1740e9802b14c6 0x5a402a873b00ae) (w 0x10410c802b14c6 0x333c00a402b8426 0x106117802a802b 0x5a20e9c00f0c51)))) (q (q (q (w 0x304210cca630426 0x15343a880fb0862 0x1c5419185f9057e 0x78c497819703aa) (w 0x23dc44b8d2b1a22 0x84c10489131242 0x10041dd812b00ae 0x1e9c3c3802902ba)) (q (w 0x1e5c0c9896702a2 0xac020821902e6 0x5c410980788083 0xd2c47b40418082) (w 0x71c0c582bf1c2a 0xd640cb82151d5e 0x15c10d80150006 0x1d4c015812b0426))) (q (q (w 0x259c02a874b02a2 0x7d402081931506 0x1bec46a400380b2 0x3c20e3c92111ee) (w 0x1d54625406580ca 0x84c00d892d11ae 0xc0a8875300ae 0xac0208a6300ca)) (q (w 0x232419f88f68007 0x3dc531842100ca 0x64c4b380550e76 0x104001800f005a) (w 0x38056 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,129202952192046),(1,74962256289213461228691502),(3,916151800548438126794470178866),(5,98967590600843),(6,98967590600851),(7,1761313),(10,76171182000718603897716768),(11,299612320805220889709454245910),(14,76171476905382672987324445),(15,8855450541172038959159),(16,157239759601690),(17,183),(18,1135030257909956640),(19,47832447057946),(20,1117006518450847790),(21,74962256289213461229158446),(22,704545),(23,9596829718),(24,8634008563437687357575),(25,136349039394862),(26,767597783366210624439453925392),(27,43433863675930),(28,11879456814),(31,132506855931950),(33,132506923581613),(34,128103306305670),(35,23576710133417695477161994),(36,43433863675926),(39,32040334496790677607899159),(40,100955857984391787460165643),(42,428),(43,15705309290),(44,15771983918),(45,71636529590043331395698824),(46,128657893621806),(47,596758736424455113903668060365),(48,2147663886),(49,9298276032309361516649),(50,1058470171071701038),(51,1053956125547126926),(52,113809051148334),(53,136901411921943),(54,856740954015589664296890794010),(55,648596970684858415),(56,9664413729),(58,770194710715220015),(59,2028466291749552971558727704526862),(60,138555110064156),(62,16174686254),(63,123705259122711),(65,1053936882281431087),(67,1288072927828508679),(69,193132550029904561722414415878),(70,79724190687278),(72,1013423726350442542),(73,1035941725963640878),(74,11476754478),(75,11879653422),(77,927820147581829167),(78,563016480452206679),(79,563013732679770189),(82,1558295504352829451),(83,673512227711312025688995889160),(84,1288077325875019790),(85,104584702257691367991533587),(86,94019452526638),(87,1585329197751664657),(88,1085496718316118062),(89,12214255649),(90,53199082463660704275710088),(92,62871780058454819286024214),(93,1139543212648169641),(95,97318255845422),(97,13651644583313924087827),(98,92918464438318),(100,2028471242300489109506482273075206),(102,127004935774254),(103,65289816507438526505361544),(104,9596829722),(105,10403111050),(106,810742502336348206),(107,14832787611),(108,309521583996816496007298957345),(109,1049465718582886446),(110,8486322022506594091054),(111,1693419988130267192),(112,65289853400915678338375816),(113,100065894031406),(114,50583642497050),(116,98967925874734),(117,1657386792527724592),(118,76171219011297048127651886),(120,1058470171071561774),(121,11879473198),(122,11437526309087280939033),(128,1612416773058781282),(129,50029926785038),(130,9298240006262598221958),(131,208915598770268),(132,9298172441274011033745),(133,98967925932078),(134,1657386792527921200),(135,13577312604388663763017),(136,11812536366),(138,932338592495231022),(139,208915598835820),(140,12987070831176561827872),(141,1008905284121591841),(142,208915598835804),(143,1053940179675463727),(144,53332488683552),(145,8597218666330316947502),(146,70730646913613844368941103),(147,810742502202130478),(148,129204562903086),(150,103372345069028727178616854),(151,92919471218734),(152,132506923040814),(156,14564114486),(157,571990866776062484439521034262),(159,129758144512046),(161,1139543212648120366),(162,1085494515199189038),(164,1085466478256726062),(165,916151800548456154392152391734),(166,14020088512495348850715),(167,96767761915950),(168,413),(169,181),(170,132503232192566),(171,11275608110),(172,12618009845614806048783),(174,432),(175,14362787926),(176,69520872489714884996612142),(177,157232310468630),(178,157232310468622),(179,157232310435854),(180,1135039063265132590),(185,420),(186,1135036314149830702),(187,8634008568385221222446),(188,50033685356566),(189,72846525437937515333238830),(190,508963386433069073),(191,94018043166766),(193,113809185431598),(196,416),(197,76171182108763763604463702),(200,199018853261347),(201,424),(202,1085493966248714286),(203,2147696662),(204,1058459725174235182),(205,4868347825001033338506986704461856),(206,14905419600110310195234),(207,8486515663546675675182),(208,127005002899502),(209,58830784872486),(210,139103321661585),(211,7785431122),(212,1013424279059038241),(213,9298276029016866521177),(214,136904230420513),(217,255045873156951779398740230154),(218,136900540366894),(219,76170591596771825752129568),(222,53332488618016),(223,7342497225312352008637223834566662),(224,1085491219147260046),(225,69521499588897412538286112),(226,792726452680319022),(227,109416642148220492405628970),(228,15033565217),(229,106394770293986003725320208),(230,47834259308599),(231,26391433527334),(232,463901001410535438),(233,136354878373921),(234,436899196801646618),(235,1085485721588998279),(236,1360118426701742121),(239,129203958825006),(241,1080992568865325155),(243,58830852251686),(244,123709555024025),(245,7261726632733512506316498951528486),(246,70730646913613842355404934),(247,1135043460572250144),(249,76171219020335036124225678),(251,8265105228602035347534),(253,6789122451694034477070),(254,15772000427),(255,463901001343385614),(257,17780452924771791240031487326364631069),(258,1342097980676988938),(259,123709554950237),(261,11611234350),(262,8265105163726486765590),(263,15771984011),(264,623996742093032377854180261934),(265,253),(267,11946770586),(268,131957167800366),(269,76171477301772560404144170),(270,1378131176279400466),(271,173),(274,1466539),(275,1117021365884354659),(278,72544035498868367010684970),(279,1400987),(281,14832795852),(283,3320540048901900681222),(284,15033630753),(285,139103254675552),(286,138554573168781),(287,16644374648),(288,123709487775768),(290,12081004712),(292,58830449360938),(296,2072757),(297,100066967896210),(298,4665501443627175622582528554221702),(299,50029926727699),(300,2072749),(301,12148097178),(304,132506252026009),(305,101716369694873),(307,1745010702),(308,76170812957712806169722922),(309,1135043461646131233),(318,8265069139324829958166),(322,7785300018),(324,1472695771055865862),(326,15503638614),(328,7600878292671192629274),(333,74962256181087482048905248),(336,13577600841912312234087),(337,100067639189650),(345,100065759412247),(347,1013423726350442638),(349,623996742093032377854448730280),(357,58830784421895),(361,7600495455916540559382),(363,9150512885651294593079),(366,132506251952273),(367,50032745381907),(368,1116942189436788761),(369,132505111232685),(370,1035896640617848925),(380,59380809392170),(381,9298276029012705771609),(393,8634112167667311427626),(394,563012083009773610),(395,1117015858930720855),(399,122414291183444772698456086),(401,113652235457531251960594505),(405,1711436585126092851),(408,2028456387322359838346022978994186),(418,123705863102487),(419,12027664488512367419398),(420,12027736546106405347334),(421,13208413754460539248678),(422,132502493855897),(426,58830448975883),(428,8634112167667311665194),(438,193140106259071069617402273802),(443,208923115102324),(445,69519949702104501967241248),(451,4594107335144474187811500735777342244299816966),(456,47834259308566),(458,12765709898994048802842),(461,563016481123295261),(466,14020606488581077958746),(467,131956496031856),(469,1558345535017639990),(470,13624508557),(471,121509928083591),(473,1085491219147604110),(474,68727597834331),(475,9298240005718076661856),(476,98968060395688),(479,264949393471234821048244518918),(482,1504246261309063182),(508,123709823328401),(509,623996742093032377857737351310),(511,9298244509316563935374),(512,3547423),(516,98967590600859),(517,98967590625448),(518,74962293205220159091564751),(519,8670983143871089336523),(523,83564830089240),(524,747788327763868571996120236046),(525,9150666047630171045977),(530,68727262158939),(532,12470404365078758055954),(544,8892389116998886039767),(548,113812742193227),(551,1823976541990764550),(552,932356183070220359),(553,1841990940500246534),(557,1540278906820018198),(563,1747451636638908488),(567,25502392421),(568,1751918947952836614),(575,1824007879146037254),(577,297135835857889432578000748568),(579,15053106169082507141192),(580,1823983689890152463),(582,247603725626923168463912583183),(584,1751930493898776586),(586,15052993577442018517068),(588,871582331471045670604538036256),(589,136901010129049),(591,47832447057934),(594,247603725516224686323537100806),(599,1558296054712647754),(602,1558295504352788506),(605,208923651973228),(614,1080943081916342300),(619,24830951459),(625,114363102224523),(628,13651072556336153288754),(634,74962293200719307437891782),(640,100061665476635),(649,1085491219147391136),(661,1859799),(673,13872514559909296537625),(691,13208413748962376736809),(694,13282160193960348811304),(695,15053083657681976754216),(704,72544183072838549678710838),(722,72540862244520786638667798),(739,1135035757279961163),(759,16711598166),(776,24832032869),(817,891425031574052344718489354278),(830,8486466158039661658246),(840,3514655),(842,136905372278944),(848,14027415695),(850,3514641),(859,111834936590338226538299408),(868,3186987),(884,3186995),(887,1116992771535577142),(888,3449143),(891,3547447),(900,1035926881885814886),(906,1288077325875019802),(912,262473514573395310948597170186),(913,1085481319381712967),(917,3514703),(919,3187027),(923,927840490828922958),(925,3514711),(930,3357699275268341104669),(933,3514715),(939,3514721),(946,3449191),(971,3449203),(973,4612194984015663063088),(978,563003285842821152),(981,819754099772031030),(983,123708548259985),(999,623996742093032377856596467912),(1003,623996742093032377856596476104),(1059,15033171995),(1074,1135006073687965820),(1084,563013732679901276),(1134,1540331134025130054),(1177,14020660526279048437867),(1181,10552501464054668582940),(1184,9150621011627119288416),(1198,208915598876780),(1203,3481959),(1208,1288079523153321998),(1210,68727597834347),(1212,11142297321521979711530),(1218,136900540366993),(1223,7600869300870537412623),(1232,1715922041670549530),(1233,10552654602935211065435),(1240,3481903),(1245,1558384023898275918),(1254,9150593984536427307062),(1255,3416445),(1271,128652524994593),(1279,10551947485560401297437),(1285,13208413754460270542886),(1293,16913268829),(1294,1135039063399211180),(1299,1053956125546889354),(1301,968388282986643591),(1302,208915598876764),(1303,1035927975893524519),(1307,1135037413930401964),(1315,8053899350),(1317,75264229273503114548084790),(1322,68727597629496),(1328,13208332681418425950255),(1329,1884387),(1333,911198831170329051800814698543),(1335,1139543212648317098),(1345,3481963),(1351,563003285104230429),(1352,3416427),(1360,1666400588180938805),(1376,12148146336),(1381,1013430876330262673),(1382,819734300642893839),(1385,128104447197230),(1397,132506990739625),(1398,13356005721448725102666),(1403,1612345298024603689),(1406,12765709902292852490266),(1407,563012083009781840),(1416,963853889651286044),(1418,1053968768856514614),(1422,96768365953161),(1426,114363102478471),(1436,8389599324),(1441,123709354016928),(1442,7302553858654636807934968194465862),(1452,9298240006267967611082),(1458,12765709907790410670109),(1461,136904298537113),(1468,138555109933152),(1471,11342651537),(1478,968388282986668167),(1497,269902967976462551764787347462),(1509,1540281106246066198),(1512,96768432914478),(1514,14020088512500718198876),(1516,222108463186019),(1524,1135035756072116315),(1526,96768164479022),(1550,1135039063265132714),(1551,8486511180284925698087),(1556,1049465171377447046),(1561,113259361722383),(1573,12987016787981905813536),(1577,98967590600794),(1580,9298244509318241452204),(1584,1080977166776803345),(1593,16912228445),(1594,1134986279055695888),(1607,123705796304985),(1626,10201727009),(1632,1711436585662947419),(1635,1085491219280551951),(1642,927841582420713487),(1646,9298280541963685331113),(1664,96768433111086),(1666,1558295504688332826),(1670,1288072927291588630),(1677,1269895),(1684,124806650757288),(1697,123706870669465),(1703,117659959230487),(1704,8486430115490425069607),(1705,8486186851289478258711),(1709,810742502202146832),(1714,1085495067438088337),(1715,1396163716999208998),(1717,93469629595694),(1719,1008919572671488015),(1732,1288055334098911249),(1736,1558296054712688666),(1747,132506722099345),(1759,68727597654045),(1764,1010267275345448851108805279782),(1773,1288079524898250777),(1778,1085497266461343889),(1781,1085495068646301872),(1798,7674638252319962136712),(1799,1121528812259319953),(1800,1288168041557753903),(1807,1080943082922696719),(1815,16107044891),(1823,117659958722583),(1830,166029410197518),(1836,1135039612953886896),(1844,13208350699117684908079),(1872,1135020362305347662),(1879,9298240005716868702286),(1885,9298239930392738668623),(1900,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2500260 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1cc02e81df0475 0x4ac0ae840102ca 0x17429581688037 0x6c0cb80ff02be) (w 0xc446802b0256 0x7b415081768037 0x1e1c0398175076e 0x3fc109815104ce)) (q (w 0x24c00d800f005a 0x2414446802b0256 0x6e0018901120e 0x6c02e8a6300c9) (w 0x38fa001c02b0006 0x1540cb874b1a0a 0xe1c47b401b82be 0x97c1c88421109a))) (q (q (w 0x289c0088177066e 0x1cc025846903da 0x54407f80a9041a 0x1e5c308815d0802) (w 0x1254057402b82e6 0x225c045845303aa 0x38fc07c80fd107a 0x58c38a8165009a)) (q (w 0x574200815f0036 0x1e5c30881510ea6 0x38c078401b82e6 0x2a3c11b404180ca) (w 0x1f8c06080fb07ea 0x1cc0c1816500c2 0x7d4029837902c2 0x23ec292831515da)))) (q (q (q (w 0x222c47b88f311ea 0x64c541815d0802 0x2d12025ca6302d2 0x14e24880470eda) (w 0x8741be86e908cd 0x17e423484630556 0x226c0db84e915da 0x4f444b8895162a)) (q (w 0x6c1bd84210056 0x12c30f815f0c22 0x64c54180930776 0x298c0b481730f2e) (w 0x6fa00dc2130006 0x1494028808705be 0x249449588d90b8e 0x298c0b4892f11f6))) (q (q (w 0x154395815d0802 0x812015c1931506 0x43c11184670d92 0xc542d0879b0996) (w 0x23d408c8c4b00a2 0x232447788f711e6 0x1e1c3a9815d0802 0x12e02a872b02a2)) (q (w 0x249a028ceaf0625 0x21e02883e5038e 0x12bc22d83bd06d9 0x3fc054813d0282) (w 0x187c0af806d0842 0x12f46308087031a 0x2a0c015804b0f4a 0x54200873b0e96))))) (q (q (q (q (w 0x5a40ae80550326 0xc109801b14c6 0x172001c003035a 0x2ea001c0030432) (w 0x94469480d50d42 0x5602c8a6f0286 0x1f40ba86a10bd9 0x165c2ce801b82f6)) (q (w 0x1640ca801514c6 0x298c02040158006 0x246c10188368057 0x11e423a886311f6) (w 0xcc6398121145a 0x84402b8c5915a6 0x6540a887b700fa 0xce00a82130006))) (q (q (w 0x10603e8cdd0221 0xca025c0a90bdd 0xc00a82130082 0xfa019c01500ba) (w 0x54001803302d6 0x4041eb40038046 0xce292801583e6 0x21e09380e90389)) (q (w 0x18a2045c185029d 0x2be3328519081e 0x52405dc1231bd5 0x96c35080af02d2) (w 0x4094859d027e 0x653180590056 0xd146ed82e10589 0x224c5058898815f)))) (q (q (q (w 0x6bc0f0831b015e 0x25c0338bed066e 0x59c08182b280cf 0x19a057c0550d22) (w 0x350c12080af00e6 0x102c03c8629012e 0x154348820b02a6 0x64c4b3815d0dee)) (q (w 0xc5447a40678002 0xe9a060c8f311f6 0xc109817f00ce 0x5dc0a980e880cf) (w 0x254001800100ce 0x30a402f8a3680cf 0x2b405f80ed0bd6 0x100c1fd84f500d2))) (q (q (w 0x82c001800100ce 0x376c2c0405f8426 0x67c045824100f2 0x17c02880550d22) (w 0x84c0bf83a70182 0x19e001800103ea 0x19e03381530215 0x22c056c07f1039)) (q (w 0x1cc05f81670206 0x30402a869100ce 0x7d4109817f074e 0x1e2033c0030002) (w 0x19c0af806d0266 0x17c02a874b0d22 0x84c0bf83a70182 0x19e001800103ea)))))) (q (q (q (q (q (w 0x61c62c809915a5 0x26601f807d0422 0x316415d81e517d9 0x82c04c806681ab) (w 0x402f8213012a 0x54c04340678006 0x30606088f68133 0x160204cc20b0131)) (q (w 0x2340b3808b00fe 0x1a4404c8073017e 0x7d402880c100aa 0x2bc056408d8002) (w 0x26602a869102ce 0x1f40c280d500e6 0x17c033808d007e 0xc000820b0426))) (q (q (w 0x17e04580988003 0x94a018c0310229 0x374039805f01e6 0x17c002825280bf) (w 0x6001800100bf 0x59405485011c7d 0x154348815f00c2 0x226c5b2888680cf)) (q (w 0x22e4458895103a 0x23644a8269112d 0x1fa2034c0691455 0x952056c7eb062a) (w 0x123c1fc87af1a36 0x2fe1178000815f 0x3560f48153131d 0x225444d8975112d)))) (q (q (q (w 0x34c22f40e39132 0x103406e80d7079e 0x5ec31480690882 0x167409f82190806) (w 0x1a60498a630006 0xc6049803101b9 0x4095806901a2 0x87c06a4069817e)) (q (w 0x39c03f848f015e 0x22c0cb816502be 0x4095800300da 0xac02a874b0d22) (w 0x22a000c21300d2 0x65c38a8d4f034a 0x1543a586910522 0x74c000402b82be))) (q (q (w 0x102c0978cb48003 0x5fc062840a80d3 0xe45e8407f8416 0x4fc109801a8117) (w 0x298c02c82190b3a 0x54c0da840a8037 0xc5441840938416 0x38bc0998837105e)) (q (w 0x3040468345032e 0x7d404982130082 0x19a020c0010006 0x10402f409380e6) (w 0x8bc00dc0030036 0x19403e80ba8083 0xc202fc0030432 0x154348812b0042))))) (q (q (q (q (w 0x6c531804100be 0x8430f802a8043 0x10402f812b0006 0xe000801b14c6) (w 0x54c0da821f0489 0x6000800302d6 0x394682838117d1 0x601180008007)) (q (w 0x65a00dc6b70fc1 0x15434881650026 0x5940398d6a8027 0x732010c0550d22) (w 0x237418b89cd0842 0xae02a873b02be 0x4a4109826b00b9 0x25c0498bec8063))) (q (q (w 0x82c0a9840b019a 0x1a2020c0010c46 0x17e0b5820b02a6 0x1fc04380ff005e) (w 0x82c109815301c6 0x4a40bf862302be 0x25d4409402f8002 0x350c0b6880f102a)) (q (w 0x17c20580790072 0x7c105812902a6 0x84c02080b30062 0x85c0178005012a) (w 0x87c006401f844a 0x40d0825b04a6 0x96c1dc401f803e 0x55c01f402f84b2)))) (q (q (q (w 0x41098ed90063 0x85a01cc059003e 0x2c41dc402f805e 0x7c0a2812904b6) (w 0x85a020c0390002 0x36c72c40598072 0x514017825b0292 0x10402c80010072)) (q (w 0xbe117801f803e 0x51c0d081530019 0x155c6808199046a 0x41098c1d0ab2) (w 0x106017801f0073 0x16610f81531a51 0x19409585590041 0x400f802f0082))) (q (q (w 0x222c2d0839a8043 0x9c44b88951136 0x188c0af821300f2 0x7c09580010052) (w 0xa32013c021005e 0x1d2c348812b00da 0x9c00f800100aa 0x55c09840218042)) (q (w 0x40178021028a 0x9c0a28030804f 0x86000802f0042 0x1fb43f884c910f1) (w 0x2443f18c7513de 0x1e40b8805d02de 0x84c014803902d6 0x9e00f8021005e))))))) (q (q (q (q (q (q (w 0x84c0d0805902d1 0x22a014c02f0002 0xc13387e300e6 0x4ac4dd80ff02de) (w 0x1d2c059802d001e 0x84c017807900aa 0x7c0148021004e 0xc098803e8007)) (q (w 0x4312802102d6 0x1062000c0010c3a 0xe0c989b11866 0xec0478281016d) (w 0x29ac0998afc803f 0xde41d6801f1c22 0x5c40de83db164a 0x1a4403c8b791436))) (q (q (w 0x5443c380550e96 0x862028b8c803f 0x1692013c9a311f1 0x9c51684c90566) (w 0xa424781e88053 0x3c0108e11005f 0x1a443db801f0c52 0x102c03c805502a2)) (q (w 0x410781fd020a 0x7ba00fc21303ea 0x138c00783db080a 0x8610f811f024a) (w 0xf6c708802f03dd 0x49420584e3001e 0x7d410f811f00f2 0x5443db80550d22)))) (q (q (q (w 0x4151801f0042 0x28b417d401f8426 0x33a010ca1b004e 0x98c01e818101c2) (w 0x5c401284610042 0x1a440fe800d16f2 0x860a887b700aa 0x2d0c5ac83a90465)) (q (w 0x840c384051596 0x120a010ca6300f2 0x44c4ff86090742 0x12640838a2d06be) (w 0x940148a6b1982 0x7245bc8a1b03de 0x11bc03c87870eae 0x1edc02a86911c22))) (q (q (w 0x3c017402582a2 0x1e470880250c52 0x5443db80550d22 0x7d40fe800d0042) (w 0x8411880828043 0x84c000801f0012 0xf146a8824e803f 0x2f405a83db00e6)) (q (w 0x3a82010c3ad06f2 0x7614d801d1d76 0x2234012cd6f03fd 0x840c0801d1202) (w 0x1540c9872b1362 0x94480402180f2 0xa6a012c0b302e2 0x287450d8b791c1a))))) (q (q (q (q (w 0x940108595047a 0x262010c07914c6 0x2d43148073001e 0xec01081871a86) (w 0x84c0fa80010502 0x7f4205820f003e 0x7c001820f020a 0xa600081f50426)) (q (w 0x247c49285a106b1 0x144116808903fe 0xa4018c08d005f 0x7c10981f50002) (w 0xf400e8b788053 0xa040048021004a 0x7603c80010006 0x740c38b1d0169))) (q (q (w 0xa0400280090136 0x7d400181fd001a 0x4109801f0052 0x7d4000801f0062) (w 0x11b420b40098426 0x8340cb88471622 0x26146a7816b030e 0x387a006c15f16fe)) (q (w 0x7fc0de89790b9e 0x70c0cd8499020e 0x1edc3ab81c91436 0x38440c989b102a2) (w 0x2eca00ec0550d22 0x135c0838137026a 0x10842648395095e 0x32d46a7893b0b4a)))) (q (q (q (w 0x44708801d16d6 0x83c2c281f5020a 0x1d2c348815f0776 0x1e5c0a887b700aa) (w 0x84c30f800d02e6 0x400481fd0816 0x13344ff85a48023 0x66c24c81bd01fe)) (q (w 0x1d5c34881c91436 0x1324257401d80aa 0x353c49d85a50842 0x384400e8b6b196a) (w 0x1403a867d06f2 0x1a443a5800d0022 0x430f815f00aa 0x102c004821303ea))) (q (q (w 0x7dc169400583fa 0x57c6a7827d0092 0x61c0b58b7f0c3e 0x102c0028003130a) (w 0x240fa800103fa 0x187c11881248007 0x387c03d80ac800b 0xc00280088023)) (q (w 0xc046802f0002 0xe00081f50426 0x161098a631839 0x61c15b40098006) (w 0x7e4998056803b 0x864ba83b511e9 0x96491817d0fdd 0x249449580631cd1)))))) (q (q (q (q (q (w 0x94010c0210053 0x9c5bf823e804b 0x24bc6df88f6804f 0x38c03c80270042) (w 0x64c4b380550d22 0x9e014889a8043 0x1fb2010c2130041 0x9470f88f712e2)) (q (w 0x15434880e300f2 0x84109819312ce 0x32004c0010012 0x91c008400d8c3e) (w 0x57c1d58067058e 0x2dac30f8cb51a9e 0x5cc37880550e96 0x387c08188328023))) (q (q (w 0x72450d801f074a 0xa2c0068e110022 0x84c10f82170772 0x5443db80550d22) (w 0x40018009000a 0x18402781648007 0x75c022805a800b 0x2dfc2038de51b4e)) (q (w 0x2643288d90fe2 0x914006c1f100b5 0x466b284071bca 0x70413083450069) (w 0x356c3f184250fca 0x7e0b986f10022 0x200416b80ef0589 0x224619873716fe)))) (q (q (q (w 0x1fbc63a801e8043 0x97c00480210022 0x25e4039808900f6 0x1bc40c989b103fe) (w 0x7e00081b902e6 0x24008895d0fdd 0x167c12280098506 0x1cc044807b0042)) (q (w 0x6340fa80050b2e 0x161400081b9003e 0x1edc02a86910086 0x7e0b986f102a2) (w 0x2a3c05080a3014d 0x240441787e90aba 0xaf41308b7f01be 0x184125824f1aa6))) (q (q (w 0x5443d380550d4a 0x1fa2012c1931362 0x22403d88d10022 0x1c24141800100e6) (w 0x7d41bb85968053 0x1c243018029004a 0x1edc00f8923124a 0x298c021800102a2)) (q (w 0x222c081881c803f 0x33540088acc804b 0x7c0aa802500e6 0x298c02182130002) (w 0x12008c0030c52 0x26c402a86911c9a 0xb4416040058326 0x14c40ce401f851e))))) (q (q (q (q (w 0x1494734844f0ace 0x30c07d820103f2 0x18472681ff000a 0x1e5c0c989671362) (w 0x5cc37881b9003e 0xa620381ca804b 0xfec19787d707b6 0x1543ab81eb07fe)) (q (w 0x1232017c19312ce 0xbe40e78229108a 0x149414c8567077e 0xbc4698007119a) (w 0x1cc042808900f6 0x64c4b3801f004a 0x6e40b987970de2 0x114c6e440078002))) (q (q (w 0x30c07d81db0402 0x1e5c03081d103fe 0x259c0dc854902e6 0x369c3f740258326) (w 0x94044807b11ae 0x89c49485490aba 0x17240dc800710be 0x1e000819312ce)) (q (w 0x1dc4397847f0851 0x10c41b0856d0eda 0xafc52a80df050a 0x5443d381b1057a) (w 0x37a017c0fb0c06 0x93c1df82d503b6 0x3ec017801f049a 0x18405481650186)))) (q (q (q (w 0x5443d380550d22 0x1e5c37881931362 0x247c485885502e6 0x1f3c1ea401f8c06) (w 0x23443f483ff080e 0x7c039808900f6 0x40038923124a 0x13425240078b92)) (q (w 0xbe412482cb0b52 0xe8c064401f83fe 0x68a017cb39022e 0xd5401781bb0032) (w 0x154348806102ca 0x64c4b383230f6e 0x2ce2017c1510f4e 0xfec229888d090e))) (q (q (w 0x1cc042808119aa 0x17ec19180cb005e 0x2c5444c86ef112a 0x223c449814b1136) (w 0x259c3cb8007107a 0x5440c981730f4e 0x84c00180010022 0x236470787f0800f)) (q (w 0x167c195401190ca 0x7642bc8aeb0cc6 0x85c3b881f50816 0xb1c063828b0912) (w 0x57c07f87151ace 0x6e431585c90c3e 0x5443db80550d22 0x1bc40c989671362)))))))) (q (q (q (q (q (q (w 0x1ac163402f82e6 0x40b986f10372 0xd1c0ee8d668063 0x29842a4866306ba) (w 0x331c01440358372 0xe442f7402987b6 0xa601483d68073 0x22403d802f0021)) (q (w 0x63c0008585000a 0x1a4402540118062 0x383c3f4402f80aa 0xee044807b11a2) (w 0x40088709005e 0xc00380430426 0x1494012401194c6 0x64c4d88e4d000a))) (q (q (w 0x1fac3918038800b 0x1c7c01a85250bee 0xa6424484530ee2 0x17240358031031e) (w 0x1bc40c989670c56 0x224042807302e6 0x96000807b0102 0xaa457b83bf003d)) (q (w 0x65c16282c7018e 0x39a40d1835d00a6 0x236446688450a4a 0x224040802511a6) (w 0x17240dc8005010a 0x1bc40c989670c56 0x291a002c00102e6 0x154348862b0152)))) (q (q (q (w 0x9fc171401f800a 0x23443f48709080e 0x7c044807b0076 0x84c0088001000a) (w 0x12ea008c003000e 0xbb4575864d0b3e 0x10c00fc7ab1496 0x960a887b70b92)) (q (w 0x69c08e84a91115 0x223c11081b30c16 0x7a017c1510f6e 0x15ba00fc89b0b92) (w 0x641ae81db08a6 0x660d181e7049a 0xd5400c802f003d 0x172403081650186))) (q (q (w 0x4e444d883d0c56 0x5443db80550d22 0x5cc3cb81931362 0x6644a8b151126) (w 0x335456684070065 0x9444a801900e6 0x226c09c819312ce 0x84c00380111126)) (q (w 0x1e0018a630002 0x46166816b03f5 0xc6c14382831ab5 0xb34008807b043e) (w 0x3fc0b581b9058a 0x5cc378802d0166 0xb342a140118002 0x1a5418d880d1246))))) (q (q (q (q (w 0x24943848283069a 0x1e9c0088213043e 0xb40b5800302a2 0x204a001c153000e) (w 0xd7402340078696 0x273c17281068023 0x37ac35d859f1202 0xec2bc816515d6)) (q (w 0x268200cc2830256 0xde4479895d0992 0x165c2ce882f0b3e 0x234400c8923045e) (w 0x43848925006e 0x54c02180030256 0x24204401994c6 0x8411785970b3e))) (q (q (w 0x6e438a806b02be 0x1edc53181530086 0xdc0b986f102a2 0x5940398d89032e) (w 0x400c80550d22 0x3792004c0030256 0x1f6c6d38407001a 0x243d58155110e)) (q (w 0xdc6c4816500e6 0x298c02180030256 0x402a869102a6 0x298c1178c1c8013) (w 0x2610980030012 0xd3410f849b0575 0x2402006c181050e 0x604006818b0212)))) (q (q (q (w 0x362448f87e9101a 0x1c540af819701de 0x4ac00080550d22 0x1fbc2b28046801b) (w 0x101c73481a30faa 0x6e41fd87d700ae 0x7ac197800507fe 0x40dc819312ce)) (q (w 0x68c2b08046800b 0x6e43f587d51cd2 0x298400885488033 0x64c4b3885b03c6) (w 0x1c407401f8372 0x860c08108800f 0x2a842988563077d 0x1494734834b0436))) (q (q (w 0x9c003802100ae 0x1400f80190c3e 0x4c01b819312ce 0x5cc3cb80c31b12) (w 0x204039819701de 0x1a4438a815f02ca 0x340dc812b00aa 0x1600080030012)) (q (w 0x211473480110345 0x340dc800511a6 0x65c01b819312ce 0x15434881650102) (w 0x4001812b0012 0x11442a640058426 0x91c12180eb06f2 0x225c04685a115da)))))) (q (q (q (q (q (w 0x5cc3b281510f0e 0x224c58a81891522 0x1e44d8073112a 0x84c00384070029) (w 0x5943ed888700e6 0x2c544498d89006e 0x5cc2008765000a 0xc004812b02ba)) (q (w 0x1c5414640058002 0xa32003c15d0802 0x57a004c06101fe 0x188c002400d893e) (w 0x188c4dd400d801a 0x84c00280550e96 0x3600680010112 0x1c5447d8133106d))) (q (q (w 0x154348862302be 0xd2426b82888023 0xc5c1ad844d04ae 0x5cc3cb820d0056) (w 0xc7c5ec401382be 0x1fbc3ea87e3013a 0x188c0af8013003a 0x154003869102b6)) (q (w 0x1cc00883bb0a7e 0x2403d80850102 0x16140008213001a 0x2e200ac0050c3a) (w 0x2bfc08683db0486 0x660a887870b42 0x7e3f5801d00ad 0x27c23884c108cd)))) (q (q (q (w 0x1f8c14c8bd50ad2 0x7400d87ef18ea 0x168429881910026 0x2041dd853f0032) (w 0x1e5c0a887b7010a 0x18740c48a9102e6 0x1c0ad807b003e 0x2400a862300e6)) (q (w 0x14109800d0022 0x106c09d40118002 0x4470f801d120a 0x188c003815b0c3a) (w 0x34000800900e6 0x6ac5e54007800a 0xcdc014400991f6 0xac3a9807300f6))) (q (q (w 0x3fc30e815100c2 0x1f8a008c62302be 0x743e983790e8a 0x127c039807b0766) (w 0x1c311815f0022 0x1400682130002 0x1543a583aa800f 0x226c002862302be)) (q (w 0x160118213000e 0x119419883df00ed 0x2ac0448391014a 0x2364431842102f2) (w 0x1a4447d892f1262 0x1e02a874b0e76 0x1e4099814d11f1 0x5c46b400d8426))))) (q (q (q (q (w 0x1c0068d0d1192 0x1edc3cb86110426 0x1540a881730d22 0xb405980ff001e) (w 0x1874000853f000a 0x3610f811a800f 0x2b04006401182a6 0x72411c828716fe)) (q (w 0x54c122400d82d6 0xb7410f8cb504c2 0x1c002816b001a 0x1d2c04489ba800f) (w 0x3c109805504ce 0x1401680b301fe 0x1c001812b0002 0x261400840078046))) (q (q (w 0x1cc224401182d6 0x1543a58267096a 0x5610f8c528027 0x2dfc00a401782a6) (w 0x5640287e302a6 0x4cc1c883370025 0x5b40b780150842 0xb401180b301fe)) (q (w 0x1c109861d00f2 0x440e44013800a 0x23b406c88f88023 0x6642688f311ee) (w 0x24044a08c1f03cd 0xd6c21c84c50e42 0x364468281590836 0xac004801902f2)))) (q (q (q (w 0x1543a5873b0022 0x84c0b987970c22 0x3fc1338081001e 0x2601680230166) (w 0x5ac0388985002d 0x36440968206801f 0x2cc07f816b001e 0x52007c02d0046)) (q (w 0xb451788f901ea 0x3642008c0230166 0x3c0088179191e 0x4ac133807b0012) (w 0x8c059800301fe 0x57439d874b0dee 0x5ac000801300aa 0x1c1dd8005005a))) (q (w 0x54c005806e8007 0x147400081a9075e 0x70416e828302d6 0x87c00685130806) (w 0x140b580070006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h55 h57 h59 h61 h78 h79 h94 h95 h96 h97 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3928,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1039,Z2044,Z2965⟩,⟨⟨(R u15 Z314 15),Z4033,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u96 Z1225 96),Z2245,Z3321⟩,⟨⟨Z532,Z4135,Z532,Z532⟩,(R (R Z1499 u95 95) u125 125),Z2449,Z3593⟩,⟨(R u96 Z820 96),Z1866,Z2696,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3947 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,(R u57 Z2076 57),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z369,Z4054,Z369,Z369⟩,(R Z1283 u121 121),Z2268,Z3392⟩,⟨⟨Z613,Z4154,Z613,Z613⟩,(R u34 (R u1 Z1668 1) 34),(R Z2487 u128 128),Z3661⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),Z2755,Z3848⟩⟩,⟨⟨⟨Z187,Z3985,Z187,Z187⟩,Z1130,(R u98 Z2151 98),(R u123 Z3099 123)⟩,⟨⟨(R u1 Z417 1),Z4095,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1363 u31 31) u59 59),Z2335,Z3465⟩,⟨(R u15 Z633 15),Z1764,Z2597,Z3729⟩,⟨Z940,Z1971,Z2794,Z3880⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4014,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1185,Z2223,(R u94 Z3221 94)⟩,⟨⟨Z489,Z4117,Z489,Z489⟩,(R u96 Z1425 96),(R (R Z2378 u78 78) u109 109),Z3540⟩,⟨(R u15 Z746 15),(R u34 Z1813 34),Z2653,Z3784⟩,⟨(R u82 Z998 82),Z2016,Z2898,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3932,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1048,Z2051,(R u57 Z2971 57)⟩,⟨⟨(R u15 Z320 15),Z4039,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1231,Z2253,Z3328⟩,⟨⟨Z547,Z4140,Z547,Z547⟩,(R u94 Z1533 94),Z2457,Z3613⟩,⟨(R (R Z825 u78 78) u79 79),Z1877,(R (R Z2721 u55 55) u61 61),Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3952 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1089 18),Z2086,(R u123 (R Z3068 u121 121) 123)⟩,⟨⟨Z376,Z4058,Z376,Z376⟩,(R u18 Z1290 18),Z2283,Z3405⟩,⟨⟨Z617,Z4160,Z617,Z617⟩,(R u98 Z1735 98),(R Z2537 u97 97),Z3684⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z2762,Z3859⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3995,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2161 98),Z3111⟩,⟨⟨(R u1 Z424 1),(R Z4104 u109 109),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u123 Z1387 123),Z2339,Z3493⟩,⟨(R (R (R Z667 u78 78) u79 79) u109 109),Z1769,(R (R Z2616 u55 55) u59 59),Z3738⟩,⟨Z960,(R Z1984 u55 55),Z2859,Z3884⟩⟩,⟨⟨⟨Z249,Z4018,Z249,Z249⟩,Z1201,Z2228,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z513 15),Z4122,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u96 Z1433 96),(R u63 Z2388 63),Z3553⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1829 98),Z2664,Z3791⟩,⟨(R u82 Z1008 82),Z2021,(R (R Z2907 u119 119) u128 128),Z3912⟩⟩⟩,⟨⟨⟨⟨Z88,Z3936,Z88,Z88⟩,Z1063,Z2057,Z2991⟩,⟨⟨Z336,Z4043,Z336,Z336⟩,(R u57 Z1242 57),Z2257,Z3337⟩,⟨⟨(R Z564 u79 79),Z4144,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u94 (R Z1551 u78 78) 94),Z2472,Z3635⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1900 u97 97) u109 109),Z2732,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3956 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u34 Z2119 34),Z3085⟩,⟨⟨Z388,Z4063,Z388,Z388⟩,(R u94 (R u82 Z1325 82) 94),(R Z2299 u61 61),Z3451⟩,⟨⟨(R u15 Z621 15),Z4167,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u98 Z1740 98),(R u34 (R u18 Z2557 18) 34),Z3703⟩,⟨Z922,(R u98 Z1943 98),Z2778,Z3864⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3999,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1158,Z2179,Z3188⟩,⟨⟨(R u65 Z440 65),Z4108,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1398,Z2344,Z3505⟩,⟨(R Z694 u30 30),Z1789,(R u123 Z2628 123),Z3756⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),Z2876,Z3895⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),(R Z4024 u109 109),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,(R u96 Z1213 96),Z2232,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z519 15),(R Z4126 u109 109),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1444,(R u63 Z2396 63),Z3575⟩,⟨(R u15 Z781 15),(R u98 Z1839 98),Z2678,Z3799⟩,⟨(R u82 Z1012 82),Z2029,(R u57 Z2920 57),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3942 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1070,Z2065,(R Z3015 u121 121)⟩,⟨⟨(R Z348 u79 79),Z4048,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u57 Z1251 57),Z2262,Z3359⟩,⟨⟨Z574,Z4150,Z574,Z574⟩,(R u96 Z1649 96),(R (R Z2482 u111 111) u128 128),Z3642⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),(R Z2749 u119 119),Z3839⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3981,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u94 (R u82 Z1119 82) 94),(R u34 Z2128 34),(R Z3092 u59 59)⟩,⟨⟨Z403,(R Z4083 u109 109),Z403,Z403⟩,Z1343,Z2330,Z3460⟩,⟨Z628,Z1751,(R u98 (R u82 Z2583 82) 98),Z3721⟩,⟨Z935,(R u98 Z1950 98),Z2783,Z3874⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4008,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1179 u95 95) u119 119),(R Z2195 u59 59),(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,Z1410,Z2354,Z3525⟩,⟨(R u15 Z729 15),(R u34 Z1800 34),(R u123 Z2635 123),Z3763⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),(R Z2882 u55 55),Z3900⟩⟩,⟨⟨⟨Z306,Z4028,Z306,Z306⟩,(R u96 Z1217 96),Z2240,(R Z3290 u32 32)⟩,⟨⟨(R u15 Z525 15),(R Z4131 u109 109),(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u63 (R u15 Z2402 15) 63),Z3582⟩,⟨Z788,Z1852,Z2691,Z3806⟩,⟨Z1027,Z2040,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3929,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,Z2045,(R u57 Z2966 57)⟩,⟨⟨(R u15 Z315 15),Z4034,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u96 Z1226 96),Z2247,Z3323⟩,⟨⟨Z541,Z4136,Z541,Z541⟩,(R u96 (R u94 Z1527 94) 96),Z2450,Z3594⟩,⟨Z821,Z1867,Z2697,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3949 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1077 18),Z2077,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z372,(R Z4055 u109 109),Z372,Z372⟩,(R Z1285 u121 121),Z2269,Z3395⟩,⟨⟨Z614,Z4156,Z614,Z614⟩,(R u34 (R u1 Z1669 1) 34),Z2488,Z3670⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),Z2756,Z3849⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3986,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1132,(R u98 Z2154 98),(R u123 Z3100 123)⟩,⟨⟨(R u1 Z420 1),Z4099,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1364 u31 31) u59 59),Z2336,Z3467⟩,⟨(R u15 Z634 15),Z1765,Z2598,Z3733⟩,⟨Z948,(R Z1979 u55 55),Z2802,Z3881⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4015,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1188,Z2224,(R u94 Z3222 94)⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4118,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,(R u96 Z1426 96),(R (R Z2379 u78 78) u109 109),Z3542⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1826 98),Z2654,Z3786⟩,⟨(R u82 Z999 82),Z2018,Z2901,(R Z3908 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3933,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,Z2052,(R u57 Z2972 57)⟩,⟨⟨Z323,(R Z4040 u109 109),Z323,Z323⟩,Z1235,Z2254,Z3331⟩,⟨⟨(R Z560 u79 79),Z4141,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u94 Z1535 94),Z2458,Z3620⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,(R (R Z2722 u55 55) u61 61),Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3953 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1095 18),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3071⟩,⟨⟨Z377,Z4059,Z377,Z377⟩,(R u18 Z1297 18),Z2285,Z3417⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,(R u98 Z1736 98),(R (R Z2538 u97 97) u121 121),Z3686⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z2763,Z3860⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3996,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1153 u31 31) u55 55),Z2170,Z3117⟩,⟨⟨(R u1 Z426 1),Z4105,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1388 u95 95),Z2341,Z3495⟩,⟨(R (R (R Z668 u78 78) u79 79) u109 109),Z1777,(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨Z961,Z1985,Z2871,Z3885⟩⟩,⟨⟨⟨Z261,Z4020,Z261,Z261⟩,(R Z1208 u32 32),Z2229,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z516,Z4123,Z516,Z516⟩,(R u96 Z1437 96),(R u63 Z2390 63),Z3559⟩,⟨Z777,(R u98 Z1836 98),Z2665,Z3792⟩,⟨(R u82 Z1009 82),Z2025,(R (R Z2909 u119 119) u128 128),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3938,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,Z2059,Z3003⟩,⟨⟨Z342,Z4044,Z342,Z342⟩,(R u57 Z1245 57),Z2258,Z3339⟩,⟨⟨Z565,Z4145,Z565,Z565⟩,(R u96 (R u94 Z1643 94) 96),Z2474,Z3637⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1903 u97 97) u109 109),Z2736,Z3833⟩⟩,⟨⟨⟨Z146,(R Z3957 u78 78),Z146,Z146⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3086⟩,⟨⟨Z398,Z4064,Z398,Z398⟩,(R u94 (R u82 Z1331 82) 94),(R Z2300 u61 61),Z3452⟩,⟨(R u15 Z622 15),(R u98 Z1742 98),(R u34 (R u18 Z2560 18) 34),Z3716⟩,⟨Z924,(R u98 Z1944 98),Z2779,Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4000,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,Z2185,Z3194⟩,⟨⟨(R u65 Z443 65),Z4109,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1402,Z2345,Z3517⟩,⟨(R Z695 u30 30),Z1790,(R u123 Z2629 123),Z3758⟩,⟨(R u18 Z972 18),(R Z2006 u111 111),Z2877,(R Z3896 u78 78)⟩⟩,⟨⟨⟨Z300,Z4025,Z300,Z300⟩,Z1214,Z2233,(R u63 Z3269 63)⟩,⟨⟨Z521,(R Z4127 u109 109),Z521,Z521⟩,Z1447,(R u63 (R u15 Z2398 15) 63),Z3577⟩,⟨(R u15 Z782 15),(R u98 Z1840 98),Z2679,Z3800⟩,⟨Z1021,Z2030,(R u57 Z2921 57),(R Z3918 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3943 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1071,(R u57 Z2067 57),(R Z3016 u121 121)⟩,⟨⟨(R Z352 u79 79),Z4049,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u57 Z1254 57),Z2265,Z3363⟩,⟨⟨Z588,Z4151,Z588,Z588⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2484 u111 111) u128 128),Z3644⟩,⟨(R u18 Z894 18),(R u34 Z1911 34),(R (R Z2750 u119 119) u125 125),Z3840⟩⟩,⟨⟨⟨Z173,Z3982,Z173,Z173⟩,(R u94 (R u82 Z1120 82) 94),(R u34 Z2131 34),(R Z3093 u59 59)⟩,⟨⟨Z404,Z4085,Z404,Z404⟩,Z1344,Z2331,Z3462⟩,⟨(R u15 Z630 15),Z1752,(R u98 (R u82 Z2586 82) 98),Z3722⟩,⟨Z936,Z1958,Z2787,Z3875⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4009,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2196 u59 59),(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z460,(R Z4114 u109 109),Z460,Z460⟩,Z1414,Z2367,Z3531⟩,⟨(R u15 Z735 15),(R u34 Z1801 34),(R Z2643 u119 119),Z3764⟩,⟨(R u18 Z983 18),Z2011,(R Z2883 u55 55),Z3901⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4029,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u96 Z1222 96),Z2242,Z3317⟩,⟨⟨(R u15 Z529 15),(R Z4132 u109 109),(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1473 u31 31) u61 61),Z2435,Z3587⟩,⟨Z790,Z1854,Z2692,Z3808⟩,⟨Z1032,Z2041,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3930 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1044,Z2046,(R u57 Z2968 57)⟩,⟨⟨(R u15 Z317 15),Z4036,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1227,Z2250,Z3325⟩,⟨⟨Z542,Z4137,Z542,Z542⟩,(R u96 (R u94 Z1528 94) 96),Z2453,Z3595⟩,⟨(R u96 Z822 96),Z1872,Z2700,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3950 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1082 18),(R u57 Z2080 57),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z374,Z4056,Z374,Z374⟩,(R Z1286 u121 121),Z2271,Z3397⟩,⟨⟨Z615,Z4157,Z615,Z615⟩,(R u34 Z1719 34),(R u57 Z2499 57),Z3682⟩,⟨(R u82 Z909 82),(R u34 Z1924 34),Z2757,Z3854⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3993,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1135,(R u98 Z2157 98),(R u123 Z3105 123)⟩,⟨⟨(R u1 Z421 1),Z4101,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1366 u31 31) u59 59),Z2337,Z3488⟩,⟨Z643,Z1766,Z2610,Z3735⟩,⟨Z949,(R Z1982 u55 55),Z2804,Z3882⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4016,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1192,Z2226,(R u94 Z3223 94)⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z4119,(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,(R u96 Z1427 96),(R (R Z2380 u78 78) u109 109),Z3543⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1827 98),Z2655,Z3787⟩,⟨(R u82 Z1000 82),Z2019,Z2904,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,Z2054,Z2977⟩,⟨⟨Z332,Z4041,Z332,Z332⟩,Z1236,Z2255,Z3333⟩,⟨⟨(R Z561 u79 79),Z4142,(R Z561 u79 79),(R Z561 u79 79)⟩,(R u96 (R u94 Z1539 94) 96),Z2459,Z3632⟩,⟨(R u18 (R u1 Z836 1) 18),Z1882,(R (R Z2724 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3954 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1100 u30 30),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3082⟩,⟨⟨Z378,Z4060,Z378,Z378⟩,(R u18 Z1303 18),Z2294,Z3434⟩,⟨⟨(R u15 Z619 15),Z4163,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u98 Z1737 98),(R (R Z2539 u97 97) u121 121),Z3688⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1938 98),Z2767,Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3997 u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1154 u31 31) u55 55),Z2172,(R Z3123 u128 128)⟩,⟨⟨Z429,Z4106,Z429,Z429⟩,Z1394,Z2342,Z3496⟩,⟨Z675,Z1778,(R (R Z2620 u55 55) u59 59),Z3741⟩,⟨Z966,Z1988,Z2872,Z3886⟩⟩,⟨⟨⟨Z262,Z4022,Z262,Z262⟩,(R u96 Z1210 96),Z2230,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z517 15),(R Z4124 u109 109),(R u15 Z517 15),(R u15 Z517 15)⟩,(R u96 Z1438 96),(R u63 (R u15 Z2392 15) 63),Z3560⟩,⟨(R u15 Z778 15),(R u98 Z1837 98),Z2670,Z3793⟩,⟨(R u82 Z1010 82),Z2027,(R (R Z2910 u119 119) u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3939,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,Z2060,Z3004⟩,⟨⟨Z345,Z4045,Z345,Z345⟩,Z1247,Z2259,Z3341⟩,⟨⟨Z568,Z4146,Z568,Z568⟩,(R u96 (R u94 Z1644 94) 96),Z2476,Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,(R (R Z2747 u119 119) u125 125),Z3835⟩⟩,⟨⟨⟨Z158,(R Z3959 u78 78),Z158,Z158⟩,(R u94 (R u82 Z1113 82) 94),(R u34 Z2125 34),Z3087⟩,⟨⟨Z400,Z4079,Z400,Z400⟩,(R u94 (R u82 Z1332 82) 94),(R Z2302 u61 61),Z3456⟩,⟨Z625,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2561 18) 34),Z3718⟩,⟨Z926,(R u98 Z1948 98),Z2781,Z3868⟩⟩,⟨⟨⟨Z218,Z4005,Z218,Z218⟩,(R Z1176 u95 95),(R Z2191 u59 59),(R Z3198 u61 61)⟩,⟨⟨(R u65 Z446 65),Z4110,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1403,Z2348,Z3521⟩,⟨(R u15 Z725 15),(R Z1795 u97 97),Z2630,Z3759⟩,⟨(R u18 Z973 18),(R (R Z2008 u111 111) u119 119),(R Z2880 u55 55),Z3898⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4026,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1215,Z2235,(R u63 Z3270 63)⟩,⟨⟨Z522,(R Z4128 u109 109),Z522,Z522⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u63 Z2399 63),Z3578⟩,⟨(R u15 Z784 15),(R u98 Z1841 98),Z2680,Z3801⟩,⟨Z1023,Z2031,(R u57 Z2922 57),Z3920⟩⟩⟩,⟨⟨⟨⟨Z113,(R Z3944 u78 78),Z113,Z113⟩,Z1072,(R u57 Z2070 57),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z353,Z4051,Z353,Z353⟩,Z1256,Z2266,Z3375⟩,⟨⟨Z590,Z4152,Z590,Z590⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2485 u111 111) u128 128),Z3649⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1912 34),(R (R Z2752 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨Z184,Z3983,Z184,Z184⟩,(R u82 Z1121 82),(R u34 Z2134 34),(R Z3094 u59 59)⟩,⟨⟨Z405,Z4091,Z405,Z405⟩,Z1349,Z2332,Z3463⟩,⟨(R u15 Z631 15),Z1754,(R u98 (R u82 Z2587 82) 98),Z3724⟩,⟨Z937,Z1962,Z2788,Z3876⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4010,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1181 u95 95) u119 119),(R u123 Z2204 123),(R (R Z3202 u30 30) u61 61)⟩,⟨⟨Z471,Z4115,Z471,Z471⟩,(R Z1415 u32 32),Z2369,Z3538⟩,⟨(R u15 Z737 15),(R u34 Z1802 34),Z2647,Z3773⟩,⟨(R u18 Z985 18),Z2013,(R Z2884 u55 55),Z3902⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4030,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u96 Z1223 96),Z2243,Z3318⟩,⟨⟨(R u15 Z530 15),Z4133,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u94 Z1478 94),Z2446,Z3589⟩,⟨Z792,Z1860,Z2693,Z3809⟩,⟨Z1037,Z2042,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3931,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1046,Z2047,(R u57 Z2969 57)⟩,⟨⟨(R u15 Z318 15),Z4038,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u96 Z1228 96),Z2252,Z3327⟩,⟨⟨Z546,Z4139,Z546,Z546⟩,(R u96 (R u94 Z1530 94) 96),Z2456,Z3596⟩,⟨(R u96 Z823 96),Z1875,Z2710,Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3951 u78 78) u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1083 18),(R u57 Z2083 57),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z375,Z4057,Z375,Z375⟩,Z1288,Z2273,Z3399⟩,⟨⟨Z616,Z4158,Z616,Z616⟩,(R u34 (R Z1729 u2 2) 34),Z2511,Z3683⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z2761,Z3858⟩⟩,⟨⟨⟨Z194,Z3994,Z194,Z194⟩,Z1141,(R u98 Z2160 98),(R u123 Z3106 123)⟩,⟨⟨(R u1 Z423 1),Z4103,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1367 u31 31) u59 59),Z2338,Z3489⟩,⟨(R (R (R Z666 u78 78) u79 79) u109 109),Z1768,(R (R Z2615 u55 55) u59 59),Z3737⟩,⟨Z950,(R Z1983 u55 55),Z2805,Z3883⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4017,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1198,Z2227,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,(R u96 Z1432 96),(R u63 Z2385 63),Z3545⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1828 98),Z2656,Z3789⟩,⟨(R u82 Z1007 82),Z2020,(R (R Z2906 u119 119) u128 128),Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3935,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1058,Z2055,Z2978⟩,⟨⟨Z333,Z4042,Z333,Z333⟩,(R u57 Z1239 57),Z2256,Z3335⟩,⟨⟨(R Z563 u79 79),Z4143,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u96 (R u94 Z1541 94) 96),Z2460,Z3633⟩,⟨(R u18 (R u1 Z838 1) 18),Z1894,(R (R Z2726 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3955 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),Z2117,Z3084⟩,⟨⟨Z387,Z4061,Z387,Z387⟩,(R u94 (R u82 Z1319 82) 94),(R Z2297 u61 61),Z3445⟩,⟨⟨(R u15 Z620 15),Z4164,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3697⟩,⟨Z917,(R u98 Z1942 98),Z2768,Z3862⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3998 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1155 u31 31) u55 55),Z2174,Z3177⟩,⟨⟨(R u65 Z434 65),Z4107,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1397,Z2343,Z3500⟩,⟨(R Z692 u30 30),Z1779,Z2624,Z3745⟩,⟨Z967,Z1997,Z2875,Z3891⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4023,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1212,Z2231,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z518 15),(R Z4125 u109 109),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u96 Z1439 96),(R u63 Z2394 63),Z3574⟩,⟨(R u15 Z779 15),(R u98 Z1838 98),Z2673,Z3794⟩,⟨(R u82 Z1011 82),Z2028,(R Z2911 u128 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3941 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,Z2064,Z3007⟩,⟨⟨(R Z347 u79 79),Z4046,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u57 Z1248 57),Z2261,Z3349⟩,⟨⟨Z573,Z4149,Z573,Z573⟩,(R u96 (R u94 Z1646 94) 96),Z2479,Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),(R (R Z2748 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨Z159,(R Z3960 u78 78),Z159,Z159⟩,(R u82 Z1115 82),(R u34 Z2126 34),Z3089⟩,⟨⟨Z402,Z4081,Z402,Z402⟩,Z1341,Z2329,Z3458⟩,⟨Z627,Z1746,(R u98 (R u82 Z2577 82) 98),Z3719⟩,⟨Z934,(R u98 Z1949 98),Z2782,Z3873⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4006,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2193 u59 59),(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1404,Z2349,Z3524⟩,⟨(R u15 Z726 15),(R Z1796 u97 97),(R u123 Z2634 123),Z3762⟩,⟨(R u18 Z974 18),(R (R Z2009 u111 111) u119 119),(R Z2881 u55 55),Z3899⟩⟩,⟨⟨⟨Z303,Z4027,Z303,Z303⟩,(R u96 Z1216 96),Z2239,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z524 15),(R Z4129 u109 109),(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u63 (R u15 Z2401 15) 63),Z3579⟩,⟨(R u15 Z786 15),Z1850,Z2690,Z3803⟩,⟨Z1025,Z2039,(R u57 Z2932 57),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z3945 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1074,(R u57 Z2074 57),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z365,Z4053,Z365,Z365⟩,Z1267,Z2267,Z3385⟩,⟨⟨Z612,Z4153,Z612,Z612⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2486 u111 111) u128 128),Z3651⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),Z2753,Z3847⟩⟩,⟨⟨⟨Z186,Z3984,Z186,Z186⟩,Z1129,(R u98 Z2148 98),(R Z3096 u59 59)⟩,⟨⟨Z406,Z4093,Z406,Z406⟩,Z1355,Z2333,Z3464⟩,⟨(R u15 Z632 15),Z1763,Z2594,Z3726⟩,⟨Z938,Z1965,Z2793,Z3878⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4013,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,(R Z2218 u111 111),Z3220⟩,⟨⟨(R Z483 u2 2),Z4116,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u96 Z1421 96),(R (R Z2377 u78 78) u109 109),Z3539⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 Z1810 34),Z2652,Z3774⟩,⟨(R u82 Z997 82),Z2014,Z2897,Z3906⟩⟩,⟨⟨⟨Z310,Z4032,Z310,Z310⟩,Z1224,Z2244,Z3319⟩,⟨⟨(R u15 Z531 15),Z4134,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u94 Z1481 94),Z2448,Z3591⟩,⟨Z795,Z1862,Z2695,Z3810⟩,⟨Z1038,Z2043,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
