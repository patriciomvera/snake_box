import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2521673 : Store4 := (node (node (node (node (node (lf 548875) (lf 1414164371814629418) (lf 860261) (lf 3309941)) (node (lf 114910844559497) (lf 58829979623499) (lf 1695919) (lf 128653330300956)) (node (lf 50031738724379) (lf 5839151123) (lf 1056863) (lf 131955220676686)) (node (lf 1433647) (lf 136904298930389) (lf 3342661) (lf 1433647))) (node (node (lf 11208351879) (lf 1432179320012849198) (lf 62129454243913) (lf 3359103)) (node (lf 12013756563) (lf 15906513101) (lf 7852548179) (lf 113261375242286)) (node (lf 990878240020267148) (lf 16443416787) (lf 3449251) (lf 16643981402)) (node (lf 16174686353) (lf 53332555817045) (lf 3473751) (lf 16174686353))) (node (node (lf 10403029131) (lf 56630687948871) (lf 58830516477995) (lf 126453501706256)) (node (lf 10256632912558071889926) (lf 936862535504150670) (lf 138555110105300) (lf 12214640694)) (node (lf 1368103) (lf 118211661586583) (lf 3309861) (lf 131957099724906)) (node (lf 1499191) (lf 139103322218653) (lf 3490145) (lf 1499191))) (node (node (lf 9731956875) (lf 5973286983) (lf 110016824881924623227781164) (lf 126454038577176)) (node (lf 48932092911641) (lf 132506252353741) (lf 136905574121656) (lf 138550948364346)) (node (lf 32438747504683) (lf 66526963769429) (lf 3211577) (lf 32438747504683)) (node (lf 66524279136309) (lf 53332287299617) (lf 3178861) (lf 66524279136309)))) (node (node (node (lf 1204363) (lf 12550824107) (lf 57731273482311) (lf 3424633)) (node (lf 936845489248239752) (lf 58829979607051) (lf 62129722695761) (lf 11677319203)) (node (lf 10537361547) (lf 117661972979858) (lf 8658067577) (lf 123159664394326)) (node (lf 11142112670088899641358) (lf 136904298930329) (lf 3162443) (lf 11142112670088899641358))) (node (node (lf 13745036271623) (lf 614467) (lf 13282196222757368004680) (lf 3473791)) (node (lf 29139004497941) (lf 1695823) (lf 203417436438578) (lf 11677769774)) (node (lf 1261710) (lf 14564368533) (lf 3383707) (lf 128657893703776)) (node (lf 3959857203) (lf 68725718605909) (lf 3211609) (lf 3959857203))) (node (node (lf 11476885643) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 14429659287) (lf 62128917192783) (lf 70926621122665) (lf 136351656640566)) (node (lf 56628540137479) (lf 972895731106496662) (lf 3359023) (lf 138554572243056)) (node (lf 11437260579666835947558) (lf 1008927826794610844) (lf 3342691) (lf 11437260579666835947558))) (node (node (lf 13892722831) (lf 7047159881) (lf 131957302051020) (lf 138548666662936)) (node (lf 101715094462613) (lf 132506252353681) (lf 2072701) (lf 15033172035)) (node (lf 58827831894059) (lf 66526963769369) (lf 3473723) (lf 58827831894059)) (node (lf 1405189058262892568) (lf 106390194929471083827036192) (lf 3285391) (lf 1405189058262892568)))) (node (node (node (lf 2617368583) (lf 1532061) (lf 1612345848116297766) (lf 3539321)) (node (lf 3422773267) (lf 6241755211) (lf 13577380161132188991568) (lf 14362001443)) (node (lf 837755303000948874) (lf 6241820755) (lf 8658034785) (lf 131955757547606)) (node (lf 792729753094504590) (lf 51133398278219) (lf 3457359) (lf 792729753094504590))) (node (node (lf 13490135177) (lf 1679561) (lf 16712016103) (lf 85771570872336)) (node (lf 116558702747794) (lf 12322848423588720623686) (lf 8121131093) (lf 136351119769646)) (node (lf 53328528777241) (lf 48934106488855) (lf 3490065) (lf 15435874405)) (node (lf 3691405331) (lf 68725987057749) (lf 3473755) (lf 3691405331))) (node (node (lf 24740957921293) (lf 127008023060679) (lf 62129722712141) (lf 100065759117336)) (node (lf 14429642887) (lf 62128917192777) (lf 13872528070710125199416) (lf 117660227125306)) (node (lf 1515687) (lf 53332287348821) (lf 3506479) (lf 1515687)) (node (lf 828762948696850582) (lf 6510338127) (lf 3506535) (lf 828762948696850582))) (node (node (lf 13892706439) (lf 14564335817) (lf 1974503) (lf 102265050841116)) (node (lf 972861642219094152) (lf 1728595) (lf 14020102025498824900700) (lf 16107044931)) (node (lf 102816082649227) (lf 123709622509781) (lf 3309887) (lf 102816082649227)) (node (lf 16711622839) (lf 15101296848) (lf 3457393) (lf 16711622839)))) (node (node (node (lf 79187223900077411688054791) (lf 16912957596) (lf 15638257863) (lf 3391869)) (node (lf 10403094675) (lf 7315628109) (lf 13577380161131920359472) (lf 16107044899)) (node (lf 10478164982626875817996) (lf 7852433429) (lf 3293443) (lf 827482)) (node (lf 11879702673) (lf 12765570287955625000986) (lf 3375445) (lf 11879702673))) (node (node (lf 2885902347) (lf 1630279) (lf 16712016073) (lf 113259361976336)) (node (lf 30238247673863) (lf 14027448523) (lf 68727597867093) (lf 113261912113206)) (node (lf 352291) (lf 12617996333166656798742) (lf 3490077) (lf 128658296356966)) (node (lf 12483715218) (lf 139103322218709) (lf 3375457) (lf 12483715218))) (node (node (lf 25839664226311) (lf 1035941177416278150) (lf 68727060930637) (lf 117657945423896)) (node (lf 1253401) (lf 123709085573321) (lf 136905641238713) (lf 126456320278586)) (node (lf 1515657) (lf 66526963769431) (lf 3424567) (lf 1515657)) (node (lf 101167352037526) (lf 1843297) (lf 3309929) (lf 101167352037526))) (node (node (lf 44533509398543) (lf 14564270217) (lf 1925327) (lf 10469720092)) (node (lf 1269787) (lf 6107603027) (lf 16980549869) (lf 123159127523406)) (node (lf 128655344099466) (lf 123709622509721) (lf 3195205) (lf 128655344099466)) (node (lf 16711622809) (lf 106993846205060452603936802) (lf 3391859) (lf 16711622809))))) (node (node (node (node (lf 9518817198302440800262) (lf 1414164371814629402) (lf 893029) (lf 3342709)) (node (lf 792713258540826760) (lf 58829979639883) (lf 1080992568866095278) (lf 131951865233436)) (node (lf 50031738707987) (lf 6107586579) (lf 1056831) (lf 136353267253326)) (node (lf 25841409253391) (lf 123709622493337) (lf 3162439) (lf 25841409253391))) (node (node (lf 13355835527) (lf 1515697) (lf 66527500755017) (lf 3383707)) (node (lf 14161240211) (lf 14027432077) (lf 7852417075) (lf 117659421818926)) (node (lf 10403111055) (lf 14295916693) (lf 3482023) (lf 16912449626)) (node (lf 1466419) (lf 53332555817037) (lf 3490135) (lf 1466419))) (node (node (lf 10403045515) (lf 47834057990151) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 10268893331) (lf 1712209) (lf 16645005524) (lf 126456051843126)) (node (lf 30239724199943) (lf 118761685926086) (lf 3326245) (lf 136355146301546)) (node (lf 31339772796951) (lf 139103053717661) (lf 3514795) (lf 31339772796951))) (node (node (lf 113809185431691) (lf 7047028807) (lf 139104396091627) (lf 128653061865496)) (node (lf 84628054252200188107210772) (lf 123709085556881) (lf 136905573990584) (lf 13825065027)) (node (lf 58827026571307) (lf 53332287332377) (lf 3359035) (lf 58827026571307)) (node (lf 66524279136281) (lf 106390194929471084095537232) (lf 3244397) (lf 66524279136281)))) (node (node (node (lf 9799024774) (lf 12550824091) (lf 57731273482279) (lf 3449251)) (node (lf 1204243) (lf 99740291179273090748661770) (lf 62129722695729) (lf 12214255651)) (node (lf 12550643867) (lf 14228807826) (lf 8658067569) (lf 14362124374)) (node (lf 11142112669538808283150) (lf 9150593986187843240136) (lf 3359055) (lf 11142112669538808283150))) (node (node (lf 40133852274697) (lf 680003) (lf 13282196226605860028488) (lf 3506559)) (node (lf 46731190542357) (lf 44535523139655) (lf 203416228479026) (lf 126455514972206)) (node (lf 1228942) (lf 16443482325) (lf 3522823) (lf 131956428636256)) (node (lf 3557187603) (lf 51133398294557) (lf 3359067) (lf 3557187603))) (node (node (lf 13624369291) (lf 98531217821732469624815622) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 12282159251) (lf 53331750412305) (lf 66528306077785) (lf 138550679928886)) (node (lf 15503646887) (lf 118761685827734) (lf 3408175) (lf 138555109113976)) (node (lf 11437260579666835947542) (lf 1135028616360984732) (lf 3359079) (lf 11437260579666835947542))) (node (node (lf 11745222795) (lf 14027399367) (lf 138554371817676) (lf 10469269532)) (node (lf 119307280507029) (lf 8265082710607389065360) (lf 70926889558125) (lf 827459)) (node (lf 58827026554891) (lf 66526426767385) (lf 3506491) (lf 58827026554891)) (node (lf 1515703) (lf 123709890961617) (lf 3375473) (lf 1515703)))) (node (node (node (lf 4764852231) (lf 2072763) (lf 1612345848116068390) (lf 3187075)) (node (lf 5570256915) (lf 7315497035) (lf 13577380161132188991536) (lf 737315)) (node (lf 1286173) (lf 7852433491) (lf 8657969249) (lf 136353804124246)) (node (lf 1450033) (lf 51133398278171) (lf 3490127) (lf 1450033))) (node (node (lf 1138699) (lf 1745097) (lf 136905372803273) (lf 95667175669776)) (node (lf 1237015) (lf 12322848423588720623630) (lf 8121131061) (lf 138550143057966)) (node (lf 53328528777233) (lf 52232641470535) (lf 3277079) (lf 16107044965)) (node (lf 3959840787) (lf 68725987057741) (lf 3490139) (lf 3959840787))) (node (node (lf 112159850864778) (lf 127008023109831) (lf 62129722712109) (lf 102264782405656)) (node (lf 14429905047) (lf 62128917192721) (lf 13872528070710125068344) (lf 12482986042)) (node (lf 1515697) (lf 66526426882133) (lf 3522863) (lf 1515697)) (node (lf 101167352135846) (lf 6376087639) (lf 3539303) (lf 101167352135846))) (node (node (lf 13892968591) (lf 15638077641) (lf 1974479) (lf 10469531676)) (node (lf 972878684850667668) (lf 50033618231379) (lf 1711438235534524524) (lf 16912449603)) (node (lf 129205167022219) (lf 136903762043093) (lf 3350935) (lf 129205167022219)) (node (lf 1515673) (lf 15101264080) (lf 3482023) (lf 1515673)))) (node (node (node (lf 9597689991) (lf 4228341815) (lf 1044962122311188646) (lf 3416479)) (node (lf 10403111059) (lf 14027432139) (lf 16175177937) (lf 100067235512366)) (node (lf 10537361557) (lf 102762974726248130400632852) (lf 3326211) (lf 15435874394)) (node (lf 16174686383) (lf 12765570287955624935450) (lf 3359063) (lf 16174686383))) (node (node (lf 5033385995) (lf 47834058006599) (lf 1925227) (lf 117657408552976)) (node (lf 47832447000599) (lf 14027448519) (lf 68727597867061) (lf 117659958689846)) (node (lf 417827) (lf 12617996332616565440534) (lf 3522845) (lf 131956831289446)) (node (lf 3825639475) (lf 123709890928797) (lf 3408225) (lf 3825639475))) (node (node (lf 43431850270727) (lf 1035945575462789254) (lf 68727060930605) (lf 10201284632)) (node (lf 31338296188951) (lf 114912858284177) (lf 136905641107641) (lf 128655343566906)) (node (lf 1908921) (lf 53332287348761) (lf 3473719) (lf 1908921)) (node (lf 100617260679318) (lf 53332555800657) (lf 3342697) (lf 100617260679318))) (node (node (lf 82209907429036952849072140) (lf 1663051) (lf 1925295) (lf 123155772080156)) (node (lf 32437539397651) (lf 5704933395) (lf 16980549853) (lf 13825253454)) (node (lf 3288703019) (lf 136903762043081) (lf 3227973) (lf 3288703019)) (node (lf 1531963) (lf 1884387) (lf 3424627) (lf 1531963))))) (node (node (node (node (lf 1138823) (lf 1414164371814563866) (lf 958565) (lf 3252619)) (node (lf 936828446616682632) (lf 50033081278475) (lf 1974385) (lf 136349911810076)) (node (lf 50031738707979) (lf 102157552558725185994768402) (lf 778303) (lf 138552290541646)) (node (lf 11142112670088899674150) (lf 136904298930377) (lf 3211591) (lf 11142112670088899674150))) (node (node (lf 11208417415) (lf 1507504) (lf 66528037642313) (lf 3408255)) (node (lf 14161436819) (lf 15906611405) (lf 203417436569682) (lf 11677679662)) (node (lf 10335993998) (lf 14832836821) (lf 3514795) (lf 15033213024)) (node (lf 32439284441139) (lf 68725987057755) (lf 3539287) (lf 32439284441139))) (node (node (lf 11476787339) (lf 56630151012359) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 10268893319) (lf 53331750412365) (lf 16913440980) (lf 128655075131446)) (node (lf 56628540203047) (lf 972895731106496662) (lf 3162411) (lf 138554169589866)) (node (lf 34638307680279) (lf 139103053652125) (lf 3162467) (lf 34638307680279))) (node (node (lf 9731956871) (lf 5973352521) (lf 139104127639757) (lf 131951596797976)) (node (lf 84628054252200188107210760) (lf 132506252353737) (lf 136904768684216) (lf 14362001475)) (node (lf 58827831877675) (lf 66526963769417) (lf 3391803) (lf 58827831877675)) (node (lf 66524279119897) (lf 106390194929471084095537184) (lf 3309933) (lf 66524279119897)))) (node (node (node (lf 1105927) (lf 12550758555) (lf 57731273252903) (lf 3473785)) (node (lf 1812127763) (lf 128656552321162) (lf 70926084186193) (lf 12482723875)) (node (lf 12550627475) (lf 14363025554) (lf 8658067553) (lf 126458199326806)) (node (lf 11745452175) (lf 9150562459341049888920) (lf 3408207) (lf 11745452175))) (node (node (lf 84122371432583) (lf 811075) (lf 136905372803303) (lf 3539327)) (node (lf 86321931657363) (lf 44535523139599) (lf 2007157) (lf 128654538260526)) (node (lf 10335993998) (lf 14832803989) (lf 3375377) (lf 136354475212896)) (node (lf 32439284424723) (lf 51133398229021) (lf 3391835) (lf 32439284424723))) (node (node (lf 13624500363) (lf 118211393167559) (lf 1941613) (lf 10200834072)) (node (lf 14429642899) (lf 62127843434513) (lf 66528306077753) (lf 12482797626)) (node (lf 127005875298439) (lf 118211594469526) (lf 3440943) (lf 127005875298439)) (node (lf 11437260579666835849238) (lf 6510338139) (lf 3424615) (lf 11437260579666835849238))) (node (node (lf 13892706443) (lf 14564270279) (lf 138554573168844) (lf 95667980976156)) (node (lf 119309428007063) (lf 8855378520966094717072) (lf 70926889492573) (lf 15435874371)) (node (lf 58827831861259) (lf 103972048106303450790821912) (lf 3522875) (lf 58827831861259)) (node (lf 12416639129) (lf 123709823844560) (lf 3408241) (lf 12416639129)))) (node (node (node (lf 4764917767) (lf 16980074653) (lf 1612345298024710182) (lf 3219847)) (node (lf 5570453523) (lf 6241787981) (lf 13577312604388730732592) (lf 15033172003)) (node (lf 15944730714125) (lf 6241853525) (lf 3162371) (lf 138552827412566)) (node (lf 62125695688721) (lf 52232909905947) (lf 3162451) (lf 62125695688721))) (node (node (lf 1812062219) (lf 1745101) (lf 16712081641) (lf 100065222246416)) (node (lf 30238247673875) (lf 12322848423588720590862) (lf 8389566549) (lf 102266795671606)) (node (lf 53328528744465) (lf 12617996333166656897094) (lf 3375385) (lf 16643981413)) (node (lf 102816619585683) (lf 68725987057693) (lf 3539291) (lf 102816619585683))) (node (node (lf 112160656171146) (lf 127008023044231) (lf 68726792478797) (lf 10201096216)) (node (lf 118209782145159) (lf 123709085573325) (lf 13872528070709319761976) (lf 123157785346106)) (node (lf 1450121) (lf 48934106603545) (lf 3359031) (lf 1450121)) (node (lf 101167352135830) (lf 6376087631) (lf 3211625) (lf 101167352135830))) (node (node (lf 7600842263877932630150) (lf 14027399305) (lf 1974447) (lf 113260167282716)) (node (lf 972878684850667656) (lf 5839167571) (lf 1711438235534524508) (lf 117661569302606)) (node (lf 102266259726474) (lf 123709622509769) (lf 3547567) (lf 102266259726474)) (node (lf 2039993) (lf 123709823844560) (lf 3506545) (lf 2039993)))) (node (node (node (lf 13355786375) (lf 4228341807) (lf 1908841) (lf 3441021)) (node (lf 12013723795) (lf 14832738507) (lf 16175145169) (lf 102266258800686)) (node (lf 121506572230805) (lf 14564368595) (lf 3350935) (lf 15704342618)) (node (lf 1450129) (lf 12765570287405265141786) (lf 3408215) (lf 1450129))) (node (node (lf 5033517067) (lf 56630151028807) (lf 59930565173291) (lf 9664413712)) (node (lf 47832446984211) (lf 14027448463) (lf 112434676557187076642734132) (lf 12214550582)) (node (lf 811043) (lf 119311441748119) (lf 3178789) (lf 136354877866086)) (node (lf 7852171315) (lf 139103322218701) (lf 3440993) (lf 7852171315))) (node (node (lf 43433863553039) (lf 1646665) (lf 110016382146554406048989228) (lf 123155503644696)) (node (lf 31337759301641) (lf 132506252353743) (lf 136904835801273) (lf 131953878499386)) (node (lf 1044936280432230536) (lf 48934106505241) (lf 3506487) (lf 1044936280432230536)) (node (lf 1515577) (lf 53332555800609) (lf 3391851) (lf 1515577))) (node (node (lf 82209907429036952849072136) (lf 50033081294923) (lf 1892559) (lf 10469810204)) (node (lf 50029725442067) (lf 6107619411) (lf 16980484317) (lf 126457662455886)) (node (lf 7315234859) (lf 119311441666201) (lf 3260741) (lf 7315234859)) (node (lf 34638576115739) (lf 1917155) (lf 3506547) (lf 34638576115739))))) (node (node (node (node (lf 1204359) (lf 11584834533905444192282) (lf 1892455) (lf 3375481)) (node (lf 936845489248256140) (lf 58829174300683) (lf 70926084186217) (lf 138548935098396)) (node (lf 10537361555) (lf 117661972979858) (lf 210015311609918) (lf 14362034262)) (node (lf 11142112670088899674126) (lf 123709622395033) (lf 3342663) (lf 11142112670088899674126))) (node (node (lf 13355901063) (lf 581699) (lf 13282160193960349040712) (lf 3441023)) (node (lf 15944596496403) (lf 14832738445) (lf 203417436569650) (lf 123156980039726)) (node (lf 1261718) (lf 16443449557) (lf 3547567) (lf 126458870415456)) (node (lf 3691421747) (lf 53332555816989) (lf 3178841) (lf 3691421747))) (node (node (lf 13624270987) (lf 56630687883271) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 12282175639) (lf 53331750412361) (lf 2039929) (lf 131953610063926)) (node (lf 56628003266567) (lf 118761685926038) (lf 3326251) (lf 136355548954736)) (node (lf 30239992635415) (lf 1135030266232471756) (lf 3309923) (lf 30239992635415))) (node (node (lf 11745239183) (lf 7047094345) (lf 139104396091597) (lf 136349643374616)) (node (lf 84122774184073) (lf 123709085524113) (lf 1121530463204868280) (lf 737347)) (node (lf 32438747488267) (lf 53332287234073) (lf 3440955) (lf 32438747488267)) (node (lf 1405154423445291032) (lf 106390194929471084095471648) (lf 3342701) (lf 1405154423445291032)))) (node (node (node (lf 1543626759) (lf 102816283967642) (lf 1612345848116297798) (lf 3506553)) (node (lf 3422740499) (lf 1679437) (lf 62129454063665) (lf 13825064995)) (node (lf 12550627467) (lf 1744981) (lf 8658034801) (lf 128657222615126)) (node (lf 11745419407) (lf 52233044189267) (lf 3440975) (lf 11745419407))) (node (node (lf 10268778631) (lf 11953940565911115726914) (lf 136904835915977) (lf 83572547584016)) (node (lf 116558434312338) (lf 44535523106831) (lf 8389599349) (lf 131953073193006)) (node (lf 18143888220177) (lf 1761367) (lf 3457297) (lf 138553498501216)) (node (lf 3959873587) (lf 68725718605853) (lf 3440987) (lf 3959873587))) (node (node (lf 15944059559947) (lf 113812943986823) (lf 68727060930667) (lf 95667712540696)) (node (lf 12282159239) (lf 62128917192781) (lf 13872528070710125199448) (lf 113262180548666)) (node (lf 1450151) (lf 1777753) (lf 3457327) (lf 1450151)) (node (lf 11437260579116744491030) (lf 6510338135) (lf 3457383) (lf 11437260579116744491030))) (node (node (lf 11745222791) (lf 15638012103) (lf 1974507) (lf 100066027552796)) (node (lf 828746454143238280) (lf 8855446076609772716176) (lf 68727329366109) (lf 15704342595)) (node (lf 90067113590792198824411146) (lf 103972048137830297449857048) (lf 3211583) (lf 90067113590792198824411146)) (node (lf 16711622839) (lf 15101296856) (lf 3441009) (lf 16711622839)))) (node (node (node (lf 4765048839) (lf 2072733) (lf 128108608643271) (lf 3375485)) (node (lf 10134659219) (lf 7315529805) (lf 13577380161132188794928) (lf 15435874339)) (node (lf 10478164982626875818004) (lf 7852499029) (lf 3187075) (lf 15033172058)) (node (lf 1450159) (lf 12765570287955625001034) (lf 3293523) (lf 1450159))) (node (node (lf 5033287691) (lf 14228750536) (lf 16175145161) (lf 102264245534736)) (node (lf 47830433718291) (lf 12322848423038629232654) (lf 8389566517) (lf 12214362166)) (node (lf 319523) (lf 12617996333166656897046) (lf 3490073) (lf 16912449637)) (node (lf 12215279762) (lf 68725718556701) (lf 3318163) (lf 12215279762))) (node (node (lf 1171471) (lf 963883583378350214) (lf 68726792478765) (lf 113259898847256)) (node (lf 7896026202252887867526) (lf 114912858316945) (lf 136905641238745) (lf 12483076154)) (node (lf 1908913) (lf 53332287348809) (lf 3408183) (lf 1908913)) (node (lf 828762948696850582) (lf 6376054863) (lf 3228009) (lf 828762948696850582))) (node (node (lf 1187857) (lf 15638143177) (lf 1925351) (lf 117658213859356)) (node (lf 972878684850651272) (lf 47834460741651) (lf 1711438235534458972) (lf 13825163342)) (node (lf 128654538793098) (lf 136904298930391) (lf 3178821) (lf 128654538793098)) (node (lf 16711622809) (lf 7181492323) (lf 3359091) (lf 16711622809)))) (node (node (node (lf 10134610055) (lf 4228309039) (lf 66528037642343) (lf 3539325)) (node (lf 14161207443) (lf 14832771277) (lf 1085497268139327664) (lf 11677491246)) (node (lf 14832345237) (lf 14832804051) (lf 3416479) (lf 16107044954)) (node (lf 1974449) (lf 1810525) (lf 3424599) (lf 1974449))) (node (node (lf 9597722763) (lf 56630687899719) (lf 59930564976683) (lf 123154966773776)) (node (lf 47832446984199) (lf 13893165199) (lf 139104933028053) (lf 123157516910646)) (node (lf 1315106070263595042) (lf 119311441649815) (lf 3195173) (lf 138553901154406)) (node (lf 7852204085) (lf 123709890863261) (lf 3473761) (lf 7852204085))) (node (node (lf 43433863536647) (lf 5436416071) (lf 110016824868412175078228012) (lf 10201374744)) (node (lf 31337759285257) (lf 123709085573265) (lf 136905574121688) (lf 136351925076026)) (node (lf 1400875) (lf 66526426882073) (lf 3522871) (lf 1400875)) (node (lf 31339772813337) (lf 53332555735073) (lf 3457387) (lf 31339772813337))) (node (node (lf 114908697059469) (lf 58829174317131) (lf 1892527) (lf 126454307012636)) (node (lf 50029725442059) (lf 50033618214931) (lf 139104597410012) (lf 128656685744206)) (node (lf 7315267629) (lf 136903762043033) (lf 3293509) (lf 7315267629)) (node (lf 32439015923739) (lf 827491) (lf 3277173) (lf 32439015923739))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3631f81950d4d 0xac23a7c40308bd 0x8da3a8c2c907a2 0x182c2a6475384e2) (w 0x1cb23abc5cd0eab 0x19923acc727083e 0x1d6e3a3872b06d2 0x17ba3aec60b0c11)) (q (w 0x15223afc6090c16 0x107c35547618c46 0x1d9630585bc8ec7 0x1da61f487678c12) (w 0x141a3b5c41f099d 0x181a3b6c5290c42 0x188c2dc476f8c46 0x1dce31186208ee3))) (q (q (w 0xfa43bac5070b72 0x1de631185628eef 0x10543bdc5230b9d 0x1dce3b986068efb) (w 0x1dbc2aa477f8a0e 0x1e0614d87528edf 0x18843c1c6230bd5 0x1e1e28384990f0b)) (q (w 0xb6e16b82db046d 0x117c2bd86050bc5 0x170c298445f845e 0x1e260a281848a63) (w 0x1a0a3c5c7610bd5 0x141a3c6c71f074e 0x2cc0ea478f8c56 0xb4c09a83e88f23)))) (q (q (q (w 0xf341e787068f27 0x1c241e987168f2b 0x5a40c347958f2a 0x9ac138834a8f2f) (w 0x1e6e1c383f28f33 0x1e7630c861b0b75 0x49a3cfc2dd07e5 0x32409547a18192)) (q (w 0x1e963d086a28f47 0x49c06380c90d75 0x1ea603981288f4f 0x1eae34d80730d71) (w 0x1a6c3d6c06b0015 0x1ec629486168f5f 0x16423d9c5c30b81 0x67c11245918be6))) (q (q (w 0x1ede17283f28f6b 0x15442c9c5c30b25 0x1eee29085588f73 0x16e42d5c6230b55) (w 0x1efe292856a8f7b 0x16ca3e0c61b0ac9 0x16ac30b47bf8f7e 0x1c8c1e987148f87)) (q (w 0x1f1e084800a8f8b 0x14742c047c9820e 0x8da3e5c543045e 0xfcc1de83b905b2) (w 0x189c28347cd87de 0x1f3e16a83f08c4f 0xe1c1c18237077a 0xee411b47d18f9a))))) (q (q (q (q (w 0xf5c38347d3877a 0x1b437b47d587aa 0x148c2a747d78016 0x2c03686f88fb3) (w 0x1d863b086168fb7 0x8da3eec1dd0399 0xf4c35e47df85aa 0x188c2aa47e18d76)) (q (w 0x1f96292855c8fc7 0x166a3f3c60b0b3d 0x1fa6303859b8c46 0x1fae26182a109fd) (w 0x17cc31447ed846e 0x153e283854f0fdf 0x31c07747f18312 0x149c2a947f383da))) (q (q (w 0x163a3fac1890aa7 0x186c30c47f78fce 0x158430a853e8ff3 0x65c35147fb827e) (w 0x1ffe03681288ffb 0x1f443654801821e 0x200400548038d72 0x65c35948058d72)) (q (w 0x20262bb822e900f 0x201e365821f100d 0x147609f851d0a85 0x150e28f85f90951) (w 0x49a405c06b0251 0x203e086880d8186 0x2046036806b0d41 0x204e087810d0015)))) (q (q (q (w 0x2056087806b0259 0x75402180a10015 0x205e069812b024e 0x80c40cc7c10aad) (w 0x6bc101481b839e 0x207e3d8858a903b 0x49c09480cd0f59 0x208e311858a9043)) (q (w 0x1674412c61b0b59 0x1d22414c399104f 0x1f4a415c70505ba 0x1424396482d85ca) (w 0x144c396482f8a1a 0x144436448318a1e 0x1dec2d048338d7e 0x1d563aa8558906b))) (q (q (w 0xfc241bc15709c9 0x47c0584839853a 0xfbc08fc097065a 0x2c241dc0f701ea) (w 0x49c19480990236 0x7b406387f31076 0x20f617e871a9077 0x264196811d0161)) (q (w 0x20fe1fb8728823b 0x210639385110e79 0x1d1a315c5c30c55 0x20c6418872b0a22) (w 0x1ac22f8c5230be1 0x1c5a421c6a306b2 0x211633d872f075e 0x134a423c2a108d9)))))) (q (q (q (q (q (w 0x14843048849895e 0x12443af84d49097 0x213e0b48204909b 0x159c2fdc60b0bf5) (w 0x188e31185f690a3 0x442429c4af09e9 0x51438d4855800e 0x186c2ab48578d7a)) (q (w 0x17da42dc5f910b3 0xf343eb45f78f62 0x1f5e08381268f63 0x187242ec60709a9) (w 0x217e30484f50a42 0x21861e883cd0ded 0x344431c0cd0015 0x113c20f884c90cb))) (q (q (w 0x1f8c30b484d8a02 0x12ac19984148fc7 0x1be41ea87168667 0x21a6309851490cf) (w 0x21ae09f80030a7a 0x1b4a436c16302d6 0x186c2fc486f879a 0x129c42d81ca90e3)) (q (w 0x5a40c548738a0a 0x129c42d81ce90eb 0xca4058485b8a0a 0x49a43bc0ef01ea) (w 0x14540014879803e 0x1fe42f645158a2e 0x21ee25784a88a2f 0x6bc100487d835e)))) (q (q (q (w 0x7343b784d490ff 0x220630d854a8edf 0x6bc0e548838aca 0x1b7c0b486b0910b) (w 0x21864308866910f 0x219e28281af040d 0x15b2444c1450315 0x187c43385278a4e)) (q (w 0x187e068812a8adb 0x1052445c0b30259 0x1de430b488d828a 0x2246038812a911f) (w 0x1352449c44d09e5 0x1e0c2c54895883e 0x1e0e2b288668b17 0x196244bc8190391))) (q (q (w 0x6bc255489983c6 0x227602281289137 0x1414444489f8092 0x220644085f89113) (w 0x13fa450c5f30bbd 0x5a422344c38986 0x177630d85dc9147 0x61a452c5270401)) (q (w 0xf3438d478b8f16 0x33409348a78e4e 0x1c43d887da9153 0x1b523d8c8610552) (w 0x1e0a437c10d10de 0x16523c1c54b0a3e 0x173419945958c26 0x153428f85210bf2))))) (q (q (q (q (w 0xcce282818b0a96 0x2a2c4c6130b11 0x140444a45f980e2 0x22ae22784f6912b) (w 0xd1c456c26d04b1 0x113c24b48af869a 0x182e30585cc9163 0xfba459c15103a9)) (q (w 0x10f424948b5863e 0xa3221ec1850822 0xdd411b48b78096 0xe1411b48b986e2) (w 0x16b642c85ac9177 0xfea42cc8b907e5 0x8da45ec44b08ee 0x131426f48bf863e))) (q (q (w 0x61420584449183 0x17ac2a585df0926 0x15a4294851f0a46 0x113c10285630aca) (w 0x102e0b485050a02 0x49a2b1c7f50c21 0x49a2efc3470146 0x20640e546118142)) (q (w 0x230e20e84e48feb 0x17ac2a685cf0879 0x156c29485210a46 0x107c0e685550ab2) (w 0x514282850103c6 0x148e18f830a887b 0x231626f815b09c5 0xfba21ec1950879)))) (q (q (q (w 0x111a463c4df0656 0xb643ef48c99142 0x61c3b084f68fbf 0x14142808169089e) (w 0xb7c03482c08ec3 0x5142b188949197 0x22cc0ed45638a0a 0x32c09388b38142)) (q (w 0x233e0c98224919b 0x234619e852307dd 0x234e1f982bb0685 0xcfc1b887df0581) (w 0x4a402588d111a6 0x81246ac0cd00da 0x61c2a5851f0aca 0x11dc38e856582d2))) (q (q (w 0x1740ca85630e36 0x235e0f183d50a0a 0x1c7442687ed0e45 0x1a9423f847b0e36) (w 0x18f439081e311ae 0x1c7c35e865b0da6 0x1fd246bc2c307aa 0x1fd62828867035e)) (q (w 0xebc25787e309e9 0x1fb40d787050396 0x195c381867503c6 0x235c37b86cf0d72) (w 0x140407c88130212 0x5a43fa47e38a0a 0x1ae436781010fdb 0x14a430b84f68feb))))))) (q (q (q (q (q (q (w 0x1c142aa844f075e 0x83c0d182130396 0x1bf423b86ff0fea 0x1c040ca81e30ac6) (w 0x195c31c87030cea 0x140437b88110d72 0x1fd602280570a0a 0x113c29485eb092d)) (q (w 0x84c0e587230aaa 0x1414280820f0346 0x1ec08a80e29023 0x1524294852d0a6a) (w 0x235c3698169030e 0x1c6c23b871d1022 0x4bc0f181950ac6 0x19e431e87210d4a))) (q (q (w 0xf5438f86bd0cb6 0x11405781210fea 0xa8c094882100ae 0xfac17182e10fc6) (w 0x34c05985050586 0xddc1a780cd0192 0x218c1b888d5046e 0x11dc38e411586ea)) (q (w 0x6542b187610e36 0x1c722a4c3d500ba 0x11fc23d871b109a 0xf5416685490d4a) (w 0x1840ce80868a93 0x158e3aa81cc810f 0x1740b481451112 0x11c4352871d0e36)))) (q (q (q (w 0x152438f847508de 0x15da2a4c3d50a0a 0x15de117800310d2 0x2ac053802b0052) (w 0x14d4055c0e301ca 0x68c0e585550a52 0x204c0948045041e 0x18f409785490da6)) (q (w 0x19e4390872303c6 0x1c6434986bd0cb6 0xcc28283d50dce 0x2ae09780aa81c7) (w 0x14dc292860f1091 0x19d438281e30156 0x1ae432b86390e06 0x38c34786e30df6))) (q (q (w 0x1f4c1df82a7010e 0xa3c08a83f1073e 0xddc1b88375046e 0x34c0598501069e) (w 0x218c46a80330192 0x38e0f187ec8067 0x1c0c37f86a10d9e 0x1b4a072c6b90cae)) (q (w 0x1c8438e86a501c6 0x3941ea86bd0cb6 0x18409480f91026 0x106419582ed09be) (w 0x8dc23b847f08e2 0xd0c135829f04b2 0x2cc01983f307de 0x218c46a80c901a6))))) (q (q (q (q (w 0x6940d6886a8067 0x1c0c1ea872081c7 0x334468803281cb 0x8dc45a83468067) (w 0x28c00541159172 0x964153c34d034b 0x454171807508fe 0x45602182bd0f32)) (q (w 0x9641a680a30615 0x80220cc12708fe 0x6bc0b484f5111e 0x1b4c38e8723095e) (w 0x141428086bd0d4a 0x5a42b684f48a4b 0x1bfc38286cf095e 0x14941ea86b90d42))) (q (q (w 0x4341a6825908ee 0x1f4c20c800b0146 0x10c07c850101ca 0xdd41f88325073e) (w 0x4ac093811507e6 0xafc15340e58066 0x4ac093804301ca 0x7ac40b40e58066)) (q (w 0xddc0d28346822b 0x49c021811501ca 0x8da019c0330256 0x18409440e585ca) (w 0xd2c18e830a822b 0x8c20cc34d054f 0x14de068812b0a4b 0xce0198549800e)))) (q (q (q (w 0x15561f9829f07dd 0x15b61188235071a 0x1f5437b83d30de9 0x17e603685f88c1f) (w 0x9b416046938c1e 0x13fa3aac2d907e6 0x8dc193876188d2 0x1f4c3e682d50fab)) (q (w 0x18ec0ca840b0f8a 0x1d5412d88cb0582 0x2c409804b0da2 0x1c3c349812901f2) (w 0x1c3424086a308f2 0x183c239871108fa 0xe04389440b8066 0xb0431d87df087a))) (q (q (w 0x20e23f1c60f1196 0x1fb623c828d0572 0x10f419588c50e25 0x1f8c31d87df07de) (w 0x19643f688cb0582 0x9c06780c50fc2 0x1c34388840b000a 0x120423e870f0d46)) (q (w 0x2cc307847908e6 0x102e01986930256 0x17b428f861909ed 0x18f42278195092e) (w 0xb0c16f839f0f8a 0x14041f983ef0f9a 0x11cc38f84810d4a 0x11e420583d30e3a)))))) (q (q (q (q (q (w 0x74a28fc0330c1e 0x104444a814103ba 0x204c2e586090372 0x17bc06785290a42) (w 0x12643f083f70bd6 0x1c840ca841f087a 0xe0c1c0863d0cb6 0x140416187df05be)) (q (w 0x1a4c09580b30252 0x11cc38f84810d4a 0x102c1e9871b0e3a 0xcc307847908fa) (w 0xb02205c51f069e 0x2c025875504b6 0x14a63f682c08a3f 0x102c28f8005004e))) (q (q (w 0x11f434981290256 0xcca205c0330c1e 0x15c0b483f7035e 0x26c086812b0da6) (w 0x51423c871d0e0e 0x23343f086a50e36 0x183c240840b08fa 0x107427043338066)) (q (w 0x13140e6841103ba 0x14843e985590b9a 0x1c8428fc54d070a 0x65421e83f70312) (w 0x15c034865b0c7a 0x49c09480b30186 0x1c7438d81450666 0x11cc28286a50e3e)))) (q (q (q (w 0x11f446687e108f2 0xcc30784810816 0xcce1f983f1064a 0xfdc0c4851f0e25) (w 0x196431d8195087a 0x2cc061805700d2 0xc9428281270252 0x11e438783f307e2)) (q (w 0x1c340a284730e22 0x1f8419983d30d46 0x1204205847d119a 0x62a21ec0330c1e) (w 0x1b4402b81690f06 0x3e404d810d0256 0x1a8c3868145087a 0x141419983d30e1e))) (q (q (w 0x11f446687e108f2 0xcc30784810816 0x10f604d812a8667 0xccc15e851f8252) (w 0xce019860f0816 0xcce1f8878107dd 0xfba205c7cb027d 0x13fa290c3f104e2)) (q (w 0x126c11b8559864e 0x55c270449b85c2 0xc7418445cb844a 0x1a841eb86a28613) (w 0x1c1c08086768b9b 0x1a8c1e986a48bdb 0x1a841e886a68bdf 0x1a4e13682568c13))))) (q (q (q (q (w 0x17d23aac2d307d1 0xb8c1f847818b86 0x141c3b984d28f07 0xf923e2c4af0ee7) (w 0x209431247cb8eea 0x1f8e28383970fc3 0x6bc1cc85ad0395 0x15da2d6c21b05fa)) (q (w 0xd1a3f6c27d050a 0xa9423547f586ee 0x11240ff84aa88d7 0x205e22784429023) (w 0xbfe17f82f30aed 0x20861c38383046d 0x39241cc3811175 0x1da426a40e585c2))) (q (q (w 0xe6a3b4c41f06d2 0x1ef41f24849874a 0x170c2fe47bd8732 0x4aa2fec5b3094a) (w 0x1e042e0484d80d2 0x108416884908b83 0x72c3f285a28f03 0x167c3b283e48fcb)) (q (w 0x1d9616484908b3f 0x218e09881090cd9 0x168a433c19d0449 0x141a315c5070c56) (w 0x85433648698c4a 0x22261d283a70d66 0x189244ac3a50f95 0x141c30cc6190c36)))) (q (q (q (w 0x8ba312c4f10c37 0x185c27945818b02 0x141c3f785ce9177 0x173e357841f081e) (w 0x1886310877107c5 0x13da2d1c5c30b45 0xac230cc5070c32 0x149c31647718586)) (q (w 0x81e28382070fdf 0x107c3b5875f0921 0x157a3afc6ab0d5e 0x72c316855f8aea) (w 0x9c1a348cb8a0e 0x77411248d18686 0x235e0ad822491ab 0xd0a46cc55f039d))) (q (q (w 0x231246dc8d104b2 0xddc1f648dd86ee 0x1dfe3bf876a91bf 0x103a3c2c7850a0d) (w 0x15ec11748e1883e 0x124428b84f08af7 0x239616183f491c7 0x117a2bfc57f045d)) (q (w 0x10ac20748e782fe 0x188631085068857 0x141a2d9c5c30b65 0x1dfc35747ef8fde) (w 0x173e2e786aa91d3 0x1a72474c8e90d55 0xdc446d48eb8436 0x80a2e6c6090b9a)))))))) (q (q (q (q (q (q (q (w 0x13fc35946098fde 0xe62476c39f074a 0xfca3f0c5070fc2 0x23c61f888ef864a) (w 0x1d42479c2410561 0x94c1a148f58482 0x23e6021812a91ef 0x1fa419a48fb824e)) (q (w 0x1dae287876a91fb 0x92a213c401084d 0x8a4145424b844e 0x10a620084288517) (w 0x118225ec4050979 0x100c22e44618806 0xc16115830488bb 0x9220b7c13902dd))) (q (q (w 0x4f41fc4249844e 0x21261e6884887f3 0x1d523c9c5130f25 0x86c40d47558a26) (w 0x21b609c886c9037 0x126a3f6c2290fd9 0xf3444a449b87d6 0xbfe11582fe912b)) (q (w 0x1da23dec3cd0f79 0x146400147698a22 0xe28d80028a33 0x4fa00cc52b0031) (w 0x14fc09f451b8a7a 0x4fe2a0813e8a57 0x88229ec56f0441 0x15e411742218ae2)))) (q (q (q (w 0x8be2be822e8a7f 0x141a18dc5990635 0x18a428345418c5a 0x14be2f9852e8a0f) (w 0x14ea29cc5c30a71 0x15d400c453b8aea 0x15be30985c48033 0x15122b8c6130b05)) (q (w 0x185429545458c26 0x14fe30a853e8a57 0x15ea2bac6050bad 0x17a411745798c0a) (w 0x15ee2db8596845f 0x15fa28cc5b70a31 0x15cc2a3457d8b6e 0xe2b980028a8f))) (q (q (w 0xfe61ff822d07f1 0x126a2b9c21d109d 0x143444a42e585ca 0x15fe1e985ac8937) (w 0x1daa0ebc1d70d35 0xa0c479458391fa 0x1666412858c8b2f 0xb0c16e85970d41)) (q (w 0x16de0f7869a8b5b 0x40410145c38436 0x86c069869a8b8b 0x17a61cf84f48baf) (w 0x125a2f9c177041d 0x1fa419b46058f0a 0x3e4094461389a6 0x23dc350461580ae))))) (q (q (q (q (w 0x205c45085068c53 0xe6a316c6ad0d5e 0xebc08084f70f86 0x8c013812a8fd3) (w 0xfc09046938d26 0xc1a427c1090252 0x25c0574895813e 0x1e0a057c1270242)) (q (w 0x1140bb48f3877e 0x13ca0bbc129041e 0x222a28bc4970a2e 0x78c3b948fd81f2) (w 0x1abc227861891ff 0x113c30246198d5a 0xd3412a800a8c0b 0x240e12a834c9203))) (q (q (w 0x206112808101ed 0x188c19d81c50951 0x134434d86070b36 0x193c04081dd03da) (w 0xbb4120858306be 0x716357841f0d42 0x113c25285f709e1 0x2022fbc4af07ee)) (q (w 0xd7c268864f03ba 0x7143b688e90c0e 0x1abc20f847905da 0xbf42fb86ad0d56) (w 0x20635786ab095e 0x20435188d311b5 0xc7c1968325073e 0x8dc35283b90d66)))) (q (q (q (w 0x173446985ee8103 0x8dc18f83250102 0x12942fd858e8103 0x1ab41fb85ad038b) (w 0x236c35182fd08de 0xb7435083d50d56 0x17de18187ec8b9b 0x12bc18f83250b99)) (q (w 0x1ac404083b90d66 0x8da040c2370d4a 0x1f0c1cc45cd91de 0xe64413833691a7) (w 0x20604085cc91df 0xa0c27887c3072d 0x11f435686a1089e 0x207c15845cd88ee))) (q (q (w 0x1f0e227828309e2 0x8e43e184770d59 0x1a8c47b83430d42 0x1acc1cf85cd05fa) (w 0x186c27a47c38586 0xc7c19287c28c37 0x1acc35884af0d4a 0x1abc04082370772)) (q (w 0x1f0e11b832507e6 0x1a942f783d50c51 0x184e05d86128c53 0x20431484710f85) (w 0x20611b831f064a 0x8dc19583251189 0x16cc2e840818102 0xa0c120840f072e)))))) (q (q (q (q (q (w 0x18a60c988d48ba3 0x1f0e08088d309e9 0x1a72110c57d0441 0x170c34e45d78bae) (w 0x171425183988b87 0x32c005481f89ea 0x32c2fc48d3819e 0x2041f749058252)) (q (w 0x242605d8336920f 0x17c427f844d0921 0xcd425785a10d66 0x242e20f82410b06) (w 0x243625783af0b99 0x188c1ce81fd0951 0x84434e88bb0b56 0x12bc227890d0cda))) (q (q (w 0x1ab414187d50d66 0x1a8448586ab08ee 0x8dc193834f0d5e 0x1d7a0fec2c305fa) (w 0x1f5435984af089e 0x7f423c847d0d5a 0x1abc04083f10586 0x8dc1b886a3069e)) (q (w 0xcdc0d1879083fb 0x168c0ee869b0952 0x1e3c3e288ff10e2 0x1242311c4af10d2) (w 0x1f5422684770ec6 0x188c2f586b309fe 0xc9c1a786af0eda 0x2041f882c3046e)))) (q (q (q (w 0x1a8c17e83830c9e 0x1ac40fe823706e2 0x78c30941fd920e 0x188e059812a8c27) (w 0x1fb23afc85f09a5 0x1e4612187638476 0x71247fc4ad0949 0x1acc2d683f7095e)) (q (w 0x11c417286ad0d56 0x1a8c17e83f108de 0x20411b890706e2 0x17920e2c1fd0d62) (w 0x117622e81fd8afa 0xcd422188a10b41 0xbf4141824107ee 0x16b6032812a8b43))) (q (q (w 0x374112819300f9 0x26c00540dd83ba 0x23a22f2c34711a2 0x1a92468c4af08ee) (w 0xdc42f741c5838a 0x20411b81c507de 0x7161d787c28103 0x17be11d80b70fd9)) (q (w 0xacc19b80570c45 0x16c42d785910fce 0x102a3e1c39d0c47 0x49a22cc45b08b2) (w 0x244607c890f8166 0x1e142484913866e 0x2041c089068f0b 0xbc41a34081846e))))) (q (q (q (q (w 0xebc080881e920f 0x24562aa8080903f 0x173435582410b05 0x1daa2c1c4af05fa) (w 0x11dc35585cd90be 0x1ac41cf86af095e 0x10940f182208ed7 0x18743ae84cf09a6)) (q (w 0x24343f484f105f2 0x1ab42418283089e 0x1a8c1bc864f0ed6 0x1a7c35486af0b06) (w 0x12bc1a786a1051e 0xefc336839f0d62 0x17f62fe83968443 0x1dae2d5861709e9))) (q (q (w 0x34c06681b702ed 0x3e408081270d3a 0xbf4351876b0736 0x1ab41fb82830bfa) (w 0x884238846f0d56 0x1a841cf83bf0cda 0x482110c6b1095e 0xe7407c812701d6)) (q (w 0x11dc35682830c46 0x242c1d786ab0cda 0x1a8c2b682fd0b06 0xa8c161834f0d62) (w 0x160e1f882e10d5e 0x14f22e6c4af0b99 0x1d7429f84d303c6 0x13c4471861d084a)))) (q (q (q (w 0xbe4141844f0fd2 0x1aac23b890d0d5a 0x1a7c35483af0b9a 0x1abc16184af051e) (w 0x23ec0ba453d85c2 0xfec22582110bae 0x24022e6c2a108ee 0x42c084830b0bae)) (q (w 0x173424180af020e 0xde4327853d0cda 0xccc15182e10b06 0x1a94350822107e2) (w 0x13a426086b1069e 0x88648a8081046a 0x1acc1de87eb07e1 0x88604082350442))) (q (q (w 0x7b4199c1550449 0x12bc30d44c19076 0x13ca2c1c39f0a7b 0x1fe446886ad089e) (w 0xfc417086af10d2 0x2042c184af069e 0xa0c3f145838d62 0xef415083f08b9b)) (q (w 0xef411a84c30102 0x8842c186b30102 0x85c3364221922a 0xf8c2ebc3a70b07) (w 0x1abc164878f0f66 0x110c0be84608c3b 0x187435046238892 0x1f8e2eb86a68ed7))))))) (q (q (q (q (q (q (w 0xcd41cb82ab07c5 0x1e3c3f388250f66 0x92a3f5c62710d2 0xb2415987510026) (w 0x217e1c884a48497 0x110c1fb84710d55 0x1882468c283089a 0x109c26746218592)) (q (w 0x189c3ae83f70942 0x15e42ea85e30c46 0xa0c2e682f90a7e 0x1ab2213c8690bba) (w 0xb1c162842708de 0x1aa43c787b307c6 0x188435785d58d3e 0x1a8435387e30d62))) (q (q (w 0xbf43f546238d66 0x188e31186a48fd7 0x161e00980030b0d 0xacc12583030072) (w 0x1734223839b0ea2 0x21a42ee88250506 0x2406164878f0b26 0x92c18180350b0d)) (q (w 0xe5c1cd87510566 0x3241a3424b8592 0x1294485c2f10b0f 0x9f42be85c707f2) (w 0x132c20f89010496 0x1a2434f86a90922 0x193c1b0835906ca 0x209431385fb06d2)))) (q (q (q (w 0x17ac3c7859310d2 0x8da125c2c90eda 0x4921e1c3c3078a 0xe6415a80f900ae) (w 0x161c1a582f10472 0x193c16483c58192 0x164c434882506d2 0x242c2e649018f1e)) (q (w 0xf161f083c49217 0x236c35682f10b99 0x2404357847108de 0x210c35285d70d42) (w 0xf141f343e18d62 0x1e3c41285930f66 0xf8431143c590d2 0x179a1f0c6b30d4e))) (q (q (w 0xd3c3b545e78a3a 0x2342311c6b30d4e 0x118c35688690bba 0x175624285d488c7) (w 0x1a9a2acc3250ab1 0x1a841a786b10baa 0x175635283e10c46 0x118c2acc5590985)) (q (w 0xf8431185d5073e 0xf8635986a50d42 0xe72231c8110739 0xb1421345d59226) (w 0x13c2162c3e3058e 0xe9429e4427889e 0xf6415483e08c47 0x92a1f0c6b10c46))))) (q (q (q (q (w 0xbc41a1424b869e 0xfe412884a50ed7 0x126420f84cb0d56 0x178c2e3874f02fe) (w 0x1a7c35485790afa 0x1daa265c34f04ba 0x1d441cb88118472 0xb24265827d11a3)) (q (w 0x1ac44218361069e 0x17ec2d985931216 0x1e3c1f086230c4e 0x92c1b4864f069e) (w 0x141c2f886211086 0x188c35985d70d62 0x27c185424b8d62 0xf861a5834306c3))) (q (q (w 0x1ab4265c46f0d5d 0x210c1b4864f1216 0x188e358824b069e 0x11bc35688530589) (w 0x21a43d987f90c46 0x1ac434f86a90f1e 0x160a125c24b0d5e 0x175c35942c58262)) (q (w 0xd2a125c24b074a 0xa4415845d78192 0x3c0014295852a 0x3e15a82b1006e) (w 0x188e09988670c65 0x129c25280950609 0x24060d08224812b 0x188c485c1f30c9d)))) (q (q (q (w 0x92c35246238262 0x35606a89028497 0x124424c829911cd 0xa64148844291cf) (w 0x15d62ba85e28523 0xf922edc51d0bb5 0x109a3cec4f50f3a 0x9541a54427895e)) (q (w 0x24360db820e9207 0x882489c0a103a9 0x245e12586a70552 0x245a48cc0e507e1) (w 0x245e12586a70a42 0x12bc48b839f0c35 0x127a48bc6b10d66 0x90419a491b889a))) (q (q (w 0x3d408f80f6923b 0x24641b883ee823f 0x8cc13583e0923f 0x8cc12883e09243) (w 0x248e49083f284a3 0x1484110492586ea 0xd4c12187ec8443 0x49c05983370676)) (q (w 0xe641cb80f901fa 0x189c43487e7104a 0x1ac434486a905fa 0x2494351435384ba) (w 0xf0433686a506a6 0xaa4110839f0fa6 0x88612586a7122e 0x3d407b80970161)))))) (q (q (q (q (q (w 0x92e0688902812f 0x18ca1a9c77507cd 0x21943278061026a 0x1a8c09387a50252) (w 0x240e02b82b48eeb 0x76a48bc0570251 0x90448149258372 0x193a481c7750252)) (q (w 0x138a493c4e503ee 0x8da494c1dd069e 0x8921b9c37b06e6 0xa7c3a9437b83ee) (w 0x10cc4604753864a 0x7e427244338466 0x193c473841d1257 0xfa418a835b06ae))) (q (q (w 0x13a434f86a907ce 0x12dc0d484a691cf 0x1aa42a3851d02de 0x12d427845478d12) (w 0x5ec2a385810762 0x9fc3c08445092e 0x18b4164844f050e 0xfdc34f86a90d5e)) (q (w 0x17ec3b686170bd6 0x1ab443485dd0c4e 0x1e060a8841a8a8f 0x8cc496c2731181) (w 0x146c2a2816e925f 0x189c2fd84a482df 0x904487833a8a8b 0xe6407c84770d56)))) (q (q (q (w 0xbf43c785a30b66 0x1a9c35986a5074a 0x1794431864e921f 0x3e41cc82f10b0e) (w 0x1abc16483e71206 0x16cc23b86ab08de 0x1db43c785b90b26 0x1acc35386a5074a)) (q (w 0x76a2f2c90f0d46 0x107420941b5836a 0x243e0fa84e49207 0x1f8e35287e30bc9) (w 0x3c498c2c90995 0xd44046827d0b02 0xe641cb833b06ae 0x1aa417e82410fd6))) (q (q (w 0x168c2c986890d3e 0x1fae352878f0b66 0x1d3c1b1836703f9 0x8dc0bf864f051e) (w 0x10e424c8491078a 0x13a434f86a9083a 0xb2431082210bd6 0x12fc48786a50eda)) (q (w 0x11bc357843b0442 0x1aac3f187eb0d46 0x231435385e508ee 0x8d404041fd8442) (w 0x2ec34d43c58466 0x71c0eb45e58c9e 0x12b426c84a90346 0xbf446281410166))))) (q (q (q (q (w 0x17920ebc41d0826 0x75c27281f103f2 0x168c30585fb0676 0x1aac120878f0c4e) (w 0x88435282fd08ee 0x1a8c491891483af 0x238a0ebc1fd03ae 0x18b4164844f0942)) (q (w 0xe942e682830d5e 0x15da0f8c6ad0d4a 0x91411e803908aa 0xfdc20784490886) (w 0x21240f8842d0d56 0xc0c2d9860b0bba 0x1e3c313886905f2 0x1a2434f86a90b9a))) (q (q (w 0xe9435682830442 0x8820f8c41d0d4a 0xc0c00141f98862 0x160434e846302da) (w 0x1aa41d183a11112 0x7f622486890d3e 0x1a8c0fe876b0b99 0x8e41208245047a)) (q (w 0x7e435583f7081e 0x16cc30585fb0bba 0xa0c3c7862710d2 0x1a9c35281d70d5a) (w 0x8e43c041f9883a 0x139423886af0ea2 0x129c0d785b688ab 0x1a7426f84e5095a)))) (q (q (q (w 0x115435583f71112 0x1e3c31385930bf6 0x75c356828307fa 0x7e411086a70d4a) (w 0x118e23886ae88ab 0x16cc17e86a311a2 0xa0c3c785cd0b26 0x1a9c35281d70d5a)) (q (w 0x83c34e44d988aa 0x12b425381a303fe 0x112407c815f09be 0x16cc2fd85dd0736) (w 0xfdc3c7862710d2 0x7e422a84d90d56 0x75c35682830442 0xe7c47241f98d4a))) (q (q (w 0x173425084f083ff 0x17ac30b849103fe 0x1a94141876d0c5a 0x1ab4357844f03f2) (w 0x230420e842d03ae 0x1acc0fc83c50442 0x9041f086a283ff 0x1074460442d8472)) (q (w 0x189c305842d081e 0x1ab40ff86ab07ee 0x7e41e2822103ae 0x11563e983ee83ff) (w 0x88421781f903fe 0x13661cf83ee885f 0x1a940fc82fd0b9a 0x237a278c1d70d5a))))))))) (q (q (q (q (q (q (q (q (w 0x1e043e982390ee2 0x164c27886a304a2 0x1ab414183fd0f1e 0x13940ff86a503ae) (w 0x94611081f9085e 0x5f4215857508c1 0x112413382970912 0x1774158840f0886)) (q (w 0x189c43485930c16 0x1aac1fb842d0f1e 0xf140ff84e904a2 0x75c356828303f2) (w 0x1a9411084c70d52 0x7e617c85f683af 0x75c1a7862108c5 0x49a0ffc6a5074a))) (q (q (w 0x11c430e425181f2 0x1acc0eb834f0d4a 0x15c47e41ff83fe 0x8ec05e87ec84cf) (w 0x7fe0ff86a6852f 0xd3c1d286210995 0x10ae35286a703ae 0x23b4216c2c507c9)) (q (w 0xdcc1bf84650c9e 0x1db42dc86a7069e 0x10ac35984d70d4a 0x2472217c22103ae) (w 0x7f4216446385fa 0x1acc2078245047a 0x1ab40f8828307ee 0x16e4353841d085e)))) (q (q (q (w 0x17ec30585b30eda 0x193c43485dd0c4e 0x168c23186a306fe 0xd3c0ff86ab0f1e) (w 0x7c60eb82210d4a 0x1acc49882c507d1 0x1db42dc86a70856 0x118c351837f0c9e)) (q (w 0x7fc355878f0b46 0x75c11086a5069e 0x18cc0d0849e858b 0x126c1f181350586) (w 0x16e435383a50a8e 0x1a8c1bf864f0eda 0xd3c3c785a308c6 0x11340f881d70442))) (q (q (w 0x21a42ee83f70886 0x1ab414181ff0d56 0x1a9a0f8c6a5058a 0x193c3b685b9085a) (w 0x168c23186a306fe 0xd3c0ff86ab0f1e 0x7c435981d70d4a 0x8f40fe41f18442)) (q (w 0x10ae1fb8283048a 0x1054163801103f9 0x7c421582b1056e 0xb14356828307ee) (w 0x16cc30585fb0bba 0x1e3c31388690b26 0x1a9435381ff0d56 0x7fe315846283e3))))) (q (q (q (q (w 0x1a8c0ff84770d55 0x75c1a781f106ee 0x1752162c2210d4a 0xa0c3c785a30b66) (w 0x1a8c17e82c50d5a 0x75c1a781f106ee 0x4a20ebc2210d4a 0x24441cc41f180d2)) (q (w 0x8862d185b3066e 0x218c03488650255 0xcbc09a87750c66 0x1a84215c7cb058b) (w 0x10ac327442d83ae 0x1a9c0eb86a106fe 0x8843c7442b869e 0x10ac351822185fa))) (q (q (w 0x1f5a215c6a5069e 0x11cc30c442f819a 0x1acc0eb86a108f2 0x12fe25f88c48997) (w 0x1a6a216c42d124d 0x7bc00184d78292 0xf9c24484430512 0x16a4216836d058a)) (q (w 0xbe418185810a7e 0xa3c25684e5094a 0x8dc462841d0842 0x8e4126840f082a) (w 0x1abc1fb84bf07c2 0x11f423986ad0d56 0x182c2fd85dd08f2 0x1db431388690b72)))) (q (q (q (w 0x1a84344869f0d52 0x132c19784c703ae 0xa2a126c6a70856 0x103a145c8090b12) (w 0x137c28a841d048e 0x129425584ad0122 0x6f425e42c587ee 0x20220dec4a50956)) (q (w 0x1ab43558281058a 0xe6401d847908fa 0x16cc30585fb072e 0x1e3c313835706a2) (w 0x1a2434f86a90442 0x1a8c17e81d70d42 0x93621586a7049a 0x1a92162c35b1211))) (q (q (w 0x12b4273424d849a 0xdb62e0849685f3 0x10ae0eb84790d41 0x10b611b84650985) (w 0x11960eb847d0d41 0x210c35182210d49 0x12fe3b383e48443 0x14fc00b85850491)) (q (w 0xb4416784b10822 0x1abc2e788e9083e 0x1aac0eb869f0d52 0xf8c23986270c16) (w 0x16e41fb81d70d42 0xcbc35886ab0eda 0x173c11c85d68997 0x193c1a786ab07ee)))))) (q (q (q (q (q (w 0x1a84265847306d2 0x1112265c6b103ae 0x4fc229849302f6 0xb3c25884b30afa) (w 0x1abc474841f05a2 0xfdc344869f0d52 0x21a42ee876d0bd6 0x132c110417b8d56)) (q (w 0x14fc2c242218d5a 0x10ac23282208997 0xf22110c24d0d4e 0x16cc1cd424d8466) (w 0x8d41c543c98f1e 0x12c094438b8462 0x13c61ac83e88097 0x1a920b6c16d0891))) (q (q (w 0x884359853f874a 0x5c20745478d4e 0x110c0fe84890822 0xfdc0bd81bd0722) (w 0x1e3c2d986ab09d2 0x182c43488710bba 0xb442be86010c4e 0xe8434f86a90d5e)) (q (w 0x5ee11086a70746 0xfa40bd842b0d59 0x1a9c2a3876d0b72 0x1a84352846508e6) (w 0x34c26b417b83ae 0xbc41c8834703fa 0x9a426f84ad094a 0x103c20a86b1083a)))) (q (q (q (w 0xd3c11086a70b9e 0x17743c785b307ee 0x189c305886910e2 0x1dac0de41fd8d56) (w 0x92400b8411083e 0x20242be85710c02 0x1abc0fe823904c2 0x151c274869f0d52)) (q (w 0x1a9c11083a10746 0xfdc1a781d70d46 0x189c305886910e2 0x1ab423e84730d56) (w 0x75c350817b0856 0x119c26141fd8d4a 0x10c44954261846a 0x16e42f588e684d3))) (q (q (w 0x10ec23986af0eda 0x1a9c2a381d70d42 0x21a443881bc8857 0x1aac21586ad07ee) (w 0xd5c2be860108ca 0xd3c1ed83591086 0x7f419782fd02f6 0x1aa435283a30742)) (q (w 0x13a411086a70d3e 0x170424c417b8a8e 0xcda0fec2d30eaa 0x41c092422185fa) (w 0x10ae17e833487b7 0x5ec2a386230b05 0x32c093417b8d4e 0x12bc17e861288cb))))) (q (q (q (q (w 0x135e3df820488cf 0x8fc25a80b70aed 0x10ac2528337002a 0xe24351864f05fa) (w 0x1a7c354834f06ee 0xe7c30c423f8d12 0xa24140823f07da 0x189c31685a30bf6)) (q (w 0xf143ef83f70f1e 0x1ab423e86ab02f6 0x75c350847308f2 0x18b211fc6a50d66) (w 0xfdc257842710be 0x17ec35284730d5e 0x1ac443487f90c4e 0x1ab423e86ab047e))) (q (q (w 0x1acc0eb86a108f2 0xa063e983f0847f 0xf143ef8427870a 0x5ec11f81d70d42) (w 0x10b63e9842c8a8f 0xf143ef8281047d 0x8fe0bd81d70d42 0x12ac34d81a303a5)) (q (w 0x1a8c32782fd03c6 0x77411f8375070e 0x107c20884d50282 0x182c2fd875d07ee) (w 0x11f431386ad0d56 0x1abc2a386b108f2 0x1a940bd81d70d42 0x75c3508473069e)))) (q (q (q (w 0x1a841e287df07e6 0x13820bdc17b03ae 0x137a0d1c1f509f2 0x8920ebc4ff0ea6) (w 0x243c28886b109b6 0x67c0d1849f03ae 0x1ac435786b3086a 0x1a9c28885130a1a)) (q (w 0x8fe1c088c68347 0x892140c42707e5 0xee41f7442782ae 0x13b42fe44db81ca) (w 0xbf42d083f709d6 0x1ac41a783770d46 0x1ab41f982830a12 0x1abc238846f0d56))) (q (q (w 0x1aca275c17b0a16 0x17f227cc4eb0502 0xfdc17e85d10992 0x1f4c1ba86a30506) (w 0x1aac35683f1073e 0x143c357847108de 0x13ac35984f90d62 0x1a94350817b0346)) (q (w 0x13260bd81a307e6 0x1ac4072849d047d 0x5ec28585090d5e 0x12762938204847f) (w 0x118c22585a502be 0xfee23b86ab07f6 0xfec35682830f85 0x85c34e866d0202))))))) (q (q (q (q (q (q (w 0xa6c35182fd0426 0x1ac441c83770542 0xd3c17286af0a1e 0x8fc35982c302f6) (w 0x1a9435083ef05cb 0xfee0bd81a30992 0x1f4c13984fb09bd 0xb9411f86b307f6)) (q (w 0x1a840bd81a30992 0x136c35743fb8d4a 0xb941fd86b10a1e 0x68c264823f0d66) (w 0x68e352817b0d42 0x1aba11fc0bb0afd 0x5ec28982e588e6 0x142c17243fb8346))) (q (q (w 0x132635981a302f6 0xe1441c87d30f9d 0xfec35381a309b7 0x143c17244eb8992) (w 0x68c0bd84eb0d62 0xb960d7881a82f7 0x68c264817b0f99 0x20e20bdc3fb0d4e)) (q (w 0xcac26241a385aa 0xc9c26243fb89c6 0x1d52264c4e1064f 0x6e21b6c2d306da) (w 0x13ae0e981d90196 0x1a7410d84f98d36 0x151e099866c89ff 0x12d4355842108b1)))) (q (q (q (w 0x126427a8477096e 0x113c2f887f90d5a 0xf941b685bf0b76 0xb4c33683b50266) (w 0x67427f86330422 0x1aa41128193029e 0x1abc28186890d3e 0xdb60bd834f0d66)) (q (w 0x15c61da81330f39 0x1a9a28bc5030a2d 0x13e21b6c1f506da 0x84434e821b029e) (w 0x15c40ce863289f3 0x140c25784f90cda 0x1a9c112834f02f6 0x7ac34d44f98d62))) (q (q (w 0x15c6108869d0436 0x15d628184af0ebd 0x5ec2b8866d076a 0x16f22bfc1dd069e) (w 0x15fc27c45839096 0x1a9c359836d0d62 0x12ec25c845886db 0x1fe4281885289f3)) (q (w 0x140c2c1457f8b76 0x109424c458382f6 0x1ac427c850305a2 0x13d427b84ad09c6) (w 0x16fc2dd85f10ff2 0x140c344869f0d52 0x138e29f82250326 0x13fc1f382110a8d))))) (q (q (q (q (w 0x53c0ce863305a6 0x138c0bd82250a06 0x138e357817b0a7e 0x138a27fc1010731) (w 0x138e35986a706da 0x160c1f281311215 0x15c433681f50d62 0x14fc0ee817b0a06)) (q (w 0x3c419180b08a7f 0x2c011801b068a 0x203c095810b021e 0x86c34e80c90f4a) (w 0xd6432781ed0d36 0x7d4358884306d2 0x1acc271817b0a7e 0x1162191c36d0d4e))) (q (q (w 0x5cc1074345884a 0xdb625786c882e7 0x11661df83bb046d 0x812271c3a70f79) (w 0xbf4414453f81f2 0x42c09445478856 0x9b4013825a8ae3 0x161618e88948b07)) (q (w 0xfc22c4c59b10b9 0x7cc112459b85be 0x1ae22d4c19d0b43 0xb4c164863500d2) (w 0x15ce08085728b6f 0x61a2dec1af094d 0x5a43c545bf8aa6 0x34400545c19162)))) (q (q (q (w 0x21bc08787950b9f 0x174636a812b0252 0x13ca2eac09d0015 0x120443045d788ae) (w 0x17de23e88608bcb 0x1ec22fec1af0391 0x34c09581271166 0xafc1a646018f2a)) (q (w 0x219409382bf8146 0x1e54430806d0f62 0x204c17286d28c27 0x4a405980d101f2) (w 0x1af40a286130256 0x1a942fb88a70c02 0x1742309c7950bca 0x3e430983cd05ca))) (q (q (w 0x34406687db0252 0x51443082a90f2a 0x179430983cd0d4e 0x17960b487288ba3) (w 0x4ac09382bf0f61 0x1e5443085d1057f 0x174405982be8ba3 0x180435f879510c2)) (q (w 0x184c1e685f7114e 0x17462f286d4857f 0x8022f2c8970405 0x7522fbc1871106) (w 0x180649281510372 0x18da309c14710d5 0x6bc2544619832a 0x89c26582488c3b)))))) (q (q (q (q (q (w 0x132e2a981848493 0x188e11683ff10d5 0x1312315c05d0311 0x8c456462d89f6) (w 0x17da355c34d068e 0x2406b45f78a0a 0x33c2ea46ad800a 0x1c9a3a7c1d903a6)) (q (w 0xeec3ef4755828a 0x1d9e1f783f30ebf 0x1846065861103a9 0xafc26dc4db0f99) (w 0xce01982be8ed7 0x96a3b8c1a307e1 0x1b4025477584da 0x1e2e08481288f03))) (q (q (w 0x13e027805110d5 0x3f607e80a7022d 0xad23cac3f7094d 0xb3424c479d8482) (w 0x1d563aa86be8f4b 0xf923d8c10b024d 0xb2415947bd876a 0x1d9628987648f7f)) (q (w 0x4aa3e1c8a50a81 0x1f6e06287cf80de 0x1f8e369821b0d79 0xaca3f5c21f11d5) (w 0x14141cd88298b32 0x21261d386bc9087 0xaca0b8c1710015 0xb3414188b10b16)))) (q (q (q (w 0x4aa2c5c5050a06 0x31c093484b8042 0x12fe25f84d290bf 0x218620d847707f9) (w 0x5440c84863883a 0xb4c380486f82a6 0xe9c34348838596 0x204c36a4889874a)) (q (w 0x35606a86aa912b 0x225e33681310c9d 0x2c050815103b5 0xda432540a181a6) (w 0xda432d41518d0a 0x23e405041db8e42 0x2940dc40a181a6 0x1da61698768814b))) (q (q (w 0x28606980a1024d 0x24923b4c1350ed1 0x212c06980a1000e 0x1eb2050c0a101a6) (w 0xe9c33847ad80de 0x124437484b8daa 0x4a406680d10016 0x87434d88a58256)) (q (w 0x22ba453c21b0142 0x33409380a308fe 0x229c03787af00e6 0x86c050821d0d36) (w 0x229e14182b08f5f 0x1e641a180cd0a45 0x15541f982ed04d6 0x11d403b88ad87de))))) (q (q (q (q (w 0x1ebc35a87eb0902 0x1240bc40778142 0x130a459c12910de 0x113422786e10fa6) (w 0x135430685f10922 0x1dc1a7837506e2 0x11ec36d81dd0a06 0x1b7c23f86d9083e)) (q (w 0x120436782cd03ea 0x1ad43f584750dba 0x1b5203bc7af0142 0x1b6436e80770ed2) (w 0x774282847f08ea 0x7d436f81f30ca6 0x2843d786b50fd6 0x18dc03388a480ef))) (q (q (w 0x1ebc35a87eb00ee 0x43c00540778142 0x1da608688a88143 0x4aa3d7c06f0259) (w 0x19400545cf8b9e 0xa9c06a48a580c2 0x43c00580710046 0xa9e3b4853681ab)) (q (w 0x14de352821f0d79 0x22a6353821f0d7d 0x222433c83b50e45 0x231e25786489183) (w 0x15d2153c2a700ed 0x1b243658575875e 0x15d435848d18cde 0x87c2bac66d0d66)))) (q (q (q (w 0x15541e548d191a2 0x11448648df87de 0x43c09380d30252 0x1dc3b482a70016) (w 0x14142818466854f 0x1414477446786be 0x1b1c10f86ae91c7 0x1aec10f86a291cb)) (q (w 0xebc17e88e291cf 0xebc1a788e291d3 0x3e4085866d11be 0x22a428183c50d66) (w 0xebc07c88e306b6 0x1ace085866d0d66 0x1b0a2cfc59f0441 0x77446848e387ee))) (q (q (w 0x1b241af82130422 0x239c0f9865103ea 0x1aca468c537054e 0xd7c2ba46b385fa) (w 0x7d410882130d62 0x193c15388e703ba 0x1a940f988d1043e 0x1d22bac8d1043e)) (q (w 0x5dc112819d08f2 0x4a409385d50aea 0x49c00f812882ef 0x114004890c8d4b) (w 0x5de35281770252 0x1ae4360868b03f1 0x172e2e586c88d4b 0x125c27a84ad09f2)))))))) (q (q (q (q (q (q (q (w 0x16c42d585f10c2e 0x141428186a50732 0x64c360868b0d6e 0x18d41668843044a) (w 0x4ac02b86b911ca 0x8f423b86c28b63 0x12b421285ca847b 0x1fe42f584f50932)) (q (w 0x8f415a858d1046 0x162c16686c50b62 0x19bc31a86b9075e 0x8940c985050a06) (w 0x8f6095805711ca 0x17d415a82630931 0x1f429685311046 0xb3428285030056))) (q (q (w 0x1a2435481f88b17 0x13d418c87ec8b63 0x14ec30b80fd022e 0x16c41cc85b50b56) (w 0x3bc327812f0b16 0xf1416680b11086 0xc8c31986a1075e 0x87c35486890cda)) (q (w 0x4ac4488057047a 0x3429b85050a06 0x239411288070326 0x8f6097863481fb) (w 0x5dc29b86b30c9d 0xfbc19584e68633 0xd7c45486c911be 0x19ba2c5c34f06b6)))) (q (q (q (w 0x87c2c5880711d2 0x31406888e70632 0x3e40ab80fd0166 0x2c29b8155033a) (w 0x5dc085810f021a 0x84c2ba8225033e 0x239c18c821f0ca2 0x3f405980d1018a)) (q (w 0x8940aa819f033a 0x2c08580f90aea 0x5dc109810f021a 0x314017887681fb) (w 0x5de1068190805f 0x836142827d05fd 0x4ac012819702ed 0x5de07e806f0252))) (q (q (w 0x4a217fc15501dd 0x14de0058319821e 0x636086818d041d 0x4340c685d5024d) (w 0x5dc07e806b0016 0x636086812881fb 0x63407e81770a6d 0x8cc1e540fd81fa)) (q (w 0x230442241778462 0xf2e0bb8520831b 0xfba29bc1f50449 0x8da2bac39f069e) (w 0xf9a2c5c2e305ce 0x107c24945ab8592 0x1e3c2c982b28b63 0xe6a2dac3d50506))))) (q (q (q (q (w 0x1c12c45cb8506 0x1e1212cc30b07c2 0x11122fac50b089e 0x1ee40c4463382d2) (w 0x1cbc288874a8cdb 0x1df42834689905e 0x4041e446a587ee 0xd7c32943c9843a)) (q (w 0xd7c32846a98dbe 0x9cc48746b38d92 0x19c176477d87e6 0xcac462478580e6) (w 0x15541f7877d046e 0x201e21384e48efb 0x1afc1ad86bb00ee 0x86c0fd834f0efa))) (q (q (w 0x210e0cb8224905f 0x20bc35986bb00ee 0x8740fd869b0ca2 0x7bc27240778436) (w 0xd641af865c905f 0x199c1ad872c908b 0xda432c4845908a 0x7ac11248a98e12)) (q (w 0x1dc468c1971183 0x8cc11a82ec91bf 0x2114454871291cb 0x22a61418744908b) (w 0x23a632b835b0de9 0x2961a380a503a9 0x9be1a1826f11b5 0x23ae394835b0cc5)))) (q (q (q (w 0x1e62476c3210615 0x1ac41af86a301a6 0xfcc11b8273105e 0xf161a783c50aaa) (w 0x1a8c2e180d30149 0x1a9c1b4835b0d62 0x1dc46f864f078a 0x87428181fb069e)) (q (w 0x31c19980f480ef 0x2960f9834f0d36 0x29407ac1f31085 0x1de03b821b043a) (w 0x29611888210f6d 0xcdc19c82411079 0x1b1c16486b88667 0xfc41b887de878b))) (q (q (w 0x30c062800a8b87 0x161619e85848d63 0x148a316c32b0c59 0x142c45848df8146) (w 0x214e28488529163 0x882455c50b1155 0x3142d6422187a6 0x165e1ea859691df)) (q (w 0x118a47cc2711241 0xafc191446387aa 0x188e09e86228647 0xa2a2d5c5130b55) (w 0xf540ff428b8452 0x1dfe287877e83ff 0x18823e2c5090f89 0x10041a246218a26)))))) (q (q (q (q (q (w 0x13e620184f8868b 0x372309c1370c25 0xf3c16240dd81b6 0x10ae1e9842a858b) (w 0x16aa3dfc3d10f7d 0x1c01745ab87a2 0xf461e88620805f 0x151a2e6c3d50b99)) (q (w 0x142c2e0454787a6 0xb2c02e82b48b83 0x1f8a1e7c3cf0482 0xad42c787e70856) (w 0x11fc36146218a0a 0x1df2310c6210482 0xebc429477d86ee 0x2426153884291fb))) (q (q (w 0x1dc48486210d75 0x1a6c0fd87ab00ae 0x64203bc21b043a 0x1ab4012847b02f2) (w 0x8940f982a701ae 0x9609581290136 0x87434d8077032e 0x1a6a03bc21b03f6)) (q (w 0x5e610d821d032e 0x920c8c47b1165 0x7ec10e869b02f2 0x1ab408840258436) (w 0x188602b888a82f3 0x2152445c3f70821 0x11d43634855800a 0x1eac0338635059a)))) (q (q (q (w 0x87434d8077004a 0x1de46080258436 0x192210dc7b307c9 0x19d210ec7050596) (w 0xfca485c6310596 0x90420949159072 0x1c14120873e923b 0x7c0dc81d09243)) (q (w 0x41c2324923800e 0x107c2c48338924b 0x162628285030482 0x79e295856103cd) (w 0x14ae39f841f0e95 0x4aa2b0c06b0f15 0xe9c31e492780ce 0xc7c17683ec9257))) (q (q (w 0x13aa498c233046a 0x16c03e414b8296 0x176e2ed842880b7 0x7ac275c14f09d5) (w 0x96012807703f6 0x1de31f82cd0df1 0x1c52489c0cb1225 0xa0c2244933895e)) (q (w 0x20be264882e926b 0x22e2252c2fd0949 0x1acc35d4937877e 0x24e61fb88e08d67) (w 0x13a268c41f09a1 0x46408b80a70152 0x2a613d88bc814f 0x76208bc35f0441))))) (q (q (q (q (w 0x14f208cc021003e 0xc9c272453d8a12 0xc9e0fa843109c2 0x8941f78155023d) (w 0xd7c05d876e9277 0x3f4329476f83c6 0xddc1f9493d804a 0x1bf40a286b8927f)) (q (w 0x5ec012869c9283 0x129c44081849287 0x25161fb871a9103 0x251e37c82830e2d) (w 0x2526012821f0d69 0x1b124a5c19f0a6d 0x18ba4a6c6b502d2 0x17f24a7c1330262))) (q (q (w 0x1ee415945fd804a 0x132c2a047b9830e 0x1b240a2873c8997 0x254e04984aa92a3) (w 0x2556012850b0a0d 0x73a304c0250c11 0x255e012808d035a 0x18724acc431121d)) (q (w 0xa0c39c461d85fa 0x256e15a82b30482 0x1b144aec1450e71 0x18ca4afc1890f2e) (w 0x3f43674961889e 0x93c2944963804a 0x1812127c7df00e2 0xe6a294c50b059a)))) (q (q (q (w 0xec42be44d789ae 0x259e3e3812892cb 0x25a61d983b10b01 0x13ca4b2c3b312c9) (w 0x10942c0496b9266 0x25be0f0851c92db 0x124e24984cd09e5 0x16f2266c1071019)) (q (w 0xa0c38345bd9266 0x25ce033812892e3 0x111222fc29908bd 0xe941f349759142) (w 0x25e6084811492ef 0x1c1a24ec49d0a81 0xb7c1f9497b874a 0xfbc1dd858a92fb))) (q (q (w 0x1ea4c0c3f312ff 0x30c1ed404f809e 0xed4165835287b7 0x10fc1cd49838cee) (w 0xb4c4bb498589ee 0xcc30449778a16 0x26261d78706930f 0x262e30489111195)) (q (w 0xcc23a87110a16 0x940d7822503ba 0x26360cb86d10d76 0xfba4c7c2d51041) (w 0x943b649919042 0x26561d384fe9327 0x1b42189c3130979 0x207225ec6bb035e))))))) (q (q (q (q (q (w 0x265e2f6881d804a 0xfbc1f883830b15 0x266e23a87109333 0x1aec4cec1af0c11) (w 0x15ac1d3821a933f 0x211409889970e0e 0x85c33b85a10cb2 0x1c2428882bf0da2)) (q (w 0x263438a81970e26 0x1e140c8421b8d76 0xfc42d084750ada 0x65c10d82250a42) (w 0x143c019899e8323 0x17b438984750e22 0x1c5410d83c10da2 0xd4a0c8c191131a))) (q (q (w 0x14da10dc025074e 0x6460c8898d832e 0x13ec0fa843909cd 0x1c4221cc7d3070a) (w 0x255c30444e788e2 0x942a0855f035a 0x255e2378710835b 0x2342e481670005)) (q (w 0x20741fc82010286 0x16f40d785fd110a 0x23601286910dca 0x38a2e4c02510fd) (w 0x21fe0b081670286 0x1c2415f897b0a79 0x1c543688713004a 0x1c3445584e692f7)))) (q (q (q (w 0x940b487c289cf 0x62431081ce8f87 0x18840a1886a8c43 0x1fe42af84f5096e) (w 0x255443485410fb2 0x8040b0894b0e22 0x40c29b81930fde 0x1b9438383a5020a)) (q (w 0x143401286910e16 0xafc38480f9035e 0x1c2428682bf0c12 0x1aec368897b035e) (w 0x12de38a81910d46 0x2cc0c486290399 0x1886094812700ae 0x6220e5c1dd0395))) (q (q (w 0x942f247ef80ae 0x89405987dc8bcb 0x61402b81930256 0x1f0429f49558316) (w 0x255402b85570252 0x14fe0b480250316 0xeec1df87df1229 0x18ec0ca88b0922b)) (q (w 0xb0c17082e30e22 0xe7c1f783f11072 0x1de42f8861709ce 0x20e2273c6a30ad2) (w 0x25561f883f3077e 0x18242af80f90c41 0x5144bdc0250a82 0x24440e749978066))))) (q (q (q (q (w 0x15343e087bb103a 0x5144cb899f8a96 0x268635d81af004a 0x1c5428481af12f5) (w 0xc442bd830492f7 0x214c2e383950126 0x21c43fc83f90952 0x1884059855710b6)) (q (w 0x1fba182c0f9024e 0x2cc112812b0326 0xc142f2881b03ba 0x1c54012897b0a7e) (w 0x188a182c933035e 0x59c0b081e10126 0x80404685bd0952 0x18243e088710abe))) (q (q (w 0x943e188690a82 0x24cc38a8509035e 0x72c112408d8286 0x17dc2b381930f76) (w 0x1c1a0e5c0250402 0xfe443943958206 0x146428d85c703c2 0x59c0b083950a2a)) (q (w 0x49c02b80b30396 0x1c2c37280f90252 0x1c1a0e5c1af0d22 0x185c2548853071e) (w 0x20742b387790bf6 0x22620e5c1af0396 0xd3c07284d30706 0x113c1f783f10e22)))) (q (q (w 0x185c42984f3073e 0x8042b387790eba 0x14240d7802502d2 0x944cf8304871f) (w 0x72c0464305835e 0x26841c783050286 0x24cc38a85090d76 0x944cf408d8e26)) (q (w 0x252c38841cb835e 0x5140e589970a16 0x23435d81af0e2a 0x64425b86d10d46) (w 0x4a428f81108397 0x60b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(7,67963555842068352477073370509482319890),(12,130868802688602808906743815),(18,516155),(23,101165539991687),(25,95),(37,13624262795),(39,24846642980786600741089404717030222049638011224070),(45,673463562802440916150167601159),(59,8265069165717538734161),(64,8301953677456122576942),(67,114358941221003),(70,623996741502646469108875878447),(74,111838108835818465202454612),(75,7969948304129068834952),(80,102814740267142),(82,132506252288153),(83,386577386038278507840994389793925914304518),(84,129758144053323),(85,3122240455364105195389349438561857214248787978),(87,8117522241875204046988),(106,64986662710813839540240527),(110,82209907469565501607387150),(113,2028404386284037923462672724082694),(114,132506252378321),(122,1433753),(126,12550848575),(138,10335953035),(139,12618117932005862875158),(140,101167351849095),(142,14832328853),(143,995414277253963912),(159,1819509228529090594),(165,127006076764343),(168,9150287705671201398812),(182,13355924648406880313355),(183,247605539200129040543652265994),(184,842269349062525062),(185,1058448728715903115),(187,138553297805468),(188,529894558580072327507948527762),(189,95663820357678),(198,138553498763357),(200,963872587053916246),(209,1121520016837714127),(210,116008879734918),(214,4722789853673902358547),(218,842273746773524627),(222,112443752373287389384835154),(226,316950433268988321034756644893),(229,9298122885736667340886),(235,9335174031760506552529),(237,1116976276981891161),(243,30225248662413102389936152),(248,13892796561),(252,247615513981987629636415406086),(254,2596428235151942711924780267995153),(255,38689426666823268199686206),(259,38689094494809606832078874),(262,2028466291749516073564784185065478),(269,316941969976580762539573641245),(270,9298086833846011830353),(272,1540281106246066198),(279,14794739153262386675778),(286,6715263390865646919705),(287,227808473500905415388657041433),(292,247614002861602096447494873094),(293,127008090284167),(294,1008927826257715356),(295,8301989710103244259463),(296,1228827),(300,69521204589671502350762184),(304,1139547061341618381),(307,1812127759),(308,136904701575321),(311,8597218685024632193230),(320,139104932864208),(325,262473514573395310948597170186),(328,1630361895557636173),(330,12322848430735546228806),(331,136128068501605072126751663333406916403206),(339,14429921343),(351,1835103),(354,12618009843415447429145),(365,116562259992721),(370,265742617134972950),(380,1121523865061097589),(383,828759648484114580),(386,102265051529354),(388,119311374639250),(393,13724936103172250427444),(396,12550520971),(397,124523639479311455545344020),(401,1135039062526509102),(403,16913473767),(409,103371643502711450154688534),(418,2535600816102142132265419658395682),(425,38689205319407381120532512),(432,14228807831),(438,1116992771535577142),(441,136903762043084),(445,16711549081),(453,1117015867454570701),(481,139103053611165),(482,8855364996965891448886),(484,316941063208429071974319644701),(485,138553566240924),(487,100949106403997718168330257),(488,4169401060405654708286),(493,86321931640974),(496,118761685942470),(508,194620672491619),(509,1135044010127851704),(517,247613398103517356856889933858),(524,118210788769938),(531,1908920),(532,1621361843598311496),(533,1540281106246066246),(534,9335169523212338495688),(535,14429692051),(537,1135044011470029001),(540,139104932864221),(542,10403078286),(554,139103322177736),(556,123709890822301),(558,2271899778577775247328590166507564),(559,2515288693821595332952751874785324),(560,13429788193594314162220),(561,12618036867212637823055),(562,12282183827),(563,37783396384898398495891481),(565,138554371817693),(585,7708226811946787259666526789640240),(589,4612122917624927993888),(590,4722789855323438268442),(594,1666395640378908759),(603,9298167937126372917334),(606,963872587053187123),(607,2596448045819348736855267885908000),(608,15100993689),(609,1139547061006074068),(612,1135044010866057400),(613,38689094494803559316799526),(614,10537345171),(616,113643749955257346237980728),(619,232760536037143350028437635098),(620,15101263965),(621,139104932864207),(625,316941969865886788396133883930),(627,6389575587299813646401784504959062),(629,102266930913457),(632,871548477747684348347026112544),(636,309521584144435491191459954722),(639,104575551798932480008347677),(643,233105055793214),(650,14351864145614343323654),(651,37783212016548399215534128),(652,14942159955973048975366),(653,1747451634491162658),(654,1842027226665943074),(655,1204366),(656,15101296841),(657,14832787602),(658,968356393055805575),(659,3547451),(660,309519165923775795572653817873),(661,9298276032309361516649),(663,3481873),(664,3514641),(667,2039984),(668,3514653),(669,3547421),(670,563016480183779390),(672,237503102304318),(673,229255959691314),(674,4722888954308798857278),(675,3394610785512998879258),(676,1761415),(679,166584602312766),(681,3547439),(682,15101264077),(684,1139547061006074073),(687,3547447),(688,11745337483),(689,11179006162634902126614),(690,32341053336695239856046094),(694,1117016417008984216),(695,3187043),(696,12550643854),(697,11585037213481465929757),(698,15100256345),(699,2028448957264014187361744988487686),(700,14647165200672710262850),(702,14942313105852063088706),(703,1589839396059447359),(704,15052993570294320398402),(705,1035947225669755031),(706,14564352151),(707,118761685926041),(708,2454451367623817491130021256298518),(709,123709286916241),(712,3481935),(713,3514703),(714,3187027),(715,100949254004974105169363023),(716,2842959),(717,123709823770769),(719,2596388618048186549767877198872598),(720,1441945),(721,3514711),(724,1253521),(725,12987016787981905813536),(726,10067517575),(728,111225898316026438285582384),(729,3514715),(730,38689574240771459292577806),(731,6715258919705907961910),(735,15975159617400802197518),(736,2535581007247054731934273276076046),(737,1013430877001801935),(738,11584965139944509423645),(740,172627285434410),(741,104576031423286146071388186),(742,38689574245281106435366974),(743,118207299043466),(744,8634085135073625366571),(746,98416425255046),(747,14020102025498824892461),(749,297137347494842340577020051490),(750,3416427),(751,118761685434515),(754,2176968032516785356826),(755,1643868843061641250),(756,1711489363026616436),(758,963856087936098331),(759,136128068501605072126751663321861440331782),(760,3481969),(761,8633918497494601515146),(762,37783101309060161110409278),(764,13892731023),(765,3449203),(766,1396148323836420134),(768,102266863534226),(770,316950433158366405036788400176),(772,576512433309761562),(773,3449191),(775,14362984543),(776,12349530259),(777,2089335797133173826439968242941962),(778,221199),(780,6862837375892594237487),(781,4722929496601049923646),(782,13651113082135461191735),(783,14429569159),(785,3652689537965578338310),(786,38690238436163497690366014),(787,230906032537662),(788,466993),(789,91276814245717717129936913),(790,2007261),(793,13355929156955920621615),(822,12359597778953730048014),(836,138555109933185),(841,119311374598343),(850,38689574294822350798438438),(852,9150422813659485626426),(853,8486470663288824971407),(854,963870386017198219),(856,10268893322),(857,9150548930945954291766),(934,8264925050529462878257),(935,101167352037514),(936,12322934001327489499206),(937,14832836817),(938,8486511180284925698087),(939,2941231),(940,9150621011627119288416),(941,9150666047626010296409),(943,1013431426220679325),(944,9335151511563212128460),(945,16617195862012337906097615151594356742),(946,13577312604388730871887),(947,123709555335325),(948,14429937811),(949,139104932716639),(950,227057741840446),(951,316949223900415307494430392345),(952,1121520017039106255),(953,38690090862203211029659704),(954,1035947225669755014),(955,38689205319405182097276960),(957,3481959),(958,16711950551),(959,36574286196931022201487422),(960,13893197963),(961,123709823754385),(962,8855378519866314449039),(963,38689795660254835611516976),(964,91277699689437103546294314),(965,10537255051),(966,1080949679992873053),(967,235304079048766),(968,2028466291749552967052931537059858),(969,106389641527148872540037137),(970,1666395640982986802),(971,91277847263391892245962766),(972,118211527385238),(973,123709018415257),(974,100949106390486919353589774),(975,132506252411087),(976,14429667481),(977,14429659278),(978,111225898279992691517685777),(979,84672663699510),(980,13892968602),(981,819733752497750062),(982,11745247375),(983,96217603424391),(984,12550643862),(985,3514721),(986,1974456),(987,132506252411081),(988,1906744597028558015456429025345550),(989,3449143),(990,871548477895258300936769241117),(991,12322934001327489499150),(992,3416379),(993,4722848419710780194863),(994,4612231005665252327480),(995,86322065850502),(996,10537361542),(997,38689205319407381657403424),(998,139103322177743),(999,11745280135),(1000,139103322103961),(1001,139103322218696),(1002,76473413581743949532987592),(1003,10537320595),(1004,3481903),(1005,11745304711),(1006,11437814525719537303574),(1007,123709286916303),(1008,38689094629935189986885658),(1009,102266795933759),(1010,12654745688531666354198),(1011,3449175),(1012,316950432973840415854866948125),(1013,102266258841655),(1014,2028466290842674116885172300431366),(1016,38689094494803559316766734),(1017,100615582810248),(1018,1121520016703504534),(1019,2810191),(1020,3416445),(1021,1409681662438375458),(1022,117659623145518),(1023,13892796555),(1024,13893066891),(1025,8301854572422441320502),(1026,6899902018972895789110),(1027,16711876792),(1028,14315123807345938333762),(1029,11745312907),(1030,10336018579),(1031,12550611091),(1032,118761684885575),(1033,12550627462),(1034,102816082477195),(1035,13356005721448725102666),(1036,2580791),(1037,2176963526167573512214),(1038,172627285434394),(1039,63145348290971402350453408706802966557),(1040,123709622419609),(1041,3383631),(1042,3416411),(1043,2842967),(1044,12802463769505168965646),(1045,9298172437973059895374),(1046,1139543211977187537),(1047,1135044010865787063),(1048,136355549806721),(1049,1117015865105063990),(1050,2941271),(1051,136903694680241),(1052,136904298930380),(1053,123707340300424),(1054,126450683011155),(1055,1053965465020031072),(1056,1117019166458519654),(1057,1507503),(1058,1117015867252736089),(1059,138554573168849),(1060,819708464736944157),(1061,8264979100320718872634),(1062,13892763793),(1063,120956816359563),(1064,3039547),(1066,102265051635847),(1067,1035927975893524519),(1068,123709488234700),(1070,15200693644016407478328),(1071,12282183833),(1072,127558852591782),(1073,127006881923177),(1074,14429642890),(1075,1507473),(1076,228707009282110),(1077,247607957051759257103510880262),(1078,264949393987766175309473398790),(1079,101716571013262),(1080,3416435),(1082,91277847263391892178780174),(1083,6789104464789691842696),(1084,10335936647),(1085,1666400589724663858),(1086,13651153631024446398519),(1087,2028404386284037923464322595741730),(1088,287231710084410253704163573798),(1089,1080977166776803345),(1090,11437260581316170539030),(1091,9150422825756194070571),(1092,1134992874514653275),(1093,1612347497450889254),(1094,13208332681418425950255),(1095,3121467),(1096,13892763783),(1097,1711498159119638644),(1098,1008891537675518010),(1099,6420169582762187407393),(1101,1666385743700254775),(1102,11476877451),(1103,1400971),(1104,3481963),(1105,13355929156954310008879),(1106,9799082127),(1107,100949253964441708053258310),(1108,9298212923638247186507),(1109,1711436585461702748),(1110,8855450584058429030544),(1111,8486470663288824971398),(1112,13577366650333239574576),(1113,1053944579802652814),(1114,123709555384531),(1115,128656552321179),(1116,123709622509772),(1117,1855553423610380396),(1118,129758144315562),(1119,121510196510920),(1120,1499312),(1121,136903694680169),(1122,16712106200),(1123,1134986279055695888),(1124,1914089222441615402),(1125,38689094494807957900247062),(1126,1499283),(1127,1507377),(1128,1499311),(1129,12282159242),(1130,1441849),(1131,1908912),(1132,15975159621249294188566),(1133,8486475169637500305608),(1134,136905574064343),(1135,14832787611),(1136,13208413754460270772294),(1137,1035927977034801206),(1138,1080981022584717456),(1139,963870387493060671),(1140,7896134288640320413774),(1141,8634085116382599127127),(1142,16443400338),(1143,10268844167),(1144,15101239504),(1145,123708816728209),(1146,100949475365906288218857546),(1147,1040450275608510671),(1148,14430118089),(1149,1228939),(1150,1711436585998442525),(1151,203426093613138),(1152,16174743697),(1153,1612416766616059942),(1154,113811735658647),(1155,118761685434451),(1156,14429839423),(1157,7600761199081552486428),(1158,842273197286178962),(1159,16712007896),(1160,221207),(1161,101167351947411),(1162,1121520017106133149),(1163,1261583),(1164,132506252443860),(1165,1085495067505197165),(1166,13208337187767973437478),(1167,132506252443863),(1168,9298194954321929101383),(1169,6863017558367844556935),(1170,12282208403),(1171,11745280145),(1172,136905572950073),(1173,648571678896660496),(1174,9298280528218313859273),(1175,1135044009792250057),(1176,72543851184605551442641040),(1177,1135024761962668118),(1178,13355924648408021327914),(1179,1013431426757615773),(1180,13208413754460539248710),(1181,123709555146905),(1182,100065759191064),(1183,136904298914000),(1184,8486430115490425069607),(1185,102266259095598),(1186,126451018653786),(1187,1008919573410086987),(1188,102266795712559),(1189,2040049),(1190,8633913996085943459883),(1191,684626314707345437),(1192,9150620988537844391975),(1193,1666385741552508947),(1194,136904298856605),(1195,129206978478166),(1196,16711999704),(1197,6774904233074746505169469876854798),(1198,8634112112688173015079),(1199,6125867125761139547940346212507662),(1200,109412398870107956040917039),(1201,113261912113215),(1202,122408351372412926619615298),(1203,86321461837958),(1204,123315045737123898500644930),(1205,940910600079307723588930207830),(1206,1010195646232350740450671951938),(1207,123617129618052973334986786),(1208,963829149901381707),(1209,11745312913),(1210,1914089222441812010),(1211,871547570758171732196060299281),(1212,10537279627),(1214,123709555335313),(1215,1013428677441200273),(1216,123709554925713),(1217,291307628626699074181324948426859707891729),(1218,63145347830456800377844449370605707290),(1219,70372704010266),(1220,963839045975851037),(1221,38689094494809607234838578),(1222,2039983),(1223,1013429227197423769),(1224,123709823746201),(1225,227057741840443),(1226,104575662488404121520398365),(1228,123709823328401),(1229,117659489140822),(1230,576512433309802522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521673,get4 s2521673 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521673 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72c38684770e1d 0x5a42738200871f 0x6bc38a8025071e 0x12dc04681cb0d76) (w 0x23636881910d46 0xfe425383130955 0x146c28e856f0c06 0x78c2d086588397)) (q (w 0x107c4ab4313839a 0xc4a1c7c0150826 0x6140c5819304ce 0xc4e0128169040a) (w 0x5840f0838f10d5 0x8040e481cf02ce 0x94348870b0dca 0xc4c38781af028a))) (q (q (w 0x1f042a9855f0c16 0x21a42a08627035a 0x16820d6c025028a 0x99c32c81890326) (w 0x6bc2fe81cf03c6 0x12cc2534267804a 0xc4e2e3813f07f2 0x146407d82170ced)) (q (w 0x58413381430626 0x20743e1820102ce 0x21c42a9855f035e 0x6b443485410f82) (w 0x94348870b0dca 0x64435186bb0da2 0x1c4c28882bf011a 0x64c0c440fb8e12)))) (q (q (q (w 0x99e10b85ec835b 0x9443487c1103a 0x252c38885130d76 0x23407d82bf0da2) (w 0xba41f840fb8e12 0xe3e0198540857f 0x1aec01980251315 0x1aec13385e4872b)) (q (w 0x12ce238870c84cf 0x1a8c35d8267028a 0x1c4c1ca850f0e22 0x67c2878710872b) (w 0x8942f6860f0c12 0x78c32c87d1042e 0x1c4c25e839503ba 0x2340c886bb0da2))) (q (q (w 0x5140e5439581f6 0xe2421c83ee8397 0x18243b5860e896f 0x1aec0d782170bda) (w 0xacc1c88706897b 0x17409780a70952 0x12b42c885390bf6 0x15ac2b386f50c76)) (q (w 0x68c0ce84e10ad2 0x7d429b8431103a 0x10e433b85ed07de 0x1a4438586e5042e) (w 0x196414082c3035e 0x12f428086bb096e 0x99c0a281430e1a 0x72a133c6bb035e))))) (q (q (q (q (w 0x1ec0c4879700a2 0x17ec37a812f00ba 0x68c31d852f0fb2 0xfbc0ce85690ace) (w 0x19dc2f68439103a 0x77c11282170326 0x12dc32c826703ba 0x131c0d782810586)) (q (w 0x94348870b072a 0x64435186bb0da2 0x14607d808d09d2 0x12aa03dc1690401) (w 0x179c230408d87ee 0x64620f878681f7 0x25fa0e5c2831145 0x99e47989551072))) (q (q (w 0xfc4171883907dd 0x10c617387d2872b 0x14221cc2e70f35 0x1af225ec86703d6) (w 0xe9439044d38936 0xb2c38144e78e96 0x14061f283e706b2 0x191a28dc2411119)) (q (w 0x140628083e506b2 0x1476342890b09e1 0xed43a5821d09e1 0x1912278c5010a3a) (w 0x140644186390592 0x1caa28ec3590e41 0xb2c37b452f8a16 0xf941f483a50a73)))) (q (q (q (w 0x15061d2861a8a7f 0x1fc22abc7e70441 0xb243bb456f828a 0x19241d2863c8af7) (w 0x179e0ee84e48b7b 0x17b60a2866d0f39 0x17de40e88510c39 0x133a301c1010c79)) (q (w 0x190a304c4050802 0x221c3a1460f8506 0x153e2a7818a8c37 0xe62310c3450931) (w 0x24720fcc39b03f2 0xcb40784639828a 0x90420a466d864a 0x6bc17e84aa8ebb))) (q (q (w 0x1ccc378840a8ed7 0xe9438e440b8d32 0x41428c47798e8a 0x1fec0f441038206) (w 0x7a617a8576820b 0x8923c3c1451115 0x260c38a41ad835a 0x252c3a147978c76)) (q (w 0x1c823f7c7410f37 0x1b7c3a186850ae6 0x144c28687488ae7 0x1b740b487408fe3) (w 0x1e5e3cb86f48ff7 0x250a30cc6190db9 0x892429c0fd1292 0x55c41744eb89d6)))))) (q (q (q (q (q (w 0x195c1b4870290b7 0x21ce1b486de90d7 0xb2c32383690c5d 0x220e1f283e710d6) (w 0x221e32c81350c75 0x253c32581350c61 0x19a41b4874a9133 0x21ce43986529147)) (q (w 0xfa41f283a50439 0x220c1d288a2923b 0x19a41ad87149147 0x228e451891c9293) (w 0x216a48ec19d0a6d 0xb243ad485b83d6 0xf641f283e710d6 0x1ed60f587b48eb7))) (q (q (w 0x4d432d83a50cd1 0x4c4341486b8b7a 0x15fc391494f8cca 0x24cc27a457f8e42) (w 0x14fa499c7150e26 0x228c2de872303b6 0x1f143a441db9106 0x1b840b487448a7f)) (q (w 0x228e29f87469107 0x21724abc2530695 0x25ee20f885d8eda 0x125a4c1c84b0da5) (w 0x113c31246218c42 0x16e427887969317 0xed448544f18eda 0xd6c388421d843a)))) (q (q (q (w 0xb4c34147978cca 0x22ac38f490b8c62 0x23ae475870e932f 0x1b424cfc1090ffd) (w 0x19da4d0c65306b6 0x5d24d1c64b06b6 0x4640054175913e 0x2c0a6874e8233)) (q (w 0x12e030804a829b 0x2a3a7c0cf0b59 0x184408c489f92f2 0x49c09581198086) (w 0x4424d3c0c7134b 0x11c03a49a98086 0x26ae0f584ea808f 0x26b6323805d0e05))) (q (q (w 0x80a14ec29d116d 0x941024203804a 0x8060128200840b 0x1e722e2c0250b89) (w 0xf5445343d787ae 0x229e1e689948f3b 0x24ea45bc0211245 0x143c2d8492383e6)) (q (w 0x24ee1e689768b63 0x176a2b2c0250ac9 0xc7449845db8802 0x5be09c816e9263) (w 0x11722e0c0250b81 0x9426b445d8806 0x117e201845e89af 0x15ba43fc13b10fd))))) (q (q (q (q (w 0x100c07d456f843e 0x81e012820681f7 0x7f24afc02512bd 0xf4c4ad41fd8a26) (w 0x38e09d80e287a7 0x12722a0c50d0a81 0xf342cf449d804a 0x207e012881e8b3f)) (q (w 0x1f2a127c233049d 0x1424310495b8a1a 0x29e09780a68c43 0x2212282c50510a5) (w 0xf542e54853804a 0x1ee012807a8b97 0x1812138c271125d 0xf342a046058a16))) (q (q (w 0x93e002824e879b 0x7e22a0c21f0bd9 0x35409541f987aa 0x75206ac769024e) (w 0x6c43b41d58416 0x49c095810f0016 0xf5644c80c7101e 0x234a2f6c427105d)) (q (w 0x20be094812700c2 0x15fa43bc74f1026 0x1fe427889330b3e 0xf9446985bb00da) (w 0x49c05980c7108a 0x13c61ec818d0252 0x13c440980cf03a9 0x8441ea85ed1356)))) (q (q (q (w 0x7ac4d588771356 0x34c06a89aa83ab 0xb4c49540d583aa 0x1f2c3bb878d1216) (w 0xf5610980d483ab 0x7f2271c10109c5 0x1b7c31b8195083e 0x940a586dd0db2)) (q (w 0x85c1ea819d03aa 0x4420a5c0d5044a 0x4ac07980430132 0xd3c42280c7024e) (w 0x85c1ea83d90296 0x2640dc414b81aa 0x1fcc063812703a2 0x6740a781551132))) (q (q (w 0x3540a58225042e 0x4d432940c787aa 0x7ac063414b8c6e 0x7bc27540c78f6a) (w 0x2302063c3d5018e 0x233430041b9833a 0x75610981d181a6 0x31a0fec0d31349)) (q (w 0x1ca2063c0d503aa 0x11e439440d5889e 0x16c43d2844f0df2 0x1c9c267860d0be2) (w 0x14a20eac72d0eb2 0x18fc37c80770a2e 0x113c25781810e9a 0x75423b872908fa))))))) (q (q (q (q (q (q (w 0x12bc0c0874d0c7e 0x190a0eac72d0e5e 0xf560b487fb032a 0x75606381d50e55) (w 0x7520a6c6110299 0x7b44d341d5908a 0x249444f41d583aa 0x1c5c17e81c50cf6)) (q (w 0x7163a7882f112a 0x12bc0e287b503a9 0x31c39687090e5e 0x756036800a838b) (w 0x11c45e41ed8906 0x33c09481ed08f2 0x74c0ec82090416 0x15b423681810c22))) (q (q (w 0x7ac0e28225029e 0xfcc478838c808f 0x74c23e82ec83a7 0x15b402382110796) (w 0x7ac27581c50982 0x71635486d0808f 0x19c2023c1b9008d 0x1d20ecc6d3075e)) (q (w 0x1ed402341ed8086 0x21743e2852a808f 0x82e41083f28413 0xfbc1c6c3831231) (w 0x13c60f785ec88db 0x84c2754047808e 0x4ac0f6812689d7 0x7ac275804683db)))) (q (q (q (w 0x13ae16683d6808f 0x74a28bc2cd0b81 0x40438d452b8586 0x82429f457f8cfe) (w 0x1b441ac86d48413 0x16c611086d28a7f 0xc8e02388d10645 0x15b402383cb0101)) (q (w 0xc8a040c1970646 0x230410880810982 0x2040cb89428103 0x7f43da88c1008e) (w 0x7f63a6872a8103 0xc8e20880170491 0x1902208c9310615 0x16f2260c73b032a))) (q (q (w 0x7ac04045bb85a6 0x145e0ca85168103 0x2022dec34f120d 0x74402340818426) (w 0x7ac42180811286 0x20629f86de808f 0x172a0e8c3a70e41 0xb241eb453f8202)) (q (w 0x119608684648b83 0x12aa18cc06b0631 0x23209dc13b027a 0xfdc49a408d85fa) (w 0x7a618081e88bdb 0x1562292c0070a49 0x18061bb88b90542 0x145a306c8510955))))) (q (q (q (q (w 0x3442d6451780ba 0x184606489268b5b 0x2242368c35f0cad 0x154042474f818a) (w 0x1d6622c83ee810b 0x2372417c8b90f99 0x1c409648518656 0x344448407181a2)) (q (w 0x214c40c881c90ef 0x1db6019876c9033 0x221628785090e91 0x1d1438285cb0e45) (w 0x23464cb871c9183 0xd2e011801f0695 0x2376284850b0e8d 0x135e019810109ad))) (q (q (w 0xf1e1188233078d 0x153e01981450a9d 0x1d2a403c1f5100d 0x35439548f1910a) (w 0x72e22781ca81ab 0x241e37b82c90e3d 0xfca485c283102d 0x8c4126492b85ce)) (q (w 0x1c0c2878700849b 0x1d0c2878740925f 0x1c84287871e9263 0x1be42888702926b) (w 0x186c288872892ef 0xcc0fd894302d2 0x1cf4287873a932b 0x26961ba87d2932f)))) (q (q (q (w 0x23c246bc8d7093d 0x51431a48dd91ba 0x35439748f18c82 0xc7c19288da81ab) (w 0x1cec0a286c6934f 0x1fc4297872e935f 0x1f8601987e08a5f 0xe5a053c53b014d)) (q (w 0x14ee01982831052 0x96646d89a704b1 0x20a647e888f0b89 0xcd225fc033097d) (w 0xcc1f443358066 0xf9601983e487d3 0xe6a3c9c0330f25 0xcc1cc439b8066))) (q (q (w 0xe5e01983968733 0xf8a1f3c03307cd 0xcc19c43e38066 0xcee019833a8673) (w 0xe7219bc033066d 0xcc159439d8066 0xad601982b48567 0xada158c0330561)) (q (w 0xcc3e542b78066 0x1f1601987c48f97 0x1dca447c0331195 0xcc31347738066) (w 0x21a601988688c4f 0x141a3c7c0330f1d 0xcc00745078066 0x81e0198206801f)))))) (q (q (q (q (q (w 0x1fa240fc033103d 0xcc14a47e98066 0x232e0198992852b 0x1dda0bdc03302f5) (w 0xcc1e447778066 0x13fe01984fe8793 0x1a922fac0330be9 0xcc2a246a58066)) (q (w 0xd4e01983528a8b 0x1ee23bfc0330efd 0xcc31247b98066 0x23f601989428c4b) (w 0x14a229ec0330a79 0xcc4c245298066 0x1f0e01987c29287 0x86a302c0330c09))) (q (q (w 0xcc4ad421b8066 0x132e01984ca92b7 0x15022b7c0330add 0xcc24e45418066) (w 0x1d6e019875a893b 0x31a4c2c0331339 0xcc10440c78066 0x25ee019897a8413)) (q (w 0x262a451c0331145 0xcc199498b8066 0x1ef601987bc8667 0x21720edc03303b5) (w 0xcc023485d8066 0x15ee019857a808f 0x1e3a019c0330321 0x20941cd41918b66)))) (q (q (q (w 0x10d621a890e9327 0xce2487c3fb07dd 0x1f9419b499d8b46 0x11ac24f47e58a06) (w 0xf4c387415382a6 0xf5c38343d38506 0x51417249b18e36 0x149600f852485cb)) (q (w 0x1ee24d9c47f02f5 0x1f7a4dac28302d2 0x84c42d485190a2 0xf9c14c849690b7) (w 0xa6616785b90bd6 0x24e18880930aed 0xd643c787b307c5 0x11bc0a942cf8a22))) (q (q (w 0x127a188c19f044a 0x56c188857789fa 0x4740784311844a 0x43c0b940f187de) (w 0x5ce15088bc823b 0x81a45ec7f910d1 0x166415949b782d2 0xf5c3fb84628b33)) (q (w 0xb0423c829c88c7 0x26e617e87e0853b 0xe722abc5570b5d 0x6bc36e49bb85fa) (w 0x5140d78880937b 0x11d40bd48818a06 0x27063fb8116937f 0xfc20bec17d0409))))) (q (q (q (q (w 0x6bc3f249c3877a 0x271617e853a8fcb 0x5ea4e3c58b07e1 0xf041f749c988f6) (w 0x273617e833a9397 0x137a4e7c92b08a9 0x1edc22a426f84de 0xd601a851488ab)) (q (w 0x257c36c856f0d69 0x274e17e839893a3 0x17aa4eac1011309 0x1c124ebc4990eda) (w 0x168c19d49d98a16 0xf4e1e982b293b7 0x7e22a1c54310d1 0x164428341f986d6))) (q (q (w 0x4760db811c86d7 0x22f628588bd1155 0x1c4c23b80330e19 0x17c424c841d09be) (w 0xce38882c30a0e 0x8940fa853d0e25 0x22f438780330326 0x162c3e9832b0e2a)) (q (w 0x1c443a9839f05ce 0xba418882be8067 0x7cc32c81310e12 0x68411282110cee) (w 0xd3c3e242e7897a 0x154044803307de 0x7740dc80fd022a 0x1c44389850f02b2)))) (q (q (q (w 0x15b4109871505ce 0x19dc09887090a6e 0x8940f986590422 0x20a019c4bd033a) (w 0x43402a800b00ca 0x1c242b68033021e 0x56433b86590262 0x14dc112821103e6)) (q (w 0x141a019c4bd033a 0xf6c4b341b99192 0x221c31d81330cee 0x142173c0330e12) (w 0x2c021885f0422 0x4cc33b84cd05ce 0xcc38488870c76 0x14408d87f285cf))) (q (q (w 0x49c095810b0036 0x221c33b82e7018a 0xcc31d87090266 0x42c41d805085cf) (w 0x31409581270036 0x7cc017431185ce 0x21e42b843118622 0x7ac45b44bd8216)) (q (w 0x12f402888d30256 0xc4432c812f0cee 0xc46019863b000a 0x13941f588e5015d) (w 0xfc036804712aa 0x2c285878b0086 0x19dc10b89250e2a 0x18ec41d8659025e)))))))) (q (q (q (q (q (q (q (w 0x1c4418882e70066 0x8940ab81550f6a 0x47438742e783d6 0x4a403686f50a52) (w 0x64c0cf810f0e22 0x196440785a10016 0x84c33b8715025e 0xb9c02880fd0422)) (q (w 0xce18880330c76 0xb9e052845908d9 0xc4638383a50e29 0x141a25ec3a507c9) (w 0x1db445d45299142 0x16e23f9c44f0a16 0x219c31d483b8eda 0xebc053838e90bf))) (q (q (w 0x84c38a40a78a16 0x1d3c32c80a710f3 0x43c33b800b0e0e 0x15c428f86f501f2) (w 0x18ec02e80590252 0x1b94348870b10ce 0x239c02880570d46 0x19662858878814f)) (q (w 0x219c31d81950ade 0x1a8c35d8051014e 0x185c2748932814f 0xfc41cf83270eda) (w 0x1c3a348c8e709d2 0x18ec0ca860508f2 0x2a2372c2c305be 0xacc226870f02be)))) (q (q (q (w 0x17424b8605030e 0x17c41c78553032a 0x1bd442f85070b22 0x1c3434882c30dca) (w 0x196435188e7014e 0x29e028887900a2 0x16aa054c21300a1 0x24ec38345f1874a)) (q (w 0x1db42dc88670c76 0x1c2428980a90e2a 0x29e4738033014e 0x1f4a302c2d307cd) (w 0x14f221cc9990872 0x14dc33b87131312 0x239c02882230422 0x29e0548715014e))) (q (q (w 0x29a054c2c907d1 0xe9c1cd465988f6 0x1b9607e80508d23 0x29c0c087fd0a6d) (w 0x1db430b896a814f 0x113c05387130dca 0x1c3c10987150a16 0x266c053c0510cb2)) (q (w 0x1b960f187728cb3 0x1c241a982130621 0x1c44019805105d2 0x196416188e7014e) (w 0x1742b784b28623 0x1aec0c981a10c76 0x196435180a70e22 0x1e1c30586268967))))) (q (q (q (q (w 0x25c422147098e1e 0xfdc23986f5089a 0x2284238870d0e1e 0x29c388846f0a0e) (w 0x127a3fec65911ce 0x11cc37a87fd0966 0x11c43868709083a 0x1c4423786bb0d46)) (q (w 0x12ce32c88e7014e 0x18ec02e89710565 0x164c25982c30622 0x11cc38786f50f1e) (w 0x239c053871108de 0x1c4a188c6590d46 0xc4443c85091296 0x146053871100a2))) (q (q (w 0xe72053c2830371 0x1ae436282fd0506 0x3f435a41b98d7a 0xf5430c4311804a) (w 0x16021eac1890316 0x165a259c35106ae 0x88435e459786d6 0x14341da83528c77)) (q (w 0x19660808690876b 0x1a46120899d0f1d 0x189230fc06f0c3d 0xa740944625895e) (w 0xfcc2c186a387e2 0x1a8a2c1c47d0256 0xfcc0958583067e 0x16bc3f383388b07)))) (q (q (q (w 0x1c7c1bb839b0e22 0xd3c1cf87d311ba 0x16744c989348b5f 0xdd41c287110672) (w 0x3e415782ad0b5e 0x4ac09487010166 0xfcc1cf834f0b06 0xab6161805707e2)) (q (w 0x151c15585570735 0xe1438889350557 0x155e1a7839f06ea 0x1c7c1bb82ab0e21) (w 0x3e42ab87d311ba 0x4ac09487010166 0xd3c1cf82c30b06 0xf044aa88dc8557))) (q (q (w 0x269446e459d87e2 0x158c1ea45af86ee 0x5140f180bb0426 0x1cec00588cd0d8e) (w 0x11e4127806d0d5e 0x1d1c034848108fa 0x9042a3424f8cca 0x5322a3c7010e3e)) (q (w 0x1b1c2a3873b03d6 0x155c05980bb11f6 0xab4281824f0e02 0x16bc388834f073e) (w 0xe1c33282810556 0xb0c1f983f10fa6 0x7ae10986dc829b 0x1674341814d0202)))))) (q (q (q (q (q (w 0x13820a6c2c30e3e 0x7d429b81570c5a 0xb0c0a683f111ba 0xa0c38f414d8e56) (w 0xaae2948448849f 0xe3a156c4fd08d5 0x6bc103446b91b2 0x18bc0f18646840f)) (q (w 0x8b422186ee89fb 0xe1c21645298452 0x17ec25345478706 0x1bf404686f48aaf) (w 0x1c9a2b1c6f70dfe 0xd6c317459d907e 0x18b612089cc8b5f 0x1c720b9c29b02e5))) (q (q (w 0x1e5c395429b8f2a 0x13c610984f08d47 0xa6a0b7c45302dd 0x1bda14dc4a905fa) (w 0x168c254c2210666 0x1aee35182208d5f 0x140628080770e55 0x1c7a384c8970d4d)) (q (w 0x664112459f8b3e 0x1a8c16488e88e1b 0x265428886d48e27 0x252c4bb47958c36) (w 0x1ff616682b48f2f 0x97e12f82630921 0x1ea241fc1c101f9 0x258a21ec073087a)))) (q (q (q (w 0x1a7242fc1c10902 0x70410f885f01fa 0x17e4095485f804a 0x1a6c087810d11a6) (w 0x1a6a2fcc0250d3a 0x1a842fc8127120a 0x7bc08c45f990be 0x46628180470256)) (q (w 0x2c26d81090431 0x2254112885b0d9e 0x944898119019e 0x466281804703de) (w 0x1b3c0f7c7ff0015 0x9406780cb09e2 0x49c08c8503008e 0xc4428180c70232))) (q (q (w 0xc42063c85f0bf2 0x20e4272411990be 0x1a7624080c68bf3 0x1bc0c781b50015) (w 0x31c01286cf0256 0x31c40a869d0232 0x63e012869d0d9e 0x2c01283190d9d)) (q (w 0x4640c780cf0196 0x1dd2063c69d018e 0x276438040cf867e 0x63e08087208233) (w 0x23720dac5090e05 0x13c44d580470426 0x1c7a023c7b51356 0xcfe3a0873b011a))))) (q (q (q (q (w 0x1ef2278c35907c9 0x87c3c4469d8a1a 0x181628986048d43 0x2a225ec50d0979) (w 0x144c14c40a98a26 0x14362c480c68533 0x269a25fc511097d 0x56c0a945898466)) (q (w 0x1dd601289b482a7 0x262a2a3c3890a8d 0x8ac04947898a16 0x7a611581e88127) (w 0x82208ec0090239 0x33c4be4209910a 0xb04095847d004e 0x33a034c2df00d2))) (q (q (w 0x7d446e40cf804e 0x1ed6287897a85bf 0x18922a7c21f0a9d 0x144c2bd46258a12) (w 0x18061f586008af7 0x1eba104c4c70411 0x40433d47af818a 0x10de21b849e8f7b)) (q (w 0x1ffe323850f0c89 0x205639085090e45 0x216e32485090c8d 0x1b821e9c3d31361) (w 0xe6a42fc6df0a12 0x143c341439b8b32 0x143c36f45998d0a 0x142c34148798dba)))) (q (q (q (w 0x1fdc19c48858d0e 0x1cfc02e892109d6 0xaa428586490e2a 0x18fc3a6862a8e2b) (w 0x25241da89a28c57 0xdac27543b58eee 0x1ddc10e87ca89d7 0x21c414d883c843b)) (q (w 0xe9432d429b8a86 0xfa41f3835b1292 0x22a43914887865e 0x1d6e41d875a912f) (w 0x1de15987bf00ed 0x1efe37b83a50e09 0x104a41dc2410669 0x15c24782c10472))) (q (q (w 0xb0c2a786a1028a 0xc601880968827 0xcea04bc04700a1 0x2ec3304835906a) (w 0x22a641d83370d86 0x1cea45bc2c90db9 0x25fa45dc7010a82 0x232647988591172)) (q (w 0x1f4a414c1af1051 0xf040f988210062 0x1502018c3bd0772 0x172a469c05d032a) (w 0xa0c15941918322 0x239e120893891b3 0x1c6c390824111c1 0x24160b4849c91e7))))))) (q (q (q (q (q (q (w 0x1512489c7c11039 0x27c186492187f2 0x23cc4a2871c9267 0xcfc38848f38e0e) (w 0x24e602380fc867f 0x19ba191c323081d 0x10524a2c1e3008e 0x13fa4a4c2470292)) (q (w 0x209e17e8221104e 0x258e36d83f70db1 0x1dda471c8e30d89 0x5a4350496786b2) (w 0x25c622c83f092d7 0x189c220860b0a35 0x9041b582b70a9e 0x153e02b87a28883))) (q (q (w 0x21fe4c3887f0939 0xb3a30ec4af0c39 0x4d43bb4977874a 0x1294385497b8596) (w 0xffe20283ff0e32 0xcda14dc29b10d1 0x14443f744a58b46 0xd140dd83128e17)) (q (w 0x2594279844f08b6 0x19f43bf84cf084a 0xec425786730cd6 0x17ec3b686170c0e) (w 0x19ba0ddc50f0c4e 0x13cc22d804712de 0x185c0dd836512d2 0x19cc335867d0eda)))) (q (q (q (w 0x1a120ddc4af0a1e 0x1fcc1fc43138f8a 0x134431385fb012a 0x171c2ca876d0c0e) (w 0xd641b289651012 0xec41d981bb0626 0x143c339867d1112 0x19ec34284af09d2)) (q (w 0xc4e29e86848377 0xea41a241bb8376 0x13cc339866b0cf2 0xd3c3e284cf03c2) (w 0x185c303839f07de 0x19bc257850f0eda 0x1a1418981bb008e 0xfc44c783ee8377))) (q (q (w 0xec617e87e48627 0x23621d9c19312d5 0xe94455445b80ba 0x171c25a892089a3) (w 0xa1414185190fda 0x12d63f58310850b 0x194a28cc0470a09 0x263428c446788ce)) (q (w 0x146642185188cd7 0xa9c02884670d69 0x11c0f980250dbe 0x16a153c5190cd6) (w 0x3f4153405b8052 0x1dbc3964467808e 0x1be228cc6bf0cba 0x1a120c8c7290322))))) (q (q (q (q (w 0x55c264418f831e 0x19ae1c489228993 0xe3c2a9887f0311 0x77443f81cc8ce7) (w 0x19cc0c9867d844a 0x19f2339c38f0abe 0xce233ec38f0abe 0x73219cc24106b2)) (q (w 0xe44158471983c6 0x6ac17d84aa8723 0x17842f185150af2 0x5fc245846101f6) (w 0x132c13180370026 0xe3c2a9888b0316 0x21a443885070ef6 0xde1fb82ab0526))) (q (q (w 0x1f4c12f844d0985 0x1dec334832311c2 0x141c25784b10bd6 0x143c20f877f0eda) (w 0xdd41a7832f0cbe 0xdc406388b9051e 0x11cc33283770cce 0x198c32b866107ee)) (q (w 0x195c23c865708fa 0x1dfc233865a81f7 0x199c2168669095e 0x19841b88375069e) (w 0x11bc332417f86ee 0x19420bfc47702fe 0x11fc327821f008e 0xea44b7896c8357)))) (q (q (q (w 0x12bc3c48773099e 0x113c30380a702c6 0x193432d850f0eda 0x1944147865f0caa) (w 0x84c33440a7808e 0x19943278663014e 0xd3c23f84710cce 0x5fc07d88b906ee)) (q (w 0x6543ba40a78356 0x1742388665059a 0x198c07d847f0c9e 0x196c053865302fe) (w 0x1f4c45c87830c5e 0xe7c29e425f86ea 0xddc333891f05f7 0x118612f86690356))) (q (q (w 0x232431785171365 0x199422787e90c96 0x97c334850908c2 0x29c329865b0506) (w 0x5fc33183770cce 0x194a053c1ab01f6 0xfc20d5c0251272 0x12bc33487d30c02)) (q (w 0xdd41a781ab0efe 0x19841bb86670cca 0x1f4c130425f814e 0x6bc0d481e684c3) (w 0x185c2fd85d7094e 0x1f14257876d0c4e 0xfdc13086690a12 0x199c330865f0c9a)))))) (q (q (q (q (q (w 0xdd41a78653004a 0x29c0bf86631172 0x9820bfc25f06ee 0x79e1bb88b906ea) (w 0x1742b7426184be 0x19440c9819b0c9e 0x224c24f419b808e 0x240420e862f0336)) (q (w 0x181c30b81dd099e 0xd3c49c876d0ee6 0x394053866101f6 0x14240bf837104be) (w 0xddc33382610cd2 0x199c1308669095e 0x12bc33340a786ee 0x192c1d7865a81f7))) (q (q (w 0x1db430b821109ea 0x3ec33385090356 0x17a41f740fb8cd2 0x1424053876d0c2e) (w 0x194c01286670cd2 0x199c33484af01f6 0x5fe05383ee81f7 0x29c0bf843304b1)) (q (w 0x66e053879f01f6 0x66a12fc36b0f39 0x66e053845508e2 0x201a07dc21301f5) (w 0x3ee07d8261814e 0xdae14f88f905d9 0x196c334850b13a9 0x24ac46487d30c96)))) (q (q (q (w 0x1944053817f06d6 0x199407d8653008e 0x20a4325417f8336 0x1f3422c86690cb6) (w 0x194c023865105b2 0xfbc130866701f6 0x23e412c40fb814e 0xfcc07d817e8337)) (q (w 0xe4c2a140a7814e 0x12bc0d7853d130a 0x5fe1c883e281f7 0x16b44bc842f0015) (w 0x199c4a5866484c3 0x19421c8c5110a26 0x194c1c9c047130a 0x18409480f9021e))) (q (q (w 0x16b432e83910016 0x194c08083928867 0xe4432584330ed2 0x1afa1c9c65b0cba) (w 0x1972219c6c70a26 0x144c38b43918722 0x234c37c44618e3e 0x1c9c35f863f0e56)) (q (w 0x1982245c5010d4e 0x12c64a8814503c6 0x1c9c395841f0a31 0x130e418872d0eaa) (w 0x145633280bb0d8d 0x1cac28a878d0b3d 0x1fec28985d08a2f 0x146647e87951296))))) (q (q (q (q (w 0x1d022bcc5130e15 0x79c22a459f9296 0x14405d83b083cf 0x1ca422a834f03ce) (w 0x11c36281e30af2 0x1f4c1c643b18e3a 0xec433180a508aa 0x167c30d85091106)) (q (w 0x15e439481810db6 0x14243cd40a58e82 0x1d0405282130e8a 0x21841bb8692814b) (w 0x3740e7438d92b2 0x1eec0d785030bfa 0x5142a685510a62 0x1741c6873912be))) (q (q (w 0x6740a781570c86 0x11c36288cf044a 0xa0416184db0dfe 0x142c3a284851262) (w 0x198c0fa85790e52 0x121449882130db6 0x12dc052850b0e8a 0x121428589310e8a)) (q (w 0x2962bc8729014a 0x236206ec1810a31 0x194c02e80bb1382 0xb0c17483830c6e) (w 0x1b3c22a83f11232 0x11c0f3805108e6 0x7c03a414f8da6 0x11c09381290d5a)))) (q (q (q (w 0x7b404d80d6871b 0xec6023838d10aa 0x9dc1d881a10aed 0xf043e983eb1042) (w 0x79c22a814f077a 0x60430d887908e6 0x2940b48047129a 0x1744e28050829f)) (q (w 0x162c135863707c2 0xee43e983eb0da6 0x88213bc2c3073e 0x2ec36988d90fee) (w 0xe2402e80510ca6 0xfbc31b834f06ee 0x1b3c1618277072a 0x25340a784db0502))) (q (q (w 0x84c0528169008e 0xa940cf88d6829f 0x237445c80e5123e 0x9de0a7837706e2) (w 0x23740cf81530449 0x131427042a587d6 0xe3407c839a87c3 0x60408c828300ba)) (q (w 0xf821cdc71f0c8a 0x55c0a782a5064a 0x88e11183e1844a 0x88c156849f05bd) (w 0xa941f583e109ba 0x1742314223829e 0xa96161882b0e7e 0x1c0c4d684630e79))))))))) (q (q (q (q (q (q (q (q (w 0x216c40a82a50a12 0x11cc1f882c305d2 0xd3c46e848508e2 0x462152c04700a2) (w 0x17445d43e18ee2 0xfae15486c70c8a 0x1c5436580bb0cd1 0x118e02380510a16)) (q (w 0x144231814d07d5 0x7d415243eb808e 0x118e0a782770446 0x131641188d90e45) (w 0xbdc15987f7066d 0x21b424a857d087e 0xac0ef85db027e 0x17ac02d807d0156))) (q (q (w 0xa3c262852d0a6a 0x2ec02e82cd025e 0x1b2c33486490bf2 0x11c28587370de6) (w 0x131c0b581630272 0xedc17b831a892b 0x21b406f802b0816 0x58c296805b00fa)) (q (w 0x4bc02e86f10e66 0x208c46c871e8057 0xaa02dc64500ba 0x16c29a80ab03be) (w 0x5343228515051e 0x1ccc37886c70cca 0x12b424a8749046e 0xf841f5840709c2)))) (q (q (q (w 0x4e44428157033a 0x1441a783d902d6 0xe141c48193008e 0x88c052894b0702) (w 0x844112814f04ee 0x67c46e402b88c6 0x53c23182250056 0x16e0da87048057)) (q (w 0xbf402d805d0a75 0xba41cf885b102a 0x252c1f983ef0586 0xac0a780a50f3e) (w 0x2ae238825880fb 0x1f402883ef0f6e 0x1f601580470f3e 0x23741f782df07f5))) (q (q (w 0x1924285864481bf 0x1b2c28586c682c7 0x1f406f416b808e 0x1e7a015c14f0056) (w 0x146c11086cf069e 0x156c2ae877b0b46 0x91c00c85d280fb 0x18dc02c80291292)) (q (w 0x77c0d8890110da 0x1f40e681cf03ba 0x1b3436b85030176 0x150200cc14502d2) (w 0x1b3c1fa805d0586 0x64c3cf83fb0c6e 0xdec0fb83891202 0x217c36980190ca6))))) (q (q (q (q (w 0x2aa00cc1690db2 0xddc48f87b708e6 0x11c44b1801900a2 0x220c42f850b0dba) (w 0x11c0a7802b129a 0x1a2200cc0a502d2 0x14ba014c94b0426 0x6406e80290426)) (q (w 0x1b1c28786c88033 0x15e43944029808e 0x1a843ab87868057 0x1b2c28486c880b3) (w 0x296285866880fb 0x37639f850b0e75 0x760ae801d04ad 0x1b7a03ec04700f9))) (q (q (w 0x1a2206fc6d50a22 0x18a42fe414f9296 0x159c3ec87bb0d42 0x5140d782010ad2) (w 0x7d400c807d02bb 0x6d40fa885e836b 0x14ac1e941b5844a 0x7b409585250796)) (q (w 0x164c0e680b300b6 0x62c2a685510f76 0x1684239805b00ba 0x14dc03e885b028a) (w 0x6d4108822503ba 0x640c08503080e 0x142439e405b829e 0x16c4a584710e7e)))) (q (q (q (w 0x247c15283f480b7 0x8944a5814f02a6 0x67c0a7805b05d2 0x2ec41386ce80b7) (w 0xd3c4d280510426 0x1bdc33a865708aa 0x11c10584730d72 0x20b41e083bd073e)) (q (w 0x20841d8407d80b6 0x85c0f384550426 0x11cc1f882e105d2 0x1f602d807d0302) (w 0x1f603e84730f2d 0x2104023815d1065 0x6410980df08e2 0x10da06fc05b1296))) (q (q (w 0xee415687d301ca 0x53e02d819f01be 0xafc2d0891f0761 0x1f41548181033e) (w 0x53c10b821301be 0x144c36a405b80b6 0x144c33d407d8dba 0x142c3a040df8d06)) (q (w 0xdac1f7414f8e8a 0x7b61bb88ac836b 0xacc223848d0299 0x6412784468447) (w 0x16c2ee8119029e 0x25641bb839a849f 0x37423e814f11ba 0x534297816b028a)))))) (q (q (q (q (q (w 0x16c3a484ed0fe2 0x51406e847d049e 0x1ee20a6c05b02d6 0x142c0ca82cd112e) (w 0x46400c8503029a 0x5ac0a280dd08fa 0x8920a6c05b02c6 0x61c0c9824f85be)) (q (w 0x64281814d0a96 0xb7c433414d80b6 0xa0c468889684af 0x1fe42c9839f0446) (w 0x152c2a883950bba 0x642818193030e 0x4640a787f111ba 0x9de02d852f08fa))) (q (q (w 0x225c152c50b0e3d 0x14da0a7c14f0506 0x51406e814d04ee 0x53602d816b11ba) (w 0x14bc1f984c90449 0x29213bc05b11ba 0x5ac02385150176 0x7340ee8276814b)) (q (w 0xfcc1bb8051014a 0x14bc0b588dd008e 0x62c2a687bb00b6 0x9de0a680190a06) (w 0x68c08c814f0565 0x243c161852f11ba 0x237428181cd03ba 0x22fa0a7c52f02d6)))) (q (q (q (w 0x1fd43cc83ef0aaa 0x2cc052805106ee 0x1eec2c98277029e 0x5340c5854d0aa2) (w 0x237400c80470a06 0x243a0a6c05b0a5e 0x14bc0a681f70712 0x61a0a6c05b11ba)) (q (w 0x53e2b487d9119e 0x1f42e480190a06 0x11c0fb84b70866 0x534109805b0032) (w 0xab6080893484ef 0x16642d081930aca 0x16c13b893110f2 0x9de0a682170426))) (q (q (w 0x7d40d7814f0401 0x11c281843300fa 0x534109805b0032 0x64c00e8860829f) (w 0x140c0c581870282 0x11c08086bc803b 0x81410081af0cde 0x2ec2d84201808e)) (q (w 0x1f9c10086b50ca6 0x742a5854d0f82 0xd3c1bb838500a2 0x6402381f512b2) (w 0x9dc0a682170426 0x26ba00ec14f08fa 0x62c0c388f1032a 0x16c00c80470a06))))) (q (q (q (q (w 0x1114243878684ef 0x1b6c35a89630db2 0x177430582010dba 0x9dc2a5854d0f82) (w 0x7d427084fb0b36 0x604023801d0906 0x85c109805b0032 0x109a00ec14f029a)) (q (w 0x24d200ec01d03ea 0x11f449782230506 0x22840c58145132e 0x8142b487d90b22) (w 0x21e42cc83d9055a 0x7441880291262 0x140c0a68213042e 0x24ba00ec05b0032))) (q (q (w 0x1e0c16a87ff00ba 0xfbc1f887d51062 0x20c446e801d0a42 0x5744cb414d80b6) (w 0x135c141892f08fa 0x21e40a6839f126a 0x166449880290032 0x84c02d88dd042e)) (q (w 0x4420a6c05b11ba 0x160a0a7c2170426 0x58c02e81190346 0x4a409586ad029e) (w 0x201c1c483770a3e 0x15c02d8047033a 0x7d4112814d003a 0x121c222414f829a)))) (q (q (q (w 0x152c2ce80590bba 0x1be423e87270d42 0x144c3a6863f00ba 0xac00e80190302) (w 0x53c48e80470866 0x5320b1c05b029a 0x22040f542018a6e 0x8e416081d7095a)) (q (w 0x111420a827b089a 0x10742ee860b0892 0x61402c854b0a9a 0x1cec1fb82010326) (w 0x174380847d135e 0x14bc48e81630c8a 0x5340a7802b0866 0x11c281801d00ae))) (q (q (w 0x1cea00cc05b0032 0xe5200ec7270a26 0x1c8a015c2810862 0x24b412c4059854a) (w 0xfbc1f984790b12 0x18e202dc37708ee 0x4620a6c241106a 0x6420e814d08f2)) (q (w 0x179c0e6414d82d6 0x90419d85a50abe 0x140c0a684790232 0x11c00c805b00a2) (w 0xfaa0a6c16b028a 0x774112819304ae 0x169408c855f039a 0x5341a7822108f2))))))) (q (q (q (q (q (q (w 0xf6428180dd028a 0x14417e80a502d6 0x11dc023801900b6 0x5ca02cc0590032) (w 0x60441c821302ea 0x201c02c82810032 0x6202cc01908de 0x6a4101405b88de)) (q (w 0x16423788dc814b 0x143c33240dd8032 0x11dc00c41198cce 0xab40ee8818829b) (w 0x265a0a7c029044a 0xab4014814d05ca 0x85c2cc821310f2 0x6b20b1c0dd00b2))) (q (q (w 0x17942b481dd0fb2 0x4ac02b81af103a 0x21e415681630166 0x265c0a285030426) (w 0x85c2cc8029029a 0x64237805901ba 0xc42a383ee80b3 0x11bc00c805911ba)) (q (w 0x67c2d040318032 0x164335803081bb 0x1660fa88368063 0x77c2b386230aad) (w 0x5840b380b9016a 0x57440d85e50406 0x37c03e8101035e 0x51429782170426)))) (q (q (q (w 0x11c018805b0866 0xe440ab84e1095a 0xc40fa805906fe 0x6423b801d0a6e) (w 0x16602d803108c2 0x6fc09c81610209 0x17dc0ae80bb080a 0x37c080881b0bca)) (q (w 0x1442638145042e 0x164109807d035e 0xc402d84330a5e 0x11dc00e4059808e) (w 0xc402d801900b2 0x6602d803108c2 0xc400c805b1061 0xddc11080508033))) (q (q (w 0x644e4401d869e 0x65c0bd40318a06 0x14dc02cc5030032 0x14435588b280b7) (w 0x12040a780b30176 0x11d42cc811908fe 0x84c10b8047044a 0x5ec02d85a10062)) (q (w 0x1f602c85030032 0x265c40e83f70c19 0x1664498847f055a 0x140c00c817b08ea) (w 0x6bc02d8031042e 0x26fa018c07d05e2 0xa203ec5030032 0xc40cb807d0a6e))))) (q (q (q (q (w 0xa6281801902f6 0xa402d847510f1 0x140c00c817b0426 0x5ec23a8059049e) (w 0x234a00cc5030032 0x13bc2a24029859a 0x141c45084430b9a 0xc600c828308ce)) (q (w 0x943f182a70dc1 0x16e1a7833680b3 0x275a03ec0190f1d 0x1e4415940b58032) (w 0x6bc0c1846a8173 0x37e00c821f040e 0x416478805d1281 0x4ac07c80b301bd))) (q (q (w 0x139208cc0570252 0x641f4414d9206 0x57600c83e4829f 0x133a0b1c01909a9) (w 0x6424b416b8032 0x61600c84908307 0x13ca0d6c01909ed 0x641f341bf8032)) (q (w 0x7ae00c83e283bf 0x1262100c01909e9 0x643e542078032 0x93e00c888e8447) (w 0x1dca12bc0190ed9 0x641c742598032 0x9ee00c862684ef 0x141a152c01910d1)))) (q (q (q (w 0x642e642a78032 0xb7e00c881e855b 0x232a0ffc01903fd 0x643bb42e18032) (w 0xbde00c83c885cb 0x1a9218dc0190b69 0x642a243818032 0xe3e00c87a4870b)) (q (w 0x261a1a9c01906a5 0x644a143918032 0xec600c87c28737 0x132a10dc0190435) (w 0x6430443c98032 0xf8600c856e87a7 0x26121f1c0190939 0x6427143e58032))) (q (q (w 0x76e00c81da87cf 0x1f821f4c01910b9 0x644dc43eb8032 0xfee00c89d087eb) (w 0xaaa202c0190d21 0x642cb42ab8032 0x102e00c84f0880f 0xed220ac019110d)) (q (w 0x6410e43b58032 0x109e00c8542843b 0x1d6a218c01909d5 0x6420944338032) (w 0x10de00c89b68827 0x19f2223c0190dc9 0x6448244618032 0x64600c819088c7)))))) (q (q (q (q (q (w 0xa6a220c0190881 0x64142429b8032 0x11ae00c8672850b 0x259a241c01912f5) (w 0x6401b44878032 0x97e00c825e806f 0x3ea246c0190925 0x640bf40fb8032)) (q (w 0x6600c851682ff 0x1b2a0e8c1d10e59 0x2a233c6bd08ce 0x4a403584918ed2) (w 0xe941a944938c3e 0x43430f80a0892b 0xe6c10240a18926 0xf921cdc101075e))) (q (q (w 0x6bc127449381f2 0xa9c1fb8974892f 0x127628e87168933 0x12de36d83810db1) (w 0x1ea262c8a1054d 0x6a613b85270352 0x132e39688a70d09 0x1ad2267c41f1115)) (q (w 0x135636d86d90f0e 0x1b7436a857b0d9d 0x13760d7843689af 0x18d2270c8df0691) (w 0x93424187c90b5a 0x88a126c6bf0622 0x93432844e38262 0x9361a7837506fa)))) (q (q (q (w 0x1b1c2e5846f0d89 0x1afc03e83d10b66 0xd3c1cf86b901f2 0x14f4365437d8d7a) (w 0xef4275c6c909cb 0xdf41cf831106ee 0xd1c1928311046e 0x1ae41a3824d11be)) (q (w 0xfd435e424d91be 0x3e4188824d00a2 0x3b4112424d873e 0x1b1c32886350342) (w 0x88c1e881310266 0x5e2076c34f0622 0x1afc1de89a51042 0x1ae4126809b01da))) (q (q (w 0x33a076c39f0cde 0x33e091829d08fa 0xfac47084a10efd 0x8e423986bd0d8e) (w 0x182c364834f073e 0x25a091c6c304f6 0xc4435e83f5069a 0x33c46f80f9073e)) (q (w 0x94c1c540cf8ea6 0x9b409182370fa6 0xc9407c80ed019e 0xe7c364853d0d96) (w 0x4041fa40cf8622 0x4c43d3865081db 0x1b2c4d286bf0446 0xe7c36480cf0a7a))))) (q (q (q (q (w 0x19bc188832f069e 0x194427186be819f 0x33c091c37f06ee 0x19bc188834f073e) (w 0xd3c1cf8122819f 0x84c27241238cde 0x48e1cf81230d92 0x5e61a788490445)) (q (w 0x5e2129c3110cde 0x5e635f81310622 0x18d42d688130f41 0x94c09881330ca2) (w 0xc6c36242538cde 0xb0c0058805023a 0xfc43b480570d7a 0x1afc2a488130252))) (q (q (w 0x48e188812304a6 0x33a129c8490cdd 0x7941a240cf8246 0x1f140df816b076e) (w 0x1adc345836d0a7a 0x1b24188866f069e 0x1ad417086170c0e 0x6fc30086ca837f)) (q (w 0xdc448c83f10d8e 0x48c1bb8379014e 0x19bc0bc80cf819e 0x16dc48086c682f3) (w 0x4cc31a87a303e6 0x16e4424815d03d6 0x1afc0bc865105c2 0xd3c09186b5019e)))) (q (q (q (w 0x84c35a40cf8cde 0x94c091c6bd01da 0x33c02883110cde 0x166c11e865082f3) (w 0x160411d86b91006 0x26ec0d9803d0006 0xeb41d58391040a 0x1ad40768101073e)) (q (w 0x1adc34586c10426 0x149c03e85b309d2 0x1ae201ec05104ee 0x26642cd86510bde) (w 0x6fe00a868b0d82 0x11cc3638195009d 0xb0c3b186b90f56 0x2dc09583f100ae))) (q (q (w 0x1adc34586c10ca2 0x5405982570a5a 0x13e02881bf0c6a 0x13c3e885470371) (w 0xe7c1d580a51376 0x84c35a80ed0202 0x8842158015007a 0x9dc2d185b30a4e)) (q (w 0x19bc1a786bd00fa 0x1afc06780510622 0xd3c31d403d82f2 0x33c028807d0b46) (w 0x9441fa404f8622 0x13c05986bd075e 0x14401e86cb0cde 0x1562027c311019e)))))))) (q (q (q (q (q (q (q (w 0x20844b882a10712 0x296027838708b2 0x14cc1cb83a9045d 0x5404780c1050a) (w 0xbf4110842b10f6 0x36435b868b0d82 0x2084147837900a2 0x17ec03e85b30b46)) (q (w 0x116418986b904f6 0x5ac212877f070e 0x181c05286cb06da 0x1b1c1a7831104ae) (w 0xe24364804f05ce 0xa8c057408f8d7a 0x1fc02940a5846e 0x14e0908125007e))) (q (q (w 0x26ec3b188910d71 0x2dc02980f90f92 0xcd419b80150166 0x1f417e85a30b66) (w 0xc3c1b8832900a2 0xd3c34586c1046a 0x23c35e86510622 0x9ea00ac04f07e2)) (q (w 0x144029c2210fce 0x1b0a03fc0b301a2 0x1440ff80b510c6 0x8c0bd81950a4a) (w 0xb0c095806f0042 0x246436389c70c6a 0xfc400a87df0d72 0xc4435e87c900fe)))) (q (q (q (w 0x54052834f009e 0x23c027852107e2 0xf044aa84ea802b 0xc4400a839f0ea6) (w 0x13843d34015809e 0x3243a9832f04d6 0x19b40ac80f28043 0x3240108237065a)) (q (w 0x1afa011c29f0ea6 0xf0c3e9866f0262 0x23e10b866e80ff 0xf449540b58262) (w 0xf04337812f0c6a 0x194403f80b50d7e 0xe7c188812280ff 0xef442c40b580a2))) (q (q (w 0x18d401181330d7e 0x23c03f80b50b52 0x1fe47787c88047 0x4c435f803d139d) (w 0x85c2d486510cde 0x1afc01e83ee816b 0x18d410b866f0266 0x1552011c023016a)) (q (w 0x16a431a403d802a 0x1afc09886510266 0xf6337803d016b 0x266405ac0b50cdd) (w 0x185c1a281ac8183 0x96412b83e90976 0x8940ee86bd075e 0x1b2c18886b70d16))))) (q (q (q (q (w 0xafc363830f0046 0xfbc4e386c9069e 0x194409886bf072a 0x3060ce866f0182) (w 0x4cc32889910d7d 0x19bc0608635025e 0xc4429e403d807a 0xf41cf80230d96)) (q (w 0x3060ce85370d92 0x33e05a801507e5 0x194406787531245 0xf40608635025e) (w 0x3ba01ec0b50cde 0x1fc09440b58d62 0x2b4452407f807a 0x1fc03080b48183))) (q (q (w 0x7cc01e807f0182 0x22943e4880c8183 0x1fc060802d007a 0x213c0aa80b4805b) (w 0x1fe0f9803d0b42 0x2d613a81f301ed 0xa7c3a9802d05da 0x2d417540c180fe)) (q (w 0xb401e80c105ce 0x2d603f829f0ea6 0xa7c01183c705dd 0xf405a875f01ba) (w 0x82a05ac07f005a 0x1f240f740c1877e 0x1334079c74f019f 0x1b0a090c03d01ef)))) (q (q (q (w 0x1b1c3648431064e 0x15c2d0819f059e 0xc44084878b0f4e 0x1ae4165839f0046) (w 0x2d406086bf0242 0xb431a803d00fe 0x1ac41268126816b 0x1fe03f8121016a)) (q (w 0xf435881270236 0xdb41e686bc816b 0x1b1c21886c304d2 0x8941f7819f0d7e) (w 0x39c07580e9023e 0x1a6c02e81270f4e 0xc4405a85610212 0x18d401e80230d96))) (q (q (w 0x3cc35c807f005a 0xb601e807f015a 0xfcc03fc2710eb1 0x2b6011803d002a) (w 0x2b41f782fb0d91 0x5401186cb0622 0x1443598052815b 0x1b2c18887c4816b)) (q (w 0x7743648261108a 0x18d40ce891d044a 0x194405686bf026a 0xb6011803d005a) (w 0xfba01ec0151301 0xb6442c40ad8b86 0x2b60568459077e 0x2cc3e480d10169)))))) (q (q (q (q (q (w 0xc4402b812b0252 0x2dc14240b58d7a 0x90c218820d066e 0x1a2c36080510d66) (w 0xacc2d186510d6e 0xc4403e8593056a 0xb0c01e863511f2 0x272c36586bd04ba)) (q (w 0x1ae41dd80e50d8e 0xfcc1f7845905b2 0xf6c00540b5816a 0x17434d87db0ac2) (w 0x24414240b780ae 0x90c17e83f510f6 0x2dc15982b50862 0x164c2fd802100a2))) (q (q (w 0x1ae403e827b016a 0x97416c86bd0d8e 0x11641dd82c301ca 0xfbc1f986cb073e) (w 0x1adc34586c11396 0x1b2401e86350622 0x272c03f4021802a 0x860108955002a)) (q (w 0xf64aa81a30ecd 0x1fe36a898306a5 0xf82048c05d07c1 0x25ac39340b580ae) (w 0x3062658720816f 0xd4c24381d10d09 0x3a63de871681cf 0x3ae01282130db1)))) (q (q (q (w 0x93c02981af0da5 0x46e0a586d481e7 0x21208fc0e100a5 0x21649380670d5a) (w 0x14141fa891100a5 0xd3c45c80850066 0x1f4c4e7858b04f2 0xee40238217073e)) (q (w 0x3844134121877a 0x38608080bb047e 0x78c28280bb01e5 0x1c8404280330426) (w 0xac13c834f1172 0x196c3e989cf0b16 0x11c01182170242 0x196a042c3bd0772))) (q (q (w 0x3ce31e8679025e 0xcc10980e10c6d 0x38609780470046 0x384090c8f910b1) (w 0x3cc1de839f0fa6 0xef409040e1842e 0x47c12741218fa6 0x19c401281af0176)) (q (w 0x38409080330426 0x21407980470046 0x3b432940e1842e 0x29c32580330426) (w 0x21407980e10356 0x93a042c217073e 0x124c09340e183ba 0x1da40668671023f))))) (q (q (q (q (w 0x56411241238262 0x4a4020819d0106 0x16b4091800b00c2 0x2352041c0470046) (w 0x16942af8853033a 0x268c05d86710442 0x19e404180330426 0x85c02380230262)) (q (w 0x67407082248107 0x2ec36a8025035e 0x11c01180330426 0x22ba070c0850106) (w 0x2254012819108ee 0x213409380f90146 0x1c5c2d688650016 0x1c2406f846a8247))) (q (q (w 0x1ba439280470046 0x21bc1124023804a 0x225405980230332 0x4a409580f90092) (w 0x3842d6812300c2 0x85c042839f0106 0x11c49e80ec8047 0xcc10986530cb6)) (q (w 0xe7c011864b0726 0x19ea011c217010a 0x226431f865d025e 0x85c042802300c3) (w 0x19c409986368047 0x2161bc85868107 0x134a06fc3fd0835 0xc5c1c240e1805a)))) (q (q (q (w 0x85c027412385ea 0x1afc188849b0d96 0xb41a786bd002a 0x1b2c07086be802b) (w 0x49610f846681c3 0x1c8c39081e30f89 0x109a0a5c0bb00a6 0x14c25787c50386)) (q (w 0x196c334866705fa 0x52c07041558ca2 0x17ec13d40e182aa 0x1b741f3868282ab) (w 0xe9c489866e82f3 0x66615283f51096 0x67e36a89a109ad 0x18fa0d1c8e90df1))) (q (q (w 0xbf416241ab8b5e 0x6fe273872c8373 0x274a0e1c9db00f9 0x113c24c41d1875e) (w 0x7be0d783b083cb 0x18e03182db0581 0xfb2102c3411265 0xc7445a420b8a46)) (q (w 0xc241f9420d8fbe 0xcf4105423b813e 0x83411d820d013e 0x34e06989328417) (w 0x1b7a106c3211189 0xe9c30240c18182 0x1b1c31a86bd0cde 0x1e04146423b8d7e))))))) (q (q (q (q (q (w 0x8f623c8361046a 0x31c1a9878b0319 0x1afa121c06d0552 0x3540c188cf0fba) (w 0x17ac12187550e56 0x5ec13d82570f76 0x2cc43282a9018e 0x11f418684810416)) (q (w 0x11cc23c876101a6 0xc2c18f823511da 0x7541604243813e 0x8f410282430586) (w 0x75604f830d01a2 0xc1a102c09f0015 0xd04013825b0466 0x7c1024027813e))) (q (q (w 0x8f401382c100da 0x83416d402788fa 0x22541d9846080db 0x1ba439287290e4e) (w 0x81613b855301f2 0x2514104831f0ec1 0x18c19080c106d2 0x1f42d982f10222)) (q (w 0x4c440982a9018e 0x226416b806d0726 0x34415480c7040a 0x82c04f80b30192) (w 0x11e423e80d3005a 0x31c240817b08e6 0x4a415d82b90552 0x16140ea8027057a)))) (q (q (q (w 0x4a418680d10f8e 0x9e04f8027057a 0x16fa031c1450701 0x1b61e48277020a) (w 0x246204fc12501c1 0x30611a823108b2 0x118a069c0bb0e31 0x7bc0bd40e181f2)) (q (w 0x11c35f80250e52 0x1da082c6d508ea 0x15c0338077928e 0x94394807d0b26) (w 0x214a092c6f90daa 0x1afc09581d58166 0x9ec3dd86d5008e 0x6420f7c6d5004a))) (q (q (w 0x42c38b818d0902 0x3e402380fd0426 0x1cac0398124840b 0x1ce102810503de) (w 0x1ea408281250e55 0x164c03b412580e6 0x3f423a807d0e56 0x1ca402b8067024a)) (q (w 0x1cc3d486f9008e 0x496012849680ef 0x1ce03980770251 0x1ce03981dd1085) (w 0x77411281930919 0x2e605c82b480ef 0x255a0f7c4c5102d 0x226a102c8f7004e))))) (q (q (w 0x5560aa822b045a 0x554366420b804a 0x1a7c10f8062841b 0x1bb423786ef08ea) (w 0x2232031c22708e2 0x1bb2118c22d044e 0x205c377823108ee 0x16342c785dd0c16)) (w 0x18c378822d0452 0x463 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(7,8296332496021207130562548075782162),(10,14564114486),(12,4868332957025881613335841863295008),(14,103372345069028727178616854),(16,123707273224246),(17,139103053217825),(18,516155),(19,14161666199),(20,34155954825249060334985233),(21,139104932864145),(22,12214255649),(23,101165539991687),(24,4612167957469693886543),(25,14362001441),(26,117570471080877648846643206),(27,1382794583201389943367179211998806058018848802),(30,136904298848413),(35,183),(37,13624287371),(39,119309226704950),(40,14362787926),(41,409875950441316374),(44,138550948839487),(45,1540350375411466262),(48,1008892088639684641),(49,16173785143),(52,123708951314577),(54,569514684466248475120794722346),(56,118211392782471),(57,128657894269024),(59,114861530230044503286054969),(61,1414189110826254383),(62,3506238),(63,67706708789820180232880160),(64,9150593984536695742522),(65,6862891436133170233377),(66,123709488251033),(67,114358941221003),(70,13651072556336153288754),(71,139100435169308),(72,3800385093794521276433),(73,2028471242300489109506482273075206),(74,111838108835818465202454612),(75,1753174),(79,623996741465608849280840949807),(80,14429937839),(82,66498742439654141279289496),(83,123709487775768),(84,12987016787981637378080),(85,8892326057807338651848),(86,123709488226461),(87,8117522241875204046988),(90,644071375254192175),(91,6125857220424669676987534625079343),(92,55497297290311987246705503494408912910),(96,132506252320925),(99,639039),(103,113809990762630),(105,93696215524046854884212761),(106,9298240005718076661856),(110,1974425),(111,1053969871657287846),(112,85219332284463),(113,247607957310063223078939344902),(114,132506252378321),(115,614085965087268083579109228576),(116,1008892084880891931),(117,139103656788031),(118,3394610784961565253661),(120,8302007695911230292104),(121,702645114417922081),(122,1433753),(123,13892821145),(125,4612231004014240030775),(126,12550848575),(129,122407096840672632358789126),(130,1085496168090648672),(138,10335953035),(139,12618117932005862875158),(140,32439284391951),(141,8264979098125117898785),(142,129205167112331),(143,10066812983),(144,139103322218711),(145,441403896612167742),(146,32439351566358),(157,24830951459),(159,1819509228529090594),(165,76171476617146798069702681),(166,108208048306936699987476518),(167,1585320401054597152),(168,9150287705671201398812),(169,9298244509317503516857),(170,36837800763447),(174,1585320401323098144),(177,1693419987324829752),(181,1693419988130267224),(182,13355924648406880313355),(183,2292182188483658255549408515285002),(184,842269349062525062),(185,129206643695786),(186,12483674283),(187,138553297805468),(188,4868238865723254535751849076211744),(189,11677450286),(190,1414190210337841178),(191,7140235153751439452691640003190854),(193,1657386792527724592),(194,1657386792527921232),(198,138553498763357),(199,1116978477548396571),(200,579423645831947342402778808346),(204,4543720319924468949942269064495130),(205,8486497688185728540878),(207,4868332966699132997804622034190368),(209,8265105228602035347534),(210,116008879734918),(212,481919248948961327),(213,8264825971336050040848),(214,208915598770268),(218,72543851184606650820051088),(220,12618009845614806229017),(221,9150287690828867944476),(222,112443752373287389384835154),(223,1135043460572577885),(225,391858252256100374),(226,9150548933144977547322),(229,896306371543924372040243961903),(232,12765709898994048802842),(233,9150598488137800417432),(234,1396198901572632631),(235,9335174031760506552529),(236,837755300987248698),(237,871585959134056320822714048544),(239,1585320401323032608),(242,4612194984016065577002),(243,139104395993303),(244,247614305056154502556540813318),(245,1585320401323098192),(246,9187559536327413842064),(247,4612194984015730131006),(248,13892796561),(252,470970902420483849124629951613658542055430),(254,8855446057364291846193),(255,3800439155134609088574),(256,208915598835804),(257,172627285393434),(258,127008090284239),(259,1657386792259289136),(260,76171182108771459246047288),(261,4496777271),(262,102259078185015),(269,3579078221850168524829),(270,623984045235574534627597467680),(272,1540281106246066198),(273,436899747295903776),(279,14794739153262386675778),(280,1508774599142596655),(285,871582331471045677205097463840),(287,227808473500905415388657041433),(292,247614002861602096447494873094),(293,127008090284167),(295,279253966913945622),(299,3383358),(303,3948013103325702045758),(304,14429692049),(307,136904298438801),(311,75264635318065312367788238),(312,138555176919241),(315,3539006),(317,3440702),(320,139104932864208),(325,262473514573395310948597170186),(328,1630361895557636173),(330,1504253408134668358),(331,136128068501605072126751663333406916403206),(332,15200626076826045120544),(333,8634112118187878760498),(338,3407934),(339,3473470),(341,481939041164967978),(342,3948017612972844769342),(344,1504246261309063238),(346,1504246261309030414),(347,1504245711217672206),(351,132506252443793),(359,4464548965584940433470),(367,114860719424487787185266717),(368,3383355),(370,436897547735777312),(371,132506251927705),(379,3394610777814538248221),(380,1121523865061097589),(383,828759648484114580),(386,102265051529354),(396,12550791307),(401,59485062437019639940397353020015870024),(403,16913473767),(409,12618608822715979259926),(411,1540279456911474710),(412,103367622153040725921095702),(413,1540278906820018198),(415,111834493805477350249201714),(421,118761685377159),(425,436899746759032864),(437,8855432569109761081488),(441,136903762043084),(445,16711549081),(448,481941789675601958),(450,63778251751486),(454,7896134300738774040720),(455,13577312602188029493265),(457,8265109704713872482328),(459,1558296054712647754),(460,1558296054712647706),(461,940939013525403961419945697309),(462,1558295504352788506),(474,623986463087249792682428973088),(482,8855364996965891448886),(484,279249568330498086),(485,138553566240924),(487,100949106403997718168330257),(488,4169401060405654708286),(489,206716307021912),(490,6125881982250684735367682497757198),(491,12322888959833724805134),(497,3959767066),(498,3959873562),(501,414381199000584218),(506,414381199336128538),(508,194620672491619),(509,747786514375157185341655736334),(511,24832032869),(514,3800425643785434152982),(515,32342566113845914806902846),(517,12987052816778924843040),(520,8855450581309045489808),(521,59489078611643519304379446552884011050),(522,106394769969700992501547040),(524,118210788769938),(531,63777177845810),(532,1621361843598311496),(533,1540281106246066246),(534,9335169523212338495688),(535,14429692051),(536,34155954825249060804501518),(537,614090802635468652944632037408),(538,16712081624),(539,481917599077490714),(540,139103321661585),(542,13892968595),(544,264950301457015742814237351950),(547,4464634531777159290905),(554,139104395993304),(556,123709890822301),(557,100949253950924861789822993),(558,277331515939597768003812868140),(559,307042076882487431396084695084),(562,12550856851),(565,2028404387190879880142281521676302),(566,132506252443801),(577,3579064710501731868689),(581,4868347825001918953402195382108247),(584,118210050474118),(585,10402357303),(586,4612122917624391122976),(588,486447590540820522),(589,4612122917624927993888),(590,1117015858930720855),(594,1932092624492707862),(596,12618608887587232473110),(600,614087779435475878840921088039),(601,123314123386405015691821122),(602,102266796621887),(603,70730646787437730873163814),(606,12987070831177367224352),(607,36574286124867380446691360),(608,8855473062466562695215),(609,41210936217157393093392554652414230575),(612,1135044009859154097),(614,10537345171),(615,13208413754460539248678),(616,14020088508102268952667),(618,886435798775119776134115835951),(619,594278926303777227467062198304),(620,15101263965),(621,139104932864207),(622,481917599413035034),(624,8154433776309922652310),(636,309521584144435491191459954722),(638,9150269686871960772624),(639,12765561280206010277917),(640,1080987069696835665),(642,12215238719),(646,299615645461891783584133873686),(650,8855256894083166822423),(656,15101296841),(658,14429577351),(659,3547451),(660,199027308986435),(667,2039984),(668,927794855592730641),(670,68727597662270),(671,104576031414278396255363101),(676,1761415),(679,14429659151),(681,3547439),(682,15101264077),(687,3547447),(688,11745337483),(689,111834272426525270594928690),(694,1117016417008984216),(696,12550643854),(697,94909827478753528008081455),(698,15100256345),(701,4169401058206027333664),(702,14942313105852063088706),(703,1035913683047768091),(704,15052993570294320398402),(707,118761685926041),(708,1035949424760234190),(709,123709286916241),(712,3481935),(713,3514703),(714,3187027),(718,1053968771675086944),(720,1441945),(721,3514711),(724,1253521),(725,12987016787981905813536),(726,14429593735),(729,3514715),(733,9297807593624872656977),(734,118207567044691),(736,100949475365906288218857486),(738,1414180314733232157),(741,12765628834750780792858),(743,118207299043466),(746,98416425255046),(750,3416427),(751,118761685434515),(758,13355924651156800397354),(760,106390084321065885076414496),(761,8633918497494601515146),(762,4612194984016132833342),(765,3449203),(766,1396148323836420134),(768,1139534415347245265),(769,648550783880749072),(770,12987016787981905428497),(773,3449191),(775,8633724794875492786192),(776,118209245290641),(777,2089335797133173826439968242941962),(778,221199),(780,8855274904080005603375),(782,111830250545357214578073655),(783,14429839495),(784,61147023406922231373257586619848196130),(786,563016481123303486),(789,50182900531478451346508692682512392230),(790,12618036867212570648598),(793,13355929156955920621615),(796,108202698242195238399959087),(812,12765583798203610259485),(821,16711950489),(846,12987070831177165439005),(849,8855446079355061403737),(852,9150422813659485626426),(854,963870386017198219),(855,15828342356412694454294),(861,6937178363375470057013415110172694),(872,7600743172038122463310),(902,12349464721),(905,594278926599015239825683587153),(935,13892788359),(936,12322934001327489499206),(938,8486511180284925698087),(942,13208332681419566997542),(946,13577312604388730871887),(948,14429937811),(949,13651032017342168522807),(956,1135035756072149085),(957,3481959),(958,16711950551),(961,123709823754385),(962,8855378519866314449039),(963,13208350699117684908079),(965,10537255051),(966,1080949679992873053),(969,12987016787981636935697),(972,118211527385238),(974,12322906976431257542726),(976,14429667481),(977,14429659278),(982,11745247375),(983,96217603448967),(984,12550643862),(985,3514721),(986,4464621029226359275576),(987,132506252411081),(989,3449143),(991,1135020362305347662),(992,3416379),(994,563016479780880440),(996,10537361542),(998,139103322177743),(999,11745280135),(1000,139103322103961),(1001,139103322218696),(1003,10537320595),(1004,3481903),(1005,11745304711),(1007,123709286916303),(1011,3449175),(1014,2028466290842674116885172300431366),(1018,1121520016703504534),(1020,3416445),(1022,12322933991431280402446),(1024,13893066891),(1027,2040024),(1028,14315123807345938333762),(1029,11745312907),(1030,10336018579),(1031,12550611091),(1032,118761684885575),(1033,12550627462),(1038,172627285434394),(1042,3416411),(1047,1139534415212961996),(1053,12618036865563303231567),(1054,126450683011155),(1055,12549873719),(1058,1117015867252736089),(1059,138554573168849),(1062,13892763793),(1064,9187491980133980053711),(1065,1396148323836420118),(1066,102265051635847),(1067,1035927975893524519),(1068,123709488234700),(1074,14429642890),(1075,1507473),(1077,9297843639464321851425),(1078,264949393987766175309473398790),(1080,3416435),(1081,9150422813660022513722),(1082,91277847263391892178780174),(1083,14430101639),(1086,13651153631024446398519),(1094,13208332681418425950255),(1096,13892763783),(1098,1008891537675518010),(1100,702645114417979425),(1102,11476877451),(1103,86321461862534),(1104,3481963),(1105,76171477301707687070253112),(1106,9799082127),(1107,12765583798204147130397),(1108,846820506821127387566534443087),(1109,1711436585461702748),(1111,8486470663288824971398),(1112,13577366650333239574576),(1113,1053944579802652814),(1115,8855274878243026100282),(1116,123709622509772),(1118,563012083009683518),(1120,104581381609634144050708506),(1121,136903694680169),(1122,16712106200),(1123,1134986279055695888),(1124,123709487816849),(1126,1499283),(1132,12322906976431257542670),(1133,8486475169637500305608),(1135,14832787611),(1137,1053968768856514614),(1138,1080981022584717456),(1139,108203325476540737525571663),(1141,8634085150470546735193),(1143,10268844167),(1144,8486322008206566809616),(1145,886440030163260555902298308687),(1146,100949475365906288218857546),(1148,14430118089),(1149,1228939),(1151,203426093613138),(1155,1080977166776877137),(1156,14429839423),(1157,109412398870107956041179215),(1158,842273197286178962),(1161,229252134264858),(1162,1121520017106133149),(1163,1261583),(1165,1085495067505197165),(1166,2039953),(1167,132506252443863),(1170,12282208403),(1172,136905572950073),(1179,1013431426757615773),(1181,106390084321065885076029457),(1183,136904298914000),(1184,8486430115490425069607),(1189,2040049),(1190,8633913996085943459883),(1191,8855139800492855271457),(1192,9150620988537844391975),(1193,1666385741552508947),(1194,136904298856605),(1196,16711999704),(1197,4612122918174683807776),(1198,8634112112688173015079),(1200,109412398870107956040917039),(1201,1053968769124950074),(1208,123709018407069),(1209,11745312913),(1211,37783396411922196894187582),(1217,1008908581582118970),(1222,2039983),(1231,13892821131),(1232,7896044216647773003834),(1234,1139534415615697111),(1236,837755303000948879),(1239,8855473083357954695207),(1245,1558295504688332826),(1246,1080966172666945587),(1249,139103322112205),(1253,139103322177693),(1255,139103322177681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521673 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a423c81ef0ddd 0x18c378821f045a 0xe7c1f586e683df 0xb0c09483f101f2) (w 0x1d4415880570dd2 0x8c40f786e3056e 0x87c1158229044e 0x1bca0f7c0630de2)) (q (w 0x7be34f81ef0426 0x1b3434f821f02a9 0x5bc155415583de 0x69c23c86ef0a52) (w 0xa9c2fd88a10956 0x8b411481fb04f6 0x60411580010dd6 0x31c03186f102aa))) (q (q (w 0xaa4063820d0552 0x31e10586cc8003 0xac4244847b0a51 0x182c2c888a1081e) (w 0x8a4113827b054e 0x1bc43768155045a 0x20fc00086e300c6 0x60aa847f018e)) (q (w 0x600080470d6d 0x93c02984ad1251 0x16ec3a44063884e 0x16e40a7849b0446) (w 0xb4c0d540c784ae 0x16e406384150d46 0x1e0c45c40c784ae 0xb941d3890682ab)))) (q (q (q (w 0x11d4282416f8446 0x242425a41ef808e 0x82e02380fd008e 0x65e02381970969) (w 0x3aa106c2130a6e 0x78c05d850d08fe 0x1b7c2d08653038a 0x12d40288197041a)) (q (w 0x84c35a81ef0dba 0x9602380250416 0x3f4012804700b1 0x107c0b14025808e) (w 0xe7401a85a680b3 0x43f6836f056e 0x4f43ae8696806b 0xb2c0d540eb826e))) (q (q (w 0x3f601283b5043a 0x9da09ec02500f9 0x9412b4163804a 0x6ae01282e4832f) (w 0xcea0f7c025049d 0x71e0128381038e 0x120a105c0250549 0x836332872b0d46)) (q (w 0x9403e85930171 0x88e0128222843f 0x1b72113c02507e9 0x203400388130926) (w 0x572114c0470d8e 0x62115c78d129e 0x1cac351817908ca 0x4bc38f871105fa))))) (q (q (q (q (w 0x1a0c11486650c8a 0x168c02d83ee8033 0x214c11f855d073e 0x13641cc405b85fa) (w 0x15ac2d185b3003a 0x16c0f18747103a 0x7617e86c70202 0x6bc21785c50d05)) (q (w 0x1c7c36382770a4e 0x6202dc8cd004a 0x1a0c28a884d003a 0x11c38f805b0e22) (w 0x663eb82290cca 0x9dc2af88530d8d 0x4d4063401d804a 0x85c3a3803d0e56))) (q (q (w 0x7c4322801d03c6 0x334388871f0cca 0x2cc04d80cb0d8e 0x7601282290032) (w 0x16e39586a30455 0x10f402b846b02f5 0x743418101060a 0x2cc0fd87330012)) (q (w 0x1c7c00c80cb0d8e 0x1aea00cc0250002 0x1c4428a807d0b46 0x1d1a00ec0250382) (w 0x199400e8267022e 0x145438f807d0b46 0x704114842f0e22 0x94106401d804a)))) (q (q (q (w 0x94029871e8137 0x87c1618954818f 0x31c1af83550e8e 0x191404d812900ae) (w 0x10bc3888515003a 0x199439986990116 0x64380871f0452 0x1b1a00ec1c1020e)) (q (w 0x229a00ec01d124a 0x1cac02d822b0b7a 0x228a02dc6830e3e 0x78c16183f1077a) (w 0x22e411c8747056a 0xd1c1a687f5069e 0x28c02b80250e02 0x1f42c98127060a))) (q (q (w 0x8a43328009019a 0x1b1c00e801903f6 0x87a04dc025008e 0xd3c1aa83f30586) (w 0x14541828057018e 0x22c004809b0e22 0x8a433287330d32 0x7400c870103f6)) (q (w 0x5ba004c0470e3e 0x26e012872b0d46 0x1f42dc85b300b5 0x26c066802504ae) (w 0x1a0c004872b129e 0x261148019003a 0x6600487690db9 0x1a8c023851500a5)))))) (q (q (q (q (q (w 0x8a438f80190e22 0x5140694019804a 0x5c0c5401d804a 0x16041458003087e) (w 0x6b400080250526 0xb0c3c280b902f6 0x70c1cb83f30aaa 0xd3c1aa835d01fe)) (q (w 0x16cc11081d105fa 0x185c2a985930b46 0xebc12b827700fa 0x1da405987490e22) (w 0x49c10983cb00ae 0x1ccc34c808b0252 0x43411486650e3e 0x1a0c00c80090dba))) (q (q (w 0x2e43804003804a 0xfcc1f782c3122a 0x45c1a783550e8e 0x1ccc34c808b00a6) (w 0x2cc11486650e3e 0x334388857100ae 0x1f42d185930f62 0x2436e80190006)) (q (w 0x270c42c4003804a 0x5e01281888013 0x62a00cc025030d 0x940e6405b804a) (w 0x26e01281c880fb 0x21b2063c025039d 0x943e240cb8002 0x41e012849a81ff)))) (q (q (q (w 0x9ea0b7c02507a1 0x941534179804a 0x62601282ac830f 0x15f20c5c001045d) (w 0x440441c18002 0x73600085808393 0x7fa007c001001d 0x940bd41cf804a)) (q (w 0x7fe00084f882f7 0x17d2106c0010c25 0x941c0421f804a 0x8a601283848443) (w 0x1172115c02506a5 0x9429e422d8002 0x38e00080e2845f 0x256a118c00108bd))) (q (q (w 0x941e44233804a 0x40e0008102846b 0x1ed2104c0250411 0x4310423d804a) (w 0x90e012857a847f 0xb3a126c02507d5 0x941ea424f804a 0x94e012862484a3)) (q (w 0x12ca12bc0250809 0x9415542598002 0x9a6012840684b7 0x872136c0250c55) (w 0x94218421d804a 0x9de012843284eb 0x64213cc025088d 0x942204191804a))))) (q (q (q (q (w 0xa16012829a84f7 0x6ea145c02512ed 0x9423541bb804a 0x94241428d8002) (w 0x3ee01280fa8527 0x60008025006d 0x97a01bc0250985 0x94073425f804a)) (q (w 0x1b6012806c81cf 0x7920cfc025033d 0x940cc41e5804a 0x70e01281c28333) (w 0x135a029c02500a5 0x9424a429b804a 0x3b601280ec853b 0x126214fc0251179))) (q (q (w 0x9443a42a1804a 0xa9601284b68547 0x52a0d4c0250351 0x9403f414b804a) (w 0x48e012812280ff 0x18a069c02501a5 0x3440934025804a 0xa9e0d9843680c7)) (q (w 0x190c47882210c81 0x3c14a82588557 0x176212cc0bd0662 0x60c22884290382) (w 0x128c25241c1840e 0x2ec13c81ef027a 0x168c09e42ad83c6 0x5b6143816c8567)))) (q (q (q (w 0x19820bec17d0359 0x195a15cc641026a 0x246a15dc70303c6 0x68411281ad02b6) (w 0x7ac16182cb0c5e 0x4f40cb87b30c2e 0x196c1d2816f0cca 0x4150415b8cd2)) (q (w 0xb061a887ec857b 0x5ea162c9bd0d8d 0xda413c42cf88fe 0x9e216bc647118e) (w 0x98416b42d9895e 0x4d4023802d042e 0x47e059811e85af 0x157c109867110a6))) (q (q (w 0x78c07f81630d0e 0x4c416b81510d0a 0x4920a8c047005a 0x36c06342d783c6) (w 0x5ea06dc1af0bfa 0x157c06d42db8e1a 0x24740a842e582c6 0x4ac3c5886485d7)) (q (w 0xc9c47880da85df 0x157c10882170236 0x1eb40bd83d902c6 0xbac44c82ef085e) (w 0x11c016813502a2 0xf641c9889881b7 0x19a4435822e82a3 0x7aa175c667042e))))))) (q (q (q (q (q (q (w 0x85c4358807069e 0x2c4cf86570596 0x65c2dc82eb0a4a 0x984177862f085e) (w 0x197206dc0db02a2 0x1d5417240a7814e 0x2c29285ce82a3 0xb2172c42f0212)) (q (w 0x5460bd804702a2 0x4940f183270e59 0x11c01686d502a2 0x158410b80b3014e) (w 0x36c172812710ca 0x45400541258422 0x7ec3b4889502a3 0x3a41f241fb8b5a))) (q (q (w 0x7ec023802d0daa 0x49433d812f0c7e 0x552074c0db014e 0x1b82092c9cf134a) (w 0x8620fdc6df05b2 0x3a4172c8c9024a 0xbac2d6849085d7 0x1b7c02f81f885d7)) (q (w 0x8e426f82b503f6 0x112c1a18589082e 0x164c2d988ab0db6 0x1b3c36b868d0c2e) (w 0x4f436e86e10da6 0x237c19583e5032e 0x162c45c83ef073e 0xb0c17482e3108e)))) (q (q (q (w 0x43c0248041010e 0x454092806901f2 0x11c01682eb0096 0x10607480db014e) (w 0x12631b812f0ce1 0xb407c810907ca 0x10406d80a7008e 0x12430183e48097)) (q (w 0x11c0168113025e 0x17e02080db014e 0x7bc0f1877d0d09 0x11c0168049035e) (w 0xdc449b80ae80d3 0xfcc47c8458810f 0x17c034808707de 0x2cc02080db014e))) (q (q (w 0x4a401f80e9024e 0x4bc341403f8096 0x8f4320404b8c8a 0xddc23e864709fa) (w 0x86202fc3f3069e 0x17e02f82d5105e 0x81418280b50cfd 0x8f2034c7df06e2)) (q (w 0x1a1433f808783c6 0xfcc1a7837708fa 0x17c097819500d2 0x11c01684730096) (w 0x10407480db014e 0x2154031405f807e 0x60402f830500ea 0x8fa02fc03f0082))))) (q (q (q (q (w 0x18e36e84bb0972 0xf8c0b0816701c5 0x1a60b185270406 0x1b84346861900c5) (w 0x9e4005800d00d2 0x65c30385eb07a6 0x1cd4006806880c7 0x85c031800b0dbe)) (q (w 0x30416180a501f2 0xddc45c893712e2 0x10bc1a7837106ea 0xeec072836a80c7) (w 0x2b403183ef07e6 0x11c016803f00be 0x10407480db014e 0x19240978686807f))) (q (q (w 0x8bc1d781ba80bf 0x17c02580f3098e 0x10401f82110426 0x17a025c0db014e) (w 0x247c1cf8211045e 0x36c053804b03ce 0x12e074803f0082 0x18e342812f0c8d)) (q (w 0x21440bb80ab05d9 0xfbc2aa83f30426 0x36c053806306ee 0x12c074803f0082) (w 0x2a01fc03f0422 0x1062b0842f0c3e 0x12e13880ab06d5 0x17c025822f00c5)))) (q (q (q (w 0xfc0bd80410046 0xe7c1f980db014e 0x5ec24080e907de 0x7540934023807e) (w 0xf940b180f90abe 0x8c1bb806303c6 0x11c01680410092 0x28407480db014e)) (q (w 0x284172803f02f6 0x8e074803f02f6 0xfba01fc8c90431 0x6ec341404982aa) (w 0x7cc17f404b8d0e 0x2a02fc0990b42 0x1e843d180430e9e 0x7cc10b802e80c7))) (q (q (w 0x32402f806300ea 0x8c3d087a30086 0x17c10b8110805f 0x10c064802f0142) (w 0xbe01187a10f46 0xbc2d6805f0015 0x1e843d180430192 0x133410c402f8046)) (q (w 0x1e8c021800b0ed2 0xbe01780230f42 0x8c01785250f45 0xbe0c983fa8047) (w 0x10c08880a30109 0x18e06487a3024e 0xada034c0030015 0x1062042c7fd0c1e)))))) (q (q (q (q (q (w 0xf7c0d6409984aa 0x612052c1ff030a 0x294168824f09de 0x1fe42f5860702d6) (w 0x2961ac820b032e 0x1f2409380c3113d 0x14c38e40ab91de 0xcc02386c50176)) (q (w 0x198c1ec802311d6 0x1de40f540ab8156 0x1ecc06e874105a6 0x4d43318217027a) (w 0x802056c0ab0c86 0x1d0c1bd815705f2 0x2b41a7835907ba 0x198c01982170e8a))) (q (q (w 0x8c10587f9026a 0x198c0f980ab0c86 0x2ae0558643026a 0x190c09885a90cc5) (w 0x2ae05586810266 0x2b638e83a70456 0x6ac16980dd0e81 0x2be2d486430156)) (q (w 0xdec0c988c3040d 0x10c0d240b583ee 0x1e8c2c387a10696 0x201c3a183590e1e) (w 0x1d12021c0af069e 0x2b414e8681042e 0x1c7405586ff0592 0x2b624084750e82)))) (q (q (q (w 0xd0c0ee82390299 0x2134059802700fa 0x24ec1a788eb0c86 0x10c05583d9020e) (w 0x1ce40a284730e82 0x16e436280ad02f6 0x182c0b1855f032e 0x9e023847d02f2)) (q (w 0x60c36d81610461 0x84c1b18367046a 0xb4c3c98605032a 0x9c3a2891d0c86) (w 0x1d0402186630156 0x5ec39c814508e6 0x17ac2dc86c5015a 0x1c74023847d032e))) (q (q (w 0xd3c21a8740804f 0x1bfc05582230b56 0x9e01381970b72 0x1de41d382170d01) (w 0x1b12013c71d004e 0x9c3a1804705ae 0x12fa056c0430cc6 0x8543a28779095e)) (q (w 0x11c36281e30156 0x198c013874306d2 0x2b436d86810086 0x21dc14986fe815b) (w 0x49c32181090016 0x2ec387842f04c2 0x1b1434080ad0166 0x9c3a18369008e))))) (q (q (q (q (w 0x88a056c0430cc6 0xda4055871d074e 0x198c05680270e86 0x4c11040278086) (w 0xec12d40118022 0x6bc01240138072 0x1af40e786c28073 0x11ec0bd403b8d72)) (q (w 0x2ec3f384a88087 0x1cea01dc03b02f2 0x158a056c6fd0486 0xb1419f40af835e) (w 0x6aa060c20b10e2 0x10840e640db85a2 0xc0417a827f001e 0xccc47a82c9081e))) (q (q (w 0x164c07582411076 0x5e4305813d0b46 0x4dc02d400f87ee 0x20414d40e38272) (w 0x3a60f481c281cb 0x9a2052c41f0149 0x1d1c39e87430592 0x5fa079c7030e42)) (q (w 0x1cf4164883b0482 0x41e38187210e8e 0x1c0a084c1890e05 0x1e72087c5ab0816) (w 0x43c3a341119022 0x100c3b2410f8816 0x64438b41138802 0x59422b8444822b)))) (q (q (q (w 0x19fc1738660825f 0x4de23a817a826b 0x1cea09cc1350e4d 0x2a61ac83390152) (w 0x536369829d0dc1 0x23fa0aac8b70d9d 0x55e46d88c505e2 0x58637f839b0ce9)) (q (w 0x53e0a784bd120d 0x1c0a0b2c07302f5 0x12bc39041678da2 0x5820b5c4a70e46) (w 0x5863fc88250f82 0xbb20bbc2ad0ca5 0x1ca20bfc3f10a42 0x9c39440ab8156))) (q (q (w 0x36e1b280da804f 0x2a64a880a91281 0x29601180a50065 0x32a0c1c1e50579) (w 0x6c40d38183048e 0x1b5c0a280c7054a 0x1b6c35a86d90d1a 0x1b820c1c1790f76)) (q (w 0x59c02c40a5814a 0x1c0437e87030576 0x1b4c31686ce80b3 0x64615981858db2) (w 0x51432980d30dbd 0x1b3c014863681a7 0x21c36f40298db2 0x21e36c86dd0ca6)))))))) (q (q (q (q (q (q (q (w 0x58637b81610e09 0xafc11283c102a5 0x7c20a9c2e90342 0x12040bd41a181f2) (w 0x51423e86d8834b 0x157c43381dd00fa 0x213405981a502c6 0x9c0d081a509ba)) (q (w 0x7f405b41a188f2 0x1ea05bc6d5020a 0x4446407b835e 0x26bc49d873e8003) (w 0x31a0d8c14511e2 0x1b72063c1af023e 0x1b6436f84cf08e6 0x9240598182823f))) (q (q (w 0x15c00883a10256 0x1b7412886050532 0x98c08f894b0c32 0x135436c888d081a) (w 0x65c154804712c6 0x182c2a9813d0f66 0x18dc36986d702f2 0x58c293817b00f6)) (q (w 0x9c03d86d508fa 0x58c293848102f6 0x9a08fc1a108f2 0x4a205bc17b016e) (w 0x154c151805701c2 0x40c15340e182c6 0xa240d4813f041a 0x238c150844908a6)))) (q (q (q (w 0x82c2ee868b0d82 0x253407086c3028e 0x11e4013848102f6 0x11c36386bd0d6a) (w 0x47e08f847308fa 0x9dc11586110a01 0x51e0a280c6827f 0x33409380a3115d)) (q (w 0xa6a051c5490016 0x12c4429418390e6 0x157c0238183018e 0xd3c40341a182c6) (w 0x15fa0e6c29b0377 0x31c1f28145042e 0x2cc06481a1039a 0x11ec0bd80a311f6))) (q (q (w 0x28a0e6c1630abe 0x3240d041d5823e 0x5540a641a18166 0x215c48e81b083cb) (w 0x4f43d981a1018e 0x11c0f281630abe 0x75423d817b11f6 0x241a0d0c11f039a)) (q (w 0x3e410b80e70332 0x2a406340e7808e 0x39c09380b3030a 0x4f43d985a3008e) (w 0x31a054c1630abe 0x157c02386d310ae 0x85c0cc40e782c6 0x666073804701f2))))) (q (q (q (q (w 0x49c05980390309 0x2a407382fd0332 0x4f42d1847b02f6 0x17c439f4039812e) (w 0x39c0a28941135e 0x157c09e87b3018e 0x10c02381e502c6 0xe608f81a10072)) (q (w 0x11c06387550085 0x2a636a81630abe 0x1d2201cc46f0072 0x6fc1ac814f0486) (w 0x5aa087c10f0f7e 0xe20b5c1af0ed6 0x153c46c403988ee 0x1b4c36781550306))) (q (q (w 0xe8406d83228307 0x1c0c1fb841f0746 0x1bf437d86f70e02 0x177a06dc1790c16) (w 0x90c1a7800b019a 0x1a630f80690c3e 0x1a40ccc4931015 0x1ec0bd813f01b6)) (q (w 0x4f42c9832f0306 0x1a601381630a4e 0xd642b1800f0159 0x3941ff80f3035e) (w 0x11c03480970182 0x47c0bc85fb004e 0x1ec0bd400f8072 0xb44009809280d3)))) (q (q (q (w 0x6ac111828f07ca 0xbc4137834f06e6 0x52425384ab095a 0x1c040d780c707ee) (w 0x1b3c37e86fb0d1e 0x5e42fd81630abe 0x107410f81bc8027 0x131c13784df05e2)) (q (w 0x8a408880948127 0x16542ff8093095a 0x55c12e81c90316 0x16ac1a783150522) (w 0x1b744b1829b02aa 0x4f43d985930dae 0x82c2ee81790bf6 0x6ec1214093865e))) (q (q (w 0xc0cc800a812b 0x1ec0bd861f012a 0x58c29380130126 0x47c01c8027001e) (w 0x17ec05786ce8027 0x44074409382f2 0xd5c12c8295050e 0x90447a85c10b56)) (q (w 0x1b6436e829b02aa 0x4f43d985930dae 0x460bc860b01d6 0x64c02b83d70381) (w 0x77407c82250252 0xd5c12c885307ca 0xb2408985ab062a 0x4f43d985930486)))))) (q (q (q (q (q (w 0x65c2f581630abe 0x24c07580110182 0x3c2638013012e 0x5e43058027008e) (w 0x18ca007c039023e 0x1d540b489610002 0x1cc393859d02f6 0x1c9436a86950e56)) (q (w 0x5e43058027008e 0xe4007820b0bba 0x3e0c180e48003 0x149c008c07b059d) (w 0x164c000800f02c6 0x47c01c8027027a 0x23643e48916801f 0x164c12586d300fe))) (q (q (w 0x67a009c6cf027a 0x5541a78013016a 0x17ac01386dd0536 0x440134013832e) (w 0x3c00981630a4e 0x60008039023e 0x436a807300d1 0xe401381630a4e)) (q (w 0x1fc10b814c8003 0xbc24f400f820a 0x107400782c3055e 0x11d40bd84d5111a) (w 0x1b4c1418443089a 0x58c2a98027008e 0x82c2ee81790c16 0x3e4b186d90d9e)))) (q (q (q (w 0x9c007807b026d 0x47c23881630a4e 0x1b2000c0010072 0x514070400f8326) (w 0x1b3c4a080e08027 0x584367402f808e 0x1e844d487a28073 0x1af410d808e80d3)) (q (w 0x47c35f83c50d6a 0x1af2036c0470002 0x1b4039c6cb053a 0x402386bf078a) (w 0x1fe237806d823e 0x1af41418659011d 0x1afc35a813d0b66 0x403f80270d72))) (q (q (w 0x10da047c047023e 0x6a410681b312a6 0x5ec097816d01c2 0x11c423a86c311c6) (w 0x5e42fd80470d82 0x1b2c036820b0bba 0x9c35c86b5011e 0x11c08f800100fe)) (q (w 0x6540a280168003 0x1a0c318867f00ba 0x6e4391406d8cea 0x3f40d1407f8cd2) (w 0x32402f408f843a 0xa202fc0690f42 0xf92034c6dd0872 0x1a406381450afe))))) (q (q (q (q (w 0x25c23d847902f6 0x85c0b1855f00be 0xfcc0cd83ee812b 0xd22056c23d069e) (w 0x1804059842d04d6 0x24208885311ca 0x2b400186dd024a 0xf6404a80a703c6)) (q (w 0x2b60b1855f08f2 0x2be36f818f07c9 0x2cc47287990859 0x1b6442981250012) (w 0x157c05781e3015a 0xf64053847902c6 0x22a2056c095042e 0x181c02c80c70d52))) (q (q (w 0xbf40238145032e 0x157c09e85a301ce 0xd7c15640af82c6 0x2bc330873d016b) (w 0x25c23d847902f6 0x404ac095015a 0x1ec4ae80c6815b 0x2be0b185270abe)) (q (w 0x2bc043834f0f99 0x21e240817b0fa2 0x3d40bd80af00d1 0x21c10b805f012e) (w 0x2430083ee80bf 0x107c26a40098242 0x2bc36e86d90dbe 0x1a60bc860b008e)))) (q (q (q (w 0xe7c07681890d01 0xd3c0e283ef1396 0x16447982fd1152 0x17c00480970182) (w 0x65c303813d0b46 0x21c02381790c16 0x17e00080ad0013 0x24fc1bb81250369)) (q (w 0x5cc23d8174810f 0x3e411340ad82fe 0x5ec1c680e701b7 0x25c056839f08f6) (w 0x19ac14084db010e 0x40448940ad8056 0xec32586530cb6 0x39602383ef069e))) (q (q (w 0x3a632980bb0309 0x1f4c234827303ad 0x82c10b80e5077a 0x3a40d78285095a) (w 0x21c2d1866b012e 0x2b409e828109b6 0x17e000805f015b 0x1b7c367841f0c71)) (q (w 0x1992072c6dd0db2 0xbb2074c01d083e 0x15541f984e104d6 0x3241bc87a107de) (w 0x1d2c16f872081d7 0x78c36f40ed8dbe 0x1cfa03ec0c700fa 0x5144a886d901f6))))))) (q (q (q (q (q (q (w 0x2cc06480a700fa 0x5ec05180e711f6 0x157c1ec804708f6 0x21f439f407d82c6) (w 0x28e36c873d107a 0x11ec0bd814701c9 0x157c03e80970146 0x5e42fd860b02c6)) (q (w 0x17c000807d88f2 0x1204034817a8193 0x3f6166821e81cb 0x1e8402488df0b0d) (w 0x1c72024c0eb06f2 0x1b6c3a187450c3a 0x239c0b586de81d7 0x304075809307ee))) (q (q (w 0x18da075c097008e 0x3f637086cf01fa 0x5e42fd860b01d5 0x5ea024c0e50092) (w 0x1cfc0e580f581ea 0x1cec38d86fd0e72 0x82c2ee80490db2 0xbb41f9404981ca)) (q (w 0x8241a781058aaa 0xf2c02580ed03c6 0xf64053803f0082 0x58c293813d0b66) (w 0x28a01fc1970c2e 0x5ec01f809701d6 0x5e42fd860b00d2 0x32401fc04901ca)))) (q (q (q (w 0x242020c05f0002 0x12636786370c32 0x2ec07c805d0519 0x24604b838d02f6) (w 0x24740f68029012d 0x5ec0a280c70dba 0x11e40b1855f08f6 0x7b4249838c8053)) (q (w 0xb7c33f82670cd6 0x149c09e85b308f6 0x11e40cb861702c6 0xa439f871b0db2) (w 0x1b6c0ec88aa8053 0x157c06386dd0dc2 0x29e0cb861702c6 0x1ce439f839b0cfd))) (q (q (w 0x29c0a288570db2 0x11c01e848102f6 0x58c293813d0b66 0xf601481970c2e) (w 0x242c20482cd0561 0x1b6c07e86370506 0x1b7437086d30d9e 0x3264c6817a814f)) (q (w 0xf448e80a7015e 0x4f42c9820b0bba 0x72c06440a78052 0x1c6c37e87390e7e) (w 0xf405386d90e76 0xf6014820b0bba 0x106000805f0082 0x95c06e80bb0ca5))))) (q (q (q (q (w 0x74331405f8d9e 0x4c06e801d8e86 0x5ec0b1855f00be 0x2bc36c405f88ea) (w 0x25c23a817b00be 0x11540f38473069e 0x29e020800108de 0x9ea057c46f0081)) (q (w 0x1b4c36d85cb0c2a 0x9f4179822c81cb 0xbdc27f81ad02fa 0x1d14340871d0202) (w 0x18e421180e501c2 0x15cc0a28063012e 0xe7c23a803902f6 0x82c242846d05ce))) (q (q (w 0x58c293813d0b66 0x5e430581970c2e 0x1edc22c403988e6 0x864031c91f126e) (w 0x34c070801c81cb 0x760b1855f028a 0xe40728097026e 0x190423a80908073)) (q (w 0x19fc06c815300c6 0x1cfc38d839b026a 0x1b6439886fd0e72 0x16cc29386170072) (w 0x11cc09e8163032e 0x29c0208001015e 0x1b7a020c0411296 0x25c0e2806382ee)))) (q (q (q (w 0x1be037817a8123 0x5ea03ac18100e9 0x19c0bd406b80d6 0x25e3ed817a80cf) (w 0x17ca053c8b302f5 0x25cc0bd40af8302 0x3660c0826c81a7 0x122a072c7af02f5)) (q (w 0x6041c640eb8302 0x3f60b8817a81db 0x5ea050c0a102f5 0x6040fe41018632) (w 0x44e3e7817a8223 0xca05bc181016d 0x133406740338046 0x31c0a280a2819f))) (q (q (w 0x1b7c05286dc8147 0xae2052c68d0daa 0x157c06340f581ea 0x1260a281630092) (w 0xcc33080bb05ad 0x18e208fc73d0db2 0x164c083805901d2 0x181c2af87e70c16)) (q (w 0x58c0bc813d0b72 0x1664228037032e 0x11c02c85a90091 0x16600080330046) (w 0x5bc1d382170cfd 0x1cec38d86fd06b2 0x10c02c87270e7a 0x16623c80010066)))))) (q (q (q (q (q (w 0x17ec0b1855f0145 0x164052804302f2 0xa2a051c0010066 0x1c6c39f86fd0592) (w 0x28c393873d0e76 0x11e4000803300b2 0x85c036405988de 0x29648e80588147)) (q (w 0x20f436c88a70145 0x29407580e70092 0x82c2a988250086 0x11c4a5847902c6) (w 0x12602c80010066 0xf92012c2fd0049 0x50c1fc85c70206 0x166063876b028a))) (q (q (w 0x2cc1d280db024d 0x4ec02c81910dc2 0x58c2af80e705fa 0x11e405481790bf6) (w 0xcc21d80490086 0x29c16d40498002 0x239c049405980ce 0x5e430580470182)) (q (w 0x8c079805901ea 0x6940b280270066 0x3240248001026e 0x164024806880b3) (w 0x37400e811e80cf 0x164000803300ce 0x4c31b401d8092 0x19e09e8593079e)))) (q (q (q (w 0x1ec03480dd0121 0x72034c1630a4e 0x3c1bd4093923a 0x19c36c82b902d2) (w 0x3e0198047005e 0xbe08d80f70105 0x4cc3a780cf0cfd 0x38400988f10572)) (q (w 0x24c05b800f005e 0x11c00e81630aa6 0x12401380590002 0x4e0ad8656801f) (w 0x3a00ec2cf001d 0xd6c0a5402f88ee 0x1f2444886ce8093 0x89c4dd89830506))) (q (q (w 0x14c059812701f2 0x1ec04080330da6 0x58c1058527104a 0x7401780270046) (w 0x11f400740598002 0x1b8426886dc80cf 0x85c03d86d50da6 0x185c0078471004e)) (q (w 0xbc0b18527032e 0x7dc4d04081803a 0x20c4c1886702de 0x8c36a86dd0d9e) (w 0x402c800f08e2 0x149c03d80670102 0x74017802702c6 0x3c0168000801f))))) (q (q (q (q (w 0xab40284001808e 0x7623e8040801f 0x1ec3a182ad0cc5 0x1f340d2834f00c6) (w 0x58c29384db0fa2 0x74019800108f2 0x11cc01e803e803b 0x11e400e847d0002)) (q (w 0xbe04a8000803b 0x11bc017807d0001 0x2b4014402f88ee 0xbc23b80011296) (w 0x2600080090053 0x17c09b80690e71 0x740048455069e 0xcc01180010052))) (q (q (w 0xd7c16c40098082 0x1c6c39f839b0272 0xe436c873d0e72 0x65c30b83d9007e) (w 0x58c293813d0b66 0x10401980010052 0xbe16780098012 0x24201cc2cd08b5)) (q (w 0xe431b8439024a 0x409e8593005e 0x7436780290db6 0x37a01fc6dd0da6) (w 0x6541c78239083a 0x198a020c643010a 0x10e4092834f001e 0x1d0438e8041139e)))) (q (q (q (w 0x46403d86ff0e86 0x740638141005e 0x4f42c981970bd6 0x11c0b185270abe) (w 0xfc00080290012 0x3fa007c00908e2 0x113c03b82530aea 0x1b8436d86df0dba)) (q (w 0x3c0cb86170bd6 0x1c72017c0010052 0x1ec3a1874501f6 0x3c0b18527059e) (w 0x11c401780290012 0xe416740098012 0x1b7436786370da6 0x4f42c9801d0db6))) (q (q (w 0xa4004802b015a 0x2ec012400f8002 0x6bc008871d0cc6 0x58c0288527001e) (w 0xac056866b03da 0x40238029003a 0xc9c01e400f8012 0x252c00780010012)) (q (w 0x65431a40098012 0x81c3658043139e 0x17ac1cf82c3045e 0x13c17083ef07e6) (w 0x1b1c20f80470042 0x1b2436180010d6a 0x8ba007c0470012 0x11541f786cb073e))))))))) (q (q (q (q (q (q (q (w 0x240008021009e 0x24364800f008e 0x14fc35c400f808e 0x8bc36587cd0d7a) (w 0x19bc02783ef073e 0x16cc02386c50042 0x1b240078011827a 0x11c00480010d6a)) (q (w 0x14402e8274801f 0x10c35c80870c6a 0x1b0c00084db0056 0x2402386c7001e) (w 0x149c16f86bc803b 0x4f40b186170b66 0x8433786b505c2 0x2400e86cb0002))) (q (q (w 0x76007894b008e 0xb0c02882690d79 0x136c14086b9010e 0x1b1400786c30002) (w 0x960048047003a 0x13c1f7839f053d 0x9436580470042 0x2400e86c50d8e)) (q (w 0x3c4a58001008e 0x1ad200ec477001f 0x7436480010022 0x2562008c0470012) (w 0x440238021009e 0x60008009001e 0x4aa004c39f01b5 0x18b4330400f80d6)))) (q (q (q (w 0x4f2008c6570cb6 0x354150401d8d5e 0x42c00040218e4e 0xa60868000804b) (w 0x2015c2110001 0x84c000402f841e 0xf640780008073 0x201fc8130001)) (q (w 0x2bc00040418ed2 0x16608e8000809f 0x202ec90d0001 0x284000405f81fa) (w 0x19e080800080c7 0x1ca000c8010001 0x23cc38f4069878a 0xe9c113406b8dee))) (q (q (w 0xe409b810e80e7 0x18c0cb85b900a2 0x23417e81c680ef 0x1ca403dc6f90482) (w 0x1dc35f87270e2e 0x6940bc87e70bf6 0x1de031804300a2 0x25c01e800f0015)) (q (w 0x12400e80130166 0x18c0d28051005a 0xf7417e8108801f 0xe4007849d06b2) (w 0x1dc0d280ab00a2 0x1c5a007c0630086 0x17ec007872700f6 0xb40d281790fce))))) (q (q (q (q (w 0x14402180770156 0xe9c2e5400f80c6 0x1c3c38386f50cee 0x1bdc03986748027) (w 0x3e023800e803b 0x172016c35b0075 0x2cc00880c300be 0x168c028802d024e)) (q (w 0x1260d28063027a 0x2cc008c02d0021 0x168c03780e5025a 0x1440d2813d0092) (w 0x314008404980c6 0xfc2d181130166 0x14402481a5027a 0x23bc31e404980c6))) (q (q (w 0xd202fc2cb0cb6 0x2ec05e82650246 0x6242c985b3017e 0x4f42ce81c304be) (w 0x10c17e81cf0e52 0x1c5c34a87250d7e 0x69439386f90482 0x14400784c70092)) (q (w 0xf2a007c04700c6 0xe406982ed0056 0xfbc00483f30aaa 0x44c014800a8013) (w 0xd3c19b80b3024e 0x69403582fd0012 0x4f42d1805100ce 0x18c02181870ef6)))) (q (q (q (w 0x11c0648137001e 0x6c43aa4009859e 0x78404d400f90ae 0x1f6400c4035834e) (w 0x45c3344019830e 0x1d2021c7230e96 0x1260948127003e 0x1c031c1b7009d)) (q (w 0x1960328128800f 0x1fc20a8713029d 0x1443d985a300d2 0xe94160839680cf) (w 0x2fc16381cf05fa 0x195c330865b0cd2 0x4420a864d0ca2 0x1ecc2d985a3005a))) (q (q (w 0x1640054011827a 0x17444e800a80d3 0x144422809e80d7 0x344014809880df) (w 0x741ad805e80e7 0x77c0ae8013044e 0x4f43d985b3022a 0x76022805c8027)) (q (w 0x116023804100d1 0x63448e8277006d 0xde004802b008e 0xac01b808f01d5) (w 0x2402380510072 0xf4022847708de 0x22c201bc04700d2 0x76c395872f0222)))))) (q (q (q (q (q (w 0x4f40cb87b30bd6 0xe40a88501064e 0x1e8401b80270012 0x7d4264404588e2) (w 0x1be202fc537100e 0x8ac007872b01b2 0x4f43d9818d0476 0x1d628081630aa6)) (q (w 0x17a03bc8a50251 0xc0c065405f8072 0xd42f68031048a 0x1674396872f0442) (w 0x1afc38b87550e4e 0x17c0ed87250df2 0x157c2ee803900ee 0x4f40b1820b0f66))) (q (q (w 0x9c0048047008a 0xc602087a1006e 0x63201ac04700d5 0x1c5c17e81890056) (w 0xe402880270df2 0x11c40084045808e 0xf41ff804500ce 0x5e42fd80350116)) (q (w 0xc401c8051027a 0x122008c047006e 0x24008800500ca 0x1d2008c03f000b) (w 0x24012803908de 0x16b4023800500e6 0x93429c40318022 0xd1c11c82f10556)))) (q (q (q (w 0x8cc115834f0832 0xe40c688c1022a 0x4f42d985ad0062 0x11c004807301a2) (w 0x14014802501f2 0x8ac38b40318022 0x23bc06e8501044e 0x1c5c016865a806b)) (q (w 0x11dc009402d844e 0x1440c68035005a 0x9400880310072 0x16023800501f2) (w 0x104c322401188f2 0x8d411580790982 0x57c007802100b6 0x1740c6823b009a))) (q (q (w 0x4f43d9802b0016 0x5e430581630aa6 0x7c40238009004e 0x4423e8039000a) (w 0x12009c00500e2 0x1e1a009c01308e6 0x444260822b091e 0xc11d800f002e)) (q (w 0x58c2a9813d0f66 0x3e0c681790c16 0xfa009c0410025 0x4e002801310ee) (w 0x11c00880630011 0x1200bc0050002 0x11cc007402188fa 0x13c2ea812d00ae))))) (q (q (q (q (w 0x40f880390056 0x240138017000a 0x1c01080470022 0x11c00480110002) (w 0x3e01f8007800a 0x19e432d835b0d39 0x89c2dc87170e46 0x634007874f032e)) (q (w 0x14400380f9004a 0x11c00280130072 0xf448e806e800b 0x2402c80690092) (w 0x7c0118039008e 0x1e00281270252 0x1ab4037891d0091 0x49c0118039008e))) (q (q (w 0x4600e8062801f 0x24003800f0186 0x140938129008e 0x3e0158060800f) (w 0x7c400780c30015 0x4a400f80070002 0x18f2000c005024e 0xcc11386790266)) (q (w 0x4c4477865a800f 0xfc38b8679000e 0x3e4012818d044e 0x1401980390002) (w 0x1604e804e8003 0x1c82003c0690021 0x2e35e865b016a 0x2c02980b902cd)))) (q (q (q (w 0x154c2fd80e307fe 0x4f40b181790b26 0x224161858b061e 0x8942b6815900aa) (w 0x240f8819d123a 0xac02c80570166 0x1a402080510116 0x40938129003e)) (q (w 0x64c00c400f808e 0x191a009c0090a6e 0x6542d1862f022e 0xc0058019027a) (w 0xf2c00981d305ba 0xbc0af800f01da 0x10404e803900a2 0x11c00480690056))) (q (q (w 0x4a400f80570166 0x42001c001024e 0x4a40238009019a 0x12007c003024e) (w 0xc00780d70d5a 0x4a400f80470012 0xf40034003824e 0x49c094801f0006)) (q (w 0x19a2001c009008e 0xec036865b03a2 0x414028834f002a 0x16cc1e5804703da) (w 0xc9c0b18553027a 0x247401280f90012 0x252c00080030072 0x1e01f8002800b))))))) (q (q (q (w 0x195a004c1d10085 0x52c029842b052e 0xe7c1f7834f002a 0xbf44dd82270276) (w 0x16cc2fd83ff0016 0x14409e81790b46 0x15b411b830f008e 0x9400083cb01f2)) (q (w 0xe401f800d000a 0xc01f85490006 0x2c40f980ee800b 0x4ac00d80f10706) (w 0xa40128007018a 0x600080050006 0x24005400588e6 0x16cc05980d100a2))) (q (w 0x1c09e88910b46 0x17c02380050096 0xc01280f90072 0x1d3c01f40058002) (w 0x18001000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h57 h59 h61 h79 h80 h84 h94 h95 h96 h97 h109 h119 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521673 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1469 u30 30) u61 61),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨Z398,Z1860,(R u127 (R u119 Z2852 119) 127),Z3956⟩,⟨Z628,(R u57 Z2080 57),(R u63 Z3235 63),Z4110⟩,⟨Z1129,Z2261,Z3641,Z1129⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1574 u15 15) u32 32),Z2653,Z3880⟩,⟨(R u65 Z449 65),(R u98 Z1943 98),(R u57 Z2920 57),Z4022⟩,⟨(R Z719 u80 80),(R u98 Z2151 98),Z3333,(R Z4131 u109 109)⟩,⟨(R u96 Z1228 96),Z2330,Z3721,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z225 65),Z1763,Z2719,Z3912⟩,⟨(R Z533 u15 15),(R Z2006 u111 111),(R (R Z3012 u114 114) u121 121),Z4042⟩,⟨Z917,Z2211,Z3495,Z4158⟩,⟨Z1341,Z2371,Z3762,Z1341⟩⟩,⟨⟨(R u79 Z328 79),(R u34 Z1801 34),Z2779,Z3934⟩,⟨Z584,Z2051,(R (R Z3119 u123 123) u128 128),Z4064⟩,⟨Z1025,Z2235,Z3582,Z1025⟩,⟨Z1398,Z2453,Z3810,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u94 Z1478 94),Z2597,Z3860⟩,⟨(R Z405 u80 80),Z1872,Z2871,Z3981⟩,⟨(R u79 Z646 79),(R (R Z2114 u97 97) u121 121),(R u63 Z3265 63),Z4115⟩,⟨(R Z1154 u55 55),Z2268,Z3661,(R Z1154 u55 55)⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1666 1) 34),(R Z2671 u20 20),Z3884⟩,⟨Z471,Z1958,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4026⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z2158 98),Z3341,Z4136⟩,⟨(R u57 Z1242 57),Z2335,Z3726,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z237 65),Z1768,(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨(R u79 Z545 79),Z2019,Z3082,Z4048⟩,⟨Z937,(R Z2220 u123 123),Z3536,Z4164⟩,⟨(R Z1363 u59 59),(R Z2377 u109 109),Z3774,(R Z1363 u59 59)⟩⟩,⟨⟨(R u79 Z335 79),(R u34 Z1813 34),(R (R Z2802 u86 86) u114 114),Z3939⟩,⟨Z594,Z2057,Z3177,Z4085⟩,⟨Z1038,Z2242,Z3594,Z1038⟩,⟨(R (R Z1420 u20 20) u32 32),Z2460,Z3823,(R (R Z1420 u20 20) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 (R u94 Z1529 94) 96),(R (R Z2616 u55 55) u59 59),Z3864⟩,⟨(R u1 Z423 1),(R u34 Z1910 34),(R Z2880 u55 55),Z3995⟩,⟨(R Z669 u109 109),(R u34 Z2122 34),(R u63 Z3270 63),Z4120⟩,⟨(R Z1176 u95 95),Z2281,Z3684,(R Z1176 u95 95)⟩⟩,⟨⟨(R u84 Z187 84),(R u98 Z1735 98),(R u84 Z2682 84),Z3896⟩,⟨(R (R Z510 u66 66) u90 90),(R Z1979 u55 55),(R u57 Z2968 57),Z4032⟩,⟨Z790,Z2179,Z3397,Z4141⟩,⟨(R u57 Z1251 57),Z2341,Z3738,(R u57 Z1251 57)⟩⟩,⟨⟨Z261,Z1780,Z2756,Z3923⟩,⟨(R u79 Z556 79),Z2028,(R Z3093 u59 59),Z4054⟩,⟨(R u84 (R u82 Z998 82) 84),Z2224,Z3542,(R u84 (R u82 Z998 82) 84)⟩,⟨(R Z1388 u95 95),(R u63 Z2390 63),Z3791,(R Z1388 u95 95)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1836 98),(R u127 (R u119 Z2837 119) 127),Z3945⟩,⟨(R Z613 u80 80),Z2064,(R Z3198 u61 61),Z4095⟩,⟨Z1063,Z2250,Z3611,Z1063⟩,⟨(R u84 Z1429 84),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3829,(R u84 Z1429 84)⟩⟩⟩,⟨⟨⟨Z113,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u119 Z2626 119),Z3874⟩,⟨(R u65 Z437 65),(R u34 Z1922 34),(R Z2884 u55 55),Z4009⟩,⟨(R Z695 u30 30),(R u34 Z2137 34),Z3325,(R Z4125 u109 109)⟩,⟨(R u96 Z1216 96),(R Z2299 u61 61),Z3707,(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z211 1),Z1746,(R u84 Z2693 84),Z3906⟩,⟨Z520,(R u119 Z1987 119),Z2977,Z4038⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2195 u59 59),Z3456,Z4153⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),Z2367,Z3758,(R (R (R Z1286 u81 81) u90 90) u121 121)⟩⟩,⟨⟨Z306,(R Z1795 u97 97),Z2767,Z3929⟩,⟨Z565,Z2042,Z3112,Z4059⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2229,Z3575,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2435,Z3799,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z363,(R u98 Z1840 98),(R u127 (R u119 Z2846 119) 127),(R Z3951 u109 109)⟩,⟨Z618,(R u57 Z2070 57),(R u94 Z3221 94),Z4105⟩,⟨(R (R Z1074 u81 81) u86 86),Z2256,Z3633,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u84 Z1440 84),Z2511,Z3835,(R u84 Z1440 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1470 u30 30) u61 61),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R Z400 u80 80),Z1866,(R u119 Z2855 119),Z3957⟩,⟨Z637,(R u57 Z2083 57),(R u63 Z3236 63),Z4112⟩,⟨Z1141,Z2262,Z3642,Z1141⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u94 Z1643 94) 96),Z2655,Z3881⟩,⟨(R u65 Z450 65),(R u98 Z1944 98),(R u57 Z2922 57),Z4023⟩,⟨(R u79 Z761 79),(R u98 Z2152 98),Z3335,(R Z4132 u109 109)⟩,⟨Z1235,Z2331,Z3722,Z1235⟩⟩,⟨⟨(R u65 Z231 65),Z1764,(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨(R u79 Z539 79),Z2011,(R (R (R Z3015 u90 90) u114 114) u121 121),Z4044⟩,⟨Z934,(R (R Z2217 u111 111) u123 123),Z3496,Z4160⟩,⟨Z1344,Z2374,Z3763,Z1344⟩⟩,⟨⟨Z330,(R u34 Z1802 34),Z2781,Z3935⟩,⟨Z588,Z2052,(R (R Z3120 u123 123) u128 128),Z4079⟩,⟨Z1027,Z2236,Z3589,Z1027⟩,⟨Z1404,Z2456,Z3813,Z1404⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u94 Z1479 94),Z2598,Z3861⟩,⟨Z406,Z1875,Z2872,Z3983⟩,⟨(R u79 Z647 79),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3266 63),Z4116⟩,⟨(R Z1155 u55 55),Z2270,Z3680,(R Z1155 u55 55)⟩⟩,⟨⟨Z159,(R u34 (R u1 Z1668 1) 34),(R Z2673 u20 20),Z3885⟩,⟨Z472,Z1959,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4028⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z2160 98),Z3349,Z4137⟩,⟨(R u57 Z1245 57),Z2336,Z3733,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z238 65),Z1770,(R Z2751 u125 125),Z3918⟩,⟨(R u79 Z550 79),Z2020,Z3085,Z4049⟩,⟨(R u84 Z952 84),(R (R Z2221 u111 111) u123 123),Z3538,Z4167⟩,⟨(R Z1364 u59 59),(R Z2380 u109 109),Z3784,(R Z1364 u59 59)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1826 98),(R (R Z2804 u86 86) u114 114),Z3941⟩,⟨Z595,Z2059,Z3188,Z4087⟩,⟨Z1039,Z2243,Z3595,Z1039⟩,⟨(R u96 (R u84 Z1425 84) 96),Z2472,Z3826,(R u96 (R u84 Z1425 84) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 (R u94 Z1530 94) 96),(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨(R u1 Z424 1),(R u34 Z1911 34),(R Z2881 u55 55),(R Z3997 u109 109)⟩,⟨Z671,(R u34 Z2125 34),(R u63 Z3272 63),Z4122⟩,⟨Z1182,Z2283,Z3686,Z1182⟩⟩,⟨⟨Z194,(R u98 Z1736 98),Z2690,Z3900⟩,⟨Z512,(R Z1982 u55 55),(R u57 Z2969 57),Z4033⟩,⟨Z792,Z2181,Z3427,Z4145⟩,⟨(R u57 Z1254 57),Z2343,Z3739,(R u57 Z1254 57)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1789,Z2757,Z3924⟩,⟨(R u79 Z557 79),Z2031,(R Z3094 u59 59),(R Z4055 u109 109)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2226,Z3543,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2394 63),Z3792,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1837 98),(R u127 (R u119 Z2840 119) 127),Z3947⟩,⟨(R Z614 u80 80),Z2065,(R (R Z3199 u30 30) u61 61),Z4101⟩,⟨Z1069,Z2252,Z3613,Z1069⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3830,(R u96 (R u84 Z1437 84) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z1566 63),(R Z2644 u123 123),Z3875⟩,⟨(R u65 Z443 65),(R u98 Z1932 98),(R u119 Z2888 119),Z4017⟩,⟨(R u94 Z703 94),Z2140,Z3327,(R Z4127 u109 109)⟩,⟨(R u96 Z1217 96),(R Z2300 u61 61),Z3716,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z212 1),Z1751,Z2700,Z3907⟩,⟨Z522,(R u119 Z1990 119),Z2978,Z4039⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2196 u59 59),Z3458,Z4154⟩,⟨(R u18 Z1290 18),Z2368,Z3759,(R u18 Z1290 18)⟩⟩,⟨⟨Z307,(R Z1796 u97 97),Z2768,(R Z3930 u109 109)⟩,⟨Z571,Z2044,Z3113,Z4060⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2230,Z3577,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2446,Z3800,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z377,Z1852,(R u127 (R u119 Z2847 119) 127),Z3952⟩,⟨Z624,(R u57 Z2074 57),(R u94 Z3222 94),Z4106⟩,⟨(R u18 Z1077 18),Z2257,Z3635,(R u18 Z1077 18)⟩,⟨Z1447,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3837,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1471 u30 30) u61 61),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R Z401 u80 80),Z1867,Z2859,Z3959⟩,⟨Z638,Z2086,(R u63 Z3246 63),Z4113⟩,⟨(R Z1151 u55 55),Z2266,Z3644,(R Z1151 u55 55)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2664,Z3882⟩,⟨(R u65 Z452 65),(R u98 Z1948 98),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4024 u109 109)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z2154 98),Z3337,Z4133⟩,⟨Z1236,Z2332,Z3724,Z1236⟩⟩,⟨⟨(R u65 Z232 65),Z1765,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨(R u79 Z543 79),Z2013,(R (R (R Z3016 u90 90) u114 114) u121 121),Z4045⟩,⟨Z935,(R Z2218 u111 111),Z3517,Z4161⟩,⟨Z1353,Z2375,Z3765,Z1353⟩⟩,⟨⟨(R u79 Z331 79),(R u34 Z1810 34),Z2787,Z3936⟩,⟨Z590,Z2054,(R (R Z3122 u123 123) u128 128),Z4081⟩,⟨Z1032,Z2240,Z3591,Z1032⟩,⟨Z1410,Z2458,Z3816,Z1410⟩⟩⟩,⟨⟨⟨Z88,(R u94 Z1481 94),Z2604,Z3862⟩,⟨(R u1 Z417 1),(R (R Z1903 u97 97) u109 109),Z2873,Z3985⟩,⟨(R u79 Z656 79),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 Z3267 63),Z4118⟩,⟨(R u119 Z1171 119),Z2273,Z3682,(R u119 Z1171 119)⟩⟩,⟨⟨Z172,(R u34 (R u1 Z1669 1) 34),Z2678,Z3886⟩,⟨Z486,Z1962,Z2965,Z4029⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2161 98),Z3392,Z4139⟩,⟨Z1247,Z2338,Z3735,Z1247⟩⟩,⟨⟨(R u65 Z239 65),Z1777,Z2753,Z3920⟩,⟨(R u79 Z551 79),Z2021,Z3086,Z4051⟩,⟨Z963,(R (R Z2222 u111 111) u123 123),Z3539,Z963⟩,⟨(R Z1366 u59 59),(R u63 Z2385 63),Z3787,(R Z1366 u59 59)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1827 98),(R (R Z2805 u86 86) u114 114),Z3943⟩,⟨Z601,Z2060,Z3191,Z4091⟩,⟨Z1043,Z2247,Z3596,Z1043⟩,⟨(R u96 Z1426 96),(R (R Z2482 u111 111) u128 128),Z3827,(R u96 Z1426 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u94 Z1536 94),(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨(R u1 Z426 1),(R u34 Z1916 34),(R Z2882 u55 55),Z3999⟩,⟨Z676,(R u34 Z2128 34),Z3317,Z4123⟩,⟨Z1192,Z2289,Z3697,Z1192⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1739 98),(R u84 Z2691 84),Z3901⟩,⟨Z515,(R Z1983 u55 55),(R u57 Z2971 57),Z4034⟩,⟨Z795,(R Z2191 u59 59),Z3432,Z4149⟩,⟨Z1273,Z2345,Z3741,Z1273⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1792,Z2761,Z3926⟩,⟨Z558,Z2039,(R Z3096 u59 59),Z4056⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2227,Z3572,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2396 63),Z3794,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z349,(R u98 Z1838 98),(R u127 (R u119 Z2841 119) 127),Z3949⟩,⟨(R Z616 u80 80),(R u57 Z2067 57),(R (R Z3200 u30 30) u61 61),Z4103⟩,⟨(R (R Z1070 u81 81) u86 86),Z2254,Z3620,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R Z2487 u80 80) u128 128),Z3831,(R u96 (R u84 Z1438 84) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z1568 63),Z2647,Z3876⟩,⟨(R u65 Z446 65),(R u98 Z1936 98),(R u119 Z2891 119),Z4018⟩,⟨Z704,(R u98 Z2145 98),Z3328,(R Z4128 u109 109)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z2302 u61 61),Z3718,(R u96 (R u84 Z1225 84) 96)⟩⟩,⟨⟨(R u1 Z213 1),Z1752,Z2707,(R Z3908 u109 109)⟩,⟨Z528,(R u119 Z1994 119),Z2991,(R Z4040 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2200,Z3488,Z4156⟩,⟨(R u18 Z1297 18),Z2369,Z3760,(R u18 Z1297 18)⟩⟩,⟨⟨Z310,Z1799,Z2776,Z3931⟩,⟨Z573,Z2045,Z3117,Z4061⟩,⟨(R u84 Z1021 84),Z2232,Z3578,(R u84 Z1021 84)⟩,⟨Z1394,Z2448,Z3803,Z1394⟩⟩,⟨⟨Z378,Z1854,(R u127 (R u119 Z2849 119) 127),Z3953⟩,⟨Z625,(R u57 Z2076 57),(R u94 Z3223 94),Z4108⟩,⟨(R u18 Z1083 18),Z2258,Z3637,(R u18 Z1083 18)⟩,⟨Z1459,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3840,Z1459⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1473 u61 61),Z2594,Z3858⟩,⟨(R Z403 u80 80),Z1868,Z2870,Z3960⟩,⟨(R u79 Z645 79),(R (R Z2112 u97 97) u109 109),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4114 u109 109)⟩,⟨(R Z1153 u55 55),Z2267,Z3651,(R Z1153 u55 55)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1663 1) 34),(R Z2670 u20 20),Z3883⟩,⟨Z460,(R u98 Z1949 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4025⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z2157 98),Z3339,Z4135⟩,⟨(R u57 Z1239 57),Z2333,Z3725,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z233 65),Z1766,(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨(R u79 Z544 79),Z2016,Z3071,Z4046⟩,⟨Z936,(R (R Z2219 u111 111) u123 123),Z3525,Z4163⟩,⟨Z1355,(R Z2376 u109 109),Z3773,Z1355⟩⟩,⟨⟨(R u79 Z334 79),(R u34 Z1811 34),Z2793,Z3938⟩,⟨Z593,Z2055,(R Z3123 u128 128),(R Z4083 u109 109)⟩,⟨Z1037,Z2241,Z3593,Z1037⟩,⟨(R (R Z1415 u20 20) u32 32),Z2459,Z3817,(R (R Z1415 u20 20) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3863⟩,⟨(R u1 Z420 1),Z1905,Z2878,Z3993⟩,⟨(R u79 Z658 79),Z2117,(R u63 Z3269 63),Z4119⟩,⟨(R u119 Z1174 119),Z2277,Z3683,(R u119 Z1174 119)⟩⟩,⟨⟨(R u84 Z175 84),(R u34 (R Z1729 u2 2) 34),Z2681,Z3895⟩,⟨(R (R Z509 u66 66) u90 90),Z1965,(R u57 Z2966 57),Z4030⟩,⟨Z788,Z2170,Z3395,Z4140⟩,⟨(R u57 Z1248 57),Z2339,Z3737,(R u57 Z1248 57)⟩⟩,⟨⟨Z249,Z1779,Z2755,Z3922⟩,⟨(R u79 Z555 79),Z2025,(R Z3092 u59 59),Z4053⟩,⟨(R u84 (R u82 Z997 82) 84),Z2223,Z3540,(R u84 (R u82 Z997 82) 84)⟩,⟨(R Z1367 u59 59),(R u63 Z2388 63),Z3789,(R Z1367 u59 59)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1828 98),(R u127 (R u119 Z2834 119) 127),Z3944⟩,⟨(R Z612 u80 80),Z2063,Z3194,Z4093⟩,⟨Z1044,Z2249,Z3608,Z1044⟩,⟨(R u96 Z1427 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3828,(R u96 Z1427 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 (R u94 Z1542 94) 96),Z2623,Z3873⟩,⟨(R u65 Z434 65),(R u34 Z1917 34),(R Z2883 u55 55),Z4005⟩,⟨(R Z694 u30 30),(R u34 Z2134 34),Z3318,(R Z4124 u109 109)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z2297 u61 61),Z3704,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨(R u1 Z207 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u84 Z2692 84),Z3902⟩,⟨Z516,(R Z1984 u55 55),(R u57 Z2972 57),Z4036⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2193 u59 59),Z3437,Z4151⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),Z2348,Z3756,(R (R (R Z1285 u81 81) u90 90) u121 121)⟩⟩,⟨⟨Z300,(R Z1794 u97 97),Z2762,Z3928⟩,⟨Z562,Z2041,Z3111,Z4057⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2228,Z3574,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R Z1391 u123 123),(R u63 Z2399 63),Z3795,(R Z1391 u123 123)⟩⟩,⟨⟨Z353,(R u98 Z1839 98),(R u127 (R u119 Z2843 119) 127),Z3950⟩,⟨(R Z617 u80 80),Z2068,(R (R Z3201 u30 30) u61 61),(R Z4104 u109 109)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2255,Z3632,(R (R Z1072 u81 81) u86 86)⟩,⟨(R u96 Z1439 96),(R u57 Z2499 57),Z3833,(R u96 Z1439 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z1571 63),Z2652,Z3879⟩,⟨(R u65 Z447 65),(R u98 Z1942 98),(R Z2911 u128 128),Z4020⟩,⟨(R u94 Z716 94),(R u98 Z2148 98),Z3331,(R Z4129 u109 109)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2329,Z3719,(R u96 (R u84 Z1226 84) 96)⟩⟩,⟨⟨(R u65 Z221 65),Z1754,Z2710,Z3909⟩,⟨Z532,(R u119 Z2003 119),Z3003,Z4041⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2205,Z3489,Z4157⟩,⟨(R u18 Z1303 18),Z2370,Z3761,(R u18 Z1303 18)⟩⟩,⟨⟨Z319,(R u34 Z1800 34),Z2778,Z3932⟩,⟨Z579,Z2046,(R (R Z3118 u123 123) u128 128),Z4063⟩,⟨Z1023,Z2233,Z3579,Z1023⟩,⟨Z1397,Z2450,Z3806,Z1397⟩⟩,⟨⟨Z383,Z1855,(R u127 (R u119 Z2850 119) 127),Z3955⟩,⟨Z627,Z2077,(R (R Z3224 u125 125) u128 128),Z4109⟩,⟨(R u18 Z1089 18),Z2259,Z3639,(R u18 Z1089 18)⟩,⟨Z1464,(R u34 (R u18 Z2551 18) 34),Z3847,Z1464⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
