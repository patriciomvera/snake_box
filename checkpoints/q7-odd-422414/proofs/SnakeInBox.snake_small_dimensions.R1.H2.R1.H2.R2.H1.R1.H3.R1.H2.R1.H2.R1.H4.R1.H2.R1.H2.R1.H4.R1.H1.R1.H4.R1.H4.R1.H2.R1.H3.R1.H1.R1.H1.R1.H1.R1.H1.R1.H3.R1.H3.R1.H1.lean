import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2541437 : Store4 := (node (node (node (node (node (lf 90119) (lf 1532059) (lf 16175169744) (lf 1835104)) (node (lf 113811198697611) (lf 8707854109071898132620) (lf 3293443) (lf 113811198697611)) (node (lf 102815008776339) (lf 14497235094) (lf 3309923) (lf 102815008776339)) (node (lf 58827831861259) (lf 1892455) (lf 102264782405656) (lf 58827831861259))) (node (node (lf 13355901063) (lf 1679561) (lf 68727597867123) (lf 136354877866086)) (node (lf 3422773267) (lf 53331750412361) (lf 3522845) (lf 3422773267)) (node (lf 10671571086) (lf 15101272217) (lf 3457393) (lf 10671571086)) (node (lf 1433647) (lf 66528037642343) (lf 126454307012636) (lf 1433647))) (node (node (lf 10403045515) (lf 7047028807) (lf 1693423836756508760) (lf 10403045515)) (node (lf 30238650327059) (lf 123709085556881) (lf 3506485) (lf 30238650327059)) (node (lf 1368103) (lf 123709890928797) (lf 3539321) (lf 1368103)) (node (lf 63225610018867) (lf 1925227) (lf 136350046027806) (lf 63225610018867))) (node (node (lf 43432789794827) (lf 113263389532298) (lf 16980484317) (lf 43432789794827)) (node (lf 1253401) (lf 7852433491) (lf 3260741) (lf 1253401)) (node (lf 1035927981531652230) (lf 106390194929471084095471648) (lf 85771570872336) (lf 1035927981531652230)) (node (lf 12282290327) (lf 13429788193594314162220) (lf 1523770) (lf 12282290327)))) (node (node (node (lf 1204363) (lf 2072763) (lf 1666395641519816786) (lf 1982578)) (node (lf 6420178585566483398790) (lf 12322848423038629232654) (lf 3449251) (lf 6420178585566483398790)) (node (lf 10478164982626875818004) (lf 1777753) (lf 3457383) (lf 10478164982626875818004)) (node (lf 129204227498123) (lf 1612345848116068390) (lf 126454038577176) (lf 129204227498123))) (node (node (lf 92919001391241) (lf 1630279) (lf 68727597867061) (lf 138554169589866)) (node (lf 10403111059) (lf 62128917192777) (lf 3490079) (lf 10403111059)) (node (lf 18144022470673) (lf 123709622493337) (lf 3391859) (lf 18144022470673)) (node (lf 11142112670088899674126) (lf 66528037642313) (lf 136349911810076) (lf 11142112670088899674126))) (node (node (lf 13624369291) (lf 15638012103) (lf 2072811) (lf 13624369291)) (node (lf 87421443301511) (lf 132505178546321) (lf 3473719) (lf 87421443301511)) (node (lf 56628540203047) (lf 139103053717661) (lf 3391869) (lf 56628540203047)) (node (lf 63225610002451) (lf 1630362445917274154) (lf 1425454) (lf 63225610002451))) (node (node (lf 81605370723237347941498886) (lf 6241755211) (lf 778303) (lf 81605370723237347941498886)) (node (lf 10268893321) (lf 16443416787) (lf 3359055) (lf 10268893321)) (node (lf 1384615) (lf 123709823844560) (lf 113259361976336) (lf 1384615)) (node (lf 2039991) (lf 130307900154029) (lf 131953878499386) (lf 2039991)))) (node (node (node (lf 4764852231) (lf 138550948757660) (lf 16443662547) (lf 128657893703776)) (node (lf 82209907429036952849072136) (lf 113813078204559) (lf 3383707) (lf 82209907429036952849072136)) (node (lf 1302559) (lf 53332287234073) (lf 3457387) (lf 1302559)) (node (lf 1053944578930204810) (lf 128108608413863) (lf 136349643374616) (lf 1053944578930204810))) (node (node (lf 1138699) (lf 15503794375) (lf 139104933028053) (lf 136355683172466)) (node (lf 14161240211) (lf 114912858316945) (lf 3326245) (lf 14161240211)) (node (lf 53328528793617) (lf 9150593986187708924056) (lf 3277173) (lf 53328528793617)) (node (lf 11745443982) (lf 136905372803303) (lf 102265185058846) (lf 11745443982))) (node (node (lf 86321394720907) (lf 14027399305) (lf 1925307) (lf 86321394720907)) (node (lf 100615985488019) (lf 63227623530515) (lf 3391803) (lf 100615985488019)) (node (lf 96218610196615) (lf 1135030266232406172) (lf 3359103) (lf 96218610196615)) (node (lf 7852171315) (lf 1062978719843958954) (lf 1490998) (lf 7852171315))) (node (node (lf 87420906365063) (lf 14027432139) (lf 8658067553) (lf 87420906365063)) (node (lf 32437673631771) (lf 16443482325) (lf 3342675) (lf 32437673631771)) (node (lf 15637749897) (lf 1859683) (lf 128652524994576) (lf 15637749897)) (node (lf 136351657033880) (lf 1974385) (lf 1687630) (lf 136351657033880)))) (node (node (node (lf 10134610055) (lf 4228309039) (lf 16309182643) (lf 138553498501216)) (node (lf 114358941221000) (lf 114363102445710) (lf 3408153) (lf 114358941221000)) (node (lf 86441664369572614550798350) (lf 16711885013) (lf 3285391) (lf 86441664369572614550798350)) (node (lf 11611234445) (lf 1044962122311188646) (lf 102265050841116) (lf 11611234445))) (node (node (lf 5033385995) (lf 15503777927) (lf 66528306077785) (lf 5033385995)) (node (lf 116558434312338) (lf 132506252353743) (lf 3440943) (lf 116558434312338)) (node (lf 53328528744465) (lf 68725987057741) (lf 3424633) (lf 53328528744465)) (node (lf 62125695688745) (lf 136905372803241) (lf 126454441230366) (lf 62125695688745))) (node (node (lf 25840603766799) (lf 1663051) (lf 1711438235534524524) (lf 25840603766799)) (node (lf 10671546503) (lf 16309182611) (lf 3350935) (lf 10671546503)) (node (lf 127005875298439) (lf 6375989279) (lf 3473791) (lf 127005875298439)) (node (lf 1396149973036711958) (lf 62129722712109) (lf 131953610063926) (lf 1396149973036711958))) (node (node (lf 113810124972175) (lf 15906513101) (lf 3162371) (lf 113810124972175)) (node (lf 87421711769747) (lf 14564253847) (lf 3440993) (lf 87421711769747)) (node (lf 58827831877675) (lf 133606435250403) (lf 138548129792016) (lf 58827831877675)) (node (lf 1414164371814563866) (lf 13577380161132188794928) (lf 131955220676686) (lf 1414164371814563866))))) (node (node (node (node (lf 141838208024582) (lf 12550824091) (lf 16175136976) (lf 1884262)) (node (lf 96217938911367) (lf 1695823) (lf 3326211) (lf 96217938911367)) (node (lf 102815008776331) (lf 118761350283414) (lf 3342691) (lf 102815008776331)) (node (lf 10994736881380184383498) (lf 57731273482279) (lf 113259898847256) (lf 10994736881380184383498))) (node (node (lf 13356032135) (lf 1745097) (lf 66528306159701) (lf 138553901154406)) (node (lf 5570256915) (lf 62128917192783) (lf 3408159) (lf 5570256915)) (node (lf 10671538318) (lf 16711885001) (lf 3482023) (lf 10671538318)) (node (lf 26941189349391) (lf 62129454243913) (lf 128653330300956) (lf 26941189349391))) (node (node (lf 11476787339) (lf 7047159881) (lf 16712016089) (lf 11476787339)) (node (lf 30238650327047) (lf 132505178579089) (lf 3359031) (lf 30238650327047)) (node (lf 30239724216359) (lf 139103322218701) (lf 3187075) (lf 30239724216359)) (node (lf 63225475784723) (lf 59930565173291) (lf 138549069316126) (lf 63225475784723))) (node (node (lf 25840603750407) (lf 128656552321162) (lf 2072813) (lf 25840603750407)) (node (lf 48929945346057) (lf 6241853525) (lf 3293509) (lf 48929945346057)) (node (lf 1384489) (lf 106390194929471083827036192) (lf 86871082516496) (lf 1384489)) (node (lf 100617260679318) (lf 139104396091627) (lf 123157785346106) (lf 100617260679318)))) (node (node (node (lf 9799024774) (lf 1417373) (lf 1666395641519816754) (lf 2031736)) (node (lf 7600770206283894702214) (lf 114912858300615) (lf 3482023) (lf 7600770206283894702214)) (node (lf 10478164982626875817996) (lf 66526963769429) (lf 3178857) (lf 10478164982626875817996)) (node (lf 102816082649227) (lf 1612345298024710182) (lf 128653061865496) (lf 102816082649227))) (node (node (lf 110511187435657) (lf 1468216364308684806) (lf 13724936103172250435636) (lf 133057014022256)) (node (lf 12013723795) (lf 62128917192721) (lf 3522847) (lf 12013723795)) (node (lf 53328528793629) (lf 136904298930377) (lf 3424627) (lf 53328528793629)) (node (lf 11142112670088899641358) (lf 66528037642281) (lf 138548935098396) (lf 11142112670088899641358))) (node (node (lf 13624500363) (lf 13490512009) (lf 2072763) (lf 13624500363)) (node (lf 10671562903) (lf 132506252353681) (lf 3506487) (lf 10671562903)) (node (lf 56628003266567) (lf 139103053652125) (lf 3416479) (lf 56628003266567)) (node (lf 133602945163411) (lf 1630361895557480490) (lf 136351119769646) (lf 133602945163411))) (node (node (lf 87420906365067) (lf 7315497035) (lf 210015311609918) (lf 87420906365067)) (node (lf 14563877001) (lf 14295916693) (lf 3457359) (lf 14563877001)) (node (lf 15637749927) (lf 15101296856) (lf 1179664) (lf 15637749927)) (node (lf 1384601) (lf 132507057627309) (lf 133053390143546) (lf 1384601)))) (node (node (node (lf 4764917767) (lf 4228341815) (lf 134706483716307) (lf 131956428636256)) (node (lf 79724123619464) (lf 114363102478534) (lf 3244303) (lf 79724123619464)) (node (lf 18144022454295) (lf 66526963769369) (lf 3178861) (lf 18144022454295)) (node (lf 3288703019) (lf 127008828350631) (lf 138548666662936) (lf 3288703019))) (node (node (lf 2885804043) (lf 13490512007) (lf 138554908754132) (lf 138555109113976)) (node (lf 15944596496403) (lf 123709085573321) (lf 3309867) (lf 15944596496403)) (node (lf 18143888220177) (lf 1810525) (lf 3252619) (lf 18143888220177)) (node (lf 11745411214) (lf 132506789404873) (lf 113260301500446) (lf 11745411214))) (node (node (lf 95117487743115) (lf 15638143177) (lf 138554707361978) (lf 95117487743115)) (node (lf 10671546515) (lf 185823102918674) (lf 3440955) (lf 10671546515)) (node (lf 127005338443943) (lf 1135028616360984732) (lf 3383707) (lf 127005338443943)) (node (lf 1387172460461703188) (lf 1941613) (lf 123157516910646) (lf 1387172460461703188))) (node (node (lf 96216999387271) (lf 14832738507) (lf 8658034801) (lf 96216999387271)) (node (lf 32437673615379) (lf 14832803989) (lf 3318163) (lf 32437673615379)) (node (lf 1400875) (lf 63229100089443) (lf 131951059927056) (lf 1400875)) (node (lf 1531963) (lf 62129722695729) (lf 123159127523406) (lf 1531963)))) (node (node (node (lf 11208351879) (lf 4228309023) (lf 133605898215603) (lf 128658296356966)) (node (lf 1204243) (lf 113813011087502) (lf 3490073) (lf 1204243)) (node (lf 86441664369572614550765582) (lf 14564368537) (lf 3375473) (lf 86441664369572614550765582)) (node (lf 1417357) (lf 127558852591782) (lf 113260167282716) (lf 1417357))) (node (node (lf 9597722763) (lf 1035941177416278150) (lf 13872528070710125199448) (lf 9597722763)) (node (lf 1237015) (lf 123709085573265) (lf 3457327) (lf 1237015)) (node (lf 160532187676712) (lf 68725987057693) (lf 3449251) (lf 160532187676712)) (node (lf 62125695688721) (lf 1080992019110232232) (lf 128653464518686) (lf 62125695688721))) (node (node (lf 43432789811215) (lf 129206509478091) (lf 1711438235534524508) (lf 43432789811215)) (node (lf 12282224791) (lf 133055135768722) (lf 3547567) (lf 12282224791)) (node (lf 819750800968704134) (lf 1843297) (lf 3506559) (lf 819750800968704134)) (node (lf 1396149973036613654) (lf 68726792478765) (lf 136351656640566) (lf 1396149973036613654))) (node (node (lf 113811198713999) (lf 14027432077) (lf 3187075) (lf 113811198713999)) (node (lf 87421711769739) (lf 14161600663) (lf 3490145) (lf 87421711769739)) (node (lf 32438747488267) (lf 15705358563) (lf 85772107743256) (lf 32438747488267)) (node (lf 11584834533905444192282) (lf 13577380161131920359472) (lf 133054732320846) (lf 11584834533905444192282))))) (node (node (node (node (lf 1138823) (lf 1532077) (lf 132506990739664) (lf 1917034)) (node (lf 113810124955783) (lf 12322848423588720623630) (lf 3350935) (lf 113810124955783)) (node (lf 837755303000948874) (lf 14497136790) (lf 3359079) (lf 837755303000948874)) (node (lf 96218878664843) (lf 1612345848116297798) (lf 1245208) (lf 96218878664843))) (node (node (lf 13745036271623) (lf 1745101) (lf 66528306159669) (lf 131957099724906)) (node (lf 5570453523) (lf 53331750412305) (lf 3440927) (lf 5570453523)) (node (lf 87421510402190) (lf 16711884953) (lf 3539313) (lf 87421510402190)) (node (lf 25841409253391) (lf 66527500755017) (lf 131951865233436) (lf 25841409253391))) (node (node (lf 13624270987) (lf 14027399367) (lf 136905574121688) (lf 13624270987)) (node (lf 87421443301523) (lf 132506252353737) (lf 3408183) (lf 87421443301523)) (node (lf 56628540153895) (lf 123709890863261) (lf 3219847) (lf 56628540153895)) (node (lf 32439284424723) (lf 1630362445917470794) (lf 100067235512366) (lf 32439284424723))) (node (node (lf 43432789794823) (lf 1679437) (lf 1056863) (lf 43432789794823)) (node (lf 10330573015638421454868) (lf 14564368595) (lf 3342661) (lf 10330573015638421454868)) (node (lf 7046766631) (lf 106390194929469984315408416) (lf 100065222246416) (lf 7046766631)) (node (lf 1499305) (lf 132507057873101) (lf 126456320278586) (lf 1499305)))) (node (node (node (lf 1105927) (lf 2072749) (lf 1666395641519685682) (lf 2064508)) (node (lf 7600842263877932630150) (lf 114912858300559) (lf 3514795) (lf 7600842263877932630150)) (node (lf 14832345243) (lf 53332287332377) (lf 3342697) (lf 14832345243)) (node (lf 129204361715851) (lf 128108608643271) (lf 131951596797976) (lf 129204361715851))) (node (node (lf 900812294115631238) (lf 1468229558448218118) (lf 139104933028083) (lf 136355548954736)) (node (lf 14161207443) (lf 123709085573325) (lf 3178789) (lf 14161207443)) (node (lf 18144022437905) (lf 123709622395033) (lf 3473779) (lf 18144022437905)) (node (lf 11142112669538808283150) (lf 13282160193960348811304) (lf 95668115193886) (lf 11142112669538808283150))) (node (node (lf 15944059559947) (lf 14564335817) (lf 1990891) (lf 15944059559947)) (node (lf 10268893319) (lf 8855378520966094717072) (lf 3522871) (lf 10268893319)) (node (lf 56628540137479) (lf 1135030266232471756) (lf 3441021) (lf 56628540137479)) (node (lf 102266796662930) (lf 15772442827) (lf 102266795671606) (lf 102266796662930))) (node (node (lf 96216999387275) (lf 7315529805) (lf 8658067577) (lf 96216999387275)) (node (lf 972861642219094152) (lf 14832836821) (lf 3490127) (lf 972861642219094152)) (node (lf 1384585) (lf 15101296848) (lf 123154966773776) (lf 1384585)) (node (lf 2039977) (lf 1135037413930401964) (lf 136351925076026) (lf 2039977)))) (node (node (node (lf 9597689991) (lf 4228341807) (lf 16309313747) (lf 133055940280416)) (node (lf 936828446616682632) (lf 936862535504150670) (lf 3490065) (lf 936828446616682632)) (node (lf 17044242358287) (lf 66526426767385) (lf 3244397) (lf 17044242358287)) (node (lf 7315267629) (lf 127558852821190) (lf 86871887822876) (lf 7315267629))) (node (node (lf 5033287691) (lf 15503843527) (lf 138555110105300) (lf 5033287691)) (node (lf 29139004497941) (lf 132505178595529) (lf 3359023) (lf 29139004497941)) (node (lf 53328528777241) (lf 68725987057749) (lf 3375481) (lf 53328528777241)) (node (lf 96218677297294) (lf 132506789404841) (lf 1294366) (lf 96218677297294))) (node (node (lf 112710479093899) (lf 14564270217) (lf 2072701) (lf 112710479093899)) (node (lf 12282159251) (lf 16309199059) (lf 3473723) (lf 12282159251)) (node (lf 127005875314855) (lf 6510338127) (lf 3408255) (lf 127005875314855)) (node (lf 30239992635415) (lf 68727060930667) (lf 126456051843126) (lf 30239992635415))) (node (node (lf 113809185431687) (lf 15906480331) (lf 8658034785) (lf 113809185431687)) (node (lf 32437673615371) (lf 14564352199) (lf 3375457) (lf 32437673615371)) (node (lf 32438747504683) (lf 194620672491619) (lf 133050571571216) (lf 32438747504683)) (node (lf 1414164371814629418) (lf 13577380161132188991568) (lf 126457662455886) (lf 1414164371814629418)))) (node (node (node (lf 13355835527) (lf 4228243487) (lf 1099011914909499570) (lf 131956831289446)) (node (lf 3422740499) (lf 1712209) (lf 3522841) (lf 3422740499)) (node (lf 86441664369572064459407374) (lf 15101272265) (lf 3408241) (lf 86441664369572064459407374)) (node (lf 1941677) (lf 127008761233574) (lf 1277980) (lf 1941677))) (node (node (lf 10403029131) (lf 1646665) (lf 1693423836756607080) (lf 10403029131)) (node (lf 30238650343447) (lf 132505178595473) (lf 3506479) (lf 30238650343447)) (node (lf 1417385) (lf 68725718556701) (lf 3473785) (lf 1417385)) (node (lf 1466419) (lf 1117020816129196200) (lf 131951999451166) (lf 1466419))) (node (node (lf 43433863553039) (lf 113813212455051) (lf 1711438235534458972) (lf 43433863553039)) (node (lf 12282159239) (lf 5973385299) (lf 3178821) (lf 12282159239)) (node (lf 1035923583082487942) (lf 106390194929471084095537232) (lf 3539327) (lf 1035923583082487942)) (node (lf 11437260579116744491030) (lf 68727060930637) (lf 138550679928886) (lf 11437260579116744491030))) (node (node (lf 96217938911371) (lf 15906611405) (lf 3195139) (lf 96217938911371)) (node (lf 102815008792731) (lf 14497235142) (lf 3514795) (lf 102815008792731)) (node (lf 58827831894059) (lf 16242229475) (lf 86871619387416) (lf 58827831894059)) (node (lf 12550758555) (lf 132506990739664) (lf 136353267253326) (lf 12550758555))))) (node (node (node (node (lf 1204359) (lf 1532061) (lf 1990771) (lf 1966192)) (node (lf 113811198828687) (lf 12322848423588720590862) (lf 3416479) (lf 113811198828687)) (node (lf 1286173) (lf 14094483606) (lf 3424615) (lf 1286173)) (node (lf 129204361732267) (lf 1612345848116297766) (lf 123155503644696) (lf 129204361732267))) (node (node (lf 40133852274697) (lf 14228750536) (lf 68727597867093) (lf 136355146301546)) (node (lf 10134659219) (lf 62127843434513) (lf 3473695) (lf 10134659219)) (node (lf 18144022470681) (lf 136904298930389) (lf 3359091) (lf 18144022470681)) (node (lf 11142112670088899674150) (lf 66527500754985) (lf 133051376877596) (lf 11142112670088899674150))) (node (node (lf 11476885643) (lf 14564270279) (lf 2072819) (lf 11476885643)) (node (lf 10268893331) (lf 123709085524113) (lf 3424567) (lf 10268893331)) (node (lf 30239724199943) (lf 139103322218653) (lf 3375485) (lf 30239724199943)) (node (lf 63225878470707) (lf 1630362445917470762) (lf 102266258800686) (lf 63225878470707))) (node (node (lf 43433863667727) (lf 5436448843) (lf 1056831) (lf 43433863667727)) (node (lf 10330573015638421454856) (lf 14832804051) (lf 3211591) (lf 10330573015638421454856)) (node (lf 7046832169) (lf 123709890961617) (lf 102264245534736) (lf 7046832169)) (node (lf 1499289) (lf 132507057873069) (lf 128655343566906) (lf 1499289)))) (node (node (node (lf 2617368583) (lf 2072733) (lf 1666395090623021106) (lf 126458870415456)) (node (lf 82209907429036952849072140) (lf 114912858267791) (lf 3547567) (lf 82209907429036952849072140)) (node (lf 990878240020267148) (lf 66526963769417) (lf 3391851) (lf 990878240020267148)) (node (lf 837765199746654346) (lf 128108608643239) (lf 133051108442136) (lf 837765199746654346))) (node (node (lf 900812294652502150) (lf 13893181639) (lf 136905641320661) (lf 138554572243056)) (node (lf 12013756563) (lf 132505178595533) (lf 3309861) (lf 12013756563)) (node (lf 53328528793625) (lf 136904298930329) (lf 3539315) (lf 53328528793625)) (node (lf 11745444006) (lf 13282196226605859799080) (lf 100066161770526) (lf 11745444006))) (node (node (lf 24740957921293) (lf 15638077641) (lf 1990843) (lf 24740957921293)) (node (lf 12282175639) (lf 1728595) (lf 3359035) (lf 12282175639)) (node (lf 100617059377319) (lf 1135030266232471708) (lf 3539325) (lf 100617059377319)) (node (lf 133053390676114) (lf 15772246187) (lf 113261912113206) (lf 133053390676114))) (node (node (lf 113809185431691) (lf 7315628109) (lf 8658067569) (lf 113809185431691)) (node (lf 1269787) (lf 16443449557) (lf 3162451) (lf 1269787)) (node (lf 1908905) (lf 15101264080) (lf 126453501706256) (lf 1908905)) (node (lf 2039961) (lf 1135039063399170220) (lf 138550948364346) (lf 2039961)))) (node (node (node (lf 13355786375) (lf 4228341791) (lf 16309313715) (lf 136354475212896)) (node (lf 114358941237388) (lf 114363102478478) (lf 3522833) (lf 114358941237388)) (node (lf 86441664369572614550798358) (lf 15101272277) (lf 3342701) (lf 86441664369572614550798358)) (node (lf 1417387) (lf 127558852821158) (lf 100066027552796) (lf 1417387))) (node (node (lf 2885902347) (lf 13893165191) (lf 2039929) (lf 2885902347)) (node (lf 46731190542357) (lf 114912858284177) (lf 3408175) (lf 46731190542357)) (node (lf 53328528777233) (lf 53332555767837) (lf 3408249) (lf 53328528777233)) (node (lf 62125695688749) (lf 136905372803273) (lf 123155906297886) (lf 62125695688749))) (node (node (lf 1171471) (lf 15638012041) (lf 14020102025498824900700) (lf 1171471)) (node (lf 100615985488007) (lf 14295916691) (lf 3522875) (lf 100615985488007)) (node (lf 127005875364007) (lf 6510338079) (lf 3441023) (lf 127005875364007)) (node (lf 1396149973036711974) (lf 62129722712141) (lf 128655075131446) (lf 1396149973036711974))) (node (node (lf 96217938927759) (lf 14832771277) (lf 8657969249) (lf 96217938927759)) (node (lf 10404224881745549475850) (lf 14564352151) (lf 3408225) (lf 10404224881745549475850)) (node (lf 58827026571307) (lf 194621209362531) (lf 136349106503696) (lf 58827026571307)) (node (lf 1414164371814629402) (lf 13577380161132188991536) (lf 128656685744206) (lf 1414164371814629402)))) (node (node (node (lf 11208417415) (lf 178126521466952) (lf 2007157) (lf 133056342933606)) (node (lf 5570224147) (lf 53331750412365) (lf 3244315) (lf 5570224147)) (node (lf 10671571094) (lf 16711950553) (lf 3441009) (lf 10671571094)) (node (lf 15906218125) (lf 1908841) (lf 123155772080156) (lf 15906218125))) (node (node (lf 13624254603) (lf 5973286983) (lf 1693423836756607064) (lf 13624254603)) (node (lf 30238247673863) (lf 132506252353741) (lf 3522863) (lf 30238247673863)) (node (lf 1409192) (lf 139103322218709) (lf 3506553) (lf 1409192)) (node (lf 32439284441139) (lf 1117024664621220008) (lf 133051511095326) (lf 32439284441139))) (node (node (lf 25840603750411) (lf 129206509461643) (lf 16980549853) (lf 25840603750411)) (node (lf 6715326495144419672198) (lf 6241820755) (lf 3227973) (lf 6715326495144419672198)) (node (lf 1035927981128999046) (lf 106390194929471084095537184) (lf 83572547584016) (lf 1035927981128999046)) (node (lf 12282388631) (lf 68727060930605) (lf 113262180548666) (lf 12282388631))) (node (node (lf 113810124955787) (lf 14832738445) (lf 3227907) (lf 113810124955787)) (node (lf 102814874558603) (lf 118761350283414) (lf 3162467) (lf 102814874558603)) (node (lf 58827026554891) (lf 16242262243) (lf 100065759117336) (lf 58827026554891)) (node (lf 1532075) (lf 16175169768) (lf 138552290541646) (lf 1532075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6a231ac24d044d 0x154c282463780b2 0x18e629d84b88a0b 0x18ee30783a10c2d) (w 0x163231ec3130b11 0x18fe31686130626 0x18f6310863d0c1d 0x147a320c53b0a71)) (q (w 0x12d228fc5390a76 0x14ec27c44b58aa6 0xe8421d44f98a72 0x12442a8846a8c87) (w 0x191e2a985348c8b 0x1542324c55309e9 0x11ac27a864b8aa6 0x133a327c3630c9b))) (q (q (w 0x13cc25746518aa6 0x194e10f813b09c6 0xe2c32ac48b0a11 0x192e32585348caf) (w 0x191c261465988d6 0x196e0b583be8c8f 0x18d232ec0190531 0x198614c865f84e2)) (q (w 0x198e2a885530a35 0xac615882b7044d 0x12aa15bc25d044d 0x13f424a44ab891e) (w 0x19960a481a6892b 0x11aa25ac4b50a35 0x12a4246855b8ab6 0x12ec29184a68ccf)))) (q (q (q (w 0xaac09c83628cd3 0x1986330829a8cd7 0xd5e30083570b69 0xef2336c17d0351) (w 0xa4a337c2490722 0x10a422c467184ba 0x934182467388da 0x147c1fb4675848a)) (q (w 0x19de1ea83a10882 0x8ec33cc2af044d 0xf8c1fe467b848a 0x19f615c836e87c7) (w 0x48a33fc0cb023d 0x21c09046818196 0x1a1603e800a8d07 0x13ea343c20f0b85))) (q (q (w 0x148c27544fb89fa 0x1a26162836e89d7 0x131a276c4fd09d9 0x84c2d8468b8912) (w 0x1a3e2a584d08d1b 0xd0c19f82b3044d 0xa4a348c36b06de 0xc841b54693846a)) (q (w 0x155e2ab846a8d2b 0xab41b646978912 0xcb419482270686 0xcfc11346998d22) (w 0x7ac09f469b8686 0x1a7e0ab81ae8d3b 0x1a86005807f0be1 0x17ca351c48b0975))))) (q (q (q (q (w 0x89a352c00b00fe 0x154c26146a7855a 0x76c24684ca8d53 0x123c29246ab8952) (w 0x148c2ac46ad87f6 0x6ac25dc46b0976 0x1ac624784be8d5f 0x6140d846b38356)) (q (w 0x1ad62a58548830b 0x48235bc48d0951 0x1aee08186b980fe 0x6c235ec2050d39) (w 0x123425e46bf810e 0x87a246c4a90356 0x83409f44a989ba 0x4ec24284b08d83))) (q (q (w 0x12c603e8120890b 0x2a062c0c5023d 0x1312361c1030202 0x7740fb86c58d1e) (w 0x13d42a984e88d8f 0x8d414c44e9850e 0x10b621684448d93 0x1b2e14384eb094d)) (q (w 0x1b36238846d0c2d 0x89a31cc639098d 0x1b3e1b6829304e6 0x85c2e346d1855a) (w 0x8542d845c78b5a 0xe222e3c5c7043a 0xdcc2dd46d38742 0x1b5e1b986108dab)))) (q (q (q (w 0x100a0c5c18b0361 0xfa41e8467b8cf6 0xc021f4c25b030e 0x1b6e18d86d985ae) (w 0x10041ff824f0779 0x1b7e333811a8dbb 0x1b8612682530805 0xfba290c48b0a41)) (q (w 0x147c22043ef84f2 0x5f40fc451f87ea 0x1b9609e81f08dc7 0x149a295c53b0a55) (w 0x9e41f645278aa6 0x180a2a9c40307fe 0x1102373c5d10292 0x12242a646e98a6a))) (q (q (w 0x147a29cc53908b6 0x147e23283d50742 0x6b2375c6b50a6d 0x150c23c46ed8c72) (w 0x4ec00184ad0ddf 0x1bce0bb817f0de3 0x170237ac313087d 0x152c29446f78842)) (q (w 0x1be60be81ac8a53 0xa37bc6f70b85 0x12da23cc47b08f2 0x172a23dc4d10a96) (w 0x17c237dc5ed02fa 0x76a37ec60106aa 0xad411346ff8292 0x11a40e381fa8e03)))))) (q (q (q (q (q (w 0x1c160a481ac8e07 0xe2a247c48f09ad 0x19442a344d78292 0x1c1e04281228ca3) (w 0x75a384c3a10881 0x10c09046c58d8a 0x11a4382470b808e 0x148e29185108e0b)) (q (w 0x65c0d8470d89aa 0x1c460e381f68e1f 0xf1a287c54b0a1d 0x7d2386c1f90e1a) (w 0x12d40d44713891e 0xa0c04286a0896b 0x150c27746a18dfa 0x1c5621085fe89df))) (q (q (w 0x1c2238bc2550131 0x5040ed470988ca 0x1c6e1ea845c8e33 0xc041178317044d) (w 0x8bc182471d860e 0xf541fc471f863a 0x141e29d85068e43 0xa6a29dc16902b9)) (q (w 0xbb41134723846a 0x9dc33a83010e4b 0x1ca604382968e4f 0xc02395c22f0525) (w 0xf0c1fb472d848e 0x89a1e1c1a7070e 0xc1a397c317063a 0x18e40d34731846e)))) (q (q (q (w 0xcac113463983b6 0x1cd639783048e67 0x111239bc2e7044d 0xe0c1e347398866) (w 0x12dc28883f7034e 0x1244243848b0a36 0x7e426784d109aa 0x5f4234846507aa)) (q (w 0xfde35985408707 0xc04243c0b1023d 0x133e234870c896f 0x146c25c85090785) (w 0x132424884890916 0xe840ed84c3098e 0xf0e0a4846908ca 0x1226222816f0775))) (q (q (w 0x1a9a1e1c1bb0785 0x6741f7448b8566 0x5241fb870887df 0x1ab425f43f788d2) (w 0x12fe29d81e28923 0x1372261c06b012d 0x134610f80030dde 0x2dc0598027004a)) (q (w 0x9609980e501ce 0x9e0df81c50de1 0x2de18082e706d5 0x89a072c1bb07ed) (w 0x1ac09040e7858a 0xdbc13b836a89bb 0x144605481228a13 0x9341b546a78242))))) (q (q (q (q (w 0x8941a846ad86da 0xaac1b1434f869e 0x1ace024829a86a3 0xc1a377c07f0245) (w 0x1642b247098e5a 0xb041b6470d8b8a 0x11ac325843e8e5b 0xd7a39dc4210c97)) (q (w 0x9141cd473d8c9a 0xc7c180473f849e 0x5c125802e8e83 0xec4201424b82da) (w 0xcb419482268e87 0x1cce19387328e8b 0xf42073c2bf01cd 0x93432f822704f2))) (q (q (w 0x85c07881168e8f 0x157c094857a8e93 0x25c00a802e8e97 0x8d418340158132) (w 0x12402082968e9b 0xb60b6802c8e9f 0x1d461d182a907e9 0x131e0ec8697098d)) (q (w 0xfd234bc667022d 0xa841b147538546 0x1d5e2aa846a8eab 0x15562a4854b0aa9) (w 0x1162272c4e5043d 0x86c2e247598a8e 0x1544324835c8b8b 0x11ac2aa845c8aa3)))) (q (q (q (w 0x1926247855c8aab 0x13320fdc46b03f6 0x8418044cd89b6 0x74149402185fa) (w 0x6414d475b852e 0x152c2a4845c8ebb 0x152e26681dc8a93 0x1d7e010823b05f9)) (q (w 0x12223b0c30905f9 0xc7c1b44763863e 0x1d9613e836c86d3 0xe12331c66308d5) (w 0x137c10f47678742 0xe5432d839c89bf 0x1da61d884448cb7 0x87a3b5c29d06d9))) (q (q (w 0x5941d744e389c6 0x1d7a0b2c3850716 0x1544235476d863e 0x7dc324846a8aa3) (w 0x17162e285ac8c93 0xd823b7c13d0db9 0xbb41b7464d8c9a 0x8d417e477186da)) (q (w 0x1dd602081228ee7 0x1a841ab4777823e 0x190e23986428d43 0x1bd236dc0c70db5) (w 0x11dc33546f588ea 0xd4623b83508cd7 0x1b42363c2130d8d 0x120400146d18442))))))) (q (q (q (q (q (q (w 0x120e24180028903 0xa23ec47d0005 0x12b409d400388fe 0x4ee257813a88ff) (w 0x87a0e9c4c103a5 0x1574235421f89c2 0x11ae2ac846a895b 0x125a24dc4fd0935)) (q (w 0x136c24e449789b6 0x128626d84a0893b 0x11f2257c54309fd 0x14cc001447d8a8a) (w 0x130629984de8007 0x120210fc519043d 0x13cc271448189e6 0x120e26c848289b7))) (q (q (w 0x1b8a26cc16b0cdd 0xef420144df842a 0x10041f6c3ed027a 0x138e13e840089c3) (w 0x762279c66307f1 0x11413144fd899a 0x146614c829309ff 0x43a299c42f0ed1)) (q (w 0xc5c1b545438076 0x43c05380b88a8b 0xd1439640a7823e 0x156600381048173) (w 0x13ca2aac3d50aa9 0xb6418344f387aa 0x19be11c83068abb 0x1b8e3ab86b508b5)))) (q (q (q (w 0x2a3bcc3a10879 0x14e421f477b8036 0x1df620f84088a73 0x48a3bfc0710245) (w 0xf7432947818176 0x198c1fa43dd87be 0x198e1ea83f487bf 0xc1a3c1c32706d5)) (q (w 0xa8c2a84785803a 0x1e1e06583008aa3 0xd261a4834b044d 0x1b8a1a5c4850a2d) (w 0xf5422b45178842 0xbf405682da8dc7 0x1e2e1188789860a 0xe523c6c42108b5))) (q (q (w 0xff2118c2310766 0xb4a3c7c249048a 0x1e462058409014a 0xf12337c0dd0cdd) (w 0x1b8a134c26f04d2 0x9241cb46e38842 0x8e41824793873a 0x8ce11982268f2b)) (q (w 0xf8e126825307c5 0x15143cbc0e706d9 0x88c12287888a8b 0x1e2e111878a8f33) (w 0x19323cdc0d90609 0x8c0ad479d8546 0x78a011c397072a 0x35c0ac81cf839e))))) (q (q (q (q (w 0x197e172865e8f3f 0x89a3d0c3b7044d 0x1ce23d1c3230632 0xec43b487a585e2) (w 0xbb413b86348f4f 0x88c1db87388c6b 0xf961f283fc8f53 0x24604880e30235)) (q (w 0x38e111824f0e71 0x111439cc39f0711 0x1eb634d836a8f57 0x47a1f2c0e707c9) (w 0xa8c33147af81de 0x1ece199836a8f63 0xe523dac0790241 0x34c36c47b7846a))) (q (q (w 0x34c07c811e8db3 0x8dc32e83048f73 0x88c21884888cbb 0x1eee037829a8863) (w 0x102420781d10855 0x88c117878883a3 0x13e627c835e8857 0xe1a3dec2cf060d)) (q (w 0xa5a1d3c3a7028a 0x8a41c247bf84b2 0x1f0e00d815a8f83 0xc023e2c2730e49) (w 0xff23e3c2d901aa 0xabc1d8869304ea 0x1f2e12d82928f93 0x1072157c2af0e01)))) (q (q (q (w 0x1c0618081df83be 0xc02395c2b50e55 0x13fc14c47cd85b2 0x48227fc2350d26) (w 0x1f4614d87cf8092 0x8843e9c22f0a31 0x100413a83ec8fab 0x1cde139873687db)) (q (w 0x1dca3ebc2e505b5 0x1f6611a8305015a 0x1f6e05880a90e99 0x1f761ca82530cb5) (w 0x47a3efc48b06d9 0x1cbc1b747e181a2 0x1f9634d836c8fc7 0x88412383e30a31))) (q (q (w 0x1f9e178822687c7 0x1fa61b582e70ebd 0xdbc1b6832b0d35 0x1fae18e869a8657) (w 0xff23f6c48f03f1 0x1cca3f7c22704fa 0x5bc1df47f1855a 0x48a3fac2530fe7)) (q (w 0x109c1ee47f780f2 0x2b400547f98852 0x13a41ae47fb803e 0xc14172866089d3) (w 0xf723fec731046e 0x48a1eec3a90756 0x20414b47ff81b2 0x3cc07a84829003)))))) (q (q (q (q (q (w 0xd141a0822681eb 0x1ce03981b29007 0xa6a402c3170915 0xf9439948078102) (w 0x9c41314809864e 0x203615d836c9017 0x52407c20b027d 0x5c604c817104ae)) (q (w 0xc1212bc16b02bd 0x6ba408c123003a 0x81409f481382a6 0x205e09b8594902b) (w 0x194626f86510e35 0x206611b80750531 0x111240dc507070d 0x10cc24447a58f4a))) (q (q (w 0xbf43fd8304903b 0x207e22183bc8ff7 0x6aa410c1ed027d 0x124623484650922) (w 0x19e6149872b0cf1 0x12d6390817d0969 0x208e1ab80870df9 0xc12381c1730e05)) (q (w 0x8dc39888258fae 0x20a6055800a904f 0x642415c0d906ad 0x6cc0d8815f027a) (w 0xa62416c1b1008e 0x197c182480b9016 0x48c1ab465f8532 0xf6c22c482f9046)))) (q (q (q (w 0x20ce07d81209063 0x2c09080470361 0x208c417882b01a6 0x91c11d482386ae) (w 0x20be18383011057 0x2a3e8c07f0fa1 0x20de06c883581a6 0x48c08f87db0d41)) (q (w 0x8d41ab87d1106e 0x5ac0ad48398dfa 0x12fa0adc395073a 0x47c3508085015e) (w 0x208c1ab80db0246 0x181a41dc8390dfa 0x5bc305840301ca 0xcdc26840e583da))) (q (q (w 0x161413280bf009a 0x1e8c0ed808f06ca 0x1a2c24a84fb064a 0xe8c25c84bd0c16) (w 0x6ec24881ab07ee 0x52423484650556 0x100a047c309026e 0x3940478607103e)) (q (w 0xc04117828f0612 0x3e4058859d060e 0x20dc04d856b023e 0x15c03f86a100f2) (w 0x172430086fd06ae 0x174441c86031046 0xf9c108408f9076 0x6ec224860701cb))))) (q (q (q (q (w 0x24c1b8856b07a2 0x1f44114824b0716 0x1c140d5817d0c0a 0x124023803d01f6) (w 0x195435185e10242 0x48c05d81db0992 0x7e219bc14908d2 0xfba0d1c4690346)) (q (w 0x18141e8844901ca 0x11a40d181a702fa 0x8a41c583710bc2 0x1a3c19b874f0fa2) (w 0x132426286a30caa 0x17240a4846903b6 0x3ec07781230176 0x3960908049008e))) (q (q (w 0x3920d1c47b03f1 0x36406588370d86 0x174404781230242 0xd5c41c86031076) (w 0x184a047c6fd1046 0xb9418240e58c76 0x18e219bc2370e62 0x1b140fb435788d2)) (q (w 0xe8e069811e86cb 0x1cfa1fbc2350739 0x8d40ad447b8282 0x125629d81ce8923) (w 0x159a25cc3730811 0x14a420644bd8376 0x69e35881a6881b 0x1d32264c1c703ad)))) (q (q (q (w 0x18e611a87230cbe 0x197e17282f50cc1 0xc12350c2350735 0xff61fe878f04a6) (w 0x94e12982490609 0xc1c180801d1055 0x125400d81ce8d8b 0x6c00e839c892b)) (q (w 0xb5c17683008dfb 0x88433a87d28e0b 0x1bae37584588e7f 0xa623a7c1490c1d) (w 0xad615a84030492 0x1e3e1b783410915 0x207e30484210c19 0x136026804f0de1))) (q (q (w 0x158a027c3730815 0x15a2411c05d00ce 0x208e41185b300b2 0x16ba25dc4bb0359) (w 0x1b7a415c21d0432 0x524357483980ce 0x1d3e3a785d28d5f 0x17a42de80f10b49)) (q (w 0x20f615182849077 0x12b23a9c4770ea5 0x20c09147138e26 0x84e10985d0907f) (w 0x1a342d748418bc2 0x79c10288408d1b 0x1043bd48438d3a 0x17323bdc1b1035e)))))))) (q (q (q (q (q (q (q (w 0x1712422c21b042e 0x211434645c59056 0x20ae17382da8d1b 0x57227cc4f9087d) (w 0x1f82423c01b010e 0xe5a424c1e3015e 0x5a40d7437986f2 0xa9415585f89097)) (q (w 0x213e36185e2909b 0x48a337c66f0d89 0x55c046485181b6 0x1d3442348538d8a) (w 0x215610a85c8908f 0x4d42cc48578bc2 0x55c42b48598b02 0x21440b488470d8a))) (q (q (w 0x2c05880af03c6 0xc4c2bd46c581b6 0xc4c2c248478b52 0x1dd4362485b8c16) (w 0x94c1de46c581b6 0x1dd6073840284a7 0x1b1606d86c5023d 0x1c1c09184190cdd)) (q (w 0x1b1400381e3039e 0x6c091485d81b6 0x1b1636280db10ba 0x20fe41f87770015) (w 0x20fa342c0830d09 0x6ba41fc00b01b2 0x7c091485d832e 0x21860b4815e90bf)))) (q (q (q (w 0x218e0d881af0106 0x210205fc0bf0049 0x7f40d848418d8a 0xe8a432c8410242) (w 0x1a1443243a38202 0x89a342c8410746 0x1c4005486585ae 0x2094337407180d6)) (q (w 0x40c0058085003a 0xb9422782da8cdf 0x48c00e8307060a 0x1742433c3a301b2) (w 0x1832434c5c90432 0x17ea435c59d0676 0x10842ba486d8e2a 0x119c27c45758af2))) (q (q (w 0x219c42044f988d2 0xdac284835290cf 0x47c06d886890df 0xe8c433800b0206) (w 0x1752342c6851082 0x20c3ff484186e6 0x219e0ff884a8fff 0x21c6102884b027d)) (q (w 0x88c1a941fd83fa 0x21ac30048738442 0x21de43986ac90eb 0x205243cc30906d5) (w 0x21a6434887b90ce 0x89a039c15100e5 0xdf20a8c2c1058e 0x2a43ec3d1089a))))) (q (q (q (q (w 0xd8203ac06f00ea 0x10c0c8487f8546 0x5a409e884b0366 0x22061d883fe9097) (w 0x21ba441c2c9044d 0x8ea442c36b05e2 0x221e16d8789000e 0xf7e23783d507bd)) (q (w 0xf1a221c4430fe9 0x4d42be488982fa 0x83409f859503d6 0x18ca445c4550d0e) (w 0x1b36366861908ea 0x195e1b9865708d5 0x1b72446c24f077d 0x78442e46dd833a))) (q (q (w 0x89c173813f0602 0xc241b585090426 0x82c1068872911f 0xc241b5888f027e) (w 0x224636285c0911f 0x16dc449c3130af9 0x223c0f488910d8a 0x794109821703e6)) (q (w 0x34442446c58426 0xdac12787e69093 0xb323f3c36f0a12 0x1d7a447c223044a) (w 0x6ba124c2fd0492 0x1b142e448918086 0x6ca10ac843042a 0x1d1434446c59122)))) (q (q (q (w 0xb2c41148918442 0xee42a948958572 0x2016402836c912f 0x21122e7c0670b9d) (w 0x2c4415484590d2 0x1c8623787209057 0x1c6a3c6c46d0f19 0x9343cc471b88de)) (q (w 0xf8e12683e28f33 0x1b4243fc47710fd 0x1c3cf46d1844a 0x1ec623b87b08f3f) (w 0x225a328c46f0ca1 0x11b439d4897827a 0x154623b85508e77 0x1ba2429c01b10a5))) (q (q (w 0x11dc3a8489988e6 0xc8e191842a8ea3 0x21fa41ec3551079 0x11cc371487f86aa) (w 0x15461aa85508dc7 0x16aa25ac46f0969 0x1e1244dc6190256 0xdcc1c347858032)) (q (w 0x227e0028558913b 0x6c2450c1e5027d 0x55c42e43cf879e 0x229611d83049147) (w 0x1b760f286dd1141 0x171c45088a30426 0x228e10981f30d0a 0x6740cb869f0edd)))))) (q (q (q (q (q (w 0x84c0f488a28d3f 0x228e0f482128edf 0x13de27b86b50e35 0xefa3f0c0f90fc1) (w 0x22823c9c3970f26 0x22a610988a7832e 0x6ba455c197027d 0xccc3b548a99152)) (q (w 0x66c18e80148ed7 0xa9c2db8563060a 0xdb2456c29d0546 0x1d1c1e888af8f8a) (w 0xc5c2e183d50b76 0xc140cb820d063a 0x203c2ca48b187a6 0x22c42db8363026a))) (q (q (w 0x11a423388ad07ea 0x13ec29e8521042a 0x8a41c383710a7e 0x50429a85050712) (w 0x16f445185c10742 0x7840ab85b90ede 0x53c09f88430afa 0x22b610b82131152)) (q (w 0x6c41ea81870b75 0x158c445807b0b86 0x11a4233866b06c6 0x85c3b785bd042a) (w 0x222c45885b69117 0x13ec29e852107ea 0x8a41c383710a7e 0x50429a85050712)))) (q (q (q (w 0x4fc421857d03c2 0x110445685b3029e 0x16e43b785bd0742 0x119c10988a902ae) (w 0x85c45185c1042a 0x83443b87c49117 0xdb4149836f101e 0x6c40cc80969163)) (q (w 0x16dc335856300f6 0x16cc445829d1162 0x210c2be813f115a 0x14fc27d814f08d2) (w 0x14d428283890452 0x50410a84670882 0x16f445185c10742 0x22a40ab85b90ede))) (q (q (w 0x18ca0a7c2170426 0x20ca0ccc6230742 0x1a140a7421380fa 0xa9c2f9414f90aa) (w 0x1dc09142158ada 0x187c1d08630842f 0x14fe226837a8713 0x2282318c07d0245)) (q (w 0x16c4434866b840a 0x7a434f476f829e 0x1a7e3b788451142 0x1a7c2e2866b0b8d) (w 0xc4c19d84f88b8b 0x171e1a2872e89f3 0x18aa174c2e90865 0x153a219c62f0842))))) (q (q (q (q (w 0x10842ed44a18942 0x210e434868c8d3f 0x42405980b50099 0x104005404d8216) (w 0xc1c12387248167 0x6405941098602 0x1c960dd85628217 0x76228bc46d0a2d)) (q (w 0x68c0d44845838e 0x1f663ec800a8347 0x23a42ac31f06dd 0x3c42ce486986de) (w 0x1234451c1191117 0x22a61d88022891b 0x22b60a782190b99 0x22c60a08173035d))) (q (q (w 0x22ce11382e70041 0x157a45ac20d1041 0x132245bc137026a 0x118c1ff44c9829e) (w 0x4b4097856c88c7 0x69e0d384ac9173 0x22ee2ed81490c41 0x11aa45ec2bd0805)) (q (w 0x192245fc14f08de 0xbbc21a4649829e 0x48400c811e9183 0x231610e876e9187) (w 0x175c463c1490c35 0x2212464c1ab0cda 0x222222fc36b08be 0xa9c279488587aa)))) (q (q (q (w 0x67c04b44f388de 0x196632c843c9197 0x139226dc33509b5 0x1d52466c339066a) (w 0xce426d4755861e 0x233e280837689b7 0x1efa468c0f90189 0x6340d847bf80ae)) (q (w 0x62e036818a91a7 0x6c21e3c523078d 0x3ec26e48d58102 0x1fb63f684ac91af) (w 0x54246cc2bb06dd 0x236e1b7836b0682 0xdba46ec0b90e8a 0x30c23c48df82a2))) (q (q (w 0x1d16156874491c3 0x191212bc01b04ad 0x5040d748e3829e 0xede1db877491cb) (w 0x1c423bac7830f2d 0xca40a84711829e 0xeba3c1c36b06da 0xe2e1c3838b0482)) (q (w 0x1004370827d044d 0x6b408a81dc875f 0x238606088e08dc3 0x5ec0a38143004d) (w 0x5f438948e782ea 0x6e43fc4713829e 0xd960a7836491d3 0xdb41b783450e65))))))) (q (q (q (q (q (q (w 0x18c02f848091d7 0xebe17683ae91db 0x100420183eb0f41 0x1e86161888287d7) (w 0x6ba441c17d03e9 0xf82477c6c50322 0xb24201434b8696 0x14341c542c98766)) (q (w 0xece3df83c88717 0xdb4160873306d5 0x68e0be81a28a1b 0x3de001849f01ed) (w 0x127e08d86690359 0x2202334c1b30b91 0xa8c2b94733833a 0x184a3dfc84d0ad2))) (q (q (w 0xa942f8484d88de 0x100a478c363054b 0x16ba1dcc2bd0772 0x19c08d45cf8b9e) (w 0x1bee37d862691e7 0x19221eec3dd07f5 0xbcc07648f5838e 0xf542fc40ed85da)) (q (w 0x6742a942f38bee 0x6741ff48f787fe 0x23ee095859891f3 0x46247ec1491139) (w 0x22d431348ff81e2 0x4c42b049018c52 0x1c942de49038256 0x11dc238862e8e4b)))) (q (q (q (w 0x226e44d85c2920b 0x241e2f4817d0c49 0x205e48188170ac5 0x240e2ef80670b61) (w 0x15a225ec4bd0bd1 0x228a484c5f90376 0x4a42cf46678cce 0x159c07885609217)) (q (w 0xe6a486c83b0376 0x24461cf890f8282 0x244e097812b0af5 0x244c2be81350b29) (w 0x2456151864e9227 0x24625584970121 0x22dc2bd81390ac1 0x164c1898632892f))) (q (q (w 0x22de43a873c8af7 0x245e09881390af9 0x245c2b1812f0abd 0x246617985fe922f) (w 0x246e2c181350b35 0x24762c681350b49 0xbce2ff82f308b9 0x247e2b581bb0c0d)) (q (w 0x23c62b5885b11e1 0x24860f082fb0739 0x15aa177c2ef0839 0x9d4200492380b2) (w 0x1cfc20a865a84eb 0x1cfe226874d046a 0x22de09f820b116d 0xbc12582550609))))) (q (q (q (q (w 0x248e491811a84ab 0x249606a80dd0015 0x22da493c8230dbd 0x384462885b06b6) (w 0xf4242dc1e9025e 0xffc1c78093008a 0x4fc029818907ce 0x89c16b83068313)) (q (w 0x10041ff82c309b2 0x624005813f07ce 0x6260ac82c904aa 0x956317873b0c55) (w 0xb0e2fd873b0bfd 0xb5e2f7817d0c51 0x1eea26cc8390bf1 0x1e2c32d47bb84be))) (q (q (w 0x2a45bc2350fba 0x216a0e7c1cf02b2 0x8a43de485b83ca 0xb0c2fe47bd8176) (w 0x95612a862c8587 0xc12494c2c30546 0x1914374492b846a 0xc1c12383308dd3)) (q (w 0xe84374492d8602 0x24c611a8660925f 0x216c499c1e50d81 0x794407485b8b6a) (w 0x24de0f6880e926b 0x24e609e83b50aa5 0x20ec2b980590345 0x68e46285e90c4a)))) (q (q (q (w 0xf7a1eec3dd07f1 0x216c2c243f98742 0x216e3a4859c9077 0x181a41dc1e71075) (w 0x3ec35c493b8e36 0x63e385818e8d73 0x1dfa385c06b0f9d 0x1c442840d781ae)) (q (w 0x24742a8891a8f9f 0xe4c17748518e7a 0xe62177c307125a 0x1f6c00543998836) (w 0x156420dc041011a 0x36c08f81230082 0x246e49a883b0342 0x576003815d1091))) (q (q (w 0x48c48ec0410209 0x24b60ae80db023e 0x20ec0d089351236 0x944017491b83ca) (w 0x2122017c093012e 0x72c16c87c705de 0x79c1ad80db0f9e 0x25e41d891b03d2)) (q (w 0x246c04b815d0f9d 0x25e0f2883b0342 0x17b42cc842109f1 0x53c2c085ef0bd6) (w 0x73c07d811e84a3 0x48a177c7e101b6 0x106e06d811f0836 0x125409144f98f3e)))))) (q (q (q (q (q (w 0x2a0aec0db02ba 0x216412840d181a2 0x6242294251829e 0x1ac06887cf1092) (w 0xbbc108819b005e 0x25c0f281e903ce 0x57448d883b01ae 0x20ec04b81e50342)) (q (w 0x35e3f087ce81a3 0xc24161892909d1 0x1f6c18383010452 0x15c43a815d0162) (w 0x36c3e7811f0246 0x246c06880d704a2 0x79c0f481e5012e 0x25e41d835b0342))) (q (q (w 0x1bf40f182030249 0x53c0fb40d182b2 0x7de0a781f881af 0x19b20fac14f03e9) (w 0xd543aa41f9829e 0x9460a784b48407 0xeda161c14f1145 0x86435742ef8446)) (q (w 0xede486872486ab 0x23220fdc14f03f5 0xd6441c4495829e 0x13a60a787ec896b) (w 0x1b82048c12d0121 0x11b41ee4581843a 0x136099804c87bb 0x2112054c0a90215)))) (q (q (q (w 0x11d4101410b829e 0x19b60a788828407 0x12d2071c24d01c5 0x40c005424d843a) (w 0x36c1d1811f01a2 0x9f413b840481a3 0x47c3378122880b 0x1fc00544b58746)) (q (w 0x1e1400e88248cdf 0x36c25a80968d5f 0x25e04b844f1076 0x572129c1e504a5) (w 0x24cc04b415d83ca 0x17cc45e856c812f 0x15c225ac06700b2 0x1b860be89070376))) (q (q (w 0x1bf6251868f03ee 0x1eba390c7210bcd 0x10404647558176 0x1ba439d81988f5f) (w 0x158609685608f9f 0x185430c88750a2d 0x1d2c2be47db8c2e 0x170c09385aa8e97)) (q (w 0x16f409385a48fdb 0x1d260938748904b 0x15863a581270ac1 0xca61b583290f2d) (w 0x1ebe09187af023d 0x5241cc2a704a1 0x181238bc36f0e2e 0x1f3c1c4483b8e26))))) (q (q (q (q (w 0x1e342c943898dd2 0x242c2db47cf8b1e 0x95240bc8170ada 0x1dac1fa43898712) (w 0x14f435a85210e36 0xe841ea84410a6e 0x2096412858c8ed7 0x1962422c1270b3d)) (q (w 0x185c30c84210c76 0x15da30bc6150c26 0x6ec2b7463b825a 0x19ac229461d8c3a) (w 0x216633585e08cb3 0xdbc38d880f10e9 0xf7c2a38309053a 0x21640a78645125e))) (q (q (w 0x107242cc3a103ca 0x21643024883837a 0xd4c16a870090b3 0x107c284836b0416) (w 0xc242bd843d0c32 0x53c322892f0a6a 0xe8442c85ef027e 0x79c32c866b06f6)) (q (w 0x182c303860303ca 0x1966166836e8af7 0x10f41fd88e907e9 0x145c30f47018742) (w 0xccc3e783150e02 0x185c1b7836b053a 0xe2418481e7012e 0x53c32285470a6a)))) (q (q (q (w 0x19ac2f088bf0a42 0xa2436985f4862b 0xc1412c82290522 0x15c0a081e107a2) (w 0x61c0d881af033a 0x13ac32a83150b92 0xe24184837d117e 0x15ec2f0814f027e)) (q (w 0x145a12cc1e50cd6 0x18ac1b582898666 0xe2418482590c7e 0x19ac0f385e1029e) (w 0x182c2bd844d0c1a 0xc560dd883884b3 0x15ac25e82a70121 0x161439d85b50cce))) (q (q (w 0x208c25686090be2 0x3c443a86508123 0x167c2f185b70c22 0x185e28486588af7) (w 0x14241b786750599 0x136418480bb0c3f 0x2da12ac61304aa 0x2de16081510e5e)) (q (w 0x4fc05b819b0029 0x36c20d87db10ee 0x215c0f281e70f3e 0x96433585c9012e) (w 0x1b440f0873489b3 0x17ba315c2350736 0x158412a80910cce 0xefc31588230b6a))))))))) (q (q (q (q (q (q (q (q (w 0x1d22048c7db10ee 0x169c2fd85eb0d96 0xdac19985170b1e 0xbc11482f900ae) (w 0x2ec0f080dd0736 0x66c38b829d016e 0x9560f281e7027e 0x164c09380670ccd)) (q (w 0x9542f785ab0bfe 0x24443b83bf0c56 0x25c26c87db0b6a 0x79433585c910ae) (w 0x184a048c25903ce 0x156212ac6190af6 0x230420e44d98082 0x1f1c0e583070726))) (q (q (w 0x136400582d91092 0x36c08f81230082 0xe6c0f0873e89b3 0x249c2da41e1846a) (w 0x177c27985668ab3 0x105c3c944f38bce 0x105e2ac80bb03c6 0x12f41db86fd0585)) (q (w 0x13cc0a0848c876f 0x15841db81a3082e 0x68e30688230b6a 0x1ad4275828705e5) (w 0x472179c4a3094e 0x8a42f082f31116 0xb541b582fd0666 0xbc02b81510e5e)))) (q (q (q (w 0xb0405b80bb01ba 0x8440cd8717053a 0x215c0f281e70b6a 0xede2e4809704aa) (w 0x105e251868f03ed 0xefc0f083b70345 0x215c26c825510ee 0x172404b81e703ca)) (q (w 0x964048844d089e 0x7fc0cb82108123 0x9640488157035e 0xe640f14091926a) (w 0x1e540ac82390886 0x3ec091800b0f0a 0x56606d87e1023e 0x1362048c0910c15))) (q (q (w 0x94c25a415982b2 0x1d2409381190176 0x167a0d1c5e301e2 0x1adc2c381a3101e) (w 0x25c2db855b03ce 0x68e04885c503ca 0x16fc2e182890a89 0x94e47c813e83c3)) (q (w 0x2440f28877077a 0x19ac2e4815d0346 0x208a0aec1e5101e 0x68e02b88950d92) (w 0x9562e480970fb5 0x17bc2d588ff0b85 0x11441bf80d084b3 0x73c0c4884881a3))))) (q (q (q (q (w 0x104068845309f2 0x36c08f812303ce 0x171412a418983ca 0x10f41cf8252839f) (w 0x14d435b82590842 0x158430486450ab6 0x7840f381e50346 0x8420f0c5c50cd6)) (q (w 0xb2c00a8401033e 0x79c0f080158592 0x6240f2866b039e 0xdb20aec09102ba) (w 0x203c0ae4189875e 0x5762e4860b03ca 0x25e2e480970c01 0x1784161811509bd))) (q (q (w 0x1adc24786051246 0x16d42b0855b095a 0x10040ce8210833f 0x25c0f3819f0596) (w 0x79449685c50b92 0x574048844f089a 0x18120cfc1e5101e 0x128c347888b09be)) (q (w 0x13620e7c5e10586 0x7862268939101e 0x68c2da8561039d 0x24e404b81e7002a) (w 0x78440785c9089a 0x11340cf844f1272 0x24200ac09102ba 0x229c0d740918dba)))) (q (q (q (w 0x5600a809102ae 0x158a048c31d0fc9 0x15843a585950266 0x564998014812f) (w 0x2122036c06d11a5 0x63446a415d8a76 0xae0158094831b 0x25620e84471181)) (q (w 0xb6c11182e51149 0x9d4149419f905e 0xa3413041a38a32 0x16d41ac85f0839f) (w 0x170c392867683c3 0x11942de85bb0b5a 0xc1416a823283cb 0x86047872f0042))) (q (q (w 0x15ac0dd888b0705 0x181c30285e10c1a 0x10640f141e583ca 0x8ce06e873103cf) (w 0x1cc4119801b0cbd 0xb6c06e8237060a 0x78419b80070e62 0x79c3c2423381ba)) (q (w 0x8cc06e81230036 0x956003882683cf 0x48c12cc0070d5d 0x37611980dd03ce) (w 0xbe40f3c48b0525 0xa62119c08f062e 0xbec0f34261808a 0x9840f3c08f05aa)))))) (q (q (q (q (q (w 0x23c16a848b05f6 0xbe4338872e84eb 0x354005808f06de 0xa2606d81e101ba) (w 0x1d8a0c2c185027d 0xbc40ef428d885e 0xab4245872f06d6 0x11341bd82750512)) (q (w 0x35406d81e10016 0x7920efc0dd011e 0x1724047836d068a 0x122c16a871c83cb) (w 0xc5c21a4275855a 0xb643e3841d063e 0x20020e5c08f0396 0x106411384bf04ba))) (q (q (w 0x1bc0f2428985aa 0x97430582970102 0xc0438e8309063e 0xdec0e5800b0512) (w 0x9d42278447089a 0x77c38f80dd0c06 0x1bbc00541e5811e 0x111c226837b0396)) (q (w 0x72e0ef80dd03ca 0x2c20c8631097d 0x72c0f0882f05b2 0x1c720e5c0dd03be) (w 0x1d820efc71f10ca 0x12e421d8229059e 0x141429386410ece 0xdcc23285470a9a)))) (q (q (q (w 0x79621086e30742 0x10aa144c72f06d5 0xdac0474293863a 0xc5c3ef81e08593) (w 0xfa445042db811e 0x22600480dd0112 0xb6e04782db06d5 0x2c12580990111)) (q (w 0x9fc14b887d0086 0x1cbc3e286d104fa 0x374047832106ce 0x794302836f0087) (w 0xb6c34d860d0666 0x181c304808f0526 0x72c1be860303c2 0x147435a878c8113))) (q (q (w 0x6342e4891f07f6 0xb9c18080d50016 0x22414e82bb0916 0x18340f286050086) (w 0xe8416d83330d36 0x181c301837d08ca 0x72c0f082930c12 0x182a021c0dd011e)) (q (w 0x10e021808983d2 0x374091808702b9 0x10c06d80dd0016 0x35602180db0dde) (w 0x36c4178487033d 0x3740e5804301aa 0x100413e84e08087 0x100206ac1a3045e))))) (q (q (q (q (w 0x1cbc15c815d8eca 0x23c33e8043011e 0xdb4047419f8086 0x72e0cf81e08347) (w 0x23c34d846107f9 0x21a4271872e8497 0xcde04780430346 0x8ec0e580db0e69)) (q (w 0x67c19b82c5057e 0x10e06e808f0086 0xdfc00589250ab9 0x67c2a2865a833f) (w 0xc7439787c50f96 0xa6402287d9063e 0x3740478693046a 0xa9c2b5419f8086))) (q (q (w 0x55438b88528397 0x10413f800b1092 0x48c190872f1056 0x374047836f023e) (w 0x10c0cf81e101b6 0xe8c0ac41558346 0xc74020869b0016 0xdbc08f8123063e)) (q (w 0x36c06e808f02aa 0x68c021819f03c2 0x48c05880b282ab 0x151404740b3823e) (w 0x212211dc15502b3 0xc1c00583e50722 0x1cbc415804108a6 0x1dc408f812301a2)))) (q (q (q (w 0x36c12580dd06de 0x10c0aa808f0476 0x10641c881e281a3 0x13620f1c301060a) (w 0x1d0c0f1872f068a 0x92c068844f0806 0x10c04780db0476 0x3460cf81e102aa)) (q (w 0x34404782b903c1 0x67e490877282ab 0x14840d5891107f5 0x1194297852d0d62) (w 0x34414e804308d2 0x1024210808883c7 0x15c2e4891f03c6 0xdfc1e68723100e))) (q (q (w 0xc14167819f06e2 0x183439787730fb2 0x37411a86070c12 0xab415d804302aa) (w 0x22604780d103c2 0xc140cf844906fd 0xab402182350e5e 0x23c04480d103c2)) (q (w 0x1cbc16a87728113 0x78415680430916 0x226044808f01a2 0x1040ab88490015) (w 0x54408f81230836 0x34406e808f062e 0x10e021808901b6 0xc0404480dd0165))))))) (q (q (q (q (q (q (w 0x10e04480db0086 0x1742044c0bb0215 0x96c39740b38086 0x34432e87d881a3) (w 0x376047869304be 0x1a420aac31f06d5 0xab414441578e5e 0x13fa0cfc08f0346)) (q (w 0xae406a869304e6 0x3560f082db011e 0x181c45b81e50c05 0xccc302837f01aa) (w 0x1a6c30686090c16 0x23c16d81e10526 0x138c3b8822683c7 0x78404782db0572))) (q (q (w 0x76405e85b483cb 0x190c2c28541099a 0x23c23483090642 0x17840e3836f0166) (w 0x183421080b308a2 0x180c04782db0d36 0x79430580dd0c0e 0x23c0f0829303c6)) (q (w 0x191c08540dd8c12 0xe842f0843d0477 0x1dcc05d860308a2 0xd9c24582e70e4e) (w 0x78c0f2860701ba 0xa4c34d860d0842 0x78416d808f08ca 0x376304860b0166)))) (q (q (q (w 0x35434d83430fa5 0x3560f082db011e 0x1f14349876b0c05 0x182c0f084650612) (w 0x183406a86070c0a 0xdbc04782db0d36 0x3560f087d5011e 0xfd40de84fd0a49)) (q (w 0x180c1bd83a1083a 0x2ec306877307aa 0x1a4430382d505e2 0xd9c15c848b04ea) (w 0x119430280d5053a 0x78416d808f08d2 0x35606e860b0166 0x35606a844d01b9))) (q (q (w 0x122206ec08f10aa 0x122c17382f10ee6 0xc7c06e82b90566 0x23c16d81e101aa) (w 0x18b402e831481ab 0x189c2bb85cb0bda 0x2fa06ec5fd0c66 0x3643bf40018002)) (q (w 0x29a0dec0d5017f 0x78606a80fb00aa 0x8e4091801b0735 0x14e20f1c0d501b2) (w 0x207c30683330612 0x68c232860b0d36 0xf5430241e5811e 0x9212dc6070497))))) (q (q (q (q (w 0x1401887af0176 0x11042a0849d01aa 0x126c012429388ca 0xe6c0a081db0996) (w 0x962ce8469073e 0x15040da84cd0e31 0x11a423284410526 0xe840128602857f)) (q (w 0x2ec17c82bf05b7 0xc2402380410246 0x1674047872f04ca 0xc42b5860701aa) (w 0xbe416d8292857f 0xafc08f84b10176 0x1cbc13283090062 0x181c06a859d011e))) (q (q (w 0x92c22b42938ad6 0x119421f85370d6a 0x1284026424b8c0e 0x13623287f908ba) (w 0x43fc85490931 0x11941d583a9009a 0x72c3318604809b 0x110429e85210be2)) (q (w 0x1320e5c60708ca 0x2c069811f01de 0xe7c1d0860303c6 0x9942b582930396) (w 0x3542ce808f0e5e 0x136184824b0c0e 0x1814125c6510bc1 0x47c10b80ef0b92)))) (q (q (q (w 0x130c0de800b01a6 0x113c1d78607009a 0xc842c2833303ca 0x9fc34d860d0c16) (w 0x2cc047872f068a 0x14e2059c0d50346 0x1194059844d103e 0x183430583330612)) (q (w 0x2ce0d1808f0d36 0x21a20d1c0cb042d 0x2bc04a40b38166 0xdec08f807f020a) (w 0x1a4c119829705ea 0x21a440187c50d9e 0x113c04787710166 0x6f6047836d01aa))) (q (q (w 0x114c0f2c3a30015 0x1f1414b875b00fe 0x354047836f06da 0x23a0dec1bd0166) (w 0x1f320dec1bd0fca 0x8ce06a821781a6 0x9f41e886e5031d 0x1ca41be845106da)) (q (w 0x10c068872f0d26 0xc8422680b301aa 0x2ce0de8869011e 0x35404780d303bd) (w 0x326064870681a3 0x88406a80d90041 0x23c18e88688043 0x73420e40b38166)))))) (q (q (q (q (q (w 0x1e6a0c7c42f05aa 0x22a20dec0d5046e 0x215405941df912e 0x220c36340b3811e) (w 0x17840da81410726 0x3bc081804708a6 0x10c2e884b100fa 0xbf43af82f10d36)) (q (w 0x1c9c069800b0176 0x22cc06a822705ce 0x2cc13b808f06ce 0xa4e49c81f084fb) (w 0x1e1c3af869b0086 0xd9c06a822705ce 0xafe0598277011e 0x137407781030495))) (q (q (w 0x181415f82cd0c0e 0x2c34d860d0666 0x89c173872701a6 0x23c1b388b301aa) (w 0x9f42e480b304ee 0x180c23d83568497 0x181c1e181bb02fa 0x23c163856b058a)) (q (w 0x174405986750176 0x20cc43b427d8086 0x9f42e4807d088e 0x113c11985e10016) (w 0x35412587990042 0x2cc04783670c0a 0x1ad449d40218c16 0x181c12d83f50a3a)))) (q (q (q (w 0x1db42228769073e 0x89c30682e705e2 0x181414e84650d36 0x9dc04783670666) (w 0xbf2125c0210166 0x93c12284450822 0x84125879904fb 0x86059808f06ce)) (q (w 0x2d40df849b03a5 0x11e432980010852 0x3bc267818102f2 0x20dc005811f0136) (w 0x12a402185d101aa 0x2ec17c80248003 0x99418480430ba2 0xc5c0a8856b0e5e))) (q (q (w 0xc43bb808f0166 0x12a425783770002 0xe7c1d483ab03c6 0x41c02681cb067a) (w 0x9942f080d504b6 0xc2428f86030e5e 0x10c2e8829d0c0a 0xc5c0a8856b0c0e)) (q (w 0x23c059802106d6 0x2c3fa81e28003 0x16740f080a701f2 0x147c13d86030002) (w 0xdac18483170e5e 0x35404780e1089e 0x181c30580b3053a 0x101c302802102b2))))) (q (q (q (q (w 0x434a85848003 0x6010860d011e 0xb2418486eb087d 0x96c000881f08ca) (w 0x840ac860b0c1a 0x96409888c8003 0x941cb8153027d 0x1ebc020820d0322)) (q (w 0xbe411c8123023e 0x9605980d50fba 0x42c3b387bd081d 0x226435485050a4e) (w 0x9430183a106e6 0x54422585e1038e 0x18241b58309062e 0x1744059844706fe))) (q (q (w 0x564303860b0086 0x23c00086050042 0x9641b80d48003 0xc7c29982d50ed9) (w 0x23c0aa80008063 0x1cdc0f340018042 0x3543b987d90dde 0x23c1b381bd0566)) (q (w 0xbc420e40218166 0x734113804d85ce 0x8cc010837b089e 0xd9c15982ad0086) (w 0x8600080b3011e 0xa3c090820108a5 0x8424582e705fa 0x2cc047836701aa)))) (q (q (q (w 0x23c1b386910002 0x40cf80010166 0xbc43b987628003 0x2042010c31f05ce) (w 0x1b94108409b81b2 0x3862268000816b 0x123c08587550e21 0x18243c6854f099a)) (q (w 0x183419980d501c2 0x182c2f080430ba2 0x1a3c07780d681f3 0x76403584c50242) (w 0x1da405d8025059a 0x89c173876d0e4e 0x1e943cc81c70fce 0x17442f080e10c12))) (q (q (w 0xd9c06a804308d2 0x3e40598277011e 0x1d1c0778702804b 0x102c05d8371023e) (w 0x133424785270216 0xc5c21f85410a6a 0x207c0e382c90612 0x119430580e10c12)) (q (w 0x405980d5011e 0x178402185d1004a 0x10c18f82c88087 0x42288025011e) (w 0x11c1f7887c804b 0xa3c1458121020a 0x344173877305fa 0x406a848b1006)))))))) (q (q (q (q (q (q (q (w 0x9415982b9055a 0xa24059808f06ce 0x2cc0478025055a 0x3640428124804b) (w 0x9422880008087 0x23e06c8706804b 0x601284490001 0x21bc08280d30e09)) (q (w 0x1dea059c10d004b 0x1912068c0470012 0x239c0ed40d58002 0x155c274883b0d16) (w 0x194431640e18002 0x176207cc6270c66 0x54e2ee85d70ca2 0x566239846d0c5d))) (q (q (w 0x54c0ac814f01c1 0xa4c3bd85c901f2 0x2ec06d875f0bc2 0x21bc091868105ce) (w 0x3ec023804110e6 0x111c19980b30012 0x2ce077844f089a 0xbf41c680db031d)) (q (w 0xa3422280090e4e 0x117c01282e70062 0x2cc13e8803044e 0x113c223836f04ee) (w 0x9441b811e804b 0x2ce49d86048063 0x734026838d11ed 0x36c173875f05fa)))) (q (q (q (w 0x142408f886f059a 0x1134223887306de 0xc426e8009089e 0x1bfc2ee40e1804a) (w 0x241a07cc61d0166 0x18340d484950e42 0x1ad429086a301f2 0x155c3ab846b0d16)) (q (w 0x172445680dd02b2 0x10541ca827d0002 0xb34127824505fa 0xa7405d80db01ce) (w 0xdbc08f84b100ae 0x3841a08833068a 0xccc012803109ba 0x96227844d088e))) (q (q (w 0x7600e80190609 0x4445841710b5 0x11b4237862c8063 0x376000801501b7) (w 0x5f427582870bed 0x16d44918031094e 0xb2c14e844d112a 0xe4c02640e18002)) (q (w 0x22e414808b0366 0x73402683930d89 0x3842e4808b0012 0x2ec3af85091166) (w 0xb2c227868d0602 0xb9c17e822910e6 0x941b7844710de 0x1341c682528013))))) (q (q (q (q (w 0x25c06381cd03d6 0x1d7c012844f0012 0xb2c17382fd0602 0x111c437887306de) (w 0x22e0d885c88013 0x4143805700ce 0x129c0b984eb0be2 0x42da885b0062)) (q (w 0x16d409385848063 0x15c033866881c3 0x3e4179811c81f3 0x73402683930be2) (w 0x36c2ce80e1018e 0x8a405d80310d1a 0x222c1998447089e 0x3e6000844d0b6a))) (q (q (w 0xe340c780ab0099 0xc0417e844f088a 0x3e430640ab85ce 0xdbc14e80250012) (w 0x1d7c05582fd0602 0x21bc22f887305ce 0x3842ce4009888e 0x178400480cf0062)) (q (w 0xbf418082290176 0xdbc437829d05ce 0x26012844f088e 0xc61a080e706dd) (w 0x16c2b540ab8012 0x33e2f880010dbe 0x181c30583f90c05 0xbf420a83950c0a)))) (q (q (q (w 0x1134127824504fa 0x414e844f0d1a 0x94004836f1006 0x96223860d0156) (w 0x544166827d01b9 0x941a2834106de 0x111c30680090062 0x161c45c85b68013)) (q (w 0x5bc09f4025922e 0x1134223820b0aa6 0x2ae2238009069e 0x94206ec79d0c0d) (w 0x1efc2e480571212 0x3ec46b84b11066 0x17cc2fb85f90016 0x172402b831481c3))) (q (q (w 0x12c4419856d01f3 0x184400580fb11ae 0xccc06e41538c26 0x18040008471029e) (w 0x26c07040dd8be2 0x1a72070c44d042e 0x4bc2c181798416 0x3862f980e10b66)) (q (w 0x15cc06581390b19 0x2c07d88d7023e 0x12c407c856a8303 0x2c07d88d71066) (w 0x4e42c540f98136 0x235c08f85710196 0x60407c800b01f6 0x113410b809b02a6)))))) (q (q (q (q (q (w 0x53c2aa86068137 0x54e000847101f3 0x16ec09781790b15 0x38404d860102a6) (w 0xd3c226833301ba 0x24055860d088e 0x2622785e1088e 0x26e0048367075d)) (q (w 0x2ae1a68277075d 0x2417684470136 0x406d80f88137 0xccc18f86050c1a) (w 0x1134223809b0c02 0x241439e409b8012 0x43408f40dd8002 0xbb449b83310196))) (q (q (w 0xd34110834f06b6 0xbb4223809b06b6 0xd6c05540e18012 0x2417684470136) (w 0xc2419980dc8157 0xa404c40dd829e 0x15a42c1820b027e 0x16cc06e8131025e)) (q (w 0xd3413f8277069e 0xd72014c2ed06b6 0x430382a309ee 0x3742a8862481bb) (w 0x18340a783090666 0x38405589050052 0x2422684470136 0xa631a83ae8013)))) (q (q (q (w 0x2622780090bc1 0x12ea00ac0010029 0x138a04dc0010292 0xb1c1b740ab84ee) (w 0x38600088e281bb 0x3e613b827f02e1 0x1932086c1590c65 0xa8c30341538002)) (q (w 0x1aac08b41718be2 0x11cc31241178002 0x11cc30341818c4e 0x11d4308418f8c16) (w 0x7cc2e4817d0df6 0x182c23a8600833f 0x36e06d810c8353 0x4362b781490ac9))) (q (q (w 0x6f62f984710bfd 0x72e17382ed0ebd 0x74e482884d0c31 0x221a0f0c0010aad) (w 0x72e004875f0396 0x46a0f1c86d0bf9 0x41b1411b8002 0x806000835e83cf)) (q (w 0x47208cc0010231 0x41b0411d8002 0x92e000835c8467 0xa1a129c0010509) (w 0x436f425b8002 0x9fe000873c84fb 0x1cea142c00106a1 0x426342878002))))) (q (q (q (q (w 0xa2e000864a8513 0x1d5a146c0010959 0x42ad42938002 0xb1e000846a857f) (w 0x1a5a0fdc00103f5 0x432742c98002 0xbce00083de85b7 0xb0a17ac0010cad)) (q (w 0x428b42c38002 0xcc60008648862b 0x69a19bc0010e25 0x41aa41a78002) (w 0xd3600084e8867b 0x24ba1a8c00111e9 0x41c443558002 0xd66000849e86af))) (q (q (w 0x248a1aec00110b5 0x4478435f8002 0xd8e00086e886c3 0x24521b8c00110a1) (w 0x4479437d8002 0xe0e18f867c8003 0xbbe177869b06d1 0xda43d487a70395)) (q (w 0xbbe1c182ef063e 0x1ccc16283830fd1 0x39c19381ed027e 0x19f400442ef85de) (w 0xbbe18f82ef0eea 0x6c200dc01b02bd 0x46a0afc1af04ae 0x6412c405b80b6)))) (q (q (q (w 0x146028810e84af 0x3d4186831109c9 0x20cc41b812284b3 0xacc010848a861b) (w 0xb7c05184d08623 0xb7e038830c8147 0x474186c4ab0519 0x2e439788da823b)) (q (w 0xc9e0f480148173 0x372048c09106dd 0x5f40fd4369865a 0x73e13881ce8707) (w 0x44446281bb0c6d 0xe26405829a84e3 0xd921cac3730c4d 0x3743d64365838e))) (q (q (w 0xe6e34487ac8733 0x18021d7c0590231 0xd742f043b782a6 0xef6206829286bb) (w 0xca21dfc2bd0801 0xb1a194c8911006 0x3543ac43c38a46 0x6ba1e6c3d508de)) (q (w 0x8ca00dc1b10036 0xda434d42ab8556 0x1b8425e43df8f06 0x54a1f2c1ab035a) (w 0x1f121f4c4710676 0x91e14b8299048e 0xa321e1c3c30795 0x71c0fd43cb8a96))))))) (q (q (q (q (q (q (w 0xfe610d876e83f7 0x7820e7c045039d 0x4bc2c443fb9036 0x183a1fec5b90c1e) (w 0x1ec42e1440d8dae 0x10462dd85b30b7a 0x105634887f10655 0x8563df82150c25)) (q (w 0x14e0028053005d 0x1bec0cf84750bc5 0x105e23885c2833f 0x472153c2a704b5) (w 0x1a0a08ec11107f2 0x1dba1fcc0870a22 0x119c19344198d0a 0x3460688682864f))) (q (q (w 0x106408883271085 0xae40c4867c864f 0xdb41f1869a8313 0x21f1c2b90d22) (w 0x8643324001843a 0xaae23b82aa8833 0x14a010c2230041 0x8741ac4053827a)) (q (w 0x87610e835e86b3 0xd5a08bc21b022d 0xbe446c415982b2 0xaec03c82950246) (w 0xffc1c783d08437 0xf9c0d8804510fa 0x36a1abc187035e 0x11cc1aa435f9042)))) (q (q (q (w 0x26e10c809a86ab 0x5621bec47706f9 0x104c17e4159886e 0x182c236860c871f) (w 0x17b423685ee87cf 0x8341f3801487ff 0x11cc2f640159142 0x11bc2d244138bd2)) (q (w 0x7a400a441b8b56 0x185420683fa802b 0x21142c341e98c1e 0x2f42e843fb9226) (w 0x61c00d440d8b0a 0x10ae16185e0830f 0x16da186c30d0231 0x1de42e04417882e))) (q (q (w 0x22bc46c442f8b72 0x10d643b82bb0436 0xbb617686350fdd 0x233221fc2a30bd1) (w 0x79e10081e70542 0x8bc15782610e55 0x8be0a887e28403 0x1e9a130c00908a5)) (q (w 0x1782150c3b105da 0x5f41a642ed9116 0xa6402287d88883 0xf12022c65d0d26) (w 0x1d0a133c26704da 0xc02136c88104f2 0x179213cc2d50636 0x175a18dc5e706e6))))) (q (q (q (q (w 0x200c1b643c59082 0x60e25981828887 0x115e19888e70699 0x10ba22ec39f0f81) (w 0x1642de442f8dee 0x11c4480445f8ae6 0xa1c2d4446188ea 0x1e441e6837488cb)) (q (w 0x14d43bc81e10a56 0x12a428084ef01aa 0xce4232830f09b6 0x16a42108473066a) (w 0xc542d443358b3e 0x119219ac33508cb 0x16a414383090f66 0x1d141b54335866a))) (q (q (w 0x23b4467446586da 0x7e60be81f90832 0x12bc476809b06ed 0x6dc0dc847f0276) (w 0x6de0be888503f2 0x89c122838f0461 0x1e8c29987690806 0x1ff20dcc3b104da)) (q (w 0xfdc24887c3003e 0xc6416a875e83f3 0x34c3a642318446 0x17dc02e857084db) (w 0x2c16c826c80bb 0x216498808500fe 0x57a029c06b00a5 0x57e41081970e66)))) (q (q (q (w 0x76a136c16f11ed 0xc6614684cd08ae 0xb1c13e85230765 0xe3e05e800086ef) (w 0xdba151c2a307d1 0xacc3f14247848e 0xa6c02583888767 0xfa60ce813e8097)) (q (w 0x7c220cc2ad0f95 0x115e00a80b510ce 0xc20e7c1cf07a1 0xb4420740298052) (w 0x145423c84c10386 0xfcc1f0834b0a26 0xd4008819502ce 0x22740d681a70482))) (q (q (w 0xb1c32a828d0d62 0xf0c13582930a52 0x1134304403186e6 0x9ae21083cc8387) (w 0xb4630480090a89 0x132100c2230401 0x8d4022404d8a7e 0xd2e3d3836a808b)) (q (w 0x20521e6c44f0c11 0x1e6416643d183da 0x11bc198427784ee 0x132445881f487c3) (w 0x113e3dc800a87e7 0x6da234c8d7017e 0x148c0e381bf038a 0xa3416383370d62)))))) (q (q (q (q (q (w 0x11d445a8590836f 0x6fe2c384710b26 0x67a0e2c2850ad5 0xbbc308419f916a) (w 0x1512235c62508c2 0x1844239c39b0fd6 0x11b416b846188c2 0x18940d0846b0df6)) (q (w 0x1186230862488d7 0x18a423683d10c4d 0x602230c46b08c2 0x11bc31483f1116a) (w 0x11c416b418188c2 0x5f40d0819f0bc6 0x11cc209419f8302 0x1e22209c18102fa))) (q (q (w 0xd9c1278245085a 0xcac0aa833f0d36 0x572122c44b0826 0xc5c06d872f01ce) (w 0xa820aec245063e 0x72a127c1cb0012 0xdac34488151272 0x5760ae82450cfa)) (q (w 0x1762150c20506bd 0xcae00a85dd08de 0x576122815d0541 0x17a2150c40708a5) (w 0xb5c1ff846f05de 0x6040be824502ba 0xf4422586cc82bb 0x16f20aec15d033e)))) (q (q (q (w 0x16120c0c5c308de 0x11c4311419f817a 0x11c42b642458c1e 0x11c42ee43678af2) (w 0x164a1e8c0150ba6 0x604093882508de 0xcbc38b43ff8836 0xefa197c8df02a2)) (q (w 0x6f41b383b907d2 0x1b3420b806700b2 0x178c23885ee837b 0xfa6399813e86cf) (w 0x1b32209c6cd1272 0x15c3c0442d83da 0x1a8c34581ad03b6 0x114e23384d509a6))) (q (q (w 0x2ec02b86ed03b5 0x7dc077811f0242 0xd9c0a4846708a6 0x5741e8842d102a) (w 0x7dc209824483ef 0x77c0dc837e83ef 0x24dc1fd41b9802a 0x9140a481bd06b2)) (q (w 0x6840ae86cd0372 0x105c1e881bf017a 0xbbc36681ef03ee 0xae414b415d87ce) (w 0x6f6239815c8373 0x7e20dfc4470c11 0x22d40d441f78342 0x181a0aec1bd02ba))))) (q (q (q (q (w 0x17420d4c60d08de 0x91c40641bd802a 0x22d40c741f98576 0x414090418f82ba) (w 0x5740d442458d4e 0x11bc2f7415d831e 0x20241a5418f8bd2 0x57422684490762)) (q (w 0x1a240e5836a8353 0x6a41a5c31f0cfa 0xe340e7802e8353 0xb9c17e81970336) (w 0xeec13b82271166 0xfbc18880e306be 0x14241b781ed0f4a 0x11340d4831f06d6))) (q (q (w 0x572017c15d0892 0x540f841a98892 0xd66396872e839f 0xbc0e7436786d6) (w 0xa42288210839f 0x36c0ae813d0a8a 0x1512017c1cf005e 0x112401740298052)) (q (w 0x6a41f3402f82ba 0x1802017c02f03de 0xbc45a860d08e2 0x36c0d486cc81b7) (w 0x824425402f805e 0xbc2e486c10892 0x5401480b481b7 0x57606d83e68053)))) (q (q (q (w 0x20d2045c02f0115 0x1724045808300fa 0x2c43a041a9805e 0x1f400581a9023e) (w 0x74c0c0808b0106 0x57406d802f0b92 0x2084399801a8107 0x57400dc01503da)) (q (w 0x20e01785c90106 0x574017801b0b91 0x3c447281168037 0x81420d83ff031e) (w 0x7bc1af819f0416 0x4440ae802f0b92 0x36c00d832b0106 0x5740cb88208037))) (q (q (w 0x243c1401b8036 0xbe304832111b2 0x20e00d80670619 0x7ec0e381a50795) (w 0x1702045c01b0432 0x107430440db9126 0x576203837e822f 0x10f20c0c01b0875)) (q (w 0xb54304418f8036 0x6a616c8608834b 0x11620e7c01b07e9 0x6c11941d38036) (w 0x82600d824a83f7 0x9f210cc01b08b5 0x6c13f42338036 0x9f600d82888497)))))))))) (q (q (q (q (w 0x35213fc4070f11 0x6c14540d58036 0xa2e00d828c8513 0xa4a0f0c01b03c1) (w 0x6c15f428d8036 0xafe00d82c68527 0x1e2a163c01b0591 0x101c07142c9880e)) (q (w 0xb56203879881c7 0xc8a070c01b01c1 0x6c16d42d9880e 0xc36203881c85b7) (w 0xbd2191c4071055 0x101c2ba42f58036 0x54e00d81528657 0xcc21afc4070865))) (q (q (w 0x6c19b43318036 0x69e00d81a6866f 0x93219ec01b0679 0x6c1a6424d8036) (w 0xd4600d8350869b 0x22da0acc40702b1 0x6c1b0437f880e 0xd8e00d836286c3)) (q (w 0x18221b8c01b06e1 0x101c12b4095812a 0x956203825484af 0x182213ac2750c11) (w 0x6c04d40098012 0x85e10b86088137 0x78a067c01b019d 0x6c1db41e3880e)))) (w 0xba620382e8871b 0xf0a1bcc3790c11 0x3b18036 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10551893420373096783894),(1,218254266155014),(4,14832746610),(10,183),(13,129),(14,14496686215),(16,9187559536327816552655),(17,8560329705972183711912),(18,1008893188151312417),(19,17833685210871661313736710),(20,9298276038363454062744),(21,7674750842310646415500),(22,109960827576454),(23,123705326968946),(24,174245177230202167180350143428537725829158),(33,113810125045895),(34,127008090226895),(37,1053956125547126926),(38,1094501168121028786),(39,13651113095330943262770),(40,8117274542246028517515),(41,779210156911239307),(45,86441110967250403264217105),(46,8634004047191259602959),(54,129204361502859),(56,87420973490319),(57,96218610016391),(58,113809252556943),(65,2914864812663677116442),(66,8966158070648005058719),(68,1396198905330753591),(69,34758794277445106273533967),(71,13892837511),(72,16980386000),(74,9150602993386829267058),(75,711654513233231905),(77,463901001343385614),(81,28110587807869520008265734),(83,66498742214450520209424524),(84,10403111055),(85,16175046861),(89,1711499815500619868),(90,9298276008123998371992),(91,123709085106321),(92,15100780689),(95,10671497351),(98,87421510426771),(100,113810125037703),(103,7600707110801684815894),(104,113811198828683),(106,3383358),(107,172627285393434),(109,9150296712870456139806),(110,123709555286161),(112,3383355),(113,1135044009322422387),(114,9150666050929376960608),(115,132506252378321),(118,995412625906122888),(122,1842004685268148230),(123,2139948428184489377798),(124,1049460222970757265),(132,121510129402006),(133,1396179110363324438),(134,8486322008206566809616),(139,1099002567986659442),(140,10551816850933027127310),(141,10551816850933027094542),(142,4722614197893325832206),(157,222104838832168),(167,516155),(168,123709286916241),(169,436899746759032864),(170,16711950556),(171,139103322104012),(172,76171182108771461058199614),(173,8523413684433464967302),(174,15705333875),(175,1121528814004256943),(178,891425031574052344718489616454),(184,131955220553809),(188,1286297),(192,1693419988130267224),(193,14905446625006609326090),(194,96218542882955),(195,8671005642625088069800),(196,16175079631),(197,102816082436235),(198,129206509232267),(199,206716307144808),(204,9298276032309361516649),(207,83566574952471),(209,96217938993297),(210,14295916658),(211,279249568330498086),(212,14161174642),(219,2596457948433337445934637156524063),(220,1085491219147604110),(222,54),(223,2072690),(225,1925234),(226,12987156408366782939168),(229,1035949424827285704),(231,1657386792527921232),(232,921139219441970303187357958226),(233,208915598835820),(239,623997044324487282064853745838),(240,3440702),(241,9298276019114752237646),(242,102815008637062),(243,1010265462251925877840346210336),(244,4908922549543589146268020377108518),(250,172627285393450),(251,8523413689381267243055),(252,123708950847630),(253,1585320401323032608),(254,12550791323),(256,132505044328587),(257,12987052816778052313120),(260,1585320401323098192),(265,96217939026059),(266,1080987069696835665),(267,118757927313522),(268,208915598835804),(269,1013423729169129617),(270,10552186154348875866134),(271,220457719136328),(279,123709286875281),(280,1121529913314812110),(281,279240771163570190),(285,1697920285397147670),(290,837756952335466634),(291,1013431426153570446),(292,1049465171511754958),(293,436899747295903776),(294,355810211233259542),(295,76171514199759366091555016),(296,309519165923712734181814820878),(297,1504246261309063182),(298,113809520910451),(299,9597673587),(300,240187269025021027455676391430),(301,1504246261309030414),(304,1135035763790561466),(307,1630361895557537869),(308,1630361895557636173),(309,4612231017211802509374),(310,138554640253097),(312,11142342353119804121105),(314,1013424829016227954),(315,8929305117096054210704),(316,133604958216342),(318,34088551858198),(319,118761484501107),(322,12987016787981636993041),(323,563016481593032766),(324,66528238829630),(325,3539006),(326,3407934),(329,3506238),(336,138554170097779),(337,37783101264010418793480221),(338,113256207884305),(339,12322933991431280402446),(341,12987016787981905428497),(343,132505379938511),(344,116562259992721),(346,132505044328590),(347,954876934080757899),(351,3473470),(353,10552240204141474078734),(355,279240771163602966),(356,127008090169459),(360,132506252329074),(362,14027399283),(363,9298212957725321977899),(364,136903090839667),(365,436897547735777312),(367,87421711696017),(372,138554908500083),(374,102265050619931),(375,16712081633),(377,4612194984016132833342),(378,4243233078742872473638),(390,623997044287575771271648575603),(392,9187559536327816519887),(394,563016481593065534),(396,38687913889675891313950742),(397,8634112156672665083962),(401,121510196109427),(403,63),(404,132506251927705),(405,9297807598024261525520),(407,9187491975183023087756),(408,3959832602),(410,74959156763271189135605788),(411,58827831918639),(414,463901001410535438),(420,139103053611165),(421,136905372778721),(422,3959767066),(423,138553499295900),(424,63225878470682),(426,544997684231733310),(427,1085496714558021771),(428,123709823852689),(430,10552375365456609140758),(431,9298239943588489093232),(432,106394622638973023098249248),(433,66527433523262),(434,517946396431925274),(435,15101296785),(436,123708548259985),(440,594273484292761436827306098750),(443,34564126666141063593346164052830969878),(444,1058473471284396146),(446,4169401058206027333664),(447,9150666051479267827827),(449,4722848400468722704410),(452,1053956125546889354),(453,1010267275345448851108805279782),(454,1008856899435085856),(455,86441110935733452277014553),(458,9150638968851158327395),(460,139103322177681),(461,139104395993304),(465,12550660243),(467,13208413748962376736809),(471,86440483710397902728937489),(472,481939041164967978),(473,123708951331017),(476,1121528812259319953),(478,4722888963653842223154),(479,132506990534801),(482,8634112154473641828406),(483,1914089222441812010),(486,1532018),(487,129206240796814),(494,911161652310523858267926855728),(495,139103321661585),(496,563012079788113946),(497,139104395993295),(498,6125881982250684735367682497757198),(500,136905372786856),(501,1121528812595183789),(502,623996742093032377856596467912),(505,94912114609267250804744242),(507,127008761307302),(508,113811198828691),(509,8264852999535111446559),(510,8486511167094544711713),(514,132506722214093),(518,100065758928919),(520,7464550728467797728603775821422622),(522,139104932864207),(524,1058469621383405766),(533,10552375365456609140750),(535,7626810007714714941082748454838302),(536,9335174029561080512725),(538,9298172436875897438353),(543,8855274878243026100282),(544,576519580135317530),(545,123709018407069),(551,87421711630470),(555,1135043457284538520),(558,1612416773058781282),(559,8855148803294063091727),(561,16980517096),(562,123709823770777),(564,10671595665),(569,16980517089),(574,216055242899462),(576,222652312666118),(577,224851335921670),(578,224853617901608),(580,9187577558973267247304),(581,123709286916303),(583,3547451),(584,8523413689381267292294),(587,702645114417979425),(596,213310893555784),(600,96217939001483),(603,118757927338131),(606,8855274904080005603375),(609,936836143399403659),(612,1396179110363324454),(614,3547447),(619,13208332681418425950255),(621,1824026575072108616),(622,87421510361227),(624,623996742093032377856596476104),(626,224306009833544),(630,3514703),(631,3187027),(637,3514721),(643,3449191),(644,15101264077),(646,136904298954897),(647,3416427),(652,1053956675907190982),(661,3449203),(673,8117274542246028501131),(674,16175079644),(681,1135039612953886892),(704,6288294709540321106910483858055195),(739,123709890961565),(743,7600878300365559554063),(779,8855450584057825001616),(783,8855450584057824592016),(796,127007485771918),(797,9150233644879191466009),(798,9150621011629736509529),(799,9150666047626010296409),(809,3099395317540793450536),(810,3481959),(815,119311173279886),(816,977397681265098894),(822,1414189110826254383),(823,932332543839166598),(825,1711436585998581813),(828,1085484072322023622),(829,8892375605099619737734),(831,10671571097),(832,10671562894),(833,113811198828698),(835,86871955701790),(836,132506252411081),(837,3449143),(840,139103322177743),(841,127007553347786),(842,15101296793),(844,139103322103961),(845,139103322218696),(846,1409177),(847,9150404784419448447030),(848,127558852665510),(849,3481903),(850,67705712620638843091812430),(854,15101296841),(856,3547439),(857,932353984919879819),(859,3514655),(860,113810125070475),(861,113812004135051),(862,1532057),(863,113811198918815),(864,2072744),(865,102815008776326),(873,13208413754460270542886),(874,8633787858466026315806),(876,118761551290515),(877,14295441555),(883,126456051392551),(888,1918659564040838266886),(889,32340684347767820887670790),(890,1693419988130209817),(891,9298275992726473170974),(892,91277847263391892178780174),(895,11437445230550092996630),(899,113810125013127),(900,14094508182),(901,111611101716619),(902,6715398548333900587023),(903,11745468558),(906,9298086821201158496334),(909,1711436585461702748),(913,127007486197902),(914,8855148803289835233310),(919,15101272268),(923,121510196502728),(924,1612416766616059942),(928,136904298872982),(929,136905372786896),(934,127007687565462),(935,8486511180284925698087),(936,13577312604388663763017),(937,13577312604388730871887),(942,932356186828890247),(943,1035946675645563080),(947,13208413754460270772294),(953,127008090243279),(955,10671538315),(958,1666466560019808338),(963,118761349963929),(966,1711436585998639196),(967,1013431426690441373),(968,13652112894998512156756),(969,9150666051479267508390),(971,132506252443860),(976,132505379938449),(977,16711885004),(981,108208048433055081739894822),(982,139103322177736),(986,113810125045905),(987,127558852821199),(988,10671595667),(989,1058459725174284427),(996,1121528813870244045),(1000,113812742332555),(1003,133055471313042),(1009,15101198540),(1013,139103322218713),(1014,9297870667660967288857),(1016,1121520016837714127),(1017,136355549880520),(1019,113810125013137),(1021,118760544723082),(1022,113809520967815),(1023,11745353863),(1025,123709890822301),(1026,123709823852751),(1030,123709823770769),(1031,1376413),(1033,127005338452137),(1035,1008893188419747873),(1036,114363102011527),(1040,2039980),(1041,927828394320977935),(1042,8855148809893817745441),(1046,579425458483194356600140841094),(1048,14020102025498824892461),(1050,87421308977286),(1051,10671546506),(1054,12322934001327489499150),(1055,96217938935946),(1059,9150287705671201398812),(1061,128655344132265),(1063,8264857502583775559738),(1066,16711950544),(1070,11745468582),(1071,91819892392071),(1072,126456052375686),(1073,1035927981598785695),(1077,138548934877277),(1079,1135030815652741276),(1080,12550791338),(1081,138553297805468),(1082,138553498763357),(1083,138553566240924),(1084,15101296729),(1085,1532079),(1087,12987016787981905813536),(1092,13355929156955920621615),(1095,1080981022584717456),(1096,132506252288153),(1100,1855549574514278488),(1101,9298167906338033598497),(1102,13208386729564038815782),(1103,102265051635847),(1109,1401000),(1113,995414278596526215),(1114,2072825),(1117,9150620988537844391975),(1118,132506722099345),(1120,138555110105305),(1121,10671571079),(1123,8634112112688173015079),(1125,1067467472507117710),(1126,1837537373954220104),(1128,87421711753363),(1130,113811198918795),(1132,123709555335313),(1134,123705595469969),(1135,123709555376273),(1136,1751930493697449994),(1141,136904298856605),(1142,1823983689688825871),(1143,1053944579131539622),(1147,138554640253160),(1149,6862891410292029530143),(1150,108203104088588605979025455),(1153,7600896314764337471503),(1159,127558852591655),(1161,711654513232846881),(1164,9298240005716868702286),(1166,837755303000948879),(1173,127008090218646),(1179,2039965),(1180,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541437,get4 s2541437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5a08ec01b0239 0x101c0f443b7880e 0x6c1de41e98036 0xef600d88308777) (w 0x79a1c1c01b0705 0x6c18c41e78036 0xf0e00d84408633 0x10ba042c0850c11)) (q (w 0x9e430443cb8036 0x8c6118860884f3 0xc21bbc01b06ed 0x13430440318036) (w 0x9de2038276809b 0x79200dc01b036d 0x1f63ff812100fa 0x1f20dbc0d50a8d))) (q (q (w 0x71c13e407d83fa 0xafc1b983c683fb 0x16ec36a8888878f 0x112c47743d18b72) (w 0xe8444e43e78892 0xf9e42e83e687df 0x132419b85c90282 0xa2c26681c70c0a)) (q (w 0x17840a78449037e 0x17320a7c1bd0896 0xcde2f385e511fa 0x17a42f1837d0bbd) (w 0x168c09585ba87eb 0x101e0e3838287ff 0x48a209c0bf0015 0xc5220bc0d904ae)))) (q (q (q (w 0x83434e433b8676 0x89c13d80a68837 0x107603b81b284f7 0x1a6c2cb81350ba5) (w 0x11a42cb43498692 0x4e409a85af0aca 0x1fac06e442d825e 0xd1c2cb81330aca)) (q (w 0x15fc1a4842d0ba6 0xd641cc43478836 0xd1c2cb81350ba6 0xd26107841b0afe) (w 0x4dc2bf86950ba5 0x159410785970266 0x8221a3c3470692 0x3ac04c420989ea))) (q (q (w 0x3ae18e80dc8133 0xdaa1a4c0570465 0xd141d9442d900a 0x221d9c42d1006) (w 0xdac40182b305aa 0xdaa217c36f085b 0x23ac3f884338f1e 0x3c607883508877)) (q (w 0x3b221ec0570679 0x22c08e402d805a 0xcfc1a1822e8117 0x83c088809707f6) (w 0x16740998584845f 0xb543f1433f8ad6 0xd0e1a1869b0883 0xcc2223c9130b6d))))) (q (q (q (q (w 0x47c198c1c701de 0xe8c0698599089b 0x5b40494453826a 0x1ac090803d027e) (w 0xd1c05f84530016 0xd0c223820d002a 0xd0c300822f041e 0x4cc2cf406b8b0a)) (q (w 0x1ac24b856d0b0e 0x159a035c20f0686 0x1e1a09bc599026e 0x106c035416d8642) (w 0x16740958600845f 0x7f40898350868f 0x114e14e82088227 0x1c6a1f9c1c707e5))) (q (q (w 0x52426441b7836e 0x116e190819e88b3 0x6fa230c3510385 0xadc33c446786a2) (w 0xac414a42018402 0x164119429580de 0xfc024810e856f 0x8cc02b829a8093)) (q (w 0xf3a236c32708d7 0xf3e05680df0032 0x1a2c2e8810b0bc1 0x16d405d821d094a) (w 0x17242288015004a 0x37c00c829b079e 0xbec0e180ad002a 0x2c12f846a879f)))) (q (q (q (w 0xd2414c446b864e 0x11ae23585b48693 0x97c14d80410a85 0x33423588170016) (w 0xbac05680bb079e 0xbec0e1827f05ce 0x334005425f85ee 0x1782235c0ad079f)) (q (w 0x183419c858504b2 0xc9c163815305b6 0x1144300800d0176 0x16d412f8819053a) (w 0x2b400a846b01be 0x4bc2c242598892 0x180412c846b0b6a 0x96617d825f0f76))) (q (q (w 0x184c22f81310235 0x4c415b411b8ae6 0xe2212fc56f0c1e 0xbec056800b0032) (w 0x12c0da42b784b2 0x20402588d4836b 0x117e0ae84910713 0x582025c04b0361)) (q (w 0x7c3fd845f0712 0xbdc17d8259002a 0x20604081b4803f 0x14610e805106b9) (w 0x43c024803b0535 0x14602883470093 0x1adc02880410d65 0xc9c04085c90526)))))) (q (q (q (q (q (w 0xb9c17585b50176 0x7c17b82fb04fe 0x1d74005401f84b2 0x894056801f04c6) (w 0x96417b82fb04fe 0x16d405d846c803f 0xbec13f822504c6 0xfea028c25905ee)) (q (w 0x14400580cd040e 0x14600f80ad0b6a 0x2061a380ff0091 0x21d41c6829d0a31) (w 0x3bc02483270896 0x7c0288081058e 0x9fc11282eb05ce 0xbec17b80bb064e))) (q (q (w 0x89a00fc5b504b2 0xa5412e803f0056 0xb5c138402b80de 0xc9c1a4403f8c5e) (w 0x12c2e440498176 0x8cc35b8057043a 0x69415883270526 0x16d412c80bb0092)) (q (w 0x15e2024c2fb003e 0x12e2b385710036 0x6ec30882510bc5 0x12c0988059007e) (w 0x1ac414986b70236 0x6fc1c485c90516 0x2ec193829d0562 0x69410085b504b2)))) (q (q (q (w 0x1242e882fb003e 0x1bfc12f403f802a 0xa2c26683890b92 0xfc022802b064e) (w 0x16d412c82f70176 0x37c17d801f034a 0x542e880ad000a 0x2a00fc01f079a)) (q (w 0x7c15b402b8032 0xae056802a803f 0xa6c159873706d5 0xbec17b802b0532) (w 0xb9c245402b803e 0x37c01fc46506de 0x2b400a802b000a 0x20da002c2f7003e))) (q (q (w 0x1600282fb0fa2 0x7e0e1837b022d 0x89411088030f2d 0x11607783c28057) (w 0x82c024c84b027d 0x6c438781908097 0x1be07885e280a3 0x1a82040c0570365)) (q (w 0x1449540ad8282 0x33618480058ee6 0x37e3e487a30009 0x1982078c4190e5d) (w 0x3fe11a8005062e 0x43e1e6845102b9 0x15e208bc13d030d 0x4bc09686190172))))) (q (q (q (q (w 0x60208dc5c30fda 0x4c61d28385047e 0x4220b0c3270525 0x2340904181818e) (w 0x6461968802830f 0x5b206ac32701a9 0x92a062c0c50162 0x64423241a5864e)) (q (w 0xc9c16341918866 0x6ae19381aa836b 0x4620d6c3270359 0xc9c0ec4119864e) (w 0x76e19381da83b3 0x7720ebc32703ad 0xc9c11941dd864e 0x88619382868403))) (q (q (w 0xa22119c32704f9 0xc9c145424b864e 0x78619381e084a3 0xafa12cc3270519) (w 0xc9c16d425d864e 0x98e19382f284bf 0x54a138c32705e9 0xc9c18a4153864e)) (q (w 0x69e19381a684fb 0x56213fc32706a9 0xc9c1b14159864e 0xa261938370850f) (w 0x33a145c32706f9 0xc9c02d40cf864e 0xa3619383e480b7 0x7a2149c3270761)))) (q (q (q (w 0xc9c1dd41e9864e 0xa6e1938318852b 0xcd2158c327075d 0xc9c1bb42b7864e) (w 0xa8e19382a2857f 0xc200dc3270035 0xc9c0414031864e 0x9ae193826a8107)) (q (w 0x7f2163c3270675 0xc9c1fa41fd864e 0x6de19381b685af 0x1be216dc327078d) (w 0xc9c08942eb864e 0x94426681da8227 0x111c08883fa85e7 0x73600a81cc85eb))) (q (q (w 0x2d217bc2b90621 0x12c10840b5802a 0x434138856e85f7 0x101c2b3410d8ae2) (w 0x464158870d0ae2 0xc462e481610d6e 0xd3218ac85f0015 0x21840d9431982e6)) (q (w 0x71c0fa4327802a 0x23ec2d8417382e6 0x164409785c083eb 0xcd609785b4865b) (w 0xcee0e1820b0aa5 0x11a42bb8313050d 0x4e405a833b073e 0xa2219dc335079a))))))) (q (q (q (q (q (q (w 0xa261ad884710ea 0xa243dc82df0ad5 0xcd409a81390676 0xc4c1254289837e) (w 0x83c23485770656 0x4e614483350272 0x166408580bb0899 0x9442d584cd0896)) (q (w 0x4e442385a90442 0x174409a83350512 0x5240ed4139802a 0x1c8c12885a1099a) (w 0x2c068870b0b92 0x2fc3fb80bb01a6 0xd6c17a849700f2 0x4e400a85d1026a))) (q (q (w 0x2c41b870680f3 0x1a1a068c7b90d72 0xff43a681a90442 0xe7c45e85bd04fe) (w 0x36c1ad8025050e 0x1e4068832d025e 0x22f42de42898272 0xb7e143827f073e)) (q (w 0xa2403a86390b72 0x4bc06d835b004a 0x4e403c80d1065a 0xff405681da80eb) (w 0xa1c16f84cd073e 0x9403a80bb04a2 0xcb409780db06b6 0x174409c807901a2)))) (q (q (q (w 0x167203ac937002a 0x1d62c28075026a 0x1fac1ac40798c02 0x8842f740ad8732) (w 0x2b405a40d18bda 0x41405480b10e82 0x2a603c80b9048a 0x2a408f80d30825)) (q (w 0x2a405f81e48153 0x36e1a885e08153 0xb04397836b0012 0x3bc081803d0986) (w 0x2a438584dd0436 0xf603c80150ba2 0x2a62b381330b31 0x2a409180bb0535))) (q (q (w 0x174407780fb0082 0x40e01e8585002a 0x41e01e8107067d 0xdb418b827b0b39) (w 0x41c004836b0d5a 0x1e4081812100fe 0x17440fe80a880ff 0x171c0534107802a)) (q (w 0xb5440140a7862e 0x41c053836b06de 0x2ec01e858500fe 0x48401d8079023e) (w 0x4cc2d2403b8206 0x9fc2b7407f8ae6 0xc2418f86930aee 0x1f8c1b6836f04e6))))) (q (q (q (q (w 0xdac01080b48207 0x122c156831702ae 0x1682010c1890206 0xc5c0028245087a) (w 0x9fc2d041038916 0xc2418f86930b52 0x1f8c1b6836f04e6 0x8409981bb0206)) (q (w 0x542e8818900fe 0xec01e80790b0a 0x23444f88c28043 0xf40d08021048a) (w 0x109c1ee40218076 0x9a03fc5e90852 0x35c1a6817502f6 0x1fa013c251091e))) (q (q (w 0x3401385ef097a 0x92c0f881630016 0x1fe06a851b002a 0x4fc0068163004d) (w 0x82c03f800b0bda 0xa7413d80ef041e 0x1cbc2e384430056 0xc2418b831d063e)) (q (w 0x39c13b400d8f72 0xdac1b783410012 0xec01083b3001a 0xf403c80150ba2) (w 0x34103833e801b 0x230c0c3400d807a 0x84c3dc883e8043 0x38c1278276804f)))) (q (q (q (w 0x9c004806b016a 0xdbc00685c900fa 0x2a015c07906d6 0x1a0c416803b831a) (w 0x1404783f9010e 0x172403e80150056 0x2240df402b801a 0x94407784cd023e)) (q (w 0xc7c05a803d88ce 0x174401380a90056 0x1f403c8585002a 0x842015c00d0b92) (w 0x1dc05c80ad0e1e 0x342e4807d0056 0xe440d7400d80f2 0xbc4173844505fa))) (q (q (w 0x143446c80dd0396 0x65c0cd831f065e 0x2e410880b5027a 0x1ae056887b0057) (w 0x1ac2c2812d0ad5 0x1d4300800d0b6a 0x6c47b861280d7 0x81c10785e30c32)) (q (w 0x18442db85c902de 0x3403a80150ba2 0x4ea03bc80f00d6 0x1d3c179407991da) (w 0x1f600a81fd06f2 0x5a403e82070bc5 0x2f4407807702de 0x161400a85d10b6e)))))) (q (q (q (q (q (w 0x1ac2e4800d00ea 0x44c2e840758172 0x72a03bc1c3002a 0x166203ec36b01ba) (w 0x1614093807708a2 0x1de00685b500ea 0xadc00d83cd0b31 0x17242e8869b0236)) (q (w 0x49c2d1801500d6 0x161400682f50b6a 0xbb203bc07500ee 0x19c09f811d040a) (w 0xc7c46c859b03da 0x2f403585c900ee 0x49c1b380150ba2 0x1d417a80eb0b6a))) (q (q (w 0x101203bc00d0b0a 0x209416587e301f2 0x1d417a836700ee 0xd142204075801a) (w 0x25c1d980091006 0x1de0068075004a 0x139a03fc63b0b81 0x8b401c808988fa)) (q (w 0x94c13f83a9028e 0x7640ed80a104b6 0x2f408e85690ae6 0x5842768287025a) (w 0x16e2050c251099a 0x9fc0d58229121e 0x16f439285b3054e 0x13b435880a10ac6)))) (q (q (q (w 0xa1c0b08251073e 0xc7c14e807f1046 0xdac1b685450612 0x25c01283b300ee) (w 0x3403585c900ea 0x3600a85d10b0a 0x1692012c321085d 0x15aa035c5ab056e)) (q (w 0xb3417b806b0252 0xdbc28488730b6a 0x94190836b045e 0x1af4006406b801a) (w 0x1724411811c80eb 0x2c05d869d06ae 0x98445981810212 0xb9c0c4822f0a12))) (q (q (w 0xdbc03a82ed01ce 0x16d400a85d1004a 0xc841b5806b1122 0xf340e6406b801a) (w 0x122c00280c7009a 0xdbc1b5800904ea 0x34035804d8642 0x8c0c5800a80d7)) (q (w 0xf3a03ac015021e 0xc841b780b700da 0x22c481811c80db 0x1724036826080ef) (w 0x7ac03a82ed00ee 0x23640e5802f0b6a 0x2ec36d85091166 0x5440f787f3016e))))) (q (q (q (q (w 0xc841b782cb06d6 0xdac117806d86d2 0x34190806b005e 0x1ac46e80150ba2) (w 0x7ac006406b801a 0x76a03bc80f00eb 0x1d409f407f8176 0x22e1ff861080eb)) (q (w 0xd42037c06f0b3d 0x16d403781f505da 0x1ac10280150ba2 0x1802037c07500ee) (w 0x21d40db409780d6 0x83444d81c30116 0x1a7409585a500d6 0x16d403b800d012e))) (q (q (w 0xbb408e408b80de 0x2ec074809300ae 0x174420087a104f2 0x1af403785b5002a) (w 0x6740cd800d0116 0x1be006869d00ee 0x1ac0378179102d 0x106c006406b801a)) (q (w 0x264229860080df 0x85c43a80d50612 0x1a740cd820b0016 0x2fc33f8041005e) (w 0x81408240778d02 0x19fc02080070416 0x232003c69d0d02 0x7c1c9808510ba)))) (q (q (q (w 0xc1c19288c1012a 0x2c0d480af042e 0x10403b800700ea 0x9e4037867f0d02) (w 0x1e006806b0196 0x7e148828f0501 0xa7430080d50411 0xc2443a808d0132)) (q (w 0xd9409b884e80eb 0x1d40d181af0282 0x6740cb819b003e 0xe8c07786810082) (w 0x174400381eb027e 0x89c1838301002a 0xd3c06587090db6 0x234433f80b102da))) (q (q (w 0x2c035806f001a 0x1ac33f86810082 0x95c003401f801a 0x340358681003e) (w 0xc141db8306800f 0x7e1e585bc801b 0x29a020c72f0859 0x15619080fb00aa)) (q (w 0xc1a020c0410fc5 0x3d2035c3050cbe 0x44138406580ca 0xe4149400f801e) (w 0x5408b406f806e 0x1de154825e80eb 0x22e002823501e1 0x23614f833903f5)))))))) (q (q (q (q (q (q (q (w 0x80c272830b03cd 0x1940da408d811a 0x30424140658402 0x462049c0650186) (w 0x67c085409580c2 0x99c1eb81ce812f 0x28615782988133 0xae415a83ed0371)) (q (w 0x2a621f85de814f 0x1df2057c2490889 0x2c63af8489059e 0x7843458321012d) (w 0x2de16487ac812f 0x31e05b80970bc1 0x142402082e706a5 0x35e05d830106d6))) (q (q (w 0x37606b842f06b9 0x374184809701a1 0x174406381610d6e 0x6fc17d4097802a) (w 0xe3c1ae85c90416 0xc842c285f1033e 0x70c0b086b706d6 0x174404b80c78012)) (q (w 0x2dc06e4097802a 0x25c0b086b7063e 0x25e00a85d1018e 0x172205bc93706b9) (w 0x1adc05b404b8096 0x7bc20640c782c2 0x1832063c0c7002a 0x19427a808d037e)))) (q (q (q (w 0x182c30085f101aa 0x1962f080c7012e 0x23404980f50129 0x35427a860b0c1a) (w 0x6fc046c1610d6e 0x25c2f880c30c02 0x17442f08065018e 0x106c0464065802a)) (q (w 0x30c30085f1081a 0x19404b801503fa 0x542e885e1018e 0x540bc840c80cb) (w 0x15c0b086b70856 0x23603280bb0c72 0xa64300829d04bd 0x1411a80ff0612))) (q (q (w 0x234032820100ae 0x2360cb88ee80cb 0x1834210823b0de9 0x1034049c60b0b0a) (w 0x25e0bc82ec812b 0x7e206bc45b01ad 0x1c03240dd80f6 0x101c373858080cb)) (q (w 0x1ac40de80e3838e 0x540f082510d16 0x39e302817d00ca 0x6fc303801b0c19) (w 0x17240738605037a 0x102c17082d28037 0x233405940e7881e 0x182a059c0d50a8e))))) (q (q (q (q (w 0x80400880b70da6 0x2cc07a80c3029a 0x181c30683d50ea2 0x146c30086050c06) (w 0x141c0b086b701aa 0x4603281bd03c2 0x233443f82ab00d1 0xe00184830926)) (q (w 0xc01a80330791 0x146c27a83d50ea2 0x46412c850f01aa 0x181430681610d6e) (w 0x30c06086010342 0x443018607036a 0x53c03281bd0036 0x1a7404a4003800e))) (q (q (w 0xc03a8015018e 0x70c00a85d100ca 0x180400184490006 0x5437384c88023) (w 0x78434585c90037 0x70c008803380ca 0xba424440038006 0x4611183010862)) (q (w 0x6f2034c30f00ed 0x1032001c0070006 0x76a03bc015012e 0x80402b81b30282) (w 0x25603b81e10d16 0x46402b83190361 0x6f404a81610d6e 0x5f400a80e2812b)))) (q (q (q (w 0x94435881e10d16 0x26c301409780ca 0x5f410e80b3822a 0x172403281610d6e) (w 0x8a439c867a816f 0x157c03587fd04f2 0x15a405d80bd00ae 0x6d408c81d50ade)) (q (w 0x2dc1c180830562 0x78428381610d6e 0x1ae2e4809700ca 0x58435b80010be1) (w 0x6032817d0166 0xaf41df83d3057d 0x1940be80b30002 0x6f42e4806b0786))) (q (q (w 0x60018605012a 0x5e422488210125 0x19403b807505da 0xd4400081c30002) (w 0xe0de80010386 0x13c4073845906e9 0x71c06180f50a06 0x784295868b01e6)) (q (w 0x172437381dc80d7 0xf040f0868b00d6 0xc1a881c70b92 0x70c00a80650002) (w 0x180400a85d10002 0x8aa000c5e1000e 0xe06180c10112 0xdc0c984810305)))))) (q (q (q (q (q (w 0x30c08a809b067a 0xe441e40378182 0x4201cc0610232 0xdc041401180fe) (w 0x8dc01640618b92 0xfc181887700d7 0x1194036832110de 0x2ec0cf86990322)) (q (w 0x542e680010222 0x1dc1d9835c80ef 0x20e0b086b70002 0x2260f58075027d) (w 0x542e6819f00ca 0x1942f283c100c2 0x4fa030c0150b9a 0x159c193807500e6))) (q (q (w 0x93402d80570b92 0x20c2ef80610402 0x16e03281610d6e 0xacc245806b0605) (w 0xc841b7836b007e 0x2ec000819f01ba 0x18600a85d1007f 0x6d400083b305d9)) (q (w 0xcc02d406180c2 0x1860e181bd00c2 0x1ae000804d033d 0x1b2039c089033d) (w 0x1cc019406d87be 0x542e8806500b6 0x2e417640338386 0xcc00081b5019e)))) (q (q (q (w 0x2019c00700c2 0x9fc2f6405b8766 0x91a030c5e50bd2 0x1adc03b82c300ae) (w 0xaec4068161036a 0xc42032c2ed0002 0xcc0da806b007e 0xbb400a85d1002a)) (q (w 0xce003805b00ca 0x67a01fc0b90001 0x400a85d1004a 0x1c019803f019e) (w 0x6d4036819e804b 0x9417680010222 0xd4a01fc0150ba2 0x14240f5888f0d82))) (q (q (w 0x67c22d836b06de 0xbb40198001036a 0x542e8803f004a 0x5c17f4033800e) (w 0x21bc17380ed005a 0x67c1b586890736 0xbb40da80bb08b6 0xfc0008033004a)) (q (w 0x600380150ba2 0x3bc00087b50b69 0x9603d8050802f 0xb600b84610bc1) (w 0x1ec012884b0309 0xf0c2f040258b92 0xb43028017004a 0x16540bc857c802f))))) (q (q (q (q (w 0x170437b82c70dea 0xb606681a4804b 0x21c1fc83150365 0xfe0e3866c8067) (w 0xdcc0a4803109ad 0x78428385b907a2 0xc60be82590a1e 0x36a028c0010b69)) (q (w 0x6a02dc68301de 0x17242f08251099a 0x324468800a8037 0x21ac37a86b90b0a) (w 0x182c306802d0842 0xa12016c0d50a6a 0x37c2b58607019a 0x58427d801b005a))) (q (q (w 0x5c028844900b6 0xfc2f040178c02 0x1812032c5c9005b 0x16c2e48017005a) (w 0x5e0288251091e 0x11c019402d8386 0x48a019c6830d7e 0x944266804780fe)) (q (w 0x15c17585e080b7 0x944358814900b6 0xa3402b804680b7 0x16c30140478b92) (w 0x16e30280330b92 0xb943e88835060d 0x1411a808f010a 0x15c022812080d7)))) (q (q (q (w 0x11612886b105d6 0x5c016806b00b5 0xfe401d401780a2 0x5e00b81bc805b) (w 0x170c07085350049 0xee227886a804b 0x123c26683f30bc1 0x54a02dc01b04a2)) (q (w 0x1ce01d806d82e2 0x1d63bb80bb0465 0x16d42f081c700e6 0x42da84170002) (w 0x1ce30080170892 0xec305878d0c19 0x105c03a80d50a8e 0x11242f08025038e))) (q (q (w 0x7b41f440758002 0x1dc03a860080ef 0x121202dc05b00e6 0x1d4c272842507b2) (w 0xe9c134840b05c6 0xa2c43f83a100d2 0x16f42e081c70daa 0x13ec2d885b30b72)) (q (w 0x141c06a851b02c2 0x96428781e10a56 0x2c06984b680d3 0x1a43ff828b0612) (w 0x12c2039c6070002 0x17242f880730662 0x94424785e1007e 0x5c000860500d2))))))) (q (q (q (q (q (q (w 0x1c54027406980b6 0x2ba027c5f50bfa 0x102c207841f059e 0x71c14586d50612) (w 0x16c42d985b90b7a 0x28a039c1e10a56 0x9941a882a900de 0xc243d1825f034a)) (q (w 0x103c20f82cf015e 0x13241b9814d0816 0x177c2fa85f9038e 0x7842958251099a) (w 0xe7c13181d080eb 0x10dc0578445059e 0x1ec20f879080f7 0x12a410f84ef0a62))) (q (q (w 0xb8c13480b1047a 0xb5c054887f0612 0x58427d85e90636 0x96428781e10a56) (w 0x21ac109803a80f7 0x13ec43f81ed0d82 0x403987ff02c2 0x1ec01f85c90c0e)) (q (w 0x1a4128848f00ea 0x180400b805b0c0a 0x98c1f385fe80d3 0x20412d40738bf2) (w 0xe7c114821500e6 0x5041cb839d083a 0x181401f84c90b92 0x13340b084ed02ba)))) (q (q (q (w 0x17840288251091e 0x1a6034805b002e 0x83401880490b91 0x16c42db802508aa) (w 0x218a012c6050002 0x5040468031802a 0x178401f84c90b92 0x123c2668605004a)) (q (w 0x57c47b402584a2 0x1722024c8b5002a 0x16c40e380490cda 0x22ac01840498002) (w 0x940f6804900ca 0x963028251091e 0x83423183b5027d 0x1a402d80250542))) (q (q (w 0x6fa018c1c3004b 0xef409d4049804a 0xeac21c84db0ce6 0xa2c101887f07aa) (w 0x16f42e085c30822 0x146c0b084fb0b66 0xea02dc0d50a8e 0x19fc34080fb003a)) (q (w 0xc2443a846906c2 0x58427d828b10fe 0x402d85f10c0e 0x21ac036401d8c0a) (w 0xc400b801d126e 0xd8200ec6010092 0xc610584690d3a 0xee33f891d0d01))))) (q (q (q (q (w 0x6941848217016a 0x58427d803110d6 0xc630081bf00a2 0x1d0c11883eb0421) (w 0x24dc4358153053a 0x7430081bf0062 0x5e0de8025002e 0x18f200ec1c50c0d)) (q (w 0xa1a002c309000a 0x194a012c6910612 0x73c44c83d9047e 0x108c2128091053a) (w 0x5143b380990816 0x16c41f786d5038e 0x35428d85bb0742 0x143c0f0852b0a0e))) (q (q (w 0xc600085b904b2 0x9413f800910f1 0x42dc83a10062 0x42de85c10892) (w 0xb444f8682804b 0xfc46384c88063 0x126128848f099a 0xdac184803d00c1)) (q (w 0xcda012c343004a 0x17a42f285ed0742 0x78428380150092 0x9601281be807b) (w 0x1ac4022805d0519 0x9400b404584a2 0xdac13b81be804b 0x12642a831f015a)))) (q (q (q (w 0x9600b8025082a 0x406a8535003d 0xb400d401f8386 0x940e1801f011e) (w 0xae0d1802a805b 0x16e06583210c3d 0x16c02ec0270169 0x70c00d801f0056)) (q (w 0x7e0128017005a 0xf402683b30169 0xb602880330b92 0x1e1a022c1490089) (w 0x19fc1b3802f0646 0x16d4017c05b0642 0x185a026c02d0002 0x21dc30581590612))) (q (q (w 0xf42e4802b004e 0x9e000802d0b6a 0x42da804d00b9 0xac02285c88057) (w 0xdac184806106ce 0xb42da80270012 0x5c00f86030002 0xc400d401f804a)) (q (w 0x6e028843b0386 0xc7c42a827706d5 0xae18f807c804f 0xdaa016c01b004e) (w 0xb4018c31f0012 0xccc0aa401b8036 0x170c2dd85bd0e36 0x6c06a85470002)))))) (q (q (q (q (q (w 0x133435880468003 0x1724373803304a2 0x5421d8033086a 0xac000c0010036) (w 0x40188001004e 0x600b8025003e 0x1f8c39782c50395 0x5c0c485450156)) (q (w 0x31401d40018002 0xccc10c401f8652 0x344210830906d6 0x151c22485ef0bda) (w 0x1832012c1c301aa 0x47c077860707c2 0x940e3810b0176 0x70c12884cd0892))) (q (q (w 0xae0d0815a804b 0x8a016c1a10921 0x6840ef40238342 0xee40985c88067) (w 0x172201ec4570b91 0x684010404590e2 0x5e00380168043 0xdfa023c0010116)) (q (w 0x6fc0ae841507c6 0xa8400b8001008e 0x4028806b008e 0x1c0004047800e) (w 0x5c00f80248003 0x1124014401f80a2 0x7c0288017004a 0x5c1a5801a803f)))) (q (q (q (w 0x4fc029800a8037 0x9c05f88df0db2 0x7bc0238017063e 0x6c0e1807703da) (w 0x1e4a00dc051003e 0x6c0ae80010076 0x401f86048003 0x133426481730282)) (q (w 0x178400d8251091e 0x144023802e8003 0x40df401f802e 0x942398016804b) (w 0x9400f803c804b 0x1812013c01b0096 0x1541b540298036 0x3bc01080090082))) (q (q (w 0x7c05a80b90786 0x178400080270052 0x9400b804700a2 0x11c15082d08003) (w 0x6c01280170002 0x5c02380488003 0xc400d82a10002 0xbbc00b8001008e)) (q (w 0x60de8001002e 0x28411487390805 0x7cc0004009855e 0x6e1e68000802f) (w 0x200fc4510001 0x404000402181fa 0x9e1038000804b 0x2014c1ff0001))))) (q (q (q (q (w 0x1b0c000402f840a 0xee1d180008063 0x201ec01701ed 0x1aec000403f808a) (w 0x5e00b80368003 0x27404f83c5081d 0x1a7c20440378182 0x1882020c3c50bba)) (q (w 0xa401f4045872a 0xc28581648053 0x117414c400391c2 0x176201fc3730806) (w 0x176c2eb85dd04d6 0x1261358604808f 0x188c314819911f9 0x11c30586070092))) (q (q (w 0x7c0a7825d0caa 0xbc41040498052 0x462024c0490097 0x58435b8201002e) (w 0x1360e081d6802f 0xdcc24083a70275 0xdc061817f02ee 0x1954100809b002e)) (q (w 0x524026852b04ba 0x15aa028c1e10d16 0xad411284e1057a 0x14e12e86550012) (w 0xb6c0d3819500f1 0xdcc0e483a70de6 0x16402985f7009e 0x14402b806300ce)))) (q (q (q (w 0x1a2c12e8655009a 0xa40a481e10a56 0x5fc241838a809f 0x26c01b80c302ce) (w 0x7842958201067a 0x97432a8149070e 0x17f445e857680a3 0xe7c028806700b2)) (q (w 0x13c0228627070e 0x97432a83f10292 0x13bc16940458052 0xb7412183ad0a16) (w 0x754110818f052a 0x108406a85350286 0x1bcc0b3818e809f 0x13c02681ab035a))) (q (q (w 0x80401b80c3009f 0x97435180d50a6a 0x186c0f0852b0d16 0xfb414b40378842) (w 0x17d42b782b5057a 0xdc02b806700b2 0xa402286210c46 0xd4378403787e2)) (q (w 0xb6c149800f07b6 0x4c0ed400f8136 0x1340e4800f0de6 0x5241d384d70816) (w 0x17042dd85c30daa 0x195401b85b90dee 0x784295868b04ba 0x9bc051400f8052))))))))) (q (q (q (q (q (w 0x9c201ac27d03a6 0x1bc01a814b0026 0x58435b82010232 0x97432a81310a8e) (w 0x9f2009c0d50a6a 0x29c24185d3119a 0x15c031805f0b9e 0x102c09880a50026)) (q (w 0xf142ed869f0bae 0x17542d780410bba 0x14d432a852b001e 0x7c06a825d03c2) (w 0x3e0a780490052 0xc1417482290f55 0x52405d87a30602 0xee42b740138052))) (q (q (w 0xd603380590bea 0x5e00b837300a1 0x24112801303b5 0x784345825d0caa) (w 0x2601480570292 0x9c4120800303b5 0x242fb837311fa 0x52400b806700be)) (q (w 0x97432a843707e2 0xe01481e10d16 0x80405e81ef0b11 0x232c20040098006) (w 0x17d42b7813f057a 0x15c0338059006a 0x16d401480030012 0x124007814f003e)))) (q (q (q (w 0xf2001c0070ba2 0x13b435b82a30072 0x35c300400982c2 0x80406180c10012) (w 0x260b086b70232 0x1894316835f009d 0x14d4266860d0012 0x944358838101aa)) (q (w 0xa410080c30182 0x3e0f181d28013 0x151c00485ff1232 0x151c007400981aa) (w 0x19c2ff891901aa 0x53c001804b0012 0x63a004c029003e 0x8c1cf860b0842))) (q (q (w 0x35429a860d1272 0x240ae80290066 0x16d400f814f0006 0x1edc0b581f68013) (w 0xa400f815d07ee 0x542e880030012 0x8e40064003800e 0x3e06c82548013)) (q (w 0x2606c80250011 0x1802009c0710241 0x13ec009804b06c2 0xec001867f02c2) (w 0xc01880138006 0x8a4152810c802f 0x21d43008153001a 0x36405f801f029e))))) (q (q (q (q (w 0x8400a80290012 0x5c0018013004a 0xc24008830c8013 0x13340b084fb003a) (w 0x184a006c2d904a2 0x151c00686190e36 0x1744373887501aa 0x15da006c0150c0a)) (q (w 0x1431f82ab07de 0x3940f44011803a 0x21d4373800d0022 0x784283816109f6) (w 0xb40a780150c0a 0x19fc00a802902ba 0x10c01387b5003e 0x492006c0030012))) (q (q (w 0x174c352874f00fe 0xa74337803e8023 0x141c0d28153000a 0x34025801103c2) (w 0x1334141802710ea 0xb40a7860504a2 0x10c00a802902ba 0xc004801f0cfe)) (q (w 0xc2002c0030076 0x240018005001e 0x137441b4005800e 0x22ea003c003023e) (w 0x94426681db02b2 0x185c18482f90056 0x540ae80bb008e 0x4fc013887704da)))) (q (q (w 0x53c00c804b005e 0x2a004c121023e 0xa406980090002 0xc08f81210032) (w 0x6003801f000a 0xc00084170061 0x36 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h59 h61 h80 h88 h95 h96 h107 h109 h111 h123 h125 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u90 := (R u94 (R u92 (R u82 Z1325 82) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s2541437 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u125 (R u94 Z1483 94) 125),(R (R (R Z2909 u88 88) u119 119) u128 128),(R (R Z4124 u45 45) u109 109)⟩,⟨Z342,Z1955,Z3325,Z342⟩,⟨Z656,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3773,Z656⟩,⟨Z1043,Z2594,Z3924,Z1043⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1735 98),Z2966,Z4156⟩,⟨(R u1 Z423 1),Z2016,Z3458,(R u1 Z423 1)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u107 Z2256 107),Z3829,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1129,Z2652,Z3955,Z1129⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1802 34),(R (R Z3096 u28 28) u59 59),(R u65 Z231 65)⟩,⟨Z524,Z2052,Z3569,Z524⟩,⟨Z917,Z2368,Z3864,Z917⟩,⟨Z1239,Z2700,Z3979,Z1239⟩⟩,⟨⟨Z315,(R (R Z1900 u97 97) u109 109),(R u125 Z3211 125),Z315⟩,⟨Z565,(R u34 Z2125 34),Z3637,Z565⟩,⟨(R Z969 u81 81),Z2459,Z3896,(R Z969 u81 81)⟩,⟨(R u92 Z1375 92),(R Z2779 u50 50),(R (R Z4055 u45 45) u109 109),(R u92 Z1375 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 (R u94 Z1530 94) 96),(R (R Z2933 u59 59) u61 61),(R (R Z4130 u45 45) u109 109)⟩,⟨Z347,(R Z1984 u55 55),Z3333,Z347⟩,⟨(R Z694 u30 30),Z2223,Z3789,(R Z694 u30 30)⟩,⟨Z1059,(R (R Z2619 u55 55) u59 59),Z3934,Z1059⟩⟩,⟨⟨Z184,Z1746,Z2978,Z4161⟩,⟨(R u65 Z443 65),Z2028,Z3465,(R u65 Z443 65)⟩,⟨Z779,Z2262,Z3835,Z779⟩,⟨(R Z1153 u55 55),Z2664,Z3959,(R Z1153 u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1828 98),(R u127 (R u125 Z3152 125) 127),(R u65 Z238 65)⟩,⟨Z543,Z2056,Z3577,Z543⟩,⟨Z935,Z2374,Z3874,Z935⟩,⟨Z1251,(R (R Z2724 u55 55) u61 61),(R (R Z4024 u45 45) u109 109),Z1251⟩⟩,⟨⟨Z323,(R u34 Z1910 34),(R u63 Z3246 63),Z323⟩,⟨(R u92 Z599 92),(R u98 Z2151 98),Z3680,(R u92 Z599 92)⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R Z2482 u111 111) u128 128),Z3906,(R u92 (R u82 Z998 82) 92)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z2789,Z4061,(R u96 (R u92 Z1427 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u94 (R Z1551 u90 90) 94),(R u125 Z2944 125),Z4136⟩,⟨Z378,Z1997,Z3341,Z378⟩,⟨Z724,Z2241,Z3806,Z724⟩,⟨(R Z1074 u81 81),Z2630,Z3938,(R Z1074 u81 81)⟩⟩,⟨⟨Z194,(R u107 Z1780 107),Z3003,Z4165⟩,⟨(R u65 Z450 65),Z2041,Z3496,(R u65 Z450 65)⟩,⟨Z786,Z2275,Z3847,Z786⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2678,Z3965,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z275,(R u98 Z1838 98),(R u127 (R u125 Z3165 125) 127),Z275⟩,⟨Z550,Z2074,Z3591,Z550⟩,⟨Z949,(R Z2379 u109 109),Z3880,Z949⟩,⟨(R u18 Z1297 18),(R Z2749 u119 119),(R (R Z4040 u45 45) u109 109),(R u18 Z1297 18)⟩⟩,⟨⟨Z331,(R u98 Z1932 98),(R u63 Z3267 63),Z331⟩,⟨Z621,(R u98 Z2160 98),Z3706,Z621⟩,⟨(R u82 Z1012 82),Z2488,Z3913,(R u82 Z1012 82)⟩,⟨(R u92 (R Z1444 u90 90) 92),Z2859,(R (R Z4104 u45 45) u109 109),(R u92 (R Z1444 u90 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z1571 63),(R u125 Z2957 125),Z4140⟩,⟨(R (R Z405 u80 80) u88 88),(R (R Z2009 u111 111) u119 119),Z3433,(R (R Z405 u80 80) u88 88)⟩,⟨Z748,(R u107 Z2252 107),Z3823,Z748⟩,⟨(R u82 Z1108 82),(R Z2644 u123 123),Z3945,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u107 Z1792 107),Z3085,(R u1 Z212 1)⟩,⟨(R (R Z509 u66 66) u90 90),Z2045,Z3539,(R (R Z509 u66 66) u90 90)⟩,⟨Z795,Z2343,Z3860,Z795⟩,⟨Z1189,Z2691,Z3975,Z1189⟩⟩,⟨⟨Z308,Z1852,(R (R Z3199 u30 30) u61 61),Z308⟩,⟨(R u107 Z556 107),(R u107 Z2106 107),Z3613,(R u107 Z556 107)⟩,⟨Z963,(R u63 Z2402 63),Z3884,Z963⟩,⟨(R (R Z1364 u28 28) u59 59),Z2757,Z4046,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z335,(R u98 Z1943 98),Z3317,Z335⟩,⟨Z645,(R u107 Z2205 107),Z3760,Z645⟩,⟨Z1032,Z2525,Z3917,Z1032⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z2883 u55 55),Z4110,(R (R Z1471 u30 30) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u125 Z1492 125),(R (R (R Z2910 u88 88) u119 119) u128 128),(R (R Z4127 u45 45) u109 109)⟩,⟨Z343,Z1958,Z3327,Z343⟩,⟨Z658,(R (R u107 Z2220 107) u123 123),Z3774,Z658⟩,⟨(R Z1048 u17 17),Z2598,Z3928,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1736 98),Z2968,Z4157⟩,⟨(R u1 Z424 1),Z2019,Z3462,(R u1 Z424 1)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u107 Z2257 107),Z3830,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1132,Z2653,Z3956,Z1132⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1813 34),(R u92 Z3117 92),(R u65 Z232 65)⟩,⟨Z529,Z2053,Z3572,Z529⟩,⟨Z922,Z2369,Z3866,Z922⟩,⟨Z1245,Z2707,Z3980,Z1245⟩⟩,⟨⟨Z317,(R (R Z1903 u97 97) u109 109),(R u125 (R u94 Z3212 94) 125),Z317⟩,⟨Z574,(R u34 Z2128 34),Z3639,Z574⟩,⟨Z970,Z2460,Z3897,Z970⟩,⟨(R (R Z1393 u95 95) u123 123),Z2781,Z4056,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 (R u94 Z1540 94) 96),(R (R Z2934 u59 59) u61 61),(R (R Z4131 u45 45) u109 109)⟩,⟨Z348,Z1985,Z3335,Z348⟩,⟨(R Z695 u30 30),Z2235,Z3793,(R Z695 u30 30)⟩,⟨Z1063,(R (R Z2620 u55 55) u59 59),Z3935,Z1063⟩⟩,⟨⟨Z185,(R (R Z1768 u33 33) u43 43),(R Z2991 u50 50),Z4162⟩,⟨(R u65 Z446 65),Z2031,Z3467,(R u65 Z446 65)⟩,⟨Z781,Z2266,Z3837,Z781⟩,⟨(R Z1154 u55 55),Z2665,Z3960,(R Z1154 u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1829 98),(R u127 (R u125 Z3154 125) 127),(R u65 Z239 65)⟩,⟨(R u107 Z545 107),Z2057,Z3578,(R u107 Z545 107)⟩,⟨Z936,Z2375,Z3875,Z936⟩,⟨Z1277,(R (R Z2726 u55 55) u61 61),Z4032,Z1277⟩⟩,⟨⟨Z328,(R u34 Z1911 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z328⟩,⟨(R u92 Z611 92),(R u98 Z2152 98),Z3684,(R u92 Z611 92)⟩,⟨(R u82 Z1000 82),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z3908 u45 45) u109 109),(R u82 Z1000 82)⟩,⟨(R u96 (R u92 Z1437 92) 96),Z2795,Z4062,(R u96 (R u92 Z1437 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z1566 63),Z2946,Z4137⟩,⟨(R (R Z400 u80 80) u88 88),(R (R Z2005 u111 111) u119 119),Z3385,(R (R Z400 u80 80) u88 88)⟩,⟨Z725,Z2242,Z3810,Z725⟩,⟨(R u18 Z1077 18),Z2636,Z3939,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u107 Z1781 107),(R (R Z3016 u90 90) u114 114),Z4167⟩,⟨Z460,Z2042,Z3524,Z460⟩,⟨Z788,Z2329,Z3854,Z788⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2679,Z3969,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z276,(R u98 Z1839 98),(R u125 (R Z3175 u109 109) 125),Z276⟩,⟨(R u107 Z551 107),(R (R (R Z2086 u33 33) u43 43) u45 45),Z3593,(R u107 Z551 107)⟩,⟨Z950,(R Z2380 u109 109),Z3881,Z950⟩,⟨(R (R Z1311 u28 28) u30 30),Z2753,Z4041,(R (R Z1311 u28 28) u30 30)⟩⟩,⟨⟨Z332,(R u98 Z1936 98),(R u63 Z3269 63),Z332⟩,⟨Z630,(R u98 Z2161 98),Z3756,Z630⟩,⟨Z1023,Z2499,Z3914,Z1023⟩,⟨Z1447,Z2872,Z4105,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z1572 63),Z2958,Z4153⟩,⟨Z406,(R (R Z2010 u111 111) u119 119),Z3437,Z406⟩,⟨Z749,(R u107 Z2253 107),Z3826,Z749⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z2645 u119 119) u123 123),Z3949,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1795 u97 97),(R Z3092 u59 59),(R u65 Z221 65)⟩,⟨Z512,Z2046,Z3540,Z512⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2345,Z3861,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1192,(R Z2696 u114 114),Z3976,Z1192⟩⟩,⟨⟨Z309,Z1881,(R (R Z3200 u30 30) u61 61),Z309⟩,⟨(R u107 Z557 107),(R (R Z2115 u97 97) u109 109),Z3620,(R u107 Z557 107)⟩,⟨(R Z964 u81 81),Z2435,Z3885,(R Z964 u81 81)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2762,Z4048,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z336,(R u98 Z1944 98),Z3318,Z336⟩,⟨Z646,(R u107 Z2211 107),Z3762,Z646⟩,⟨Z1037,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3918,Z1037⟩,⟨(R Z1473 u61 61),(R Z2884 u55 55),Z4111,(R Z1473 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 (R u94 Z1528 94) 96),(R (R Z2911 u88 88) u128 128),(R (R Z4128 u45 45) u109 109)⟩,⟨Z344,(R Z1982 u55 55),Z3328,Z344⟩,⟨(R Z669 u109 109),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3784,(R Z669 u109 109)⟩,⟨Z1052,(R (R Z2615 u55 55) u59 59),(R (R Z3930 u45 45) u109 109),Z1052⟩⟩,⟨⟨Z146,(R u98 Z1739 98),Z2969,Z4158⟩,⟨(R u1 Z426 1),Z2020,Z3463,(R u1 Z426 1)⟩,⟨(R (R Z776 u95 95) u111 111),(R u107 Z2259 107),Z3832,(R (R Z776 u95 95) u111 111)⟩,⟨Z1141,Z2655,Z3957,Z1141⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1826 98),(R (R Z3118 u123 123) u128 128),(R u65 Z233 65)⟩,⟨Z539,Z2054,Z3574,Z539⟩,⟨Z926,Z2370,Z3868,Z926⟩,⟨Z1247,(R (R Z2721 u55 55) u61 61),Z4017,Z1247⟩⟩,⟨⟨Z318,Z1905,(R u63 Z3235 63),Z318⟩,⟨(R Z588 u28 28),(R u98 Z2145 98),Z3641,(R Z588 u28 28)⟩,⟨(R u18 Z974 18),Z2461,Z3901,(R u18 Z974 18)⟩,⟨(R u96 (R u92 Z1425 92) 96),Z2782,Z4059,(R u96 (R u92 Z1425 92) 96)⟩⟩⟩,⟨⟨⟨Z88,(R u96 (R u94 Z1541 94) 96),(R (R Z2935 u59 59) u61 61),(R (R Z4132 u45 45) u109 109)⟩,⟨Z349,Z1988,Z3337,Z349⟩,⟨(R u94 Z707 94),Z2236,Z3800,(R u94 Z707 94)⟩,⟨Z1065,Z2623,Z3936,Z1065⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1770 u33 33) u43 43),Z2992,Z4163⟩,⟨(R u65 Z447 65),Z2039,Z3488,(R u65 Z447 65)⟩,⟨Z782,Z2267,Z3839,Z782⟩,⟨(R Z1155 u55 55),(R Z2670 u50 50),Z3963,(R Z1155 u55 55)⟩⟩,⟨⟨Z249,(R u98 Z1836 98),(R u127 (R u125 Z3161 125) 127),Z249⟩,⟨(R u107 Z547 107),Z2060,Z3579,(R u107 Z547 107)⟩,⟨Z937,(R Z2376 u109 109),Z3876,Z937⟩,⟨(R (R Z1282 u81 81) u90 90),(R u125 Z2743 125),Z4034,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z329,(R u34 Z1917 34),(R u63 Z3265 63),Z329⟩,⟨(R Z613 u80 80),(R u98 Z2154 98),Z3686,(R Z613 u80 80)⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3909,(R u92 (R u82 Z1010 82) 92)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z2804 u114 114),Z4063,(R u96 (R u92 Z1438 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z1568 63),(R u125 Z2955 125),Z4138⟩,⟨(R Z401 u80 80),(R Z2006 u111 111),Z3397,(R Z401 u80 80)⟩,⟨Z735,Z2243,Z3813,Z735⟩,⟨(R u18 Z1089 18),(R (R Z2641 u119 119) u123 123),Z3940,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u107 Z1789 107),(R (R Z3017 u90 90) u114 114),(R u1 Z207 1)⟩,⟨Z471,Z2043,Z3536,Z471⟩,⟨Z790,Z2341,Z3858,Z790⟩,⟨(R (R Z1181 u95 95) u119 119),Z2680,(R (R Z3971 u45 45) u109 109),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z282,(R u98 Z1840 98),Z3177,Z282⟩,⟨(R u107 Z554 107),(R u107 Z2093 107),Z3594,(R u107 Z554 107)⟩,⟨Z952,(R u63 Z2390 63),Z3882,Z952⟩,⟨Z1355,Z2755,Z4044,Z1355⟩⟩,⟨⟨Z333,(R u98 Z1937 98),(R u63 Z3270 63),Z333⟩,⟨Z632,(R u107 Z2198 107),Z3758,Z632⟩,⟨Z1025,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3915,Z1025⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z2880 u55 55),Z4108,(R (R Z1469 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z1573 63),(R Z2962 u123 123),Z4154⟩,⟨(R u1 Z420 1),Z2011,Z3439,(R u1 Z420 1)⟩,⟨Z750,(R u107 Z2254 107),Z3827,Z750⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2646 u119 119) u123 123),(R (R Z3951 u45 45) u109 109),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u65 Z225 65),Z1799,(R (R Z3093 u28 28) u59 59),(R u65 Z225 65)⟩,⟨Z518,Z2047,Z3542,Z518⟩,⟨(R u82 Z906 82),Z2348,Z3862,(R u82 Z906 82)⟩,⟨Z1235,(R Z2697 u114 114),Z3977,Z1235⟩⟩,⟨⟨Z310,Z1882,(R (R Z3201 u30 30) u61 61),Z310⟩,⟨(R u107 Z558 107),(R u34 Z2119 34),Z3632,(R u107 Z558 107)⟩,⟨(R Z966 u81 81),Z2456,Z3886,(R Z966 u81 81)⟩,⟨(R Z1367 u59 59),Z2767,Z4049,(R Z1367 u59 59)⟩⟩,⟨⟨Z340,(R u98 Z1948 98),Z3319,Z340⟩,⟨Z647,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3763,Z647⟩,⟨Z1038,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3919,Z1038⟩,⟨(R u94 Z1481 94),(R (R Z2906 u119 119) u128 128),Z4112,(R u94 Z1481 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 (R u94 Z1529 94) 96),Z2912,(R (R Z4129 u45 45) u109 109)⟩,⟨Z346,(R Z1983 u55 55),Z3331,Z346⟩,⟨Z671,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3787,Z671⟩,⟨Z1053,(R (R Z2616 u55 55) u59 59),Z3931,Z1053⟩⟩,⟨⟨Z159,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2977,Z4160⟩,⟨(R u65 Z434 65),Z2021,Z3464,(R u65 Z434 65)⟩,⟨Z778,Z2261,Z3833,Z778⟩,⟨(R Z1151 u55 55),Z2656,Z3958,(R Z1151 u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1827 98),(R u127 (R u125 Z3151 125) 127),(R u65 Z237 65)⟩,⟨(R u107 Z542 107),Z2055,Z3575,(R u107 Z542 107)⟩,⟨Z934,Z2371,Z3873,Z934⟩,⟨Z1248,(R (R Z2722 u55 55) u61 61),Z4018,Z1248⟩⟩,⟨⟨Z320,(R u34 Z1906 34),(R u63 Z3236 63),Z320⟩,⟨(R Z590 u28 28),(R u98 Z2148 98),Z3644,(R Z590 u28 28)⟩,⟨(R u18 Z983 18),Z2472,Z3902,(R u18 Z983 18)⟩,⟨(R u96 (R u92 Z1426 92) 96),Z2783,Z4060,(R u96 (R u92 Z1426 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 (R u94 Z1542 94) 96),(R (R Z2938 u59 59) u61 61),Z4135⟩,⟨Z377,Z1991,Z3339,Z377⟩,⟨(R Z719 u80 80),Z2240,Z3803,(R Z719 u80 80)⟩,⟨(R Z1070 u81 81),Z2624,Z3937,(R Z1070 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),(R u107 Z1777 107),Z2994,Z4164⟩,⟨(R u65 Z449 65),Z2040,Z3495,(R u65 Z449 65)⟩,⟨Z784,Z2268,Z3841,Z784⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z2673 u50 50),Z3964,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z261,(R u98 Z1837 98),(R u127 (R u125 Z3163 125) 127),Z261⟩,⟨(R u107 Z548 107),Z2064,Z3589,(R u107 Z548 107)⟩,⟨Z948,(R Z2378 u109 109),Z3879,Z948⟩,⟨(R (R Z1286 u81 81) u90 90),(R u125 Z2746 125),Z4038,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z330,(R u34 Z1922 34),(R u63 Z3266 63),Z330⟩,⟨Z618,(R u98 Z2157 98),Z3697,Z618⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3912,(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z2805 u114 114),Z4064,(R u96 (R u92 Z1439 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z1569 63),(R u125 Z2956 125),Z4139⟩,⟨(R (R Z403 u80 80) u88 88),(R (R Z2008 u111 111) u119 119),Z3399,(R (R Z403 u80 80) u88 88)⟩,⟨Z747,(R u107 Z2250 107),Z3817,Z747⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z2642 u119 119) u123 123),Z3944,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u1 Z211 1),(R u107 Z1790 107),Z3071,(R u1 Z211 1)⟩,⟨Z472,Z2044,Z3538,Z472⟩,⟨Z792,Z2342,Z3859,Z792⟩,⟨Z1186,Z2690,Z3972,Z1186⟩⟩,⟨⟨Z300,(R u98 Z1841 98),(R Z3198 u61 61),Z300⟩,⟨Z555,(R u107 Z2094 107),Z3596,Z555⟩,⟨Z961,(R u63 Z2392 63),Z3883,Z961⟩,⟨(R (R Z1363 u28 28) u59 59),Z2756,Z4045,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z334,(R u98 Z1942 98),(R u63 Z3272 63),Z334⟩,⟨(R Z643 u45 45),(R u107 Z2200 107),Z3759,(R Z643 u45 45)⟩,⟨Z1027,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3916,Z1027⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z2881 u55 55),Z4109,(R (R Z1470 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2965,Z4155⟩,⟨(R u1 Z421 1),Z2013,Z3445,(R u1 Z421 1)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u107 Z2255 107),Z3828,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1121 82),Z2647,Z3952,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 Z1801 34),(R (R Z3094 u28 28) u59 59),(R u65 Z227 65)⟩,⟨Z520,Z2051,Z3543,Z520⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114),Z2367,Z3863,(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114)⟩,⟨Z1236,(R Z2699 u114 114),Z3978,Z1236⟩⟩,⟨⟨Z314,Z1894,(R u125 Z3209 125),Z314⟩,⟨Z559,(R u34 Z2122 34),Z3635,Z559⟩,⟨(R Z967 u81 81),Z2458,Z3895,(R Z967 u81 81)⟩,⟨(R u92 Z1370 92),Z2768,Z4053,(R u92 Z1370 92)⟩⟩,⟨⟨Z341,(R u98 Z1949 98),Z3321,Z341⟩,⟨Z652,(R (R u107 Z2218 107) u111 111),Z3765,Z652⟩,⟨Z1039,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3923,Z1039⟩,⟨(R u125 (R u94 Z1482 94) 125),(R (R (R Z2907 u88 88) u119 119) u128 128),Z4113,(R u125 (R u94 Z1482 94) 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
