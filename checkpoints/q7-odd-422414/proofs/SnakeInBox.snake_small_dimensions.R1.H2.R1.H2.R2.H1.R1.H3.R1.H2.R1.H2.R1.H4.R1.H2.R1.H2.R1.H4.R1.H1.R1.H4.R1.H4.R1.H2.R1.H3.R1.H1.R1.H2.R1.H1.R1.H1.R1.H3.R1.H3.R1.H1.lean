import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 86871887822876) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 12684992683) (lf 114363102478534) (lf 66528306159701)) (node (node (lf 1812111379) (lf 119858981978166) (lf 1812111379) (lf 1812111379)) (lf 4094074931) (lf 1777753) (lf 3350935)) (node (node (lf 121506572230805) (lf 1966309) (lf 121506572230805) (lf 121506572230805)) (lf 103916399648923) (lf 9298167940976811344076) (lf 3506491)) (node (lf 1876149) (lf 5436416071) (lf 13282196222757233557544) (lf 3359091))) (node (node (node (lf 1812062219) (lf 138548935098396) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417102) (lf 132505178595529) (lf 2039929)) (node (node (lf 17044108140563) (lf 126456320278586) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 14564270233) (lf 3522841)) (node (node (lf 10551960966121102983182) (lf 16242311282) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 8389107765) (lf 12986944728738600517712) (lf 3342661)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 13355929156955920744490) (lf 3375485))) (node (node (node (lf 1171471) (lf 138549069316126) (lf 1171471) (lf 1171471)) (lf 11215841098488869093392) (lf 12470512450370236071954) (lf 1121530463204868280)) (node (node (lf 972878685320454280) (lf 119860592590926) (lf 972878685320454280) (lf 972878685320454280)) (lf 3825655861) (lf 120960977617050) (lf 3260709)) (node (lf 6509830175) (lf 175925887434800) (lf 106994141370980030466244642) (lf 3473755)) (node (lf 15637881001) (lf 128657491869899) (lf 139104396091627) (lf 100065222246416))) (node (node (node (lf 11745353871) (lf 102266258800686) (lf 11745353871) (lf 11745353871)) (lf 32439284424723) (lf 14832804051) (lf 2072825)) (node (node (lf 85232590957988797898440714) (lf 133055537627226) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136901614297241) (lf 105180088500219139439820828) (lf 3211569)) (node (lf 123705863938201) (lf 1876173) (lf 56631493189671) (lf 3457383)) (node (lf 129205167038635) (lf 14027432077) (lf 1990771) (lf 10200834072)))) (node (node (node (node (lf 1368207) (lf 102265050841116) (lf 1368207) (lf 1368207)) (lf 11879686285) (lf 113813011087502) (lf 68727597867093)) (node (node (lf 3422740499) (lf 126456051843126) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 66526963769417) (lf 3514795)) (node (node (lf 121506572181645) (lf 16644874360) (lf 121506572181645) (lf 121506572181645)) (lf 103366643826842) (lf 9298154428528259072156) (lf 3375425)) (node (lf 56628003282983) (lf 7047094345) (lf 136904835915977) (lf 3506547))) (node (node (node (lf 5033385995) (lf 102265185058846) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 123709085556881) (lf 66527500640313)) (node (node (lf 1252030384833749010) (lf 136351925076026) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 30239992635415) (lf 9150593986187708924056) (lf 3391773)) (node (node (lf 10738720922) (lf 138554706460786) (lf 10738720922) (lf 10738720922)) (lf 95509714816837451367415836) (lf 12986944727638820388896) (lf 3359055)) (node (lf 3288670247) (lf 58829979623499) (lf 130307900137643) (lf 3359103))) (node (node (node (lf 43433863553039) (lf 548899) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849705) (lf 133055538430163) (lf 68727329235005)) (node (node (lf 17044376608779) (lf 126457662455886) (lf 17044376608779) (lf 17044376608779)) (lf 66524279136297) (lf 1810525) (lf 3211559)) (node (lf 6509830173) (lf 581699) (lf 133056612303075) (lf 3375457)) (node (lf 32438747504683) (lf 7315497035) (lf 130307900154029) (lf 119856431841296))) (node (node (node (lf 927837191354318991) (lf 123156980039726) (lf 927837191354318991) (lf 927837191354318991)) (lf 92484965266054652776169490) (lf 16443449557) (lf 2040033)) (node (node (lf 120409073901723) (lf 15369764960) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424494424216) (lf 139103322218715) (lf 3326259)) (node (lf 1008894837821472912) (lf 56630151028807) (lf 1612345298024710182) (lf 3309929)) (node (lf 128655344107691) (lf 1695823) (lf 1666395641519816754) (lf 10201096216)))) (node (node (node (node (lf 10268844169) (lf 123155772080156) (lf 10268844169) (lf 10268844169)) (lf 15906218125) (lf 53331750412305) (lf 139104933028083)) (node (node (lf 5570453523) (lf 136351656640566) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 12691900403601361141784) (lf 3244303)) (node (node (lf 8117414157133615939724) (lf 16108011622) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4094124085) (lf 6510338079) (lf 3506497)) (node (lf 10847144912192706764834) (lf 14027399367) (lf 9150634525732254580904) (lf 3342709))) (node (node (node (lf 9887797121270329483274) (lf 123155906297886) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 96768768655502) (lf 132506252353681) (lf 1693419987324829752)) (node (node (lf 119307817394325) (lf 15033172035) (lf 119307817394325) (lf 119307817394325)) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3408159)) (node (lf 1318945) (lf 139100906021037) (lf 123709622460577) (lf 3260753)) (node (lf 7046832169) (lf 99740291233316286277107722) (lf 129758144315562) (lf 3473791))) (node (node (node (lf 43433863667727) (lf 1876003) (lf 43433863667727) (lf 43433863667727)) (lf 797232803100295312) (lf 7852433491) (lf 1711436585662906428)) (node (node (lf 32437673615379) (lf 136353267253326) (lf 32437673615379) (lf 32437673615379)) (lf 3825541145) (lf 53332555816989) (lf 3309867)) (node (lf 6509830161) (lf 598083) (lf 958565) (lf 3514795)) (node (lf 58827831894059) (lf 7315628109) (lf 8855504637150434525356) (lf 126453501706256))) (node (node (node (lf 82209907429036952849072140) (lf 128654538260526) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133602945179827) (lf 9003002018649834406036) (lf 3187075)) (node (node (lf 119859250970779) (lf 133055940280416) (lf 119859250970779) (lf 119859250970779)) (lf 33539064422427) (lf 139103053766861) (lf 3473719)) (node (lf 417827) (lf 127007486189767) (lf 127558852821158) (lf 3441003)) (node (lf 3020251149) (lf 43435743043599) (lf 134706483585203) (lf 10201374744)))) (node (node (node (node (lf 13490135177) (lf 128653330300956) (lf 13490135177) (lf 13490135177)) (lf 26941189349391) (lf 123709085573325) (lf 134706483601589)) (node (node (lf 99516339658901) (lf 119859250413626) (lf 99516339658901) (lf 99516339658901)) (lf 16443187381) (lf 15101272265) (lf 3211543)) (node (node (lf 18144022454295) (lf 16108044394) (lf 18144022454295) (lf 18144022454295)) (lf 68723570860085) (lf 1843297) (lf 3195205)) (node (lf 12282306727) (lf 14564335817) (lf 59930564976683) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 128653464518686) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 63228026200147) (lf 16712016089)) (node (node (lf 828750302635262088) (lf 1966147) (lf 828750302635262088) (lf 828750302635262088)) (lf 101167352135846) (lf 121510733439131) (lf 3522847)) (node (lf 2214846489) (lf 1135011022027194524) (lf 1859683) (lf 3342675)) (node (lf 15637749927) (lf 129207314800843) (lf 68726792478797) (lf 85771570872336))) (node (node (node (lf 13892722831) (lf 16241279011) (lf 13892722831) (lf 13892722831)) (lf 32439284441139) (lf 7852499029) (lf 16980549821)) (node (node (lf 50031738740763) (lf 15369715802) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974297) (lf 53332555767837) (lf 3440943)) (node (lf 88521357598865) (lf 1679561) (lf 2007269) (lf 3342691)) (node (lf 90068884478223274941366282) (lf 15906480331) (lf 16175145169) (lf 136349106503696))) (node (node (node (lf 7674638247921714299016) (lf 138550143057966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133053122248883) (lf 1769682) (lf 3260675)) (node (node (lf 85837127663781805736280076) (lf 15436914790) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414163272302936090) (lf 123709890863261) (lf 3359035)) (node (lf 1482921) (lf 15503843527) (lf 1908841) (lf 3309933)) (node (lf 7315267629) (lf 12322848423588720623630) (lf 134156727763122) (lf 16107372568))))) (node (node (node (node (node (lf 1171593) (lf 10469269532) (lf 1171593) (lf 1171593)) (lf 11611234445) (lf 936862535504150670) (lf 66528306159669)) (node (node (lf 3422724115) (lf 123157516910646) (lf 3422724115) (lf 3422724115)) (lf 7852171315) (lf 66526963769429) (lf 3416479)) (node (node (lf 121506572230797) (lf 16241279077) (lf 121506572230797) (lf 121506572230797)) (lf 103916399583387) (lf 8265136760400524181660) (lf 3522875)) (node (lf 125356406571176) (lf 5973286983) (lf 136905372803303) (lf 3391859))) (node (node (node (lf 2885804043) (lf 10603487262) (lf 2885804043) (lf 2885804043)) (lf 1360113478899384334) (lf 114912858284177) (lf 66528306077785)) (node (node (lf 30238247673875) (lf 128655343566906) (lf 30238247673875) (lf 30238247673875)) (lf 31339772796967) (lf 16711884953) (lf 3162395)) (node (node (lf 10551960966121102950414) (lf 16644964472) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 4094009373) (lf 12986944728738600517664) (lf 3162439)) (node (lf 15503581351) (lf 1663051) (lf 1630361895557480490) (lf 3391869))) (node (node (node (lf 17043571204107) (lf 11677319203) (lf 17043571204107) (lf 17043571204107)) (lf 97318524526737) (lf 14698586323) (lf 2072701)) (node (node (lf 7969822190145161560200) (lf 123159127523406) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655849) (lf 120960977551514) (lf 3309861)) (node (lf 2214830105) (lf 175925887434784) (lf 133606435250403) (lf 3490139)) (node (lf 15637749897) (lf 1679437) (lf 132507057873101) (lf 102264245534736))) (node (node (node (lf 13892837519) (lf 11677491246) (lf 13892837519) (lf 13892837519)) (lf 63225878470707) (lf 16443416787) (lf 2072817)) (node (node (lf 102815008792731) (lf 136354072559706) (lf 102815008792731) (lf 102815008792731)) (lf 1116994424628740264) (lf 105181121517887267174711324) (lf 3162419)) (node (lf 123705863938193) (lf 1876181) (lf 1612345848116297798) (lf 3539303)) (node (lf 129205167055019) (lf 15906611405) (lf 64329148555315) (lf 95667712540696)))) (node (node (node (node (lf 1630351) (lf 10469531676) (lf 1630351) (lf 1630351)) (lf 15906250925) (lf 1712209) (lf 68727597867061)) (node (node (lf 5570224147) (lf 128655075131446) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 53332287234073) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 16912449637) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103366643761306) (lf 9298167940976408625308) (lf 3408193)) (node (lf 56628540153895) (lf 5436416009) (lf 136904835915945) (lf 3539315))) (node (node (node (lf 1155085) (lf 10603749406) (lf 1155085) (lf 1155085)) (lf 96768768688294) (lf 132505178579089) (lf 1693419988130267224)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 1396146674501828646) (lf 1794139) (lf 3490077)) (node (node (lf 87971601793166) (lf 138555109113976) (lf 87971601793166) (lf 87971601793166)) (lf 103916399665309) (lf 15101305049) (lf 3408207)) (node (lf 3825541159) (lf 58829979639883) (lf 129207851638955) (lf 3383707))) (node (node (node (lf 25840603750411) (lf 13825064995) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849681) (lf 1744981) (lf 68726792364093)) (node (node (lf 32437673631771) (lf 128656685744206) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136281) (lf 53332555817045) (lf 3309863)) (node (lf 2214797329) (lf 614467) (lf 827491) (lf 3408225)) (node (lf 58827026571307) (lf 6241787981) (lf 132507057627309) (lf 123154966773776))) (node (node (node (lf 1187857) (lf 11677769774) (lf 1187857) (lf 1187857)) (lf 92487031301390908245950482) (lf 14564368533) (lf 1974497)) (node (node (lf 102265185861787) (lf 126458870415456) (lf 102265185861787) (lf 102265185861787)) (lf 1531963) (lf 123709890977949) (lf 3359031)) (node (lf 1008894837687255184) (lf 1468216364308684866) (lf 128108608413863) (lf 3342697)) (node (lf 1417261) (lf 44535523139655) (lf 1666395641519685682) (lf 113259898847256)))) (node (node (node (node (lf 11342585993) (lf 10469810204) (lf 11342585993) (lf 11342585993)) (lf 8707709976289488486540) (lf 53331750395921) (lf 136905641320629)) (node (node (lf 46732801187861) (lf 138550679928886) (lf 46732801187861) (lf 46732801187861)) (lf 16443154611) (lf 15101272277) (lf 3457297)) (node (node (lf 8117414155484147122316) (lf 133056342933606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4094124077) (lf 6376087631) (lf 3522881)) (node (lf 100617059377319) (lf 14564270279) (lf 9150666052578913616040) (lf 3252619))) (node (node (node (lf 9887797121271134789642) (lf 10604027934) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96218677297294) (lf 8855446076609906966728) (lf 16712114361)) (node (node (lf 119307280490633) (lf 1876035) (lf 119307280490633) (lf 119307280490633)) (lf 101167352135846) (lf 12765570287955624935450) (lf 3440927)) (node (lf 18144022470681) (lf 139100906021021) (lf 15101272225) (lf 3162451)) (node (lf 7046897705) (lf 120410416455883) (lf 1062978719843958954) (lf 3506559))) (node (node (node (lf 9961593105863934074890) (lf 15435874339) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 1080961229026328744) (lf 6241853525) (lf 1711436585126035516)) (node (node (lf 50029859659795) (lf 138552290541646) (lf 50029859659795) (lf 50029859659795)) (lf 8120639529) (lf 68725718605909) (lf 3326251)) (node (lf 88521357631641) (lf 696397) (lf 1876195) (lf 3539297)) (node (lf 58827026554891) (lf 7315496973) (lf 9298240007367613317292) (lf 128652524994576))) (node (node (node (lf 114910844559497) (lf 16107552814) (lf 114910844559497) (lf 114910844559497)) (lf 133603213615283) (lf 14564352199) (lf 3195139)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (lf 32439015923739) (lf 121510733389981) (lf 3506487)) (node (lf 811043) (lf 13893181639) (lf 1044962122311188646) (lf 3457387)) (node (lf 7315234859) (lf 52232104534031) (lf 133605898215603) (lf 15369175064)))) (node (node (node (node (lf 92919001391241) (lf 16107405340) (lf 92919001391241) (lf 92919001391241)) (lf 26941189316623) (lf 132505178595533) (lf 9150688575524852891828)) (node (node (lf 117108525703317) (lf 123157785346106) (lf 117108525703317) (lf 117108525703317)) (lf 12685058197) (lf 16711950553) (lf 3375385)) (node (node (lf 18144022454287) (lf 133056611369066) (lf 18144022454287) (lf 18144022454287)) (lf 68723570860077) (lf 53332555800657) (lf 3227973)) (node (lf 127005875314855) (lf 15638143177) (lf 1630362445917470794) (lf 3506553))) (node (node (node (lf 94568470151309) (lf 16107421726) (lf 94568470151309) (lf 94568470151309)) (lf 3288719377) (lf 63227623530515) (lf 16712016057)) (node (node (lf 972865490711117960) (lf 16241279043) (lf 972865490711117960) (lf 972865490711117960)) (lf 12349530278) (lf 121510733373595) (lf 3178789)) (node (lf 53328528793625) (lf 4094107697) (lf 63229100089443) (lf 3211609)) (node (lf 12416589993) (lf 119860593524939) (lf 68726792478765) (lf 86871082516496))) (node (node (node (lf 96217938927759) (lf 16643981347) (lf 96217938927759) (lf 96217938927759)) (lf 63225610018867) (lf 6241820693) (lf 16980484317)) (node (node (lf 50031738707987) (lf 126458467762266) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297269) (lf 68725987057741) (lf 3457327)) (node (lf 123705863954585) (lf 1745097) (lf 1892455) (lf 3359079)) (node (lf 90068884532266470469812234) (lf 13758980237) (lf 16175145137) (lf 138548129792016))) (node (node (node (lf 7674638256168252850316) (lf 102266795671606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133053390684339) (lf 14497235142) (lf 3285391)) (node (node (lf 85837127663781805736230924) (lf 15704342629) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11584825526706189451290) (lf 139103322218653) (lf 3391803)) (node (lf 1876137) (lf 1695943) (lf 66527500755017) (lf 3342701)) (node (lf 7315365933) (lf 12322848423588720590862) (lf 133605831098546) (lf 133051108442136))))) (node (node (node (node (node (lf 1368201) (lf 95667980976156) (lf 1368201) (lf 1368201)) (lf 15906218155) (lf 114363102478478) (lf 68727329415253)) (node (node (lf 5570207763) (lf 12214640694) (lf 5570207763) (lf 5570207763)) (lf 4094107701) (lf 53332287332377) (lf 3449251)) (node (node (lf 121508719730843) (lf 16242221170) (lf 121508719730843) (lf 121508719730843)) (lf 102816351084699) (lf 9298167940976811344028) (lf 3277117)) (node (lf 1368103) (lf 7047028807) (lf 132506789404873) (lf 3424627))) (node (node (node (lf 5033287691) (lf 95668115193886) (lf 5033287691) (lf 5033287691)) (lf 1360112928808026126) (lf 132506252353743) (lf 66528306077753)) (node (node (lf 30238650343447) (lf 16107651130) (lf 30238650343447) (lf 30238650343447)) (lf 31339772796951) (lf 123709622493337) (lf 3244315)) (node (node (lf 88521357615247) (lf 16913399932) (lf 88521357615247) (lf 88521357615247)) (lf 8389107757) (lf 12986944728738600452128) (lf 3211591)) (node (lf 15503646887) (lf 50033081294923) (lf 130307900334283) (lf 3416479))) (node (node (node (lf 25840603766799) (lf 12214255651) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849709) (lf 16309199059) (lf 68727329366109)) (node (node (lf 1269787) (lf 13825253454) (lf 1269787) (lf 1269787)) (lf 3825655833) (lf 990912328639266970) (lf 3326245)) (node (lf 2214830097) (lf 175925887369248) (lf 128658297356515) (lf 3244381)) (node (lf 8560118009301034123400) (lf 5436448843) (lf 132507057873069) (lf 9664225296))) (node (node (node (lf 13892968591) (lf 113261375242286) (lf 13892968591) (lf 13892968591)) (lf 63225610002451) (lf 14295916693) (lf 2072801)) (node (node (lf 120407194837147) (lf 138553095848026) (lf 120407194837147) (lf 120407194837147)) (lf 1116994424628740248) (lf 123709890978005) (lf 3277107)) (node (lf 123705863905425) (lf 125358554317000) (lf 1612345848116297766) (lf 3178857)) (node (lf 102266259734699) (lf 14832738445) (lf 64329148424243) (lf 100065759117336)))) (node (node (node (node (lf 1630375) (lf 113260167282716) (lf 1630375) (lf 1630375)) (lf 12684992653) (lf 53331750412365) (lf 112434528969722038816768052)) (node (node (lf 3422773267) (lf 16107618358) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 66526963769369) (lf 3383707)) (node (node (lf 8117288054694580748428) (lf 16913309820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 102816283967642) (lf 6510338139) (lf 3440961)) (node (lf 56628540203047) (lf 7047159881) (lf 132506789159081) (lf 3277173))) (node (node (node (lf 15944059559947) (lf 113260301500446) (lf 15944059559947) (lf 15944059559947)) (lf 792729753094504590) (lf 123709085524113) (lf 1693419988130267192)) (node (node (lf 84628054252200188107210772) (lf 13825065027) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501828630) (lf 12765570287955625001034) (lf 3522845)) (node (lf 10738720910) (lf 139100906021045) (lf 15101304993) (lf 3457359)) (node (lf 7046766631) (lf 50033081278475) (lf 129758144512202) (lf 3408255))) (node (node (node (lf 43432789794827) (lf 14630469667) (lf 43432789794827) (lf 43432789794827)) (lf 132503030833297) (lf 5973385299) (lf 1711436585663037532)) (node (node (lf 50029859676187) (lf 16107814990) (lf 50029859676187) (lf 50029859676187)) (lf 3825639449) (lf 53332555817037) (lf 3162411)) (node (lf 53328528744465) (lf 680003) (lf 860261) (lf 3440993)) (node (lf 58827831877675) (lf 7315529805) (lf 9298240007368016167116) (lf 9664503824))) (node (node (node (lf 26939175854093) (lf 15369355310) (lf 26939175854093) (lf 26939175854093)) (lf 92487031319405306755432466) (lf 16443482325) (lf 138555110064352)) (node (node (lf 119857371906203) (lf 128657893703776) (lf 119857371906203) (lf 119857371906203)) (lf 33539064487979) (lf 139103053766869) (lf 3408183)) (node (lf 319523) (lf 1468229558448218178) (lf 127008828350631) (lf 3359083)) (node (lf 3288703019) (lf 44535523139599) (lf 1666395090623021106) (lf 119856968712216)))) (node (node (node (node (lf 13490069641) (lf 15369207836) (lf 13490069641) (lf 13490069641)) (lf 1433647) (lf 53331750363153) (lf 139104664576213)) (node (node (lf 10182981059645284720658) (lf 12482797626) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12685090997) (lf 16711885013) (lf 3178773)) (node (node (lf 8117414157133615890572) (lf 136354877866086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4094124061) (lf 6376087583) (lf 3547567)) (node (lf 11745435815) (lf 15638012103) (lf 1925227) (lf 3375481))) (node (node (node (lf 95118293082253) (lf 15369224222) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 8855446076609772716176) (lf 136905641238745)) (node (node (lf 119309428007061) (lf 15435874371) (lf 119309428007061) (lf 119309428007061)) (lf 101167352135846) (lf 12765570287405265141786) (lf 3473695)) (node (lf 2214846493) (lf 139100905906333) (lf 15101206689) (lf 3277139)) (node (lf 11879653543) (lf 129206509478091) (lf 129207784521898) (lf 3539327))) (node (node (node (lf 10671497359) (lf 15704342563) (lf 10671497359) (lf 10671497359)) (lf 1080961228892078224) (lf 7852466261) (lf 16980549869)) (node (node (lf 32437673615371) (lf 123159932829786) (lf 32437673615371) (lf 32437673615371)) (lf 8120639513) (lf 68725718605853) (lf 3359023)) (node (lf 88521357631633) (lf 827477) (lf 1908965) (lf 3162467)) (node (lf 58827831861259) (lf 14027432139) (lf 16175177961) (lf 16107307024))) (node (node (node (lf 6493974569610265067656) (lf 133052584837166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133603213631667) (lf 14497235142) (lf 3219847)) (node (node (lf 51131384569877) (lf 138553498501216) (lf 51131384569877) (lf 51131384569877)) (lf 1414163272303001642) (lf 139103053766813) (lf 3522871)) (node (lf 10773348927599370633250) (lf 15503794375) (lf 127558852591782) (lf 3178861)) (node (lf 4094042157) (lf 52232104501263) (lf 134156727894226) (lf 126454038577176)))) (node (node (node (node (lf 110511187435657) (lf 133051376877596) (lf 110511187435657) (lf 110511187435657)) (lf 25841409253391) (lf 114912858316945) (lf 9298262528114529304756)) (node (node (lf 116560313385109) (lf 12483076154) (lf 116560313385109) (lf 116560313385109)) (lf 16443220149) (lf 15101272217) (lf 3424537)) (node (node (lf 17044242358287) (lf 136355146301546) (lf 17044242358287) (lf 17044242358287)) (lf 68723570860061) (lf 53332555735073) (lf 3260741)) (node (lf 15503532199) (lf 14564270217) (lf 1630362445917470762) (lf 3187075))) (node (node (node (lf 112161729937549) (lf 133051511095326) (lf 112161729937549) (lf 112161729937549)) (lf 3288702993) (lf 63228026183699) (lf 16711884985)) (node (node (lf 972878685320454292) (lf 16643981379) (lf 972878685320454292) (lf 972878685320454292)) (lf 12282380454) (lf 120410684874907) (lf 3195173)) (node (lf 2214846481) (lf 4094107681) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 11879653513) (lf 128656686547147) (lf 13429720636300764741676) (lf 9663963152))) (node (node (node (lf 113810124972175) (lf 16912449571) (lf 113810124972175) (lf 113810124972175)) (lf 63225878454323) (lf 7852433429) (lf 1139544861982818492)) (node (node (lf 85231410240267290920763402) (lf 128657491050586) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 101717107875993) (lf 53332555702301) (lf 3506479)) (node (lf 123705863954577) (lf 1876169) (lf 57731273482311) (lf 3408231)) (node (lf 102816082665643) (lf 14832771277) (lf 16174948529) (lf 85772107743256))) (node (node (node (lf 7674638256168252850312) (lf 12214362166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 1769670) (lf 3293443)) (node (node (lf 121506840682651) (lf 15705350250) (lf 121506840682651) (lf 121506840682651)) (lf 1414162721943142426) (lf 139103053717661) (lf 3440955)) (node (lf 1482925) (lf 15503843527) (lf 66527500754985) (lf 3285391)) (node (lf 7315234829) (lf 12322848423038629232654) (lf 2007157) (lf 136349643374616))))) (node (node (node (node (node (lf 1630345) (lf 100066027552796) (lf 1630345) (lf 1630345)) (lf 12685025453) (lf 114363102445710) (lf 68727329415221)) (node (node (lf 1812127763) (lf 15369420854) (lf 1812127763) (lf 1812127763)) (lf 3825639445) (lf 66526426865689) (lf 3482023)) (node (node (lf 121508719763613) (lf 16643981413) (lf 121508719763613) (lf 121508719763613)) (lf 103366643826858) (lf 9298167940976811278492) (lf 3350935)) (node (lf 30239724216359) (lf 5973352521) (lf 132506789404841) (lf 3473779))) (node (node (node (lf 2885902347) (lf 100066161770526) (lf 2885902347) (lf 2885902347)) (lf 97318524510375) (lf 132505178595473) (lf 66528305946681)) (node (node (lf 30238650327059) (lf 133053390143546) (lf 30238650327059) (lf 30238650327059)) (lf 31339772698647) (lf 123709622395033) (lf 3375389)) (node (node (lf 87971601793166) (lf 136355683172466) (lf 87971601793166) (lf 87971601793166)) (lf 8389107741) (lf 12986944728738332016672) (lf 3244363)) (node (lf 1384489) (lf 58829174317131) (lf 130307900334251) (lf 3539325))) (node (node (node (lf 43432789811215) (lf 12482723875) (lf 43432789811215) (lf 43432789811215)) (lf 97318524493969) (lf 16309248211) (lf 68727329366077)) (node (node (lf 17044376608787) (lf 15369617486) (lf 17044376608787) (lf 17044376608787)) (lf 8120639543) (lf 120410617757850) (lf 3162407)) (node (lf 53328528777233) (lf 175925618933792) (lf 133056343867619) (lf 3318163)) (node (lf 1400875) (lf 6241755211) (lf 139104127639757) (lf 113259361976336))) (node (node (node (lf 113811198828687) (lf 119858445107246) (lf 113811198828687) (lf 113811198828687)) (lf 63225878437907) (lf 14832836821) (lf 2040049)) (node (node (lf 120409073885339) (lf 15033213024) (lf 120409073885339) (lf 120409073885339)) (lf 1116994424628641944) (lf 123709890977997) (lf 3309875)) (node (lf 1008894837821505688) (lf 1630279) (lf 1612345848116068390) (lf 3211625)) (node (lf 128654538801323) (lf 8707854109071898132620) (lf 1666395641519816786) (lf 102264782405656)))) (node (node (node (node (lf 108862792384648) (lf 119857237147676) (lf 108862792384648) (lf 108862792384648)) (lf 15906349229) (lf 53331750412361) (lf 112434676557187076642734132)) (node (node (lf 5570256915) (lf 133053121708086) (lf 5570256915) (lf 5570256915)) (lf 12685058227) (lf 66526426767385) (lf 3178765)) (node (node (lf 8117414157133615939732) (lf 128658296356966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 6510338127) (lf 3473729)) (node (lf 10847144907794660253730) (lf 7047028745) (lf 8855486620552901755048) (lf 3309941))) (node (node (node (lf 42333143965709) (lf 119857371365406) (lf 42333143965709) (lf 42333143965709)) (lf 96768768688270) (lf 132505178546321) (lf 1693419988130136120)) (node (node (lf 84628054252200188107210760) (lf 14630469699) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501730326) (lf 104575551798932480008470554) (lf 3359007)) (node (lf 10671571086) (lf 103916399599773) (lf 15101272273) (lf 3490127)) (node (lf 3825606697) (lf 58829174300683) (lf 129758144512170) (lf 3441023))) (node (node (node (lf 43433863536651) (lf 15033172003) (lf 43433863536651) (lf 43433863536651)) (lf 132503030800529) (lf 6241820755) (lf 1711436585663037500)) (node (node (lf 50031738724379) (lf 133054732320846) (lf 50031738724379) (lf 50031738724379)) (lf 8120639541) (lf 68725987057755) (lf 3244331)) (node (lf 6509830169) (lf 811075) (lf 893029) (lf 3490145)) (node (lf 32438747488267) (lf 5436448781) (lf 9298240007368016167084) (lf 15369109520))) (node (node (node (lf 44532435656719) (lf 126455514972206) (lf 44532435656719) (lf 44532435656719)) (lf 102816619602099) (lf 14832803989) (lf 3162371)) (node (node (lf 119859250954395) (lf 16107962464) (lf 119859250954395) (lf 119859250954395)) (lf 33539064487963) (lf 121510733455517) (lf 3424567)) (node (lf 352291) (lf 13893181639) (lf 127558852821190) (lf 3391851)) (node (lf 4094009387) (lf 52232104534087) (lf 134706483716307) (lf 123155503644696)))) (node (node (node (node (lf 11342651529) (lf 126454307012636) (lf 11342651529) (lf 11342651529)) (lf 26941189349415) (lf 12396576851988690042896) (lf 139104664576181)) (node (node (lf 10182981059645553156114) (lf 113262180548666) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12416622741) (lf 14564368537) (lf 3277077)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 8389107771) (lf 6375989279) (lf 3178821)) (node (lf 127005338443943) (lf 13490512009) (lf 59930565173323) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 126454441230366) (lf 112710479126669) (lf 112710479126669)) (lf 3288719405) (lf 1728595) (lf 136905641107641)) (node (node (lf 119309428072601) (lf 15704342595) (lf 119309428072601) (lf 119309428072601)) (lf 12349530290) (lf 121510733439179) (lf 3490079)) (node (lf 53328528793629) (lf 1135011022429913260) (lf 1013430876934635680) (lf 3293523)) (node (lf 12416524455) (lf 129207314784459) (lf 1941613) (lf 83572547584016))) (node (node (node (lf 11745239183) (lf 1966115) (lf 11745239183) (lf 11745239183)) (lf 1466419) (lf 5973385237) (lf 16980549853)) (node (node (lf 50029859659787) (lf 14630559834) (lf 50029859659787) (lf 50029859659787)) (lf 94300641405253634983526424) (lf 68725987057749) (lf 3408175)) (node (lf 123705863954589) (lf 11953940565911115726914) (lf 1941733) (lf 3309923)) (node (lf 90067113590792198824411146) (lf 14832738507) (lf 132507057856689) (lf 133050571571216))) (node (node (node (lf 7674566190327676371080) (lf 136351119769646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102266796671155) (lf 14497235142) (lf 3227907)) (node (node (lf 85837127663781805736280084) (lf 15435874405) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414163272303001626) (lf 123709890928797) (lf 3211577)) (node (lf 1417385) (lf 1646791) (lf 127008761233574) (lf 3244397)) (node (lf 3288702989) (lf 12322848423588720623686) (lf 134156727894194) (lf 128653061865496)))) (node (node (node (node (lf 110512261177481) (lf 136349911810076) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899417126) (lf 123709085573321) (lf 9298276040562678857908)) (node (node (lf 116560313417877) (lf 15369453626) (lf 116560313417877) (lf 116560313417877)) (lf 9002857885867424759956) (lf 16711885001) (lf 3490073)) (node (node (lf 10551960966121102983190) (lf 138554169589866) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 4094074909) (lf 53332287299617) (lf 3293509)) (node (lf 12282355879) (lf 15638012041) (lf 1630362445917274154) (lf 3219847))) (node (node (node (lf 112161730035853) (lf 136350046027806) (lf 112161730035853) (lf 112161730035853)) (lf 3288670225) (lf 12470404363979179180050) (lf 136904835801273)) (node (node (lf 972878684850651272) (lf 16912449603) (lf 972878684850651272) (lf 972878684850651272)) (lf 1515577) (lf 120960977617098) (lf 3227941)) (node (lf 53328528793617) (lf 4094042145) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 15637815465) (lf 128657491853515) (lf 13429788191944442740780) (lf 95667175669776))) (node (node (node (lf 113811198713999) (lf 100067235512366) (lf 113811198713999) (lf 113811198713999)) (lf 63225475784723) (lf 14564368595) (lf 3129438)) (node (node (lf 85232590831888008332066826) (lf 16107913306) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 136901614297257) (lf 68725987057693) (lf 3522863)) (node (lf 88521223381137) (lf 1745101) (lf 57731273482279) (lf 3424615)) (node (lf 129204361732267) (lf 15906513101) (lf 1085497268139327664) (lf 86871619387416))) (node (node (node (lf 7674638256168252833928) (lf 113261912113206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825639475) (lf 1720518) (lf 3326211)) (node (node (lf 86322065875085) (lf 1966181) (lf 86322065875085) (lf 86322065875085)) (lf 103916399648939) (lf 139103053652125) (lf 3473723)) (node (lf 1876141) (lf 1892551) (lf 13282128667113555558440) (lf 3482023)) (node (lf 11879686315) (lf 114912858300615) (lf 68727597867123) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd92496c44708e9 0x101c1da892f8732 0xdbc23e49318812 0x24d61da83651267) (w 0x1aba3adc7ab0eb5 0x24de38486af8f56 0x1e6436c4939823e 0x24f63d587089277)) (q (w 0x248c477848d0ff1 0x250606c811e927f 0x1c4a4a1c41d0809 0x25161a387138d16) (w 0x1adc1a386890e21 0x25260628308928f 0x1c344a5c7990f2d 0x17bc49a85ac929b))) (q (q (w 0x1564240837b08ea 0x226a4a7c6150caa 0xe64254495181b2 0x16b420085ef08ea) (w 0x185432a86650cc2 0x25562a1856e92a7 0x198c4abc66511dd 0x256e33188ee92b3)) (q (w 0x24d44aec4a106c9 0x11fc2f785ad076a 0x195630a86550ab2 0x1e5249ac7ab0da9) (w 0x50431781230d5e 0x1fe428682c7014a 0x248c46f888d1076 0x1040318009057a)))) (q (q (q (w 0x24c62fe85591262 0x1e5e3cb87990e99 0x2586317895f8a4e 0x258e0a085110a4d) (w 0x19842f8893108f9 0xee44ac894f0cc6 0x11fc32a89530c2a 0x24c635787488cab)) (q (w 0x1a243d9c7b30cbd 0x48c4a9c6b7129f 0x1a343d4865e92b3 0x258a4b3c79512cb) (w 0x1eac3d449639262 0x25ae32f89698e92 0x1eac37c496d8a4e 0x1c7c3a386c292df))) (q (q (w 0x25ce1ab897182ea 0x1d824b3c9670c5d 0x25de2b489758d0e 0x19524b1c963023d) (w 0x24f436a465586f6 0x25ee1dc84be92f3 0x164a4bec2bf056d 0x111c25f497f8372)) (q (w 0x260e1ea892e9303 0x198c48c4985880e 0x108c1b246558caa 0x1a2c35c441d883a) (w 0x1ae60f182328847 0xaea4c3c18d043d 0x9d41834989833e 0x237c268881a9317))))) (q (q (q (q (w 0x1b6c3bf86b4931b 0x264618a881a931f 0x264e2b481850579 0x5044cac0d90241) (w 0x26164c28408932f 0x26662868511105d 0x266446a85151061 0x266e0e882209333)) (q (w 0x26760a0813d0f95 0x4b24cfc1a30ae9 0x1e7437149a182ba 0x5d413586bb0dc7) (w 0x268e16382aa84d7 0x269623c84690be9 0xc5c1a049a7888a 0x26ae14c861e9353))) (q (q (w 0x26b61c8839908f9 0x4824d7c41b06c9 0xc3c4a4498f931e 0x1c2435a83430242) (w 0x1b5436d868d0d0e 0x4ec05281228dab 0x26c64b787089293 0x50418b834305ea)) (q (w 0x1a1c36d82229367 0x1d143c9871a936b 0x15c2270c4e106ae 0x198c47a49b78342) (w 0xd1449b81229373 0x1e8c3d2874a9377 0x19d439d8490937b 0x19d60ad81288923)))) (q (q (q (w 0x1d3a39dc68d0f41 0x26fe388874f8ea2 0x1dfc39649c18a4a 0x1cbe3a8872e8e5b) (w 0x1a1437749c38dba 0x271e4988524938b 0x27263d187a50e15 0x1eac39e49cb868a)) (q (w 0x1c024e6c7490e7b 0x1e9437d49cf8d12 0x1d0a4e9c6b113a3 0x54c09449cf939e) (w 0x275e20f836493ab 0x275a4ecc3790801 0x1ebc32f49d789ce 0x13c41d984c28f5f))) (q (q (w 0x257624b895c93b7 0x1c3a4eec6870db5 0x153431649b5936a 0x278620c836493bf) (w 0x278e474850d11b1 0x18ba375c7ab0dd5 0x1bac38449e5929a 0x27a612b82f693cf)) (q (w 0x1adc15786890de5 0x27b64e286b293d7 0x197c36d877f0f61 0x1b7a4f7c2230db7) (w 0x68415e46df8d16 0x27ce278836493e3 0x1ada4fac7a50f45 0x1be417b46898d12)))))) (q (q (q (q (q (w 0xd1435bc7090d1a 0x27de16388f28df3 0x1e7c35e49f99106 0x4ba37bc1750dee) (w 0x19ec37249fb80ce 0xd5a33dc6c104da 0x24340c149fd8e2e 0x5d434086c493ff)) (q (w 0xd5c14389708d03 0x25c62ac85f68d8b 0x25ac2924a018aa6 0xd12502c8311407) (w 0x3a40974a07937e 0x1a3439483fa9413 0x282e0f185b08d1b 0xc22346c68d0e91))) (q (q (w 0x26d41a24a0d84ae 0x1ca63d58728941f 0x1e9439f4a118e92 0x28561bc84069427) (w 0x15d235ac72d0d69 0x1bba50bc1970b0e 0x124438c46ef9276 0x145c412449186ae)) (q (w 0x6842ba493b90ca 0xc5c18a88209433 0xd1449e87a89437 0x2876193893d8cbe) (w 0x287e402832710f1 0xb5a510c9470245 0x20da16bc9070dee 0x20e237bc8eb0a22)))) (q (q (q (w 0x289641e8a238a76 0x23c4513c53b11d9 0x23a2512ca250a22 0x432514c8350a22) (w 0x15642fa4a2b89e6 0xf5421a4a2d8aa6 0x10d620384090732 0x204447a84d511a9)) (q (w 0x155c1ef85d2945f 0x28ce2ff862e9463 0xbe23b6c7ab0ed9 0xb9251ac31d03a2) (w 0xd1a172c2e702f2 0x26d41a342e78476 0x10dc26349b58476 0x1e1251cc3a3146f))) (q (q (w 0x1eac3c047858f32 0x28f61bd84069477 0x28fe0bb817d05c5 0xd0a128c1bb04a1) (w 0x290e3288a419392 0x1bb2522c44306c9 0x1e02523c7830f4a 0x7041d0473b8e76)) (q (w 0x29263ca86308f03 0x292e14682950611 0x235235bc6b70685 0x19ba526c8c30a26) (w 0x435d8a4f8f3a 0x72c0e98a5182ea 0x29562bc862c94a7 0x18ba52bc6010c5d))))) (q (q (q (q (w 0x17fc41f4a59891a 0x2976187830894b7 0x1e523c1c7a50f05 0x7441124a5f9476) (w 0x296e52d884094c3 0x25e611089790689 0x19be338866f0001 0x7a2338c5ff0bd5)) (q (w 0x1e9436b4a6383fe 0xb1c3fe4a658df6 0x26c417c4a67858a 0x22a40e8887694d3) (w 0x29b6163885e94d7 0x29be478850f119d 0x29c6441850f10fd 0x29ce479850f11a1))) (q (q (w 0x29d6469850f11e9 0x230253bc0e90981 0x2936526850d0a1e 0xbf253cc42106c9) (w 0x6341124a7b84c6 0x1a2e345870294fb 0x2962381c3b90b59 0x6342b44a598596)) (q (w 0x151e2a9854694ff 0x4b2540c96f0f41 0x1a1c3784a8380c6 0x1bc62db85ae8d0f) (w 0x17aa542c3b90811 0xd1a543c2ab148e 0x17042d74a89858e 0x143c288882c9517)))) (q (q (q (w 0x230c28b8830951b 0x26641dc8a8d951a 0x2a4618a86b6951f 0x1a0c0e386fb14f5) (w 0x8ba549c6ed045e 0x98c5484a9583c6 0x1f7c28887ee952f 0x220c28888269533)) (q (w 0x13b627689f29537 0x144441249f3897e 0x144441c4a9d90d2 0x1dfc3b94a9f91da) (w 0x804103822e8ee7 0x2a8e0da822e9543 0x15a415586870ec1 0x1d8613182f68d0f))) (q (q (w 0x101a552c7a50edd 0x1a2c17a4aa78842 0x2aae0318a709553 0x2ab644b850f1135) (w 0xaaa557c0631499 0x143c4644ab1831a 0xb1c5394ab391d6 0x1cce3ce8732956b)) (q (w 0x17fc4694ab78e2e 0x275e27289d69573 0x21cc55dc23b0fa9 0xdbc2498364957b) (w 0x24ca55fc47f08f2 0x242034ac18932 0x168c1f785689587 0x1a0c342876f0ebe))))))) (q (q (q (q (q (q (w 0x74411286d70db2 0x14cc09643ef8a76 0x1a1622384c68d07 0x4a23afc7990ebd) (w 0xde4204476f8a66 0x2b1e27384c2958b 0x12fa564c4e706c9 0x3423f4acb89ce)) (q (w 0x2b3e2338364959b 0x2b46004800d0805 0x11f2569c36f0801 0xe4c23c4ad5801a) (w 0x2b661eb84c095af 0x11f256dc17d04a9 0x12641b24add8926 0xdec23f4adf8926))) (q (q (w 0x2b8e52f862e95c3 0x17aa572c17705d1 0x2b9e2ff862f14be 0x2b22574c46106c9) (w 0xffc23a4ac989ca 0x107e20f89e087ff 0x10024f0c0670811 0x144c46c4aeb884a)) (q (w 0x293c38b4aed918e 0x294238bc3570002 0x238a527c25904c2 0x1fb2577c8d10a26) (w 0x17da578c7eb0a26 0x9d415e4af38a72 0x2bde5328a7a95eb 0x151257cc2750619)))) (q (q (q (w 0x7c1b245458aa6 0x143c476401f82f6 0x143c4344afb9196 0x281c2914afd90ca) (w 0x14141af8506940f 0x141e22384788a0b 0x2bfe27883b70985 0x17d2580c95d08f9)) (q (w 0xc5437c4b0388da 0x2c1e1dc8400960b 0x1f0256bcad708fd 0x19ec0ba4b09808a) (w 0xf741f280788cf7 0xf4c0fe89729617 0x194c16782d308ba 0xd0c07b80f90ca2))) (q (q (w 0x7f638486a70f42 0x17ea1e9cad9098d 0x1e9435846a784ea 0xbdc4e9812095b3) (w 0x259a586c317027a 0x25ac2914b0f8bfe 0x2c4e50987ac9623 0x133c58ac65f095a)) (q (w 0xeb438b4b178a1a 0x3340fe43a5874a 0x12fa0fec135064e 0x27b40914b19877a) (w 0xc9c1a14b1b855a 0xa4c2f8861a963b 0x27964f28342963f 0x1cfa590c0e90611))))) (q (q (q (q (w 0x12941b2473f95b2 0x33425944a5894e 0xcf431744a78756 0x24c42934ad98a46) (w 0x24c602384110242 0xeea591c0cb023d 0x1ea592c3650886 0x11fa593c07f0006)) (q (w 0x133c2594b2986f2 0x2a8e55182329657 0x12c4596c9cd0a45 0x2cc62e385ac965f) (w 0x5640964b33876a 0x17da59bc05d166b 0x3940954b3984ea 0x149c50883f69677))) (q (q (w 0x66c2c38570967b 0x2d062078526967f 0x21ca5a1c48d0a45 0x2c4426788790b82) (w 0x2d164a989408b83 0x197a5a3c74b0a45 0x137c5884b498f5a 0x66416e82ba9697)) (q (w 0x2d3e2678b10969b 0x197c3d187a50f59 0xd5a3d6c64d0f47 0x4405c47218e42) (w 0x15bc006857096a3 0x253e4a7874296a7 0x21823d8c7b10cbd 0x53c2e04b55862e)))) (q (q (q (w 0x1a2c3da45c18a26 0x2c725abc65f05fa 0x1bd25acc7530e26 0xab43da86f58e2a) (w 0x17044324b5b8cbe 0x21a424b87e315c2 0x11e41af886d15be 0x2c422e0c4790902)) (q (w 0x2c2004b5d829e 0x17044334b5f880a 0x26962d289a48b83 0x12fc5b0c46708f1) (w 0x11e22e0c9a50b82 0x3415d49a58902 0xd942e1887296c7 0xd922e0c86d0b82))) (q (q (w 0x21b443985c3088a 0x15409645c18b82 0x2d9e56a82bc96cb 0x15c25b4c1bb0575) (w 0x1c6c1ab4b6b8336 0x2db61be85768e37 0x25fe2b7897f0aed 0x1bee37d87a51691)) (q (w 0xdfc4bf4b6f85f2 0x2dce0a887be96e3 0x1da5bac0d905f9 0xedc5654b778022) (w 0x163e0dc858e9597 0xd5a5bcc0d90965 0xedc25f471f8e3e 0x2df628a865e96f7)))))) (q (q (q (q (q (w 0x17d42fd82930c3d 0x15a40d6858096ff 0x106c5af41ad8ac6 0x1efa5c1c3b51703) (w 0x5040a8882516ca 0x2e1e5888b858262 0x21a423c8b898902 0x21a428684cf1717)) (q (w 0x21e25c6c8730cd6 0x21cc5c68b8f8cc6 0xfe45088524971b 0x13245c54a11808e) (w 0x219c1db84bf09ce 0x2bf44368365171a 0xedc25f84e715c2 0x2e34433886d06ca))) (q (q (w 0x2ade55b83569717 0x11e2346c68d0a4d 0x1d443a14b8d892a 0x2e365c68b8a8e87) (w 0x11e2238c09b08e1 0x2e4e57e8b918926 0x16b25accb590a45 0x1bec17b4b958776)) (q (w 0x2e5e5c88b8a8df7 0x25743f1814f169d 0xd7c43684790902 0x2e5e5cb88691716) (w 0x21ca4a6c94d0685 0x2e6e43c8b998cc6 0x2d541a14b97972e 0x1eac402870901ce)))) (q (q (q (w 0x197c58887a909be 0x13043f182d5029e 0x11e4240846712ba 0x198c43c835f10da) (w 0x21a45c6887710e6 0x2e2c5cb88671722 0x1ea45708b928f53 0x25a429247a99716)) (q (w 0x12c23d5c4cf16fa 0x11d24b4c65f1626 0x2a043284b1386f2 0x2df602381209503) (w 0x186a5c5c00d0579 0x156430e461b8ab2 0x26ae2ac89aa8c3b 0x174230fc5590c3d))) (q (q (w 0x15542c945d18aae 0x174e2ab85d28b27 0x173a2e6c5570b99 0x15542c845cf8aae) (w 0x2abe55789988b23 0x76258fc559163d 0x15342bf41d982de 0xdb61a4836c8aff)) (q (w 0x76a1d8c34b0761 0x15342c041db82de 0x183e2a8860e8b03 0x9b2306c5510c19) (w 0x5c4134426d82e2 0x16fe2a785be84d3 0x10fa2dec54f0b79 0xd34220443f869a))))) (q (q (q (q (w 0x75e0b781d68883 0x63a0c8c16d0321 0xd241b5418f82da 0x14fe0b9853e86d7) (w 0x150229ec1730a79 0x14444a4454182e6 0x2aae5558a9a9293 0x2caa4a0c5151281)) (q (w 0x14444cb4b2b8a1a 0x9ae0b8826a932f 0x294a16bc85b05ad 0xd2c1d24a5382de) (w 0x2cf62878b3c874b 0x2d3a498c5171261 0x14444b14b4f8a1a 0x2cbe2868b2e92c7))) (q (q (w 0x23d5c5110f55 0x19fc000467d8cfa 0x19ce33980008cff 0x233bc6770001) (w 0x1aec0ba40018cf2 0x1aee35e81748cf3 0x5d235ec6bf02e9 0x1b0c0ba46bf8d82)) (q (w 0x1b0638c835682eb 0x197a1abc71d06ad 0x1e94354465f8f6a 0x1a763cc869c8d53) (w 0x1a7a349c77f0d25 0x1d44355469f8ea2 0x1a8638a86a08d57 0x1d52356c7150d59)))) (q (q (q (w 0x1e7439146c38f3a 0x1a8e3ce86a28e2b 0x1b32363c79d0d8d 0x1e7c33946cd8f3a) (w 0x1aee3cf86ba8ce7 0x19da360c79f0d81 0x1e4c35e46778f26 0x1c663c9871a8d7b)) (q (w 0x238dc77d0e61 0x1df435f40018efa 0xd5e3be83568d7f 0x19f238ec7470e6d) (w 0x1d1c38f467d8e8e 0x1b4e38386d28e3f 0x19fa374c7070dd1 0xd3c29f467f8e0e))) (q (q (w 0x14f61a7853c8a7f 0x14fa2a0c34f0a81 0x152c29e453f8a96 0x15062a585408a7b) (w 0x2c7a2a4c5530a91 0x4fc498470788c6 0x1cc633588728e47 0x1caa39bc1a504ed)) (q (w 0x2415e472b9426 0x1d4618a83428e8f 0x1d562bd857d12e5 0xc34184820103cd) (w 0x1dfe4b287088efb 0x2c0a3c9c67d0dcd 0x118c2fd479988c2 0x1ad4090479d8bee)))))))) (q (q (q (q (q (q (q (w 0xefc20046b587fa 0x1e9619286808f3f 0x1a023dac0631429 0x1dfc1a349318362) (w 0x2c7e21b85f89607 0x2bca5c6c2d304d5 0x95c4be4af384ae 0xc5c07388609727)) (q (w 0x218658e8343100a 0x2e5e06284370981 0x47a5cec37f08fd 0xe925cfc7b30d12) (w 0x11845b04ba1887a 0x2e8e389834296c3 0xff25d2c77f0685 0x17943284ba78e5a))) (q (q (w 0xc9c4e586509753 0x174a4e5c5ff09aa 0x2eb62da8bab840a 0x95c15b4baf8b5a) (w 0x16f438f87789763 0x15fa5dac1fb1767 0x29b25dbc6bb0ece 0x1c2443082bf056e)) (q (w 0x12f45af486192ca 0x2ee60ad812c94db 0xe8c5ddc0c50985 0x2efe1dc8bae977b) (w 0x4525e0c43708f1 0x2c23f4bc3813a 0x166c0f985be978b 0x2f2655b8440978f)))) (q (q (q (w 0x15fa58ac3ab1629 0x259c3158bcb8366 0x13f427f8364979b 0x2f4629c85ec979f) (w 0x12b25e9cbc11629 0x150c21b85ad0746 0x11142384bd58f52 0x1a043bd44718c2a)) (q (w 0x2f5e0a783428ef7 0x11d25eccb850a4d 0x2f761b38bdb886e 0x16f25efc44908e9) (w 0x2f86326865103f6 0x2ed22dec7770b79 0x14943268651081a 0x198c43c8b850bfe))) (q (q (w 0x27d4439886310d6 0x21dc24184891692 0xdd42c2856e97c7 0x12045e98be297cb) (w 0x19425f1c7b30e9e 0x198c43c85ff15b2 0x1d3c4a589f517c6 0x21dc3d987af1692)) (q (w 0x133c5c74ad990e6 0x110256cc87315b2 0x150c5f24be38e6a 0x2fa6047844097cf) (w 0x15da2e0cbe70b81 0x12b25f5c37f034a 0xfda5f4cb2b17d2 0xfac2b14bed86da))))) (q (q (q (q (w 0x1cd43ab8be90a82 0x188c20683570e3e 0x27d43a7864d0a4a 0x2d243d9875f1426) (w 0x16dc2e0886f0f5e 0x21c443a886310d6 0x1204244848317a6 0x177c11a83468b83)) (q (w 0xfac2b185790c52 0x1494437840b0c53 0x1d7c509874f17aa 0x2d243d98b170e26) (w 0x1ea421b865f0f5e 0x2fbe1bf847c97ab 0x1c7c3ab854117a9 0x1ea422283650786))) (q (q (w 0x21d4431886b10da 0x12242418bd310e2 0x2fa23d4c5c10902 0x10341ab87350c52) (w 0x284c3a785250816 0x2d243d987130ebe 0x21bc29c865f0f5e 0x1ea41ac8be7172a)) (q (w 0x21ac5e988710b82 0x21d425583e910c6 0x2e1424184890902 0x21dc439866310f2) (w 0x16b22e0cb8715b2 0x133c5cd46298a86 0x11142fa45c18b82 0x1ea256cc4690f53)))) (q (q (q (w 0xdd42ba46158c2a 0x2f4e30b85f6970b 0x2f325eac3d90779 0x1b043b387af1296) (w 0x18ac5e5862e979b 0x2f9e15282689797 0x2fa636087671795 0x138a5f8c0550255)) (q (w 0x10fa271c7190e8a 0x1d162f485e70122 0x2fce2e183b70b59 0x17fc5e6840f17b1) (w 0x1ecc3a7886310d6 0x111c5ce4bcd8ab6 0x21dc5e6887517b3 0x135c26d85c110ce))) (q (q (w 0x193c0fc8344979b 0x14741678175064a 0xec25fac84310d6 0xec61fd83f7004a) (w 0x2fd43a2855d0a76 0x1c7c4fe87270e66 0x18ac2be857b0e32 0x218c4358b0f0bfe)) (q (w 0x252c3c2865f0e26 0x1cbc5a489f50f5e 0x157626b84db0f66 0x25745fac3db00ed) (w 0x28400387e302be 0x104026867f08fe 0x14743908121023e 0x21ac436840b081e)))))) (q (q (q (q (q (w 0x135c26d884310c6 0x11fa28ec4df100a 0x1efc28e83f706ce 0x39441284790e46) (w 0x12fc26083a3018a 0x137c40284c9088e 0x2f342ae886e8a3b 0x1cbc28e887510ee)) (q (w 0x219c32f84230f66 0x14764398b8f0b82 0x15761b283751601 0x1efe2408bef10dd) (w 0x210e1db886d1601 0xec45e6c36708f9 0x1c9c28d87bf0a76 0x120c431886b0e32))) (q (q (w 0x1d1426d84810912 0x1ebc3d987850e5e 0x136c2ff89fd0e66 0x120c244886310d6) (w 0x170443b851d1736 0xf441e3859a8763 0x141c1d888748e4f 0x1704433851d0902)) (q (w 0x1476340876a8763 0x2e1a3dfc37508e9 0x26f42914b878762 0x26fc29149bd8ca2) (w 0x1cec3a249bf8686 0x1de4399853d17c2 0x1cee38f89fd0eae 0x110c39d83c30ab9)))) (q (q (q (w 0x21ac4368595134a 0x219c241848910c6 0x156c2ff848d0fc6 0x21841848b548abb) (w 0x269421b85eb04ae 0xc3c3d787850bfe 0x1d142cb8bed0a3e 0x1b044fe87250e66)) (q (w 0x1cbc32686510b72 0x2d243d9878513ea 0x156c2ae88710f5e 0x1224433886310d6) (w 0x147e43a85ff0906 0x269459283771085 0xedc24687e310da 0x19342db83e90b5a))) (q (q (w 0x2adc3a2455d8bfe 0x21c429d85b90b2f 0x1e144fa864d0aba 0x21bc2a387af1692) (w 0x21ac43a85ff0a3e 0x120c244886710c6 0x219c24083b10a0e 0x2e3c43b8b870b82)) (q (w 0x6c0e243b190e6 0x15dc1ca85708037 0xc3419881e6838b 0x15764d582b68a3f) (w 0x187a2e0c0e70611 0xf5c5ca46c1853a 0x9e239dc5430c52 0x1de6186830b051e))))) (q (q (q (q (w 0xd92421c37708f9 0x9cc2fb486186ee 0x1c241a34b558c2e 0x17e406289e8970f) (w 0xc5c49e4b8f8982 0x2f8631386509737 0x21a20fec4d503f9 0x19421d8c3b10e62)) (q (w 0xe8c2614bed8f46 0x2fe6340879097ef 0xd925fdc2bf0685 0x2eaa5fec4f309de) (w 0x2eae2d685b507c6 0x2ffe35e86cf03b1 0xec643986670761 0x2fc2322c6450b35))) (q (q (w 0xa3413d4c0182aa 0x694601c2bd0576 0x301e22f8982980b 0xd92604c5c30b59) (w 0x792605c49f092a 0x30362d685b50b92 0x24ba2c4c5890add 0xd0a497c46707ba)) (q (w 0x15ac15d4c0f862e 0xc5c1a24c1188fa 0xfac32287449827 0xedc59841ad835a) (w 0x305613c83069663 0x305e3d787850bcd 0xada21cc4391741 0xc5c5034ba184de)))) (q (q (q (w 0x306e06281289833 0x307613a81e1060d 0x12fa60fc0a5023d 0xd92610c3e307b2) (w 0x13245dd4c2387ba 0x309613a83089777 0xada613c03500e9 0xde42b74c2984ea)) (q (w 0x30b622f897a9857 0x21a2617c3b506c9 0x8140f24b899712 0x90435d86e09863) (w 0x1b861bd847c8483 0x2e265c483b110ca 0xc22619c40b1405 0x2ff42614c35853a))) (q (q (w 0x181c12d85e8986f 0xd6c1b78bde9873 0x30b62338c2c97bf 0x11f261dc7070cb9) (w 0xed46044c3d8902 0x30fe1dc8b5e9813 0xee44bd8a6d0985 0x31061bc8ac294db)) (q (w 0x148a621c5ff0ca1 0xd6c2814c458f2e 0x15f40c58564988f 0x312e13f826a9893) (w 0x1832626c063025d 0x2b3a3c7c71f0f1e 0x2fe43064c4f87ae 0xa2c22a878e97f3))))))) (q (q (q (q (q (q (w 0x250a628c6530c9a 0x11cc2004943876a 0x31561da840098a7 0x2b4a53cc41b14f1) (w 0x25143a94ad38842 0x315e1df89d8928b 0x2ba23cfc36f0f3d 0x1b941344ae987ae)) (q (w 0x316e0e385a298b3 0x30aa62ec2570bed 0x102c4af45838b06 0xde461e495f8c56) (w 0x106c2108a44987b 0x13244368a6d12f6 0x21a45c484cf10ce 0x257a210c3b110ca))) (q (q (w 0x15e443b8c410bfe 0xde461585830aee 0x1d141c48ab68b07 0x199c43b85ff0c56) (w 0x1d243ca87830a4e 0x21bc29d89651692 0x135c431886b0b06 0x21a45c484cf09b6)) (q (w 0xec4432887110f2 0x17fc24485968b07 0x2d243c1866710ee 0x160c61e886f0a76) (w 0x136c26b886310d6 0x21944348b89099e 0x160e43888790762 0x165e315838917d1)))) (q (q (q (w 0x21cc21085490b05 0x168a210c87910ea 0x111c570458383aa 0x219c21083b110ca) (w 0x21a45c48879099e 0x21ae0d28b6c8843 0x694436c37d0ae9 0x21c622f844890df)) (q (w 0x10824afc0591479 0xe6c4bf44219732 0xdc42c44a6d8ade 0x1f8c59b882486e3) (w 0x21a4210814f0282 0x10845b983b110ca 0x17fc4f243b190d2 0xec639883b08843))) (q (q (w 0xad22c4c9cf05f1 0x29458d47e384ae 0x2ade37a82ae939f 0x51e26f81471379) (w 0x2cde1cd81bf0b25 0x25fa5b9c0cf0961 0x68c2a2497f8a86 0x224a5c4c1e30462)) (q (w 0x554331880709be 0x2e6620887c1111a 0x1b125f4c4cf1831 0x6bc0fb83cf08ae) (w 0x224a1e7c0f901ee 0x2d9441344578cc6 0x4c40a881410f82 0x306624e847c8d8b))))) (q (q (q (q (w 0x2d62620c6c5169d 0x137c5034b5989be 0xb544484c5f864e 0x223458e866718c3) (w 0x137c29187530e26 0x5640aa87e5100e 0x3196335888c98c7 0x1dbe005876f08f9)) (q (w 0x120420886c512d9 0x2c23e887f0f82 0x220c555806300aa 0xd9c34646c598ca) (w 0x143c23c847f0902 0x224433088928d1b 0x319e331888c9557 0x22040748c1310f5))) (q (q (w 0x31a606284370962 0x17f4124829f0305 0x8c418281dd0606 0x21ec0a3866d0466) (w 0x128c05b80b1159a 0x217c0b58c13064e 0x11e434684810092 0x1d24389873d18d2)) (q (w 0x220c26f85250ea6 0x1b140968131110e 0x319c449880700d6 0xda44fe40b198ca) (w 0xbc016866f0ad2 0x3e407b80830bc6 0xc7417d86510c0a 0x3a4223887b111e)))) (q (q (q (w 0x1ab4345875b13ea 0x1d4c3a4874b1102 0x220c26f8527165e 0x11f444484810a66) (w 0x2b3400681a3086e 0x8bc11881c7030a 0x2c411a823b10be 0x21f44038c671126)) (q (w 0x4c40628885108a 0x2d3a016c6c5025a 0x224c448802f891a 0x223433186670163) (w 0x133c4e08c12828f 0x22040a387e482d7 0x55c07281531106 0x1b140968131005a))) (q (q (w 0x51e3328892805b 0x8ba17dc31d0ca5 0x199c4464369838e 0xb54356c8910d1b) (w 0x1f9409887130686 0x201c43d831502b2 0x1f04362812d02aa 0x123426f8aaa8eb7)) (q (w 0x21fa4e0c5270a4a 0x12342918b99147a 0x2704205868d1122 0x268444181590fca) (w 0x4b40aa88070262 0x1d6c3a987c10d8a 0x12f4204475b81d2 0x29c44e0cae106f6)))))) (q (q (q (q (q (w 0x1f0436289a10eb6 0x11f422f89848eb7 0x318a51ecae106f6 0x199c4498891091a) (w 0x5643f281310cc6 0x22044d088830a1a 0x1d6c3e086c5025a 0x319c449475b911a)) (q (w 0x221c51e8a709343 0x21fa555c5190d8a 0x2e664438411147a 0x221c51e802d10fd) (w 0x1b145cc875b0d8a 0x220a016caab0eb6 0x1b14097802d18ca 0x1b161d58880805b))) (q (q (w 0x1d6e24682d5137d 0x26fe06880d50cfd 0x2aae16783210685 0xc841a182890ca1) (w 0x8dc11c86788513 0xc5c5348c129733 0x34c06b867c98c7 0x13e427b836498d3)) (q (w 0xc44166834298d7 0x8dc11c817498db 0xc2c147830c98df 0x31ce2ff85e698e3) (w 0x8c263ac0e70615 0x19ac4414c7780ae 0x31ee18b8c4298f3 0xc2a63ec24b045d)))) (q (q (q (w 0x150c56c4c7f83c6 0x320e122822e9903 0x8ca642c09104d5 0x209a531c23114c6) (w 0x55c0954c87805a 0x322e03384069913 0x12b2646c3d5077d 0xeea647c523139a)) (q (w 0x32462da85af07b2 0x2eb2649c8870305 0x17da5d6c6290a86 0x11f2309c2730c26) (w 0x325e0968c958016 0xf264cc1970455 0xf6086810f041a 0x11f264dc0cf1469))) (q (q (w 0x20ea64ec2bb0c7a 0x106c41d4c9f8cc6 0x2b8422189ad06ca 0x26645468a2913b2) (w 0x1642014ca18a22 0x13b42604ca386f6 0xd9423384c0994b 0x32a61bd8a8c994f)) (q (w 0x17a2655cae11519 0xb543174cad84c6 0x2a642408a3b0f2a 0x296c58086e10bce) (w 0x10041d98667107e 0x29e454689991452 0x10dc5468a291952 0x111c512883d0886))))) (q (q (q (q (w 0x32be41d89991956 0xf7c5188ad306c9 0x16d41028ca9160e 0x111c22185470b5a) (w 0x2a3c4cc8a8d1452 0x156c5468caf15c2 0x2ca441b4ca9993e 0x29b2657ca8d1952)) (q (w 0x1524605836517ca 0xde45148a8f0766 0x111c5468ca9106e 0x20c465089990886) (w 0x11f46578ca9106e 0x2a34654883706f2 0x26e62ff89b89943 0x1bac3ca862f11de))) (q (q (w 0x297e52f85e69953 0x2612657c6df0441 0x110c5468a2900ca 0x32c665584731332) (w 0xc2c15d820704a1 0x71c0e885df1136 0x9462cd85a30b6e 0x1dc43c289b90bcd)) (q (w 0x302c47988f1086e 0xd945f286f7144a 0x28a42218a8d0766 0x3284288854911de) (w 0x2a3c4cc8cab088e 0x29465482ae8ee3 0x94454d818d0596 0x2437b8a250ee2)))) (q (q (q (w 0x2a645f2839b11e6 0x25741b28c0b12be 0x12f44c18a9f0a92 0x23c41d18a8f0766) (w 0x32c454e8481088e 0x266422188ef130a 0x32842888a8d1452 0x26ba128ccab08e6)) (q (w 0x94437bc40115a6 0x2a34514847311de 0x32ac2218ca10a22 0x2a341bd847d1332) (w 0x1dc61e98ca684a3 0x2b324ccc06104a1 0x4bc0748a63097a 0x26be1288a4d076e))) (q (q (w 0x8cc11a81c718c5 0x27cc5668a750462 0x3a444d80c511d2 0x944526812d0262) (w 0x29a41a249b99332 0x8cc11a81c7062a 0x2c12512c1310462 0x1fba514c131046a)) (q (w 0xaac55a84a3058a 0x71c53d86fd138a 0x29c41318a29045e 0x614006819f08fa) (w 0x26e42238a6f144a 0x39444d8811025a 0x266452680c501d2 0x26644d7812f04a2))))))))) (q (q (q (q (q (q (q (q (w 0xa3c19c49af84a2 0x9444cc812e851f 0x2b34512812c9373 0x3a4072889b1022) (w 0xd9422189b9018a 0x266452688e9135e 0x28a454949af84a2 0x29c44fb82630556)) (q (w 0x29bc0078185033e 0x11f4223849f073a 0x20441bb812d08fe 0x31407480e51136) (w 0x26bc1288999149a 0x28a41b48a7a935f 0x26bc097436984c6 0x28f24d7c99904a2))) (q (q (w 0x26664d7899911d2 0x9424d7c87108f9 0x118461149f7825a 0xe44514c4c70986) (w 0x29ee646840694d3 0x2a362038c0708f9 0x2a3e1bd8ae113c2 0x27da549c5bb0c9d)) (q (w 0x17ea54cc25100c2 0xa4c2fd4a9b888e 0x294254ec4470bea 0x9dc2fd4a9f83de) (w 0x1faa2fdc447153a 0xaac55a84a3058a 0xda413186fd138a 0x2b3423e844714de)))) (q (q (q (w 0x2a645128185001a 0x20340748897018a 0x2934030812f01ca 0xda64cc850f04a2) (w 0x28ce5398ab51465 0x225c406819f1449 0x31407480e5024a 0x29344cc850f04a2)) (q (w 0xda61b48a711532 0xda4512c061025d 0x68415d436984a2 0x2b8425e89e09533) (w 0x9441b489b906f6 0x27860338a8e9373 0x14341b489b911b2 0x4b21b4c2511332))) (q (q (w 0x1fb24ccc251155e 0x5141a249b9829e 0x117c23e4a8f862a 0x942557c37b15c2) (w 0x73c33e4ad39506 0x1a2c1a082f918de 0x1d8c13082590e26 0x1a1e0c685690d0e)) (q (w 0x95c13182bd14e1 0x1c244b782f70ec7 0x8ec2238a8f14de 0x2c18a87cb08fe) (w 0x226c40880550012 0x94406280e901ca 0x27dc094836910d2 0x21a64cc825115a6))))) (q (q (q (q (w 0x882532ca6505e9 0x30c42d64ad395ee 0x17544664af78b6a 0x16c42da85470aea) (w 0x21940e381d115f6 0x2b4a582c50f06d2 0x300c0168b050476 0x11fc25e844714de)) (q (w 0x154004800b0f8e 0x94406280e9112e 0xda443280411332 0x15d2432c8690a1e) (w 0x4a412848698736 0x2196128806310ca 0xd9c1bf86871565 0x111c2fd847f0a72))) (q (q (w 0xc545388a9714de 0x102453484048d0f 0x29a61ba83649333 0x16d2432c86513ed) (w 0x10dc2f649f78772 0x95c15f8a9095a7 0x2942582c2bd0576 0x278c51e41898312)) (q (w 0x301e29d85e693c7 0x19e24e0c9c113c5 0x1e0c2f549e38d9a 0x30c636f821e9847) (w 0x942631c2630555 0x23e24e0c9c1025e 0x30ae2a985551856 0xde45628a8d1651)))) (q (q (q (w 0x117c2398984951b 0xd3c2a58a5088e7 0x231c28788e8958b 0xe6c1ca847c991b) (w 0x199c55a86869943 0x4c415088ef0d0f 0x3141b48afd10ca 0x226c42788e71162)) (q (w 0x4bc072881101d2 0x329e12889c1149a 0x15a42d18aa50eb9 0xfbc29d83f507e6) (w 0x614566844714de 0xfbe1b48afd149a 0xfce43281311609 0x111c2a3836915ed))) (q (q (w 0x226c1f981a5159a 0x7441f743f5949a 0x2acc25e83f515f6 0x29c41f981a5159a) (w 0x226c4618811194e 0x3a4062836915fa 0x2934128812f01ca 0x143c46643ef9382)) (q (w 0x1d7633188d287eb 0xac20580790f8d 0x3e4294823500da 0x1aac3a7821f044a) (w 0x28d437f870113ba 0x198c53a84df063a 0xfd457b8afb03a2 0x12f422384810a8e)))))) (q (q (q (q (q (w 0x6940068acd08fa 0x4c41f98185000a 0x3141b48afd10ca 0x143c40680e9112e) (w 0x293409780e507de 0x1a1a015c2511382 0x2bf452688650262 0x22b44628a7106d2)) (q (w 0x143c40688971096 0x3a4072802b119a 0x94409780c5149a 0xae4e083ef0a1e) (w 0x29ca036c3f511dd 0x17fc15d84790c7a 0x17b42f48185086e 0x1bf44ee8785044a))) (q (q (w 0xac02082f50dfe 0xc5c1b48afd03a2 0x3e4004876281f3 0x3e6559853b0056) (w 0x29c453e826314c9 0x1040e8831701f2 0x2acc1b48afd0056 0x168c51c85ec81f3)) (q (w 0x29f436b8aa50f06 0x71c3bc43ef8a76 0x4940208a7107de 0x2bf412888650056) (w 0xfbe5268a6f06d2 0xc3c0048bfb0575 0xfbc09281310616 0x1c4c53a80f9155a)))) (q (q (q (w 0x2f1421b85ed0f16 0x14ec015886504a2 0xd0a1f9ca6f1566 0xfd615f88650262) (w 0x191c3178c9d14e5 0x11f415f848107ea 0x16740c2800b0576 0x1e541f981c7044a)) (q (w 0x28ec38986df0ee6 0xfbc2f6878b0f0e 0x10dc1b48afd0082 0x2acc29d802b178a) (w 0x29d453780f9155a 0xfbc12b877c87df 0xda453780f9155a 0x944432802b024a))) (q (q (w 0x130a07cc59514ea 0x302c33383b71756 0x29f436c894b1466 0x11f4538848107df) (w 0x71c004800b057a 0x4940208257061a 0x2acc646836915fa 0x2bec53a854714de)) (q (w 0x9445e2844701f2 0xfce526802b10ca 0x252c519866700d9 0xaf45388a7d0db2) (w 0x2acc1b48afd0082 0x71c2238a7514de 0x2c23e84810012 0xfd60158a4d178a))))) (q (q (q (q (w 0x49402083ef14e1 0x2acc646836915fa 0x2bec53a854714de 0x9445e2844701f2) (w 0x1204526802b10ca 0xb7c5738a7287df 0xaec13782bf0306 0x11f424083f507de)) (q (w 0x71c0f080090016 0x29d45378437191a 0x2f1422380f915f6 0xfbe1f98a4d0056) (w 0x28ec3d086f10c9d 0x29bc21b85ff0bd6 0xc3c1f98a750a8e 0x3e457d83ef0616))) (q (q (w 0x4945268bc5088e 0xfce12888650056 0xedc26183e30b65 0x83e10785d287eb) (w 0x29cc33383f50b5e 0x4941f7830b07e6 0x111c07c8afb0a8e 0xac4328251178a)) (q (w 0x302c64a43ef949a 0x151c07c8afb07ea 0x2f146468125088e 0x2194128802b149a) (w 0x98c55a8a8681f3 0xfce1b48afd031a 0xfca1fac0091805 0x8921f9ca730bfe)))) (q (q (q (w 0xfcc07c81c714ca 0xfd4538818d04c6 0x29d41f78aad062e 0x2acc1b48afd0082) (w 0x2f142238a6f086e 0x1b207cca4d0056 0x15da036c0f90cc6 0x19c207cc0090016)) (q (w 0x15221b4c43704ae 0x2c07c847f088e 0x11e41ba877087df 0x297c31543f388fe) (w 0x15d424085390af2 0x240058bef01f2 0x10dc2238a6f0bfe 0x29d4646812507e6))) (q (q (w 0x199c539806d0cc6 0x944432802b149a 0x15d431c866c8a53 0x2fbc00580090a52) (w 0xd92294c02b00da 0xfbc57f85751942 0x110c004800b0a52 0x2934646806d07e6)) (q (w 0x2194128802b024a 0xd644d6879e80db 0xfbe11d8c12824b 0x944015806300d9) (w 0x39427a84c28057 0x94628f830880db 0x87c17a81850fc5 0x23aa28fc6df0d16))))))) (q (q (q (q (q (q (w 0xdcc5534529831a 0x96418c82f486e7 0x1a1e29d85e88b67 0x1b5e2d783d90b69) (w 0x1b6602480510f75 0x1b6441680450f8d 0x1bc649d83b08db3 0x220a37ec05112b1)) (q (w 0xc9c40845298a52 0x2b1a3b1c8f50dff 0x2ac41d84787876e 0x1e7e22385f48f17) (w 0x206a3f1c0e30251 0x2196452883b0196 0xc2a49dc5c50b5d 0x83e36b85af041e))) (q (q (w 0xc5c4d6caa90cbd 0x75c33e86d09383 0x28d648281829467 0x4b251cc0e90619) (w 0x1cac1fc4a4d80c2 0x1e263a787888e57 0x297e11780090455 0x11842244a6583ba)) (q (w 0x29c641a818294df 0x26aa539c19f0579 0x2a824d5c5f70f3a 0x31143174a7580c2) (w 0x2a1e2a1857694fb 0x8aa553c295060d 0x2d92554c1bb036e 0xcc460a4aad82b2)))) (q (q (q (w 0x6600c80ba9563 0x2ace11981df14c5 0x2a860ee8aa10615 0x8a2553c28d154d) (w 0x233255ac1bb036e 0x13444104ac78822 0x111c0774afb899e 0x207c24687dc95fb)) (q (w 0x238c24687ec960b 0x3116650859097f7 0x323623c86370be9 0x14fa653c72907f1) (w 0xfda654c6810eb2 0x344d74cab8756 0xc141194cb1959a 0xd9c1fe4cb3857a))) (q (q (w 0x131c1e983bc996b 0xd9c5d38740996f 0x38c5124741895a 0x2c4d78bc4974f) (w 0x32e651d85ea935f 0x239265dc00b025d 0x2bee57d880f09be 0x1f5a65ecab9119d)) (q (w 0x222265fc7db0bfe 0x78c6484cc18a76 0x2c7e2fe8b1e9923 0x8c2517cafb145d) (w 0x331607c8cc38346 0x8a2663c19518ed 0x3326123819500ae 0x332e214842d06c9))))) (q (q (q (q (w 0x29c2666c1df1275 0x2ea667c24d049e 0xccc63a4cd1803a 0x9fc0448be698eb) (w 0x1c5638a867897cf 0xeac3d9872f07f1 0x1041174cd38a26 0x14640158b5c99ab)) (q (w 0x33661d584b299af 0x130266dc42f06c9 0xac5f44cdd81ce 0xe6c2c94be98a32) (w 0x18fe31f81c119bf 0x20ba670c1d10b39 0x106c62a4ce3899e 0xe6c1c9895499cb))) (q (q (w 0x1b6411a807899cf 0x20c2674c225043e 0x19a40154ceb8cd6 0x170c2c2836499db) (w 0x164c1ac8bac99df 0x7925d6c61719de 0x33ce3098cf18346 0x33c62fb827319e1)) (q (w 0x33cc67886191759 0x20d410285a914e2 0x25542a185770372 0x1b8c33c4bad86fe) (w 0x33a428986da99eb 0x30241ea83db105a 0x20ec41a858506ca 0x1418484bd105e)))) (q (q (q (w 0x255441281e501f2 0x2eb431481c7030a 0x20d430c8b7f053a 0x33cc67882930c2e) (w 0x150c1bf857702fa 0xdfc2a185770346 0x187c31a847c8c2f 0x78439b85f70f3a)) (q (w 0x6e430b8a710c86 0xdfc4aa85430aee 0x185c64f88408c2f 0x29c430c87a88c2f) (w 0x20d441d893b19de 0xdfc4aa85770372 0x6e62a186170b5e 0x2c0a30bc3b90809))) (q (q (w 0x1ec230cc14f058a 0x247a31ac53b12ee 0x9ec15a47378756 0x71c02082288f53) (w 0x5e00b80c08453 0x209621284310db1 0x307a0dcc1b91079 0x130451741338266)) (q (w 0x1b1c0c849778992 0x1eec0a88830975b 0x2574061499d933a 0x33a62738ade983f) (w 0x12a2677c05110fd 0x163a678c46b0132 0x14545bc458f8aaa 0x129e28984a696f3)))))) (q (q (q (q (q (w 0x2df2238c49708e1 0x14544ca4b7d8a2e 0x33ce28887b2932b 0x2dfa562c1731589) (w 0xd345e44b7f945a 0x1e3e2a8878e9793 0x317a519c16f1465 0x14340b54c5f8292)) (q (w 0x6260b6818882d7 0x11c23aac54d0ea9 0x127c5ef447189fa 0x2c562898b1497bf) (w 0x24f23adc14f0eb5 0x8142e84cf7862a 0x19dc348805299f3 0x1a4625d83be80a7))) (q (q (w 0x33ee3ce861f0bed 0x14da67ec19f1805 0x13242604cff9996 0x340e29d85649a03) (w 0x148a682c3b91331 0x10443ed4d078e9e 0x10444064d0991a6 0x155c5ca4d0b8f72)) (q (w 0x15c40e285929a1b 0x343e0f285ae838b 0x34462d786d70ba5 0x168a689c9090305) (w 0x9d44d54d158756 0x346627c8ade9a2f 0x242448285ff1219 0x60a68ec1831a37)))) (q (q (q (w 0x9bc0c14d1f8aa6 0x1876231861c9a43 0x348e49285ff1241 0xa7a382c6bf0e09) (w 0x2242231c46508c6 0xecc56f4d258bfe 0x34a60f18a5e9a4f 0x31e06480c70cfd)) (q (w 0xaea695c0e70985 0xcbc6904d2d8326 0x3ea697c30d0616 0x348415b40318062) (w 0xe4c5674d318332 0x15d2567c47908fe 0x34d62a28d3386fe 0x16ba69bc0090575))) (q (q (w 0x131a688cd110416 0x68415a4d398746 0x340621b8d00856b 0xadc15d819b1a41) (w 0x1e8e3d18c429a77 0x2c7e2588b1f0ca1 0x1ecc4b287430f42 0x34fe68085ea9a7b)) (q (w 0x347a6a0c2630559 0x347a6a1caa71552 0xc226a2c2db05be 0x30d459c4d47865a) (w 0x3526335802a986b 0x352e3d9872f07f9 0x3536015852b0dc1 0x353e464818d10fd))))) (q (q (q (q (w 0x23526a8c0cb101d 0x35426a9c8c30756 0x12345884d5181b2 0x3556015889b0fce) (w 0x355e06780d91001 0x35660c680a50fe9 0x60a6adc8e90305 0x270c1fc4d5d91f2)) (q (w 0x30c432f49c38442 0x22440c689149863 0xf4c56784c09abf 0xe6c4964d61888e) (w 0xe644964d63872a 0x313c28343918722 0x111c26086851ac6 0x1ad628b86b49acb))) (q (q (w 0x88c10f8023153d 0x15942fe8af29acf 0x27143af862d1346 0x12042834af39296) (w 0x345c3198b389ad3 0x2f1456686b89ad7 0xedc2d84d6d888e 0xb1409c83429adf)) (q (w 0x34c669882ba9ae3 0x14026b9c0511185 0x35d6087810b006e 0x266c445818d121d) (w 0x6ec1294d778446 0x1dc0de82529af3 0xb1c58141bd80f6 0x35ee13a85f89607)))) (q (q (q (w 0x12ca572c17d15c9 0x82c03d4d7d8b12 0x6541184d7f8422 0x360e37a89a29b03) (w 0x2f5a6c2c4d70e3d 0xc843d24d8785aa 0x36263048bc88f4b 0x177a6c5c1c70b3d)) (q (w 0x35242db864b1866 0x363626d87549867 0x1c826c7c02303b5 0x31726c8c4db09ae) (w 0x363c1114c5d8bfa 0x12245a04d8f843e 0x361626d8d849683 0x32a26c9c1a50575))) (q (q (w 0x2f22654c5ff0c16 0x16c0954d95811e 0x36663b9859c9b2f 0x298a6cdc40b16bd) (w 0x67c1184d9d80ca 0x367a6d0c0651b3f 0x2f845884d9f9a6e 0x1a046c889650f42)) (q (w 0x1d2455583431682 0x368e4b2870912ca 0x1e543238a551865 0x2bd252acd4912ca) (w 0x3543374c338012 0x16f635e85bc9b4b 0x144628881411749 0x280a35ec5c31add)))))))) (q (q (q (q (q (q (q (w 0x16642594d6f8822 0x284c58f45998ca6 0x71c1164b1f93ea 0x36960688da4845b) (w 0x19e2307c4510c1d 0x254c5be4da78d8e 0x15a41c2858092a7 0x4741584da98aca)) (q (w 0x369433c4dab844a 0x36ac18d81871b5b 0x1b7c5ab82f50b66 0x36ae32f868b0dea) (w 0x14826d7c0a70cdd 0x7444d64db18912 0x36ce361853c935b 0x17b26dac7090681))) (q (q (w 0x14f4307c5e90c1e 0x19e434086c30f22 0x14f430185e88f23 0x19f26dbc75702ea) (w 0x72410f4db98096 0x133c06c8b1e843f 0x16c24f4c0d913d2 0x336a6ddc1ff0416)) (q (w 0x74417a4cdb8856 0x2dae0e08b6a9b7b 0x36a23bdc77b0b7d 0x37063408dbf8ed6) (w 0x31ba6e1c0511329 0x17fc4104dc59b72 0xb1c4034dc7903a 0x372e3c9826c9b93)))) (q (q (q (w 0x373649584cf11c5 0x2a226e7c6490c5d 0x31a40ba4a898476 0x19dc35280e09ba3) (w 0x1c7c1e6865281c3 0x31ba6e9c2c118de 0x1941184dd58cfa 0x86c11883b09baf)) (q (w 0x376611a8041030a 0x372e0b8808d1b95 0xd1a661c0651985 0x37761618ddb847e) (w 0xa04194c7050651 0x377e26786508e0b 0x20322e4c5c90b61 0xb0433c4de1864e))) (q (q (w 0x379602680e09bc7 0x1f526f3c1e10b91 0x162c2ba4ac7958e 0x37ae02389589bd3) (w 0x133c6f6c4111181 0x2fb26f7c5230a4e 0x33bc4134bed899e 0x299c63087e499df)) (q (w 0x37c6028812298c3 0x27ba617cc2f0b59 0x93c0c149ef831a 0x28b44824df3849a) (w 0x1f6416387c09beb 0x37de1a283430476 0x1f222d4c5a917a9 0x21025eac7db099e))))) (q (q (q (q (w 0xc9c4924ce399c6 0x1c7c6374df99036 0x1eae20887aa9bf7 0x137626e84d90e41) (w 0x22da65accb508f5 0x37f61a688af162a 0x1bbe11286ef1345 0x280a6ffc2d30f49)) (q (w 0x95c37d4e019a12 0x1ea60cd87a89c07 0x2dbc34482191329 0x36418b87b31736) (w 0x15442a6862a9c0b 0x382615f82ba9c0f 0x382e1118347030a 0x20fc41382c71749))) (q (q (w 0x19441e68bb49c1b 0xf14259464d8c9a 0x13345a48a031426 0x383e6fc8342976b) (w 0x364236ecd070db9 0xc3c1094d078f4a 0x384e06c887a9c23 0x2e270ac0370219)) (q (w 0x29ac48e4e178132 0x38661988c1c94d7 0xada054c6990151 0x2e6234cc2d904e2) (w 0x17141094bad975a 0x1bea109c03503c2 0x1a9406e4e1b84c6 0x1ee206ec08f0cee)))) (q (q (q (w 0x1512352c14902a2 0x103c6d84e1d834a 0x12cc21c84b09b63 0x37266e4881e8873) (w 0x387e43f82c711a1 0x324e64982c71a25 0x30a710c2c71255 0x22bc4b94e238136)) (q (w 0x25ca712c8d7109a 0x389e42b88ff1172 0x30ba714c04100f5 0x2dd22e3c3650b8e) (w 0x13442534b7583a2 0x7fe0ff8182894f 0x129e45184a71011 0x2472617c18d1a05))) (q (q (w 0x238a715c8a903a2 0x2474495881f1936 0x74448c4c9b9152 0x26544204e2d914a) (w 0xe8c2624e2f9156 0x225c0288828898b 0x110639984409c63 0x1f7a719c14f0ff1)) (q (w 0x60a71ac141029e 0x12344684e379202 0x12344544e398fd6 0x1f6424687b69c77) (w 0x148c2928e390822 0x1ffc246892a9c7b 0x38ee71d87e69c7f 0x234a720c4df103d)))))) (q (q (q (q (q (w 0x3422721c80d09be 0x39162938523099e 0x391e49284df1035 0x392671e84cf1c7d) (w 0x3912720ce411255 0x24fc2914e499c92 0x11bc04e4e4b8a32 0xaea085c10b0222)) (q (w 0x2b645bf446f959a 0x23945fd8dee9c9b 0x37be71e8e4917aa 0x2392717ce2f11c9) (w 0x2f52724c8ab01b2 0x29b423e4e4f808a 0x394e0048a3c9ca3 0x12a272ac0591479))) (q (q (w 0x2c3c4904e5786be 0x30ac7284e59924a 0x74448f4e5186f2 0x9c0904e5b9156) (w 0x156c7284e5d844a 0x1a2436f8e5c9ca3 0x397602587b30cbe 0x1ea272fc00d1805)) (q (w 0x15542b747a982f2 0x396672c89229cc3 0x329e3a48411194d 0x2922731c37908f9) (w 0xe4c2544a4992ca 0x2612732c47908fe 0x151468b4e6786f2 0xee457b4e69983a)))) (q (q (q (w 0x246469186869cd7 0x263c1104e6d9242 0x39be40a8182931f 0x39c668484df1a15) (w 0x39ce2058407158d 0x35fa73acd370259 0x173e2e785cd07be 0x2f126bfc5f30ae5)) (q (w 0x1244684e77888e 0xf5c3484e798fb2 0x35962aa8d648d23 0x30d2655c5131955) (w 0x143c5a04c3584de 0x84e12682129683 0x32a25d9c54f1765 0x153c2de4ca982e6))) (q (q (w 0x1dee2a7877a8b7b 0x1bf2527c171149d 0x144c6a546fd8a2e 0x254e28b89529a97) (w 0x36c24f4c50d13d1 0xcbc109450f8a1e 0x33662898cd88427 0x2fb2654c5511951)) (q (w 0x5245ac450d8a1a 0x10e6289843896b3 0x24425f6c41107f1 0x32c26d8c9231cda) (w 0x8140c14cb181d2 0x23d451787a2840b 0x71273dc8f311e2 0x462c41c58342))))) (q (q (q (q (w 0x39f629d891e98b3 0x11e273fcb051021 0x3a062238acb15be 0xc74741c0cb05ed) (w 0x2bf657e8bc49d0b 0xaf2743c6df1335 0xd926bfc63f1afe 0x12045e047bf8f7e)) (q (w 0x3a2e26888e29d13 0x1f9a746c1dd0305 0x30d467d4e8f829e 0x3a4e02d8b349d23) (w 0x1fe274ac30f0a21 0x5044004e9782b2 0x5044164e998292 0x3a7627a84c09d37))) (q (q (w 0x12c274fc141106d 0x1ecc3a18b111d12 0xb9e3bf82e69d43 0x3a8e0b881730bd9) (w 0x3a42752c6631251 0xc340f185450cc6 0xb4c6ed4e9184ea 0x24f46ff83469bb7)) (q (w 0xea4390871f18de 0x25943848aab162e 0x189c63783468753 0x280c1e2864d0e3e) (w 0x1c242678aab162e 0x122424189650f42 0x9240c9822a9bff 0x189c6c286508327)))) (q (q (q (w 0x2e6c555834318de 0x25943d08709062e 0x7c1d04ea78912 0x37b43e4401f8b1a) (w 0x5440a787b68b1b 0x20e466c882c9bdb 0x3aae4178ce31d53 0x1402756c53b1a29)) (q (w 0x50441a4eaf8f32 0x3ace21384069d63 0x27a275ac6631255 0x2d9275bc9d1062e) (w 0x3aee0158eb982ba 0x3bc07881570259 0x28a45834ebd8056 0xa541594a298772))) (q (q (w 0x3b0668b8c289d7f 0x1e7c24986650c3d 0x33b40158507153a 0x3b16332802a9d87) (w 0x3b1e015890115bd 0x231a6cec19f1b39 0x2182764c8350a2e 0x2b7c23c847d0886)) (q (w 0x145c4664ecb8056 0x2b8c6d845179076 0xafc12b89231a46 0x100c5688d37057a) (w 0x33b476384190766 0xac76285451d86 0x2b8e1bd847d0902 0x8c411981bb1d19))))))) (q (q (q (q (q (q (w 0x2b8e57185169d9b 0x4bc29884bd0805 0x2b840318a8308fa 0x300a201c02b06f6) (w 0x14c60cf80611412 0x1a0e01583f50d05 0xac074876f025d 0x300c3418ad48edf)) (q (w 0x3b0c571876f0d07 0x2a4440e476f8a8a 0x2a444104ae3914e 0x2a465718ae71156) (w 0x21d443c8a1f0841 0xac335876e943f 0x111c2a485768edf 0x1dbc0d28b9d06fe))) (q (q (w 0x2b2c5168eca8edf 0x2efa571c02b088e 0xac7658ec90cca 0xac20f8b5e95cf) (w 0xd7c1db85171d87 0x2b8c2a38ae706c2 0x286c37c4ae78ede 0x1f9c16a8a908df3)) (q (w 0x32fa37cc6f91152 0x233431782230092 0x252c3848935143e 0x287e55e83470e1a) (w 0x234443b80491369 0xadc15f8a1f0fb2 0x120409886f904ae 0x306423e8185025a)))) (q (q (q (w 0x10dc72f8c0307ea 0x199406280e901ca 0x240476587871596 0x3aec2018531157a) (w 0x2b8c676802b15ce 0x9ea201cd490ede 0x5e40bb82b91a76 0x14c62aa85930c7e)) (q (w 0xdfc2ba84990cd6 0x2b8c20181a517de 0x100e676802b0ede 0x11e423e844510c1) (w 0x237a24cc02b15be 0x100c31fc83b0a2a 0x2f4c0cc81828df3 0x9d47608af515ca))) (q (q (w 0x30640978ebd1852 0x33b4015837b00c6 0x3af4097476f8806 0x144c46648618806) (w 0x1dbc201851391be 0x2b823b7c6f90a8a 0x36c243bcaaf0892 0x95c3848a3b0cca)) (q (w 0x4c415e82d5068e 0x2ee40968cb115e2 0x33b4577802b025e 0x3aec55e840310ee) (w 0x60a341c6f90d06 0x2b941378305156a 0x2184341898914e6 0x1dbc4d7812f1772))))) (q (q (q (q (w 0x1be42018ced0056 0x21dc59c88608d07 0x1a0c2ac8aed00c6 0x1a0e20185450df2) (w 0x144c1af83b51d85 0x126634184030932 0x343c41a806110c1 0x155c46c8b390a2a)) (q (w 0x12642a9855902fe 0x144a24cc6830806 0x19ac201849910ee 0x35fc6c944998056) (w 0x124c224837f034a 0x2e74201802b17de 0x100e015866b0932 0x106420f8445157d))) (q (q (w 0xffe1ff84be8933 0x2ea28ac437180d 0x3984536468388ca 0x1dbe221841e8df3) (w 0x1ea2430c4451625 0x290432747a996d6 0x287e1ba847c936b 0x145e015866b0a2d)) (q (w 0x2b2c3ca84371971 0xac2408adf0c5e 0x29b621b86709483 0xd0c38484791476) (w 0xc5c52085370262 0xb1c2ff802b04c6 0xac4808d269483 0x2a4462984be9523)))) (q (q (q (w 0x145c37085171a92 0x110c480841e9523 0x10642128ec707fe 0xffe01585171522) (w 0xffe1ff8d490c7d 0x8aa31fc3b515bd 0x111423c4a91846a 0xffc6a68516957f)) (q (w 0x27641eb8c5687ff 0x2dfc5748baa8a2f 0x37e44f24acb8f32 0xffc0ab81311a46) (w 0x6344d14ae38056 0x37e40a1842095cf 0x2ba649087f9124a 0x206a576c1450f6d))) (q (q (w 0x1204015849d15d2 0x2ba4072812895d3 0x2bf40964ae987fe 0x28b43b880e901ca) (w 0xffc4918ae9088e 0xac33585128ee3 0x14cc53387710a27 0x100c332866b005a)) (q (w 0x1dc6015849d07fe 0xffc20182c70059 0x14ec5b8891095d3 0xf444fe87330e8a) (w 0x24646918c43136a 0x240449088b911fe 0x28ec4fa85490956 0x2c7419387090e16)))))) (q (q (q (q (q (w 0x2bbe12d89a2936b 0x121c24789b51249 0x56c3fc813115c6 0x206c283802b07fe) (w 0xac29b866b02ae 0x121e3b88ae907fe 0x4c423c84b90251 0x1e7c1938d1b1486)) (q (w 0x154c2ac890d102a 0x139c27284eb06ca 0xffc01584870992 0xac332877115d2) (w 0x123e3358922890f 0x121e24384b98056 0x3a43c38a450981 0x24044908a41114a))) (q (q (w 0xffc01683ff0056 0x121c015866b0806 0x3a454b88aa936b 0x20841b28787018a) (w 0x2ba44da890d1252 0x55c0988403005a 0x14dc23c844307fe 0x111c3b884870056)) (q (w 0x1f3a201c77108f2 0x50c0a287f3155a 0x205468d83271486 0x141c1b283ff121a) (w 0x132427384e509d6 0x1dc4574802b0806 0x100e2898ec50972 0x121e0a1814b0f71)))) (q (q (q (w 0x12e64468ae71221 0xac20185330dc1 0xffc541840289cb 0x2bb43ee440389ca) (w 0x1f540a587f889cb 0x100c560802a89cf 0xd6476545138a26 0x100e201851306ba)) (q (w 0x24b2289c4b910e5 0x19a4201477194d2 0x2c5dc44038056 0x19ac48048739832) (w 0x26d64808364925b 0xac2978535192d 0x27a015c40307fe 0x27e05d80c1052e))) (q (q (w 0x13921ffc3df0b59 0x50c4044403890e 0x336447244878fce 0x3832272c91f11a6) (w 0x4d43dc45358056 0x2c5441c4a41827a 0x12c2522c82f105a 0x1f6a534c02b01b2)) (q (w 0xc5c3ad4a97808e 0x23b448e87f715c7 0x32540974ae78056 0x23d40a8852495d3) (w 0x3647504aed8056 0x2bf602889ee95e3 0x230a589c3170a69 0x5044764b6b9d36))))) (q (q (q (q (w 0x238c57187ec96e3 0x1f1a571c02b11aa 0x1f225d5c8c302a2 0x5443e94bd382a2) (w 0x314e0a0882e980f 0x1f7262bc0d31791 0x53c3fb4cb98272 0x11442dd8bf899db)) (q (w 0x194c0d7885711fe 0xc5c1448c0f1bbe 0x1c4c1d584ad17d2 0x27d43a4873d0ea6) (w 0x1d2e01585230e96 0x1f0a5f4c1411075 0x3a3c0a88bf9955a 0xac7018d3c9a37))) (q (q (w 0xb1c3898c0e9a7b 0xac47188810cbe 0x35c405289389a93 0x154c68649398056) (w 0x2e6e0158b9a9a1b 0x35361ac835b0a01 0x1fac6bfc153192d 0xc5c33388d10eb6)) (q (w 0x19ac28284c91186 0x301c476475b8056 0x1246538524980f 0x2c52653c02b0822) (w 0x1dfc6074db1886e 0x28923bfc02b18c2 0x1414701ca4d01fa 0x39860a98a4c9c1b)))) (q (q (q (w 0x19ac7064e9b8a0a 0x1f146d187d89c1b 0xc5c3e587bd0f9a 0x306c6be4da38056) (w 0xac18b83ab03a2 0x3aec5568ae69d77 0x8e411b8da302aa 0x38341d88b9b0476)) (q (w 0x1d6c33585050992 0xec23adc02b0cce 0x2b8c74d8b111d4e 0x22bc46b884d11c6) (w 0x19ac264875b11aa 0x1f2a3adc02b0cce 0x2b8e6f687ef0296 0x325a573c05b0259))) (q (q (w 0x1d6e3ad8da38262 0xf5c2d685f31715 0x11f4230850107c6 0x35fc3bf4b8b88f2) (w 0x19ac3338b8b0a0a 0x1f6a3adcda30eb6 0x300447a8d0915da 0x284c3a784b1018a)) (q (w 0x11e421b8b490f66 0x239433585050992 0x33623adc02b0eb6 0x27d45f0477f8e7e) (w 0xac5a48b110a22 0x63436d822495db 0x16e45e44b8b8056 0x314c46a4be18a1e)))))))))) (q (q (q (q (q (w 0x150c1f18eae9aff 0xa243c74da38e76 0x27d422a840d081e 0x14345a78a030e26) (w 0x37b6015865f1692 0xac20889c716f9 0x38361f68b78938f 0x20e41d58bc1162d)) (q (w 0x34f25e0c831105a 0xc5c5e08e9b81b2 0x18245f086529783 0x14344fa874f01b6) (w 0x2d243d98a451a7a 0xac41c88330bc2 0x2f8618b8831107e 0x29a25e0c4c91781))) (q (q (w 0xe922c4c0d90b12 0x1d3c06d86090a1e 0x1ecc69e850d162e 0x20cc411882d107e) (w 0xac18b85891062 0xf5c2d881c7074b 0x10dc230850107c6 0x1d6c2648bc108f2)) (q (w 0x2bb22c4c6670cd6 0x20bc62988e3062e 0x1324333858911aa 0x13922c4c75b0cd6) (w 0x38347174bc1929e 0x2d2450184231426 0x210447282eb0cbe 0x23d426481410056)))) (q (q (q (w 0x1d6c42088d30cd6 0xc5c69e45898b12 0x1efe51687be8eb7 0x1d6a706c27d0c3d) (w 0xeac48c4ea781b2 0x284c25688cd1d5f 0x3aee01584c91692 0x194275ec0ef15d1)) (q (w 0x3aea62ec2f718ba 0x1e645bf8ebb886e 0xb546074ec38a8a 0x3b1e07e8c969d8b) (w 0x3b260c0855319f5 0x3b2e164818b055d 0x3b3e21b8b151231 0x2ba2753cea71059))) (q (q (w 0x11e421b84b1018a 0x13240158b491426 0x10dc534883a9da3 0x284c76884790992) (w 0x3b4601585891692 0xada574cec715d1 0x27444f44ec785c2 0x2dda769c6b113d3)) (q (w 0x3b4446f4b77992a 0x253c5b945898b12 0x32e609a8cb8929f 0x1d6a768c52b0b11) (w 0x3b560a98129018a 0x3b544168b6b15d9 0x3b5e46883171186 0x3e400485f30579))))) (q (q (q (q (w 0x3645f04ed9978a 0x5045a3475b8eb6 0x2f86479883f1d6e 0x3b5c3adced50eb5) (w 0x12a46d185050992 0x16247688d4d08ce 0x1545e98d489daf 0x23540a9812d1db2)) (q (w 0x20bc6298aec9a93 0x238c46a83171a92 0x141426484a91dae 0x3b442c484671a9a) (w 0x3b5e5ae87f89a93 0x1d2a76cc02b11de 0x237c47789191c66 0x18842518667119a))) (q (q (w 0x17842648da31a92 0x1d2e76885890902 0x35264608ed51d4d 0x2f4c62e80c517e1) (w 0x27444fa813118a6 0x235418b8b491622 0x12042a28d490eb6 0x34f23adc02b0952)) (q (w 0x54c18b84c91836 0x2dac75b8b4697a7 0x13244618bd3105a 0xaf451f4b478056) (w 0xc00481e50172 0x4045e285f300c2 0x16b42d88129025a 0x12a417580b982a6)))) (q (q (w 0x3a6c4184bd388ce 0x143c5e483a49837 0x1d3c06d85510c12 0x306c3d98d3d0a1a) (w 0x36e18b802b0bc2 0x36a1d2c02b17c1 0x2f4c1d285b1038e 0xf0c24084c9168e)) (w 0x119c25483d707c6 0x1b7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(11,972878685924491417),(12,972888031169290388),(13,70124486732194071539032209),(15,4888595568657767060404891605606545),(21,95),(22,12215115830),(23,4612231007314720849945),(24,386605299826214757733571640212996262854666),(30,66498447071048940483936400),(41,193138595101796551330933891082),(54,1139531115805270173),(79,7969948290934929301640),(84,1765440742353985554),(88,623996739915699507583525322777),(92,41210997079244810504903597236757438617),(99,15089733908563597959195),(109,22655985239073264475382795448198745925657593339963),(110,205517995937372218446829543434),(112,222849156487367541195838472202),(124,15503999119),(133,56826155070416369027842188),(146,128657491878089),(153,86441664338046867269173273),(163,123707272953910),(181,37782510941179011878223904),(186,14905419600110310195234),(196,2089335797133173826439968242941962),(199,1324114368627277863),(200,1324114369164148775),(201,1085468127255675049),(214,1247046469598402444111371694857564723497525701960879218163743306932296),(220,1058472916629209118),(222,594274089419844137426158207116),(226,74962256293718160435437736),(235,10994520702001000833034),(236,10994736874783114616842),(237,10994736881380184383498),(254,68457777383735339923533166140278956061),(255,1026919682966642856),(258,1067478468093370536),(263,76171182131347188388020378),(265,8892389092256384262289),(271,11142099159290017587238),(276,792729752825061391),(278,792729752825872427),(288,247603725700719154157431570448),(296,9335106446426121814170),(308,11289668611578937106450),(309,282280554095039643588122443794),(310,11289920815357093109778),(324,14020966716625668972576),(327,1135011021960085660),(346,1040432681274720431),(363,614054529363309102598229131288),(370,136351858475160),(371,423369154452783121),(381,14020088505352482938909),(404,2515266397298923014271456770277404),(427,14794739153262386675778),(436,13651540972481123655795),(437,179225630408775),(438,179227241021511),(440,1121523315976560841),(441,132505044328590),(456,133605361328329),(468,93547158588536098905307678843261641297928318999609376),(472,11677712430),(487,212523165492200682788326650029407069528578917757329434),(489,120410617782426),(503,11806479189566281744401),(505,1040456872946712730),(506,133053390708879),(511,1058470171273437386),(513,85772108693537),(526,1026937277300465809),(527,1026944424327389391),(528,37783396492985339107278880),(529,3547423),(538,72543814295617704243101838),(540,7017998479299053705295269300813850),(543,1522266157712302098),(544,1751962932847730706),(555,132503365976118),(561,7859263338288086687922),(567,14094368951),(568,1139544310682984601),(569,1026940026213752974),(579,837755302798901281),(583,16644841592),(584,297135835857880420980431011864),(588,1094500068877803727),(594,1026944424662892697),(595,7018293135022669957784852675117087),(604,93700606493217119598428207),(610,990912328638873675),(622,123314123386407213708361757),(624,2028478672963555933725056765018140),(625,2515266406971510306941989988876316),(626,856730678146176996341057290266),(627,131951597060129),(630,1139536064883155144),(642,1135030266232520860),(643,16309248216),(646,563013731606028348),(647,12987052816778924777545),(648,53330340937759),(649,93700606493217123155779634),(650,13651540937845836177511),(651,8634116679520659046607),(654,13318999609771288756258),(655,1072111691360620170398830813226),(660,8486511180284925698087),(664,5030636817228774789258892985950374),(666,9150404802557564420126),(670,194620672491619),(671,194621209362531),(672,194621209395299),(674,15705358563),(675,16242229475),(676,16242262243),(686,9298276040561604878514),(703,1621353597059530792),(704,1621361843598065704),(705,13355924648406880313355),(708,76171292748756839762083899),(710,8043708236831950323793),(711,1080992019110232231),(712,1117020816129196200),(713,1117024664621220008),(715,62476170260686008290953803965177364546),(716,63145347823023719496319548222385512474),(724,130305953980587),(729,11585118260682304167978),(734,32947139636544433371283490),(735,1639378441399271468),(736,986391685037965469),(739,76473229087284912872612040),(740,1058458625931321514),(742,1135039063399416012),(743,76171182140358783877128334),(744,1080994218401956012),(745,1135039063399170220),(765,1094498968963334326),(774,13724918087124272185396),(775,921139219441970303187357696050),(777,1121529913046163637),(778,139104530219221),(779,1058466322915647630),(780,436900844592824345),(781,1117027414004367540),(782,1135041812513841332),(783,1135043461982617780),(788,1094504467595583690),(794,4243233078744483151910),(799,8670996659068152176843),(802,109412398888122354550677578),(806,63140865388218089759925032312006836290),(810,1139545412208287850),(815,3539038),(823,1751936541212688394),(824,13651153631026661179442),(825,1769950939722170378),(826,123705729695897),(827,1787965338231652362),(828,14315123789751604543522),(829,2312442300355490579888528234397714),(830,1823994135250616330),(831,1842008533760098314),(832,15089887040847405711394),(833,7969952822572371615880),(834,133605361270938),(835,13651113095330943262770),(836,3514655),(837,3547451),(838,16711598134),(840,128657693171867),(841,3481873),(844,133602945179801),(846,3449113),(847,3514649),(848,3547417),(849,3186971),(850,85771571437601),(851,1094498968359362743),(852,3416349),(853,3514653),(854,12214796342),(855,3383583),(858,23879015370781403396653070),(859,2213875032012842336282),(860,1058448728514674830),(861,14499591230488700059682),(862,1085496717511073962),(863,14794739135668052885538),(864,1135043461982617789),(865,3187043),(866,8043600130098720235574),(867,3186983),(870,3186987),(873,3350827),(874,750248187656471689896833310734),(875,129207784546474),(876,927828394320977935),(877,2482270),(878,11179163809515064459296),(879,3547439),(880,1769679),(881,3186995),(884,3350835),(885,3383607),(887,36572035410396463296200718),(888,113261375897646),(890,3547447),(891,8892357580805170086086),(892,9150666051479267909830),(893,423371354281492506),(894,355810211233259542),(895,1008892086827352125),(897,1062978719844098255),(898,2515266397298923009767857142906908),(899,136355885244595),(905,3547457),(906,12064621012759039246370),(907,247613398103517356855681761290),(908,14647165200672710262850),(909,3285329),(910,3318099),(911,14942313105852063088706),(912,15052993570294320398402),(913,3579064710499651502097),(915,1630361895557636173),(916,3383631),(917,12802463769505168965646),(918,3481935),(919,3514703),(920,15100919854),(921,3187027),(923,9298212923638247186507),(925,73450951463264434129682638),(926,3383643),(927,2842911),(928,492728548786953075409384194062),(929,3514715),(930,111838108835827811588194388),(931,12282380431),(933,623995230566764424703576612923),(935,3514721),(936,1441184320109936669),(938,2454431560583041301546289728946210),(941,185597831067345977258357459329743198503885692977512507),(942,132504976588878),(943,3449191),(944,11585073225236054728730),(945,1135030261869445181),(950,3383659),(951,8412728727938398822607),(952,73450766964291902237212876),(953,3481963),(956,1089973926376063130),(957,37480722140563735033741346),(958,1053945129088696474),(959,10588913034053053702170),(960,65289669010057027776749704),(961,3416435),(962,3449203),(963,1058469622188712090),(964,3039585),(965,93698170950993854387904562),(967,297140974714950986839901093940),(968,4125806661722910743014263376384913609589063714),(969,1382641371768307722),(971,3088737),(972,133605831188693),(974,133605831123122),(975,134156727894235),(977,4612231017210527318076),(978,15089999657227509891106),(980,8929264587446643253417),(981,37782510941178460310331409),(982,563013732344250460),(983,3440734),(984,3473502),(985,3506270),(986,127007553347743),(991,8966158070098249269452),(1009,102815075917981),(1042,8892344068353730928655),(1057,1769673),(1072,1094501717541298383),(1074,1080966175754780699),(1076,1040450824424702118),(1077,127008761307319),(1078,127558852665510),(1079,127558852665527),(1080,133055538471123),(1081,15100797081),(1083,16242131151),(1174,1876193),(1175,125359158403281),(1176,123616539322239865447612450),(1177,14497210569),(1178,3383599),(1179,2629919),(1180,2213857004418918203417),(1181,1085496717980573866),(1182,51681073430560),(1183,1117024664016846937),(1184,10551947470165694996502),(1185,1058459725644046478),(1186,194067560792096),(1187,157783677075488),(1188,10551974489564368805902),(1189,3449209),(1190,207261968826400),(1191,3468402267056396263453),(1192,8264979067335235330075),(1193,355801964828901393),(1194,1094503917638443206),(1195,16980508768),(1196,423355959239426062),(1197,16980377696),(1198,125358889861273),(1199,13960339601),(1200,299616551934922587820161171488),(1201,29319698112917294823981078),(1202,3383390),(1203,544999332895195192),(1204,423388948615282714),(1205,2891870),(1206,436900846807679008),(1207,3383611),(1208,133606032556210),(1209,2028448957264014187371642338213922),(1210,3481959),(1211,9298167934925336166493),(1212,2213825487468602064910),(1213,1058466873409683663),(1214,12282380345),(1215,614091710584585833374241325254),(1216,133605428519114),(1217,1026940026280878283),(1218,8412692695292820635790),(1219,11142297321521979711530),(1220,12349530287),(1221,1094478076094898346),(1222,1080983767806124125),(1223,232747236229669978938445873166),(1224,131951864815675),(1225,13208693013371295645766),(1226,10551947470165694996494),(1227,10551974509357457203214),(1228,8412701699742960402574),(1229,11142315338119512449038),(1230,123155906691105),(1231,127558852591791),(1232,12214829110),(1233,1396182408629731366),(1234,1720409),(1235,16309305557),(1236,1441220604195176496),(1237,9298276039463032791218),(1238,3948026603128125538351),(1239,16242131087),(1240,2629947),(1241,37782510797050629058805791),(1242,131955624083656),(1243,1044962122311065775),(1244,981868288160776225),(1245,28411970586423007132172302),(1246,309520072249205632218914324512),(1247,15089733922307694649371),(1248,563001634427650090),(1249,232756908816962640674497576974),(1250,3449143),(1251,29319845682366284873023505),(1252,3121473),(1253,37783396492986987569217565),(1254,2892123),(1255,232749654376493142173167067150),(1256,3416379),(1257,2580767),(1258,87421711761561),(1259,8412728729038447321295),(1260,127007553347786),(1261,1139531116141191322),(1262,3481903),(1263,1693419988130242616),(1264,125358218535071),(1265,11031603344631304355874),(1266,4464634531777025081376),(1267,2629943),(1268,1032515439619671655611281924127),(1269,1292563883072208918),(1270,2547999),(1271,3800452647788931833870),(1272,127005875388591),(1273,9335079442422691348680),(1274,3416445),(1275,1058470171944542378),(1276,1117015865104793657),(1277,113811198828698),(1278,14315123807345938333762),(1279,1135006073687965820),(1280,16309330098),(1281,436900847076114464),(1282,67705675492935473878532126),(1283,29319919527920163138961440),(1284,120409073901710),(1285,1062978718233223343),(1286,103366643630131),(1287,2213825487468333629454),(1288,1967626492089843368627883596832785),(1289,3416411),(1290,127007553347726),(1291,1085494517078286505),(1292,1044962120432017583),(1293,138548934582331),(1294,563001633689305117),(1295,15503917257),(1296,28411823012470417455759374),(1297,8633787858466026315806),(1298,11745353882),(1299,8634085096041432768608),(1300,71032804604059206840533146),(1301,66196252509633430609363084),(1302,16309330130),(1303,1135030266030686301),(1304,1135039063399211180),(1305,19949416053143706691321866),(1306,1089970077414260850),(1307,120410080493651),(1308,986391134678106271),(1309,3383667),(1310,15302516878),(1311,136351858475181),(1312,85771570913311),(1313,4612208486565724749856),(1314,70730204155700334916419614),(1315,3039543),(1316,544992735825428536),(1317,102816753819802),(1318,11745362079),(1319,247607957310063223078939590666),(1320,247607957051759260403119570954),(1321,264949393987766175309473579026),(1322,4888496507157277491996741264146464),(1323,13872496542212319518776),(1324,13872496542762679066649),(1325,9298275992726473170974),(1326,102816283836477),(1327,11812593834),(1328,11142315338119445266446),(1329,1053944579131490446),(1330,102816149790893),(1331,136349642858551),(1332,12765561280206010277919),(1333,9150639005139001606187),(1334,13651540942794041221170),(1335,133055739805907),(1336,810742502202261534),(1337,12282380463),(1338,103915594293407),(1339,990912328639144095),(1340,1085492868750647503),(1341,8634058125027915120782),(1342,299616551934922590019721297952),(1343,13208332681418425950255),(1344,1418702609883824188),(1345,13892845727),(1346,1058466322848465038),(1347,1094503917571063974),(1348,11806461172968749006865),(1349,1139543212648317098),(1350,127008895525006),(1351,1441184319573041169),(1352,96218677297201),(1353,14020088509751536091181),(1354,1058448728581857422),(1355,9297807599670978142223),(1356,127005942538415),(1357,133605831172274),(1358,133605831172277),(1359,2028404386888390116774549011972106),(1360,842269349196808334),(1361,96218677321870),(1362,3416427),(1363,102816753819818),(1364,101716571013289),(1365,1441220608355901472),(1366,10671562897),(1367,1745103),(1368,76473487157030168680571050),(1369,837765749569536142),(1370,833262149740863630),(1371,1950089428668301334),(1372,9298086821201158496334),(1373,131951059410991),(1374,131953073455153),(1375,16309223637),(1376,15101190345),(1377,114363102445735),(1378,3652689537967054798858),(1379,1080977169931051089),(1380,1026944424931451080),(1381,5111781311830805532666432163913928),(1382,1720487),(1383,125359158345932),(1384,114363102478503),(1385,1666447868322136114),(1386,1769639),(1387,1720521),(1388,133605831155925),(1389,1080963428250878096),(1390,15101239494),(1391,125359426838732),(1392,1720527),(1393,123155504037921),(1394,136351858401432),(1395,96218006151313),(1396,121510531686557),(1397,1085491219147604166),(1398,37783396411922744837668895),(1399,11437526324480443850790),(1400,29319919527921812339163167),(1401,1042418959786412277014991396902),(1402,133603213631654),(1403,1058470170803519662),(1404,1094477526070542490),(1405,1135026963334570077),(1406,31133308198777168998031391),(1407,1139539913039519898),(1408,125358017396889),(1409,544987235649716256),(1410,9150287705671201398812),(1411,1058466322915647686),(1412,6715263390866586460175),(1413,8154384215269987958920),(1414,309513421755047010233657466894),(1415,4612231017210527285304),(1416,436900847076180000),(1417,74960116142587303669530654),(1418,481935743771099215),(1419,563003285842837578),(1420,8634067138824709456076),(1421,232749654376493142173167042574),(1422,1441220603993653277),(1423,8458366497383650343857979038072858),(1424,986391685037965471),(1425,86441664356061815668711446),(1426,8412665670396320243912),(1427,936845490254913676),(1428,15503868111),(1429,12765709902292852490266),(1430,12802477288001505001504),(1431,29319845736440270149648410),(1432,1139539913509396685),(1433,1139539913509298381),(1434,87421443252366),(1435,1117024664621359281),(1436,1099011914909311159),(1437,986376289995956366),(1438,29319698112943136233275424),(1439,1085494518957400233),(1440,12987052816778052313120),(1441,106389936675054052161355801),(1442,3468397745861227175958),(1444,3407966),(1445,4612122919274195189789),(1446,12282306713),(1447,563003285842886688),(1448,828750302635262097),(1449,15571149026),(1450,1139544311555645621),(1451,423370803921633306),(1452,4612122919274195386397),(1453,423369154989801494),(1454,436900847076179993),(1455,13960339658),(1456,1810645),(1457,13356171447),(1458,10738720913),(1459,14497013938),(1460,100617193595046),(1461,1008919576832491553),(1462,127008761307302),(1463,423371354281426970),(1464,1053965465220816927),(1465,104575551798932480008347677),(1466,94904624852840169098043423),(1467,7969930276536218427532),(1468,12765561280205473407007),(1469,1058466873409683661),(1470,10551893412126692425745),(1471,9298276039463033012434),(1472,132505044361418),(1473,132506923425997),(1474,127558852616358),(1475,226503153811488),(1476,8375664079363223412878),(1477,463901001343385614),(1478,2454453842596057850413397265711122),(1479,777500098112323837167787278395),(1480,15101239506),(1481,12281389107),(1482,8707921672962785788108),(1483,120960976576539),(1484,14315123789751940145186),(1485,68723436552224),(1486,1892562),(1487,423355959239458838),(1488,102816686727349),(1489,238048294404128),(1490,51681073496096),(1491,102816082550941),(1492,114852565067372739238002739),(1493,1008919575892967457),(1494,2069053383902744706180982057000994),(1495,9298240006267967471818),(1496,12349530163),(1497,32947139672586426409041964),(1498,3579091738697572548634),(1499,259998239548003133278107533346),(1500,123705729687694),(1501,120410079993883),(1502,120960976511003),(1503,76171182131347190535807180),(1504,623992510003987340192511655962),(1505,544757697290793403921059741836),(1506,1720463),(1507,901329760961706433388141428779),(1508,34458075586179676921987090),(1509,113652309244507546731610184),(1510,1769543),(1511,1139536064882999453),(1512,1666456664415027250),(1514,9298140877039728304144),(1515,1441205211099496473),(1516,16309346523),(1517,14497136723),(1518,14496194631),(1519,1121529362753642697),(1521,1801502528748806162),(1522,132506655146185),(1523,1378133375638200343),(1524,131951999328289),(1525,15503999159),(1526,100948885029553636389298190),(1527,1892568),(1528,87971601793169),(1529,1085496717980950733),(1530,62871706699349633019265160),(1531,120960977158219),(1532,837756952133451792),(1533,9150566928848098377817),(1534,1026942225773822109),(1535,2150183021712667094620374800023562),(1536,87421711761553),(1537,133053390708902),(1538,133056410632375),(1539,1053965467771551777),(1540,1085496717980852429),(1541,136904500256972),(1542,8670987640872774353070),(1543,1441220604195176480),(1544,1049465721267355831),(1545,1441220604195110944),(1546,8929070911221921120426),(1547,522480785271013458),(1548,15101116569),(1550,8966176069101918019757),(1551,68916298818366239090573448),(1552,130306826453197),(1553,1878064824006098994),(1554,1094478076094898330),(1555,53199119357155448965939336),(1556,133603213639863),(1557,15369625702),(1558,1058466323519676623),(1559,108203104088588605979025455),(1560,423364756406353958),(1561,133603213631631),(1562,8966135536155247419546),(1563,8412701696994047139994),(1564,13651153627726985224245),(1565,76473708738656327737770163),(1566,15503843417),(1567,129207314809039),(1568,6715177846116119674934),(1569,14020088512500852293692),(1570,136355080093864),(1571,8265136760399987286172),(1572,13208413748962376736809),(1573,282280554205729115229634494482),(1574,13892837530),(1575,1026942225639629000),(1576,517249969341432039186687935647780430217282),(1577,981871586695659553),(1578,1058460275534569670),(1579,2312442310330309327462718746386459),(1580,163425616602537183590800834570),(1581,1630397080533745738),(1583,4612122919274195320861),(1584,136351656902713),(1585,11437499272096421175334),(1586,15100985398),(1587,16980033590),(1588,14942272563556993196059),(1589,1026944424931295389),(1590,1441184319908610073),(1591,14905419600110645796898),(1592,102816485294234),(1593,13651153631026661310546),(1594,1139531114798727325),(1595,96768768655505),(1596,132503365746742),(1597,14020088512500852293691),(1598,1085463728873414798),(1599,1058449279075868826),(1600,1094503917571219669),(1601,1085463729074946190),(1602,282280555164959807612756787240),(1603,12214255646),(1604,1013397337870123150),(1605,936862535235526815),(1606,1121529913046352057),(1607,240188780772735502628699062304),(1608,8670987648019868377263),(1609,9150404814659709632569),(1610,1769615),(1611,14496825503),(1612,1040428282691272873),(1613,6369300612288459218998474782474287),(1614,136902486712486),(1615,16979836958),(1616,1908937),(1617,114363102478481),(1618,9335079442422691332250),(1619,29319845682389375690997777),(1620,37783396502000237560561704),(1621,12322906976431257542726),(1622,13651113095330338922551),(1623,1950085030084952078),(1624,1089973925369340059),(1625,6899906538517589876878),(1626,100953275877068982710779918),(1627,1053962723422486682),(1628,85772107784223),(1629,13355966618),(1630,9298248997517256466510),(1631,9298248963432396005392),(1632,8486321992267675230262),(1633,127007485984943),(1634,127008761053359),(1635,96768768680081),(1636,96218677321873),(1637,1026944424327389329),(1638,1085496717980590253),(1639,8892141388778314014750),(1640,7969898751338826858641),(1641,481935193277063182),(1642,96768768688143),(1643,53332488683545),(1644,12765628834750780792858),(1645,1085492868750647441),(1646,990912328639144093),(1647,1117024664621359272),(1648,13355929156955920621615),(1649,9298140884736309698590),(1650,1085496716705767622),(1651,1094503917571219657),(1652,1026944424931451097),(1653,132501755133982),(1654,1053925882802741281),(1655,7600878300365559554063),(1656,74961665934843113161072789),(1657,28723388447),(1658,11326751249810657181730),(1659,423370803787333661),(1660,1080994218401956011),(1661,9298276039463032750258),(1662,133053390708911),(1663,68917073743777711762178193),(1664,120406858768467),(1665,13208386729564038815782),(1666,8670996655768945770638),(1667,2535548817784198423396314847182882),(1668,9298086833846011830353),(1669,7600761199081552486428),(1670,1058471821144867020),(1671,8707921672960638042284),(1672,9298240006267967250602),(1673,1116991675178483832),(1674,13355924648408021327914),(1675,76171477315281164759933111),(1676,1026944424931434653),(1677,837756948375355425),(1678,76171477310752275358351477),(1679,124806650757288),(1680,8412557571359201657000),(1681,1135040163111444597),(1682,9150404784419448447030),(1683,8412728727938801459403),(1684,129205167063215),(1685,990912328102273181),(1686,101167352111273),(1687,68915671624569631903293594),(1688,1026923531727200428),(1689,15571148966),(1690,128658431565990),(1691,12349530255),(1692,120410617364555),(1693,8523422685585540047020),(1695,111833718681875605451677746),(1696,11437499272096421175318),(1697,8375664084311025746090),(1698,1121521114201645228),(1699,1139513522210095258),(1701,409871001766641678),(1702,1135030266232520905),(1703,8486430115490425069607),(1704,981870484633411611),(1705,8265123242997524987979),(1706,67706708771828323725033504),(1707,711654509138894875),(1708,69518842685763405895426071),(1709,1008905284121591904),(1710,1035926881885814886),(1711,9150620988537844391975),(1712,133605965389978),(1713,133606300934345),(1714,133606300934298),(1715,411077715929231053555777641852316439298066),(1716,16309248089),(1717,9298253512116429856951),(1718,1094503916765667503),(1719,3579091739247462580241),(1720,1441184869798633497),(1721,8265069139324829949967),(1722,41875225666782005104206695762565955729),(1723,747786514375139103323181146126),(1724,1080965627274182828),(1725,1099011913835569335),(1726,232760536037143348928926007322),(1727,1008926173902356513),(1728,96768768680078),(1729,1950125162796302374),(1730,122408351372412926619615298),(1731,1441218407722090521),(1732,2535600817311252396802238707204114),(1733,1630397080600928330),(1734,170161290163813531935665755039884986646562),(1735,747805852612901954708832616486),(1736,123315045737123898500644930),(1737,15503655095),(1738,34458075586179676921987099),(1739,788217906391629969),(1740,1914089222441812010),(1741,13893189713),(1742,1053956124741918895),(1743,101167352119471),(1744,113811735838895),(1745,623995230714383416589069009102),(1746,14351864159359312584731),(1747,10884029392041627942946),(1748,108816532174561988472799270),(1749,170157800717126471842226497721177003540511),(1750,2028404386283927211470834052096027),(1751,117570471175457090184601610),(1752,950318351422021711),(1753,213862125977699),(1754,226503422312496),(1755,549957784193497929607120731413282958934050),(1756,122406174417886809864421391),(1757,129206173704365),(1758,11585037196439035723823),(1759,123323642009937538569273382),(1760,59485386955573298366970991795922845730),(1761,86441553765684210439553055),(1762,2028404384168196360188290884845583),(1763,9298248970029465772060),(1764,1116992773615460380),(1765,34456821090472030252523530),(1766,9298276025712023183453),(1767,113643639274780257918885944),(1768,2028466285401511664810180064043035),(1769,284361177655804617240852458975203653532041354454360098),(1770,247607957051781782249547120650),(1771,113811266068646),(1772,51680335159311),(1773,1441218403963764753),(1774,1441182120080048145),(1775,14020088509750865256508),(1776,927827293534535741),(1777,117269494108169190139822114),(1778,14955417426364607916704153666395979791),(1779,1058458625931436205),(1780,1121523314097201318),(1781,3468343687822224572433),(1782,20771621605571397517375996985308839968),(1783,58491143595840572172175143682689450016),(1784,86441664446142054620454934),(1785,1085492866602901649),(1786,15369650290),(1787,96723215973965194959642656),(1788,138554572505149),(1789,2028448957264014187371642673815586),(1790,1053962165746786371),(1791,11419330881028531043218062411377556080211228114976),(1792,623984044792762604866423717920),(1793,121507780223133),(1794,37782400260703023943385119),(1795,206716307021912),(1796,12282282041),(1797,96725208226775977787916302),(1798,1135043461982617653),(1799,11807051246232075173920),(1800,8707655931444491026493),(1801,6863008500583537827867),(1802,66498483964537087903039633),(1803,6789217058629136621704),(1804,9335147005211651268781),(1805,4243174508307478405146),(1806,128658095661223),(1807,1117005969499996217),(1808,1135043453861175351),(1809,65289853400915678606860424),(1810,539769061058762446553242501160),(1811,72538648572195291275821096),(1812,7674638256168252833807),(1813,9150639005135377129515),(1814,1080992565912002603),(1815,708177872841491411418101317646),(1816,7600896314764337471503),(1817,131951596675105),(1818,86871619936289),(1819,131953476337832),(1820,9150512885652569923662),(1821,9150422813660022513722),(1822,7140022261010161706769271583637536),(1823,9298275989428407902297),(1824,9298275991627162722397),(1825,9298086840441269624910),(1826,7140032164530180630235459468591136),(1827,1135039057962475613),(1828,9298140900131283918875),(1829,871584749912845576394383261728),(1830,9298276039463033053394),(1831,623987671570099849361830961167),(1832,1117024664487215311),(1833,15302516903),(1834,15302516881),(1835,9150593986187239162008),(1836,76171477310785255472037944),(1837,9298212957725321977899),(1838,3468199575932750782475),(1839,133054263148727),(1840,96217939026073),(1841,15503917263),(1842,1117015867118993560),(1843,8523422702080093708430),(1844,5111781311830436386093232746324141),(1845,8670987648569691291822),(1846,916151800327122249300331782194),(1847,810742502202245148),(1848,76169927396920719559073873),(1849,8855328947281171587153),(1850,101167351988383),(1851,16309248143),(1852,9150512881256066572303),(1853,5111781311527983705351631355494460),(1854,9298212923639857995875),(1855,9150593952648576835612),(1856,1094503917369958619),(1857,11584825526706189361181),(1858,11585118260681968443421),(1859,15975362285431414972430),(1860,729171),(1861,9150566911255912357917),(1862,8412557569709665771688),(1863,837753100084658209),(1864,614091710621456779331247661210),(1865,96217938993297),(1866,103910358843423),(1867,1080952431926452248),(1868,86871888371745),(1870,1139531116342124698),(1871,1035914782559707169),(1872,3579091739248267886618),(1873,203417369329699),(1874,133057081213042),(1876,856725236946700783730016108570),(1877,7018337715373481954044633355108378),(1878,109412029908202684592807978),(1879,1080992559536922699),(1880,125904685375521),(1881,1085481322938507406),(1882,136355616096376),(1884,15100797073),(1885,8855491119203585998939),(1886,981903478506119324),(1887,851280947035127974),(1888,9298276039463032807607),(1889,5111781311830805528163931712503899),(1890,11806479223651947511833),(1891,136901480038553),(1892,1135043461848539314),(1893,11437526317883373985814),(1894,68915671633582329186009230),(1895,8855491113698040963151),(1896,76171292766772887673225275),(1897,710651029405472784137509625887),(1899,8855121755856568025176),(1900,1080987066072531032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235405c8c531621 0x1324254875b01b6 0x3534282848105d6 0x119c28083d707c6) (w 0xac3a58ed10b12 0x12042648ed881b7 0x3b4406d86670946 0x3f409640db8b12)) (q (w 0x4ec41d43a5825e 0x1d2e0158b110ff2 0x1d6e46a8dc31061 0x247c2a28db116fd) (w 0x4a40628bc0968f 0x2de25e0c02b02a6 0x2cb60158141165a 0xeac5968bc11081))) (q (q (w 0x239447a88d3123e 0x50405c8840965b 0x13242548b2d1622 0x23d4282848105d6) (w 0xf8c4868d4d189e 0x36c2c484670a02 0x1ffa05cc02b1da2 0x120426484a316ba)) (q (w 0x3b442c488f50172 0x1f1a05cc02b01b6 0x2c0206dc82d027a 0x199405c458986ee) (w 0x24745a187f6921b 0x1ecc58a874f11da 0x15545a94b2d8056 0x13245964b438aa6)))) (q (q (q (w 0x1fb45fd8b5c96f3 0x23b25e0c02b11aa 0x2f045bc8b1519da 0x198c05c4b798992) (w 0x204409a883097a7 0x92c1184be19d32 0x2141638b8c9837 0x3dc5b98343050e)) (q (w 0x1aa4509871303da 0x197c37d8b6f127a 0x204406783151692 0x132448688e711e6) (w 0x256a042c02b0bc2 0x21405c80f789f6 0xf8c30a8502810b 0x2352143c73b0a86))) (q (q (w 0x2e404286a98cca 0x2436331881a810b 0x10dc5a48a1316e6 0x256e01584c908f2) (w 0x237a5c6c359188d 0x2e44ad8c478cc6 0xac578495b95d2 0x19e2578c6631076)) (q (w 0x2bc46234c5d859e 0x2144ad80b90992 0xac4a78810810b 0x132423c84370cca) (w 0x1aa405c80f70172 0x2dcc40d40f78172 0x1aa601587b30e86 0x10dc3548149101d))))) (q (q (q (q (w 0x214264866308f2 0x3ac2354c0f70172 0x1aa44218bcf15d2 0x198405c808501ee) (w 0x335c3f540858172 0x28b46d888fc81ef 0x52440d46a9918e 0x23bc4a7c02b1622)) (q (w 0x14ac5e984810992 0x2f4c477495b810a 0x28b605c895b09f6 0x1aa4588895d1c65) (w 0x3b5a578c02b0902 0x25725b9c02b0902 0x13245168b731202 0x256c27f8bd3010a))) (q (q (w 0x31841a340858172 0x2ce413a855c8173 0x256e33585048abb 0x28b60158c611749) (w 0x2dce3ef81431001 0x2e9609680550805 0x20625b9ccb916e5 0x12c4066880d162a)) (q (w 0xac5228b491426 0x311e6f088d297a7 0x2fba516cdf91459 0x28b265cc5050a56) (w 0x229465c85451d82 0x2dca65cc08512b6 0x14142968cb9174a 0x33b629685049973)))) (q (q (q (w 0x127423c843717a5 0x13242828cb910e6 0x206c09a883a90e7 0x2e462308b9097a7) (w 0x48265cc0ef0251 0x8d43e18d3d9c52 0x197c49e89530846 0x225c65c8829019a)) (q (w 0x32e60158809064e 0x4d40a28bf91051 0xf741f28cb9090e 0x21440488ab0a12) (w 0x121e2828b9119da 0x4b25fccad515e9 0x325c24e8a2d1866 0x1b6c1104a2d8a0a))) (q (q (w 0x32540de86d91576 0x19ac2d88de7038e 0x33b439883e507ba 0xf8c1eb84871416) (w 0x21cc2828b910a12 0x28b429585098056 0x33b428284870cd6 0x325c24e8ba4890f)) (q (w 0x2dcc24e85088e63 0x141467684870e62 0x121c4ad88de890f 0x142633588de890f) (w 0x1f02398c0511715 0x121a439c7d1031a 0x329a243c5050cd2 0xec43e1889b0756)))))) (q (q (q (q (q (w 0x141601588971146 0x353423386670951 0x19ac0a98bef12b7 0x1eac44d4a2d890e) (w 0x2e4644b88290f86 0x28425d2c2731d19 0x285c0c14a118822 0xc240ee827306fe)) (q (w 0x38e407b4c978616 0xac5024cb99186 0x21464b8b90940b 0xd8407e81070262) (w 0x119c280895b02be 0x28b45f784870cd6 0x325e58888d49723 0x120409884c91722))) (q (q (w 0x2e460158bef0cd6 0x1f2a36dc02b0db5 0x71c110823b169e 0x132428286db0616) (w 0x325c01583b10902 0x57c5c883b10db2 0x13245f7848112b6 0x3f40838131010a)) (q (w 0xac51684870cd6 0x9cc50b89fe8a0b 0xc2c184837f03ba 0x1ffc05286fc8db7) (w 0x21e465387db02be 0x30941d588930db6 0x22ac48f884111ea 0x28b428288d311ca)))) (q (q (q (w 0x4c408380fd0cd6 0x141624380850992 0x12b466c802101b9 0x1d24394873d07f2) (w 0xac1d584110a4a 0x37457387c281bb 0x225442380f3022e 0x21e60158a108db7)) (q (w 0x10345e480d319b1 0x2c5424184890e86 0xac5a78cf31406 0x256c33388a892b7) (w 0x178426486db1052 0x19ac44d88ab113a 0x3a4c3e146db9146 0x3a3c0a081511052))) (q (q (w 0x141444b889b0db6 0x1b6e04284870cd6 0x1ec421b872d1969 0x1f2c1d58047162a) (w 0xac46188ed1062 0x122420989729423 0xc84192823f0906 0x2bb45818b4f1406)) (q (w 0x2344416887f0f8e 0xac46288ad1096 0x208c06e87ba945b 0x256a06ec8391056) (w 0x1eac3e987d90f9a 0x336206eca2d01ba 0x8fc509860b1ba2 0x2d242408967047a))))) (q (q (q (q (w 0x220c4fc8a111606 0x230c47688310f96 0x23cc47388b1109e 0xc2206ec02b01ba) (w 0x3723d5c30b174a 0x1f8c07985e10992 0x121c33585050db6 0x9d4539495b810a)) (q (w 0x256c70088f49423 0x1b6c33584c91422 0x1eaa4adc6670056 0x3141878a11998e) (w 0x284c3848cd90686 0x23b44fc8b4912ca 0x28b601588e91186 0x3aac573c4831b29))) (q (q (w 0x2e4641f8833148a 0xac06281031a79 0xc3c5768dec974b 0x1a245c88ba51422) (w 0x102c206840f1426 0x2d243d986a91bfa 0x28b42f08b4f1406 0x31da508c02b0992)) (q (w 0x120c62b4ba58346 0x210449584e5162a 0x103c509890b123e 0x280c5a48a11081a) (w 0x132451685e11622 0x92c5d244e58056 0x26724adc95b1423 0x1b6c3f1895b1422)))) (q (q (q (w 0x1b6e243866b0a0a 0x23542648d6f0f91 0x314c508802b1182 0x1b6c44c88d50fc6) (w 0x141424380850cd6 0xac06e8e008db7 0x2c447448b1481bb 0xac44d88971146)) (q (w 0xac3bf812092b7 0x19ac264895a8eff 0xa246ea495b810a 0x27d4384808f01ae) (w 0x2d244b28b150efe 0x20c444180511606 0x213c46188ed11e6 0x284601588e71162))) (q (q (w 0xea45cc80d30881 0x120c24483211d42 0x21fc58885111606 0x2344465882d1c3e) (w 0x178446288ad1096 0xea601583b11422 0x2c445a48a131721 0xac502840d081e)) (q (w 0x2c545ee83fc8883 0x2f22502c02b0756 0x24746ff8a2d8906 0x34c502885511f6) (w 0x103439686890242 0x1ecc6fe8481070e 0x17845888a030f62 0x1d02502c02b00a2))))))) (q (q (q (q (q (q (w 0xac23c847d086e 0xea450284408e83 0x1f8c1d88a110bc2 0x1b6c4ad866b0a0a) (w 0x110601584c9090e 0x2f223a0c4810e81 0x11340458489081a 0x2c545888a030dfa)) (q (w 0x247c42088f51256 0x1324220890b11a6 0x1f8c1d8866b0bc2 0x1b6c243850512b6) (w 0x69457a44418056 0x199c4ad84411423 0x1c241448e248883 0x120c244840d13ea))) (q (q (w 0x2d244b28239046e 0x22045818b111406 0x2264508802b11c6 0x19ac46a866710ce) (w 0x132422088c111ca 0x20a2220c6db010a 0x256e44d81411a36 0x17e46e584671c19)) (q (w 0x2d6c1b3825708ea 0x14408c80d707fa 0x10dc66c87e31062 0x1ec458a8a130e5a) (w 0x220c4fc83ab1692 0x132445888c311da 0xec4335895b0bc2 0x1f8c5b541198056)))) (q (q (q (w 0x121c28287e288eb 0x259c1e18d889723 0x23c23c848112ba 0x1d2421b8cd90a1e) (w 0x2d244b28b151426 0x20fc4198827058e 0x38d40a088411072 0x2d0c08c8b910056)) (q (w 0x256c23a85e10992 0x1b6c22080850cd6 0x256c50884870a0a 0x466042866b0882) (w 0x226446a87e318a5 0x110433586670232 0x46624380850a0a 0x110644b8b151145))) (q (q (w 0x9246c044758992 0x1f8c08387ab00c2 0x37cc663450581c6 0xc243d580dd04e6) (w 0x2bb4062830f1d22 0x234c468882d1d42 0xac07985e11186 0x2e4658a88ec8db7)) (q (w 0x2cb40af824b09c9 0x2e4407985e101ba 0xd8423a85050db6 0x21433584870a02) (w 0x15143cc8b7f086e 0x11d476084c90232 0x1e640428b7f086e 0x2dc206ec1190a8a))))) (q (q (q (q (w 0x11d65b58a45162a 0xd8406e895b0a0a 0x214264866b0a02 0x1e645bf8437090e) (w 0x32e206ec1190a8a 0x139607189d5165a 0x2d1a1d4c3a911a5 0x29141d48b91140a)) (q (w 0xec42a28b7f086e 0x2dfc21b84e50056 0x32e21d4c5450aba 0x10dc26489d516f2) (w 0x12c406283a908ea 0x11043358b491426 0x13245bf843701ba 0x15143cc8487010a))) (q (q (w 0x20c206ec02b0232 0xac475888315fa 0x37633380dc8753 0x57c125805700f5) (w 0x314c50184110f92 0x23545e083dd07ca 0x1324282866b0a02 0x33d2220c02b11b2)) (q (w 0x1944136857d03f6 0x17f413e862d0f5a 0x95c04485f719f6 0x1e544e289a3055e) (w 0x1ebc163818d13ea 0x15744408b4912ca 0x1324471844110ce 0x213446b87990bc2)))) (q (q (q (w 0xac46d889911ca 0x12141448dfa8883 0x26e430c8b5d0916 0x213446b88af0fda) (w 0x38c4ea44758056 0x48405380e089cb 0x314c0288e5d0dfa 0x1a2423a84e5105e)) (q (w 0x25943d989f50e12 0x22bc079818d1692 0x11d60158899109a 0x37446086670881) (w 0x121c04281190a8a 0x14ac75d87be81bb 0x37433684f909ee 0xa7c68f4119890e))) (q (q (w 0x4040ee863b0b16 0xc24183837f133e 0x34d2080c5ef0be6 0xcbc0c181a30b16) (w 0x11e42a981010656 0xdfc4cf4101914a 0x40608086390883 0x15da282c1971bd1)) (q (w 0x404295c37f0346 0x121c08c80dd010a 0xac75783fc8203 0x23bc71a85228aef) (w 0x38c258873d0e92 0x128c184802b018a 0x10dc2f98bef0902 0x46433488a5173a)))))) (q (q (q (q (q (w 0x132404280dd090e 0x1efe66c89188db7 0x162c1bf819d0ae9 0x1b6c195832f1a3e) (w 0x46406e8085114a 0x27343df46db890e 0x38c4778e350a46 0xac24088cd018a)) (q (w 0x23bc36e82208f7f 0x2aec09781c70082 0xac09881550616 0x1b743a588ee8dbb) (w 0x13241d887bf0216 0x120430983e50cd2 0x15ca085c02b0946 0xdfc0c1858b033a))) (q (q (w 0x184c5f7810b065e 0x1e642808361114a 0x46433481010db6 0x237c06e8487010a) (w 0x4fc43c410181ba 0x3740808ec28217 0x466071812e8203 0x40606e810111bd)) (q (w 0x120476c419d8cd2 0x3b3c23c458b8946 0x4040ce88cd0b16 0x37446f84c901ba) (w 0x15040d4856481bb 0x189c36187a5068e 0x1d5432689fd0e42 0x2aac20683250906)))) (q (q (q (w 0x280c5a08aed1622 0x27d43a787090ebe 0x1ecc4b287af0282 0x228470188291692) (w 0x13243358da31136 0x3742ca84870bc2 0x225444e8897108e 0xac04288ab1152)) (q (w 0x2292080c085114a 0x162e042819d8cd6 0x1542408d1b1c89 0xe9601583a515d2) (w 0x10342418c571bfd 0x5045018b111d42 0x227442383a51052 0x1ecc3a7850f112a))) (q (q (w 0x225c26483b11156 0x121c2f0802b1152 0x21406e889b0b2a 0x297a080c1010b16) (w 0x17cc64843a5846a 0x162e0f1830708f2 0x83c18685f308f1 0x343456f858b020a)) (q (w 0x78c24384f90cd6 0xf5c505458b81ba 0x2d84280461387c6 0x3742c586130db7) (w 0x346450f458b8202 0x1b762a18b431596 0x71c1868105060d 0x6340288257044a))))) (q (q (q (q (w 0x2444446883b0972 0x27141d88101119a 0x1b743d889dd0f5e 0x121c06e858b0cd6) (w 0x1f8c33589230056 0x41624381010a5a 0x31aa25cc2c715e5 0x3b24296cd191086)) (q (w 0x404243810504ea 0x8d403d899c820b 0x318236ec3410686 0x347c36e82bf002e) (w 0x464187832b020e 0x12c40628c950612 0x132423c84370be6 0x25943848b491426))) (q (q (w 0x3a7c1d440178056 0x30c45818d4f031a 0x29242bc85df046a 0x220a1d4c02b058e) (w 0x2c42258c8931882 0xea4479883f0282 0x120425484e50962 0xac5b084c9002e)) (q (w 0x1bbc12b86d4802f 0x71c00b43a9844a 0xf5c6f385b10b5a 0x14041ee83e307ca) (w 0x3534080848716c2 0x4146d1858b0762 0x20da00bc02b01ba 0x19b2258c18d1ab2)))) (q (q (q (w 0x347a00bc105002e 0x2bd425481990d32 0x15741eb8de717f2 0x3746a68b610a02) (w 0x11842368d7a8abb 0x4142ae801688db 0x40633480178202 0x5c04286671149)) (q (w 0xc2c0838128820b 0x634446410781c6 0x104112858b9222 0xec408381c70232) (w 0x41e015865f0dbe 0x244444687311075 0xec446681070dab 0x199c2d8802b038e))) (q (q (w 0x5c24381050c26 0x2d8428083d707c6 0x41e08080dd1b46 0x4146f38d451851) (w 0x14041f183d70b5a 0x374080801716c2 0x4062848017820e 0x139408c84a91929)) (q (w 0x1441d4410596c2 0x634082882f18a6 0x184c2d88867038e 0x2d8428083e307ae) (w 0x35346d188d511b6 0x37424382c70202 0x220404288991182 0x19a4015801711c6)))))))) (q (q (q (q (q (q (q (w 0x41633388de8203 0xf0c309847510cd 0x236c36d88990992 0x121c0808da311aa) (w 0x21447288c101ba 0x14b206ec0171102 0x4142ae410191b2 0x226406e84870202)) (q (w 0x199400bc017010a 0x40633188a481bb 0xca2042c085002e 0x1aa446c41058516) (w 0xac4f58df0820f 0x2c5421b8ace8753 0x198c00b43d78992 0x23bc4d2894e87c7))) (q (q (w 0x132448c8b15086e 0xf8c06e88cd11be 0x224241871687c7 0xabc2bd8523009e) (w 0x12e43a782231346 0x1c3438889350dd6 0xb1c0c683470e12 0x199414344758056)) (q (w 0x5143dd4287802e 0x325458544879002 0x253a280c47d000e 0x8d455d85010902) (w 0x22e448888ef08ea 0x132449188ff10ae 0x11d644688cd0786 0x23ba1d2c3a5068d)))) (q (q (q (w 0x11d4280c81b0292 0x140c30983b10cc6 0x5c14380dd16c2 0xa1e015808507c6) (w 0x246458a8af117b5 0xf5c47643e391be 0x162465c43d791aa 0xf5c4b58e4a88eb)) (q (w 0x1fe2284c02b0992 0x6341d480a50b12 0x223416389111076 0x50441343a99246) (w 0xf8c466452d9106 0x41c5e7837511de 0x1cec27d84ff0992 0xa1c00b86630cb6))) (q (q (w 0x11d42c4850887c7 0x13ec0838663179e 0x1324143801709fe 0xc242f98bc488eb) (w 0x23341d480e30232 0xeec5e78a0b0762 0xf8c23a8d0d172a 0xa1c042833309fe)) (q (w 0xac00b865b0cc6 0x10dc0a08a448233 0x151408385f507ae 0x38d2083cb6b0992) (w 0x34345e788ef0b12 0x4c43f183e3020e 0x13fc33186570232 0x5c14384fb010a))))) (q (q (q (q (w 0x196c1dd8a0a820f 0xac4b4411989fe 0x5c3308106850f 0xac510882c820f) (w 0xeac39584ac8753 0x28442a243d78056 0x5c04286571672 0x12a45fc43e3820e)) (q (w 0xadc16e818288eb 0x140c1b084750d32 0x11b413a80dd171a 0x2141f180171c32) (w 0x263c41d40dd820e 0x1d44ce86d91576 0x2bd46bc80050012 0x40c61481c70de2))) (q (q (w 0x262c06280e301fa 0x13ec1998119184a 0x21470c866301ba 0xac00b810707c6) (w 0x121a00bc0170cc2 0x32f446840859482 0x3f60158a7c81bb 0xaf415f82570d6d)) (q (w 0x47a081c1a11532 0xac09141078056 0x47e01585268233 0x482091c02b0a45) (w 0xac25941218056 0x11b601584ae87c7 0x149223ac02b0959 0xac29044878056)))) (q (q (q (w 0x12be01584b4895b 0xfea1fcc02b07f1 0xac1fb43fb8056 0xff601583fc87ef) (w 0x2562259c02b1375 0xac51044b58056 0x13fe0158a1c89f7 0x2c42281c02b1635)) (q (w 0xac50345098056 0x148e0158b0c8a43 0x2c8a292c02b161d 0xac5ad45278056) (w 0x17d601589648abb 0x197a309c02b12cd 0xac3d746578056 0x197e0158b488cb7))) (q (q (w 0x1ec2354c02b0f65 0xac5ab46b78056 0x1b760158b9e8db7 0x25b21d8c02b0761) (w 0xac3c546ef8056 0x1cae01589c08de3 0x18d2398c02b18bd 0xac60b46358056)) (q (w 0x1d2e01589608e77 0x33da30cc02b0c31 0xac501478b8056 0x4ce01581328f5f) (w 0x1eb23d8c02b1385 0xac3d147ad8056 0x1bee01586fa8f47 0x2c0a3d9c02b1af9)))))) (q (q (q (q (q (w 0xac2cc47bf8056 0x219e01589ac8b33 0x2c7a43cc02b1279 0xac6d5493d8056) (w 0x25660158c30929f 0x2d624adc02b13dd 0xac6ec49618056 0x259e0158bb492cb)) (q (w 0x37aa4b4c02b16dd 0xac71e496b8056 0x26b60158e4a92db 0x273a4dcc02b1c09) (w 0xac70d49bb8056 0x263e015898e9383 0x39ea4e1c02b1cb1 0xac5f649cd8056))) (q (q (w 0x27ae0158dee939f 0x2d2a4f7c02b1491 0xac1734a038056 0x26f601589bc85cf) (w 0x37c2502c02b1689 0xac6474a078056 0x282e3a186a88057 0x4623d9c0cf0f65)) (q (w 0xecc4ec4a1d808e 0x29065e683fa9443 0x1c82524c6671241 0x1ec2242c4850916) (w 0x303a245c3ab03a2 0x24823d8c995126e 0x24dc0904a7d8cd6 0xfea49bc0cb151e)))) (q (q (q (w 0x13342434a8f80a2 0xa4c30e4acb881a 0x190433082b708f2 0x187606581208527) (w 0x34ba574c0a10cfd 0x1d2408f4af181ce 0x23c38b4af38d5e 0x20438b4afd889e)) (q (w 0x6ac54f408188b6 0x88c1108087004e 0x108c36f81190242 0x9c33f41ab850a) (w 0x281c0908221010e 0xa1602886af126a 0x66c2c382dd0035 0x116e0718c008037))) (q (q (w 0x1c4c1a381ab0689 0x1c4c36f8e0a8357 0xe542c782ba8b0f 0x128c170847d0526) (w 0x163e3a9811e872b 0x1fec0a88aad0fad 0x1c5e0a0883d029e 0x195a49ac401119d)) (q (w 0x29f44784a078846 0x27d432f47178e2e 0x434059807e953f 0x17d46da40b3806e) (w 0x2c0e3898656821b 0x2482586c1d10db5 0xe4c5834b0f8cc6 0x6a43d24b118732))))) (q (q (q (q (w 0x1f8a58dc3470686 0x133c23a47e382ae 0x2c8e6148cb0963f 0xaea53dca7b0811) (w 0x14ec48e4b239646 0x1cfe39f84ae965b 0x22925a2caa71829 0x1dd42df4b4784c6)) (q (w 0x7ec0f982f89693 0xe8c06286b483f7 0x26525a5c4bf194a 0x2e1a5abc0d90e7e) (w 0x1140904b598bea 0x22844ad887a96b7 0x1d444084b5d9aee 0x52c1734b6f9136))) (q (q (w 0x2de61228a6496e3 0x24e25c3c7850cb5 0x78c1d249398272 0x2e461998306971b) (w 0x195a5cacc230cbd 0xee42634b9f9746 0x13e627c8e14898f 0x42a5d1c4cf0245)) (q (w 0x251c090410b8756 0xdc215807e928f 0x5e40be82528857 0x2ed60288120974b) (w 0x19ea5e0c7730d6d 0xa0433d4bc98112 0x2f360f18a8a8cf7 0x36a25dbc1b1176d)))) (q (q (q (w 0x1cbc3544bdb8546 0x2fb626787ae97bb 0x29425fcca9f0ca5 0x48417c8023039a) (w 0x197c4e886a90d12 0x300626f87ae94a3 0x2fe260bc1450f15 0x17fc3d64bf9862e)) (q (w 0x8f411f8c5c8f5b 0x313a611c3450686 0x30c620284070726 0x1d42620c0eb0981) (w 0x81c71b4c53826a 0x315e14a822b1552 0x1abc5be80c50615 0x315c11a83470e12))) (q (q (w 0x19446682bf0456 0x1f54030883b027a 0x9bc0cf8ecd00ae 0x1dea62bc9011312) (w 0x190c2f4828b0792 0x14ec1a1859d0b46 0x1c4c3b9823d1cda 0x1adc5ac89110f0a)) (q (w 0x3e40d3865b0cae 0x77448c85491a42 0x4f462b81c703c6 0x15c03087d51076) (w 0x248448088571d9a 0x262415f826f04ae 0x31760cf8af51246 0xb7c71b81dd18ad))))))) (q (q (q (q (q (q (w 0xaf4137898918ba 0x4d427f4c57833e 0x2f065e085a298bb 0x207a62fc2c71151) (w 0x3644524c8f826a 0xf442de4c9791be 0x1b6a658c64f194f 0x279c6074cb584c6)) (q (w 0x166c45b49e79a82 0x5d265cc34b069e 0x36b40904cbd8622 0x108c16082c30626) (w 0x33b632b8b5910f2 0x19e267ac9051519 0x4746d782f70622 0x15746d28de299ef))) (q (q (w 0x1a2c5278cf70dba 0x7e46534cf78cae 0xb0c0268cf69a1b 0xd141a38ced0626) (w 0x2fd2676c5f50e12 0x13d46954bf587aa 0x34be25e84789a37 0x1622668c15f19a1)) (q (w 0x29427d458986b2 0x4e44dd44fb858a 0x29e40344d35858a 0x121c46a406999b6) (w 0x350602883fc9a7b 0x2e825ddc3a31775 0x155c32e4ba185b2 0x9140c14d458ab2)))) (q (q (q (w 0x9bc0c9822b1a93 0x1fbc09c88309a9b 0x289c4754d599c6a 0xd144e48dde944f) (w 0x1a1e34388dc9393 0x20c26b7cdf90689 0x3ac44744d7799c6 0x2b1e56388ee9afb)) (q (w 0x16ba6c4c3270f71 0x281c4ca4d9583c6 0x42e267810a9b47 0x36ae0db8a4b0305) (w 0x36c620483d5080d 0x377a561c00d1585 0xbdc534ca690bca 0x1ac44e88a1313ea))) (q (q (w 0x36d6267899501b2 0x39a25d8cbb10df5 0x347c0d2880d065e 0xafc16c82bd12c2) (w 0x9d45a68c291d82 0x133c07b4dd191a6 0x111c24088c11ba2 0xaf40068acd08fa)) (q (w 0x19ac461866704ea 0x2bd207bc66311a6 0x394c15e4dd1801a 0x198c33382751d92) (w 0x196461240f781ee 0x1a9c2fb8d6b097a 0x30a413a83bf0a8a 0x1d3c2368d3c8d4f))))) (q (q (q (q (w 0x10dc38487110e7a 0x2a0c6bd81311c1e 0x19b40768a2f0c66 0x31468f8e19065e) (w 0x16ac4c5830d154e 0xe8c0cc8c29057e 0x9d415e8009150a 0x19546b5446d9ba2)) (q (w 0x102c2ca846d0bee 0x2b0c6d884090d4e 0x9d415e8009034a 0x1b82236cdd11852) (w 0x11b46e884070a5e 0x3de07b8c33119a 0x36ac236cd1f12e1 0x6dc13a8af90402))) (q (q (w 0xadc15e8c25052a 0x18dc23e463384ea 0x19561818a5e8c6f 0x1fa353c17d1561) (w 0x1a9c2e8497182ce 0xecc20445d199f2 0x3292353c06506f6 0xaca558c35b0886)) (q (w 0xaea652c19905ba 0x59a67cc19905be 0x34f603d80790022 0x60a102c5570409) (w 0xccc2e0446d88da 0x35ee0f0893a8b83 0x13e200dc24f0035 0x4e427d44f982c6)))) (q (q (q (w 0x2ac61b18ab089f7 0x2ffa4e3c13f138d 0x4d449b4bff82de 0x2ede2a68bb6926f) (w 0x7a2e6c5d10b99 0xd3457e401f86b6 0x2ce0af80b286b7 0x374a2e8c16d1635)) (q (w 0xd742c44afd8676 0x7e217801e86bb 0x141a1cdc39b0a61 0x1946c0442f8946) (w 0x162607289d48a63 0xcb6198832d1a3d 0x2eda58dc2c7104d 0x29c1364dab846e))) (q (q (w 0x375620e895e9ba7 0x11f26ecc2cb01f9 0x378607c83791cce 0x204218dc31b1525) (w 0x2a5c4204a93819e 0x378e02487d4952f 0x379e3778e710a11 0x265e18b8ed3132d)) (q (w 0x37a63f680a51101 0x24ac3ff8a591125 0xb2c3094deb91ea 0x230406c88969bdb) (w 0x77c52f4def905a 0x2da60da8b689be3 0x1eba39bc73711c9 0x20fa6fcc13f0822)))))) (q (q (q (q (q (w 0x317c43d4dfb9636 0x2234163892298bf 0x37fe3a786a89bfb 0xb1c60749ad935a) (w 0x482701c8e31c03 0x35cc4184af395e6 0x381626788d29ae7 0x20ec705c0511199)) (q (w 0x385602089489c1b 0x286c40483271155 0x381670288c09c37 0x3522714c755176d) (w 0xdec53d4d498492 0x391611d87c89c7b 0x2d92725c0370221 0x8142da4e5982aa))) (q (q (w 0x98c49442058b5a 0xbf617c82fd062e 0x1a9440881450f95 0x2cee0a98b3a8d4b) (w 0x364272ecabd10f1 0x399e091811f081e 0x194c14481f90cf1 0x194e1a28343035e)) (q (w 0x9c734c1ed17fd 0x20fa736c2f705ea 0xf3a738c7df05aa 0x7dc07d43cf870e) (w 0x1c8434b8681012a 0xc4c28f409586ae 0x167207dc2370392 0xf4427041f79952)))) (q (q (q (w 0x147e0d1823289c3 0x2ea608c2e11821 0x202214bc0c1052e 0x354444c80cd1aae) (w 0x354618a880c9953 0x1f026abc1d112d1 0x384c4404e7b827a 0x56c5728d369c27)) (q (w 0x364a746c129025e 0x80c4c54e8f85c2 0x1a1400b4203841a 0x33c18a8968841b) (w 0x23cc0a887d89d23 0x342c268858c9d33 0x1f722c6c5090dde 0x87c33c4e9b85aa))) (q (q (w 0x87e16082c31732 0x3a860e7804f1715 0xf161e283cd0b35 0x3a9e222849708f1) (w 0x3aae1ba8ce708f9 0x2f5e3fe8a6717ad 0x256438482a31351 0xc5c0e885f510ce)) (q (w 0x1f740a487ee9d5f 0x228c29d88a09d63 0x3306660888a9d6f 0x8cc53dc00d14f5) (w 0x7444c34ebb80ce 0x30b458883649d87 0x3b361c580809d93 0x1602540ca8105f1))))) (q (q (q (q (w 0x1b440ed4ecf8ed6 0xfec1c184ac9da3 0x1ebc396874f0236 0x46e20786b70d52) (w 0x3b4e3ea813d1075 0x1be273dce7b104d 0xd922b7c56f0c72 0x442640cc8119ce)) (q (w 0x534377429b8536 0x2a0c6ac414d8822 0x1140d54ed58262 0x117c05d4ed78476) (w 0x2b4656882ba9db3 0x3b6e48b8327102d 0x348231dc63b0575 0x155415d82bd0382))) (q (q (w 0x3b7655e8b588383 0x3b7e41d814111dd 0x3b860e3823512b1 0x1b82771ced70cad) (w 0x18c21a4ee58936 0x1b841bd86671dca 0x3ba631e86e09dcf 0x6143308e4f0445)) (q (w 0x195c28482bb0dbe 0x2af477384471076 0x854370848115c2 0xecc4da4abd8cce) (w 0x102c5688abd10ee 0x199c370849f155e 0x18f437084810dde 0x8d4708449f8dc2)))) (q (q (q (w 0x1bba31ec3470686 0x12045b184070816 0x1642ac85550c82 0x127c72a849f1dd2) (w 0x3c0398406893f 0x8c4370837b086a 0x199c7728065033e 0x127c4748e5480e7)) (q (w 0x1ce77280730762 0x1b841bd86670869 0x3272039c0731dca 0x1ce1bd80730012) (w 0x1cc76a84a30dc1 0xb6470b40739dca 0x11962328ed8886b 0xcd408a82110cb9))) (q (q (w 0xcd656a82ba8423 0x67c0ee82450455 0x20d409a8814893f 0xd9400384648c83) (w 0x21460c842d0852 0x2f8424e813108f2 0x11e2214c64116e6 0x190429b8ac914de)) (q (w 0x4c45b9849d0852 0x1b8400b442d97c2 0x14dc3208ac9085a 0x4c45b9849d0852) (w 0xe5c04f442d97c2 0x14dc23c8461085a 0x4c42148c19093a 0x206a1cbcb7317c2))))))))) (q (q (q (q (q (q (q (q (w 0x2ab475844298cce 0x10b63528be1029e 0x5e456d44619022 0x4b40ac87b88c83) (w 0x2a3c02080491002 0x2c1423e836707f6 0x143241ac4290902 0x26d65cf85090c4e)) (q (w 0x8c4537c5db0ae1 0x19ba547c1a301f2 0x2cbc01580870052 0x2dfc223880f145e) (w 0xab40d48679134e 0x202c40188131346 0x19ac408842d103e 0x201c41083250642))) (q (q (w 0x198c70d8ec11b92 0x373c09149a78852 0x1bcc375874f0f2a 0x10b4410881f134e) (w 0x3b046e4866b1022 0x269e21486631c36 0x1c8432d85d10971 0xd9440b83c30eaa)) (q (w 0x120c1ae8ea717de 0x20542408e7f0912 0x207c40588031026 0x11e22e8c8110852) (w 0x25145d14abd9c9a 0x20442168821134e 0x111c40784370cd6 0x386c7608dc9157a)))) (q (q (q (w 0x17424a2c4290cc6 0xa46e545d19606 0x1744597802b128a 0xc9476088071b92) (w 0x202c50d83211c36 0x10dc408842d0bc2 0x111c407866b145e 0x198c4108429157a)) (q (w 0x203c2168a2f136a 0x198c4108abd088e 0x10a440f866b1022 0x70c2c945d19036) (w 0x2d3c40741c3873e 0x11f423f8481088e 0x208428c8007085a 0x206a1cfc81b0cc6))) (q (q (w 0x269e40889458cd6 0xaec6e4439f873e 0x372250dc429057e 0x2b4621482bf1b26) (w 0x2e7a56dc4811929 0x2c1657a8b039c36 0x10b43318ad1034a 0x2b4640d866b1022)) (q (w 0x10b43318a1b1609 0x2c1640d866b1022 0x142437d80c512ed 0x9d44d288091c36) (w 0x198c2e882570be6 0x206c3358811085a 0x120c32688349b9f 0x15947338d910c46))))) (q (q (q (q (w 0x1d7c11c87a51682 0x2e7c397874f0f42 0x1aa42fa865b16b2 0x207c40588031026) (w 0x165441085390852 0x3dc0c285d10a8a 0x373c15b82bf1606 0x205c582819f100a)) (q (w 0x19ac408842d15a2 0x1182216c81b0cc6 0x206241ac81b0cd6 0xe8c2d581c70b42) (w 0xc3c3b684bf060e 0x1e542648a2f0c96 0x207c31780fd13ca 0x19ac40885d10a72))) (q (q (w 0x10b46e486631042 0x17e42fe881b0852 0x17f44d289e51c36 0x3724331881f0bf2) (w 0x168640d8429085a 0x111c4078a2f050d 0x19ac06285a1086e 0x168641a881b0cc6)) (q (w 0x198c5cf8a5d1605 0x206c214842d1b92 0x1f22d0c5a1106a 0x102c68581671be6) (w 0x2cf44ae827301d2 0x20342a283b71606 0xe8c5e28ae106fe 0x13245178977097e)))) (q (q (q (w 0x37241cf8663102a 0x20444d28835085a 0x11e4214881b0cd6 0x16842f9847f06ce) (w 0x17cc4d285090ba2 0x20442e888350b42 0x1eb21cfc81b0cd6 0x1e5452a862d1b1a)) (q (w 0x17d41928321046a 0x371c50d8b9f16b2 0x205c40d86631042 0x120c23e8bef001a) (w 0xe7c40e880b1006 0x269c2408429103e 0x32cc097442d906a 0x163a2d0c061033e))) (q (q (w 0x10440884110b0e 0x4bc746880d0262 0x10b42148c4d0252 0x4c4173458f8476) (w 0x4b22e8c2bf0f72 0x163c07485d1135e 0x1ee45d08b4d1cde 0xe7c2d08805155a)) (q (w 0x1ee4737858f1646 0x16844028aad169a 0x2434410458f9742 0x10a440f85d18a4a) (w 0x1db6216839f103a 0x10a440f858f1d36 0x205e1cf8cfd0b1f 0x198c4108e1b0841)))))) (q (q (q (q (q (w 0x10b4214881f1036 0x34da41ac39f103a 0x4a40988835057e 0x342c377490d825e) (w 0x2ee454288110d4a 0x2ab40048b631032 0xadc12b80ef161a 0x207c15f8e9b1436)) (q (w 0x314404842d0852 0x163c40b8805121a 0x205c2308834902f 0x1494410458f8b1e) (w 0x205c2c788358cca 0xe7c40e8429103e 0xda4260458f885a 0x28bc59080e91476))) (q (q (w 0xc3c70d87950992 0x371c210862f01fa 0x118440d86631042 0x207c1cf881d1022) (w 0x10a42c78dc9085a 0x20742c78dc9106a 0x10b4214881f073e 0xafc4c48dc886d3)) (q (w 0x195a230c4290eda 0x2ed4406458f8b0e 0x102c33c8ac31b4a 0x195c377868901f6) (w 0x25144088c030d52 0x202c40188131012 0xda4400842d073e 0xb4c16782bf100a)))) (q (q (q (w 0x3ee2148dc9103e 0x20343318e671041 0x1d3c2058ac31036 0x10b440586a90dde) (w 0x34c40f586810576 0xafc23080fb102a 0x200c40982d31b92 0x269c214881f059e)) (q (w 0x207c1cf881d0ba2 0xda41cb842d0852 0x221443e8a5081f7 0x9fc0b78089054a) (w 0x25a437d86dd047e 0x7ae18b8b9b173e 0x2db21b4c669158d 0x36c41b2439f9ca6))) (q (q (w 0x10b633584a88853 0x1b8428b8ce7189d 0x100600b83790802 0x100453c892f10c1) (w 0x125455f4401802e 0x1d2439483f688c3 0xde461584288953 0x145e0cf8c1a8853)) (q (w 0x21522e8c66b1135 0x1ca60b781731a2a 0x20fc0e3805b045d 0x365c0988878845f) (w 0x3143ec822f046a 0x29ac41f88a905e2 0x54464488f2845f 0x18460b8879103e))))) (q (q (q (q (w 0x8bc52f883f046a 0xbc40628a6b038e 0x3694083422f9152 0x200e6368dac8edb) (w 0x20160f18d111a51 0x38a240bc13d12a5 0xa2c0fa84590712 0x2e7c5ac861313de)) (q (w 0x37fc091811f0796 0xb540a788bb10b2 0x249a41ac7fb091a 0x1c8241ac8351492) (w 0x142437784cb081e 0x1aa43a78acb090a 0x8e41688b5890c3 0x251633588f0921b))) (q (q (w 0x30a41ac921106a 0x22c25740c38212 0x1aa43a180d30dba 0x25de213895e92a7) (w 0xc3c5cf49a79242 0x2414059895c93cb 0x195c45d81ab046a 0x484062890310b2)) (q (w 0x20d4344887500a2 0x269c46786ef0816 0x1d3c47881230992 0x2ce53e87170d52) (w 0x2f408782bf13c9 0xd400f8a34821f 0x1f403f83650016 0x57c48280110856)))) (q (q (q (w 0x43c04d8099003f 0x48c20584c90166 0x1d3c49088f10dde 0x195c45d81ab046a) (w 0x484062890310b2 0x21d44d388cf00a2 0x1aa43448a7d0e2e 0x7a059c83502be)) (q (w 0x241404d809919b6 0x35d42258720803f 0x24a4187840d0f4a 0x2f3c5cf87af0236) (w 0x43c15f84c917fa 0x120400f8cd1017a 0x20d4482815f0166 0x8e411a892111e2))) (q (q (w 0x216432b88bb0356 0x14409080c51206 0x1c5c43a89a7119e 0x7e354868914fa) (w 0x1a3c049831f0061 0x19bc39084dd18de 0xe0420680c70cfa 0x8dc0288d4107f2)) (q (w 0x252018c0c9010e 0xa24193865108aa 0x1ebc08d840d1d4a 0xe8c26184c90a12) (w 0x207406688e10062 0x8e40628087003e 0x14437e81ab0242 0x27d438489a7119e))))))) (q (q (q (q (q (q (w 0x195c35586890e5e 0x2164354865f0bea 0x2ac43a89031176 0x20d453e871711e2) (w 0x18b200fc92100d6 0x21647714031976e 0x1c5c43a89031176 0x20d200fc01f0fae)) (q (w 0x24e00f883d155a 0xc9c45384e51039 0x7c41e8835062e 0x1f5c11d8878803f) (w 0x7c38b88750126 0x2e7c35583ce803f 0x137c3548a031802 0x248400f8ea48127))) (q (q (w 0x2e7a04ace61003f 0x1343c940b3858a 0xaac467828104da 0x29c020896519ea) (w 0x22ec42c86dd0242 0x2f632b86f50846 0x1872063c0c51419 0x27c2064ce8513a6)) (q (w 0x2ba4242410f851a 0x2e3460788a68237 0x223a1e7c717003e 0xf3c15f82c71b3e) (w 0xb1c1e7444b803e 0x199c2258926879f 0x3a9449085f50e12 0x331400f444b9242)))) (q (q (q (w 0x1e941638b9e8d57 0x223c15f8d2c8f27 0x69c3d28793173e 0x1c5c00f890310b2) (w 0x29cc5328d20906b 0x374c155487599fa 0xb1c765818b181e 0x240c42c8aab0f26)) (q (w 0x1c2432d89c50e2e 0x20d443a888f0bea 0x1b9c41e86ab1226 0x1fec6c28d91012a) (w 0x2924493848d0912 0x2c3c4948c01103a 0x240c45d844b0a92 0x1ebc377801f120a))) (q (q (w 0xafc19a40958e2e 0x12043df8b59111e 0x1c5c3778095046a 0x223a04aca49124e) (w 0x292449387bf066a 0x1c5c5ac82bf0902 0xc2c6c5891a866b 0x34ac07383a318fe)) (q (w 0x142447084c90c96 0x20744538335169e 0x7c49483271826 0x1adc3b985f50e12) (w 0xcd638b8879061e 0x249c3df8989111d 0x2d6415f801f0cc2 0x2eda19ac3350e2e))))) (q (q (q (q (w 0xfac49a444b8712 0xfae1d1840b06ce 0xe1c241828b12e5 0xd0c4f7862d03ea) (w 0x17d4384865b1296 0x1aae02b801e8c97 0x361438f84830a11 0x8f420a841302ea)) (q (w 0x17d43848aab1bb6 0x31c05e89128ff7 0x90441e81b10ace 0x229c18781f508b6) (w 0x2c746078343103a 0x67c44782c71346 0x8543558231030a 0x8d432d875f138a))) (q (q (w 0x17d43848aab003e 0x199c49387fb0fae 0x25419a8b0f1252 0x216445d89030e2e) (w 0x4840118a32817b 0x29c32380c70b3e 0x20f431689a3055e 0x90422d81b10352)) (q (w 0x2074453830f03ea 0x246c58e8c0f0686 0x22ec42c83cf058e 0x252c00f82151206) (w 0x1adc3b9865b138a 0x1c5c55586a90d12 0x31e3eb85f50e12 0x31c447819f18ed)))) (q (q (q (w 0x1fec3eb80bd07d6 0x22ec42c8667124e 0x25438b801f1206 0x2c3c4948335046a) (w 0x34203401f9242 0x19420440958462 0x2cda05ec3b906f6 0x11c3d840c78c72)) (q (w 0x7e00f8944866b 0x6d60df81b50ae9 0x24820dfc41918a9 0xbbc2ae401f803e) (w 0x2902177c6dd173e 0x18945cf43cf808e 0x97c21d85ec87d7 0x1dd43bb866f0e32))) (q (q (w 0x7e40d885bf0ef6 0x8944ac8385004a 0x25d432b86df1a06 0xf2432f87830d6e) (w 0x2e3a12fc53b1782 0x149438b85fd088e 0x1a2c3898c0f0c26 0x1fe220cc3170cae)) (q (w 0x2f74655443b8cd6 0x1aae22484788b3f 0x27f238bca87003d 0x12b238cc4cb099a) (w 0x2d9471a44a98952 0x12b60988ae30fde 0x98c631821705e9 0x1ec60e8894e8eef)))))) (q (q (q (q (q (w 0x2e523ebca9b003d 0x20761318cb5172e 0x7a41acc810a0d 0x10ec3f7483d93d2) (w 0x1f04023887e90b3 0x1f6402388d090eb 0x229e3778830911f 0x2fa45dc0a50875)) (q (w 0xe7a05fc477000e 0xe4400f439f9686 0x5c6b18ac88723 0x233e67d801e88ef) (w 0x28f22fbc5f7003d 0x482470c0651212 0x334c47148f1940e 0x320c4914903923a))) (q (q (w 0x2a440ca80091a26 0x31c4185830f10f2 0x1f646648d12920b 0x2414647813d065e) (w 0x241641f830b18e2 0x18453a8aa31a25 0x2416638830b120a 0x31440b491383c6)) (q (w 0x1f6441f891311a2 0x205e030805711c2 0x248c48dc66b11e5 0x20fa481c9030822) (w 0x2df2490c7d9027a 0x1cb434489cf177a 0x1ebc35b86a90992 0x152429549278822)))) (q (q (q (w 0x194a494c8171cee 0x38433784c9064e 0xe8c1d7892b0986 0x14ec0e38bc10cca) (w 0x21c4948915120a 0x1a244798b7d018a 0x25ac49387090f42 0x39dc00f85f50d52)) (q (w 0x241c45e804105d6 0x234441f891d10b6 0x24843ec84ab102e 0x240a329c06100ae) (w 0x194c40b88d10082 0x194c02b87d88ca7 0x2694091465380ca 0x26445e98878902f))) (q (q (w 0x1e845d44903914a 0x24862fa86fb050e 0x225a478c05111e1 0x23c446988c11372) (w 0x24a60fc85bc924f 0x82610482071785 0x1eda19ac3350fa9 0x1f7a3dbc7bb0272)) (q (w 0x4f63db814b027a 0x52e06c831705ed 0x6bc13182c11cd9 0x21cc0248d4e8f6f) (w 0x25166f188cc926b 0x253e06e8e0501f9 0x9ea223c447003d 0x9c400f427b8bc2))))) (q (q (q (q (w 0x9ce139801e84e3 0x7a2fcc5f9003d 0x178430d45438a86 0x15262f085488c37) (w 0x7a2f9c5f3003d 0x178413c45ef8bde 0x11262f0844884f3 0x7a308c611003d)) (q (w 0x17c400f4445888a 0x9d613a801e8be3 0x151a342c685003d 0x2dfc00f45478bc2) (w 0x25ae57a801e92cb 0x7a30ac615003d 0x11c400f495592aa 0x1e663cc801e88e3))) (q (q (w 0x7a3cec79d003d 0x178460246298c52 0x269e614801e92e7 0x7a4bfc97f003d) (w 0x17845ef49d395b2 0x17ee2fd801e93d3 0x300a506ca9d003d 0x17841fa4a1b8bc2)) (q (w 0x28d6646801e87eb 0x32fa4d5c9ab003d 0x345c00f4a418bc2 0x141e283801e9493) (w 0x348a3cfc79f003d 0x178468e4a518bc2 0x299659c801e94bb 0x7a4c5c98b003d)))) (q (q (q (w 0x30d400f4a759ada 0x2a1660e801e94fb 0x7a543cd65003d 0x2d5400f4a919ac2) (w 0x2a766b5801e9537 0x7a49ec93d003d 0x17844e146998d32 0x27362f089cc9387)) (q (w 0x7a55fc5e11cbd 0x17844d74ac39d02 0x21de2f08876935f 0xe6a24cc499003d) (w 0x3b0400f439b8bc2 0x1ea62f087a895a3 0x7a00bc017003d 0x260400f4a119422))) (q (q (w 0x1eae3d5801e9303 0x7a56cce19003d 0x12e400f47718ee2 0x3762f080dc8973) (w 0xa4a57acaf9003d 0x17841ca42938bc2 0x2be62f08b44872b 0x7a582c5e11829)) (q (w 0x17842e64b0f984a 0x3de07b801e8b9b 0x7a236c46d003d 0x17843bc46338c66) (w 0x21c62f088708ef3 0x7a217c42f003d 0x280400f4b219866 0x2ce66e8801e9403)))))))) (q (q (q (q (q (q (q (w 0xbf2106c20d003d 0x35a400f42fd8bc2 0x80e101801e9687 0x7a4cbc997003d) (w 0x3aac00f44018802 0x2d565ec801e968b 0x33f25b6cc81003d 0x3a9c00f4b7f8bc2)) (q (w 0x2af655e801e971f 0x7a230c461003d 0x17843554b979cee 0x20d641a801e8d57) (w 0x253a00fc477003d 0x264445244778bc2 0x253e0af8a2a8bc3 0x2e8623c8437050d))) (q (q (w 0x23bc284848111be 0x199c09680c50262 0x19843348ba7145e 0x2ea651280e900c2) (w 0x2ed6284828711a9 0x7741828a9b08d9 0x11b654a8a5f0a8a 0xc1c19686590bed)) (q (w 0x31421b8bb48cb3 0x4b429984810262 0x28940748acd00c2 0x197254dc00d08fa) (w 0x1c1c6a281830416 0x89c32c830104e6 0x2a6c2648a2f08da 0x11f4566853310e2)))) (q (q (q (w 0x2e9c0d1800d032a 0x1840968a2501d2 0x3a2c479420b9752 0x2342113c0fb0f7e) (w 0x238c470891d19b2 0x31435487bf0e86 0x14ce2ed8b3688db 0x2e2113c22708d9)) (q (w 0x17d438482271772 0x82c11886b9046a 0x3a45d3802d1752 0x1840968131144a) (w 0x38fc47a420b8b42 0x11b62238cb6844f 0xbe22d0c2c713dd 0x33c26a831d0b32))) (q (q (w 0x1356131855c863b 0x166635b853b1b31 0x195a32cc3170c9d 0xa2c5ca4a9b9b06) (w 0x195c345825d1b7a 0x356c0a784ac974f 0x2ea63c6860e895b 0x1d0c3a7850f0871)) (q (w 0x4dc64344398d52 0x318424e8882826f 0x201c24085251406 0x12042844bb59122) (w 0x2ef426f89a0977b 0x4de4038137100e 0x10ec0a18bb5028d 0x201c09b8883093a))))) (q (q (q (q (w 0xd6472b41378d1a 0x310c270864e8d1b 0x127463044e18bfe 0x2ed624086210a4a) (w 0x51c5da849b1121 0x22446308524828f 0x24c45ac4bb58902 0xfac31287210626)) (q (w 0x10ca1f5c6010c06 0xd9428384930cc6 0x10ce4c0839107aa 0x18964038135190d) (w 0x30e25280c30a6d 0x12960988887183d 0x129407f81270a59 0x221c03b80370186))) (q (q (w 0x388a061c6250262 0x14b2252cccb0a5e 0x221c06184a5155a 0x14b2061c6250262) (w 0x30c02a80c1093a 0x336c6bc40c38262 0x3a4c02a807500ee 0x257401b8a3f0a5a)) (q (w 0x221c24e84970946 0x129606186250262 0x4c405d80ff17e1 0x33fa07fc625094a) (w 0x189405d809b0212 0x3fc2968131110e 0x81c19b40ff894a 0x332c096852c8a5f)))) (q (q (q (w 0x26c07f888700ee 0x189425281310176 0xb8c0dd807e9263 0x15429686691996) (w 0x3fc06188871262 0x4c405d809b052e 0x30e0088625094a 0x39ea07fc29505c5)) (q (w 0x209a061c0c3005a 0x30c3f2802d0272 0xa561db89808187 0x25602f84270129) (w 0x177a117c22f05e9 0x183a252c3f70816 0x1a043c6876b17b6 0x14b616082c30d7e))) (q (q (w 0x2dba307c2391b81 0x2a4c46a462593f2 0x28fe06788e29263 0x2536163894d0c59) (w 0x23c251fca3f103d 0xaaa09ac135019a 0xd403f418f831e 0x12846ac424d849a)) (q (w 0xe4e1c988689527 0x11e2434c13116c9 0x37cc03c4bbd893a 0x221c208888d0f82) (w 0x126c3328964979f 0x11fa5ecc9d3088e 0x302c2834bdb888e 0x2f7e443844707a6)))))) (q (q (q (q (q (w 0x1c43a816700ed 0x484020847f15c2 0x3a435788270186 0x10bc24081230e92) (w 0x142c1ee83e50a0e 0x25945ef80c501ce 0x14642fd84470186 0x2b3a0b3c7990992)) (q (w 0x2f64441816709e2 0x59e44384470a0e 0x220c1ed8bcf1679 0x2f644c1836510fe) (w 0xdec003848113a6 0xd9c5cb850706ee 0x59c4c08bdb0746 0x59e44380c3141a))) (q (q (w 0x59c1db8b9d0a89 0x1ad21f2c4471302 0x2c6435c885f19de 0x11fc570836710fe) (w 0x30c53b882707ca 0x130406289810746 0xf962238acd172e 0x198c4498c610831)) (q (w 0x302c4ae8891111a 0x11fc1bf8545076e 0x26040b38447110e 0xf9443d85070902) (w 0x221c25d8a9082cf 0x306c42f43e582ce 0x2e5c56687c119de 0x83406289c70242)))) (q (q (q (w 0x2234016882707ca 0x1d4c211844710fe 0x221c67488830246 0x59c26484810186) (w 0x24bc5cb8c30841b 0x141c1068167110e 0x83615f8c0e82cf 0x2ed21f2c3b31701)) (q (w 0xf944438c0b12ba 0x135c4a5859687cb 0x142432d86ef0796 0x156c33388911a4a) (w 0x1204061887d110a 0x106644681471106 0x302a1f2c3e51119 0x34942cb44bb910e))) (q (q (w 0x120443e888509ae 0x22441e581471106 0xe241f581048a17 0x27bc30981b103ea) (w 0x1f9463080b91b0e 0x1334384889112ba 0x17d437784bb169e 0x221424088810a12)) (q (w 0x221c061887d108a 0x51c441813701e6 0x27bc1c484e28173 0x22145da8c6114ae) (w 0x252c09b80f310fa 0x142437783cb0cb6 0x30c24081471106 0x12ac443895d1122))))) (q (q (q (q (w 0x142a05cc4bb0172 0xd5c39a87450a76 0x22444a5862b0712 0x21f41e188850dde) (w 0x142426b865b0f0a 0x12044418b4f1a4a 0x4160a380b90186 0x4144458bf31119)) (q (w 0xd5c39a87450a72 0x252c3c2862b0712 0x196c377888109ae 0x22446928b4f0a12) (w 0x30c43e88850902 0x2e41e181471106 0x106466041059342 0x220405c853917e6))) (q (q (w 0x26840a38883169e 0xfae44680c30902 0x222c20c81ad1111 0x1e143af81050c42) (w 0xfac32f8aa50cb6 0xd5c39a8d850ed2 0x22041f2887f081e 0x135c44286ef169e)) (q (w 0x220c06184810a12 0x2e41e189a1028e 0x170c1f3410590fa 0x1f0401b8105076e) (w 0x22341f2887f0822 0x1bbc44084c90816 0x30c2408b4f0a12 0x2e40a38883026e)))) (q (q (q (w 0xc4c3c840b99342 0x4de030851e820b 0xb9a0a3c23b182d 0x1fbc44187cb058a) (w 0x373447941ad95c6 0xfae163834287cb 0x15c220cc57d0c59 0x154c0288223030a)) (q (w 0xafc5d844bb8aaa 0x6941bf85728a17 0x155c2a987028a3f 0x154c2ac879e8ae3) (w 0x35740c68a9a8ae7 0x15542a983b116a6 0x221c0bf818102f6 0x142419e87a28b2f))) (q (q (w 0x13044d284c90a4a 0x14ec47e85af060a 0x1e1433885e9086e 0x23a42ab85530cb6) (w 0x297448489ff125a 0x95c0bd817f0302 0x1c0c28f88f88e07 0x15cc33385550aa6)) (q (w 0x1c0e4be85248a3f 0x2424381848116cd 0x27fc2b986670a3e 0x147e0c0817f02f6) (w 0x8d45db8a550b31 0x2aac5ac81c7064a 0x82c6be83a50686 0x252c38484890c5a))))))) (q (q (q (w 0x214432d85f50a4a 0x24242b9892d11d2 0x155c2a98d9511fa 0x324c4ff857314ba) (w 0x5fc28f817b0302 0xe8c25288c68e07 0x16bc10285711dc2 0x11f41b3863511fa)) (q (w 0x14940c6872d0902 0xec45a98d5d0d6e 0x154c4848c930e06 0x147c44385570aaa) (w 0x5fc0bd89ff0ae6 0x2d62252c6670302 0x8d412587cf02a2 0x1eba28fc92d11d2))) (q (q (w 0x24b447487cf02a2 0x2cd46be45718816 0x334c5f68041095a 0x102c2b88427118e) (w 0x133c2aa851f0bbe 0x24b447484a511b2 0x6040bf817b13fe 0x155c2a98d9511fa)) (w 0x95b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(11,121510666289266),(12,972888031169290388),(13,8892371075658583056529),(15,8597209682773582397554),(21,29319845736440270149992480),(22,12215115830),(23,4612231007314720849945),(24,62476170260686007257792003055032827938),(30,66498447071048940483936400),(41,193138595101796551330933891082),(52,72846193301957050977468559),(54,1139531115805270173),(57,16711803063),(64,2028471240184721324206693776793610),(66,86871888756769),(73,20771215915279992792381778674554478618),(74,1085481321462358161),(79,7969948290934929301640),(84,1765440742353985554),(88,623996739915699507583525322777),(89,32989040082969),(92,119309226369078),(94,129207314800815),(95,972892980582228116),(97,12214255649),(99,131957033476273),(100,37781108803955435071840270),(109,927828394321231905),(110,9298276019114752237646),(112,222849156487367541195838472202),(123,102816619053134),(124,15503999119),(125,1277980),(126,36574286124867380446691360),(127,1116996623853338792),(128,16980066362),(129,69822218379238736633528346),(130,33798608172834084806772845579677294219875745857570),(131,1288047087694594070),(133,37782879903088132489469969),(134,4026990640),(135,1040433231030558895),(140,1288047087694561294),(141,16617317561419301641822435184342130698),(143,1585320401054597152),(144,1288047087694594062),(145,1585320401323098144),(146,128657491878089),(153,10551785325185745502233),(154,409870999954382877),(155,127005338452127),(158,86871620321313),(163,32438747373585),(165,11585118278274758623263),(166,436897547668365329),(179,120408737988662),(181,37782510941179011878223904),(186,14905419600110310195234),(196,2089335797133173826439968242941962),(199,767611684168065468537604784168),(200,1324114369164148775),(201,1085468127255675049),(206,15101018170),(213,8782530966338077492384473463119886),(214,8264961083726608728111),(218,127006882013353),(220,1058472916629209118),(222,594274089419844137426158207116),(223,1058469621383405766),(224,1049441529796853926),(225,136355549880457),(226,74962256293718160435437736),(235,10994520702001000833034),(236,10994736874783114616842),(237,10994736881380184383498),(245,450647957179610338971116322833),(251,60150102410084754279964678472482504744),(253,1414190210337841178),(254,68457777383735339923533166140278956061),(255,1026919682966642856),(257,842273747243212914),(258,1058470170803470504),(260,544757696995631995089851752600),(261,12550791327),(262,1441253593973219360),(263,76171182131347188388020378),(264,76473561092620302077370516),(265,8892389092256384262289),(271,7870322672225898957079418149060642),(275,9298276029012705771609),(276,792729752825061391),(278,792729752825872427),(279,52177229451551811489398441050619756571),(288,247603725700719154157431570448),(294,72845455256526777952116872),(296,9335106446426121814170),(303,1382802750310584181911351040286974821047517218),(308,11289668611578937106450),(309,282280554095039643588122443794),(310,11289920815357093109778),(312,100617462112370),(313,102816485367922),(314,102816619585650),(316,100067639189619),(317,102266662445171),(322,8377647825138995449960361045000223),(323,50583642456090),(324,14020966716625668972576),(327,1135011021960085660),(329,9187523502580511989875),(330,1058466873409642610),(331,972877036053012616),(333,66497598520821549844570252),(346,1040432681274720431),(363,614054529363309102598229131288),(370,136351858475160),(371,30789479956497),(375,2176968032515577339926),(381,14020088505352482938909),(382,94909974516707936260407322),(397,14020088509751536082989),(398,940939013525403961419945697309),(404,2515266397298923014271456770277404),(406,1139535512979595432),(410,4868134869390004617461898018029599),(427,14794739153262386675778),(429,247616118444883924500303011850),(430,1646745),(436,1121528262436192337),(437,179225630408775),(438,179227241021511),(440,1121523315976560841),(441,132505044328590),(456,120410550640754),(457,127008157278374),(458,9187559539074044993651),(459,10604478497),(461,614090803631948683272315519091),(463,15503999183),(466,1441248099434954784),(468,510079051633395754579089604622),(472,1425454),(482,1630361895557537869),(487,12323397862743259471889),(489,120410617782426),(491,32342160285473544417697806),(497,1558296054712582170),(498,9298276029017134923869),(501,1441218405239021600),(503,11806479189566281744401),(505,1040456872946712730),(506,102266863476851),(507,1504246261309063238),(508,1504246261309063182),(509,1504246261309030414),(510,1504245711217672206),(511,1058470171273437386),(512,8892371100401084874866),(513,85772108693537),(524,13872496542763081728041),(526,1026937277300465809),(527,1026944424327389391),(528,37783396492985339107278880),(529,3547423),(532,8523350638987691802726),(533,72845344589573134576918664),(534,9150670547381374222488),(535,136903895752818),(537,76472970796835235427893362),(538,6752323570481717518472),(540,2454456318477612331858072023875610),(541,15100739608),(543,1522266157712302098),(544,15571148975),(546,14295916658),(547,14698569842),(548,119860996235379),(549,31738066265495212992593954),(555,132503365976118),(557,102815008792721),(560,16711852146),(561,7859263338288086687922),(562,959382729845317768),(566,1053962723153625202),(567,14094368951),(568,1139527814250438770),(569,1026940026213752974),(570,1558296054712647754),(571,343045836346250665029640582780883600605216),(578,123314123386405014953541657),(579,1585320401323032608),(581,264946674421302480245042307086),(583,16644841592),(584,297135835857880420980431011864),(588,1026944424126046322),(591,1085470326815842477),(594,1135039612618236091),(595,7018293135022669957784852675117087),(596,29319845722925073020043334),(598,9298244506566442475576),(599,1558295504352788506),(600,69519064483545852848431127),(601,2213825479221526577166),(602,17594266599438),(604,127243907139973097386860582),(605,91282422808034305101914143),(610,990912328638873675),(611,1058466323049865370),(618,517946396499173398),(622,123314123386407213708361757),(624,4237311749011185027091816076414821594164592668),(625,2515266406971510306941989988876316),(626,102815008792729),(627,131951597060129),(630,1139536064883155144),(636,8301958157414907936913),(637,247724369865023502),(639,68722698223645),(640,131956428996641),(641,16926990841650492131688462),(642,1121523314097250473),(643,14698610802),(644,53332488683552),(645,824191721117523994),(646,563013731606028348),(647,12987052816778924777545),(648,53330340937759),(649,93700606493217123155779634),(650,13651540937845836177511),(651,1085468127255470222),(654,13318999609771288756258),(656,3579082729847909646368),(657,37781108803954884980383758),(658,563016481593032760),(659,10551803340134145040406),(660,8486511180284925698087),(661,15503999151),(662,4126125166683064173639764228620411048397471778),(663,1135011022429913265),(664,113811266068649),(665,136355079987377),(666,9150404802557564420126),(670,194620672491619),(671,194621209362531),(672,194621209395299),(673,129208120270962),(674,15705358563),(675,15436898419),(676,15705333875),(686,30790016974870),(695,1080990919330308294),(699,100954161428869262558674958),(703,1621353597059530792),(704,1621361843598065704),(705,13355924648406880313355),(707,15975704552955713945614),(708,120407194837145),(709,1080990366620311591),(710,65894057930196371574030368),(711,824185123242246158),(712,1117020816129196200),(713,1117024664621220008),(715,1031424381903904818),(716,517973337956999210),(719,481935193277063238),(720,66527433523255),(724,130305953980587),(729,11585118260682304167978),(734,32947139636544433371283490),(735,1639378441399271468),(736,1139531114798792861),(739,76473229087284912872612040),(740,1058458625931321514),(742,72544293987523164351414387),(743,76171182140358783877128334),(744,132503634182202),(745,1135039063399170220),(752,131953878859837),(759,134705409843314),(760,134704335839346),(761,124808731189362),(762,413),(763,134155586650226),(764,134154512908402),(765,1017933924792713330),(774,13724918087124272185396),(775,487304289940056460222226387314046782455842),(776,139104933027954),(777,66528238829624),(778,139103389261938),(779,1058466322915647630),(780,53330005327897),(781,1117027411990839411),(782,10551803340134145040398),(783,1135043461982617780),(786,792356586808438597562869219360),(788,1062978720179503218),(793,102816619380850),(794,517972787932479526),(795,136905640951993),(797,136904835522726),(798,96722773211589328304013344),(799,8670996659068152176843),(800,131953543487632),(802,109412398888122354550677578),(805,1349336658593059352075972732687357361057447968),(806,63140865388218089759925032312006836290),(809,1116995523670302840),(810,851283145722814619),(811,432),(812,1711436585663037499),(813,420),(815,416),(823,1751936541212688394),(824,13651153631026661179442),(825,1769950939722170378),(826,123705729695897),(827,1787965338231652362),(828,14315123789751604543522),(829,2312442301262406305528384630046738),(830,1823994135250616330),(831,1842008533760098314),(832,15089887040847405711394),(833,7969952822572371615880),(834,120410080493682),(835,916146359274931756155043266610),(836,3514655),(837,3547451),(838,1117015867454496920),(840,128657693171867),(841,3481873),(844,100617461899378),(846,3449113),(847,3514649),(848,3547417),(849,3186971),(850,123155772473377),(851,120410416455855),(852,428),(853,119861264679027),(854,12214796342),(855,3383583),(858,23879015370781403396653070),(859,424),(860,1058448728514674830),(861,14499591230488700059682),(862,1085496717511073962),(863,14794739135668052885538),(864,1135043461982617789),(865,3187043),(866,8043600130098720235574),(867,3186983),(870,3186987),(873,3350827),(874,72544035498893655778123818),(875,129207784546474),(876,927828394320977935),(877,32438948806682),(878,17594266632214),(879,3547439),(880,1769679),(881,3186995),(884,3350835),(885,3383607),(887,53332220182560),(888,11437765008663691845682),(890,3547447),(891,8892357580805170086086),(892,9150666051479267909830),(893,32989308665882),(894,355810211233259542),(895,1008892086827352125),(898,2515266397298923009767857142906908),(899,136355885244595),(905,3547457),(906,12064621012759039246370),(907,1058472919313989746),(908,117269494288334069109948482),(909,3285329),(910,3318099),(911,14942313105852063088706),(912,15052993570294320398402),(913,3579064710499651502097),(915,1630361895557636173),(916,1630431714076123171),(917,68723436568618),(918,3481935),(919,3514703),(920,563003285641232413),(921,3187027),(923,9298212975317508284491),(925,63779392733266),(926,3383643),(927,1292583126337929242),(928,3394610786062217854990),(929,3514715),(930,111838108835827811588194388),(931,12282380431),(933,36574286124865180886564896),(935,3514721),(936,1441184320109936669),(938,2454431560583041301546289728946210),(941,5801323809674264364125649811922976),(942,132504976588878),(943,3449191),(944,11585073225236054728730),(945,1135030261869445181),(950,963203791195364248659031220246),(951,8412728727938398822607),(952,69823878784449526273507442),(953,3481963),(955,6369444173129812637842476311650351),(956,842273197286178931),(957,37480722140563735033741346),(958,1053945129088696474),(959,264946977058585738679398121486),(960,65289669010057027776749704),(961,3416435),(962,3449203),(963,1058469622188712090),(964,3039585),(965,32438814507037),(967,297140974714950986839901093940),(969,1012672735531866478068896120864),(971,3088737),(974,124259109585010),(977,563016481593065532),(978,15089999657227509891106),(980,8523413677836462268531),(981,68915708536074926610923634),(982,563016481593196636),(983,53332488618016),(984,20771357899574858552920570202153041951),(985,27808651491857247890653213),(986,127007553347743),(987,52174531574135881641439197620817240110),(991,66524144861216),(1003,124259512238194),(1009,123707608785053),(1021,20771641853318679663114797128268120081),(1025,435578046347533668746836626380672779640857),(1026,9298240006267967332527),(1035,1585382524065644576),(1038,66499000275189672045895722),(1042,8892344068353730928655),(1050,8671010171516435923058),(1054,1032479775902164654429017956383),(1057,1769673),(1068,10201333784),(1072,1010189298781438891347935494169),(1074,1080966175754780699),(1075,481918149437308975),(1076,10671497249),(1077,127008761307319),(1078,127558852665510),(1079,127558852665527),(1080,119861331779699),(1081,8486322008206566809616),(1082,7600878292668978028559),(1083,14631428211),(1084,4026925088),(1095,9150512881256066441231),(1107,8264852962146884255774),(1117,1013393482733314071),(1127,9298276030114096889970),(1136,136353334812792),(1144,355810211233259546),(1153,1080966175754780720),(1154,9150427329908933083256),(1158,25841274978329),(1161,9150643509288452178040),(1165,136355616063584),(1168,37783175028475312430604314),(1171,623987673857896909578877263898),(1172,32947139636544433706827810),(1174,1876193),(1175,125359158403281),(1176,8265123215508995792923),(1177,14497210569),(1178,69520835506133846053937167),(1179,2176931990524217401358),(1180,270246216292581401),(1181,1085496717980573866),(1182,1032495794575179479632694444058),(1183,1117024664016846937),(1184,10551947470165694996502),(1185,1058459725644046478),(1186,1080977169930641423),(1187,2066251526631850197006),(1188,10551974489564368805902),(1189,3449209),(1190,4464634540573118095392),(1191,542279700448223087761007190156),(1192,8264979067335235330075),(1193,409868250168680467),(1194,1058473471284658290),(1195,16980508768),(1196,26391433527334),(1197,463901001410535438),(1198,125358889861273),(1199,13960339601),(1200,563003285641297949),(1201,29319698112917294823981078),(1202,9298276030116244635762),(1203,436899196801646618),(1204,32989308600346),(1205,102816619479154),(1206,871584748658467005220858331168),(1207,3383611),(1208,4543774787472882829974632714567816),(1209,127006076756083),(1210,3481959),(1211,16174932113),(1212,2213825487468602064910),(1213,1058466873409683663),(1214,12282380345),(1215,614090803705735665615608791154),(1216,120960977551474),(1218,8412692695292820635790),(1219,11142297321521979711530),(1220,12349530287),(1221,846779546565165170),(1222,1080983767806124125),(1223,14508844018487257410519054),(1224,131951864815675),(1225,13208693013371295645766),(1226,10551947470165694996494),(1227,37783138157505163081015310),(1228,8412701699742960402574),(1229,11142315338119512449038),(1230,123155906691105),(1231,127558852591791),(1233,1396182408629731366),(1234,1720409),(1235,102816686727282),(1236,1441220604195176496),(1237,9298276030114432434290),(1238,9150666008039900545056),(1239,14630903923),(1240,2629947),(1241,37782510797050629058805791),(1242,37783396411922746918273056),(1243,1044962122311065775),(1244,4612095878432226017311),(1245,16926990841650492131713038),(1246,37783211944482009621430304),(1247,15089733922307694649371),(1248,517946946456313882),(1249,9298276037806315470904),(1250,3449143),(1252,37783211944481457986469920),(1253,37783396492986987569217565),(1254,623996741465770981068261556284),(1255,12322861933837510909966),(1256,3416379),(1257,124259378307186),(1258,87421711761561),(1259,8412728729038447321295),(1260,127007553347786),(1261,1139531116141191322),(1262,3481903),(1263,1693419988130242616),(1264,125358218535071),(1265,11031603344631304355874),(1266,12684034080),(1267,37783174879837282938126358),(1268,1121516167875862643),(1269,7140032177226632345236223594078240),(1270,2547999),(1271,66527433523256),(1272,127005875388591),(1273,9335079442422691348680),(1274,3416445),(1275,1058470171944542378),(1276,1117015865104793657),(1277,113811198828698),(1278,14315123807345938333762),(1279,1135006073687965820),(1280,15369388146),(1281,563003285641101341),(1282,409860003831472150),(1283,287),(1284,120409073901710),(1285,347),(1286,124259512262770),(1287,2213825487468333629454),(1288,127006143864946),(1289,3416411),(1290,127007553347726),(1291,1085494517078286505),(1292,1044962120432017583),(1293,102266863665267),(1294,10551893412126692392977),(1295,15503917257),(1296,1040451924406165709),(1297,8633787858466026315806),(1298,11745353882),(1299,8634112177563386011744),(1300,71032804604059206840533146),(1301,66196252509633430609363084),(1302,2454453842597533747582325095989266),(1303,1135030266030686301),(1304,1135039063399211180),(1305,19949416053143706691321866),(1306,1121520566123569266),(1307,120410080493651),(1308,986391134678106271),(1309,3383667),(1310,15302516878),(1311,9150566931048664883227),(1312,9297807598024261525520),(1313,4612208486565724749856),(1314,70730204155700334916419614),(1315,3039543),(1316,76171477238698530483658866),(1317,102816753819802),(1318,11745362079),(1319,247607957310063223078939590666),(1320,1135039055613829235),(1321,264949393987766175309473579026),(1323,13872496542212319518776),(1324,13872496542762679066649),(1325,9298275992726473170974),(1326,76171477031524700146016371),(1327,11812593834),(1328,11142315338119445266446),(1329,1053944579131490446),(1330,1099002566443196530),(1331,136349642858551),(1332,517286689366230118061172669833153459150879),(1333,9150639005139001606187),(1334,13651540942794041221170),(1335,1085494518957351078),(1336,810742502202261534),(1337,12282380463),(1338,1058466321506099314),(1340,1085492868750647503),(1341,1053962173465026702),(1342,8338770595064497520754),(1343,13208332681418425950255),(1344,37783211921946417352228890),(1345,13892845727),(1346,8670816494190054449266),(1347,128107802738802),(1348,11806461172968749006865),(1349,1139543212648317098),(1350,127008895525006),(1351,132506655146159),(1352,125359023669362),(1353,1008925627032780833),(1354,1058448728581857422),(1355,9297870661063897899023),(1356,127005942538415),(1358,9298176929482153582706),(1359,381),(1360,842269349196808334),(1361,96218677321870),(1362,3416427),(1363,102816753819818),(1364,101716571013289),(1365,1441220608355901472),(1366,10671562897),(1367,1745103),(1368,139102919499930),(1369,837765749569536142),(1370,833262149740863630),(1371,1950089428668301334),(1372,9298086821201158496334),(1373,131951059410991),(1374,1135043460707532914),(1375,109413890711667),(1376,15101190345),(1377,1058471271858921586),(1378,3652689537967054798858),(1379,1080987069696835665),(1380,1026944424931451080),(1381,12986944727088460570656),(1382,1720487),(1383,125359158345932),(1384,9298276030114566692978),(1385,1666447868322136114),(1386,1769639),(1387,1720521),(1388,9335110950026084720754),(1389,1171545),(1390,15101239494),(1391,125359426838732),(1392,1720527),(1393,123155504037921),(1394,136351858401432),(1395,2454453842597533747582325095989275),(1396,123615100178952994213257226),(1397,1085491219147604166),(1398,37783396411922744837668895),(1399,11437526324480443850790),(1400,68916852234211894783967389),(1401,29319698112917294823981070),(1402,842273747041992818),(1403,1058470170803519662),(1404,6936818046562150465651),(1405,1135026963334570077),(1406,34712057819312087065533747433496526225899220492322),(1407,1139539913039519898),(1408,125358017396889),(1409,1135009371148189728),(1410,6936818044912748806259),(1411,1058466322915647686),(1412,6715263390866586460175),(1413,8154384215269987958920),(1414,481917599077490714),(1415,846779546565034098),(1416,1058466323519627465),(1417,74960116142587303669530654),(1418,481935743771099215),(1419,563003285842837578),(1420,8634067138824709456076),(1421,819742001720664094),(1422,1441220603993653277),(1423,12765709902292852555850),(1424,102816619290738),(1425,842274297670262939),(1426,8412665670396320243912),(1427,936845490254913676),(1428,15503868111),(1429,12765709902292852490266),(1430,9150638968851158327395),(1431,29319845736440270149648410),(1432,1139539913509396685),(1433,1139539913509298381),(1434,87421443252366),(1435,1117024664621359281),(1436,109413957820530),(1437,986375740105891982),(1438,29319698112943136233275424),(1439,1085494518957400233),(1440,12987052816778052313120),(1441,14697775193),(1442,129208120057970),(1443,1080966172868272179),(1444,1747464832456163372),(1445,344403642784541989143871934271339628847118),(1446,12282306713),(1447,563003285842886688),(1448,828750302635262097),(1449,15571149026),(1450,15503941746),(1451,27506087995559712257204238),(1452,3758489632),(1453,10551749296938616569873),(1454,747786514375157185341655736334),(1455,13960339658),(1456,1810645),(1457,13356171447),(1458,10738720913),(1460,12282372265),(1461,1008919576832491553),(1462,8671010171516301705330),(1463,96722330548270654896406560),(1464,30789479899153),(1465,86871888822305),(1466,94904624852840169098043423),(1467,7969930276536218427532),(1468,132503701938349),(1469,1058466873409683661),(1470,10551893412126692425745),(1471,102266863738995),(1473,132506923425997),(1474,127558852616358),(1475,371),(1476,8375664079363223412878),(1477,463901001343385614),(1478,11806974655902626807840),(1479,14295441522),(1480,1139513522008703133),(1481,12281389107),(1482,63779392602162),(1483,14698012786),(1484,14315123789751940145186),(1485,68723436552224),(1486,1892562),(1487,4026990624),(1488,118753430560794),(1489,12987070831177367224352),(1490,131953543487662),(1491,4243233067197262110767),(1492,990463861641951598581708652594),(1493,1008919575892967457),(1494,2069053383902744706180982057000994),(1495,9298240006267967471818),(1497,32947139672586426409041964),(1499,31738066224962816346259490),(1500,123705729687694),(1501,120402764980251),(1502,15101214873),(1503,76171182131347190535807180),(1504,58830449360938),(1505,544757697290793403921059741836),(1506,1720463),(1507,901329760961706433388141428779),(1508,2312442300355490579888528234397719),(1509,113652309244507546731610184),(1510,9335137998015013806255),(1512,1666456664415027250),(1513,131951999811617),(1514,9298140877039728304144),(1515,96723215838844014482128951),(1516,1017937225542475890),(1518,335),(1520,123155906789409),(1521,1801502528748806162),(1522,132506655146185),(1523,1378133375638200343),(1524,131951999328289),(1525,15503999159),(1526,563003285842821152),(1527,1892568),(1529,1085496717980950733),(1530,7564079388915934544008),(1531,120960977158219),(1532,68726725247035),(1533,9150566928848098377817),(1534,1026942225773822109),(1535,262473513392659557448776220682),(1536,563003285104230429),(1539,1053965467771551777),(1540,1085496717980852429),(1541,136904500256972),(1542,8670987640872774353070),(1543,1441220604195176480),(1544,9187528014428624052377),(1545,1441220604195110944),(1548,15101116569),(1549,1085463728604979342),(1552,130306826453197),(1553,960738189015586722443776229393),(1555,53199119357155448965939336),(1557,15369625702),(1558,1058466323519676623),(1559,108203104088588605979025455),(1563,8412701696994047139994),(1564,13651153627726985224245),(1565,76473708738656327737770163),(1566,15503843417),(1567,129207314809039),(1568,8117553796211801309340),(1569,14020088512500852293692),(1570,136355080093864),(1571,1135020366264647741),(1572,13208413748962376736809),(1573,282280554205729115229634494482),(1574,13892837530),(1576,517249969341432039186687935647780430217282),(1577,1441184320109928477),(1578,1058460275534569670),(1579,131953946189999),(1580,163425616602537183590800834570),(1581,1630397080533745738),(1582,68722698215453),(1583,1116994974383554617),(1584,136351656902713),(1585,11437499272096421175334),(1586,15100985398),(1587,16980033590),(1588,14942272563556993196059),(1589,1026944424931295389),(1590,1441184319908610073),(1591,14905419600110645796898),(1592,102816485294234),(1593,13651153631026661310546),(1594,1139531114798727325),(1596,132503365746742),(1597,14020088512500852293691),(1598,1085463728873414798),(1602,282280555164959807612756787240),(1605,936862535235526815),(1608,8670987648019868377263),(1609,9150404814659709632569),(1610,1769615),(1611,1080983769818849307),(1612,1040428282691272873),(1613,6369300612288459218998474782474287),(1614,136902486712486),(1615,16979836958),(1616,1908937),(1617,114363102478481),(1618,100617260703897),(1619,32947139713105627036581922),(1620,8043618172539943247899),(1622,13651113095330338922551),(1623,1950085030084952078),(1624,63140865388218089501526482497327923234),(1626,517946396431958042),(1627,1053962723422486682),(1628,199027308986435),(1629,13355966618),(1630,122105197404644304371384354),(1632,8634112154473641828406),(1633,127007485984943),(1635,96768768680081),(1637,1026944424327389329),(1638,1085496717980590253),(1639,8892141388778314014750),(1642,96768768688143),(1643,53332488683545),(1644,12765628834750780792858),(1645,1085492868750647441),(1646,990912328639144093),(1647,1117024664621359272),(1648,13355929156955920621615),(1649,9298140884736309698590),(1650,1085496716705767622),(1652,1026944424931451097),(1653,132501755133982),(1654,2028436574840827119644608366379039),(1655,7600878300365559554063),(1656,74961665934843113161072789),(1657,28723388447),(1659,136123914096138964260731154650880610000906),(1660,16711606441),(1664,120406858768467),(1665,13208386729564038815782),(1666,8670996655768945770638),(1667,2535548817784198423396314847182882),(1668,9298086833846011830353),(1669,7600761199081552486428),(1670,32947139713105627372126242),(1671,8707921672960638042284),(1673,1116991675178483832),(1674,13355924648408021327914),(1676,1026944424931434653),(1677,1139531115805499549),(1679,124806650757288),(1680,8412557571359201657000),(1682,9150404784419448447030),(1683,8412728727938801459403),(1685,990912328102273181),(1687,120411020419227),(1688,1026923531727200428),(1689,15571148966),(1690,247725469376651278),(1691,12349530255),(1692,120410617364555),(1693,8523422685585540047020),(1694,554660008236435892330417995916),(1695,111833718681875605451677746),(1696,12322780866295170981919),(1697,8375664084311025746090),(1699,1139513522210095258),(1700,1085492866602901679),(1701,409871001766641678),(1702,596756014607177867081553363110),(1704,927827290380279867),(1705,8265123242997524987979),(1706,67706708771828323725033504),(1707,481918149437284378),(1708,123155906756641),(1710,1035926881885814886),(1711,9150620988537844391975),(1715,411077715929231053555777641852316439298066),(1719,11807051246232075108384),(1720,1441184869798633497),(1721,8265069173412978876431),(1723,9298167939323516395550),(1724,1080965627274182828),(1725,1085496717980688557),(1726,125909115060257),(1727,1008926173902356513),(1728,96768768680078),(1730,122408351372412926619615298),(1731,1441218407722090521),(1732,702640715096104976),(1735,747805852612901954708832616486),(1736,123315045737123898500644930),(1737,15503655095),(1738,1062978719843836079),(1741,13893189713),(1742,1053956124741918895),(1743,101167352119471),(1744,113811735838895),(1745,409860003831472142),(1746,14351864159359312584731),(1747,10884029392041627942946),(1748,108816532174561988472799270),(1749,31738066224962816346284066),(1751,117570471175457090184601610),(1752,113813212414094),(1753,213862125977699),(1754,2535585955985303143781221217329166),(1755,549957784193497929607120731413282958934050),(1756,122406174417886809864421391),(1757,129206173704365),(1759,123323642009937538569273382),(1760,59485386955573298366970991795922845730),(1761,86441553765684210439553055),(1762,2028404384168196360188290884845583),(1765,34456821090472030252523530),(1766,9298276025712023183453),(1770,125358554341521),(1771,113811266068646),(1772,299616551934913580619228512281),(1773,1441218403963764753),(1774,1441182120080048145),(1775,14020088509750865256508),(1776,1040456873416491215),(1778,14955417426364607916704153666395979791),(1779,76169927396920719559032864),(1780,8043600154838469697559),(1781,931007081019835655304376189044),(1782,544999332492271641),(1783,8043708259925788049435),(1784,129204428857517),(1785,1085492866602901649),(1786,15369650290),(1787,96723215973965194959642656),(1788,436899746691670033),(1789,1116992773749678110),(1790,136355549462585),(1792,11806479223651947700256),(1793,792356586586802898517040226336),(1794,9298140911124588765262),(1795,206716307021912),(1796,12282282041),(1797,1080977163420950543),(1798,1080977170870165519),(1799,11807051246232075173920),(1801,8043618185727237677083),(1802,10552181678238582693913),(1805,138550948626493),(1806,128658095661223),(1807,1117005969499996217),(1808,1135043453861175351),(1810,539769061058762446553242501160),(1811,72538648572195291275821096),(1813,9150639005135377129515),(1814,1080992565912002603),(1815,708177872841491411418101317646),(1816,7600896314764337471503),(1817,131951596675105),(1819,131953476337832),(1820,9150512885652569923662),(1821,9150422813660022513722),(1822,128657491878030),(1823,9298275989428407902297),(1824,9298275991627162722397),(1825,9298086840441269624910),(1826,981863889644167215),(1827,1135039057962475613),(1828,9298140900131283918875),(1829,66498484090639526938230929),(1832,1117024664487215311),(1836,10671595665),(1837,9298212957725321977899),(1838,1080959577744703520),(1840,96217939026073),(1841,15503917263),(1842,1117015867118993560),(1843,8276094665860160089353458796740640),(1844,262473513392673069347169959946),(1845,8670987648569691291822),(1846,52174349017582079009859655311515041832),(1848,1116979579207491614),(1849,8855328947281171587153),(1850,101167351988383),(1852,9150512881256066572303),(1854,9298212923639857995875),(1855,9150593952648576835612),(1857,11584825526706189361181),(1859,15975362285431414972430),(1860,729171),(1863,136904701304985),(1864,50031738830877),(1865,96217938993297),(1866,103910358843423),(1867,1080952431926452248),(1868,1117015862554853409),(1870,1139531116342124698),(1871,1035914782559707169),(1872,3800385095994014294027),(1873,203417369329699),(1876,856725236946700783730016108570),(1878,109412029908202684592807978),(1879,4612167936026800947247),(1881,1085481322938507406),(1882,136355616096376),(1883,8634112156672665083962),(1884,15100797073),(1885,8634058125026035843231),(1886,981903478506119324),(1887,851280947035127974),(1889,91277847448039477437923375),(1890,11806479223651947511833),(1891,136901480038553),(1892,8670996655769617293516),(1893,11437526317883373985814),(1894,16617236411973846406574652797659201545),(1895,1837534625711849512),(1896,14905446625006609326090),(1897,131951999713313),(1899,1072086299601811589398001868817),(1901,1135033560404377661),(1902,1080959577744670752),(1903,131956429013025),(1905,30225580672271335360290833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8425686671925 0x12b60bf818102f6 0x1cea28fc2bf1311 0x242452e85251d12) (w 0x5ec0bf89ff0cce 0x357429d851f0302 0x23f42568887136e 0x155c2aa85531b2a)) (q (w 0x12b60c0817f02f6 0x13945db84bb14e1 0x30ac40a862d118e 0xc94190894b0fe6) (w 0x1b7c2468489064e 0x195c29287a30cb6 0x5fc0c0817b10a2 0x242449688e9099e))) (q (q (w 0x1eba25dc3b111f2 0x13943aa8d7d079a 0x252c3f988150c5a 0x120c19383250642) (w 0x1e8c3d6865b091a 0x242452e84bb0a4a 0x133c45988510cce 0x24b447484a511b2)) (q (w 0x6040bf817b13fe 0x1d3c40b43cd895a 0x133c3d186a9067a 0xd8c33389090892) (w 0xf3449688e911b2 0x5fc0bd89ff094a 0xefc6cd433d8302 0x35f458a88c70f5e)))) (q (q (q (w 0x165c6ca820b11fa 0x95c21b86671212 0xcf45008df514ca 0x154c25288d9099e) (w 0x23a42ab83610ab2 0x5fc0bd89ff125a 0x35f4609433d8302 0x8ac119823500c2)) (q (w 0x17d43958709038e 0x5fc0bd89ff125a 0x67c19e889f0302 0x604500825704ee) (w 0x29cc4434277867a 0x1324395881d04ae 0xc5c28688d90f46 0x221a1b1c92d11d2))) (q (q (w 0x10dc1318b191b3a 0x23f429d873b0bd2 0x23641b181c70b5e 0x196c28684c90f0a) (w 0x154c13b8a5d0f46 0x24b4474855706c2 0x27fc19e889f062e 0x24240c0817f02f6)) (q (w 0x10dc26242778cce 0x132439d8bc111b2 0x29743d1853b0a1a 0x355c12b80c50bee) (w 0x343c47e886703a2 0x15642a982770762 0xc5c49688e90aae 0x5ec4ff833d113e))))) (q (q (q (q (w 0x199c484818102fe 0x5ec5a988f882f7 0x5ee33185530aaa 0x5fe17084a30525) (w 0x24920bdc17b1201 0x36439f41818cc2 0x2f5424342779282 0x198c420433d8f96)) (q (w 0x5ec3b7840686c3 0xf360e88b8a86c7 0xd7c2798449002d 0x195c49a8cae894b) (w 0x5ec1b244ad92b2 0x12ee0bd895c86cb 0x107a262c17b09d9 0x5ec580441f82f6))) (q (q (w 0x147e0bd8ade89db 0x26122a9c17b1649 0x5ec0c1455582f6 0x155e0bd8c0a8307) (w 0x2ff22acc17b125d 0x5ec4bf457182f6 0x165e0bd8a3c8ae7 0x2a322d7c17b13c1)) (q (w 0x5ec4cc470382f6 0x1dbe0bd89f28e7f 0x11ca1f9c17b07e5 0x5ec665447382f6) (w 0x1e660bd89d68f23 0x34823cfc17b14f1 0x5ec56747cf82f6 0x20560bd8d3a8fe7)))) (q (q (q (w 0x2a4240bc17b1a61 0x5ec561481d82f6 0x217e0bd8c3690a3 0x126237bc17b0ded) (w 0x5ec514449982f6 0x227e0bd8d26910f 0x1eaa31fc17b0c7d 0x5ec6f947ab82f6)) (q (w 0x1dc60bd87709167 0x3462463c17b1591 0x5ec63548d982f6 0x23e60bd8cda91d3) (w 0x2bc247ec17b1695 0x5ec0ff490182f6 0x10760bd841c83ff 0x37522e3c17b0b8d))) (q (q (w 0x5ec6a6490982f6 0x1a60bd8068925b 0x3522497c17b1bc1 0x5ec682493582f6) (w 0x10060bd840092bb 0x3b224bfc17b16d9 0x5ec00f498382f6 0x20d60bd8834803f)) (q (w 0x33a2219c17b0865 0x614436417b82f6 0x2b476680ae90db 0x15143eb49858796) (w 0x5f416d88169333 0x26de1538b589343 0x271e1a6834f18e5 0xd2c1d881d11781)))))) (q (q (q (q (q (w 0xff24ebc895069e 0x2f0439781c719aa 0xd3c1a583490d52 0x27ce33388bc93c3) (w 0x27ca500c663117d 0xff41fb806f0f7e 0xd2c1a486a90e5e 0x278411a824b0f8a)) (q (w 0x1efc098812c80df 0x10410c8667117a 0x1cbc6a083fd1056 0xd2c1a486a91782) (w 0x22b403783b1069e 0x1bd443689a280df 0x24d466143fd8cae 0xd04323862c90db))) (q (q (w 0xb1c1fe82170af2 0x2a9445e89a31972 0x199c38487950dea 0x17d432b865f1782) (w 0x1bc2ca834f0696 0x198c45f886d0762 0xd06037825704e6 0x22c21fec5571cc5)) (q (w 0xb1c33583071d2a 0x71c4158667117a 0x21b61a5834f1782 0x22fc4578b171161) (w 0x198c51c89e18cd6 0xd2c5e081c710da 0xd061a0834d069e 0x19466185dd1429)))) (q (q (q (w 0x1e5461e862e8bbb 0xb1c2ff89c71476 0x199c33188bd117e 0x22ba1a0c34100de) (w 0x504510804116ae 0x12ec458841b1b62 0xde41a6834b093a 0x18c445e441b9cc6)) (q (w 0x1acc3338bb71296 0x25243e28259047a 0x10402f8d3509f6 0x275c2ad83511092) (w 0x1fa41628e630902 0x1bc1a088950836 0x32c01e880a80bf 0x109c4b18169018a))) (q (q (w 0x101c233846b0816 0x22c402f85551b62 0x45c731848106f2 0x106c3f48139014a) (w 0xf60378341112a 0x22bc01e889f15d5 0x1fa409c80a504ee 0x22541a6834b0836)) (q (w 0x1bc73183790682 0xf42d7882a807b 0xf6037834113ae 0x350202fcc2d0ded) (w 0x2fcc41a406f97ba 0xd2403741698a86 0xde402f406f8696 0x22b202fc3b91cc6))))) (q (q (q (q (w 0x198c4f0427780de 0x22dc1a6834b02d2 0x17fc39d403d807a 0x198c45e88bf0683) (w 0xd341a7803d0cce 0xd341a78340807b 0xd341a58b1e8683 0x2c5c28388ae86a3)) (q (w 0x22c41a6834b0902 0x106e33188bf0cd6 0x12a445984110f89 0x16944568c710bbe) (w 0x131c1c889650b56 0x15c42778a870d0a 0xd2466e80e70992 0x1fa21c8c4470696))) (q (q (w 0x20ac0a780e513aa 0x225418b8511173e 0xd2c58b88af0722 0x22fc4b0880b069a) (w 0x19ac45886670836 0x111c55e414f8cc6 0x151458b88af0723 0x199c1a6834b029e)) (q (w 0x198c45f866b1162 0x22f445f82c70682 0x22e401e86670cc6 0x398c4e9892e807b) (w 0xdec2aa43418a86 0x1942cb441b80ca 0x12a6330880488d7 0x147a277cb870bd9)))) (q (q (q (w 0x19ac45c41bf837e 0x16be2238ae08aab 0x22f43f482d5029d 0x141c1db85570976) (w 0x1e20a7c9811172 0xf541ed87c51166 0xef45068723000e 0x1514240847f115a)) (q (w 0x2e5c5ce850715c2 0x22e441585551162 0x111c26080c51302 0x13cc075414f829e) (w 0x2b3440e896b0fe6 0x53c223803d10fa 0xafc4b08a00829f 0x3942408b631016))) (q (q (w 0x53c40e850708fe 0x22c401e887d088e 0x18ca0a7c8b90aaa 0x92411843bd81d2) (w 0x22fc505835087ab 0x22c40a788af0cc6 0x2cf20a7c8b90cd6 0x5543e2841115b6)) (q (w 0xd2409781290262 0x21c423e43518696 0x286c342cacd001a 0x53c07280e30fd3) (w 0xd4441ac03d10fa 0x218c11d858e86a3 0x1041a888ad00ce 0x5543e28131025e))))))) (q (q (q (q (q (q (w 0xf443e88350252 0xd3c27743519162 0x95c1a6c14f069a 0xc9c50088b88f8b) (w 0x1f1415b82bf173e 0x21f41a8880b0292 0x3a0a1a8c8b1007a 0x1d7c4c947c5862a)) (q (w 0x22d41a6865b04ae 0xf443e834f0692 0x202e0208702869f 0x154e1db85530981) (w 0x1be1a8806f1055 0x20d6731855913b1 0x694437805f0735 0x1bc456807317de))) (q (q (w 0xd3c0a7803d10fa 0x212643b814e80df 0xd2c1a480511a95 0x1bc45783511056) (w 0xd2442488ac8693 0x21ac43e406f80de 0x1bc2a4834f007a 0xd444158277029e)) (q (w 0xd3412b89f080df 0x218c1a7803d10fa 0x18fc4ec403d80de 0xf62aa803c80df) (w 0x53e4d08cf90305 0x19ac2a186f908f9 0xdd41b242778cd2 0x9de1bf82768693)))) (q (q (q (w 0xd2e02680d70241 0xf521a6c03d15d1 0x5540964197832e 0x2c9c1038252869f) (w 0x318411a810c86a3 0x26bc0018b2100fe 0x5dc19b81bd01ce 0x854187835102f2)) (q (w 0x19940b1849b006e 0x2e9459341778cd6 0x58c33581771786 0x58e01b835f042a) (w 0x5de23484fd0cb9 0xcbc0c1819912d5 0x251a0ccc98b0656 0x8ac02082351c12))) (q (q (w 0x6f60d081e30d72 0x2eda19bcebf060d 0xd46318862f0c06 0x2efc1dc83ff187d) (w 0x8dc11c868086bf 0x217c1db836487ab 0x2e740d283930886 0x2d84260439397de)) (q (w 0x15409743ff8886 0x12de25b87f288d3 0x165a27ec0410b2d 0x119c732455580c6) (w 0x5443df446788f2 0x18fe491888d0faa 0x1be60fc82390ef5 0x23ca3f9c1430ea1))))) (q (q (q (q (w 0x224a415c9f913de 0xac26783e50b42 0x238c2d088808057 0x2672015c82b0056) (w 0xac0988bf5025a 0x15cc2e186290746 0x198c13b89550af2 0x10dc22386390ae6)) (q (w 0x1c5c23f81a5000a 0x2d14240897f12aa 0x150c5f7837f01f2 0x142426888de8057) (w 0x248c70088a484ef 0x11fa2b9c925111a 0x2fbc1bf856f0be6 0x170e6fe8b9e8b43))) (q (q (w 0x5b44db88850355 0x195c37e80510446 0x18a601e86b713ba 0x18e601e804f0cdd) (w 0xf447880271b5d 0xbb418388a48e2f 0x18e411282ed838e 0x95c04482811732)) (q (w 0x37f415782ab0f7e 0x215c446858b1246 0x196c4e288cd11fe 0x170c18786b713ba) (w 0x95c18782ec9057 0xf8c4c688ee85db 0x282409688df02ba 0x94010834f0bc2)))) (q (q (q (w 0x1741768b8b0cde 0x197c5098edd1222 0x162c6fe82af0112 0x271428982811732) (w 0x1efc47f85c30cb6 0x215c491888d042a 0x9c09042ed807a 0x20ec6d78db9044a)) (q (w 0xa045cc8c6f05da 0x1a2428982af0112 0x170c3df89c513ba 0x162c32d86b70d52) (w 0x223442b88ff042a 0xbb601e8dfd1246 0x2aec1a7c0590e05 0xbb4491888d0f7e))) (q (q (w 0x158c1c1862a8a27 0x15142fd45638af6 0xcc6198830a8af7 0xfde23a851b07ed) (w 0x1c6223ac50b173d 0x1a24207834b1b5e 0xf435486ef0a12 0x1c641c1859e8c57)) (q (w 0x41a1c1c03d0a36 0x2e122cfc2ad13da 0x71c5c848499942 0x249458a8bc1131a) (w 0x218e46f83ab162e 0x1adc58a87730c89 0x37f449289230c26 0x218c47786650936)))))) (q (q (q (q (q (w 0xeac2d0856f0a72 0xac48c8a1111be 0x11fc21b8bef0902 0xb2c4f7464586fe) (w 0x126c24e89230ff2 0x144a165c481111a 0x13ea09fc7d5027e 0x4fc25187f91576)) (q (w 0x20ec2bc82cb11de 0x2403183b10aea 0x1c0c484804100ca 0x11fc2228645119a) (w 0x28441bf888d17de 0x398c2518e50827f 0xdfc0d28c9c8597 0x19162f08b9e89f7))) (q (q (w 0x25a434482190c39 0x229441d86a91206 0x218e5e985e11036 0x20ea436c76b0afd) (w 0x37144ac487d814a 0xf435b89dd14c2 0x227e29d8918912b 0x49e0ac805d024d)) (q (w 0x2492456c43717a1 0x2f1c68a48af8cca 0xf452948b18756 0x7f601e81fc9167) (w 0x233bc03d0ced 0xf433e4001807a 0x19fe01e867e8cfb 0xd5a271c03d09c5)))) (q (q (q (w 0xf438f4357807a 0x22d601e89fc8e3f 0x19ba390c03d0e41 0xf4339466f807a) (w 0x22de01e8c508ce7 0x31a23c7c03d0f1d 0xf44df48b9807a 0x22fe01e8a32917b)) (q (w 0x1d520c4c03d0311 0xf45d94755807a 0x242601e8d849207 0x3642497c03d1acd) (w 0xf46dc4949807a 0x258e01e8dae92ab 0x36924b2c03d149d 0xf426e498b807a))) (q (q (w 0x264e01e8afc89bb 0x1932070c03d01c1 0xf46e5464d807a 0x271e01e8de4937f) (w 0x12120d5c03d0355 0xf40404485807a 0xa1601e82848103 0x33b24e9c03d19ed)) (q (w 0xf424849d7807a 0x14e01e80528923 0x3b8a4f0c03d1ccd 0xf443049ed807a) (w 0x27c601e8ed690c3 0x3162401c03d1005 0xf404949f3807a 0x1db601e876c8127))))) (q (q (q (q (w 0x97a325c03d0c95 0xf43fd425f807a 0x27f601e8d068ff7 0x46a38cc03d0e31) (w 0xf43d8411b807a 0x138601e84e08f63 0x60201ec03d1309 0x6bc1204181969e)) (q (w 0x2adc32b49858b76 0x280644683b10b16 0x2d6414081f50481 0x20ec09c8a1d1ae2) (w 0x28040c6818b0416 0x215c47f82af055a 0x1aa434488cd1222 0x195c37a85f50e12))) (q (q (w 0x20aa500c88d058a 0x206c0a18e0f0c22 0x95c29c845b0bee 0x2dc415585690faa) (w 0xd9c10583b10b16 0x2804052847d1076 0x1c244468911058a 0x1d7c32b86f50bea)) (q (w 0x3d409146118cb6 0x1abc34e8749015a 0x29449c81330d66 0x38da07ac141058a) (w 0xec41218247141a 0xedc7068d3d0a8a 0x1dbc3ea88fd07b6 0x249439184f10866)))) (q (q (q (w 0x2584466836706fe 0x12ec6fe8ae108fe 0x3d43fc835d085e 0x207406280e71036) (w 0x2e5c47781170282 0x25ac44685070902 0x20ea07ac447159a 0x3d65cb80f51412)) (q (w 0x4ce260817b0a0d 0x2f641bf88510a89 0x111c07a850708fe 0xab4105887c81eb) (w 0x17dc44682570de2 0x184c4e285fd14ca 0xb5424085450cb6 0x116c40d42439222))) (q (q (w 0x4e40a184e71076 0xc943aa43db8ff2 0x184c5cf860b0c12 0x2444332892513de) (w 0xf0c24088570056 0x126c49182d50a3e 0xf6e24e83db0ff2 0x3d409f82431245)) (q (w 0xf6c24e87f90936 0x2ce41bd86108487 0xec411a823087b7 0x248c41587bf0867) (w 0x3444686690bfb 0x4fc64a8b3906f6 0x1826121847d01ea 0x1f543f181451035)))))))) (q (q (q (q (q (q (q (w 0x4c429b87911da6 0x5141bd8016828b 0x11f423c84450c12 0x20ea0a2c0f50486) (w 0x1404719814109ca 0x258c37e424391de 0xec441d895b1732 0xda41f686b9166a)) (q (w 0x133c5f689190512 0xfdc49283ad0756 0x215c47f81810cc2 0x233412188ef11be) (w 0x1aa43a1872f1222 0x195c389865f13ea 0x22343fc85fd01ea 0x325459c800d07b6))) (q (q (w 0xd9c21b837b027e 0x90c07a847d08f2 0xfb40904369828a 0x19bc0698953075b) (w 0x1c6422d883b0696 0x2b1c207881b0d12 0x1bbc13b86a90a12 0xda4240885711fe)) (q (w 0x90c47780f511be 0xec213bc8cd028a 0x4fc55782ed0836 0x60413b83e901ee) (w 0x23bc12183690902 0x3d607a88df028a 0x82209fc1171951 0xa24637414582fa)))) (q (q (q (w 0xd1417882208303 0x1c4c36f81210413 0x9de35486570d12 0x290a176c23510f1) (w 0x380448e42f189be 0xda648f888b1146 0x20c44008c011081 0xfde13282b087b7)) (q (w 0x2eda20dcd09023d 0x111c260445b83ea 0x99433788b48a03 0x2fd22fec2ad14ae) (w 0x7cc45f46098022 0x166e1d58d150b36 0x184611d80490441 0x1a7668189750d6d))) (q (q (w 0x3dc31980c511e1 0x28442a246f19156 0x233c4ff81e110fb 0x269c17082d905ba) (w 0x4e41cb87ff0332 0xec247ec275022e 0x22ac55381e30de2 0xec402880f68de3)) (q (w 0x24e60908041152a 0x81c1a187090d5e 0x1bc44ff8a85061e 0x3144b581b7057e) (w 0x2a12378c8ab0c66 0x335a4f2c2bf13ca 0x27fc16c87ff1c7e 0xef40718a2f13ca))))) (q (q (q (q (w 0x25ac0db86f11082 0x6de28c88ab0c66 0xef6455887d1491 0x146647a866b1249) (w 0x121a0dbc3bd036e 0x102c0ae88f5145e 0x283a03cc07900ea 0x1e43ed823b0092)) (q (w 0x25ac1d88005030a 0x1cc59088d3152a 0x1e60cc82751472 0x21020aec0510761) (w 0x1abc3a780791272 0x3141a187090e22 0x2a1457a830f040e 0x299203cc20303c2))) (q (q (w 0x25ac70e8b390c6e 0xb7c16d89ff00f2 0x269c15f82eb036e 0x1ffc5dc88f480f3) (w 0x20840a181491642 0x23f4420863301c6 0x1841d8407980f2 0x6bc0f68c4a8287)) (q (w 0x20ec19a88de8293 0x19e20ccc925114a 0x21e45ac832505a6 0x6de2fa87091556) (w 0xeea19ac0571835 0x19a46dd859306b2 0x15d43358b690382 0x78c590822b0a8e)))) (q (q (q (w 0x194005819f1922 0x164e60c813c877b 0xafc2c981991199 0xef43358d370cca) (w 0x19403080570016 0x1f6a1decb970333 0x286c1de4593981e 0xcdc0c143bd833e)) (q (w 0x67c24f8193125a 0x3140de883a866f 0x214402830b0a8e 0x60c4808665040e) (w 0x190459080611552 0x8ac02b8199066e 0x34dc0cf83bd03c6 0xaec0dd818280c3))) (q (q (w 0xa3453941998462 0xaec0cf8ab30332 0x1860cf80610d72 0x160a0ccc86510c5) (w 0x39843fc41bd875e 0x258c337883b0146 0x22942f083110cf2 0xbda19bc85711fe)) (q (w 0x1b721dec2f5004e 0x14b22c1c6fb054a 0x14ec18989750f0a 0x21e435b865b16b2) (w 0x23fc48c87bf1736 0x1334040463790ae 0x2b4091811f0716 0x1bcc34f874f015e)))))) (q (q (q (q (q (w 0x26ec156859f0042 0xf2040c0a50276 0x41c091811f01ae 0x4ec34f86890e9e) (w 0x1794597403d814a 0xd5c13680d7099a 0x1a5434b86e30cde 0xe3c041845d012e)) (q (w 0xa0c09d80af015a 0xe242fe89be8107 0x48c08f80d7099a 0x1a843578753020e) (w 0x18c414180830d36 0xf43cd86f314b2 0x123409d80a50102 0x2063378678807b))) (q (q (w 0x20a2041ce930761 0x97c2cc40978282 0xc9c0498878815b 0x2be2db85988127) (w 0x260a09dc6f50cad 0x22320a0ce630d1a 0x43c54c425f968e 0x1d844d883ea821f)) (q (w 0x2d044b187188507 0x242c344874f0696 0x1f9a1c4c4cf10ba 0xe2e4548e3b1bb2) (w 0x10341fc83c70f5d 0x19ba1c7c6a90e5e 0xa041a143c781a6 0xec222ec269059a)))) (q (q (q (w 0x1d4a246cc6f1532 0x28641d844cd93e2 0x15de2bb88de8bcb 0x2504054c6730151) (w 0x133c3d645fd8696 0x18ac24188b48d1b 0x1aa4344834b12c6 0xc4c0d482408d2b)) (q (w 0xfac3df89a30622 0x1a6e00882968d2f 0x17e234fc5ff1bd9 0x22aa146c299051a) (w 0x259214cc8a90d3e 0xbdc4b481c9039e 0x1c9234fc6570d16 0x7cc2de46a18ce6))) (q (q (w 0x27c341847883e7 0x662508018813f 0xa52341c90902e9 0x3a1c32b42958ae2) (w 0x141a378c8ed1136 0x308425d47198976 0x1122392c507088e 0x54447a444988ca)) (q (w 0x17c410841518fb6 0x3252108c0b50306 0x1c541b644658946 0x4341c2828b03de) (w 0x5b40c389ef0c26 0x381c1118221058e 0x1cbc3ca86df07f6 0x256c35485f50cae))))) (q (q (q (q (w 0x84415d428b8082 0x30c5a68435057a 0x198c55d8ac70516 0x2eac00480030262) (w 0x8462408e990d4a 0x1f2c5ea83d70f91 0x102c603810d0476 0x81c10085df1276)) (q (w 0x3e408a8c45061e 0xafc05a80390b96 0xaf415d81830be6 0x1040988b4d086a) (w 0x1a9427680090006 0x19b44d78bc5086e 0xe60058c1908ca 0x8e419f869f0f85))) (q (q (w 0x26a445040b58476 0x15e42ba80b512b6 0x1e5470382c713de 0xe406185f50e12) (w 0x13944d7821102a2 0x3a6424084a50b12 0x13b45e28bab0d4a 0x4a40628c1908fa)) (q (w 0x1040988a4d0762 0x18c005800900aa 0x21c423f403988ca 0xf8403a406388fa) (w 0xe4096407580fa 0x19ac27340398262 0xe601c886915c6 0x4f40b18a630761)))) (q (q (q (w 0x141c24e851f10a2 0x33742808acd172e 0x2d62238039072e 0x35644ce86090975) (w 0xe40988981016a 0x15c205acb970a0e 0x141c05a88d91526 0x15c205ac039072e)) (q (w 0xe46ac8be106ba 0x2dcc1bb8c18821b 0xe408684eb118e 0x2740b18a2a821b) (w 0x1fc02b8ba50762 0xdc249866b00ee 0x12745b9813d0a3e 0xe4098810d0a6e))) (q (q (w 0xdc14d84f88253 0x30c65a829882a3 0x54406280e71436 0x94c0c18233038e) (w 0x140018b27028a 0x4f401b81290026 0x10ec249851f16e6 0x19a429b8481093a)) (q (w 0xe409886650cd6 0x3032094c10d016a 0x15d425e8b5d0a8e 0x240208bc51436) (w 0x195c36f83b10016 0x8d402b80e7016a 0x12ec01b807f00ee 0x3564008813117c2))))))) (q (q (q (q (q (q (w 0x2d601c8129133a 0xf9c05a85d7166d 0x128c0868bc5097a 0x12ec01b807700fe) (w 0x3564008813117c2 0x2d601c8129133a 0x14bc57f8be90de1 0x81c0c1824f0486)) (q (w 0x2d44a781110132 0x10402b82350762 0x12ec01b807700fe 0x445f0810d0262) (w 0xe40948d59133a 0x6ec1038182816b 0x1e02086c07f0222 0xd41b2818306ee))) (q (q (w 0x325403b4201806e 0x30404d82010423 0x4405a869b0176 0x4a46ac8be1133a) (w 0x2dda05ac0390262 0xd7447441298262 0x4c4094899d0a6e 0x5410841298072)) (q (w 0x356409e853711d2 0x4a601c81310252 0xe8437086ab003d 0x13dc4748377002a) (w 0x4c46ac813d0a6e 0x6200ac0b50072 0x6629b88e90212 0x30405d809b0401)))) (q (q (q (w 0x644ce80110d36 0xe40988129002a 0x214008809e802b 0xe4098801516e6) (w 0x256c74f88ea802b 0x15c1d882350082 0x45200cc039133a 0x26421a8b5101fe)) (q (w 0x128c126824f0306 0xdc098801100fe 0x12744ce8be10976 0x43200fc039002a) (w 0x30c59082bb01e2 0x128c29985750032 0x2d44d7800b0012 0x2f14252801f174a))) (q (q (w 0x1dc02b807f00b2 0x12ec01b81310022 0x5424e899d17c2 0x25c44d40198072) (w 0x58c04e84f8803f 0x1fc02b83b1174a 0xdc46c849300ee 0x5428f866b027a)) (q (w 0x645b981311ab2 0x173c1f340778072 0x54407886b90782 0x2c9c0a282530306) (w 0x1dc00980050006 0x236401b866b12be 0x4f433284930a3e 0x5400c8d5916e6))))) (q (q (q (q (w 0x1601c8131016a 0xe409e8c191339 0x2b743c84015800e 0x1c00a80111ab2) (w 0x20ea00ac0050072 0x4f421d84310272 0x7fa00cc0050072 0x1de11882330376)) (q (w 0xec436c8bdd07f5 0x32541b3800d00ee 0xa5c060840b1832 0x26c3c8841f01b6) (w 0x54098849d0176 0x27c01c8019000a 0x540988019093a 0x17c415e82e28033))) (q (q (w 0x1fe32e86610c36 0xb841218e2d0da9 0x81c2e4807f0cda 0x6ec1d88d7903fe) (w 0x341ef807500ee 0x11f41b284a517ea 0x2dac1ae8479192a 0x2ec04d88f9083a)) (q (w 0x4c434d8bef0182 0x26745f08015000a 0x5601c80191ab2 0x267424b88f91dbd) (w 0xe46ac8015000a 0x386c4e040058032 0x6656b8364802b 0xe629b8ac111d1)))) (q (q (q (w 0x1c8203ac5ff0cb1 0x3044149407f8d02 0x92c1d8408585c2 0x103c22a878e812f) (w 0x377c49089b50512 0xc5c2678bed169e 0x1c2432f89f512ce 0x6ac32b40998bea)) (q (w 0x11f4239847e8137 0x2ee25e83be816b 0x1d245028acb0d29 0x34c36e40c18bea) (w 0x9c0148bc08187 0x3c645c8c6e81b7 0xec207fc2450761 0x127c1d8410983ba))) (q (q (w 0x45615f8b9e821b 0xec2094caa10761 0xc5c05941398a0a 0x51618b8420827b) (w 0xec20a8c3a50761 0x19f43654163971a 0x7764a888d48377 0x2bca0ffc33b0f6d)) (q (w 0x1ea40e24201818a 0x4160828344838b 0x195c1d88abb0355 0x90e33e8c6e8423) (w 0x1c245cd81ff181d 0x91632f89d10bea 0x9360b7816d0449 0x1f62127c0771531)))))) (q (q (q (q (q (w 0x94e454883f0a46 0x2102145cda7031d 0x19fc3ac42939626 0x2aac5cc42978a82) (w 0xa6e70389068533 0x43e0d0810f049d 0x93e3d783ed07c5 0x2c0a170c2d50fe5)) (q (w 0x43a171c663057e 0x1aa434481210082 0xcfe0d08a1a821f 0x22a443d8b410d29) (w 0x1aa43a78acb113a 0x18ac4b1838286ef 0xd2c4838891123a 0x23ea1c1c6a90d12))) (q (q (w 0xe5e3ba854b1162 0xc21d0c2630d2d 0x2d645a08031864a 0x22a41f585ff1556) (w 0x384c724884718be 0x1aa43a781dd01b2 0x17d43ca86570e26 0x133c1c48892874b)) (q (w 0x48436e824f07ca 0x23d21c4c6a90d12 0x23cc1ebc8831c02 0xe941c4889b07bf) (w 0x197c509855b0cc6 0xe9619f86570e26 0x10441e7c481079d 0xfac0fa869706a2)))) (q (q (q (w 0x275c1638b4104c6 0x235444c88e31102 0xcfc1d2884d11ae 0x1aa43a7872f0ab6) (w 0x1e5432b86f50e26 0xe9600282150bea 0x1e941f0c4830e41 0x38bc2678b4f136a)) (q (w 0x2d040d582390cc6 0x77444e88a91596 0x1a2408b88f1132a 0x14412686a90e9e) (w 0x195c36f83a50762 0x25340c843ed800a 0x1b242bf86010622 0x19cc3b587211732))) (q (q (w 0xfee11c867f0cde 0x894179867d1b6d 0x8dc1fd8a6105e7 0x82406a80d10472) (w 0x238c5a0838f11e2 0x235c46a8d7f1132 0xec4028824d07da 0x1d3c38986df074a)) (q (w 0x197c35486570f06 0x24aa1d2c55b022e 0xddc44d43ed932e 0xeac4a9866e86ef) (w 0xd2c442888b116a 0xe5a20fc6a90d12 0x2d0420f80c112c6 0x2b2c12783830996))))) (q (q (q (q (w 0x1b741a587290e9e 0x93e35486890242 0xe0e1d28543151d 0x228c2878a2d1629) (w 0x133c5d1889d1152 0x3640698e491596 0xf7c1bb439783ba 0xe5c36e810f0712)) (q (w 0x284c1d283830e52 0x1aa43a7865f154a 0xe0e33186570e26 0xec4478802b072d) (w 0x198c354874f0706 0x12321c1c005074a 0x2aac15f88811212 0x14441f58aed1682))) (q (q (w 0x2e6c18b874f0e26 0x198c47286a90cae 0x23546bf889911c6 0x45c1c1884d11ae) (w 0x24ac18b87608707 0x221473443979122 0xf7e0008be2874b 0xa0a1c1c66b0705)) (q (w 0xc5c081441f862e 0xb54210410381b2 0x10c647187ed17f6 0x2d62232c80b1b45) (w 0x7544e9447385a6 0x32d463183130352 0x387c6d182830f7e 0x37bc46888cb10fe)))) (q (q (q (w 0x45c462884b112e 0xec20eac6570dea 0x45c6f7810f124e 0x1bc370448d8706) (w 0x30f4284406f884a 0x1194455889b099e 0x12363358663091a 0x234443f8e0111a5)) (q (w 0x14944554493912e 0x119424fc8a918be 0x1c4c2498e630902 0xe0c331848d0cae) (w 0x376c1898cbc894b 0x132e337867d1846 0x139e4dc81030761 0x234a27bc66b1185))) (q (q (w 0x387c5cf44e789ce 0x225c469831709ce 0x398a273c6630706 0x13e62a18c0912fe) (w 0x1e7c37b83d90bbd 0x125c25d82350af2 0x252c3f383470c62 0x1d4c3a6803d0e26)) (q (w 0x22742408ba312c2 0x21ec62f85d1108e 0x2ca201ec8a91156 0x27e21ecc79f088a) (w 0x10dc5e245059656 0x101c1d1804116ae 0xf41ec837913b2 0x198c2528e6306f2))))))))) (q (q (q (q (q (q (q (q (w 0x315201ec48d09ce 0x1c0c25d849700d2 0xde403788d50862 0x226418b81171cc6) (w 0x1be4c58b9880d3 0x219c5cd8d5704ba 0x2dfc1d8806911ba 0x239418b88d7109a)) (q (w 0x13e46ce40699132 0x39121ecc8c100d2 0x101c020897912ee 0x13343e444318762) (w 0x10c42058427023e 0xde4335848111aa 0xec446b884d1cc6 0x23741ec83b103a2))) (q (q (w 0x239418b806909f2 0x22641c188c10cc6 0xc5c5cf4069807a 0xb1c33188e50707) (w 0x226447180691102 0xec201ec005007a 0x19e2034c8f1021e 0x1224315410f92c6)) (q (w 0xf445240c18182 0x398c1bc81be87b3 0x10c60608a04837f 0x23344778069111a) (w 0x237c47f8857114a 0x123601e8c971246 0x195c38986650ae5 0x325c2468069092f)))) (q (q (q (w 0x2fba246c03d119a 0x119424644a58902 0x1401e88df07b2 0x37e45dd89ce807b) (w 0x226c3e18069008e 0xf66354872f112e 0x35406883fb05e5 0x8e432b86df049a)) (q (w 0x2d041c788f1046e 0x1f1c3ec87cd05e7 0x1b6413b823b0f96 0x1e0c1ec833f0762) (w 0x45c2fa865f0e92 0xf6601e85950ab6 0x119620684db090d 0x1a04246c48513c1))) (q (q (w 0x283a266c465059a 0xb44166819118de 0x119408d89e0859b 0xb3460787110e9e) (w 0xd34339867d0d92 0x133416b411b862e 0x116c31642cd84ba 0x17fc55583470686)) (q (w 0x198c54c88ab057e 0x1e8a22dc8470ab6 0x22ac4048e1b09be 0x16f448487ac89cf) (w 0x198c4558aab18de 0x6ac1c78239046e 0x2d0422d83b11c62 0x211c44b88a91136))))) (q (q (q (q (w 0x1c4c2ca8117113a 0x17d43ca87490cae 0x2a64106892a88b7 0x34fc144420d8cc6) (w 0x46c16b860704ba 0x24ac11c8237181e 0x198c37e805104ee 0x354068820d0762)) (q (w 0x23444798069018a 0xa842ad890710b6 0x17d43d086570e26 0xcd2106c65f0f06) (w 0x8644b444f98342 0x234c48582f28a47 0x16f2179c5f50e92 0x2aac3d1864f09b6))) (q (q (w 0x8dc17983170bfe 0x1c4c12682090472 0x17d43d086570dbe 0x262c14c8b9a85e7) (w 0x144462884b11a6 0x2aac65887a28533 0x23d418b85ff0a5f 0x8241798239046e)) (q (w 0x1b7c3898299049a 0xbce2fa87a10cae 0x234c18b85231735 0x198c17980690242) (w 0x116c10684f90762 0x195c32f84230f06 0x165401e855b07b2 0xf6629e8744841b)))) (q (q (q (w 0x1abc4fa87090a5d 0x1e5c316445b8d62 0xc844fe8bb7090e 0x1d2a27cc74b0912) (w 0x22a445585ff094a 0x226c44b841118be 0x148e10687c30cc6 0x119434781f10065)) (q (w 0x1d3c4b182f500e2 0x1c4406a896f0d26 0x94c25987090e1e 0x104449b83171826) (w 0x1f64447892b04c6 0xce08b885b1122 0x1c65cd87bf1125 0x1c7c39a875707b1))) (q (q (w 0x1c401941f186ae 0xcc03888d08067 0xd5e4b1876c8067 0xb0438086790d12) (w 0x12ce11f823d03fe 0x764297c67d0da1 0x34425989b303b3 0x98c11e825301aa)) (q (w 0x22443ec888f1256 0x94e08b890710b6 0x1aa4377872f079d 0x36dc523818e879f) (w 0x129439144b38d96 0x29c259867d01aa 0xb1c11e823f0a06 0x217448587db04c6)))))) (q (q (q (q (q (w 0xf3a281c55b1126 0x2e45f743cf8822 0x24242594533841a 0x6c41c6816f03da) (w 0x26cc2108a430a9a 0x14cc13182c7129a 0x156c28183170bfe 0x148c331803304a6)) (q (w 0x279a281c595041a 0x2a5c163841f023a 0x94c08b850310ea 0x83429186630066) (w 0x91446940338b2a 0x165401988c510fe 0xce3318523041a 0x114c1c689f509c1))) (q (q (w 0x290c4a682538e16 0x98c70080c90842 0x27e402383170bfe 0x230c3e588f51106) (w 0x1f62064c8e711e6 0x114e483885b13da 0x23c432f878305e5 0x212c4f687c685e7)) (q (w 0xcc22982f3118a 0x156c29186630192 0x8342ca803d0956 0x1d5c39983d88067) (w 0x120c0f840c9916a 0x1d3c31784651682 0x1c343888a3b1296 0x12ac2ad83470e12)))) (q (q (q (w 0x226c44b889d007a 0xc20f8c8a90bfe 0x2e7c3ca84890642 0x317c42385f5093e) (w 0xc645488ab0bfe 0x226c33188ab03e2 0x8342ca855b18be 0x241c2ca824483e3)) (q (w 0x87a1ecc8911256 0x1cac15386df0e2e 0xf6437e8657173e 0x22444958263062e) (w 0xf66483885b11a2 0x2d0426b89090191 0x27d43a78c4308ca 0x1c2438587111476))) (q (q (w 0x193a064c5ff110a 0x6bc12081f9153e 0x3245558c13181e 0x211444983170bfe) (w 0x1654255855b110a 0x114e2a9885e8193 0x3144a3822905f9 0x2084424857108a6)) (q (w 0x25bc4d187c5030a 0x98c1a387090dd6 0x4ec6314453858e 0xc4c18882410352) (w 0x242c42e82c700d6 0x7b433e84b28277 0x25bc4d182f50352 0x4ec1f587090dd6))))) (q (q (q (q (w 0x16542ad80d501a2 0x242c42e82c704c6 0xbf402681d88277 0x1bb434489d10242) (w 0x9040d48c630de6 0x167c1898311014e 0x242c229813b0506 0x92c035859510ba)) (q (w 0x4ee16382630762 0x12242a6867f1291 0x290c06a80d102de 0x107c4d98421129a) (w 0xb1c09d83170bfe 0x165417980c904c6 0x1ac0f8866307b2 0x156c01e820d0066))) (q (q (w 0x122426d835a8067 0x108452180d50ce2 0x98c18b841f1476 0x387c06e88d30e12) (w 0x2314425849310fe 0x7c433183d90066 0x32c1294033841a 0x3804210894d1486)) (q (w 0x27e418b85ff083e 0x239c47988f51106 0x8340f886630066 0x2294019c03d0956) (w 0x3141c9886480d7 0x326019803d022e 0x324478833f0761 0x23fc42b89d68193)))) (q (q (q (w 0x1d6429e84ee8277 0x219474e8437117a 0x215c2ca8117018a 0x1c8c66387d483b3) (w 0x2fbc2ba848119be 0x23c41d881a306fe 0x223409d823503b2 0x3242ad803d04be)) (q (w 0xcc466806b0066 0x1ac019866c80d7 0x892019c03311de 0xf2035c191004e) (w 0x1dc2064c03302d2 0x150c598897f0c2a 0x324019866d007a 0xcc02f803c8067))) (q (q (w 0x10420582008193 0x276424084a1110e 0x50473183790e06 0x23bc01e80330772) (w 0x32624780338192 0x13a470d87a31155 0x1a209dc4c909d6 0x225c09d84c3018a)) (q (w 0x231c0bd8a1e8277 0x1a44694141807a 0x127421d82d5028a 0x3145f784810cca) (w 0x32409d81410986 0x2fba064c03d0066 0xcc06483b70a3e 0xafc5ac40c9807a))))))) (q (q (q (q (q (q (w 0x50633580328277 0xdfc60c4169914a 0x319416384d51176 0x50449181690066) (w 0xcc0df802b0192 0x1c242b94033800a 0x129428440c98bea 0x12945e541419136)) (q (w 0x156c0a089090ed2 0x1e542ff889b113a 0x1d3c5a088a90bea 0x22a444d88ab19e6) (w 0x2a20a0c663112e 0xec402886fd0236 0x1a406a80d1067e 0x216c46888f31256))) (q (q (w 0x46e150855b120e 0x9340d481bb0321 0x298406a80d11336 0x156c179806900a2) (w 0x5a632b86df0542 0x2e6c555806f12d1 0x232c46981d1062e 0x1c240b488c51096)) (q (w 0x2dfc1d841698bea 0x198c08d816902f7 0x1f1208dc1410066 0x22a4448881f04c6) (w 0x7341e782408283 0x219c39581af0582 0x98c4eb8317181e 0x22a444888f31256)))) (q (q (q (w 0xda4249890710b6 0x46c01985f50e12 0x21ec01887be82d3 0x242c1d040319136) (w 0x9020ddc89310ba 0x221442281d985a6 0x38046078aab0636 0x1d120f8c1bb0bfe)) (q (w 0x1cd42a8854b06aa 0x354068800107f6 0x2984478824d071e 0x2d041e781f100a2) (w 0x17d43d087490e12 0x1b7c32d8785138a 0xc41eb80710cae 0x198c249836902d2))) (q (q (w 0x1c2401e84ab0ab6 0x46e019811b0bea 0x23fc48c83fb14c1 0x9341c780d501a2) (w 0x1440348b4104ee 0x1d2432b86df0ab6 0x229447788cd0bea 0x15240e283b11246)) (q (w 0xec2034c11b0066 0x23c40c741698a56 0x6a433c86c71316 0xfac63183130622) (w 0x22346fe825f0f7e 0x1c24466885711fe 0x229432d89c50bea 0x156c08d80691246))))) (q (q (q (q (w 0x135c0fc890280d3 0x1a600280688237 0x2d04390848313c1 0x1344b1418f88ca) (w 0x138c45a861d0a4e 0x8062a4886a83e3 0x15241cf420d8066 0x642129c0330497)) (q (w 0x21e44aa892f0d96 0x2eb444a428384ee 0x74416982cf0506 0x1a612980688507) (w 0x1a60348b550079 0x314a129c4471651 0x1c2406583150b06 0x31440e42f38bea))) (q (q (w 0xd5645e86dc867f 0x1ba1c9c66b00d1 0x1be0908209049a 0x1b72034c66500d1) (w 0x17d438481190532 0x303a104c6a90d12 0x249447f89190506 0x382c090824d01a2)) (q (w 0xec449188a500d2 0x1a2436f8393038a 0x17d435486570e12 0xcc2a482a10ab6) (w 0x716002803d16aa 0xf40e28253041a 0x1c240348572807b 0x1401e83930bea)))) (q (q (q (w 0x225c253889a807b 0x204c21840699132 0xbcc6a8816f101e 0x18940a08761196a) (w 0x1c24150813f00d2 0x1a2c35487430bea 0x7b438240698cae 0xfac7568c490aba)) (q (w 0x228475b83770f7e 0x225c45488a318be 0xa8444c889d108e 0x196c3af85f50e12) (w 0x3cc01e865f154a 0x364127406980d2 0x7c209fc6a90e86 0x18040238df9071e))) (q (q (w 0x236c34386971682 0x4fc42688d711c6 0x17d43a487090542 0x1e144e286a90d12) (w 0x2302023c2630cb6 0x1441e6414183aa 0x4fc02388db11ba 0x2df434b40478542)) (q (w 0x213c47388f30eb6 0x98c0a0804703ba 0x17d438482a100d2 0x196c4e286a90d12) (w 0xf408b865f154a 0x134418a87b2808f 0x10411683b080d3 0x3646d18b75196a)))))) (q (q (q (q (q (w 0x4fe32b868b04c6 0x50664b88f11199 0x5041d88b7f1119 0x8a465a41c58cc6) (w 0x8d40c28c970242 0xec449187bf1346 0x71415082631056 0x271435486890cc6)) (q (w 0x40443b803d0cb6 0x34463680a8838b 0x23c4037c06f01aa 0x2dfc1d886fd1c1a) (w 0x17d438481170542 0x195c36f86a90d12 0x75647f8857119a 0x62c5be80d5066d))) (q (q (w 0xbbc63186970626 0x37f412f83b107d6 0x24440ea882b111a 0x1c24466885711fe) (w 0x271435486890bea 0x248c0eac03d0cb6 0x39aa0f8c1010cc6 0x39aa106c54716fe)) (q (w 0x7142a381f1017a 0x5041d841c5807a 0x8a63318b7f0283 0x198c32180471119) (w 0x11e43b8229038a 0x7ec37c84730ef5 0x130c21b80c5174e 0x16741d183c9097e)))) (q (q (q (w 0x38b429d84f51782 0x215c48889190332 0x2a9432b868b0c86 0xec445289230cbe) (w 0x66601e81171b3a 0xec2114c4fd0241 0x664289824f88d6 0x11c33181c503e2)) (q (w 0x66611a822c808f 0x2d3c5a084830c99 0x225c2ff84cf17da 0x227445488ab1132) (w 0x7162fa87a10e92 0x24ac46880d90131 0x145c1d841f191c6 0x370c04c8041152e))) (q (q (w 0x1a2408b80d91b46 0xb4c0f9422d8d52 0x2aac32788bd12d2 0x11940c78317181e) (w 0x213446b88e50bfe 0x1e843a48709045a 0x31ec46941f38bea 0x7140f881f31c0a)) (q (w 0x7620f9c5f50f42 0x303c5cd8aab03f6 0x230c6e18b7d00ea 0x213c47388f311ea) (w 0x1c2446a81dd1136 0x1aa434485f50f42 0x76602386570d16 0x1aa43a180d90711))))) (q (q (q (q (w 0x2394700888083f7 0x7cc0f8849303f6 0x17d438481d9038a 0x9a453641c5808e) (w 0x23c406280870982 0xec457b84b70dfa 0x7662a382a116fe 0x21ec62f84190f25)) (q (w 0x63c55586e903b2 0x22ac45088970bfe 0x1c2444e88471152 0x1e142fa87950e92) (w 0x76601e80470cb6 0x95c2f486071cd9 0x1a2c32d8785056e 0x24a432741f18cae))) (q (q (w 0x7ee73685e303e7 0x344c39581c70325 0x7c40fd827d04ba 0x16542a38215199a) (w 0x241c32b868b0f42 0x1d24468846510b6 0x303c0d782bf062e 0x7c65cd85f50e12)) (q (w 0x9741448d011729 0x31426682d70c0e 0x7c41d888f1046e 0x23446078b9b035e) (w 0x1c24483885b1256 0xa842fa87a10e92 0x23c4028806e83e3 0x21745bf83b10412)))) (q (q (q (w 0x1b7c35486891216 0x17d438486570542 0x194408d864e80df 0x17fc23283171736) (w 0x1d242ca8b4100de 0x24a2037c5f50f42 0x194432782d309b6 0xc5c6078b9b1556)) (q (w 0x1bc42588d301ba 0x1e84384859503e2 0x1c5c5cc406f8bea 0x914160872b0dfa) (w 0x22446078b9b04c6 0x1c24483885b1256 0x262c5be411b8bea 0x6a40c682410cf2))) (q (q (w 0xfac4d183110626 0x224c485885d04c6 0xb4c49441f1922e 0x303c555864f108a) (w 0x17fc7008465062e 0x124c08d807103e2 0x1d2438481d900de 0x1aa434485f50f42)) (q (w 0x2fcc023865b138a 0xf42a38595038a 0x193c1698d0c80df 0x303c5cd8aab0ca2) (w 0x23cc47a85ff062e 0x1bc08dc89b109e 0x11c2fa87090f42 0x364490406f8b2a)))))))) (q (q (q (q (q (w 0x71649588e31b9a 0x8541228da11121 0x2e6c11a81c51cd6 0x241c454892b062e) (w 0x122432641c58b2a 0x133c5f68b4f0906 0x27f20ecc5f50f42 0xfac31687ad0afa)) (q (w 0x21ec62f85b70912 0xee410685ad093e 0x22842ff81d91132 0x151c44e88471156) (w 0x17d43ca87090b2a 0x45c27e8e2e83e3 0x16f20fdc6a90d12 0xb4c26d81f9109a))) (q (q (w 0x2aac576864f0a1a 0x17fc18b8b9b181e 0x17d43d0870903f6 0xc444c5867883f7) (w 0xfac17e8ddb047a 0x242c42e88930376 0x1c42db81c700ea 0x83410a85ad0b6a)) (q (w 0x7c40fd8e6b0772 0x1c242ca8547038a 0x196c4e285f50f42 0x46c01e86570d16) (w 0x11c2fa87090f42 0x52a037c06f0b2a 0x25bc39e89f514d2 0x46e18b87090e16)))) (q (q (q (w 0x7b455582d317fd 0x46c52188850046 0x36d44e4841f1502 0xc5c2ff80d9099e) (w 0x21dc0a0411b9372 0x46c46f414196fe 0x75208dc9230282 0x46c491854706be)) (q (w 0x1bc01e88a5124a 0x1bc47780470b2a 0x16e43fd841680df 0x63c0db87ad0f5e) (w 0x1ba4371871b1212 0x1eba08dc6e50dce 0x27f42418755078a 0x312424f862d064a))) (q (q (w 0x9a415082c707d6 0x158c2f480910236 0x1d7c3c28aa51556 0x197c389874f0f2a) (w 0x1aa439d85f50cb6 0x228475b86570bfe 0x211c45488a31156 0x8dc2df411b913a)) (q (w 0x1444c582770eea 0x109c5af414191e2 0xf241d1814111a6 0x27b46708bc10fb6) (w 0x242c5bf83b11cb6 0x245c48f853b10ba 0x10fa0a0c65f154a 0x1144340813f0e72))))) (q (q (q (q (w 0xc441898185014e 0x8d42ae85ed0bd2 0xb1c1f58c631892 0x504449807104c6) (w 0x1c4c37a875f0f0a 0x247c32b853b0cb6 0x245c495890b10ba 0xf4023806f0236)) (q (w 0xc6c16685e8827f 0x16720a0c85b120e 0xb5a0ddc1cd0b76 0x241c0a084cd0c0e) (w 0x8d46d0414190b6 0x9740c48894838b 0x355c43380d501a2 0x216c48383b114d6))) (q (q (w 0x71446841d5923a 0x196c3c282a10282 0x2e6c18b8b9f035e 0x3541ab86788283) (w 0x50444883970582 0x2a940d781bb03aa 0x1a243a787a10d16 0x195c32f8b9b173e)) (q (w 0x247435485f50a76 0xc5c483885b122a 0x11c037811b027e 0xb4c0f94141807a) (w 0x2e7c3d084db059e 0xc5c2fa8b9b15da 0x5c404041bb90aa 0x355c43380d501a2)))) (q (q (q (w 0x7e40dd8d9f0762 0xb3c169864f0a9e 0x2e7c3d08235057e 0x71618b85f51736) (w 0x2214422856300fd 0xb4c18d8cc11112 0x136c26b82c7059e 0x6ec3ca87a10ebe)) (q (w 0x17d432d8aed173e 0x17fc0e285ff062e 0x1bc08d813f0282 0x158a09fc03d008e) (w 0x24644888e270a76 0x193c26d84d703f2 0x248c2ff8aab15da 0xc5c5cd8c0f035e))) (q (q (w 0x1e543d0875f124a 0x4fc2fa865b0e12 0x1bc023803d0236 0x1c9c227807e8237) (w 0x2aac2b1831b035e 0x1d7c5528b9f0f46 0x1cec38487950f42 0x196c32f83171736)) (w 0x23ac47a85ff0bea 0x226c42788e711e6 0x1bc08d8a2711da 0x23c03d008e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217930),(2,33),(10,76169189527141825707958298),(11,121510666289266),(12,14228799692),(13,8892371075658583056529),(15,1008908581716049953),(21,15772475506),(22,12215115830),(23,4612231007314720849945),(24,41875712459459914976357346342534070304),(25,1117021915707818015),(28,8302007725051912388765),(30,136354945515551),(35,9150593969138767757343),(41,23575750736072334194630666),(47,1085496718316495055),(48,129207717257391),(49,14631354483),(52,3579078218551633723421),(53,6126015639875505131857889691025419),(54,1139531115805270173),(56,9297978734806208741408),(57,16711803063),(58,14020088512500852424763),(59,833264898855452814),(60,1135009922716500082),(64,30225064149929771279728650),(65,87421443252270),(66,9187518998980817264755),(73,37782621648639761320222746),(74,1085481321462358161),(75,132503030603822),(76,37782510941178462122278938),(77,30224916589484681816432654),(79,972865490912485512),(84,1992401495543645356042),(86,20605366676720917908702815054700265506),(87,1067416340786896938),(88,623996739915699507583525322777),(89,32989040082969),(90,13893157006),(92,119309226369078),(93,1053958324973297819),(94,129207314800815),(95,972892980582228116),(96,164713282907300588284508478824441612328983),(97,409845160357314579),(99,131957033476273),(100,9298276037811080970272),(109,58830448975883),(110,9298276019114752237646),(112,27202970916779489044348938),(120,247615512838154373681889140763),(122,16107659378),(123,102816619053134),(124,15503999119),(125,1277980),(126,36574286124867380446691360),(127,132503030833198),(128,16980066362),(129,571983612963016482071641325599),(130,2268332864237751696078384669001728166583506698423408803872),(131,1288047087694594070),(132,102815948431406),(133,37782879903088132489469969),(134,1085470326815825966),(135,2028377149487147582856308617043978),(138,12415631392),(140,1288047087694561294),(143,1585320401054597152),(144,1288047087694594062),(145,1585320401323098144),(146,128657491878089),(147,932332544376119441),(148,842268248410013742),(153,1013430326775726194),(154,409870999954382877),(155,127005338452127),(156,1121523314097201198),(157,12415533088),(158,562982392705581081),(161,10671480878),(162,37783396492985339040170016),(163,32438747373585),(164,282280554205729115229970063378),(165,11585118278274758623263),(166,436897547668365329),(167,136901748514988),(168,1441245343005392928),(174,95662813470735),(177,11806974655894640771104),(179,120408737988662),(180,15503999022),(181,37782510941179011878223904),(186,14905419600110310195234),(187,9335115470120399896733),(189,102266863247406),(191,1121523862846251123),(192,67133721895107046980672862445612843040),(193,12081004712),(196,255045873156951779398740230154),(199,1010265462141227400649450840096),(200,1324114369164148775),(201,1085468127255675049),(203,1085494515534733454),(204,788221203784802347),(206,15101018170),(213,1072086298937728802744458010638),(214,8264961083726608728111),(218,127006882013353),(219,117270416733627991049125920),(220,1058472916629209118),(222,13355924648407215857675),(223,129208120254671),(224,1049441529796853926),(225,136355549880457),(235,10994520702001000833034),(236,309521584107510472900524859424),(237,10994736881380184383498),(238,8265123232001669980187),(245,450647957179610338971116322833),(251,60150102410084754279964678472482504744),(254,8356662278288005361759417547350045),(255,6368961373795883984928796530057262),(256,1053969320290738291),(257,842273747243212914),(258,1058470170803470504),(261,12550791327),(263,76171182131347188388020378),(264,594263812443248440205612670990),(265,8892389092256384262289),(271,7870322672225898957079418149060642),(275,9298276029012705771609),(276,1288143295029174298),(279,52177229451551811489398441050619756571),(288,247603725700719154157431570448),(289,30225064172451617707278346),(290,309519770349819125342000234528),(293,128658364293235),(294,166029410197518),(295,1695790),(296,9335106446426121814170),(297,127008291545202),(303,1080966177365057587),(308,11289668611578937106450),(309,282280554095039643588122443794),(310,11289920815357093109778),(312,100617462112370),(313,102816485367922),(314,102816619585650),(315,2176931999320511864846),(316,100067639189619),(317,102266662445171),(322,1022662088029581465168818470943),(323,50583642456090),(324,14020966716625668972576),(325,421967084667289578646179748031015021772834),(326,115461137539186),(327,1135011021960085660),(329,76171477040524195503800350),(330,8670956115675248304242),(331,4206335084794386464778),(333,206724829847640),(346,1040432681274720431),(357,1080990919330226329),(368,1441218405171699737),(369,1085469777194090528),(370,136351858475160),(371,30789479956497),(374,11878760480),(376,37783211944464415287672861),(377,265742616732360733),(381,14020088505352482938909),(398,940939013525403961419945697309),(404,2515266397298923014271456770277404),(406,1139535512979595432),(408,1139513521673158810),(410,132502896558225),(414,871585958248666644077842006032),(415,14697775131),(416,129208120107122),(420,127007821758663),(421,10551947481160811274251),(422,15089589791725851959306),(423,15503843473),(424,62476170258210127769589112657001414690),(426,15089702383366273490966),(429,247616118444883924500303011850),(430,1646745),(431,9298240006267967594703),(432,132501755363358),(433,8302021237500062253198),(434,14228750536),(436,792357796619918102712984354848),(437,179225630408775),(438,179227241021511),(440,1121523315976560841),(441,132505044328590),(443,337597330142431757359596737468186002448407),(449,68723436617760),(453,5030498141343689653481935330533408),(455,436892599731879950),(456,1135043460707606642),(458,9187559539074044993651),(459,777502516148259315945191202842),(461,614090803631948683272315519091),(466,3691661007475349764659511394893834),(468,510079051633395754579089604622),(470,86441184830811531334901786),(472,1425454),(478,1414163272303001611),(483,14351976735605900140554),(487,436892596711972881),(489,120410617782426),(490,15089887040847741313058),(493,76170591488721168286089246),(495,4206235996806491291658),(496,123314898163171308555829320),(497,1558296054712582170),(498,9298276029017134923869),(501,1441218405239021600),(502,5111781274651687378437933902323726),(503,11806479189566281744401),(505,127008291569818),(506,102266863476851),(507,11437499269896189689875),(508,1504246261309063182),(510,136904701501644),(511,14698586266),(512,1085494518622142578),(513,85772108693537),(525,871585957584250580057897762848),(526,116562259992721),(528,37783396492985339107278880),(529,3547423),(532,8523350638987691802726),(533,72845344589573134576918664),(534,9150670547381374222488),(535,136903895752818),(536,20106601917395091343323788918999220255),(537,91268994965550),(538,6752323570481717518472),(540,2454456318477612331858072023875610),(543,1522266157712302098),(544,15571148975),(546,14295916658),(547,14698569842),(548,8043730763629938671731),(549,31738066265495212992593954),(555,132503365976118),(557,390664928867130294257962794742765569982496),(558,792374110107909430037184716818),(560,16711852146),(561,7859263338288086687922),(562,12987070831176561827872),(563,1117015867722973336),(564,10671571089),(566,1053962723153625202),(567,14094368951),(568,1139527814250438770),(570,824191721117319194),(571,343045836346250665029640582780883600605216),(578,15052993577442018426905),(579,1585320401323032608),(581,264946674421302480245042307086),(582,8276094665860160089348510792810521),(584,36271464338120168576712728),(585,792357796619792001923417751584),(587,9150666048178048385056),(588,123709085573234),(591,76171477058551791911370810),(594,1892441),(596,9187559541825710022831),(598,69520835506133846121111594),(599,1558295504352788506),(600,69519064483545852848431127),(602,17594266599438),(604,127243907139973097386860582),(605,14564294809),(610,139103053766856),(611,1058466323049865370),(613,6490670684883363956996053819072522),(614,479138343840596640478122039811007288967193),(622,15052993577442286829597),(626,102815008792729),(627,76169189527145128001282106),(630,13691830425),(635,132504976359502),(636,93547158688892175056152168894401340796468004322033696),(637,16711999671),(639,68722698223645),(640,120960977158258),(642,7018327808829524591564149137809434),(643,14698610802),(644,53332488683552),(645,824191721117523994),(646,563013731606028348),(647,12987052816778924777545),(648,53330340937759),(649,9150666038282174193696),(650,13651540937845836177511),(652,16912449632),(654,13318999609771288756258),(655,15101272268),(656,3579082729847909646368),(658,563016481593032760),(660,8486511180284925698087),(662,4126125166683064173639764228620411048397471778),(663,164379270201354),(664,113811266068649),(666,9150404802557564420126),(670,194620672491619),(671,194621209362531),(672,194621209395299),(674,15705358563),(675,15436898419),(676,15705333875),(682,1695903),(683,16711885004),(684,14832836817),(686,30790016974870),(689,113652235457531251960594505),(695,1080990919330308294),(696,121510733349021),(697,96723363845208145057464352),(699,100954161428939081547038734),(701,8634112174819372351602),(703,1621353597059530792),(704,1621361843598065704),(705,18136064266755552825303066),(707,15975704552955713945614),(708,120407194837145),(709,1080990366620311591),(710,65894057930196371574030368),(711,824185123242246158),(712,1117020816129196200),(713,96723363376734269283237904),(715,1695886),(716,517973337956999210),(717,7342497225312352008643822783447050),(720,131956898947186),(724,130305953980587),(727,14698537074),(729,11585118260682304167978),(734,32947139636544433371283490),(736,1139531114798792861),(737,1117024661197520928),(739,9335110971468507898056),(740,1058458625931321514),(742,72544293987523164351414387),(745,1135039063399170220),(750,132506654990511),(752,131953878859837),(754,1044962120432017454),(759,134705409843314),(762,413),(763,134155586650226),(764,134154512908402),(765,1017933924792713330),(766,47521746744197034613650580761506676754),(774,13724918087124272185396),(775,487304289940056460222226387314046782455842),(776,1360130521329647633),(777,66528238829624),(779,1058466322915647630),(780,53330005327897),(783,1135043461982617780),(788,6714970653592272502815),(793,102816619380850),(794,517972787932479526),(795,594281945260645027912400371744),(796,14351922699557398528015),(797,136904835522726),(798,96722773211589328304013344),(799,9150666024535729119280),(800,131953543487632),(802,1080966175619743776),(805,164713947582160565438961470180779509432352),(806,7707625169460216035147098670899272),(809,1116995523670302840),(810,851283145722814619),(811,432),(813,420),(815,416),(823,213857293451274),(824,13651153631026661179442),(826,123705729695897),(827,218255339962378),(828,14315123789751604543522),(829,2312442301262406305528384630046738),(830,222653386473482),(831,224852409729034),(832,15089887040847405711394),(833,2535548817784198423388617124937762),(834,14631100531),(836,3514655),(837,3547451),(838,4612231017211466883163),(840,128657693171867),(842,1349331213576606419231832020547063060069867543),(844,100617461899378),(846,517972787999858726),(848,179772432990218),(849,3186971),(851,120410416455855),(852,428),(854,12214796342),(855,3383583),(858,23879015370781403396653070),(859,424),(860,1058448728514674830),(861,14499591230488700059682),(862,1085496717511073962),(863,14794739135668052885538),(864,1135043461982617789),(865,3187043),(866,8043600130098720235574),(867,3186983),(870,3186987),(873,3350827),(875,129207784546474),(876,927828394320977935),(877,32438948806682),(878,17594266632214),(879,3547439),(880,1769679),(881,3186995),(884,3350835),(887,53332220182560),(890,3547447),(892,37480722140563735369343010),(893,32989308665882),(894,355810211233259542),(895,1008892086827352125),(897,15503843470),(899,136355885244595),(905,3547457),(908,120410214703218),(910,3318099),(911,1824012830304206920),(912,1837523629186318408),(914,130306825986162),(915,1630361895557636173),(917,68723436568618),(918,3481935),(919,3514703),(920,563003285641232413),(921,3187027),(923,9298212975317508284491),(925,63779392733266),(927,986402131404865678),(928,3394610786062217854990),(929,3514715),(931,12282380431),(933,36574286124865180886564896),(935,3514721),(936,1441184320109936669),(938,299613227610234533879222730786),(942,132504976588878),(943,3449191),(945,1135030261869445181),(951,1139531116342493384),(953,3481963),(955,6369444173129812637842476311650351),(956,842273197286178931),(957,37480722140563735033741346),(958,1053945129088696474),(959,264946977058585738679398121486),(962,3449203),(963,1058469622188712090),(964,3039585),(965,32438814507037),(969,1012672735531866478068896120864),(972,1013431426891784399),(974,124259109585010),(975,132505379938511),(977,563016481593065532),(978,15089999657227509891106),(981,6936818041063652671602),(982,563016481593196636),(983,53332488618016),(984,2535566149850188328264132368547871),(986,127007553347743),(991,66524144861216),(999,842273747646120104),(1003,124259512238194),(1009,123707608785053),(1012,119859251175539),(1025,53171148218447224378777976373722177561),(1026,9298240006267967332527),(1029,15503843343),(1034,1040434330609311916),(1035,102816686727340),(1038,14698102898),(1042,8892344068353730928655),(1045,74962256289203565623631904),(1050,127008425763018),(1054,1032479775902164654429017956383),(1057,1769673),(1060,15503794342),(1064,129207717552242),(1068,10201333784),(1071,986399382491603098),(1072,123314123386406114666217497),(1075,481918149437308975),(1078,1837526379173314600),(1079,127558852665527),(1081,8486322008206566809616),(1083,14631428211),(1084,4026925088),(1095,9150512881256066441231),(1103,1080992561147732067),(1107,8264852962146884255774),(1110,1666456670857748530),(1111,16107970684),(1113,32342455257719094366240786),(1114,1747451636638908488),(1115,63140865398124028221031242144504447048),(1116,1824007879146070043),(1117,1013393482733314071),(1119,2140029502325308669962),(1127,9298276030114096889970),(1136,136353334812792),(1144,355810211233259546),(1148,132505379938449),(1152,8080516178031825715357),(1154,9150427329908933083256),(1156,14942425704640249831496),(1158,25841274978329),(1161,9150643509288452178040),(1165,136355616063584),(1171,623987673857896909578877263898),(1174,72844680538322124993282214),(1176,8265123215508995792923),(1177,14497210569),(1178,132503232192687),(1182,1032495794575179479632694444058),(1183,1117024664016846937),(1184,10551947470165694996502),(1185,1058459725644046478),(1186,1080977169930641423),(1188,15053106169082507141192),(1189,3449209),(1193,409868250168680467),(1194,14942074387581001416719),(1195,16980508768),(1196,26391433527334),(1197,463901001410535438),(1198,1058466322848104590),(1200,563003285641297949),(1201,14351814606019314769930),(1204,32989308600346),(1205,102816619479154),(1206,871584748658467005220858331168),(1208,4543774787472882829974632714567816),(1209,127006076756083),(1210,3481959),(1211,16174932113),(1213,1058466873409683663),(1214,12282380345),(1216,120960977551474),(1217,1058466323519627468),(1218,20771398481735502201922978649685114896),(1219,11142297321521979711530),(1220,12349530287),(1222,1080983767806124125),(1223,14508844018487257410519054),(1224,131951864815675),(1225,4237311745521495003116912528462460427499331618),(1226,10551947470165694996494),(1228,1053968771340189810),(1230,123155906691105),(1231,127558852591791),(1232,136901748514997),(1233,1396182408629731366),(1234,1720409),(1235,102816686727282),(1236,1441220604195176496),(1237,9298276030114432434290),(1238,9150666008039900545056),(1239,14630903923),(1243,247724370401951767),(1244,4612095878432226017311),(1246,37783211944482009621430304),(1247,4206118886174890352650),(1248,517946946456313882),(1249,9298276037806315470904),(1250,3449143),(1251,1825612476385536330874805383479311),(1252,37783211944481457986469920),(1253,37783396492986987569217565),(1254,623996741465770981068261556284),(1256,3416379),(1258,87421711761561),(1259,247611886318976968973818789919),(1260,127007553347786),(1261,1139531116141191322),(1262,3481903),(1263,1693419988130242616),(1264,1010265462141132823407404638240),(1265,11031603344631304355874),(1268,1121516167875862643),(1269,7140032177226632345236223594078240),(1270,3689560502618242146321),(1271,66527433523256),(1272,130869909533786226404089873),(1273,17531416866987304116437002),(1274,3416445),(1275,1058470171944542378),(1276,1117015865104793657),(1277,113811198828698),(1279,1135006073687965820),(1281,563003285641101341),(1283,287),(1291,1085494517078286505),(1293,102266863665267),(1296,1040451924406165709),(1297,8633787858466026315806),(1298,11745353882),(1299,8634112177563386011744),(1302,2454453842597533747582325095989266),(1303,1135030266030686301),(1304,1135039063399211180),(1306,1121520566123569266),(1307,120410080493651),(1309,3383667),(1311,9150566931048664883227),(1312,9297807598024261525520),(1313,4612208486565724749856),(1314,70730204155700334916419614),(1317,102816753819802),(1318,11745362079),(1320,1135039055613829235),(1323,13872496542212319518776),(1325,9298275992726473170974),(1327,11812593834),(1328,11142315338119445266446),(1331,136349642858551),(1335,1085494518957351078),(1337,12282380463),(1338,1058466321506099314),(1341,1053962173465026702),(1342,8338770595064497520754),(1343,13208332681418425950255),(1345,13892845727),(1348,11806461172968749006865),(1349,1139543212648317098),(1351,132506655146159),(1358,9298176929482153582706),(1361,96218677321870),(1362,3416427),(1363,102816753819818),(1365,1441220608355901472),(1366,10671562897),(1368,139102919499930),(1370,833262149740863630),(1372,9298086821201158496334),(1373,131951059410991),(1375,109413890711667),(1378,3652689537967054798858),(1379,1080987069696835665),(1381,12986944727088460570656),(1384,9298276030114566692978),(1385,1666447868322136114),(1386,1769639),(1387,1720521),(1388,9335110950026084720754),(1392,1720527),(1393,123155504037921),(1394,136351858401432),(1395,2454453842597533747582325095989275),(1398,37783396411922744837668895),(1399,11437526324480443850790),(1403,1058470170803519662),(1404,6936818046562150465651),(1405,1135026963334570077),(1407,1139539913039519898),(1410,6936818044912748806259),(1411,1058466322915647686),(1412,6715263390866586460175),(1413,8154384215269987958920),(1414,481917599077490714),(1415,846779546565034098),(1416,1058466323519627465),(1418,481935743771099215),(1419,563003285842837578),(1421,819742001720664094),(1422,1441220603993653277),(1424,102816619290738),(1425,842274297670262939),(1428,15503868111),(1429,12765709902292852490266),(1430,9150638968851158327395),(1433,1139539913509298381),(1436,109413957820530),(1437,986375740105891982),(1439,1085494518957400233),(1440,12987052816778052313120),(1441,14697775193),(1444,1747464832456163372),(1446,12282306713),(1447,563003285842886688),(1450,15503941746),(1452,3758489632),(1453,10551749296938616569873),(1458,10738720913),(1463,96722330548270654896406560),(1464,30789479899153),(1468,132503701938349),(1469,1058466873409683661),(1470,10551893412126692425745),(1471,102266863738995),(1473,132506923425997),(1476,8375664079363223412878),(1477,463901001343385614),(1479,14295441522),(1481,12281389107),(1482,63779392602162),(1483,14698012786),(1484,14315123789751940145186),(1485,68723436552224),(1487,4026990624),(1488,118753430560794),(1489,12987070831177367224352),(1492,990463861641951598581708652594),(1495,9298240006267967471818),(1500,123705729687694),(1502,15101214873),(1504,58830449360938),(1506,1720463),(1508,2312442300355490579888528234397719),(1510,9335137998015013806255),(1514,9298140877039728304144),(1515,96723215838844014482128951),(1520,123155906789409),(1522,132506655146185),(1523,1378133375638200343),(1525,15503999159),(1526,563003285842821152),(1527,1892568),(1529,1085496717980950733),(1531,120960977158219),(1532,68726725247035),(1536,563003285104230429),(1540,1085496717980852429),(1542,8670987640872774353070),(1543,1441220604195176480),(1545,1441220604195110944),(1552,130306826453197),(1555,53199119357155448965939336),(1559,108203104088588605979025455),(1564,13651153627726985224245),(1565,76473708738656327737770163),(1567,129207314809039),(1568,8117553796211801309340),(1569,14020088512500852293692),(1570,136355080093864),(1571,1135020366264647741),(1572,13208413748962376736809),(1574,13892837530),(1579,131953946189999),(1581,1630397080533745738),(1582,68722698215453),(1583,1116994974383554617),(1584,136351656902713),(1585,11437499272096421175334),(1586,15100985398),(1587,16980033590),(1590,1441184319908610073),(1591,14905419600110645796898),(1592,102816485294234),(1594,1139531114798727325),(1596,132503365746742),(1598,1085463728873414798),(1602,282280555164959807612756787240),(1605,936862535235526815),(1610,1769615),(1611,1080983769818849307),(1612,1040428282691272873),(1613,6369300612288459218998474782474287),(1615,16979836958),(1617,114363102478481),(1618,100617260703897),(1619,32947139713105627036581922),(1622,13651113095330338922551),(1626,517946396431958042),(1627,1053962723422486682),(1629,13355966618),(1632,8634112154473641828406),(1635,96768768680081),(1639,8892141388778314014750),(1644,12765628834750780792858),(1646,990912328639144093),(1648,13355929156955920621615),(1649,9298140884736309698590),(1650,1085496716705767622),(1653,132501755133982),(1655,7600878300365559554063),(1656,74961665934843113161072789),(1660,16711606441),(1668,9298086833846011830353),(1669,7600761199081552486428),(1671,8707921672960638042284),(1673,1116991675178483832),(1677,1139531115805499549),(1679,124806650757288),(1682,9150404784419448447030),(1685,990912328102273181),(1687,120411020419227),(1689,15571148966),(1691,12349530255),(1692,120410617364555),(1696,12322780866295170981919),(1697,8375664084311025746090),(1699,1139513522210095258),(1705,8265123242997524987979),(1706,67706708771828323725033504),(1707,481918149437284378),(1708,123155906756641),(1710,1035926881885814886),(1711,9150620988537844391975),(1719,11807051246232075108384),(1721,8265069173412978876431),(1723,9298167939323516395550),(1725,1085496717980688557),(1728,96768768680078),(1731,1441218407722090521),(1732,702640715096104976),(1735,747805852612901954708832616486),(1737,15503655095),(1745,409860003831472142),(1748,108816532174561988472799270),(1749,31738066224962816346284066),(1752,113813212414094),(1753,213862125977699),(1754,2535585955985303143781221217329166),(1755,549957784193497929607120731413282958934050),(1759,123323642009937538569273382),(1760,59485386955573298366970991795922845730),(1766,9298276025712023183453),(1771,113811266068646),(1773,1441218403963764753),(1774,1441182120080048145),(1775,14020088509750865256508),(1779,76169927396920719559032864),(1780,8043600154838469697559),(1781,931007081019835655304376189044),(1783,8043708259925788049435),(1784,129204428857517),(1787,96723215973965194959642656),(1788,436899746691670033),(1789,1116992773749678110),(1790,136355549462585),(1792,11806479223651947700256),(1793,792356586586802898517040226336),(1794,9298140911124588765262),(1797,1080977163420950543),(1798,1080977170870165519),(1799,11807051246232075173920),(1801,8043618185727237677083),(1802,10552181678238582693913),(1805,138550948626493),(1806,128658095661223),(1807,1117005969499996217),(1808,1135043453861175351),(1810,539769061058762446553242501160),(1811,72538648572195291275821096),(1813,9150639005135377129515),(1814,1080992565912002603),(1816,7600896314764337471503),(1819,131953476337832),(1820,9150512885652569923662),(1821,9150422813660022513722),(1822,128657491878030),(1823,9298275989428407902297),(1824,9298275991627162722397),(1825,9298086840441269624910),(1827,1135039057962475613),(1828,9298140900131283918875),(1829,66498484090639526938230929),(1832,1117024664487215311),(1836,10671595665),(1838,1080959577744703520),(1841,15503917263),(1845,8670987648569691291822),(1846,52174349017582079009859655311515041832),(1848,1116979579207491614),(1849,8855328947281171587153),(1850,101167351988383),(1852,9150512881256066572303),(1854,9298212923639857995875),(1855,9150593952648576835612),(1863,136904701304985),(1864,50031738830877),(1865,96217938993297),(1867,1080952431926452248),(1870,1139531116342124698),(1872,3800385095994014294027),(1873,203417369329699),(1876,856725236946700783730016108570),(1878,109412029908202684592807978),(1879,4612167936026800947247),(1881,1085481322938507406),(1882,136355616096376),(1884,15100797073),(1885,8634058125026035843231),(1886,981903478506119324),(1889,91277847448039477437923375),(1890,11806479223651947511833),(1891,136901480038553),(1893,11437526317883373985814),(1895,1837534625711849512),(1896,14905446625006609326090),(1901,1135033560404377661),(1902,1080959577744670752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be0e681f90b39 0x11a03fc66b008d 0x1841d840478cca 0x1fc023892480c3) (w 0x6bc42b85bc808f 0x1e8c1e88b9f059e 0x17d43d0864f03f2 0x2e6c49185ff062e)) (q (w 0x158c2278e268237 0x46c488853b0e76 0xb3c32783d103f2 0x1e543d0875f035e) (w 0x196c5cd8b9f0f46 0x229418b85ff0bea 0x11c01e807f1246 0x48c1c3864c808f))) (q (q (w 0x198c64b407f890e 0x62c4d1411b9c92 0x4fe08088aa8247 0x14220a0c79f080d) (w 0x31428084c91686 0x23d427585008377 0x32c33188210376 0x11c08d80c5027e)) (q (w 0x111c74e881a8377 0x46c062813f0196 0x6ec49281bb008e 0x46e33588f48197) (w 0x29cc15d827100ed 0x7161d881bb833e 0x132a0eaceb51245 0x1040dd40438086)))) (q (q (q (w 0x48470583b103e3 0x66436d41f3940e 0x29cc15f825716b2 0x7ca0ccc989033e) (w 0x7e602380cb0cc6 0x23fc46f80c11119 0x255c36e88cd10ae 0x4fc0ea866303f2)) (q (w 0x1a2411440c18196 0x32c06081f98d52 0xec42cb89268183 0x23946d180410332) (w 0x66606080cb027e 0x242c46984310a31 0xd920fdc8e510ba 0x1ec03e8037003a))) (q (q (w 0x2e3c0af81fb083a 0x208402187ff0fb6 0xbcc05380a5046a 0x1c240cc889300e2) (w 0x368c2fa86dd0082 0x304485885d11ca 0x4fc065804703aa 0x111c57081f2803b)) (q (w 0x26ac15c40438cc6 0x247c5868257001a 0x109c30b84070a8a 0x1445ad88d30fb6) (w 0x48402081bb0762 0x10c3548689124a 0x32c023803d027e 0xedc2a24043803a))))) (q (q (q (q (w 0x111c2fd89810032 0x207c3fe84f508e2 0x30644882f3014a 0xedc2d281770031) (w 0x13143b7830f1882 0x141c56b83eb0a8a 0x30422381670bf6 0x11c00e81170202)) (q (w 0x10c36e85f50e12 0x12ea060c0cb007a 0x141c56b8545052a 0x20843ff84470bf6) (w 0x22ac44982f3014a 0xf402186dd0182 0x7600e80cb008e 0xfb402080510389))) (q (q (w 0x238c321866b11e6 0x11c454801d1246 0x22442c18b9e8087 0x1ac441e891a8183) (w 0x522065c3171282 0xbe46078c130112 0x1abc4e887090296 0x8a406c83170d62)) (q (w 0x238c06c89070196 0x234449182a11152 0x36406080470086 0x74454831711c6) (w 0x30633f818e8087 0x1d24060819d03b9 0x22642fa80d701a6 0x325a065c89d108e)))) (q (q (q (w 0x4fe0ee81018cd6 0x235c2fa87490182 0x36406a80d1109a 0x12045a740cb8196) (w 0x37bc44c813f0dc2 0x52608b80cb027f 0x165c02080a90231 0x2e7c34482d50542)) (q (w 0x354068884d0d52 0x37bc0a4831701b2 0x482065c1170196 0x23c434483b103e2) (w 0x15c1d841498d52 0x52e18b847480af 0x7402180cb0291 0x7e444b4149808e))) (q (q (w 0x32c0a4814b0196 0x192a065c043003a 0x7642328ecb0c46 0x7741bb8b4f17da) (w 0x1efc32d89c50e92 0x2264423889d058e 0x17d43848e131c02 0x380445085950202)) (q (w 0x4062fa87091c26 0x4fa0a4c8b902e9 0x45c7098e010202 0xdda080c5f50e12) (w 0x4fe4238899033a 0x38044b482d30749 0x4fc18b8071181e 0x2aac2ca88f1009a)))))) (q (q (q (q (q (w 0x48436e85f50e12 0x1aa434480430202 0x74321803d0196 0x12645f6889a827f) (w 0xd941da84050816 0x21ec05287e7171e 0x52e05a836f1132 0x211404480230151)) (q (w 0x380437d896905aa 0x124c0a58317181e 0x1b740908041027e 0x1aa438486890202) (w 0x190c01e80cb0bea 0x10e0218047003a 0xf7a080c32510f1 0x33644a984af09a6))) (q (q (w 0x4843a1804d0756 0xab2026c6a90d12 0x19e209fcecb0cf6 0x4fc4b189bf0246) (w 0x2e82091c0d701a6 0x52e2678b4f0902 0x12740b084990071 0x124c3f3814b1136)) (q (w 0x48c36e804d014a 0x2aac1f58e1b064a 0x228444c887b18be 0x271444e88471152) (w 0x17d438483690cb6 0x10c00e8643007a 0x380a01cc0470196 0x22020b0ce1301b2)))) (q (q (q (w 0x22401180530bfa 0x4846ab858302e2 0x7ac36e86fb12d2 0x303c63080ab02c2) (w 0x1aa43448039062e 0x190c2fa870906d2 0x8e0658043003a 0x71201cc047067e)) (q (w 0x10e02085af1c62 0x25543378c6f036d 0x17d43848aab0096 0xe4021812080a7) (w 0x8c02386a90d12 0x153c3274043822e 0x14435a40ab8aa2 0x26040dd83a30762))) (q (q (w 0x11fc075857106ce 0x45c40e8ad7178a 0x16bc46840cb888e 0x2ac13540cb8196) (w 0x1e84167808903da 0x1b7437d8969035e 0x32c5cd85f5173e 0x10c01c83170542)) (q (w 0x10e011801d008e 0x157425a808d138d 0xe601c86dc8197 0x25844c084f31011) (w 0x127425d889b076e 0x29428387e70902 0xf42fd85450072 0x21ec011801d008e))))) (q (q (q (q (w 0x160a01cc04318be 0xc5c5cf8167067e 0x7401180430072 0x24cc1b2401d808e) (w 0x1400e40238976 0x7201cc667003b 0x9340d540438cc2 0x5746da40478dbe)) (q (w 0x249445283170206 0x3ae47788df119a 0x229444683171381 0x3ac081cc97124a) (w 0x2492075c0390086 0x229446680d90132 0x7401c866111be 0x234a04cc03911de))) (q (q (w 0x69469940d98296 0x2644b98b5482bb 0x5de28d864c82c3 0x8dc47f88030ff1) (w 0x23c412682770472 0x2dfc1d8839500a2 0x17d432b87090dbe 0x58401c88a5003a)) (q (w 0x58401c88cc82c3 0x2074062847482c3 0x19844528925062e 0x7404c81610cce) (w 0x32e06586dc82c3 0x66647d8245123d 0x275a0cec72b122d 0xe444641b791fe)))) (q (q (q (w 0xe445241bb82c2 0x7b4068808083ab 0x27041de82c30582 0x6dc18b8c0f0e56) (w 0x1c2442b88ff124a 0x98c32b868b0bea 0x10c0dd80d183aa 0x10e01c88cd0072)) (q (w 0x34646680d11119 0x249409e842f0ff1 0x199c4528661036f 0x10c0b0809902ce) (w 0x13145fb41bb803a 0x7561b383751a82 0x11e423e84430691 0x37a44ca87e683bb))) (q (q (w 0x398c38184a30082 0x125421441eb814a 0x7aa0f8c55b1cc6 0x7ae35484b50d12) (w 0x39420f9c4bb03b9 0x152c2b241f98a92 0x52c48b41fb8a9a 0x12ec3f5420991b6)) (q (w 0x1424264897b16f6 0x29428384470902 0x83619f88f10dba 0x219a114c173052d) (w 0x1422116c25d0632 0x1a841b5425d889e 0x96c459426b814e 0x196c4e282b104ca))))))) (q (q (q (q (q (q (w 0xabc13f89be84e3 0x86010818d0562 0x9c0f6867d1da1 0x29c08e8b8b12b6) (w 0x41c010811884ef 0x1c62010c4230dea 0x13243d7427f8d7a 0xa56033812c8507)) (q (w 0x260214bc5ff03b1 0xa6651083b307ba 0x26b43d78e93158d 0x1fe241807e855b) (w 0x237c492831d1035 0x1a2c3548743114a 0xae62fa87a10cae 0xbea166c9e903e1))) (q (q (w 0x34e45e042d789be 0x196c3c285ed086e 0x202471d8a0285df 0x38ec0a642f39156) (w 0xbe63f387c3112e 0x1ee473f814d1019 0x137c4b6414d8fba 0x5366f3814d1c7e)) (q (w 0x20dc5118a5b1959 0x77c1d842fb9052 0x78e0f183b083bf 0xec20cfc19f0761) (w 0x68c1d8406580ca 0x6560ca83b08347 0xec217ec99f0761 0x8c41d8422b8456)))) (q (q (q (w 0x92612483b08463 0x79a0f2c21503c9 0x8cc1d841e7842a 0x6860d083b08467) (w 0xec202dc05b0761 0x91c1d8406780ce 0xc6655183b0848f 0xec218dc2151819)) (q (w 0x2e241d8431d942e 0xcfe10a8af6866f 0xec2128c21504a1 0x29341d843499932) (w 0xdae52f83b086af 0xec21b7c6b90761 0x29cc1d84375956a 0xe264fd83b086ef))) (q (q (w 0xec21c9cc7d0761 0x36041d8439f9916 0xe9653a83b08743 0x343a1dacd430761) (w 0x85473543c5842a 0x64e0c983b0879b 0x1df21ebc7ab0761 0x11041d843d9842a)) (q (w 0xf7e4c483b087bb 0xec21f6cc570761 0x19541d843fb979a 0xad615a83b0882f) (w 0xec220cc92d0761 0x28941d8441f8d4e 0x10c629883b08853 0xec221dc2151cb9))))) (q (q (q (q (w 0x331c1d84441926a 0x11ae10a8edc88a7 0xec2238cebb0761 0x2a3c1d84473900a) (w 0x123e6eb83b088eb 0xec224ac9130761 0x194c1d84499920a 0x129e47083b08943)) (q (w 0xec205ec0bd0761 0x2541d844b396f2 0x4de09b83b0812b 0xec2105c20b0761) (w 0x12a41d844b78bba 0x65e0cb83b08953 0x84225fcdf10761 0x1dc1d84211842a))) (q (q (w 0x85619a83b080ef 0xec2156c2ad0761 0x22b44bd4295852a 0x7441d4335879a) (w 0x2e7a262c6630763 0x13144208317000a 0x7415088291bf6 0x39cc49f811e898b)) (q (w 0x4b4006815302aa 0x1d241a382350462 0x61421941558e12 0x195c37a8c6316b2) (w 0x132e0a98a828867 0x1912219c1430865 0xb1c0aac5f502aa 0x1447784c500ce)))) (q (q (q (w 0x134e72c864489a3 0x131416384d588d6 0x1346491800509a2 0x23ba26bc31501f5) (w 0xb1c0aac14302aa 0x136e4918005098a 0x136c26882a11055 0x4c41ab44d1800a)) (q (w 0x137e33184d089b7 0x8a270c30f10f1 0x26943774023971e 0x5040c1840b08c6) (w 0x95c0068195073e 0x132c0c282e51346 0xc3c70d8231097e 0x195c5cf82350dea))) (q (q (w 0x134426f82a10f7e 0x5062628067058e 0xd9c3ac854114fd 0xc44203868118c6) (w 0x8dc11c86f50ebe 0x196c5cf842700ba 0x6343ed87bf0cae 0x2174485891705ce)) (q (w 0x386a172c2c71156 0x1f0c5cf839f9cb2 0x504172838305ce 0x134426f84c50b2a) (w 0x39643e14141858e 0x63c3c9823f05cb 0x17d45cf87491c36 0x227445588970f7e)))))) (q (q (q (q (q (w 0x10ca11fc2c7108e 0x120456a4433858e 0x34240a186ef0462 0x2e7c11a8e1b1cb2) (w 0x137c0a082c70f7e 0x39643e84463898a 0xb1c1c18462897f 0x131426f8141047e)) (q (w 0x134672c87da88c7 0xb9c5cf8e1b062e 0x137c262823f08c6 0x23d20a0c141058e) (w 0xb1c0a0889b0706 0x24aa0a0c00509be 0x3bc214423f8706 0x914283835702a6))) (q (q (w 0x24ac48385950902 0x22a426d823f14ce 0xe0e0a084c509be 0x142411e84150d05) (w 0xe0c20acb9b0dde 0xb0c16080830fb2 0x241c42d823f14ce 0x136c26f892b1152)) (q (w 0x8fe262814111e6 0x238c3ec805b1675 0x280c5a78415103e 0x2b1202dc90710b6) (w 0x270415883bd010e 0x1d9c6d4854104c6 0x87c11b86c30d76 0x2e7c5cd82c30582)))) (q (q (q (w 0x1b7c18b890710b6 0x1d7c32b868b0dea 0x8fc6af80050cb6 0x504454892b122a) (w 0x5062ca82a109be 0x19ac0a0423f8cca 0xa842fa87090ae6 0x19840a0c005047e)) (q (w 0x15442a585e8847f 0xe0c12289248707 0x16541dec65b0f0a 0x10564528263047e) (w 0xf34081c1031075 0xf362a3823f0542 0x10541e680431075 0x1fe40628126879b))) (q (q (w 0xc5c09e843b1382 0x49e452823f124a 0x2fe416b84cf01bd 0xb0435185bd010e) (w 0x3a844e082370472 0x303c10f82b108ca 0x162c46683171736 0x49c49288571222)) (q (w 0x1e141c183cd022e 0x1d243d086df0dea 0x195c32d82630e12 0x105447788a50bea) (w 0x1411f85950542 0x249206fc1410cd2 0x8a46df4117847e 0x160c06a891106aa))))) (q (q (q (q (w 0xa8c0b8865b0ebe 0xb047368261054a 0x2e6c0d786570d16 0x1e840558709181e) (w 0x249441d83170bea 0x50411f86210b2a 0x237a06ac8a501be 0x20ec10681171372)) (q (w 0x37c06a88ef114a 0x8c206ac1410cd2 0x3140494117801a 0x1fe40a9842901f6) (w 0x39b40b888ef06ae 0x303c05582c30582 0x229418b813d1736 0x35411f8595124a))) (q (q (w 0x1a2c2fa87a10e12 0x54c1ab40d58cae 0x37c11f81b6824f 0x264a06fc141114a) (w 0x2d3c2678455070e 0x23fc46f850d17da 0xc5c5cd8c0f10ae 0x17d43d08709124a)) (q (w 0x8362de8bf8836f 0x23bc45280df036d 0x504334823f01aa 0xdec27640d5800a) (w 0x50433380d481bf 0x506173859281ab 0x6de06a80331075 0x50c1ee80c70461)))) (q (q (q (w 0x3540db8bef0346 0x6a40b6828a836f 0x2d6463183130622 0xe0c32b86f5173e) (w 0x5b6131865b0f0a 0xb040ff885b0209 0x9140b682c70586 0x1c2434587850706)) (q (w 0x98c2fa86570cb6 0x21042528144820b 0xa8441f8b1b0cc6 0x3540198829000a) (w 0x30fc44b4145836e 0x133c20584111132 0x49c71d838b0e96 0x22a444d8e590f86))) (q (q (w 0x20220d4c2a118be 0x17fc0d48e1b05e2 0x22a462f86631156 0x4140db82a11136) (w 0x51406a855b0b2a 0x4160db866b000a 0x23bc0a2cabb0c7d 0xcc41d82a109a6)) (q (w 0x248c08282c701aa 0x6a415084968353 0x1a2c3bb89a88353 0x6de18b87130dea) (w 0x22a20d4c0050351 0x156c15086630062 0x1344420403181aa 0xfac7008a891c36)))))))) (q (q (q (q (q (q (q (w 0x17d438481050cc6 0x7fe06a80330062 0x396451f86bd03e5 0x1cac3ec8bd7038e) (w 0x24ac1cb83ef062e 0x7fc41f88f30cc6 0x17d432b87090d16 0xcc150803104c6)) (q (w 0xc60d4810501aa 0xc6018866b0351 0x290a019c0e510bd 0x1401841058992) (w 0x6a601580d48063 0x10416640318062 0x35415080eb03d6 0x198401840eb8062))) (q (q (w 0x174c1e2816883d7 0x35401881eb0cce 0xedc18d816883ff 0x28da0ffc0d503fe) (w 0x98c65a85ed018a 0x16ac452865b0f0a 0x20a210fc539038e 0x155c0ee42298086)) (q (w 0x16c211fc0d50062 0x7c11441e583ca 0x7fc10f85b0803f 0x8a210fc23f076e) (w 0x1e142f68263026e 0x288421b80d50cb6 0x28c461085a7000a 0x14e40f580d5043e)))) (q (q (q (w 0x79209bc23f03fe 0x4de09b823f076e 0x196c3c2825f0bd9 0xa8409b8c21086e) (w 0x199c11f81ff0a72 0x3ac41d41378062 0x79613183bc81d7 0x140f58595114a)) (q (w 0x7ac150810283ff 0x2fb420587b48207 0x7ac06a88ab1132 0x1fe4556843a843f) (w 0x87c492813d062e 0x140f588ef0206 0x8e4160820c8207 0x6dc26788570392))) (q (q (w 0x2494565872b1736 0x229413188cd11be 0x195c0f5859511de 0x1408185f50e92) (w 0xc209bc13703fe 0xff209bc1370cce 0xc406a83b90b92 0x3aa09bc13703be)) (q (w 0xc406a82cd00ce 0x1e2408f4067826e 0x20d4240840b066a 0x98c1dc8e6313b2) (w 0x19c08188ef114a 0x19e018866701aa 0x1fe206ac59503c9 0x4f421d883b155a))))) (q (q (q (q (w 0x249418b80d50376 0x199c0f58067114a 0xc433480050062 0x19841d840318352) (w 0x20ec15080d080cf 0x19e002824f00ce 0x31407284d71381 0x3141c440d18712)) (q (w 0x35623881c7196a 0x389a068c03101a2 0x31243018b4100de 0x1c9c4918637119a) (w 0x1d7c2fa8749055a 0x17b4228865f154a 0x1e14488853b0bd2 0x246447782630cb6))) (q (q (w 0x40e72c8ac681d7 0xc4068866101d5 0x52068c8a500ce 0x19ba00ac0c501ca) (w 0xb041618679011e 0x1bc2f681bd1382 0x233429d8317181e 0x215c48889250c6e)) (q (w 0x197c55285f50e12 0x66432d87850706 0x98c03380150712 0x56452803101a2) (w 0x2294033803101a9 0x40c5f6406f802a 0x19c49288df0572 0x34400a806f0332)))) (q (q (q (w 0x1447788a50062 0x2442033c665002b 0x19a42b9406f913e 0xfac11789c081a3) (w 0x195c34585f50e12 0x34206ac2630062 0x17d438482a100ce 0x2ea200ac005002a)) (q (w 0x19e45986bf04ca 0x318a068c0311231 0x219c0c68ec30676 0x34448880eb84c6) (w 0x195c37a86df114a 0x3ac0ce4015802a 0x1f9a068c26303a2 0x8a416581f11c2a))) (q (q (w 0x108c00a85491052 0x3ae44d80310cae 0x37ec18a8127103d 0xa8401e80d514ce) (w 0x40e2ad816d058e 0x152400f837101d5 0x54414801d0062 0x542a48168803f)) (q (w 0xf441d40eb8062 0x47e00a8661007b 0x215c49287b11231 0x7c131883b0706) (w 0x3ac32d8785023e 0x19a401e401f8062 0x2aea00ac01f002a 0x206c49187bf1cb2)))))) (q (q (q (q (q (w 0x198415085c3062a 0x56452801501d6 0x24640e8872b1249 0x3ac4528263002a) (w 0x183200ac0050062 0x11643aa401f88aa 0x37f40aa403d8796 0x135400e883b0542)) (q (w 0x741508dfd1076 0x128c73140eb800a 0x4de33080ea823f 0x17ec64b4155924a) (w 0x55418b8c0f0b06 0x151445280150542 0x5b601885f50e12 0xe1c20984551c4d))) (q (q (w 0x280c6008651047a 0x56440d8e470faa 0xc5c3d082950996 0x303c16182c11736) (w 0x4f43fc85f50e12 0x229409b81551076 0x2b1c5f6419982da 0x6642fd808311be)) (q (w 0x55409e883b0ff2 0x54150854502da 0x1fe20b6c031114a 0x4f4075816d023e) (w 0x237a0ccc8a502aa 0x20c5638b5517da 0x1fe40cc81bb1076 0x5540b68015027a)))) (q (q (q (w 0x4aa00ac8ef114a 0x3144aa883b02b2 0x1fe4637804104c2 0x2e2c39589690876) (w 0xc5c5cd813d0b66 0x23fc48889251c5a 0x229432b868b10ae 0x4ae0188015026e)) (q (w 0x2e6431c811f1199 0x96413082a3044a 0x1cac5cf86df0ff2 0x23fc42b8657027a) (w 0x24647168eaf062e 0x4dc452812b124a 0x14018801501d6 0xa840648665002b))) (q (q (w 0x32433480148193 0x18e45304015800a 0x3ae150857a8193 0x2e6413082a30191) (w 0x195c36f887910ce 0x198c00a40c98582 0x4ae28e8580823f 0x4de0e58237130d)) (q (w 0x226c71d812709cd 0x47c15088a9093e 0xc5c219892a827b 0x7417d813d01aa) (w 0xc408f865b0f0a 0x2a2417284e6827b 0x34408f88a91136 0x741b482fb027a))))) (q (q (q (q (w 0x1b7c2fa87090542 0x196c3c286570dea 0x543338031023e 0x2d64190860e81a3) (w 0x1d7c2fa87090686 0xb0c6e0413d8cb6 0x19ac00280d082ab 0xe400a40d1802a)) (q (w 0x355432486128073 0xfac70d81271c76 0x1c2415088a918be 0x226c08f88ab0bea) (w 0xe4414866702b3 0x19ac00a4039802a 0x1f0a01cc03902db 0x22a454483eb073e))) (q (q (w 0xc8411c8bc88333 0xd0c5ac82ab055e 0x195c37a85f50e12 0x6743338c5e833b) (w 0x22ac01c818d026e 0x211c44e88a31142 0x1b7c06880150542 0xe6018811f0cae)) (q (w 0x47c150801d0525 0x5401c86670353 0xc406880ea836f 0x1bbc01e850881d7) (w 0x49c71f8deb13de 0xfac1898e1b0622 0x23d448b892b058e 0x1e5438482a110ba)))) (q (q (q (w 0x6dc01c811f0bea 0x14342fd88e2807b 0x8f435f878d003e 0xb0c041805b0fb2) (w 0x216c4798bd70582 0x2ac7008b9b181e 0x1514150803d062e 0x17d43d0870901a2)) (q (w 0x199c0db80390062 0x1f6a01ec16d002a 0x34654483eb073e 0x17d438481b71256) (w 0x326a0b6c03d023e 0xc5c7008df71cb2 0x1c2415080eb02da 0x47c32b868b0bea))) (q (q (w 0x6dc01e80390062 0xe600280150cce 0xf600e81a91051 0xf400a866b02b1) (w 0x1bbc22589ee81d7 0x386c18881271c7e 0xb1c1f580710626 0xa8442e88f51256)) (q (w 0x17d438480390ab6 0x1c6075803d023e 0x194447185891c81 0x5662fa87a10a1a) (w 0x1f643c6823d0d7d 0x16c0ac8083003e 0x216c5eb82c10586 0x38045cd8c0f11e6))))))) (q (q (q (q (q (q (w 0x1c2403883170156 0xf408f85f50f42 0x19ac01c80eb0206 0x1c240cc401f802a) (w 0xf400f811f0bea 0x24ac54484d080b7 0x7406a83171c36 0x7c08f85f50e12)) (q (w 0x342038c05b007a 0x47c2fa87091c02 0x10141d18bc08107 0x1b0c213805d0a7e) (w 0x37dc0648b990926 0xc5c5cd8c0f0b66 0x20c483892b10b6 0x156c02d81d100e2))) (q (q (w 0xda432b868b0072 0x47c00a85f50e12 0xf400f82a10062 0x1e94436401f800a) (w 0x54333801e8063 0x540bd8826802b 0x5ec016401f803a 0x223200fc015003e)) (q (w 0x540164039802a 0xff41ac81f0807b 0x1763358d7680b7 0x1c62348e5901dd) (w 0xd82041c5550761 0x165c02c87bb07de 0x93c2fa87091052 0x329a041c01d0106)))) (q (q (q (w 0x1d43d182d3046e 0xc5c6078c131556 0x8ec110407591ea 0x20a064ce2b0fb2) (w 0x199c041c0050aaa 0xe604180730072 0x20e41381670131 0xe400a8043104d)) (q (w 0xe40b0883a8087 0x20a021c0430133 0x10c04c8039002a 0x20e00a802d0087) (w 0x361c74b409982f6 0x3943778991158e 0x4b423e80630902 0x248c1fa800d025e))) (q (q (w 0x229401c85f50e12 0x34602180831436 0x10402a8abb0b0d 0x26446c387f880ab) (w 0x389a06ace59155a 0x103c43c84d9046e 0x14241e189911036 0x12042ab80e50dde)) (q (w 0x2434636847d00c6 0x1fe4006812f0e12 0x2641ca83f50bea 0x286c01c88cd114a) (w 0x25cc021808301a2 0xdd2041c8ef0106 0x26657282e903d2 0x1482068c1430389))))) (q (q (q (q (w 0x15145bd8e1b0992 0x28d400c848101ca 0x111c283881d08de 0x342075c4610cc2) (w 0x10c00a888d0106 0x2aec4a2858681a3 0xe4452871301aa 0x10c32b8015111a)) (q (w 0x122a06ac92301a2 0x39645638abb128a 0x38b41d580691036 0x2d5401588df1232) (w 0x1a601c88cd114a 0x2aec0038b0b16f5 0x11fc5e28019046a 0x10c068844701d6))) (q (q (w 0x20c2308015111a 0x2aec0b5400781aa 0x3444528039158e 0x198449288df00e2) (w 0x28d200cc04301aa 0x111c003846f0a8a 0x5444680830032 0x10c068806901aa)) (q (w 0x184003c8ef0106 0x10e33480068033 0x19a41d8401f803e 0xa3404c4069800e) (w 0x2ef42378bc510a2 0x1c00a8167088e 0x20e0038669003e 0xd5a04cc03d00d1)))) (q (q (q (w 0x73464240d182ae 0x3a4416784af0df6 0xd140d783ab019e 0x233446f89231232) (w 0x206c32288ff114a 0x1c4c00a80d10bc2 0x6435487430cae 0x1a404180990072)) (q (w 0x660218007003e 0x1a200fc2d50ff1 0x22ba021c0071d72 0x10c55d88a51736) (w 0x1e0028019000e 0x309a00cc19f0429 0x333c652818307ea 0x4421a827b000e))) (q (q (w 0x31ba021c015104e 0x2aac18b8c431212 0x7402140699736 0x1c5c788f88087) (w 0x1f400584ec8107 0x333c21580430106 0x209c0038011086a 0x1a021c015003a)) (q (w 0x20e420807d8cc6 0x39c45cf831706c1 0x7400388290133 0x26400340438086) (w 0x74414804302be 0x1a6464a80768087 0x229c24083df02f6 0x7400a8827033e)))))) (q (q (q (q (q (w 0x19ac04cc8310822 0x1eec01c882d000e 0xd82067c01d0086 0x1c240678e71181e) (w 0x7441480070bea 0x8ec5cd8082819f 0x33c00e88290f76 0x26441640438086)) (q (w 0x209c00c87bb0072 0x19ac00e8007002a 0x20a418a8b9f1ce2 0x10c400801d000e) (w 0x10341f04019803a 0x2d0426e87af0a12 0x8dc340866b1062 0x21e43a782cf05a6))) (q (q (w 0x20fc00386a9173e 0x20a418a88331046 0x200401c801d105a 0x1400e80190086) (w 0x6433380068033 0x303c11b84cc8033 0x1194246401d9736 0x20e0bd803c8087)) (q (w 0x23cc47a8ec50fdd 0x1c243a489eb1136 0x20c00c40998072 0x33e16786f88107) (w 0x1e845a0806908ad 0x22442fa87090e92 0x2114442888310fe 0xe4003801510f6)))) (q (q (q (w 0x3046c387fe802b 0x5bc0e782671c86 0x25a417b829b0a12 0xbcc25e80c5134a) (w 0x396419f84691c36 0x1e5438486a90e9e 0x198c32b868b0bea 0x2ab401c8547000e)) (q (w 0x24ac486801c80d3 0x241c42d88d10ffa 0x2ab4034801d9152 0x17d438486a90e9e) (w 0x1a601c80070cc6 0x226c427807511e5 0x1d62fa87a10e12 0x1c5f98abf09d9))) (q (q (w 0x34604180150a8e 0x35607283f5025d 0x1d403480d1029a 0x165433186a90e9e) (w 0x20c00a8039000e 0xb843fb40698032 0x3146ab88a31032 0x39642348e1b05e6)) (q (w 0x1f400e85f50e12 0x1c24354874f155a 0x1e2a00ec0390bea 0x1b44088b6f019e) (w 0x1b6427889b0c86 0x158c637844f0e3d 0x2e6c18b86510bce 0x1b447a822d0bfe))))) (q (q (q (q (w 0x7442d183a3074e 0x23ac51388ed19c2 0x239c42788c311e6 0x1e843ca87091136) (w 0x1adc3b989750bea 0x1b601c865b0f0a 0x1d63e981471031 0x33e3e381471019)) (q (w 0xc543a88b9305e9 0x74406786110f72 0x1b7c2fa870900ea 0x1d601c86570d16) (w 0x32601c8e790191 0xe4273858905f1 0x33c06a8074819f 0x1b400e80c900fa))) (q (q (w 0x5403486570dbe 0x543f480190106 0x25cc01e40158106 0x31ba00ac0150032) (w 0x1c240a0401d8e3e 0x8ec2c340698bea 0xe444b87c30092 0x1c33580148093)) (q (w 0x4c45b28ae2802b 0x56002801480db 0x230c4068a0311a5 0x1c333801480eb) (w 0xf601e8018802b 0x6407280151039 0x111c171846e80fb 0x1f400a803d000e)))) (q (q (q (w 0x39d415f8068802b 0x26409381530092 0x198c72c85f50cae 0xf400c8015000e) (w 0x16342408ebc8093 0x142a01cc03900e2 0x20445b78931062a 0x5402480391136)) (q (w 0x6401e85f50e12 0x199c00280070cd6 0x561758007800e 0x31d45f08dfd02c5) (w 0x1c2fa870903c6 0x3d400340198cda 0xf61f680068073 0x151c25440198032))) (q (q (w 0x1c1d280070032 0xf2418f877a8033 0xfac024c3231782 0x24640378c490b32) (w 0x215c48889231036 0x25d42fa8709111a 0x173432e40698d6e 0x13d474e89db0e0e)) (q (w 0x1c07383330b82 0x3a742d48c3a80e3 0xccc68d85c109ea 0x1a403ec00701ce) (w 0x71c00c8643049e 0x2f84038807c80d3 0x542034c01900d2 0x1a463a8be11bfa))))))))) (q (q (q (q (q (q (q (q (w 0x19b400385f50e12 0x1c63bc800680d3 0x245a041c66100d1 0x9bc00340998a76) (w 0x33e13980068193 0x1a068c32b000d 0x78c00340d583c2 0x39e073800681cb)) (q (w 0x1a074c0e9000d 0xc0400340eb860a 0x38e071800681df 0x1a07ac307000d) (w 0xc2400341038616 0x49e1868006823f 0x9b2098c01503b5 0x541344141802a))) (q (q (w 0x51e00a81d68287 0x1a0a9c275000d 0xbfc00341098212 0x566197800682af) (w 0x1a0b0c303000d 0x269c003416b92d6 0x5ee19b800682db 0x1a0ccc20f000d)) (q (w 0x5445f41a984a2 0x6de00a8be6835f 0x1a0ddc36f000d 0x337400341298252) (w 0x71663a8006837b 0x1a0e4ca4b000d 0x1f3c00341cd954e 0x74600a8d8e839f)))) (q (q (q (w 0x1a0ebc815000d 0xe9400341db902e 0x7866a3800683bf 0x1a0f1ca7d000d) (w 0xed400341e5953a 0x7ae00a832883d3 0x1a070c01501c1 0x2b4400341f18426)) (q (w 0x8361eb800683ff 0x1a107c4e5000d 0x34ac003421387b2 0x8a657c8006843f) (w 0x1a116cb05000d 0x2c8c003422f9202 0x8fe1fd8006847b 0x1a122cb0f000d))) (q (q (w 0x3dc003416382c6 0x946196800681ef 0x1a12cc417000d 0x18cc003425f8832) (w 0x98e6bd800684c3 0x1a133cb21000d 0x80c00342699672 0x7060e080068407)) (q (w 0x1a136c01513e5 0x434003426f88e6 0x9ce24a8006821b 0x1a13ac499000d) (w 0x1284003427b98e2 0xa3656c80068517 0x1a149c4b3000d 0x1f8c003420b8416))))) (q (q (q (q (w 0xa8e4d08006852b 0x1a0a7c14f000d 0x1e400342a58662 0x1e600a859a800f) (w 0x32a156c01508b9 0x5409f40cb802a 0x9de00a8276827f 0x19ea091c0150245)) (q (w 0x5401042b1802a 0x5600a819c8043 0xeb20cec0191231 0x132413287af01c2) (w 0x3cc073821f05de 0xe8c32b84230956 0x902079cbc1075e 0x2c741448df90586))) (q (q (w 0x3cc40d8e471ade 0x249403785990b76 0x215c47f88cd1222 0x17d43d08709111a) (w 0x67404188ef1076 0x1412781c70032 0x3ce18c81828107 0x2240458cc10bd9)) (q (w 0x4a4079419d814e 0x2494049881a81e7 0x4a642b88ff11de 0x198403880c501ce) (w 0x1a600280690106 0x20e3eb80eb08d9 0xe210fc24708a5 0x24c403406980d2)))) (q (q (q (w 0x24e42288851126 0x95c2f6853b1221 0x1e1465b8377086e 0x3ac1bb42418cb6) (w 0x91c1208918848f 0x6412785450106 0x45415d401980d2 0x20ea08ac103061e)) (q (w 0x195c21180410242 0x45406282418466 0x660348019033e 0x1a6062819f0481) (w 0xa0a00cc0050031 0x110c20384c10816 0x924218411586f6 0xecc08a83648483))) (q (q (w 0x45603283730e7e 0x27e45cf42838032 0x32541f580b88573 0x60c12483a10516) (w 0x17d4384830f01a2 0x179a165c293023e 0xb3666088931a4a 0x16641e789850a21)) (q (w 0x2474468892b18ba 0xfac483883f122a 0x71c0c1827d01f6 0x3942fa8709061e) (w 0xb5c0bc833885af 0x3a8c33182cb059a 0x32dc21b865b0f0a 0x47c18782b90506)))))) (q (q (q (q (q (w 0xa0e07280190526 0x102c377848108f5 0xdec1b284070886 0x1941b98065083e) (w 0x1d8c15c42cb8032 0xb2e00c86630596 0x20e216bc6630031 0x11ec41b8a5b0a2a)) (q (w 0x10400584810242 0x92410f83a11bce 0x196c3c286570846 0x37ec4478120843f) (w 0x8d404b83470f7e 0x247c05785de85c3 0x1bbc501840b122e 0x325408b847c815f))) (q (q (w 0x71c62280af0902 0x24c17080fb01ca 0x1c2400c82d7043e 0xb2c32b84230bea) (w 0x2be07280c501ce 0x166458e8c490091 0x27e451382b91022 0x23cc475884f11da)) (q (w 0x1c244ba80af1106 0xa0c07385f50d6e 0x15143eb80e5038e 0x3ac08a404981ca) (w 0xbba057c0190092 0x245208ac8ed144e 0x39f448b4117965a 0x198c10fc1170bfe)))) (q (q (q (w 0x196c5ca87850bda 0x4540578cb7086e 0x95c07281c70032 0x20a057c04901d6) (w 0x55c057820d0482 0x3942a2804901d6 0xbb412c40498032 0x20e07a8127061e)) (q (w 0x12043a480bf0299 0x1f2a057cde70bea 0x108c41888c316fa 0x25c1488657015e) (w 0xdac25e82790452 0x1c406280e701de 0x151c11f85b50106 0x20e05e80490032))) (q (q (w 0x77a057c2511515 0xb8444140838106 0x198c1708092817b 0x1aa43848689017a) (w 0x39c1b582cb0bea 0x12400c8071018a 0x60c0ca822a8127 0x24c4cc80cf0882)) (q (w 0x6414980490106 0x20e04b80948093 0x62024c0050091 0xaca024c0490cce) (w 0x2bc19c81cd033e 0xdac07f81cf01ea 0x24e0728193045e 0x45433884810835))))) (q (q (q (q (w 0x8c412b828b192a 0x1d240cf8377042a 0x199c32d87850bea 0x32dc21b81c70cc6) (w 0x67c11540958126 0x78c4674095812a 0x25e333866302a6 0x9240e784e1023d)) (q (w 0x25c04a823501fe 0x93c00280930a8a 0xdaa049c0490032 0x24e0248093048e) (w 0x92404ac1cf06ed 0x12400c809301fe 0x19453d848e8033 0x26bc34282308093))) (q (q (w 0xd1a04bc0190127 0x1c4c04b82351bfa 0x223204bc0050cae 0x95c08f40af87d6) (w 0x2fe1878102817b 0xe2077c0651c79 0x8d40244097812e 0x3ab443f40498f7e)) (q (w 0x233207ac8891102 0x246448888df1d5a 0x1043428232822b 0x53632b84230242) (w 0x25a0c9c7bf104d 0x10471e40978cc2 0x3600681ba832b 0x1bc46680791231)))) (q (q (q (w 0x9bc0a580d301ae 0x237c35b87730a8e 0x11f20cfc83b124a 0xe2006cc95001a) (w 0x6404b824f033e 0x58a04bc8ef000a 0x195c163819f8e26 0x736449892b0377)) (q (w 0x320ddc1bb11c5 0x1c443a78ba30902 0x52a006c2c702c6 0x6ec0068273018a) (w 0x542006c663039a 0x2d3c0ec87130c4e 0x221444888810cae 0x3942ca81cd001a))) (q (q (w 0x3600c80970cc6 0x344fc819f0cad 0xe4a006c0970cce 0x394006899d00ae) (w 0x198c04b400d812e 0x3402484a682a3 0x376c34041638032 0x120c39087131556)) (q (w 0x104c32b85bb0912 0x1f043468b4f17da 0x222c44888811126 0x20c0b18845110a) (w 0x640068151012e 0x2c5c226872082c7 0x10142dd83a30d02 0x37741c3840b116e))))))) (q (q (q (q (q (q (w 0x2d3c5f682890826 0x24ac6e687d9123a 0x241c42d828b11c6 0x17d438987a10092) (w 0x54404b80830cae 0x58e0b18019001a 0x1c843898ddb0f49 0x195c244848315da)) (q (w 0x2d3c2678bed0826 0x224444088930f82 0x58c4228885104e 0x640a880970106) (w 0x23ca0b1c0970cce 0x58c33388830092 0x267404b800d0032 0x1e92024c0970106))) (q (q (w 0xfac29d818f1892 0x235c46d88dd11ca 0x220446088e3109a 0x17d43a486570e26) (w 0x24a041c6b712ea 0x1e20b1c7bf046a 0x45c58a834b087a 0x58c6e688d1123a)) (q (w 0x1adc3b986570846 0x1b4c0a340798106 0xd2c0c7850d03de 0x21fc4498d2501ea) (w 0x1e4442888b1122 0x1d2432b84230106 0x1e635b87730bea 0x288c0c78c490f25)))) (q (q (q (w 0x20dc41f8841105a 0x1e441388231066 0x1adc4ba85f50e92 0x34024801902a2) (w 0x62c0a089a280f3 0x32c3d286e9014e 0xfac0c78aab163a 0x235c46d88e5058e)) (q (w 0x1c4c46088e3109a 0x17d43a486570dea 0x254c34a813e8107 0x234c1d58acb1682) (w 0x21744858917123e 0x17d43a486570dea 0x32541d0820c8197 0x2d3c240814b018a))) (q (q (w 0x8d40fa830f0196 0x1c4c16387bf07d6 0xf1c45a40cb8cae 0x336458a844d081e) (w 0x2d3c5f6834b1596 0x24ac6e688d1123a 0x20c065890710b6 0x17d43a486570846)) (q (w 0x2c5a041c6a90e86 0x2d045a78953145a 0x21fc44983ab1596 0x221444588911102) (w 0x20e2fa87490106 0x14242878acb15cd 0x338c4168a451d52 0x20c419883f105e))))) (q (q (q (q (w 0x1aa43a4874300f2 0x12400c81510bea 0x48c0264079801a 0x3ab433188f50642) (w 0x1efc1a581f5035e 0x254c21186f50ee6 0x354c32b86b713f2 0x230c47688f30572)) (q (w 0x23ac473884f11aa 0x6403c88831062 0x199c0068049012e 0x73a006c005012e) (w 0x4341bb80930492 0x3400c8049807a 0x1e60a983768033 0x36105800d0032))) (q (q (w 0x6606881590305 0x101c1b187990981 0x20e006806506f6 0x95c17786710131) (w 0x248c057830f023e 0x1e142fa87091232 0x10dc332866b0cb6 0x1c40e380e5196e)) (q (w 0x4ca041c00d0106 0x3ca049c00d088e 0x20c049409784f6 0x1994335826e8107) (w 0x199400640998a8e 0x20c04c80ee8197 0x71c08a40ef801a 0x19ac04c86b70ee6)))) (q (q (q (w 0x20e006808301de 0x1c2413a80bf015d 0x3433580830bea 0x2660c9883e8107) (w 0x2be0ab86c10bed 0x3433580830071 0xdec1b1847a8107 0x2fe36e88bb093a)) (q (w 0x34032888d1076 0x482032c083018a 0x1aa434480c5032a 0x20c032883b01ca) (w 0x27a032c00d0cd6 0x12743ea801102ca 0x1a2436e8b7d1176 0x2234466883b0d52))) (q (q (w 0x34073866b0023 0x27e0328083018a 0x19ac35b87730229 0x71c0728065013e) (w 0x2fc4464065801a 0x1aa434481210082 0x314006866b1076 0x44006409f8106)) (q (w 0x20c073809f018a 0x532008c00d0cd6 0x440328083018a 0x46006866b1076) (w 0x2c6c4208b1d1001 0x19ac01c4065907e 0x19a40028011001a 0x32008c20b001a)))))) (q (q (q (q (q (w 0x2e52030c01100c2 0x10dc12b85ed043e 0x343328cb706ee 0x44049865b0f0a) (w 0x2e7c15f83de8107 0x20a049c103061e 0x42041c061049e 0x2ba024c0830092)) (q (w 0x1240a982450f3a 0x32c03085450022 0x12400280928093 0x12600686690022) (w 0x12407583770021 0x14008804900d2 0x36105800d0cd6 0x170a008c54902d2))) (q (q (w 0x126002811f061e 0x1684008c0e50021 0x1c4030c049001a 0x40c103836a80d3) (w 0x2c0da408380c2 0x20c0c180970692 0x340348049019e 0x44038404980c2)) (q (w 0x12425b800c80c3 0x65c005831c80d3 0x394034846c8107 0xf9c1b2409380c2) (w 0x16142ea85d90076 0x11140d183dd042a 0x34068829d0bf2 0x20c0c1403b8212)))) (q (q (q (w 0x12400680170076 0xf04030811f0212 0x5e034809301ca 0x340ab80830419) (w 0x5e0248061002e 0x9ec22081a30455 0x5e0068049002e 0x1a240908041001d)) (q (w 0xdfc0e1883b0d52 0x5c06281a307ba 0x176c0bd403b801a 0xec23a8b9707ba) (w 0x27ba024c00d0022 0x2f142f7829f057e 0x5ec2408cf10516 0x15e42c285db17de))) (q (q (w 0x11d404183dd0306 0x5c07581610212 0x34008803b0cd6 0x14024801701da) (w 0x2c2ed82fc802f 0xee1b581a30466 0x2c2ba80c71929 0x5c0d1836b0466)) (q (w 0xec0064049801a 0xf400bc0170092 0x152459f80948077 0x5c01d80e50212) (w 0x7a4537403d801a 0x8ac12f80ff056a 0x5c01d81a1007a 0x5e00b8079001a))))) (q (q (q (q (w 0x95432082070459 0x8ac02b800b0272 0x5c00881a30466 0x5c3338039001a) (w 0x2c31d85e48023 0x5c15d82db00ee 0x3600680110342 0x4647a86ff1399)) (q (w 0x147a006c20b0019 0x12c42ae40178f0e 0xee32d89c50556 0x1401ec5131055) (w 0x9dc0904049801a 0x19840244057896a 0x1a64f181d080c3 0x1de12d82c10555))) (q (q (w 0x31bc43c832503a1 0x254c33b89550d9e 0x250c46f8baf0746 0x104706804b06be) (w 0x1f54492859500ae 0x23fc41d885713da 0x4f203cc6b713ba 0x1bc48c813702aa)) (q (w 0x271403b80790107 0x196c34489dd12ea 0x24942c586a90d6e 0x215c47f888d1222) (w 0x1884006854700c2 0x2552024c0050092 0x23ec63789a304ca 0x212a030c855123a)))) (q (q (q (w 0x15341d180ad0812 0x18d434e8bc106ce 0x10402880610a76 0x1adc4ee8b8b130e) (w 0x18632d89c500ee 0x8e434e854d1165 0x12d44ad8057033a 0x1dc3c286a90d12)) (q (w 0x24e0b7865b138a 0x7bc48381170a59 0x8645ac88790f7e 0x25d4030816f0126) (w 0x18632d87850d6e 0x24e10e8217008d 0x180c37282ad0bd1 0x645980010152))) (q (q (w 0x2d2204ac6630091 0x16645e083c90cde 0x12c4b18b98812f 0x1efc02b8077055e) (w 0x24ac42e890b058e 0x196c4e286a90d12 0x93402b409f831a 0x1adc4ee86a90d12)) (q (w 0x15340b9805280af 0x2d41b385670ad2 0x63435b8975014e 0x15c16382af0082) (w 0x196c4e2818d0b2a 0x258c15740af801a 0x212c03b87bf1732 0x196c4e28e1f118a)))))))) (q (q (q (q (q (q (w 0x2bc05ac04b00a2 0x15c04a809f031a 0x402057c00d0b2a 0x15a44aa8ac518de) (w 0x101c1d1836712a6 0x257421388e3080a 0x23443ec8077034e 0x2bc483885b1a26)) (q (w 0x104028804b008a 0x340c6809f00ae 0x151c1318595012a 0x271435b89750092) (w 0xe3401840af8cb6 0x69c292862d0063 0x35742ff82c707d6 0x214c47b8915122e))) (q (q (w 0x17d43848795015e 0x151c0248263012a 0x18b4018862e815f 0xb1c384879507d6) (w 0x271405e89a28063 0x6345cf865b061e 0x2bc41b883f1636 0x131c70f40af801a)) (q (w 0xa431688811a82 0x6242af85611172 0xa64488885108a 0xa411280270261) (w 0x50c5ca85e9086e 0x31bc5cc86cd0dc6 0x4840238087046e 0x22144228595096a)))) (q (q (q (w 0x1aa439786890cae 0x1adc4ee85f50f2a 0x254a014c65b0f0a 0x109c44084050746) (w 0x104677805312ba 0x1c243e08aab0052 0x224469285f513da 0x221444488271126)) (q (w 0x12400680af108a 0x43c13840af812a 0x312405681d30396 0x242c48f853b0c6a) (w 0x2bbc35b897510ba 0x2fe32d89c5031a 0x19f4624854d02e9 0x74c0e5853b185e))) (q (q (w 0x9345c58057033a 0x1adc4ba89dd096a 0x27140c68aef0f0a 0x19fc6df40c78cb6) (w 0x2e2c0ce81b103a6 0x196c3c284b512b6 0x1adc4ba818d0aca 0x1ccc45c843e8197)) (q (w 0xe342bf87650ed2 0x14943168b95089a 0x1e540c382a70552 0x18b2067c5ff0bea) (w 0x89445982c90362 0x33e0678aef0446 0x67416389df00a5 0x196c3c285f50f2a))))) (q (q (q (q (w 0xaac0b880c70bfe 0x271405f82c7055e 0x234205fc18d0cb6 0xd9c02080511d66) (w 0x27b453f80cb0fb2 0x241c42d8117123a 0x2fe35b8975017e 0x17fc3df82390061)) (q (w 0x214c47b8915122e 0x31e00685f5017e 0x2f042dd80250101 0x9944598b8b0b32) (w 0x63462485e915de 0x20fc41c88411446 0x208c419883714b6 0x271435b8975018e))) (q (q (w 0x96006865b0f0a 0x1e8c32783d106b5 0x36c048826d0502 0x1e8435486890242) (w 0x158c32d87850bd2 0x17d43ca86b712ea 0xa044a487a28103 0x19ac136867f1106)) (q (w 0x158c04880810096 0x2244692888b0bd2 0x209c16688931982 0x9442288851112) (w 0x196c3ca89750f0a 0x3405785f50d6e 0xcf2048c0950092 0x101c2058825084e)))) (q (q (q (w 0x256020800d12ba 0x2e2c0d881cb0255 0x19fc76740af92b6 0x1a7411183850362) (w 0x199c04840c78c6a 0x3182024c0050092 0x20ac1558b3301be 0x1242a381e104ae)) (q (w 0x340c6865b138a 0x1e2048c6611222 0x24443548689031a 0x12413e85470122) (w 0x9aa03cc88d001a 0x198401e4091870a 0x23fc04189248197 0x32c01e862110ae))) (q (q (w 0x25d44ee827d031a 0x1e444689110d6e 0x256201ec049001a 0x27741104079831a) (w 0x199c01e40838d6e 0x9c29781308197 0x32c3df8914804f 0x8e42fa803081bf)) (q (w 0x3448b85ff01be 0x32c48a88f710a6 0x1a206fc03d0cc6 0x1efc1618325120e) (w 0x1e40b78b5910f2 0x27c35b89dd031a 0xfda034c00d0b2a 0x2d446840e5814e)))))) (q (q (q (w 0x2b142b48367012a 0x1a411c823701ca 0x14402580450196 0xf4024827d00ae) (w 0x1aa43a7818d0b2a 0x196c4e286b712ea 0x2f2034c00d01be 0x20fc03289a301a2)) (q (w 0x63402480690196 0x196c4e285f50e12 0xf4331800d01be 0xa5c4ae888080d3) (w 0xa4441804119de 0x22142ca827d18ca 0x3494448800d104e 0x222402480cb1126))) (q (q (w 0xa601e866300d2 0xa401e86670049 0x622012c03d0cc6 0x12d40e981cb033a) (w 0x1adc4ee80830446 0x9ea034c65b0f0a 0x109c20283a318b6 0x1dcc0208cef1612)) (w 0x25644588270d6e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,18582182821590338570861046182463745049316350003076716914950154),(2,33),(3,138550747037810),(6,46),(8,76171477229708371712434272),(10,20771499876439061652454516574141038624),(11,1058469622188810394),(12,12684951709),(13,8892371075658583056529),(14,247613398103517349160107237410),(15,131951596871737),(16,1072090532207275337998464704534),(17,113813144936562),(18,69519949954337419060240416),(19,3910907925651811164178),(20,71032878224375374343462944),(21,15772475506),(22,12215115830),(23,4612231007314720849945),(24,68457777383740176032766089021243015200),(25,986399382491619485),(28,1966194),(29,69519064483546403141206063),(30,72544035498893660811845664),(33,1010265462141132823406800273433),(35,130869909538296972857040910),(36,8486322028005226135667),(38,2535583483127539207611893380538394),(41,2535600812170845502468571661484047),(42,130875075234685141326880800),(43,32040334496790677473714190),(45,136904701501582),(46,9298244500517181693982),(47,1085496718316495055),(48,2765610947132231852360316894807796113083727903),(49,14631354483),(50,792357796619683900137452863518),(51,276878198151856822903196080689049770873468726335045666),(52,21377026279406959141745650316972391807863042072590),(53,6126015639875505131857889691025419),(54,123155973865505),(55,1080992568865349731),(56,100066967896179),(57,16711803063),(58,76170591704893950937120800),(59,1396179110094872614),(60,463901001410535466),(62,9335169514414970069149),(63,517287686287241817771462964808039732551712),(64,93547158688909870902428297992709866482768113710653454),(65,26391433527310),(66,9187518998980817264755),(72,259990984923097718137762799626),(73,130869909533791174676185119),(74,40047739907532729185187108895710371855),(75,20605366676720917834794238820606951434),(76,9150404802556759113758),(77,30224916589484681816432654),(79,41875712211850445881996934708673642527),(84,1992401495543645356042),(85,208915598712892),(86,20605366676720917908702815054700265506),(87,163353316676402139969540152076684100911118),(88,623996739915699507583525322777),(89,32989040082969),(90,337594339298160581452152630247813785313295),(92,119309226369078),(93,1053958324973297819),(95,2810231495170584113164529771353087247152054303),(96,58488567415348471098147049677762215946),(97,409845160357314579),(99,411081039993172492321773273191351207444490),(100,12282405043),(103,1267245035125516594835816994291270609258354343579578183776221242998798),(106,15772000427),(108,76169927131179203210510362),(109,58830448975883),(110,9298276019114752237646),(112,3320567071050024763402),(113,10671595675),(115,14698127515),(116,14698143899),(117,12013887643),(120,247615512838154373681889140763),(123,12281856078),(124,15503999119),(125,1277980),(126,36574286124867380446691360),(128,68722698330144),(129,12617859226),(130,8154023894308744527904),(131,1288047087694594070),(133,37782879903088132489469969),(139,9150639029324633497699),(140,1288047087694561294),(141,138554639351904),(143,12617924762),(144,1288047087694594062),(146,128657491878089),(147,11946770586),(148,9298240000215954489370),(152,1342130966025822218),(154,409870999954382877),(155,11142315362309238022189),(157,12415533088),(161,1378131176279400466),(162,9150666024535729119279),(164,247615512838131851835461591067),(165,563003285842427930),(167,16711606444),(169,12282388594),(174,15571148983),(179,120408737988662),(181,12282282098),(182,12349530226),(187,63140865388218089759947553059124158536),(191,1121523862846251123),(192,67133721895107046980672862445612843040),(193,12081004712),(196,255045873156951779398740230154),(199,1010265462141227400649450840096),(200,1324114369164148775),(201,6715326478095076294686),(204,9298240006267967193242),(206,916146359717950851494646571027),(212,1139539360531824687),(213,1072086298937728802744458010638),(214,8264961083726608728111),(219,168229104672791),(220,1058472916629209118),(222,120960977617053),(223,129208120254671),(224,128105386967206),(226,139102919147677),(228,12416622746),(234,6774951275103082976967594053328927),(235,127005942538412),(236,309521584107510472900524859424),(237,12349530284),(238,127008291619020),(242,1135031363327942770),(243,128654404575279),(245,307039355139001662269479469084),(248,1085496714423672977),(249,127008291520665),(251,60150102410084754279964678472482504744),(252,9150666053128870813811),(253,196819494412326),(254,8356662278288005361759417547350045),(255,1135043460707311730),(256,1053969320290738291),(257,100616924930162),(258,1058470170803470504),(260,76170813119836344769839130),(263,10671595673),(264,594254743876049161220111196174),(265,128654807089199),(275,9298276029012705771609),(279,986388935117963421),(286,101167351980187),(289,30225064172451617707278346),(293,128658364293235),(294,166029410197518),(297,127008291545202),(302,436897548071493664),(304,12282183794),(305,132506923581613),(307,12282093682),(308,13356163186),(310,1992482575181083197450),(315,262474420197709230964178378775),(316,100067639189619),(319,8892389109848368947314),(322,1022662088029581465168818470943),(323,50583642456090),(324,14020966716625668972576),(326,1139539910623338610),(327,1135011021960085660),(330,15100797085),(332,1040451924339040370),(333,206724829847640),(337,16711606453),(338,139099832139930),(344,282280554353289553171869614098),(358,7505115550092952816780514607906870),(371,30789479956497),(416,129208120107122),(421,10551947481160811274251),(422,15089589791725851959306),(423,15503843473),(424,62476170258210127769589112657001414690),(430,1646745),(431,9298240006267967594703),(434,14228750536),(438,179227241021511),(449,203417369485362),(455,436892599731879950),(456,1135043460707606642),(458,9187559539074044993651),(461,614090803631948683272315519091),(468,510079051633395754579089604622),(489,120410617782426),(490,15089887040847741313058),(493,76170591488721168286089246),(497,1558296054712582170),(498,9298276029017134923869),(501,1441218405239021600),(505,127008291569818),(508,1504246261309063182),(511,14698586266),(512,1085494518622142578),(513,85772108693537),(526,116562259992721),(528,37783396492985339107278880),(529,3547423),(534,9150670547381374222488),(535,136903895752818),(540,2454456318477612331858072023875610),(543,1522266157712302098),(546,14295916658),(547,14698569842),(548,8043730763629938671731),(557,390664928867130294257962794742765569982496),(562,12987070831176561827872),(563,1117015867722973336),(564,10671571089),(565,1080943079164600352),(566,1053962723153625202),(571,343045836346250665029640582780883600605216),(578,15052993577442018426905),(579,1585320401323032608),(582,8276094665860160089348510792810521),(584,36271464338120168576712728),(594,1892441),(598,69520835506133846121111594),(602,17594266599438),(604,127243907139973097386860582),(605,14564294809),(607,1035915336006549520),(614,479138343840596640478122039811007288967193),(635,132504976359502),(636,93547158688892175056152168894401340796468004322033696),(637,16711999671),(639,68722698223645),(642,7018327808829524591564149137809434),(643,14698610802),(644,53332488683552),(649,9150666038282174193696),(655,15101272268),(658,563016481593032760),(660,8486511180284925698087),(666,9150404802557564420126),(670,194620672491619),(674,15705358563),(675,15436898419),(676,15705333875),(682,1695903),(683,16711885004),(684,14832836817),(695,1080990919330308294),(696,121510733349021),(699,100954161428939081547038734),(711,824185123242246158),(712,1117020816129196200),(715,1695886),(727,14698537074),(734,32947139636544433371283490),(739,9335110971468507898056),(762,413),(764,134154512908402),(777,66528238829624),(779,1058466322915647630),(780,53330005327897),(783,1135043461982617780),(788,6714970653592272502815),(794,517972787932479526),(798,96722773211589328304013344),(811,432),(813,420),(815,416),(823,213857293451274),(824,13651153631026661179442),(826,123705729695897),(828,14315123789751604543522),(830,222653386473482),(831,224852409729034),(832,15089887040847405711394),(836,3514655),(840,128657693171867),(842,1349331213576606419231832020547063060069867543),(844,100617461899378),(848,179772432990218),(852,428),(854,12214796342),(855,3383583),(859,424),(862,1085496717511073962),(866,8043600130098720235574),(867,3186983),(870,3186987),(875,129207784546474),(876,927828394320977935),(878,17594266632214),(879,3547439),(880,1769679),(881,3186995),(887,53332220182560),(890,3547447),(894,355810211233259542),(895,1008892086827352125),(897,15503843470),(905,3547457),(910,3318099),(911,1824012830304206920),(914,130306825986162),(918,3481935),(919,3514703),(920,563003285641232413),(923,9298212975317508284491),(925,63779392733266),(928,3394610786062217854990),(929,3514715),(931,12282380431),(935,3514721),(942,132504976588878),(943,3449191),(953,3481963),(959,264946977058585738679398121486),(962,3449203),(963,1058469622188712090),(977,563016481593065532),(978,15089999657227509891106),(982,563016481593196636),(983,53332488618016),(991,66524144861216),(1029,15503843343),(1038,14698102898),(1045,74962256289203565623631904),(1057,1769673),(1060,15503794342),(1068,10201333784),(1071,986399382491603098),(1072,123314123386406114666217497),(1079,127558852665527),(1081,8486322008206566809616),(1083,14631428211),(1084,4026925088),(1113,32342455257719094366240786),(1114,1747451636638908488),(1116,1824007879146070043),(1117,1013393482733314071),(1127,9298276030114096889970),(1144,355810211233259546),(1158,25841274978329),(1182,1032495794575179479632694444058),(1189,3449209),(1194,14942074387581001416719),(1195,16980508768),(1200,563003285641297949),(1201,14351814606019314769930),(1208,4543774787472882829974632714567816),(1210,3481959),(1211,16174932113),(1213,1058466873409683663),(1214,12282380345),(1217,1058466323519627468),(1222,1080983767806124125),(1223,14508844018487257410519054),(1233,1396182408629731366),(1234,1720409),(1243,247724370401951767),(1246,37783211944482009621430304),(1249,9298276037806315470904),(1250,3449143),(1252,37783211944481457986469920),(1253,37783396492986987569217565),(1258,87421711761561),(1262,3481903),(1263,1693419988130242616),(1264,1010265462141132823407404638240),(1269,7140032177226632345236223594078240),(1270,3689560502618242146321),(1271,66527433523256),(1272,130869909533786226404089873),(1274,3416445),(1275,1058470171944542378),(1279,1135006073687965820),(1297,8633787858466026315806),(1303,1135030266030686301),(1309,3383667),(1312,9297807598024261525520),(1313,4612208486565724749856),(1320,1135039055613829235),(1323,13872496542212319518776),(1325,9298275992726473170974),(1331,136349642858551),(1343,13208332681418425950255),(1348,11806461172968749006865),(1362,3416427),(1365,1441220608355901472),(1366,10671562897),(1368,139102919499930),(1372,9298086821201158496334),(1373,131951059410991),(1379,1080987069696835665),(1385,1666447868322136114),(1392,1720527),(1394,136351858401432),(1398,37783396411922744837668895),(1405,1135026963334570077),(1407,1139539913039519898),(1411,1058466322915647686),(1412,6715263390866586460175),(1416,1058466323519627465),(1422,1441220603993653277),(1428,15503868111),(1429,12765709902292852490266),(1440,12987052816778052313120),(1446,12282306713),(1447,563003285842886688),(1452,3758489632),(1453,10551749296938616569873),(1464,30789479899153),(1469,1058466873409683661),(1473,132506923425997),(1477,463901001343385614),(1479,14295441522),(1482,63779392602162),(1484,14315123789751940145186),(1487,4026990624),(1489,12987070831177367224352),(1500,123705729687694),(1506,1720463),(1514,9298140877039728304144),(1522,132506655146185),(1525,15503999159),(1526,563003285842821152),(1527,1892568),(1529,1085496717980950733),(1540,1085496717980852429),(1559,108203104088588605979025455),(1564,13651153627726985224245),(1569,14020088512500852293692),(1571,1135020366264647741),(1572,13208413748962376736809),(1574,13892837530),(1584,136351656902713),(1586,15100985398),(1587,16980033590),(1591,14905419600110645796898),(1596,132503365746742),(1610,1769615),(1615,16979836958),(1617,114363102478481),(1629,13355966618),(1632,8634112154473641828406),(1649,9298140884736309698590),(1650,1085496716705767622),(1653,132501755133982),(1655,7600878300365559554063),(1660,16711606441),(1668,9298086833846011830353),(1669,7600761199081552486428),(1673,1116991675178483832),(1679,124806650757288),(1682,9150404784419448447030),(1687,120411020419227),(1691,12349530255),(1696,12322780866295170981919),(1708,123155906756641),(1711,9150620988537844391975),(1721,8265069173412978876431),(1723,9298167939323516395550),(1732,702640715096104976),(1737,15503655095),(1749,31738066224962816346284066),(1752,113813212414094),(1753,213862125977699),(1755,549957784193497929607120731413282958934050),(1766,9298276025712023183453),(1775,14020088509750865256508),(1779,76169927396920719559032864),(1780,8043600154838469697559),(1787,96723215973965194959642656),(1789,1116992773749678110),(1794,9298140911124588765262),(1797,1080977163420950543),(1798,1080977170870165519),(1799,11807051246232075173920),(1806,128658095661223),(1807,1117005969499996217),(1808,1135043453861175351),(1810,539769061058762446553242501160),(1819,131953476337832),(1820,9150512885652569923662),(1823,9298275989428407902297),(1824,9298275991627162722397),(1825,9298086840441269624910),(1827,1135039057962475613),(1829,66498484090639526938230929),(1832,1117024664487215311),(1836,10671595665),(1841,15503917263),(1848,1116979579207491614),(1855,9150593952648576835612),(1863,136904701304985),(1882,136355616096376),(1884,15100797073),(1891,136901480038553),(1901,1135033560404377661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x22441668d250101 0x1e1444980950cce 0x222444288450cb6 0x2564458cc1104e) (w 0xd9c2d180930c69 0x109c20284070746 0x1a40208cef1612 0x1adc3b9865704fa)) (q (w 0x33044138889110a 0x36c33e40699116 0x1a2425a8121033a 0x24e32d87850d52) (w 0x86c10c80ad0ad1 0x190c0348c6f0126 0x209c660888b012a 0x9442288851112))) (q (q (w 0xf401486b712ea 0x14024827d001a 0x133c03f8ba2804b 0x1abc3a486b113ea) (w 0xc40d883468053 0x24542ff82c70c5a 0x1abc4a587090cce 0x23dc42981210d66)) (q (w 0xf601280c5122e 0x114024c9770fa1 0x3447888c9007a 0xc201ec025018a) (w 0x14c3ec40698bfe 0x11602287bd0f9a 0x212c029866711a1 0x141203fc8d3118a)))) (q (q (q (w 0x2e644718b590cd6 0x5cc2a5896300a6 0x10141b383a314fe 0x1142138617080e) (w 0x634333809f00ee 0x165402b804b0082 0x1adc4ba86a90e86 0x1b74053865b138a)) (q (w 0x1b74053807f001a 0x34478803d00ae 0xf62ca8025018a 0xe8c417805d07c5) (w 0x3142da89f7008b 0x101202bc547004a 0x1eec2138617008a 0x1e45c5823b0082))) (q (q (w 0x3140068057038e 0x192022c837004a 0x16d41dd80e70cce 0x945c581c70dae) (w 0x1142fa87090a8e 0x3441b86a90e86 0x99433e4057807a 0x37ec63782ab00bb)) (q (w 0x15c02786670132 0x271403b8045105a 0x634354865b0e86 0xf44118833106e) (w 0x2cac63c403d801a 0x185c20288810746 0x1d0c21381210082 0x1aa443f87c10d12))))) (q (q (q (q (w 0x209c44988f113da 0x3401e8845110a 0x21da01ec025018a 0x151c0908e0d06be) (w 0x1aa43448025018a 0xf441d800d007a 0x198c3308512807b 0x484706800d007a)) (q (w 0x3433186a90d12 0x327c01e8025018a 0x2442b2403d807a 0x25d442b806f14fe) (w 0x2442022c18d0d6e 0x23c4024c8c90092 0x1aa4344800d16b6 0x199c05f404f818a))) (q (q (w 0x94006803d009e 0x484025804f008a 0x9406288f10dba 0x3401e86a90d12) (w 0x17a413288b2808b 0x2e2c05785ff1892 0xe1432d87851872 0x25d4617818d0c6a)) (q (w 0x6f41ed404b8d6e 0x109434880bb077e 0x208c025404f8816 0x13c203404b9066) (w 0x262027c4091b62 0xfc42d182190cce 0x12c020804f105a 0x1adc4208a230ee6)))) (q (q (q (w 0x63441c863506ce 0x94022883b106e 0x18d2022c00d007a 0x1984030404b815a) (w 0x23c4024818d0c86 0x195c21180c516b6 0x6cc0334049801a 0x1e1410c87bf16b2)) (q (w 0x72c32d875f185e 0x1bd40c680770096 0x1744d1404f8cae 0x13c1118c6f015e) (w 0x195c37a86df00ee 0x30bc1c2804b03a6 0x63431a865b0ebe 0x208c41988391446))) (q (q (w 0x1143218049106e 0x11601e800d004a 0x14c356404998ce 0x1244498885108a) (w 0x209c36e8121033a 0x196c2118785008a 0x9401e80c50cae 0x1c0c4664025801a)) (q (w 0x394201ec0510082 0x94705804580b6 0x12600680410a92 0x234405a821b0f7d) (w 0x86c157404b80a2 0x199c381804a809f 0x104012800d0092 0x11607c80448093)))))) (q (q (q (q (q (w 0x19f403b88ff18dd 0x1bd4112822303a6 0x1b7c12684b5014e 0x15da02bc00d0cae) (w 0x16e006836703aa 0x120425189ef1245 0x16c2ba847d0af2 0x61415388cd0ff2)) (q (w 0x294354872f00ae 0x195c2118121018a 0x24642a484b5008a 0x26dc11140578cc6) (w 0x94024805680bb 0x1b146a04049993e 0x3423e836703aa 0x398c43f40578172))) (q (q (w 0x1cbc09080c500ae 0x2e401286a90d12 0x15e024888b104e 0x2e402b8e6319dd) (w 0x126012800d0092 0x1a5446f8aff03e5 0x1fe44ab838f1682 0x93406288ff1246)) (q (w 0x1d2436f80a511e2 0x17d432b84b5119a 0x12464f8663001a 0x3464f804b004a) (w 0x198c28940498cc2 0x1263308049001a 0x319a02bc6f5009d 0x128c5f740498092)))) (q (q (q (w 0x18625a80a50ff2 0x1d5c637853d1871 0x1a449140659172 0x249411c885711fe) (w 0x19e46685f50c52 0x942ad800d00c2 0x9a030c83b0092 0x9e111822503da)) (q (w 0x10dc11282a90bd9 0x1af41e98539038e 0x1e1432b86df17e6 0x14943fe40778cb6) (w 0x7cc24087ff14ce 0x1de006807703ba 0xfac0f5825b1b6d 0x239449581351172))) (q (q (w 0x19447140799216 0x277c0344065920e 0x19403fc2c70bfe 0x234a032c2390f2a) (w 0x8e403b806500f2 0x17412680c5046e 0x1c4c36f87850242 0x17d432d80a50d12)) (q (w 0x3425a86a90cae 0x19633385950ab6 0x412034c23900d1 0xedc42f84c3188e) (w 0x1de46981f306b2 0x18402480650049 0x186333806080cb 0x20cc41180690131))))) (q (q (q (q (w 0x184034c83f0bea 0x156c00680651082 0x3832030c049004a 0x196030800d0cce) (w 0x186030800d0096 0x184420806500d1 0x124012855b001a 0x2e641608b1c80c3)) (q (w 0xebc1d5896301c2 0x128c23e83671a82 0x17447f89190ff2 0x1cbc05280a7049a) (w 0x1a2449281210e26 0x195c36f84b50d52 0x2334006804900c2 0x19a032c00d1c1a))) (q (q (w 0x94032800d0ab6 0x12941a840658092 0x19e08d855b1682 0xd2c1c086a106d9) (w 0x1cdc4728d4107f2 0x1efc11b806680f3 0x1aa43a7800d058e 0x93449585f50f2a)) (q (w 0x19e32b86df001a 0x207c0af85711c95 0x1c4c5cf8b1d061e 0x22cc11240918cae) (w 0x25616082a70127 0x22e4471809103e5 0x2545cf832118de 0x247448387fd0fb2)))) (q (q (q (w 0x31405280a7049a 0x8ec35486890242 0x1b7c25a805d0472 0x8e403f800d0cae) (w 0x17d43ca855b00ba 0x1b7c006824d096a 0x1d04284405d8cae 0x238c1f288f30756)) (q (w 0x199c02e806680ff 0x234202ec54917ca 0x232c46980dd019e 0x934053805d118a) (w 0x1a242ad84b50242 0x195c37a86df0d52 0x3433385f50f2a 0x9403286670096))) (q (q (w 0x12e030800d0092 0x199c034405d9076 0x34012855b00ba 0x12e02580491082) (w 0x9a02ec5490089 0x14e421b85ed0552 0x48442b80451652 0x1a2436f8785014e)) (q (w 0x1aa432b865b096a 0x9e02e8595001a 0x12c013803d0019 0x17c43b4027804a) (w 0x92c012804b004e 0x20ec013c0250096 0x9402f804a807b 0x37ec07e4045807a))))))) (q (q (q (q (q (q (w 0x35dc2408a5b107e 0x6fc73186671062 0x9c0258049004a 0x12c1258045007a) (w 0x2aac1ea4027804a 0xf632b87130c52 0x22144228045831e 0x1aa43a788271122)) (q (w 0x31e4449887f0cce 0x124013800d111a 0x9401380b91cc6 0x2fbc1cd815c804b) (w 0xafc6c94027834a 0x12e03e81c48093 0x1760128661004d 0x18616f819b0575))) (q (q (w 0x9402e84fb0cd9 0x196028858e80bb 0x7240cd80d50305 0x19e15b82bd024e) (w 0x9402e8669004d 0x17655580f0804f 0x1b5c2ab8d2f0775 0x53c10280d50332)) (q (w 0x1232034ccf90546 0x1984034407d8f4a 0x9e01280270a8e 0xe641ce835d12e1) (w 0x2bfc1b2803f1086 0x2a201fc04b1562 0x21c06b867f10c2 0xfc06a82a48097)))) (q (q (q (w 0x8d4062804b11be 0x12d404d88f10422 0x215c70688cd11de 0x3401282a111fe) (w 0xf540c7403f804e 0x248c04d804b9556 0x3834466892511de 0x1d3c389885711fe)) (q (w 0x9c01f86a90cae 0xfe3328027801a 0x147c034c84306c9 0x484062878707fe) (w 0x9c35486891c1a 0x17404d4091801a 0x249449188df0242 0x215c04888ff1c1a))) (q (q (w 0x1aa432b86890e26 0x340138669007e 0x15bc23e40279076 0x314397854900b6) (w 0x233400686a911e2 0xb3c2418a56807f 0x36c3378679116a 0x21c5a0803f00de)) (q (w 0x1d3c3ca82370472 0x26c1c784b511e2 0x198449186a90bea 0x383446688ef1232) (w 0x9c00688ff10ae 0x120404287f8807f 0x23bc47f89e1090a 0x44c747809c80b7))))) (q (q (q (q (w 0x6f400c80350886 0x38dc32884c91c8e 0x16c340827d0c0e 0x1c243578121018a) (w 0x18442b88ff0686 0x3411c82371576 0x23bc3a984650f4e 0x119402d4019924a)) (q (w 0x377c46f403591de 0x1e9434080190c0e 0x23fc3a987a7006a 0x8dc477892510ae) (w 0x89200cc00d0472 0xa8411781c70322 0x16c45c88de80b7 0xc846378b990d8e))) (q (q (w 0x108c1a18e0f0242 0x23fc00c87130dbe 0x156c49288cd10ae 0x66006823900c2) (w 0x128c0bf856b08f9 0x66024801880b7 0xb4415d805b0ff1 0xd141a387a5057e)) (q (w 0x1d4c01a82850e12 0x23fc0068019008e 0x6649288cd10ae 0x1d3c06d834d0919) (w 0xe3c25a88f10ff2 0x6403783950d52 0x233442b88ff001a 0x6648c88ef124a)))) (q (q (q (w 0x26c389874f0095 0x6449186570d52 0x3834466892511de 0x9401f88ff10ae) (w 0x270a00cc027001a 0x11e4240849d003e 0x50c33884371246 0x24945558b990dc6)) (q (w 0x1c4c3c280870cca 0x196c04d84b511e2 0xa8433489230cae 0x233442b88ff001a) (w 0x9e040873a803f 0x9400c8e0d003d 0x31a00cc83b001a 0x14ec06d8097042e))) (q (q (w 0x195c36f824d010e 0x133403e8b9e803f 0xd6354874f08ca 0x8e426687a50685) (w 0x1d2401fc043046e 0x64404940438e12 0x12e11c8b990d8e 0xfca02dc6670031)) (q (w 0x19c12b8671086e 0x120c12e85ea80c3 0x2d046db871f0c02 0x1d3c47a892b071e) (w 0x196c3c283830d52 0x1814207849080fb 0x39042f487af0a12 0x344c13181f10a72)))))) (q (q (q (q (q (w 0xe3c02187fd0036 0x8ec2fa88f30fb2 0x1f432d87850706 0x8e432b86df049a) (w 0x156c3318595046e 0x2e646d985e88037 0x1f400d8aab0bfe 0x19c12b80c90706)) (q (w 0x31411b8239049a 0x19438986df0f0a 0x156c32b865b11e2 0x6e331859500a2) (w 0x2e6433e86c700d5 0x1ae126823918de 0x2faa00dc01b0019 0x6402d801b0a92))) (q (q (w 0x4c4112401b804a 0x1ae043806a80fb 0x75c15d856d04c5 0x290c24082bf08fa) (w 0x2063038321137a 0x195c36f824d0095 0x19ac00d408580a2 0x120c0bb401b8032)) (q (w 0xcec31784f90912 0x1acc22d89f51296 0x1e1433840918d62 0x14c32d808f011a) (w 0x8e40488119020e 0x1241d44093846e 0x1c2451d8060812b 0x234c02488d1068e)))) (q (q (q (w 0x4c00740998cc6 0x3240c181a506fe 0x3ec18781f1023e 0x26446080cd1392) (w 0x234c2ca8093018a 0x212c46886631572 0x3e006855b118a 0x1abc3848049068d)) (q (w 0x10436c800f020e 0x156c0068093012a 0x234455c884b118a 0x198c00d88d300b6) (w 0x3e01280190b2a 0x234431780771c71 0x310c0f88e428027 0x4c15f833b03ae))) (q (q (w 0x18451d87950f42 0x198c46988d11572 0x4e006823b0f8e 0x3814460808101e1) (w 0x212c46280c50026 0x4e006866311a6 0x1e14044808b0ce1 0x4c090865b00a6)) (q (w 0x3411b82390122 0x2ae442588c50ab6 0x165433188d311a2 0x18606280990027) (w 0x3540d281c102b9 0x23044e4830f0206 0x234455c80c500c2 0x186009866311a6))))) (q (q (q (q (w 0x12462384810841 0x234404c80e717de 0x11da024c66311a6 0x7c40eb82bf094a) (w 0x272c5ad80fb0f8e 0x18402488c10052 0x342ca800f0026 0x16c4688ab9118a)) (q (w 0x64331801b11a6 0x234338400f804a 0x1b7425a8053011e 0x12a009c65b0f0a) (w 0x2e52014c11d010e 0x482024c0890116 0x124637802912aa 0x14c04d40298026))) (q (q (w 0x2aac00980490052 0x195c38986df0846 0xa84006800f1196 0x2ae442588c50ab6) (w 0x6c469805b11a2 0x13dc01280190cc6 0x72007c0190036 0x38fa00dc6030c02)) (q (w 0x6c30989ff169a 0x26c0ed82bf0392 0x1d3c36f8b41049a 0x1aa432b838f018a) (w 0x242c75a826311e2 0x151c00680510cc6 0x1d74335866311ea 0x3c02d8019004a)))) (q (q (q (w 0x6ac11b801e8037 0x1bf4483891d122a 0x1b7c028824d11e2 0x404b401d8cae) (w 0x14ec11b823901b6 0x245c485891f0356 0x934043801d0cc6 0xa8402886fd11e2)) (q (w 0x1e1432b86df0e26 0x6c3ae800d0cb6 0x16c0078019004a 0x6ac555806a8003) (w 0x93438988f7122a 0x12ec034401b8dbe 0x10c479401d87fe 0x2fcc00e866b0ffa))) (q (q (w 0x7648380c5001a 0x190c1f282890485 0x238c1a5866b120e 0x1a2448381ab003a) (w 0x17d43d087130d52 0x23c404386df049a 0x3432b80510dfa 0x113c2de87ac803b)) (q (w 0x50c338843f06a6 0x31bc5cc871d0dc6 0x9340d582370472 0x7e3898aab0dbe) (w 0x2ac316833b00c9 0x1e54150801f0a9a 0x196c3c285f50f42 0x23c4043865700a2)))))))) (q (q (q (q (q (q (q (w 0x1f2014c5ff0dfa 0x8dc5cc81890d9a 0x12e36f824d0356 0xd2c025826d0705) (w 0x6c00e8aab0052 0x1bf4478824d010e 0x1a242a382a100a2 0x195c36f87130d52)) (q (w 0x1654006865b0f0a 0x12c06b801e8037 0x1e1435486890242 0x195c3898aab0cb6) (w 0x14c00ec0130092 0x234406e80130092 0x6c46488c51096 0x190c00682a10b2a))) (q (q (w 0x17a40db8b9e8037 0x19f430383210dce 0x36c11b80c70312 0x247448a81170356) (w 0x93432d8785120e 0x21c32b86df00a2 0x6aa00fc6fd11e2 0x93447b890f010a)) (q (w 0x21c32b86df00a2 0x9a014c6fd11e2 0x1b7c126801d0a76 0x9b200ec5ff0cae) (w 0x152c47d838301b6 0x7c5558029003a 0x1bf4478824d010e 0x195c36f871300a2)))) (q (q (q (w 0x14a00fc65b0f0a 0x37400e80130092 0x2324462884b11a2 0x4321801b003e) (w 0xa84006805b001e 0x62000c019004a 0x63c675400f8cc6 0x8dc11c80138d02)) (q (w 0x4a00dc8331046 0x21e45ac832505a6 0x3c4208aab0036 0x1aa432b874f0e26) (w 0x20b441988230032 0x402d883f001a 0x3e01280730003 0x2ca429c825715a5))) (q (q (w 0x4840628e5100ce 0x1aa432d86890f0a 0x202c0008025001e 0x3c00081f90002) (w 0x2c442e3835e8027 0x2b8437088770886 0x12f40d440198a8e 0x17b46518a5104ae)) (q (w 0x1f54037841d0e76 0x120414d89ed1246 0x1b8443b843708be 0x1e1442b801915c2) (w 0x4c2fa865b0f2a 0x4e0078001001a 0x21bc43b85d9160d 0x4c012820106fa))))) (q (q (q (q (w 0x260c43b40198002 0x4c00ecc090dc2 0x7e00080190a8e 0x17ac1738a41022d) (w 0x34dc12b82bf0bda 0x2b842cb84370e8e 0x34013c66312ee 0x6432d87850026)) (q (w 0x7c0128001001e 0x3f2009c83b001f 0x12046bb84bb1ce2 0xde4731805f19ca) (w 0x19ac52d8831107e 0x3c00986670cc6 0x7441d40198002 0x3c00080190a8e))) (q (q (w 0x40128201001f 0x1e1433380268033 0x3c00c80130cb6 0x1400680250002) (w 0x79a007c4690003 0x84c038827902fa 0x128c37781ac8027 0x2b1c0068bef0902)) (q (w 0x71c2564019801e 0x3c00c8abb00e2 0x38c094400f801a 0x40078019818a) (w 0x154097400f8cc2 0x4007801d8cae 0x43308019001a 0x666268000801f)))) (q (q (q (w 0x21dc007401f801e 0x14000801f01d2 0x342348144801f 0x7e4778001001e) (w 0x248c46f898d0871 0x215c46688ff11de 0x3a40718877004b 0x3c000801f018a)) (q (w 0x400e800c803f 0x4ec11e401d803e 0x3a40628024803f 0x4007801d01c6) (w 0x400e80e910ee 0xc9c685400f800a 0x89c58e8e7e803b 0x27ac72c8a2f0a12))) (q (q (w 0x1c4c354874f18c2 0x396437f40258cae 0x16ac0198de6804f 0x2fbc42480f90902) (w 0x8ec43940298012 0x20c36f82250052 0x4bc02086630cae 0x1c40e3800d08d2)) (q (w 0x18a014c00f0002 0x401480339976 0x1efa014c00d0026 0x199c3e588f30476) (w 0x220c007800d08d2 0x1f62014c0290002 0x37468484110ce2 0x196c5ca86ef0f0a)))))) (q (q (q (q (q (w 0xaf421b848104ae 0x11a40048bc5192a 0x4333812f0cc6 0x3a014c029001e) (w 0x27543f740418cc6 0x13fc173881105aa 0x1f2c11d804111ea 0xa4479800d08d2)) (q (w 0xa600780010cce 0x342411d87a30fb1 0xa2020c7af10f2 0x79c08140198032) (w 0x10400e8d088053 0x442438025155a 0x1aa43a78663145e 0x3a4071800d0cce))) (q (q (w 0x76000800f0032 0x10dc58e828711c9 0x8f423c82bf01f6 0x1c4c07180e9018a) (w 0x4428484810cae 0x3c3318667145e 0x400c80e901c6 0x1554000400f803a)) (q (w 0x1f6a007c005001e 0x3a008cb9f1b12 0xb9c00840198cd2 0x7624d8c948023) (w 0xcc3c3851f08f9 0x400680131976 0x740974013801e 0x325400b8062803b)))) (q (q (q (w 0x2c000812f001e 0xa2005c001025e 0xaf43328ae5051e 0x4bc00482950576) (w 0x34009801d0016 0x433a800f0002 0x3ae40074009801e 0x100c235400b8002)) (q (w 0x4e3358c6101c6 0x38c2018abb003d 0x2c00c80130cd6 0x4004800f001a) (w 0xc2248bc48017 0x56c00480e91772 0x600780010016 0x31413040038072))) (q (q (w 0x3402880010242 0xa004c00101ee 0x4015400b8cc6 0x1f9401f8892801f) (w 0x195a009c8851106 0x8dc00a40178042 0x5b200ecb590033 0x19ac001401f8002)) (q (w 0xa6314800c804b 0x230c3f5861910fd 0x3043fe40298052 0x35c3f787f10ffe) (w 0x20740098de9014a 0x1b7c0628087049a 0x23c437e874f0e26 0x199c02886a90cae))))) (q (q (q (q (w 0x4e000800d0072 0x29400a821b0969 0x212c3f5887f11a6 0x199c6308013118a) (w 0x401482370072 0x4e0058d59001a 0xa605983250029 0x21042fa80430c31)) (q (w 0x3400588331046 0x209c418882d1ab2 0x4e01280130fbe 0x1aa43448009193d) (w 0xd2015c0131ab2 0xac42080430202 0x20cc3ef8831121a 0x17d434480091046))) (q (q (w 0x407b800d0d52 0x4e0128d590026 0xae00080e904c1 0x3b6a019c0e908d9) (w 0x7ec1584035897e 0xabc15580a302e2 0x2cc11b8035031a 0xb1430c8b71121a)) (q (w 0x1bd40028001001a 0xd632d875f0cae 0x14a447a82c50051 0x213c47387ef1106) (w 0xa014c001001a 0x63400a403f8cce 0x1f843ff87f5064a 0x3c01a8b9f0fe2)))) (q (q (q (w 0xb43318005001a 0x3c01440158002 0x560028663002a 0x3ec28483271c7d) (w 0x144f58e5915f6 0x23d201ac5f50e92 0xcc01a81ad004e 0x140008663173e)) (q (w 0xc01f8c61002a 0x56012800d0026 0x1c2c4b0893d11a9 0x11f458e83270902) (w 0x38c1348a2f01f6 0x54c4be8261018a 0x4c0158001000e 0x1b400a80030cc6))) (q (q (w 0x4e001866b0026 0x16ba00ac00104a5 0x52a013c0130002 0x1ffc3fa802b84ee) (w 0xce05288590fc2 0x10b200ac0150025 0xe45948125088a 0x5400083411cc6)) (q (w 0x12d200ac013007e 0x3432b8b5900ae 0x12d40618052806b 0x221444088911126) (w 0x340138035108a 0x3dc01f8c610016 0x9e000801307d2 0x111c45d846712f5))))))) (q (q (q (q (q (q (w 0xd61f480f702ce 0xc8409080d70095 0x14c32b8b9f0846 0x222444888930142) (w 0xcc42288850fca 0x165401380351bd2 0x54630800b001a 0x4c1f480f7007e)) (q (w 0x2c444040278002 0x19ac15780290fca 0x144c5ac84b50436 0x3dc32b86f5001a) (w 0xac2019c00107d2 0x29c01d87f10fc2 0xd6000800d014a 0x224c632802f0051))) (q (q (w 0x37a401a87e51122 0x2e7c11b82390066 0x9c2a2839116b2 0x54630800b001a) (w 0x4c1f480f7007e 0x640c940278002 0x400688331046 0x21040c68019904e)) (q (w 0x209c014c837107e 0xfc6308015004e 0x4c1f480f7001a 0x1554002800b0002) (w 0x7449540138026 0x34483885b1abe 0x8446440158002 0x3400086570dfa)))) (q (q (q (w 0x400b800c803b 0x8639888d2802f 0x9e000842f0025 0x1f02017c0010a0d) (w 0x13c45bd403393e2 0x4223802f0976 0x9e013866d0026 0x263c6b980510041)) (q (w 0x5e42c885df046a 0x3ec2fc85590c3e 0x39c0e380eb16f6 0x9fc24084bb018a) (w 0xd7440e8b8f0e4a 0x4c000844708f2 0x3c00686670cc6 0x39c4004021804e))) (q (q (w 0x111c4d2881d12c2 0x846fd88311082 0x9c33386630002 0x4a010c0010b5e) (w 0x9e00081531d8e 0x5b45a682d90305 0x4013866d051a 0x35413f402f8026)) (q (w 0x2d340ff82d91a3e 0xbc331866702da 0x8600980010042 0x238c495802b002d) (w 0x3448a885b11e6 0x245c02288c8802f 0xae47b885311d6 0x268c2a681710561))))) (q (q (q (q (w 0xac017c18d0972 0x271405382370472 0x743df8b9f0e9e 0x5c16386a90cb6) (w 0x5e000800d0b2a 0x1aa401e874f031d 0x220c448887f1126 0x5c00ec845110a)) (q (w 0x3c0058021001a 0x2e0c011400f807e 0x3c00180010026 0x37ec0dc8028801f) (w 0x2c01f800f104e 0x18f2007c001001a 0x347c10180d50b8a 0xafc16e82d903ca))) (q (q (w 0x243578709003e 0xc00086630026 0x6c1a34009801e 0x1c243a4860b0c4e) (w 0x20bc2fa81d90a12 0x20cc4188ce3107e 0x198c33380070012 0x84001800f01ee)) (q (w 0x942ca8001001a 0x13c3df4007800a 0x1bf425a88d11c3e 0x1d2004c65b138a) (w 0x314073848111e2 0x34000881d0a0e 0xa6425d400f8016 0x4c000800f1cc6)))) (q (q (q (w 0x2344028807e801f 0x1a547124017923a 0x27bc31684830aa2 0x2d0403c8aab1b56) (w 0x1e543a48709071e 0xb1c053872d0bea 0x9343df8239046e 0x60200dc6b713ba)) (q (w 0x381446988c51172 0x934090801b1182 0x1adc4ee85f50e12 0x364460401b8f7e) (w 0x6e00d8051023a 0x2354461805d0099 0x239c42788f511da 0x2400b87bf0036))) (q (q (w 0x1aa44fa87090d12 0xfc006865f0bea 0x2c00780010ab6 0x2a245ea4009800e) (w 0x17d428487091b9a 0x213c4f687ca802f 0x12044bb801711ce 0xfc00680091cc6)) (q (w 0x26005800f0006 0x44401b84bb17dd 0x1dfc3e080c502be 0x34677887f0216) (w 0x1d4a00bc4cf0026 0x12045d1834f0066 0x420080171cc6 0x344408885108a)))))) (q (q (q (q (w 0x2bb41878327100e 0x22444498881099e 0x3c00488831116 0xfc00380030016) (w 0xfc331882a8013 0x111c5708009001a 0x151400083910002 0x3e01f8009000e)) (q (w 0x52c14482c30291 0x238c1f28015026e 0x216c479891d1256 0x17d43848907122a) (w 0x5600686b713ba 0x245a00bc04f0969 0x214c46d820900ba 0x6e2fa870911ee))) (q (q (w 0x2714000802f0019 0x7c00d88ea803f 0x8dc11c8017014e 0x5416387bf07d6) (w 0x17d4384865f13ea 0x3c005865b138a 0xfc0048007001a 0x1ec01b80228013)) (q (w 0x57c0298047046a 0x1640a5880701a6 0x1f04244840b03fa 0x744f68b4f17da) (w 0x220c44888931102 0x195c0048845110a 0x34007800b0bea 0x2601f80130002)))) (q (q (q (w 0x2a94018864703ed 0x61c0c68217046e 0x64c29a865f0bea 0x20cc41188410032) (w 0x20fc6fd8827001a 0x2464f80071072 0x3e0138009807e 0x1a644678e1d02d5)) (q (w 0x3c00081530026 0x1400480070016 0xc9c7104007804a 0x1c245568df70022) (w 0x3ec009800d0bea 0x199c0168013041e 0x1400380030cc6 0x4b405b847c8007))) (q (w 0x54c15b826704d2 0x4c00080070006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h31 h32 h55 h56 h59 h61 h67 h69 h75 h95 h96 h107 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3940,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),Z2968⟩,⟨⟨(R u1 Z411 1),Z4040,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1293 18),Z2223,Z3328⟩,⟨⟨Z704,(R Z4146 u56 56),Z704,Z704⟩,Z1479,Z2376,Z3595⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),(R Z2673 u56 56),Z3833⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3960,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1153 u31 31) u55 55),Z2043,Z3071⟩,⟨⟨Z513,Z4059,Z513,Z513⟩,Z1341,(R u107 Z2258 107),Z3439⟩,⟨⟨(R Z748 u31 31),(R Z4162 u56 56),(R Z748 u31 31),(R Z748 u31 31)⟩,(R u32 Z1513 32),(R Z2456 u64 64),Z3641⟩,⟨Z961,Z1850,(R Z2725 u61 61),Z3873⟩⟩,⟨⟨⟨Z300,Z3980,Z300,Z300⟩,(R Z1205 u56 56),(R Z2088 u43 43),(R Z3121 u123 123)⟩,⟨⟨(R Z616 u75 75),Z4104,(R Z616 u75 75),(R Z616 u75 75)⟩,(R u32 Z1395 32),(R (R Z2325 u111 111) u125 125),Z3493⟩,⟨(R u32 Z787 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2513,Z3738⟩,⟨(R u82 Z1011 82),(R (R Z1904 u69 69) u97 97),Z2781,Z3901⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4018,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1247,(R u98 Z2148 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z643,Z4130,Z643,Z643⟩,Z1430,Z2351,Z3546⟩,⟨Z816,(R u98 Z1740 98),Z2610,Z3789⟩,⟨Z1058,(R u98 Z1944 98),Z2912,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3945,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),Z2977⟩,⟨⟨(R u1 Z420 1),Z4044,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),Z2240,Z3337⟩,⟨⟨Z715,Z4150,Z715,Z715⟩,(R (R Z1496 u95 95) u125 125),Z2380,Z3614⟩,⟨Z924,(R u34 Z1811 34),Z2681,Z3840⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3965,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1176 u95 95),Z2052,Z3091⟩,⟨⟨(R (R Z536 u3 3) u43 43),Z4063,(R (R Z536 u3 3) u43 43),(R (R Z536 u3 3) u43 43)⟩,Z1355,Z2275,Z3452⟩,⟨⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z4166,(R (R (R Z773 u75 75) u95 95) u111 111),(R (R (R Z773 u75 75) u95 95) u111 111)⟩,Z1525,(R Z2461 u64 64),Z3680⟩,⟨(R u18 Z971 18),Z1860,Z2736,Z3880⟩⟩,⟨⟨⟨Z310,Z3989,Z310,Z310⟩,Z1215,(R (R Z2115 u73 73) u97 97),Z3196⟩,⟨⟨Z620,Z4108,Z620,Z620⟩,Z1403,Z2329,Z3500⟩,⟨(R u32 Z793 32),(R u34 (R u1 Z1663 1) 34),(R (R Z2539 u81 81) u97 97),Z3758⟩,⟨Z1025,(R u34 Z1911 34),Z2789,Z3908⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4025,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1256,(R u98 Z2157 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z660,Z4134,Z660,Z660⟩,(R Z1446 u96 96),Z2358,Z3561⟩,⟨(R Z828 u96 96),Z1752,(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨(R (R Z1074 u69 69) u81 81),Z1958,(R (R Z2934 u59 59) u61 61),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3952,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u82 Z1121 82),Z2020,Z2992⟩,⟨⟨(R u1 Z426 1),Z4048,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),(R Z2247 u43 43),Z3385⟩,⟨⟨Z721,(R Z4154 u56 56),Z721,Z721⟩,(R u32 Z1501 32),(R u63 Z2392 63),Z3618⟩,⟨(R Z941 u3 3),(R u98 Z1826 98),Z2697,Z3849⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3972,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1180 u95 95) u119 119),Z2057,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z604,Z4085,Z604,Z604⟩,(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3462⟩,⟨Z777,Z1535,Z2479,Z3692⟩,⟨(R u18 Z983 18),Z1877,(R (R Z2750 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨Z320,Z4002,Z320,Z320⟩,(R Z1229 u96 96),(R u34 Z2125 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z630,Z4112,Z630,Z630⟩,(R u32 Z1411 32),Z2333,Z3524⟩,⟨(R u32 Z797 32),(R u34 Z1714 34),(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨Z1038,(R u34 Z1922 34),Z2802,Z3912⟩⟩,⟨⟨⟨Z377,Z4029,Z377,Z377⟩,Z1265,Z2166,Z3318⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4138,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1455,Z2363,Z3577⟩,⟨(R u18 (R u1 Z838 1) 18),Z1778,(R (R Z2642 u119 119) u123 123),Z3805⟩,⟨(R u18 Z1082 18),Z1971,Z2948,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),Z3956,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1132,Z2039,Z3001⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,(R u82 Z1329 82),(R u107 Z2254 107),Z3424⟩,⟨⟨Z725,(R Z4158 u56 56),Z725,Z725⟩,Z1507,Z2435,Z3633⟩,⟨(R u67 Z951 67),(R u98 Z1836 98),Z2710,Z3861⟩⟩,⟨⟨⟨Z293,Z3976,Z293,Z293⟩,(R u32 Z1187 32),Z2070,(R u128 Z3114 128)⟩,⟨⟨(R Z612 u75 75),(R Z4095 u56 56),(R Z612 u75 75),(R Z612 u75 75)⟩,(R (R Z1391 u75 75) u123 123),Z2309,Z3467⟩,⟨(R u32 Z783 32),(R Z1552 u96 96),Z2488,Z3706⟩,⟨(R u82 Z1000 82),Z1892,Z2761,Z3896⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4011,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1236,(R u34 Z2134 34),(R u128 Z3216 128)⟩,⟨⟨Z634,Z4126,Z634,Z634⟩,Z1423,Z2342,Z3539⟩,⟨Z808,(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨Z1046,(R u98 Z1937 98),(R u128 Z2902 128),Z3916⟩⟩,⟨⟨⟨Z402,Z4033,Z402,Z402⟩,(R (R Z1285 u73 73) u81 81),(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),Z3323⟩,⟨⟨Z695,Z4142,Z695,Z695⟩,(R (R Z1471 u31 31) u61 61),Z2370,Z3589⟩,⟨(R u82 Z907 82),(R u107 Z1789 107),Z2647,Z3816⟩,⟨(R u18 Z1089 18),(R Z1982 u55 55),(R (R Z2961 u123 123) u125 125),(R Z3936 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3941,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u82 Z1108 82),(R Z2006 u111 111),Z2969⟩,⟨⟨(R u1 Z414 1),Z4041,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1297 18),Z2235,Z3331⟩,⟨⟨Z706,Z4147,Z706,Z706⟩,Z1481,Z2377,Z3596⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1801 34),Z2678,Z3835⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3961,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1154 u31 31) u55 55),Z2044,Z3085⟩,⟨⟨Z515,Z4060,Z515,Z515⟩,Z1343,(R u107 Z2259 107),Z3441⟩,⟨⟨(R Z749 u31 31),(R Z4163 u56 56),(R Z749 u31 31),(R Z749 u31 31)⟩,(R u32 Z1514 32),(R Z2458 u64 64),Z3642⟩,⟨(R u67 Z962 67),Z1852,(R (R Z2726 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨Z302,Z3981,Z302,Z302⟩,Z1211,(R u107 Z2091 107),Z3177⟩,⟨⟨Z617,Z4105,Z617,Z617⟩,(R u32 Z1399 32),(R (R Z2326 u111 111) u125 125),Z3495⟩,⟨(R u32 Z789 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2525,Z3739⟩,⟨(R u82 Z1012 82),Z1905,Z2782,Z3902⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4020,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1248,(R u98 Z2151 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z647,Z4131,Z647,Z647⟩,(R Z1442 u96 96),Z2354,Z3553⟩,⟨Z818,(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨Z1064,(R u98 Z1948 98),Z2921,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3947,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u82 Z1115 82),Z2011,Z2978⟩,⟨⟨(R u1 Z421 1),Z4045,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),Z2241,Z3339⟩,⟨⟨Z718,Z4151,Z718,Z718⟩,(R (R Z1497 u95 95) u125 125),Z2381,Z3615⟩,⟨Z926,(R u34 Z1812 34),Z2682,Z3841⟩⟩,⟨⟨⟨Z247,Z3967,Z247,Z247⟩,(R (R Z1177 u95 95) u119 119),Z2053,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z565,Z4064,Z565,Z565⟩,(R (R Z1363 u31 31) u59 59),Z2276,Z3456⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4167,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1532,(R u128 Z2473 128),Z3682⟩,⟨(R u18 Z972 18),Z1866,Z2745,Z3881⟩⟩,⟨⟨⟨Z314,Z3993,Z314,Z314⟩,Z1218,Z2117,Z3197⟩,⟨⟨Z621,Z4109,Z621,Z621⟩,Z1404,Z2330,Z3505⟩,⟨(R u32 Z794 32),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨Z1027,(R u34 Z1916 34),Z2795,Z3909⟩⟩,⟨⟨⟨Z353,Z4026,Z353,Z353⟩,Z1259,(R u98 Z2158 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4135,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1447,Z2359,Z3572⟩,⟨(R Z829 u96 96),(R (R Z1768 u3 3) u43 43),Z2630,Z3800⟩,⟨Z1076,Z1959,(R (R Z2935 u59 59) u61 61),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3953,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1126,Z2026,Z2995⟩,⟨⟨Z478,Z4049,Z478,Z478⟩,(R u82 Z1323 82),(R u107 Z2250 107),Z3395⟩,⟨⟨Z722,Z4155,Z722,Z722⟩,(R u32 Z1502 32),(R u63 Z2396 63),Z3619⟩,⟨Z948,(R u98 Z1827 98),Z2699,Z3854⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3973,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1181 u95 95) u119 119),Z2058,(R u128 Z3110 128)⟩,⟨⟨Z606,Z4088,Z606,Z606⟩,(R (R Z1388 u75 75) u95 95),(R Z2300 u61 61),Z3463⟩,⟨Z778,Z1536,(R u128 Z2480 128),Z3697⟩,⟨(R u18 Z985 18),Z1880,(R Z2751 u125 125),Z3885⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4005,(R Z323 u3 3),(R Z323 u3 3)⟩,(R Z1230 u96 96),(R u34 Z2128 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z631,Z4113,Z631,Z631⟩,(R u32 Z1412 32),Z2335,Z3525⟩,⟨Z804,(R u34 Z1723 34),(R u98 (R u82 Z2577 82) 98),Z3764⟩,⟨Z1039,(R u34 Z1924 34),Z2805,Z3913⟩⟩,⟨⟨⟨Z398,(R Z4030 u56 56),Z398,Z398⟩,Z1268,(R u107 Z2198 107),Z3319⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,Z1464,Z2364,Z3578⟩,⟨(R u18 (R u1 Z840 1) 18),(R u67 Z1779 67),(R Z2644 u123 123),Z3806⟩,⟨(R u18 Z1083 18),Z1973,Z2958,Z3933⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z3957 u56 56),Z184,Z184⟩,Z1135,Z2040,Z3015⟩,⟨⟨Z498,Z4056,Z498,Z498⟩,(R u82 Z1331 82),(R u107 Z2255 107),Z3432⟩,⟨⟨Z726,Z4159,Z726,Z726⟩,Z1509,Z2446,Z3635⟩,⟨Z952,(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z3977 u56 56),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1190 32),Z2074,(R u128 Z3115 128)⟩,⟨⟨(R Z613 u75 75),Z4097,(R Z613 u75 75),(R Z613 u75 75)⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2311,Z3488⟩,⟨Z784,(R u32 Z1617 32),Z2499,Z3726⟩,⟨(R u82 Z1007 82),(R (R Z1900 u69 69) u97 97),Z2762,Z3897⟩⟩,⟨⟨⟨Z334,Z4013,Z334,Z334⟩,Z1239,(R u34 Z2135 34),(R u128 Z3217 128)⟩,⟨⟨Z637,Z4127,Z637,Z637⟩,Z1424,Z2343,Z3540⟩,⟨Z810,(R u98 Z1736 98),Z2594,Z3784⟩,⟨Z1048,(R u98 Z1938 98),(R u128 Z2903 128),Z3917⟩⟩,⟨⟨⟨Z403,Z4034,Z403,Z403⟩,(R (R Z1286 u73 73) u81 81),(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3324⟩,⟨⟨Z697,Z4143,Z697,Z697⟩,(R Z1472 u61 61),Z2371,Z3591⟩,⟨(R u82 Z909 82),(R u107 (R u67 Z1790 67) 107),Z2655,Z3817⟩,⟨(R u18 Z1094 18),(R Z1983 u55 55),(R (R Z2964 u123 123) u125 125),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3943,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),Z2971⟩,⟨⟨(R u1 Z415 1),Z4042,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1299 18),Z2236,Z3333⟩,⟨⟨Z707,Z4148,Z707,Z707⟩,Z1490,Z2378,Z3602⟩,⟨Z917,(R u34 Z1802 34),Z2679,Z3837⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3963,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1155 u31 31) u55 55),Z2045,Z3086⟩,⟨⟨Z518,(R Z4061 u56 56),Z518,Z518⟩,Z1344,Z2262,Z3445⟩,⟨⟨Z752,(R Z4164 u56 56),Z752,Z752⟩,(R u32 Z1515 32),(R Z2459 u64 64),Z3644⟩,⟨(R u67 Z963 67),Z1854,Z2732,Z3875⟩⟩,⟨⟨⟨Z308,Z3983,Z308,Z308⟩,Z1212,(R u107 Z2093 107),Z3194⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,(R u32 Z1400 32),(R Z2327 u125 125),Z3496⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2537 u81 81) u97 97),Z3745⟩,⟨Z1021,(R u34 Z1906 34),Z2783,Z3904⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4022,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1251,(R u98 Z2152 98),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z648,Z4132,Z648,Z648⟩,(R Z1443 u96 96),Z2356,Z3559⟩,⟨Z821,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2616 u55 55) u59 59),Z3793⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1949 98),Z2922,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3949,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u82 Z1119 82),Z2013,Z2989⟩,⟨⟨(R u1 Z423 1),(R Z4046 u56 56),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),Z2242,Z3341⟩,⟨⟨Z719,Z4152,Z719,Z719⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z2385 63),Z3616⟩,⟨Z935,(R u34 Z1813 34),Z2692,Z3847⟩⟩,⟨⟨⟨Z249,Z3969,Z249,Z249⟩,(R Z1178 u119 119),Z2055,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z588,Z4079,Z588,Z588⟩,(R (R Z1364 u31 31) u59 59),(R Z2297 u61 61),Z3458⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1533,(R u128 Z2477 128),Z3684⟩,⟨(R u18 Z974 18),Z1867,(R (R Z2747 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨Z315,Z3997,Z315,Z315⟩,Z1224,(R u34 Z2119 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z622,(R Z4110 u56 56),Z622,Z622⟩,(R u32 Z1406 32),Z2331,Z3517⟩,⟨Z795,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨Z1032,(R u34 Z1917 34),Z2800,Z3910⟩⟩,⟨⟨⟨Z356,Z4027,Z356,Z356⟩,Z1260,(R u98 Z2160 98),(R u128 (R Z3316 u96 96) 128)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4136,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1452,Z2361,Z3574⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1770 u3 3) u43 43),Z2636,Z3801⟩,⟨(R u18 Z1077 18),Z1962,(R (R Z2938 u59 59) u61 61),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z3954,(R u67 Z174 67),(R u67 Z174 67)⟩,Z1129,Z2029,Z2997⟩,⟨⟨(R Z483 u2 2),Z4051,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1325 82),(R u107 Z2252 107),Z3412⟩,⟨⟨Z723,Z4156,Z723,Z723⟩,(R u32 Z1503 32),(R u63 Z2398 63),Z3620⟩,⟨(R u67 Z949 67),(R u98 Z1828 98),Z2700,Z3858⟩⟩,⟨⟨⟨Z287,Z3974,Z287,Z287⟩,Z1182,Z2063,Z3111⟩,⟨⟨Z607,Z4091,Z607,Z607⟩,(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3464⟩,⟨(R u32 Z780 32),Z1546,(R u128 Z2481 128),Z3703⟩,⟨(R u82 Z997 82),Z1881,(R (R Z2752 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4007,(R u67 Z331 67),(R u67 Z331 67)⟩,(R Z1234 u96 96),(R u34 Z2131 34),(R u128 Z3214 128)⟩,⟨⟨Z632,Z4124,Z632,Z632⟩,(R u32 Z1413 32),Z2339,Z3536⟩,⟨Z805,(R u34 Z1726 34),(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨Z1043,(R u98 Z1932 98),(R u128 Z2896 128),(R Z3914 u56 56)⟩⟩,⟨⟨⟨Z400,Z4031,Z400,Z400⟩,Z1274,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3320⟩,⟨⟨Z690,Z4140,Z690,Z690⟩,(R (R Z1469 u31 31) u61 61),Z2365,Z3579⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z1780 107),(R (R Z2645 u119 119) u123 123),Z3810⟩,⟨(R u18 Z1087 18),Z1976,(R (R Z2959 u123 123) u125 125),Z3934⟩⟩⟩,⟨⟨⟨⟨Z185,Z3958,Z185,Z185⟩,Z1141,Z2041,Z3016⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4057,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u82 Z1332 82),(R u107 Z2256 107),Z3434⟩,⟨⟨Z735,Z4160,Z735,Z735⟩,Z1510,Z2450,Z3637⟩,⟨(R u67 Z953 67),(R u98 Z1840 98),(R (R Z2722 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3978,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1196 32),Z2083,(R u128 Z3116 128)⟩,⟨⟨(R Z614 u75 75),Z4099,(R Z614 u75 75),(R Z614 u75 75)⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2320,Z3489⟩,⟨(R u32 Z785 32),(R u32 Z1618 32),Z2511,Z3733⟩,⟨(R u82 Z1008 82),(R (R Z1901 u69 69) u97 97),(R Z2776 u56 56),Z3898⟩⟩,⟨⟨⟨Z335,Z4015,Z335,Z335⟩,Z1242,(R u34 Z2137 34),(R Z3228 u125 125)⟩,⟨⟨Z639,Z4128,Z639,Z639⟩,Z1428,Z2344,Z3542⟩,⟨Z812,(R u98 Z1737 98),Z2597,Z3786⟩,⟨Z1051,(R u98 Z1942 98),(R u128 Z2905 128),Z3918⟩⟩,⟨⟨⟨Z404,Z4036,Z404,Z404⟩,Z1288,(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3325⟩,⟨⟨Z701,Z4144,Z701,Z701⟩,(R (R Z1473 u31 31) u61 61),Z2374,Z3593⟩,⟨(R u82 Z910 82),(R u67 Z1791 67),Z2656,Z3823⟩,⟨(R u18 Z1095 18),(R Z1984 u55 55),Z2965,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3944,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),Z2972⟩,⟨⟨(R u1 Z417 1),Z4043,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1302 18),Z2239,Z3335⟩,⟨⟨Z713,Z4149,Z713,Z713⟩,(R (R Z1495 u95 95) u125 125),Z2379,Z3613⟩,⟨Z922,(R u34 Z1810 34),Z2680,Z3839⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3964,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1156,Z2047,Z3087⟩,⟨⟨Z524,Z4062,Z524,Z524⟩,Z1349,Z2267,Z3451⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z4165,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,(R u32 Z1516 32),(R Z2460 u64 64),Z3665⟩,⟨Z970,Z1855,Z2733,Z3879⟩⟩,⟨⟨⟨Z309,Z3985,Z309,Z309⟩,Z1214,(R u107 Z2102 107),Z3195⟩,⟨⟨Z619,Z4107,Z619,Z619⟩,(R u32 Z1401 32),(R (R Z2328 u111 111) u125 125),Z3498⟩,⟨Z792,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2538 u81 81) u97 97),Z3756⟩,⟨Z1023,(R u34 Z1910 34),Z2787,Z3906⟩⟩,⟨⟨⟨Z346,Z4024,Z346,Z346⟩,Z1254,(R u98 Z2154 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z654,Z4133,Z654,Z654⟩,(R Z1445 u96 96),Z2357,Z3560⟩,⟨(R Z826 u96 96),Z1746,(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨(R (R Z1072 u69 69) u81 81),Z1955,(R (R Z2933 u59 59) u61 61),Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u75 75),Z3951,(R (R u67 Z139 67) u75 75),(R (R u67 Z139 67) u75 75)⟩,(R u82 Z1120 82),Z2016,Z2991⟩,⟨⟨(R u1 Z424 1),Z4047,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1319 82),Z2243,Z3372⟩,⟨⟨Z720,Z4153,Z720,Z720⟩,Z1500,(R u63 Z2390 63),Z3617⟩,⟨(R Z940 u3 3),(R u34 Z1815 34),Z2696,Z3848⟩⟩,⟨⟨⟨Z262,Z3971,Z262,Z262⟩,(R (R Z1179 u95 95) u119 119),Z2056,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z590,Z4083,Z590,Z590⟩,(R (R Z1366 u31 31) u59 59),Z2298,Z3460⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z1534,(R u128 Z2478 128),Z3686⟩,⟨(R u18 Z981 18),Z1868,(R (R Z2748 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨Z316,Z3999,Z316,Z316⟩,Z1227,(R u34 Z2122 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z628,Z4111,Z628,Z628⟩,(R u32 Z1407 32),Z2332,Z3521⟩,⟨(R u32 Z796 32),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨Z1037,(R u34 Z1918 34),Z2801,Z3911⟩⟩,⟨⟨⟨Z362,Z4028,Z362,Z362⟩,Z1262,(R u98 Z2161 98),Z3317⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z4137 u56 56),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1453,Z2362,Z3575⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z1777 107),(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨(R u18 Z1081 18),Z1969,Z2946,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z3955,(R u67 Z175 67),(R u67 Z175 67)⟩,Z1130,(R Z2034 u56 56),Z2998⟩,⟨⟨(R Z484 u2 2),Z4053,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1328 82),(R u107 Z2253 107),Z3417⟩,⟨⟨Z724,Z4157,Z724,Z724⟩,(R u32 Z1504 32),(R u63 Z2402 63),Z3632⟩,⟨Z950,(R u98 Z1829 98),Z2706,Z3860⟩⟩,⟨⟨⟨Z288,Z3975,Z288,Z288⟩,(R u32 Z1184 32),Z2064,Z3113⟩,⟨⟨Z610,Z4093,Z610,Z610⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2307,Z3465⟩,⟨Z781,(R Z1548 u96 96),(R Z2483 u111 111),Z3704⟩,⟨(R u82 Z998 82),Z1886,Z2753,Z3895⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z4009 u56 56),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1235,(R u34 Z2132 34),(R u128 Z3215 128)⟩,⟨⟨Z633,Z4125,Z633,Z633⟩,Z1418,Z2341,Z3538⟩,⟨Z807,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨Z1044,(R u98 Z1936 98),Z2898,Z3915⟩⟩,⟨⟨⟨Z401,Z4032,Z401,Z401⟩,(R (R Z1282 u73 73) u81 81),(R (R u107 (R Z2218 u75 75) 107) u111 111),Z3321⟩,⟨⟨Z694,Z4141,Z694,Z694⟩,(R (R Z1470 u31 31) u61 61),Z2368,Z3582⟩,⟨(R u82 Z906 82),(R u107 (R u67 Z1781 67) 107),(R (R Z2646 u119 119) u123 123),Z3813⟩,⟨(R u18 Z1088 18),(R Z1979 u55 55),(R (R Z2960 u123 123) u125 125),Z3935⟩⟩⟩,⟨⟨⟨⟨Z186,Z3959,Z186,Z186⟩,(R (R Z1151 u31 31) u55 55),Z2042,Z3017⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4058,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1337,(R u107 Z2257 107),Z3437⟩,⟨⟨(R Z747 u31 31),Z4161,(R Z747 u31 31),(R Z747 u31 31)⟩,(R u32 Z1512 32),Z2453,Z3639⟩,⟨(R u67 Z960 67),(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3979,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1199 32),(R Z2086 u43 43),Z3117⟩,⟨⟨(R Z615 u75 75),Z4101,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1394,(R (R Z2323 u111 111) u125 125),Z3491⟩,⟨Z786,(R u32 Z1620 32),Z2512,Z3735⟩,⟨(R u82 Z1009 82),(R (R Z1903 u69 69) u97 97),(R Z2779 u56 56),Z3900⟩⟩,⟨⟨⟨Z336,Z4017,Z336,Z336⟩,Z1245,(R u98 Z2145 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z640,(R Z4129 u56 56),Z640,Z640⟩,Z1429,Z2345,Z3543⟩,⟨Z814,(R u98 Z1739 98),Z2598,Z3787⟩,⟨Z1053,(R u98 Z1943 98),(R Z2908 u119 119),Z3919⟩⟩,⟨⟨⟨Z405,Z4038,Z405,Z405⟩,(R u18 Z1290 18),(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3327⟩,⟨⟨Z702,(R Z4145 u56 56),Z702,Z702⟩,Z1478,Z2375,Z3594⟩,⟨(R u82 Z912 82),(R u107 (R u67 Z1792 67) 107),(R Z2670 u56 56),Z3830⟩,⟨(R u82 Z1103 82),Z1985,Z2966,Z3939⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
