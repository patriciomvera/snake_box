import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 119859250413626) (lf 548875) (lf 548875)) (lf 1417385) (lf 53331750412361) (lf 3211535)) (node (lf 2080497675) (lf 20267221030) (lf 138553297944732) (lf 3244363)) (node (lf 87421443301523) (lf 3825639449) (lf 1630362445917274154) (lf 3539315)) (node (lf 103914386186381) (lf 811075) (lf 68727597867061) (lf 113260167282716))) (node (node (node (lf 4764917767) (lf 16241279043) (lf 4764917767) (lf 4764917767)) (lf 1035920284480454790) (lf 12470404363979179180050) (lf 3260709)) (node (lf 927820697673220230) (lf 92484965266054652776169490) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 10330428900450345598996) (lf 1414163272303001642) (lf 13429788191944845590572) (lf 3359103)) (node (lf 10551960965571011592206) (lf 1663051) (lf 16712114409) (lf 119857371365406))) (node (node (node (lf 92369178402950) (lf 131956025983066) (lf 92369178402950) (lf 92369178402950)) (lf 8560118009301034123400) (lf 2031768) (lf 3277107)) (node (lf 7674638256168252833928) (lf 7852171315) (lf 1612345848116068390) (lf 3408231)) (node (lf 32437673615371) (lf 4094124061) (lf 1657395039200706640) (lf 119856431841296)) (node (lf 2214846481) (lf 129207314768011) (lf 139104597409980) (lf 13825761358))) (node (node (node (lf 13624500363) (lf 16912449637) (lf 13624500363) (lf 13624500363)) (lf 1053944578863022218) (lf 120960977617050) (lf 3375425)) (node (lf 7748434236364146507923) (lf 31339772796951) (lf 66528037642313) (lf 3244397)) (node (lf 120407194820755) (lf 851282596235411612) (lf 1666395641519816754) (lf 113259898847256)) (node (lf 88521290514584) (lf 52232238784527) (lf 1056865) (lf 16912449571)))) (node (node (node (node (lf 1204359) (lf 128655343566906) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 62127843434513) (lf 3424537)) (node (lf 43432789794823) (lf 132503030833297) (lf 6376087631) (lf 3457359)) (node (lf 100615985504407) (lf 8120639513) (lf 129758144512202) (lf 3252619)) (node (lf 8117288054694580748428) (lf 56630151028807) (lf 136905641320629) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 13825212494) (lf 11208302727) (lf 11208302727)) (lf 3825541129) (lf 16309182611) (lf 3211559)) (node (lf 10035389081661512728584) (lf 133603213615283) (lf 128658297348258) (lf 3318163)) (node (lf 12416393367) (lf 12685107379) (lf 132507057873069) (lf 3473791)) (node (lf 87421577519247) (lf 12175256455500754599946) (lf 2072701) (lf 128653464518686))) (node (node (node (lf 5033287691) (lf 827488) (lf 5033287691) (lf 5033287691)) (lf 58827831877675) (lf 51133398212635) (lf 3424567)) (node (lf 5570224147) (lf 12416622771) (lf 127008828350631) (lf 3539303)) (node (lf 50031738707979) (lf 8389107765) (lf 132506789224625) (lf 128652524994576)) (node (lf 53328528777241) (lf 1941707) (lf 1139544861982818492) (lf 1335392))) (node (node (node (lf 9731940491) (lf 136354877866086) (lf 9731940491) (lf 9731940491)) (lf 7315365933) (lf 53332555817045) (lf 3506497)) (node (lf 99516339658901) (lf 1396146674501828630) (lf 108807751488355205353373736) (lf 3375473)) (node (lf 120409073868939) (lf 1532087) (lf 134706483716275) (lf 126454038577176)) (node (lf 352291) (lf 12322848423588720590862) (lf 3227907) (lf 113261912113206)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 3691307015) (lf 12396716465226540187664) (lf 3408159)) (node (lf 87420906365067) (lf 1466419) (lf 53332555735073) (lf 3162451)) (node (lf 12282175639) (lf 136901614297257) (lf 1062978719843958954) (lf 3539321)) (node (lf 8117414157133615890572) (lf 15503843527) (lf 138554908754100) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 131955220676686) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 7852433491) (lf 3309867)) (node (lf 97316511015049) (lf 6863008549520194945170) (lf 860261) (lf 3473761)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 16980517101) (lf 85771570872336)) (node (lf 720663361889681550) (lf 15772278987) (lf 14020102025498824900700) (lf 138549069316126))) (node (node (node (lf 10403029131) (lf 16241279072) (lf 10403029131) (lf 10403029131)) (lf 58827831861259) (lf 12765570287955624935450) (lf 3391803)) (node (lf 10403094675) (lf 12416622741) (lf 127558852591782) (lf 3342697)) (node (lf 87421711769739) (lf 95509714816837451367415836) (lf 132506722107568) (lf 138548129792016)) (node (lf 2214797329) (lf 1712269) (lf 8658067569) (lf 15704342563))) (node (node (node (lf 11611021453) (lf 136355146301546) (lf 11611021453) (lf 11611021453)) (lf 12685025453) (lf 68725718605853) (lf 3227973)) (node (lf 30238247673875) (lf 12416639143) (lf 136905372803241) (lf 3482023)) (node (lf 8043618171440365453450) (lf 4094107681) (lf 134156727894194) (lf 136349643374616)) (node (lf 1400995) (lf 114912858267791) (lf 3326211) (lf 126456051843126)))) (node (node (node (node (lf 1543626759) (lf 827459) (lf 1543626759) (lf 1543626759)) (lf 127005875314855) (lf 16174948497) (lf 3522847)) (node (lf 113810124972175) (lf 32439284424723) (lf 12987084341976450596896) (lf 3359067)) (node (lf 12282224791) (lf 33539064487979) (lf 62129722712109) (lf 3391869)) (node (lf 17044242358287) (lf 126457663250566) (lf 1693423836756607080) (lf 100066161770526))) (node (node (node (lf 22541666230281) (lf 14630518874) (lf 22541666230281) (lf 22541666230281)) (lf 15637815465) (lf 1630359) (lf 3457327)) (node (lf 7674566190327676371080) (lf 8929061901273685835922) (lf 57731273482311) (lf 3162467)) (node (lf 50029859676187) (lf 846779546229620890) (lf 1135039063399415980) (lf 100065222246416)) (node (lf 2214846493) (lf 15772246155) (lf 139104664527069) (lf 12483584058))) (node (node (node (lf 11476787339) (lf 15704342629) (lf 11476787339) (lf 11476787339)) (lf 129204227498123) (lf 121510733373595) (lf 3522875)) (node (lf 12013723795) (lf 16443154581) (lf 62129454243913) (lf 3457387)) (node (lf 120407060603027) (lf 139100906021037) (lf 64329148555315) (lf 10939990040)) (node (lf 88521357631641) (lf 1062970472298791052) (lf 8658034785) (lf 16241279011))) (node (node (node (lf 43431850270727) (lf 138554572243056) (lf 43431850270727) (lf 43431850270727)) (lf 15906349229) (lf 16980353243) (lf 3162439)) (node (lf 30238650327059) (lf 3825655849) (lf 1925227) (lf 3391859)) (node (lf 85837127663781805736280084) (lf 175930450837536) (lf 68727597867123) (lf 10940022812)) (node (lf 10773348927599370633250) (lf 114363102478478) (lf 3514795) (lf 136351656640566))))) (node (node (node (node (node (lf 548883) (lf 12483035194) (lf 548883) (lf 548883)) (lf 1482921) (lf 62127843434569) (lf 3522833)) (node (lf 43432789794827) (lf 20267221006) (lf 6510338139) (lf 3293515)) (node (lf 100615582834835) (lf 8120639541) (lf 1630361895557480490) (lf 3277173)) (node (lf 121506572230797) (lf 696387) (lf 112434676543674628493180980) (lf 119857237147676))) (node (node (node (lf 4765048839) (lf 16643981379) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 12470512450370236071954) (lf 3309861)) (node (lf 927828394254614662) (lf 92487031301390908245950482) (lf 106994141352965631956762658) (lf 3539291)) (node (lf 84122774184073) (lf 1414163272303001626) (lf 13429788193594314358828) (lf 3383707)) (node (lf 10805829787) (lf 58829979639883) (lf 16712114361) (lf 10603986974))) (node (node (node (lf 1138699) (lf 133055537627226) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 1794139) (lf 3309875)) (node (lf 1204243) (lf 4094107701) (lf 1612345298024710182) (lf 3424615)) (node (lf 50029859659787) (lf 8389107771) (lf 1657395039200673872) (lf 9664462864)) (node (lf 53328528793617) (lf 1053962173398212746) (lf 139104597278908) (lf 14630469667))) (node (node (node (lf 7453250302387237781643) (lf 128658296356966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417261) (lf 120960977551514) (lf 3408193)) (node (lf 1220629) (lf 31339772698647) (lf 66528037642281) (lf 3309933)) (node (lf 120407194820747) (lf 1135011022429913260) (lf 1666395641519685682) (lf 119856968712216)) (node (lf 88521290481808) (lf 43435743043599) (lf 3162371) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 131953878499386) (lf 1335431) (lf 1335431)) (lf 3691323431) (lf 62128917192777) (lf 3244315)) (node (lf 5301723143) (lf 132503030800529) (lf 6376087583) (lf 3490127)) (node (lf 10671562903) (lf 101717107974297) (lf 129758144512170) (lf 3375481)) (node (lf 8117414157133615939732) (lf 56630151012359) (lf 139104664576181) (lf 128653330300956))) (node (node (node (lf 13355786375) (lf 13825253454) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 133605361344659) (lf 3457321)) (node (lf 79724190736521) (lf 133602810945683) (lf 133056343859362) (lf 3375457)) (node (lf 10268876937) (lf 12685107371) (lf 16980484331) (lf 3506559)) (node (lf 10671579287) (lf 12175328513094792527882) (lf 68727329366109) (lf 131951999451166))) (node (node (node (lf 2885902347) (lf 15435874400) (lf 2885902347) (lf 2885902347)) (lf 3959775243) (lf 50033349713947) (lf 3473719)) (node (lf 3422773267) (lf 12685058227) (lf 127558852821190) (lf 3178857)) (node (lf 85231410240267290920763402) (lf 4094009373) (lf 132506990739664) (lf 131951059927056)) (node (lf 2214830097) (lf 1663117) (lf 1056863) (lf 1335397))) (node (node (node (lf 10537246859) (lf 138553901154406) (lf 10537246859) (lf 10537246859)) (lf 11879686315) (lf 68725987057755) (lf 3522881)) (node (lf 98966248267922) (lf 1396146674501730326) (lf 136905372803303) (lf 3408241)) (node (lf 6862900449933387776138) (lf 1532063) (lf 134706483585203) (lf 128653061865496)) (node (lf 417827) (lf 12322848423038629232654) (lf 3260675) (lf 119858981978166)))) (node (node (node (node (lf 89070240874630) (lf 13825065027) (lf 89070240874630) (lf 89070240874630)) (lf 6912663591) (lf 16174948559) (lf 3440927)) (node (lf 113809185431691) (lf 32439284441139) (lf 12987084341976450695248) (lf 3277139)) (node (lf 10671546515) (lf 833265998702641304) (lf 129207784521898) (lf 3187075)) (node (lf 1302559) (lf 13893165191) (lf 138555110105268) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 133054732320846) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 7852499029) (lf 3359023)) (node (lf 114908697059465) (lf 8929061901273753084066) (lf 893029) (lf 3490145)) (node (lf 1269787) (lf 12550824107) (lf 139104396091565) (lf 86871082516496)) (node (lf 1318945) (lf 13893197963) (lf 14020102025498824900668) (lf 12214255651))) (node (node (node (lf 11476770955) (lf 16643981408) (lf 11476770955) (lf 11476770955)) (lf 90068884532266470469812234) (lf 12765570287405265141786) (lf 3440955)) (node (lf 12013707411) (lf 16443187381) (lf 127008761233574) (lf 3359083)) (node (lf 102815008792731) (lf 103916399665309) (lf 1085497268139327664) (lf 85772107743256)) (node (lf 53328528744465) (lf 1941725) (lf 8658067553) (lf 15704809578))) (node (node (node (lf 11611119757) (lf 138554169589866) (lf 11611119757) (lf 11611119757)) (lf 11879686285) (lf 68725987057749) (lf 3260741)) (node (lf 17044108140551) (lf 828762948696850582) (lf 131957033582760) (lf 3506545)) (node (lf 8043618172539877081226) (lf 175930450870328) (lf 134156727763122) (lf 138548666662936)) (node (lf 1466531) (lf 113813078204559) (lf 3350935) (lf 128655075131446)))) (node (node (node (node (lf 2617368583) (lf 15435874371) (lf 2617368583) (lf 2617368583)) (lf 127004935774343) (lf 1728595) (lf 3178789)) (node (lf 113810124955787) (lf 63225878470707) (lf 12987084341976316379168) (lf 3391835)) (node (lf 12282159239) (lf 33539064487963) (lf 68726792478765) (lf 3416479)) (node (lf 10551960966121102983190) (lf 5436416071) (lf 13872528070710125199416) (lf 102265185058846))) (node (node (node (lf 84122371432583) (lf 14630559834) (lf 84122371432583) (lf 84122371432583)) (lf 12416524425) (lf 14161600663) (lf 3506479)) (node (lf 7674638247921714299016) (lf 1482805) (lf 56631493189671) (lf 3309923)) (node (lf 50031738724379) (lf 1548349) (lf 1974385) (lf 102264245534736)) (node (lf 53328528793629) (lf 129207314800843) (lf 139104664395965) (lf 548899))) (node (node (node (lf 13624270987) (lf 16107044965) (lf 13624270987) (lf 13624270987)) (lf 129205167022219) (lf 120410684874907) (lf 3277117)) (node (lf 12013756563) (lf 9002857885867424759956) (lf 62129454243881) (lf 3506539)) (node (lf 102814874558603) (lf 139100906021021) (lf 64329148424243) (lf 100065759117336)) (node (lf 88521357631633) (lf 1695823) (lf 1056889) (lf 16241680498))) (node (node (node (lf 2080514063) (lf 136355683172466) (lf 2080514063) (lf 2080514063)) (lf 15906218125) (lf 14832853149) (lf 3211591)) (node (lf 30238650327047) (lf 3825655833) (lf 59930564976683) (lf 3424627)) (node (lf 121506840682651) (lf 581699) (lf 66528306159701) (lf 100066027552796)) (node (lf 1384611) (lf 114363102445710) (lf 3547567) (lf 138550679928886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483076154) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 62128917192783) (lf 3211543)) (node (lf 5301723147) (lf 20267188238) (lf 6510338127) (lf 3342667)) (node (lf 10268893331) (lf 3825541145) (lf 130307900137643) (lf 3309941)) (node (lf 121508719730843) (lf 1459221260487163970) (lf 112434676557187076642734132) (lf 10469769244))) (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (lf 3825541159) (lf 16309248211) (lf 3326245)) (node (lf 1187857) (lf 92487031319405306755432466) (lf 106994141370980030466244642) (lf 3244381)) (node (lf 10268893333) (lf 1414163272302936090) (lf 139104396091627) (lf 3408255)) (node (lf 10805829783) (lf 50033081278475) (lf 16712016057) (lf 10604027934))) (node (node (node (lf 1812062219) (lf 136354072559706) (lf 1812062219) (lf 1812062219)) (lf 3959791659) (lf 51133398278219) (lf 3359031)) (node (lf 1812127763) (lf 7852204085) (lf 128108608643271) (lf 3457383)) (node (lf 50031738740763) (lf 33539064504349) (lf 132507057856689) (lf 9664503824)) (node (lf 6509830175) (lf 1712331) (lf 139104060407996) (lf 14631067738))) (node (node (node (lf 86321394720907) (lf 131956831289446) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 120410617757850) (lf 3440961)) (node (lf 86321931657363) (lf 30239992635415) (lf 108807456308923179341512744) (lf 3342701)) (node (lf 120409073901723) (lf 1135011022429913244) (lf 1666395090623021106) (lf 10201333784)) (node (lf 1335331) (lf 12322848423588720623686) (lf 3187075) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 133053390143546) (lf 1204363) (lf 1204363)) (lf 6912548903) (lf 53331750363153) (lf 3391773)) (node (lf 5301854223) (lf 97318323159184) (lf 6375989279) (lf 3539279)) (node (lf 100615582834823) (lf 136901614297269) (lf 1062978719843958954) (lf 3424633)) (node (lf 8117414157133615939724) (lf 12027628456416746422278) (lf 139104933028021) (lf 131951865233436))) (node (node (node (lf 10134610055) (lf 126457662455886) (lf 10134610055) (lf 10134610055)) (lf 10920940896786378440712) (lf 133055538421906) (lf 3162411)) (node (lf 97316511015053) (lf 133602945163411) (lf 133056612294818) (lf 3408225)) (node (lf 12416393365) (lf 12685107355) (lf 139104127639725) (lf 3539327)) (node (lf 10671579279) (lf 12175328519691862294538) (lf 68727329366077) (lf 133051511095326))) (node (node (node (lf 5033385995) (lf 15704342624) (lf 5033385995) (lf 5033385995)) (lf 7181131819) (lf 12765570287955625001034) (lf 3522871)) (node (lf 5570256915) (lf 16443154611) (lf 127558852821158) (lf 3211625)) (node (lf 85232590957988797898440714) (lf 8389107757) (lf 132506990739632) (lf 133050571571216)) (node (lf 53328528777233) (lf 1810641) (lf 25636634718) (lf 15435874339))) (node (node (node (lf 95118293082253) (lf 131957099724906) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 53332555816989) (lf 3547567)) (node (lf 1237015) (lf 1396146124410372118) (lf 132506789404841) (lf 3441009)) (node (lf 8043618172539944263826) (lf 1499295) (lf 133605898215603) (lf 131951596797976)) (node (lf 811043) (lf 114912858300615) (lf 3285391) (lf 12214599734)))) (node (node (node (node (lf 1105927) (lf 14630469699) (lf 1105927) (lf 1105927)) (lf 6912532487) (lf 14027448465) (lf 3473695)) (node (lf 87420906365063) (lf 63225610018867) (lf 12987084341976450695200) (lf 3293523)) (node (lf 12282159251) (lf 1116994424628740264) (lf 1941613) (lf 3219847)) (node (lf 18144022454295) (lf 127007486173319) (lf 2039929) (lf 10603487262))) (node (node (node (lf 13356032135) (lf 136353267253326) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 1728711) (lf 3408175)) (node (lf 97317584773263) (lf 8929043885775664726162) (lf 958565) (lf 3514795)) (node (lf 17044376608787) (lf 12550824091) (lf 16175177901) (lf 9663963152)) (node (lf 18144022470681) (lf 15772377291) (lf 14020102025498824769596) (lf 12215148598))) (node (node (node (lf 13624254603) (lf 16912449632) (lf 13624254603) (lf 13624254603)) (lf 102815948431499) (lf 121510733439179) (lf 3473723)) (node (lf 14161191059) (lf 12685058197) (lf 1908841) (lf 3391851)) (node (lf 120407194837147) (lf 139100906021045) (lf 1990771) (lf 86871619387416)) (node (lf 6509830169) (lf 1810573) (lf 1056893) (lf 16107044899))) (node (node (node (lf 1171471) (lf 133057014022256) (lf 1171471) (lf 1171471)) (lf 15906250925) (lf 68725987057693) (lf 3293509)) (node (lf 30238650343447) (lf 1515577) (lf 136355080093864) (lf 3539313)) (node (lf 1286173) (lf 1441222253529727008) (lf 133605831098546) (lf 86871887822876)) (node (lf 1859747) (lf 114363102478534) (lf 3449251) (lf 131953610063926)))) (node (node (node (node (lf 4764852231) (lf 15704342595) (lf 4764852231) (lf 4764852231)) (lf 127005875298439) (lf 63228026200147) (lf 3195173)) (node (lf 113810124955783) (lf 63225610002451) (lf 1859683) (lf 3440987)) (node (lf 6715326495144419672198) (lf 33539064422427) (lf 68727060930605) (lf 3506557)) (node (lf 10551960966121102983182) (lf 7047028807) (lf 1693423836756607032) (lf 10603749406))) (node (node (node (lf 92918464454791) (lf 126458467762266) (lf 92918464454791) (lf 92918464454791)) (lf 15637881001) (lf 14094483606) (lf 3522863)) (node (lf 7674638256168252850316) (lf 3825639475) (lf 1612345848116297798) (lf 3342691)) (node (lf 32437673615379) (lf 4094124085) (lf 13577380161132188991568) (lf 9664225296)) (node (lf 2214846489) (lf 120410416439435) (lf 139104127525053) (lf 1335363))) (node (node (node (lf 11476885643) (lf 16241279077) (lf 11476885643) (lf 11476885643)) (lf 837764100167843978) (lf 120960977617098) (lf 3309885)) (node (lf 14161240211) (lf 1499191) (lf 66527500755017) (lf 3539307)) (node (lf 120407060603019) (lf 139100905971869) (lf 63228563054643) (lf 102264782405656)) (node (lf 88521357598865) (lf 44535523139655) (lf 8657969249) (lf 16643981347))) (node (node (node (lf 43432789811215) (lf 138554706460786) (lf 43432789811215) (lf 43432789811215)) (lf 8707709976289488486540) (lf 139103053766813) (lf 3342663)) (node (lf 10256524826167014998022) (lf 8120639543) (lf 1630362445917470794) (lf 3473779)) (node (lf 86322065875085) (lf 614467) (lf 68727329415253) (lf 102265050841116)) (node (lf 1417379) (lf 113813011087502) (lf 3383707) (lf 12482797626))))) (node (node (node (node (node (lf 1138823) (lf 126456320278586) (lf 1138823) (lf 1138823)) (lf 98967590600866) (lf 53331750412305) (lf 3277079)) (node (lf 2080497671) (lf 166029074677774) (lf 6510338079) (lf 3359055)) (node (lf 87421443301511) (lf 8120639529) (lf 129207851638955) (lf 3342709)) (node (lf 6936696433977169445004) (lf 1630279) (lf 139104933028083) (lf 10469810204))) (node (node (node (lf 10134560903) (lf 119860592590926) (lf 10134560903) (lf 10134560903)) (lf 7046766631) (lf 14698569875) (lf 3162407)) (node (lf 44532435656719) (lf 133602945179827) (lf 133606435250403) (lf 3277149)) (node (lf 10268893321) (lf 1414162721943142426) (lf 16175177963) (lf 3441023)) (node (lf 10805829775) (lf 58829979607051) (lf 136905574121656) (lf 126454441230366))) (node (node (node (lf 2885804043) (lf 138553095848026) (lf 2885804043) (lf 2885804043)) (lf 7181017131) (lf 51133398278171) (lf 3408183)) (node (lf 3422740499) (lf 7852236853) (lf 128108608643239) (lf 3506535)) (node (lf 50031738707987) (lf 68723570860061) (lf 132507057660081) (lf 126453501706256)) (node (lf 2214830105) (lf 1810635) (lf 1139544861982818492) (lf 786467))) (node (node (node (lf 95117487743115) (lf 133056342933606) (lf 95117487743115) (lf 95117487743115)) (lf 7315234859) (lf 1810525) (lf 3473729)) (node (lf 99516339626131) (lf 1396146674501828646) (lf 108807751456828358694338600) (lf 3285391)) (node (lf 120409073868947) (lf 1135011022429847708) (lf 134706483716307) (lf 10201374744)) (node (lf 319523) (lf 12322848423588720623630) (lf 3195139) (lf 12214362166)))) (node (node (node (node (lf 1335435) (lf 136351925076026) (lf 1335435) (lf 1335435)) (lf 56628540153895) (lf 62128917192721) (lf 3359007)) (node (lf 81605370651179753903570950) (lf 131953275011240) (lf 53332689952801) (lf 3178833)) (node (lf 10268893319) (lf 101717107875993) (lf 129758144315562) (lf 3449251)) (node (lf 8117414155484147122316) (lf 12027736542807803314182) (lf 136355885498548) (lf 133051376877596))) (node (node (node (lf 11208351879) (lf 128656685744206) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 6241820755) (lf 3244331)) (node (lf 114908697059469) (lf 133603213598867) (lf 827491) (lf 3440993)) (node (lf 10805780617) (lf 103916399648939) (lf 15906726061) (lf 83572547584016)) (node (lf 10671546511) (lf 14698537163) (lf 68726792364093) (lf 136350046027806))) (node (node (node (lf 9597722763) (lf 16107044960) (lf 9597722763) (lf 9597722763)) (lf 7181000715) (lf 12765570287955625000986) (lf 3359035)) (node (lf 5570453523) (lf 12685090997) (lf 1044962122311188646) (lf 3309929)) (node (lf 87421711769747) (lf 8389107741) (lf 132506990543024) (lf 136349106503696)) (node (lf 6509830173) (lf 1941713) (lf 8658067577) (lf 15436374118))) (node (node (node (lf 10537279629) (lf 133056611369066) (lf 10537279629) (lf 10537279629)) (lf 15906218155) (lf 68725718605909) (lf 3178821)) (node (lf 17044108140563) (lf 12416639155) (lf 136904835915945) (lf 3457393)) (node (lf 8043618172539944263818) (lf 12483739806) (lf 134156727894226) (lf 133051108442136)) (node (lf 1368227) (lf 114912858300559) (lf 3293443) (lf 12214640694)))) (node (node (node (node (lf 1543577607) (lf 786499) (lf 1543577607) (lf 1543577607)) (lf 88859811120682653817520134) (lf 132505178595473) (lf 3490079)) (node (lf 113809185431687) (lf 63225878454323) (lf 106390194929471084095471648) (lf 3342675)) (node (lf 10671546503) (lf 1531963) (lf 68727060930667) (lf 3375485)) (node (lf 18144022421519) (lf 15503777927) (lf 66528306077753) (lf 10940039198))) (node (node (node (lf 7305658333200028598407) (lf 138552290541646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653513) (lf 1728663) (lf 3440943)) (node (lf 6493974569610265067656) (lf 8929061900174174208146) (lf 1892455) (lf 3539297)) (node (lf 32437673631771) (lf 12550758555) (lf 16980484269) (lf 10939924496)) (node (lf 18144022470673) (lf 14698504331) (lf 14020102025498287898684) (lf 12482723875))) (node (node (node (lf 10403045515) (lf 15435874405) (lf 10403045515) (lf 10403045515)) (lf 129205167038635) (lf 121510733439131) (lf 3506491)) (node (lf 10403111059) (lf 16443220149) (lf 66528037642343) (lf 3441003)) (node (lf 102814874558611) (lf 103916399599773) (lf 64329148555347) (lf 10200834072)) (node (lf 6509830161) (lf 1941645) (lf 8658034801) (lf 16107462768))) (node (node (node (lf 1140973575) (lf 136355548954736) (lf 1140973575) (lf 1140973575)) (lf 12684992653) (lf 12839492372788973043740) (lf 3342661)) (node (lf 30238247673863) (lf 3825655861) (lf 136355549880488) (lf 3359091)) (node (lf 51131384569877) (lf 175930450870304) (lf 2007157) (lf 10469269532)) (node (lf 368681) (lf 936862535504150670) (lf 3482023) (lf 133053121708086)))) (node (node (node (node (lf 2617434119) (lf 16107044931) (lf 2617434119) (lf 2617434119)) (lf 819747502366670982) (lf 63228026183699) (lf 3227941)) (node (lf 711647915559436422) (lf 63225878437907) (lf 63229100089443) (lf 3473755)) (node (lf 1253401) (lf 32439015923739) (lf 13429734148749317144620) (lf 3539325)) (node (lf 10551960966121102950414) (lf 7047094345) (lf 1693423836756508728) (lf 113260301500446))) (node (node (node (lf 92919001391241) (lf 128657491050586) (lf 92919001391241) (lf 92919001391241)) (lf 15637749897) (lf 2039961) (lf 3162419)) (node (lf 7674638256168252850312) (lf 4094074931) (lf 1612345848116297766) (lf 3359079)) (node (lf 50029859659795) (lf 4094124077) (lf 1657395039200706664) (lf 113259361976336)) (node (lf 53328528793625) (lf 129206509461643) (lf 139104597410012) (lf 13825064995))) (node (node (node (lf 13624369291) (lf 16643981413) (lf 13624369291) (lf 13624369291)) (lf 1053936882281627786) (lf 990912328639266970) (lf 3350935)) (node (lf 14161436819) (lf 31339772796967) (lf 66527500754985) (lf 3178861)) (node (lf 120409073885339) (lf 139100905906333) (lf 1666395641519816786) (lf 10201096216)) (node (lf 88521223381137) (lf 44535523139599) (lf 1056881) (lf 16644333688))) (node (node (node (lf 5301739535) (lf 138555109113976) (lf 5301739535) (lf 5301739535)) (lf 2886000655) (lf 16980353181) (lf 3162443)) (node (lf 10256632912558071889926) (lf 66524279136297) (lf 1630362445917470762) (lf 3506547)) (node (lf 103914386186389) (lf 680003) (lf 68727597867093) (lf 10469531676)) (node (lf 1482915) (lf 1712209) (lf 3162383) (lf 113262180548666))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf92440c4b30a41 0x12f2441c405090a 0x12fa442c37b0702 0xa0a443c1e703da) (w 0x1c8c35f488980f6 0x183e391860e9117 0x223e0cd888d8cc2 0x214a448c70f0c6d)) (q (w 0x1982449c84b09ae 0x5140cd48958e46 0x203c24181c5112f 0x27a44cc8450f5e) (w 0x10541fc489b80b2 0x19ae2fd866a913b 0x17e4334489f86f2 0x1c32450c61706f2))) (q (q (w 0x229633288a38e1e 0x1bb2453c3790b36 0x200a454c70d0e1e 0x129c26548ab828a) (w 0x22be3918632915b 0x1abe386870f0d5d 0x1c360e284870931 0x1aaa458c4d70b31)) (q (w 0x22d60cf88b38c1e 0x22de2fe87210b99 0x1c8245cc7230e15 0x173435588bb8e46) (w 0x193a45fc499117b 0x103c3a3464f8e46 0x103c39948c190ca 0x1aa431148c38f56)))) (q (q (q (w 0x23161c281f90cea 0x130c362c5f70d89 0x22ee45d870a918f 0x225431948c98b9a) (w 0x1912465c3790c67 0xeec22e48b99172 0x233e11984f6919b 0xfea468c42508b9)) (q (w 0x1c8c37448d3878a 0x235e06d857491ab 0x1b8246cc5fb0c31 0x1486290861f0e12) (w 0x1ba246dc2130501 0x11b43c648dd915e 0x1cac2e648df9082 0x17342fd872c8e57))) (q (q (w 0x1bc430a46198c32 0x232c14048e18c72 0x238e1a0878c9197 0x714472c1450339) (w 0x23a646983fc91cf 0x23ae24184870f41 0x23ac41c848b0f45 0x23b6126828291d7)) (q (w 0x7043a148ef8f36 0x1aac24c48f1838a 0x7cc157801291e7 0x23de1c8883c91eb) (w 0x186c31fc7130c7d 0xb9a47cc1f90546 0xd0c1b948fb85fa 0x23fe169859291fb))))) (q (q (q (q (w 0x1afa480c4e30a7d 0x104c1cc46bf91aa 0x2416470819c9207 0x1982483c2c90561) (w 0x14942a549098c9e 0x2436292850e9217 0x1ab2487c5870ae5 0x1c5a488c7190e36)) (q (w 0x1ad435949138bfa 0x125c48bc669122b 0x1a2637886889233 0x1a2a48dc5e10f45) (w 0x247631d868b8d6a 0x125a2fac5f50c91 0x1c6c331491f9166 0x57400949218e32))) (q (q (w 0x1c8c34c492382b2 0x195a493c6ab124b 0x1c6c32849298bf2 0x1a82496c6111257) (w 0x178440149299252 0x24c62ea8854925f 0x2002499c5e11071 0x4a491c7b91246)) (q (w 0x55c0ad87c58f8a 0x4a491c92302be 0x1f2400949358fc6 0x1ee63dc8012926f) (w 0xfd249cc14f02a2 0x1c9c2e6493b8722 0x11e41d784628e4f 0x24fe48b8376927b)))) (q (q (q (w 0x25063e2809b104d 0xa144a1c5f70c71 0x26c41449458cce 0x22bc38b4947926e) (w 0x5bc006816c9293 0x5be391864482db 0x252e17586458cc2 0x4a4a6c2910645)) (q (w 0x1bc439447b58f6a 0xa1431cc5cd0c72 0x18f62fd863c929f 0x1c6c38c4951850a) (w 0x17e62fc861692a7 0x185e3f682fd10a5 0x188415285ed0c81 0x255633783848bdb))) (q (q (w 0x18923f1c7e3040d 0x7e22f9c1f90be6 0x24ac32345218a42 0x126e488849a8c4b) (w 0x142a4abc5870ae1 0x25141bb4959894e 0x2576391868692b7 0x1c6c34d495f8d56)) (q (w 0x21ac275887892c3 0x2596344861492c7 0x259e2e985cf10a5 0x214a4b4c5310a9d) (w 0x19224b5c5e10bb6 0x16c04f46499122 0xfd2448c3fb07ea 0xef422e496d878e)))))) (q (q (q (q (q (w 0xd0c1a0879292df 0xddc44a872092e3 0x25d61a789738b9a 0x25de40383410f11) (w 0x25e63c783411019 0x67a4bdc4d70981 0x1f0400948a19142 0x212c24387a68f83)) (q (w 0x25fe24f87a892fb 0x127c42649818f5a 0x260424388511307 0x1f242438796930b) (w 0x261e23d81888f93 0x262614288e1033d 0x1542110c1ef0441 0x15324c5c22f0466))) (q (q (w 0x18640cf498d89ea 0x26462fb86ee931f 0x143c25649938a86 0x11c441c499580be) (w 0x143a4cbc78510aa 0x1b4a4ccc26d04f2 0xe541fd499b8e46 0xd1c1268324933b)) (q (w 0x172c4a28378933f 0x268646e853e928b 0x2da4d1c70f0df5 0x1b4a4d2c05300b2) (w 0x1c8c37b49a791aa 0x1b4e44a86d29353 0x225610082050629 0x25124d5c393006d)))) (q (q (q (w 0x24841ba49ad8426 0x26be23a834f0b6a 0x26c63f582131079 0x26be2e581cf135d) (w 0x1ba24d9c99b0e2d 0x244c37b49b59352 0x242419146f78b6a 0x75c4a2491386ea)) (q (w 0x20a42448838936f 0x26ee38985e29373 0x26f60fc80050c36 0x1cea4dfc247049e) (w 0x27063ff879b0132 0x1be24e1c5790f5d 0x93414346f98e36 0x271e17e8870938b))) (q (q (w 0xdda4e1c9c30f61 0xd0c4e4c2830c66 0x178c00249cb8b96 0x254c37545e38bca) (w 0x27360b089368bcb 0x18d24e7c90906ed 0x194632889d18e36 0x274e17d82fd0ee1)) (q (w 0x203a484c9090649 0xbf44d749d5849a 0x26be2bc84850f02 0x275e42884851065) (w 0x27663f684850fd1 0x276e42984851069 0x277641b848510a9 0x26e42418485104d))))) (q (q (q (q (w 0x17ee2fd86589373 0x172c23a83470b69 0x277e10984c28cb3 0x1c5a255c1f50955) (w 0x17c28949e18c9e 0xeec1fe49e380ba 0x279e08b893693cb 0x27a602c805b0a25)) (q (w 0x150a4f5c2fd06f1 0x27be2e589ed881e 0x142a4dbc2fd136d 0x235434349f18a4a) (w 0x17de2fb86668d0f 0x235624284870f3d 0x2354414848d0f45 0x27ce47583bb11ab))) (q (q (w 0x244a4fac5770b7d 0x1bba489c5cb0682 0xcec2e145f78bee 0x189417349f78aee) (w 0x27e629285be8c4b 0x1d92489c29b1225 0x1e624fdc755090e 0x15924fec7ed090e)) (q (w 0x11e422e49ff8536 0x26864d082829403 0x27d23e4c7c90025 0x170a501c55f0a2a) (w 0x59c2304a058aee 0x213424387a8940f 0x282e37886d89413 0xb5c2df4a0d8caa)))) (q (q (q (w 0xa6c1914a0f8b8a 0x284e12685009423 0x28562808a0d0649 0x191c50bc71b0da9) (w 0x12143e04a198a06 0x283427f4a1b926e 0x14542e24a0d864a 0x1c3c36b4a1d8676)) (q (w 0x1bee2af84fd0df6 0xa0a50fc5fb0641 0x27be4f788dd91ba 0x250236ac9d10da9) (w 0xf6c04e89470906 0x84c17349419372 0x2004241880293a3 0x212c241883c9443))) (q (q (w 0x2134241883e9447 0x212c242882c944b 0x19bc3898690944f 0x19fe389867e8d23) (w 0x16da514c3bb08c9 0x10942324a2b8a2e 0x28be28b8540945b 0xff2361c70f0d85)) (q (w 0x15c1fc4a318722 0x28d61e384609467 0x152c2a7823909e9 0x28de1c9843c89eb) (w 0xbac324c6490501 0x28ee1e684629473 0xa6c1a386f70ac5 0x280c27e46f78b96))))))) (q (q (q (q (q (q (w 0x150c35f84c09407 0x282c28046bf8b96 0x237646e8540947b 0x145c14189490b6d) (w 0x4a4a4c5cb049a 0x1c5c2db47598eb2 0x26ec33745fd8bfa 0x26f2337c385000a)) (q (w 0x164a4ddc2930532 0x7ec0094a3f85ae 0x29061268a0c83f7 0x1712521c49d0ae1) (w 0x19241764a458676 0x2132324c7ed0426 0x1252523c82f090a 0x103c24c4a49927e))) (q (q (w 0x6c402f83fc9497 0x10942304a4d8136 0x1bce35a86f2949f 0x11e4528c3b508c5) (w 0x29561dd83f494a7 0x1916174864506f1 0x7e252bc07b0e71 0xf5405d45ed8bda)) (q (w 0x22cc24a4a59879a 0x119252ec19b14b7 0x13242554a35946a 0x297e38d86108993) (w 0x1672530c5e1109d 0x15e445dc5cd1176 0x299645e849494c7 0x1134533c9610e49)))) (q (q (q (w 0x174c2358a698b9a 0xe943374a6b8906 0x29b613c85be874b 0x29be2ea834f06e9) (w 0xc7e281831f0ac9 0x17f622685fd0d31 0x1a6626a85770b31 0x102538c51709f9)) (q (w 0x13ac2a84a738056 0x1a6e52f869a94eb 0x114252fc30906f1 0x152a53bc3a30272) (w 0x1bc434f4a7987a6 0xe8c281844d0db2 0x67445984988db3 0x102459c07d080e))) (q (q (w 0x9606080bd004a 0x114253dc3910879 0x17c5194a7d88d6 0x29fe49384949467) (w 0x197c3424a81889e 0x2a0e00283ab0be2 0xec4542c52b0a11 0x1ace37986b2950f)) (q (w 0x1bce26c840b0a79 0xf92544c2910ae5 0x2a22545c49912be 0x13b42664a898aee) (w 0x100424c4a8d8432 0x2a461178220951f 0x1252549c619112d 0x1c942e64a958d5a))))) (q (q (q (q (w 0x2a6623a8a64952f 0x1c9254dc46b14c9 0x1c662e687190e36 0x19dc1c247258b62) (w 0x2a7601d81308cef 0x66a54fc7170b65 0x1ad439546198c32 0x24842db4aa18d42)) (q (w 0x1ca639485cc9243 0x96c47a4aa38de2 0x2a9e2fd872c954b 0x29ba554c5cd064e) (w 0x1932537c6b70cd6 0xba4396864d8cda 0x7545324aab8b9a 0xfe401883f4955b))) (q (q (w 0xe4c01683fc955f 0xd1c1914ab1946e 0x2ad632682ec9567 0x1c8439186ab0925) (w 0x10142a047218b9a 0x22c646488b08e47 0x12f2377caa30ddd 0x8642664aa389ae)) (q (w 0xa9c2b84ab789de 0x10d42654ab98b12 0x19c633883849577 0x134a390c4050e41) (w 0x233c2694abd872a 0x161c2df48cf8996 0x90c1d0850e957f 0x2b0e0a283269583)))) (q (q (q (w 0x15ca562c23309e5 0x1142563c589054e 0x4442204ac9828a 0x19d41c24acb887a) (w 0x2b361da845c8ceb 0x164a567c49d0add 0x2b462b78575059a 0x13a2464c8c90b3d)) (q (w 0x89e25e84c3044e 0x125a569c41309e9 0x2b5603e83e712be 0x1a82348c6910709) (w 0x5a423246a18d6a 0x2a9e55385cc8d6b 0xc8a537ca6f0929 0x299c2274aa7954e))) (q (q (w 0x9b412e4a678b9a 0x13ac2a54ad7865e 0x2b6e03e819c95b3 0x12a256ec2fb06f1) (w 0x7cc15b44a983ea 0x87e0f7821e856f 0xad2256c1f50959 0x7c412e42b583e6)) (q (w 0x97e0f8825e84bb 0xaca15cc1f30571 0x7cc15842b383e6 0x9860f882608563) (w 0x23aa483c1f3120d 0x177c53049419282 0x2b5e0f98ad694c3 0x160a272c4b109c9)))))) (q (q (q (q (q (w 0x17843864583896a 0xe3e1bd838e8e1b 0xeaa1d6c37d0759 0xdf41d443ab86fa) (w 0x94e0f482528753 0x13a2273c4b109cd 0x12d42c244e98962 0xa960f582a48b0b)) (q (w 0xa82151c1eb0545 0x12cc29142a183d6 0x147e259851e8a47 0x108a210c37f0841) (w 0x79c10b442386fe 0xe361bd838c842f 0x1282251c1ed0945 0x7b425244a183da))) (q (q (w 0x225e2458896894b 0x240253ec48314f9 0x17745254adf8bae 0x239e24388e69497) (w 0x2a0a47cc1eb11f1 0x7d44ca4a8386fa 0x26fe0f489be932b 0x29221d2c37d0749)) (q (w 0x12145454ae18bc2 0x22ce24688b29517 0x2a0254dc4831535 0x17544ba4a818906) (w 0x23ce2ed88f292eb 0x122f7c5ef0009 0x179c00245f18be2 0x17a62f480048bcf)))) (q (q (q (w 0x7e2002c5eb0009 0x18740fc45eb8c36 0x187630f81f88c37 0x7e230fc62103f1) (w 0x18ac11641f98c46 0xe163398384845b 0x18322e6c72d0b99 0x1c3c304460d8e36)) (q (w 0x8b6378822c8c13 0x1ae2301c66d0c05 0x1c4c33c46218e26 0x17fe38985fe8c47) (w 0x18b2313c7130c4d 0x1c542f3462b8e26 0x186e38a861a8bcf 0x18722f4c7090bd1))) (q (q (w 0x1c24338461d8e12 0x1637380048c5b 0xe1230fc6e70c3d 0x1aa434143858dce) (w 0x19c635486948cdb 0x19d22f7c6a90bdd 0x197c2f846738d52 0x7be0f780128be3)) (q (w 0x4a0ffc1ff0025 0x79400941f583ea 0x7c60f8801283cb 0x4a0f9c1f30025) (w 0x1ef400941fd83fa 0x19d63e580128cbf 0x4a33cc7970025 0x1f6c00946838f9e))))) (q (q (q (q (w 0x1aa63eb80128d2b 0x4a35cc7790025 0x1f4c00946e78fbe 0x4e39b80128de3) (w 0x81a005c00b040d 0x44103400f801e 0x81e1c084a28023 0x1292250c3810941)) (q (w 0x12bc10344a38702 0x128625784a0840f 0x23f2251c4af0945 0x1744ca44a58baa) (w 0x1c3e0e188b28e13 0xac2389c5d31535 0x4ec5594715843a 0x3c00581f28e37))) (q (q (w 0x1cde1a083748e5b 0x13d23bcc3d30a9d 0x137c46247978a62 0x22dc33047bd89ba) (w 0x1f3e37785408f97 0x6723e9c5ef0c85 0x1f6e1f587d792ca 0xdda3efc34d0be5)) (q (w 0x2b3a459c3430bee 0x24841bb48fd8836 0x2a6e24e8574932b 0xde2559c5f10d79) (w 0x22942cf4acf8f96 0x106c2b948a586f2 0x6c2572c29115c7 0x1f5c1f34ae781da)))) (q (q (q (w 0x2a6a3ebc07d0812 0x290a54dc2910836 0x27841924a438522 0x2ba62758a7893c3) (w 0x13ac2a585151329 0x1f3e28b87ce932b 0xa32575c3c90b89 0x153c2e284ed04e2)) (q (w 0x10f2576c5310a96 0x107c1d24aef872e 0x2bce38c85b495e3 0x17f628b83a30bf9) (w 0x16d23e5c7cb06e9 0xd6c2e14af58ab6 0x2be62bb855e95ef 0x2bee28f86730dc5))) (q (q (w 0x150a57ec51d1189 0x113a57fc3790bee 0x1712580c13908e2 0xb5c2c74b0385ae) (w 0x1a764d1869c960b 0x6440c680d101d5 0x2c26018843c960f 0x2c162df8b050b89)) (q (w 0x148a585c3c70a11 0x2b82586c4fd04ce 0x1a442114b0f839e 0x29a61d18a688d23) (w 0x1392588c9150925 0x11fc2e24b138456 0x2c5e24e8564962b 0xdd258cc5f30dc9)))))))) (q (q (q (q (q (q (q (w 0x1b8428f4b1b83aa 0x2c7624e85608a3f 0x1aea58fc6930845 0x108e10384230ce2) (w 0x19c61cb821d09a5 0x6c2590c4a715a1 0x129c2844b238216 0x167c1628582964b)) (q (w 0x2c9e10c84d08b07 0x7e22c1c5830b31 0x5542304b29860e 0x1664589859c9657) (w 0x18b435284769627 0x1a9620d856e8c5b 0x15842af80cf0841 0x149c1da8508965b))) (q (q (w 0x2cc6087843c965f 0xfa41f280490759 0x2cce1e580b8875b 0x1b4259ac11b15dd) (w 0x16e42a54b378be6 0x2ce648884948b73 0x245c24a4b3b8b6a 0x2cfe136825c967b)) (q (w 0x9025a0c15d1459 0xcb42e24241807e 0x2d16030825e9687 0x152a587c341161d) (w 0xf1c5924b4787fe 0x2d2e48f819a9693 0x2d362c582a90ae1 0x132a5a7c0e501c1)))) (q (q (q (w 0xc1c2524b51870e 0x2d561a1897296a7 0x15fc57e830706e5 0x2d5e2db85b50b02) (w 0xdd25acc5311609 0x14224fbc8bb13ee 0x15dc2d34b5b87a6 0x254c1ba85b505ea)) (q (w 0x125c35b86ad0cd6 0x2d76275899507fe 0x118a45ec8bd092d 0x101445f4b5f878a) (w 0x2d8e14f856296c3 0x16da5b2c5ab09f9 0x11d41a384971222 0x2da601a821e96cf))) (q (q (w 0x280a5b5c5310b7d 0x1184231841b0742 0x13345b484ca9407 0x2db62338a6496d3) (w 0x152a5b7c2f50b4d 0x14225b8c5270832 0x17412e4b738a4e 0x14be28485130a5e)) (q (w 0x17125bac1370649 0xdd25bbc52d1332 0x5642304b798686 0x2df61a1837696f7) (w 0x89c1ee8b651659 0x2dfe14882f296cb 0x2e062c6830d0b4d 0x170a542c3b51509))))) (q (q (q (q (w 0x2d0a5c1c58d06aa 0x157a5c2ca530a56 0x13025c3c7271346 0xd7c2e24b8989aa) (w 0xa325c6c52d1717 0x22cc2a14b8f84d6 0x2bc620e8af09167 0x15d25c8c34315c1)) (q (w 0xd0c5ae4b938856 0x2e5628a85c096bb 0x11725cbc0f50335 0x2afa5ccc3d30792) (w 0x10945cc4b9b88f2 0x16241548572973b 0x2e6e5ce8b9a973f 0x17025cec3c50a95))) (q (q (w 0x14c455f4ba18a66 0x2e9611c84f29747 0x9725d3c3910995 0x19fc1d54ba984de) (w 0xb042c24bab92aa 0x118a5d6c55f0aca 0x1641fc4baf88f6 0x2ece1df85131763)) (q (w 0x16d25b9c3b116e5 0x1abc24a4bb58af2 0x137c10784be8d5f 0x137e1c384bc841f) (w 0x11925dbc3bf07f1 0x22725dcc42b02ce 0xf242a54bbb8762 0x104c275893b177b)))) (q (q (q (w 0x2f061d883f4977f 0xff25e1c89f0d6d 0x19041504bc58742 0x2f1e33987048c83) (w 0x12625e4c2910ae1 0xebc1fc4bcb8d66 0x10f41f9845e979b 0x2f461ca83fc979f)) (q (w 0x134255ec21d1579 0x10ac5bd4bd3843a 0x8741ca84d096f7 0x2f5e11784d097ab) (w 0x2f6606e80d714f5 0x2eb25edc22f043d 0xc442d34bdd978e 0x1acc2a14bdf89de))) (q (q (w 0x2f8e2078a4b17c3 0xc925f2c14f0361 0x16342d34be79252 0x2fae1e685be97d3) (w 0xc925f6c68b0db5 0x16842a54bef8bf6 0x2fce29885bf17e3 0x2bf25fac23909ed)) (q (w 0x113a5fbc5810afe 0x129c4674bf98276 0x17ac315825297f7 0x1fec1ad877a97fb) (w 0x2e425ffc46b08da 0x53c3da4c0188d6 0x29be23a8a6e9807 0x30161a7847515c1)))))) (q (q (q (q (q (w 0x109c21e83f308c9 0xc243fc4c0782c2 0x302e085875a9813 0x2466235891916f9) (w 0xff2606c4a70a25 0x303e51b839308b6 0x300a608c39311d1 0x17dc5174c0382a2)) (q (w 0x24c20b83f89827 0x4f40a085f0982b 0xc0c1a48374982f 0xdd416285b49833) (w 0x24245be42c58692 0x50c2f74c1b8686 0x11b45874c1d827e 0xcf41808374983f))) (q (q (w 0x25a620c89689843 0x308e008800f0f69 0x308a5edc02f17b5 0x75c48c4c238016) (w 0x309e0768a7a984b 0x170a5e2c0751789 0x13142a54c298596 0x13262aa84c89857)) (q (w 0x30b623180dd08b9 0x30be24a89270899 0xf9a618c3c90a15 0x2f1c2c14c3392be) (w 0x30d62f0872a978f 0x2e405e823714e5 0x229626b88a494e7 0x30de0c680d10321)))) (q (q (q (w 0x30e6060823f0049 0x30ee13882750b89 0x30f604b80930f69 0x30fe3da88f51725) (w 0x310615485890ae1 0x153a47ec8fd14e1 0x122c0ce4c4384e2 0x10fc3b24c458272)) (q (w 0x312617d8617188f 0x143c2da824313c1 0x23524f0c4a90aee 0x27ba625c8eb075e) (w 0xf3c28787ab0486 0x1ccc25684d50826 0x25c21284d309a2 0x15c3e48ab1005e))) (q (q (w 0x24ec1c883fd00ea 0x121c47588d517b2 0x31361e7850893df 0xda44fe4c4f94aa) (w 0x314647782850426 0x28244be83fd00ea 0x27bc21284ab189e 0x23ac2438393146e)) (q (w 0x27d43d84c5391aa 0x1bd43808a2f0abe 0x28244c28c558b96 0x25f4255863d189e) (w 0xf3c4f78c530f56 0xffc1e684630826 0x106c21287ad155e 0x23ac46a8393146e))))) (q (q (q (q (w 0xcec1924c538f46 0x315662a85c50bf6 0x1f2262bc41511a9 0x23aa62cc45f01ae) (w 0xd1c5204c5b88ba 0x170c4d18af89483 0x13fc3d8833b0dae 0x14541268a41141a)) (q (w 0x5741ec879b0eea 0x106c099845702d2 0x235404983f8941b 0x25c1fb4a4198ae) (w 0x11944754c5d8726 0x31864a1828298bf 0x1956126899f0caa 0x15dc32787170cb1))) (q (q (w 0x12ac1218573064a 0x282429786598a1e 0xd1c22e83d30caa 0x36c0ac879b0eea) (w 0x1ec462f813302ce 0x109c1fc80751402 0x235449d87a311d6 0x29043e44c6398ae)) (q (w 0x315c46a8c5d18c6 0xe4c04b83fa9483 0x317623c846098af 0x23ac46a83af1481) (w 0x23545588c589483 0x15c22f4c5991d6 0xef41fa83fd079a 0x31661e68c5898c7)))) (q (q (q (w 0x10f41d783f518c6 0x28aa632c8eb11aa 0xfe224dc40f0936 0x290462d83cd013e) (w 0x316e46a8c650726 0x317c633c3cd1465 0x316c4b78c5b11aa 0x23ac1d788eb11aa)) (q (w 0x26d429e4c5b91aa 0x1ebc4e184d70abe 0x18f462849b58b96 0x29e426a84bd0d92) (w 0x28cc1fc846300ea 0xe4c3e489030766 0x109c50484b7070e 0x23ac62d8425130a))) (q (q (w 0xebc1fa4c5191aa 0x31a646a88eb18bf 0x23546288c6b8826 0x31b60168c5298a3) (w 0x1dd41a384750935 0x74c0b4815d0f36 0x10fc62989fb0f92 0xebc1e68463086e)) (q (w 0x1ccc3d188d50b96 0x23ac21387b11482 0x103c4da8c690f56 0x145c3d18a410e66) (w 0x31443d58a090f62 0x23ac21287ad130a 0x316c21a8c5b0836 0x1f241e78bb28937))))))) (q (q (q (q (q (q (w 0x27cc46a85090726 0x26d41e78a54936b 0x109c21284ab0a12 0x27cc47588d5136b) (w 0x23541e688cc93f7 0x19642844a4191d6 0x36c3cd83471732 0x290451987c902ce)) (q (w 0x1194099847b0eea 0x27cc4fd88cd1562 0x23ac46a87b10936 0x280224dc4b70f46) (w 0x23ac46a89f3136a 0x26d619d85c08cb3 0x31b43e480571475 0x109c46a83f507fa))) (q (q (w 0x187434049f391d6 0x29061d482c10d03 0x240c1e78c550f55 0x4cc20d8a0d07fe) (w 0x5a43cd824d00a2 0x26143d68a0908c6 0x1f2425b8659084a 0x126c23c84270726)) (q (w 0x196647588d513e6 0x269e28189a70a85 0x23ac46a83af0cb1 0x23541d78a008cb3) (w 0x126e32c849b11d6 0x28ea32cc3af08b9 0x2354625893b13de 0x23ac24d87a70f46)))) (q (q (q (w 0x143c1e984628937 0xebc62c893a93df 0x23541c88a7b18c6 0xd1c4f049f391d6) (w 0x36c40185750ae6 0x28cc3c287c902ce 0x215423383cd08f6 0x2e64500845d0266)) (q (w 0x121c2e583af146a 0x31941c989f30936 0x23324f0c8eb11aa 0x2152506c3af16b6) (w 0x28045068a090caa 0x4cc4f989e10956 0xfe403a847b0f0a 0x28cc3e481671006))) (q (q (w 0x11941c9845d079a 0x126c2438c65075e 0x1f2232ac8eb11aa 0x27d42af49e18126) (w 0x214420d86350df2 0x121c4758655084a 0xda440149f38936 0xa0c109824d13fa)) (q (w 0x121c42a89f3050a 0x91c52049f38936 0x15942af820d049e 0x26a4142828314e2) (w 0x1bd4374863d1336 0x28244c289f3145e 0x172c25b84ab189e 0x1f1c424844307b6))))) (q (q (q (q (w 0x1d421288510836 0x116c1fa83cf07fe 0x195421a88eb11d2 0x27ce24d848711aa) (w 0x90c506c63d0505 0x12b42a1850f0dea 0x212c26884d309aa 0x1f2401783cf13e6)) (q (w 0xfd403a805707fe 0x23542e5845b11d2 0x1094213849b090e 0x1f2632a843511d6) (w 0x317c3e48b5f11d5 0x23ac32a843511aa 0x27ce20983f48f93 0x10d43e48c6b109d))) (q (q (w 0x195424d848711aa 0x130c4a886c88f93 0xfe41c380750426 0x235449d897d07ea) (w 0x23ac32a87c908aa 0x235404b89e09483 0x27864758655084e 0x2d7e47584790f91)) (q (w 0x200c12681c11395 0x27843a1848706d2 0x29044fe8a0900ea 0x25f421289fb130a) (w 0x1f2422a88d51276 0x2d7c42a88eb0caa 0x23541fc849b090e 0x23ac32a87c908aa)))) (q (q (q (w 0x126c1e687c88937 0x195648483768937 0x11e43c2834713b9 0x19123e4c9b908f6) (w 0x252c1bc464585f6 0x23ae06c81f291ab 0x15d42b782cd0561 0x235e21488d692fb)) (q (w 0xd0417d894b06e9 0xe6421e494b8b96 0x15d24f0c427130b 0xa6c42889fb884a) (w 0xb342ba49fd8522 0x26f2504c4250ade 0xac42ba4a4184ca 0x27725afc4251412))) (q (q (w 0x172c3224c4b8a2e 0x58c0b08a1a8c8b 0x2df2627c9b90936 0xbec46a4c139826) (w 0x45c08987c491ab 0x134c119821e98a3 0x8444de4c538996 0xb0c17c833f0496)) (q (w 0xde41bb8283050a 0x1594380866b0c7a 0x75c14d8c53093a 0x30c21487411086) (w 0x1d44a08099013a 0x172c53d841b11d2 0x1f0c41d88390936 0x1fac4dc8391102a)))))) (q (q (q (q (q (w 0x140c44f86dc98ab 0xe841df883f049a 0xff424e81d505f6 0x31440d78c530ec6) (w 0x200462a81170216 0xe441b6836b0fd6 0x20e44dc849b0b96 0x211421f8762913f)) (q (w 0x75c4d689b705f6 0x23a403a80990e82 0x31561b687eb0426 0x1d404c89b70e81) (w 0x13d41e483f8936f 0x123c35f4c599206 0x316442084d7114a 0x10fc42282fd136e))) (q (q (w 0xe4c1c382130b96 0x12742ba8842891f 0xb9c26182910536 0xde4330816f1116) (w 0x123c3b181d505f6 0xdac40085cb086a 0xe1c1b687eb0426 0x2acc25149b798aa)) (q (w 0x92c00c80c70536 0xbac17384c3049a 0x5bc4458281050a 0x172c1bc8661115e) (w 0x26dc24d4ab38426 0x227c51188391372 0x26de0ea8762913f 0xc9262dc24d0501)))) (q (q (q (w 0x317e14086518ca2 0x318e1a081cb06ed 0x2d3a624cc490fd9 0x21443b28c658852) (w 0x2514148829b03a2 0x318c3c28c4905ce 0x18dc45785f50cc2 0xdb43f685cb050a)) (q (w 0x1d4089836b1006 0x26e404c8743035a 0x251644f84830936 0xffc42789930df9) (w 0xa6c5e084130aca 0x10a426a8851095a 0x29ec268849d0836 0x84c425839118a6))) (q (q (w 0x26e42e589450412 0xdac401836d0fda 0x44c004889f0906 0x224c42746fd8936) (w 0x222c21f84c118b2 0xdcc0e386610eca 0x1f1c40b85cb1566 0xe1c1a082130012)) (q (w 0x288c3c2843d1892 0x6c45ec814f01ba 0x1fb44dc81130dfa 0x126c1b5880306da) (w 0x24da37ec89f0906 0x222e1fd8a330726 0x250424d81b10826 0x26e444f84830dfa))))) (q (q (q (q (w 0x2acc0e38764928b 0x1afc4498c49087e 0x29340a883870f0a 0xdac40187c7102e) (w 0x25040d8888b07fe 0x84c25b89b90dfa 0x213c24d836d0fda 0x1afe44f8483128a)) (q (w 0x293435f83911095 0x26e424d8c11126e 0x1bf44a0889f0906 0x1d0a445c4390d7f) (w 0xde442781d1082e 0x285c375866b0a86 0x127426a85030dba 0x84c4258c5309a2))) (q (q (w 0x21341268a390412 0xff41ff83a1077e 0x1d9417d888b07f6 0x3b408b810b126e) (w 0x200c37e89410d7e 0x120c1b6836b0fda 0x126c2e589b9113e 0x213c1d089a68d7f)) (q (w 0x172c04c841707fa 0x140a375c3ff0936 0x22bc4cd8283178a 0x1d0c0e883790cc2) (w 0x134424e84d50dd6 0xff237ec5cb09a6 0x21341dd8a3b0352 0x1afc24d83910dfa)))) (q (q (q (w 0x24dc04e8bd08353 0xeec51d816302c2 0x58c4e6488b8936 0xe541f881b1113f) (w 0x213424d81a90dfa 0x28ea0d4c6bf1116 0x126c1ca83ed113e 0x40449b43ed8d7e)) (q (w 0xef41f781b1020e 0xfc635f849b1476 0x1e141a0890918c5 0x4cc0b281551006) (w 0x6a237ec49b0b96 0x1bf41f8876505f6 0x127426a86eb0e86 0x21341f684d309a2))) (q (q (w 0x1afc109884b1116 0xdb424d41a98412 0x9341b5880287db 0x126c0d4888b109a) (w 0x1fb4109884b0d7e 0xeec4f741a987da 0x1bae121824d109a 0xd0c0c5847910a9)) (q (w 0x214414d83210676 0x1bf635f842b01aa 0x134c445c49d0a05 0xe841dd83f3109a) (w 0x318c3c286fd08ca 0x22bc4958a170cc2 0x200c37582830c6a 0x2743a1894706d6))))))))) (q (q (q (q (q (q (q (q (w 0x126c2e580750132 0x212c10483db0d7e 0x2f341f687ed0426 0x26721f9c1a90d7e) (w 0xfcc44f86eb813a 0x126c109884b0352 0x6a61f687ed0d7e 0xeec426824d18bd)) (q (w 0xd0409981a9155e 0x59440181550f0a 0xfce24d86bf113e 0xbe41c38ab31095) (w 0x144c0fc83fd094e 0x21342f788510776 0x92c14c82930536 0xc8c121824d048a))) (q (q (w 0x1984457864f0502 0x212440b85cb06ee 0x10543a146fd8f8e 0xd041f986fd0396) (w 0x200c3c28015013a 0x4cc0b28155113e 0xfb43f686bf0936 0xfc43b243f38352)) (q (w 0xfcc1f687ed05f6 0xbac03a8ae687e3 0x1bf6457816f050a 0x6c449b810701d5) (w 0xef41f780d505b2 0x1184231818b0b86 0xd0442a878508fa 0x19841b984a50676)))) (q (q (q (w 0x126c2e583f10dfa 0x6a41f687ed0d7e 0x24f442a43ef87e6 0xfc61f986bf094a) (w 0x41c08083bd126d 0x1afc24d81b107f2 0x1e141d78bae9213 0x242404c874318c6)) (q (w 0x172c1f882fb0eca 0xfb43f686bf0936 0x1d921f8c3ef07e6 0xa1417d80751212) (w 0xfc433088af0dfa 0x6a41f687ed0936 0xdac40183ef07e6 0x109c51a41a98936))) (q (q (w 0x254048893707db 0x12744ff43ef8936 0x119428989d70836 0x21341da83f1945a) (w 0x26a41418243049a 0x7441bc8661115e 0xdb44ec85cb05f6 0x126c03a836b1006)) (q (w 0x212a1f9c3ef0e86 0x1594109849d09a6 0x1bf624d89a90dfa 0x1f24484ca0513b9) (w 0xdcc252859d0676 0xa6c37e86610e16 0x312421f89d713b6 0xc421e841b084a))))) (q (q (q (q (w 0xdb44ec85cb005e 0x126c0d7836b1006 0x1afc0d483f30eca 0x318c23d878487e7) (w 0x126c1b588030b96 0xfc41268a468dfb 0x22bc4d482831283 0x16423186fd0cc2)) (q (w 0x1d0c1f980a100b6 0x276435f807507de 0xdac40181a906da 0x90c32443ef8936) (w 0x127c42683c107e2 0x159424e8c53144e 0xa6c17486470df2 0x106c212843b13ae))) (q (q (w 0x286c076836b1006 0x1d9417d81170226 0x126c1b689d90216 0x24ac3e4832087e3) (w 0x275c14d82e90c8e 0x291c126836d13b2 0xfce24d836b1006 0x17bc0fc833f06e5)) (q (w 0x82c10882990526 0x19ac32682eb05d2 0x2d7c24e85030dba 0xf04523824d07e6) (w 0xfc423284610742 0x1d9450d82fb0086 0x3b408b810b0226 0x1afc2e583ef0362)))) (q (q (q (w 0x27643e38849102e 0xdac40181a906da 0x19ac1b942e98936 0x84c2e584c30d92) (w 0x27f4312832287df 0x289c10983ef093a 0x10f41c383971892 0xe5c26943f193b2)) (q (w 0xfce10482131096 0x12741f98c4905cd 0x194c2fa89a30aca 0x10944eb829b0646) (w 0x1e141a083f10836 0x4cc0aa8c4f0356 0xdac4ec880305d2 0x6a435f849b06da))) (q (q (w 0x144c5d485088353 0xfc636a850085d3 0x143a312c1ad0935 0xed44f7464787a6) (w 0x1926121824d148e 0x1e042b1847d1409 0x20dc19d83410df2 0xa0c4e589c90c6a)) (q (w 0x10944eb829b0c92 0x1cfc21e81d70836 0x1afc2e580950062 0x1ffc1b689d900ea) (w 0x121424d862506d6 0x11f43c046498352 0x272c4e488370682 0x191c52346538b96)))))) (q (q (q (q (q (w 0x118c0eb8653049a 0x24402d80590e7e 0x1d435f84270f82 0x126c312836b0ffe) (w 0x191e32481a9090a 0x19264ed843f0ec1 0x189435f86471469 0x1d62312c49b035e)) (q (w 0xe4426946478226 0x7bc4d686830ca7 0x27404d807503ea 0x6bc24d46d58936) (w 0x251621f86e68dfb 0x6a40eb86d505fa 0x26c04e80990026 0x27404d87b50936))) (q (q (w 0x1d641b6849b0c4a 0x126c312809d0136 0x126c31286bf180e 0x301c35f49478dfa) (w 0x1bf637e849b0c4a 0xdb43da82fb0da9 0x74c24d809d0136 0x2744a386fd0026)) (q (w 0x126c312809b0132 0x25143ac46258352 0x1bf617d82fd0dab 0x1a5437e81cf1225) (w 0x1ee435c81f516be 0xfbc51346fd8f6a 0x10f424e8387072e 0x244c4eb842516be)))) (q (q (q (w 0x19221f7c34113b2 0xfbc324c2fb05fa 0x27643ff8781039e 0x6a424286fd181e) (w 0x554099836b06da 0x189435f81b102c6 0x28ec1fc43ef8936 0x244e1de81630dfb)) (q (w 0x1a54175849f1431 0x1ee45af82fb049a 0x1ed410981f506d6 0xe841dd86830de2) (w 0x7bc0fa83fd09a6 0x11ec35c43fd9226 0x1ee423081d51296 0x1a0c109836b0356))) (q (q (w 0x3b41fe83910876 0x4643da810b0c8e 0x28d21fec1171226 0xa6c4eb8913884a) (w 0xdac3ff81d50c8a 0xff462789d90ec2 0x3b408c810b022e 0x121435f849b07de)) (q (w 0x6c20d4c6250352 0x18940d481610226 0x314a0d4c6bf0936 0x8344de43ef8722) (w 0xf4c2e043fd842a 0x68c24d46258b86 0xe1c55946458352 0x25161de86fc8d7f))))) (q (q (q (q (w 0x17aa4a3c3af0df9 0xef43da494b8c56 0x28d460886fd084e 0x1fb424187eb06da) (w 0x264e24d864506da 0xa024cec6f90ac5 0x120c3a049a78c7a 0x120c3b149ad8e86)) (q (w 0xa6c17349cb8eca 0x200435f8c54939b 0x7a41b58839102a 0xde433088af0502) (w 0x126c0d481b30b96 0xe411646bf8426 0x18042f5808f09b6 0x179c2f182450526))) (q (q (w 0x120c40b88491006 0xb9c0f480470d7e 0x22bc0b78281050a 0x3c407b86610cce) (w 0x172c17d88d506f2 0xf6c0d481b30326 0xe624d821306d6 0x181417c80fd05d5)) (q (w 0xa4c2f385ef03f2 0x91412580770532 0x193c14082850646 0x4ec33088af02de) (w 0x200c3c2834118c6 0x120c40b88490f8e 0x1de24d81930b96 0x1dc41c848f18a9)))) (q (q (q (w 0x272c0ec81dd135a 0x6a410989470072 0x19141b58993096e 0x19144a340398936) (w 0x1fb424187ea80ef 0xe444698a3081e3 0xe403b8a2301ef 0x1de21a88e88073)) (q (w 0x8b642784831081 0x232a149c6330501 0x272c51282fb049a 0x31641fc843f0762) (w 0x6a40d985cb1206 0x28846088039045a 0x3dc511821306d6 0x1dc21e836d01e2))) (q (q (w 0x12bc4de40398936 0x69401c40778702 0x19144a3849b0352 0x22bc62d8a468073) (w 0x12ac3308213165e 0x276c4ca8b7d144e 0x27744b889af01e3 0x1ffc418847908f6)) (q (w 0xdac0d985cb090a 0x28b44eb836d13b2 0x68c51d846308ce 0xe44dc849b0352) (w 0x1bdc2bc80f0834b 0x1f2423d89dd0f0a 0x6a40d985cb08f2 0x275c1b689d91372))))))) (q (q (q (q (q (q (w 0x126c1b5880308ce 0xa04121894081e3 0x68c4dc88af1352 0x126c1b689d90352) (w 0xa661b68c48845b 0x1334513448f8936 0x15941048213093a 0x694078884e8c03)) (q (w 0x118c232841b1476 0x6a40d189b9145a 0xb9a078c49b0072 0x19840b789a90c02) (w 0x6cc2e5848f06f2 0xdac401829b0352 0x69624d836d13b2 0x158c5be833b1211))) (q (q (w 0x24ac37c86610642 0x9341408635115e 0x286c2568a4707e6 0x6cc2e583b7076a) (w 0x200c14d84550836 0x28d421289d706d6 0x27644dc81a90346 0x1f021f9c49b06da)) (q (w 0x289c2698397076e 0x11564dc82090426 0x127422a864905cd 0x11560b789a90aca) (w 0xd043b081d90f01 0x123e1bc837705f6 0x1ffc14d84550cc2 0x172c07883f3090a)))) (q (q (q (w 0xdb44ec836b0366 0x28d421289d70836 0x26e424d81a90346 0x6cc24740f18072) (w 0x14542858a4688ab 0xc842a08243049a 0x1e0439f8341081e 0x126c2e581d903ba)) (q (w 0x291a247c4850352 0x118c28484791896 0x14fc3e083b70a2a 0x133426984d5072e) (w 0xb9c1048213144e 0x1274247876105f6 0x193c4d489910aca 0x1154330866702de))) (q (q (w 0x172c24287ff0536 0x106c1b689d906d6 0x68c51a842513ae 0x126c07889b90352) (w 0x84c25044558072 0x8b44a486210aca 0xf8420189551352 0x22cc37b857d0cc2)) (q (w 0x11ec4ee83770f0a 0x135423384790f92 0xfcc0d2829b08c6 0x205c42488031052) (w 0x10944eb80f108aa 0x68c4ec8a350836 0x126c2e5836d06d6 0xe44dc81a90366))))) (q (q (q (q (w 0x68e0b083ec81e3 0xe44dc849b01e2 0x10f401883988073 0xbc01884d281e3) (w 0x8b637c8564834b 0x6a424d81a70071 0x55423e84628073 0x14541ff8540834f)) (q (w 0xf86109884a8353 0x20fa1f6c4eb0999 0x18a410b43f3893e 0x127c2b044558bce) (w 0x144419782b0891f 0x16fc2e083c70596 0x15c42b780df0a56 0xf24289432f8b0e))) (q (q (w 0x10d4629449b8a16 0x81412e4511800e 0x144406f83330562 0xac4101852709e6) (w 0x13ce06f849b0666 0x144628483b904b9 0x241c10285a709e6 0x37c24d83330562)) (q (w 0x2682279c5710ade 0x23439945638bbe 0x1ec39f45cb80fe 0x263a300c5cb0f3e) (w 0xf843f64629811a 0x1014619849887c3 0x10942b746338bba 0x1e7c09b87808c6b)))) (q (q (q (w 0x4dc3c646458ffe 0x2282324c80b0f56 0x14a428546bf81ea 0x1f262ef88788def) (w 0x1732465c40507cd 0x23561a188d3943e 0x2426007800b0d29 0x2506007800b0f71)) (q (w 0x1bfa4a3c54f0fe9 0x444a046ff922a 0x115e22b842c9283 0x44005800f0cf1) (w 0x264e47f85709293 0x26562a683cf0aa1 0x134a357c6af0b39 0x129c26649a1894e))) (q (q (w 0x26b621384609353 0x103c41849af88ce 0x11b43c949b9880e 0x11b43be49cb88d6) (w 0x14942a649d79006 0x17cc35e820693b3 0x27761d183e493b7 0x26124f7c3a307cd)) (q (w 0x11d442349fd8852 0x17024e5c9cb0f06 0x127c3f84a198b0e 0x287e2bb8ae29437) (w 0x1ea24cbc9cb132d 0x2b142d349cb8a2e 0x288e0ae84629443 0x25c33c4a258782)))))) (q (q (q (q (q (w 0x101424b4a278126 0xb4c16485709473 0x291e26b853e8593 0x2936144828b1291) (w 0x27e2311c6230bd5 0x1712559c5251606 0x13ac2a64ac5879a 0x2b9e2998c4295c7)) (q (w 0xe43d185e1117d 0x1dd439981cb07fe 0x2c0e2998ac506be 0x5aa5d4c46d14c9) (w 0x10645814bc580be 0x16341aa85c09607 0x301e4d1856497a3 0x2f42556c5e11559))) (q (q (w 0x154a607cb8307a6 0x14c42a94c33846a 0x312e1e684f1046a 0xf3462585b90b4d) (w 0x2d1c24c45b989e2 0xddc01c8669122a 0xcec1ad8775039e 0x13c42f085310b8a)) (q (w 0x303c4a487a30b72 0x2d1e29285c08b73 0x1dd2607c5a116d5 0x11e423f87a1183e) (w 0x1e6c01c87a3181e 0x14c42a545b98b72 0x1262607c5b9079a 0x1e8c0eb85e1127e)))) (q (q (q (w 0xffc562833b0072 0x2fcc52685470e66 0x24fc298854c927f 0x16fa2dccc0f0b72) (w 0x16e4298893f8b1a 0xe8c22845b9981e 0x300601c8c00981f 0x16fa625c35d0b85)) (q (w 0x8f427b4c4f88f2 0x93427f4c558b4a 0x316e23587a098b3 0x317e10084f716d1) (w 0x2b42634c06104b9 0x31a41368b490b8a 0x141628284a701be 0x18428283970cf1))) (q (q (w 0x14141cb88f48a0b 0x10a433c450580c2 0x14142ba8c69872e 0x129c24d84a700c2) (w 0x14ac21a8ad08a0b 0x14162538505164a 0xfa420485510f55 0x172e05d87330b96)) (q (w 0x133401a8aa504b9 0x1414253894909de 0xd4156867898d7 0x8042d084cd16d2) (w 0x14142c4849b18d6 0x31ae63484a70aea 0x129c6358c690add 0x31a412c849a98d3))))) (q (q (q (q (w 0xa9c55b8949094e 0x126a635c4a70a0a 0x129c2c482b1154a 0x1414634800d000e) (w 0x129c63584f318d6 0x24741404aa58a0a 0xf3c11782310b96 0x90c13780531292)) (q (w 0x126a2e5c2090f3e 0xe42e54c6b894e 0x2c944f48391070e 0x252427784cd00c2) (w 0x16246348c6b04b2 0x129c2828aa50ae2 0x172e29384f68a0b 0x252415385710b12))) (q (q (w 0x18412c8b2518a6 0x129c2698233000e 0x972552c505115a 0xaa412e4c699882) (w 0x31a42e542a98ae2 0x134c119826f1292 0x2a9428288ad094e 0x31ae1b4825c8b97)) (q (w 0xbf42cd89a70e21 0x82445684d50e23 0x1ec42e785770486 0x162c63587990f5e) (w 0x2a941028c690552 0xaa6253850509a6 0x37c38ac7150cf1 0x15c42d0859298d3)))) (q (q (q (w 0x16a412b8aa518d2 0x134c11982a91292 0x31a628288ad094e 0x1c5400482ad18a5) (w 0x10a42ba471589a6 0x95c552871518d7 0x134c11982a91292 0x31b628288ad094e)) (q (w 0x1e62637cb030a9d 0x175c33c821d0e22 0x1ebc63787ab18da 0x15dc63487b10b0e) (w 0x95c38a85710aea 0x172c154894904d6 0x82426a8243154a 0x22b425384d30466))) (q (q (w 0xaa6253849b0a0a 0xfe2282c05f02e5 0x8141b345cb8776 0x176443f436586ca) (w 0x24c21b3c96710aa 0xbec56747118bc2 0x1ca238ac1d50bc2 0xada463c49f118e)) (q (w 0x24c6166856b01be 0x14f24b3c3a310e5 0x1a845fc4aa58dd2 0xaa43d64c698836) (w 0x30962e98c2498db 0x2e5a4cac4f11329 0xdb43cd41b5836a 0x75c3d14b9786d2)))))))) (q (q (q (q (q (q (q (w 0x1fa2478c8f10e66 0x143a637c7f5080a 0x1fa2638c3c5079e 0x15dc16d4c73811a) (w 0xc8c2da80e30522 0x1834495895302f2 0xf3c56240e3868e 0x40408387b482f3)) (q (w 0x1bc1b085c4820f 0x37422b42db87ae 0x183604c8a2688af 0x2df2083c109020d) (w 0x122c56441098baa 0x28be2e88a2e944f 0x2ed2396c0110e59 0x17445154ac98b9e))) (q (q (w 0x29de2448a769457 0x2b6a580c48b1601 0x122c4724adb891a 0x2df62e78c1891cb) (w 0x1da5dac4871869 0x177451c407783da 0x291e2eb8a469473 0x1a4258dc5e11635)) (q (w 0xdf45d5469186fe 0x304e2ef8c129757 0x3092602c1cf1809 0x175c4584c198906) (w 0x298e2e78a629163 0x1c8236cc4890db1 0x12343eb47218bba 0x22ce2e888b28faf)))) (q (q (q (w 0x246257ec4b315f9 0x175416249198906 0x2fde2598bf6858b 0x1ef21fec1e707f9) (w 0x1c416d47bd8962 0x297e2ed8a5e85b7 0x232a379c5dd0de5 0x121451c48cb890a)) (q (w 0x307e2418c1e9473 0x18ca60dc5d51835 0x177c56e4633890a 0x1c86242872095bb) (w 0x2d9a534c48914d1 0x178448c4b678ba6 0x2d562ea8b549233 0x2e1246ac5d511a9))) (q (q (w 0x177c4524b8588f2 0xb6e1ea82da914b 0x25ca5aec5e116b9 0x164c2b84c258682) (w 0x2c260168b08986b 0x31d6003800902d5 0x1fd263bc2691189 0x127c25f4c7989ae)) (q (w 0x31f61dd86fc98f7 0x31fe41b84070ea1 0x12f2640c4f70999 0x135c43f45578aae) (w 0x10144254c8390d6 0x1446288850a990b 0x169a59bcb3709cd 0x10244144c8785ae))))) (q (q (q (q (w 0x4443aa44098e86 0x219c26b887a9913 0x218c26b88709917 0x3c00886e6991b) (w 0xe8c2814c8f8016 0x324e1eb854a9923 0x7d264ac58f1741 0x325e005800f0022)) (q (w 0x21d264cc01103dd 0x196a64dc8790af2 0x15e43fc465b8c3e 0x327e07985f0993b) (w 0x1ad2650c15f08c5 0x179451746b58782 0x163c2e045e59456 0x32962c786249947))) (q (q (w 0x2b22653c3a108c9 0x16d2654c5cf0e32 0x1c5c50fc44f143e 0x32ae39588b70d42) (w 0xaa63d682a90f51 0xc461868311192d 0x32b6395868b07d5 0x32be02e80611459)) (q (w 0x191a658c21312a1 0x443ac4cb3822e 0x170a65ac00b001e 0x2c3784a6d94da) (w 0x7c265bc011001e 0x1f0265cc0110016 0x32ee008800f0016 0x32f641682130fd1)))) (q (q (q (w 0x239465fc1370f05 0xfc44764cc1833a 0x13ac5b443f1849a 0x33162c385a69987) (w 0x20f250ac24d1429 0xe8c41c4cc7893e 0x51465f4cc99052 0x1f9412687f2997f)) (q (w 0x200c2ec8a649997 0x11b43e24ccd8072 0x24da667c6b9126e 0x334600780110016) (w 0x7360e681c90e5d 0x1dd2669c5d9117d 0x1da266ac13b028a 0x1fa266bc21301ea))) (q (q (w 0x29da4f7c7f313de 0x23844724cd992c2 0x17642494cdb8506 0x44005868299bb) (w 0x444844cdf801e 0xa0c48e83e69213 0x14541d0850099c3 0x339603d8cda99c7)) (q (w 0x84c673c9a70b99 0x1fe4109886899d3 0x33b620b855099d7 0x22d651c808d1169) (w 0x1ca23edc48d0fb5 0x11c5204cef8ba2 0x14fa678c2850502 0x15dc5214cf39102)))))) (q (q (q (q (q (w 0x1b0c2cd88fb097e 0xa02521c8a30bea 0x6f41ba4cf58486 0x16344b54cf785f6) (w 0x2344144cf98e22 0x33f6046898899f7 0x61a580c69b1601 0x1ec4504cff80de)) (q (w 0x1fcc10988629a03 0x21ca681c28511da 0x17544904d05894a 0x8d41474921894a) (w 0x177c2ed88769a0f 0x342e00682b09a13 0x2f405c8237051d 0x343e17e8ace9a1b))) (q (q (w 0x2f2688cbe708a1 0x632689c27b04ea 0x1ec0ce4d1588ce 0x9346724d17828a) (w 0x34663358b1a99cb 0x2c6a68dc4730ce5 0xd243ef4b1b8612 0x34762bf86908fbf)) (q (w 0x19da68fc04704a5 0x15dc5e44d2188e6 0x348e121849a9793 0x347e1408d1f0509) (w 0x276e2bc858113b5 0xa04141801b042d 0x14fc2cb85b2842f 0x17ac31382169a4b)))) (q (q (q (w 0x189e50584fe842f 0x30b2693c46b092d 0xeec5574d298776 0x24c1de83f89a57) (w 0x34be0a085e29a5b 0x147a698c4eb0b4d 0x189c677451f8c3a 0x2fbc2e64d338a2e)) (q (w 0x34d61d8850e97df 0xed42874d378a4e 0x258450f4d398a4e 0x103c6934a1f92a6) (w 0x3ec2f14d278ba2 0x34f627689d89a77 0x170a2c2c4310b09 0x11b445e4d3f8b0e))) (q (q (w 0x350e1ff8ad89a83 0x12fc261839d09d1 0xbfc10582e689d3 0xa1c0cc82ec85ff) (w 0x34be09e8d2e9a8b 0x3e469d4d478bd6 0x234e12688d29a77 0x35262f586210941)) (q (w 0x16162b085850ac9 0x17cc31087070942 0x2042f74d4b8bd6 0x9141404d4d810e) (w 0x14fc1cf84e69a9f 0x153a273c2690a82 0x23841414d518a4a 0x11ac0a28a1e9aa7))))) (q (q (q (q (w 0x27a402e86fc9aab 0x25346aa4d578a26 0xff41404d55828a 0x9ac13a850e9ab3) (w 0x106429a854e9ab7 0x357612683208a6b 0x17026afc06d0179 0x17226b0c2d3059e)) (q (w 0x14826b1c4670676 0x2e946624d65860e 0x359e23f8d3e974b 0x148a6b4c07f07cd) (w 0xe841fb4b199632 0xa7c38385849ad7 0x17cc36884e89adb 0x35c604688e49adf))) (q (q (w 0x284a5c9c2ad1725 0x19444764a138746 0xbf43bd4651849a 0xa963e982a49ae7) (w 0x1f4e43f846b1089 0x532676c4ed19d9 0xa920a6c5e90c16 0xfda152c1eb0196)) (q (w 0xbe41bc4d75870e 0x196e32d83509aef 0x16d26bcc053031d 0xbdc2f54d7b88d6) (w 0x9e41388ae29afb 0x1cfc202874a9aff 0x4e452e49b99372 0x36060438c1c94bb)))) (q (q (q (w 0x1542579c46b15e5 0x360e20b84f10516 0x1d6a639cc730f31 0x67a4e9c9d31812) (w 0x3c65c4c09811a 0x34d62958d349973 0x3342377c6ef0a85 0x253a6c2c35906aa)) (q (w 0x179c302494f8426 0xa2c3964d8781fe 0x11b452e4d898512 0x362e03f89c894bb) (w 0x28e269ec28b1a79 0x28e2359c7230d66 0x1d025f0c40517c2 0x1ec26c6c75108d6))) (q (q (w 0xd3c43c4c5b98b6 0x2f0c51c4d8f8f1a 0x36462f186de9787 0x30626c9c8d91889) (w 0x306639c87fb080e 0x1e026cac291154d 0x16626cbc8270276 0x7e26ccc4b50962)) (q (w 0x19cc1818307067e 0x367618e82829b37 0x1f2a6cfc66906ed 0x36863d7879905fa) (w 0x17aa6d1c13f0cdd 0x357a114c5e30452 0x1b40c64d5f8512 0x369e3ef8d209b4b))))))) (q (q (q (q (q (q (w 0x36a6003800902e5 0x6226d5c7130ff5 0xd7c6d24dad80de 0xf6461b85049b4b) (w 0x36c607481309b5f 0x36ce074835d0315 0x36d60ae81590f81 0x3fa6dbc9d510e1)) (q (w 0x176c68746058c0a 0x33b61458cec9a1f 0x6326dcc5df12e5 0xa6c5534daf9b5e) (w 0x17a4305814a9b77 0x75c398414b819a 0x1274261460b839e 0x36fe20084929b7b))) (q (q (w 0x2bc62288af1089d 0x370641785171061 0x1e426e1c3cd0311 0xbf441a4d739ae6) (w 0xbf46474dc58fd2 0xd744a04dc79846 0x11f42e24dc986be 0x2c00886a89b97)) (q (w 0x73c3c04dcd801e 0x17840e78c249b9f 0x374e23486769ba3 0x20fa6eac2890e9d) (w 0x6226ebc87308d6 0x17ba13bc36304ee 0xfda6ecc1470292 0x21c3374ddb80ea)))) (q (q (q (w 0x9345614ddd8102 0x377e2988ad89587 0x32e253bc46d14ed 0x31ea6f0c23904d6) (w 0x112c2b24de38426 0x6ec6c986a29bcb 0x4e43eb46a394ee 0x345c3a447d78746)) (q (w 0x311253bc8090f52 0x32026c9c46d123e 0x9344364de7843e 0x23943d84de99016) (w 0x2343cd4deb9022 0x10146c94ded8ffe 0x90c28a88dc9b27 0x29de53b883e91bb))) (q (q (w 0x1db26f7c7171455 0x7543aa4df183aa 0x2346c94df3838a 0x138c0f384549b27) (w 0x210222ac543050a 0x1cc26fac80b1ae2 0x7360e6875303a6 0x74e3c08475106d)) (q (w 0x1cc643c84750f19 0x37de413807f0e81 0x16da6fccdc1106d 0x61a6fdc8371b82) (w 0xeec1744dfd81d6 0x380639689569bff 0x14425e3c433178d 0xf1c0314e038a4a))))) (q (q (q (q (w 0x37ae6f588469c0b 0x381e4088145108d 0x382649d83c90a9d 0x7d2705c07b1b19) (w 0x24ea706c1150236 0x57422f4e0f87fe 0x21e453188749c23 0x18ce04686329c27)) (q (w 0x21ca70ac391119d 0x67270bc811049a 0x17e431e82870096 0x3866040872b0b9a) (w 0x144a709ce1310ed 0x2dd43c84e1b84b6 0x32625bac80f1b6e 0x232264cc00f0016))) (q (q (w 0x5144134e1d89aa 0x67c0cd808d1bda 0x21146c987909c3f 0x28826c9c83510ee) (w 0x135c4644a218b0e 0x275e4eb88009c43 0x2a92711c3871595 0x22c439088b70b56)) (q (w 0x2f1a2d5c40509ae 0x2994458870b0816 0x2a9626b88b719a6 0x2f1e3be81391001) (w 0x27b222ac01f08a9 0xf045a049ed89ae 0xd601a82209683 0x1152377c4d70ddd)))) (q (q (q (w 0x6741428141027a 0x70c03d840f131e 0x18f44f6872b0bf2 0x115645b85cd0dd2) (w 0x280a4f6c3fd19cd 0x145c3924a03893e 0x86411c84cc9c4b 0x38a60f885129c4f)) (q (w 0x2102482c9050505 0x15e44584e2b9456 0x3336666880e9c5b 0x2da717c1631225) (w 0x8fc0204e318082 0x32ce0858cb29c67 0x27726e4c35b1b91 0x123467e49dd8912))) (q (q (w 0x38d62ef837899fb 0x349a547c485151d 0x17646df4d278906 0x2cde2588b369b7f) (w 0x2bea64ac2051929 0x7b44ed4afb8966 0x147e259851e93b7 0x1f5a680c1c11a01)) (q (w 0x12cc58c41b7836e 0x121e2438b4a8faf 0x139a45ac4851169 0x7ac4dd41f783ee) (w 0x26ee2e98af289cf 0x2972579c5e11785 0x174c5374a5d8906 0x1236246862894df)))))) (q (q (q (q (q (w 0x2992314c4891959 0x120c6aa4b198ba6 0x2d5e2ef8b569697 0x2a3a5d4c4831751) (w 0x12146df4a8f8bb2 0x2f0e2e98d7a890b 0x276a607c489181d 0xd0c49049db896a)) (q (w 0x122e2458d169243 0x1c8a5f0c5dd17c1 0x176c4f547238bbe 0x1f3e2e887ce995b) (w 0x26ea29ac2890a69 0x177c35944838906 0x26ee0dd8a5c8d67 0x2bc252ec1cf14dd))) (q (q (w 0x174c5a544898912 0x2bc60dd8ba894df 0x2c225a5c40707cd 0x9bc65c4d17885a) (w 0x355628b884c84df 0x140a25cc4b90b31 0x298c641455d8aba 0x4ec41e4d7b9192)) (q (w 0x143204dbf8f12 0x23246bd8c8a8c83 0x2a643be4c8b9c26 0x21aa6bdc8111006) (w 0x19f41c64e13954a 0x136c26c88c49c6f 0xc8c5728bf8918b 0xc8a572c64f124a)))) (q (q (q (w 0x2343284e39826e 0x1cec03d8c448ca3 0x23b271dc8010efa 0x1e9a71ec6151286) (w 0x38fe3d587af1162 0x291a477c8ef0f51 0x4ec6074b95972a 0x38ee71d879a9c83)) (q (w 0x38f60468e3d1ae1 0x2032721c1c31495 0x204440588071c5a 0x391e0f8849a9c8b) (w 0x1d72724c2310441 0x20947094e4b83aa 0xbcc10182209c27 0x1ec247fc8ff0b26))) (q (q (w 0x38b63d387ad1c5a 0x299469087df12e5 0x22c42bd86728fbf 0x21f4205833f03f2) (w 0x36e43f0882510d6 0x38b2726cb5519a6 0x38b672681c506da 0x39360e2836d0f55)) (q (w 0x326c2cc84dd0fbe 0x1f5440f887910ca 0x366418383031c5a 0x22dc3858e451916) (w 0x2ce45e14c8b86d2 0x291c4034c9b88d6 0x36647098b550b5e 0x36e453286e90e16))))) (q (q (q (q (w 0x2fda2d7c555116e 0x22c452385430816 0x1ba426b8885110e 0x2fde39386c3116e) (w 0x1ec2709c36d0f4d 0xc1c5fb8e2d86da 0x16bc0e28e131c42 0x2eba2d7c3691916)) (q (w 0x2d544054bf782ba 0xda42d788791c9a 0x102c0438da28b5f 0x334c4c786190af6) (w 0x1d5c3b3876f1162 0x171a645c7630ebe 0x119c5238da38a2a 0x22c453286e90aee))) (q (q (w 0xdda709c33b116e 0x1d7c55242938526 0x391645283090ece 0xc242aa8c8b0ea9) (w 0x20f2452c8a51c8a 0x322e40387a71526 0x384c6dc48a5914a 0x17c42058dd29c27)) (q (w 0x374e0778499092a 0x77c0328da51a19 0x19a448a8dd29c8b 0x20f418480f31c6a) (w 0x206c42b87690f4e 0x16a44528e130f9a 0x2f2c2a140f38086 0x2f2e0498bb6914b)))) (q (q (q (w 0xc1c18184b318ed 0x38d45238885110e 0x36e433086e90d86 0x31de26b88b70e4e) (w 0xffc41680931c89 0x334c5b0874708ce 0x115640d845514ca 0x3916686847f1b49)) (q (w 0x115660f84550f11 0x20f2727c8b711e5 0x384c40387a708aa 0xda41b682dd01e6) (w 0x25dc57040f38b5e 0x20b222ac46708fa 0x118c1d083bd0c66 0x3cc70987a708aa))) (q (q (w 0x3ce1b485af06da 0x19404984151c89 0x101437787a68c67 0x23c43ba86330f3e) (w 0x6cc0e781c506da 0x361a079c5af01e6 0x239404380811ba6 0x22dc39586ab0bf2)) (q (w 0x15ec4584d879526 0x221463b84b3154a 0x1ba4361840b148e 0x135c45b87270dde) (w 0x3940ef813098ef 0xdb46c387a69ba7 0x215c40d87cd05ba 0x361e41e80c3100e)))))))))) (q (q (q (q (q (w 0x1da2722c9771b71 0x38d40c5830903be 0x198419d89771182 0x35445b8db919a6) (w 0x1a0c6c3845508c2 0x3cc1b485af1c26 0x23061b6867888ab 0x36940c5835d0021)) (q (w 0x374c072803f08fe 0x37cc47887750206 0x232417a88c106da 0xdb43d384d70366) (w 0x3cc22a81cf038a 0x11fc2e340f38b5e 0x145405e8d0d04e2 0x1ba43778a4707fe))) (q (q (w 0x2ca471a4455916e 0xcf4234840b0ce6 0x29946698661067e 0x20b22e3c8b71b72) (w 0x393c1ff84051466 0x16bc07985a918ee 0x2a4472480ba9183 0x206c3e685c69653)) (q (w 0x16a463b880710ae 0x20f40ac8e448b8f 0x16a463b86830b8e 0x23042d7836901e6) (w 0x38fc2bb84548b8f 0xdb4478816d0f4e 0xda42e381c50366 0x3cc02b80510b5e)))) (q (q (q (w 0xdb40ae877488ab 0x171c0e281cf08aa 0x10c45d5445581e6 0x1e82460c451089e) (w 0x230433c877502b2 0x1a845f7824b049a 0xdc424884050816 0x38fc71086ef0e56)) (q (w 0xdb43d3879b0f4a 0x7140e7813308aa 0x3ce1b480f30b8e 0xafc063833f13d9) (w 0x21b46f48ac3064a 0x17342fd885b103e 0x18ca22ac80b028a 0xffc38645c783be))) (q (q (w 0x20c43a584551796 0x37d4549848b8916 0x1aac021880b1082 0x18ce39585f9116e) (w 0x23414384bb07d5 0x21b46f488310a06 0x23061d083c1077a 0x11f44f6cdd10f19)) (q (w 0x1eac31988c108c6 0x1a2c31e8a1706da 0x202c39585cd152e 0x3cc43283690b5e) (w 0x18646fa848a8c67 0x202c420836d0f56 0x22dc35581330086 0x122e432872b0bf2))))) (q (q (q (w 0x202c245815d13d9 0x122e1b480f30c66 0x16642c1839b0aad 0x11a46ee84dd19a6) (w 0x13e45418a2708a6 0x2046a684550e0a 0x2a4c4738145010e 0x21041b687ab1bea)) (q (w 0x202c42d881f0faa 0x17e445b870b0186 0x1c9c361872b0d42 0x11544d78a6488ab) (w 0x237a22ac6a90b52 0x3fa2abc161029e 0x104426e88c90612 0x178c002868f0c0e))) (q (w 0x1ec04680870102 0x155c3d58619033a 0x1cac6698a650bf2 0x4cc061881f0faa) (w 0xb7424586a908aa 0x3cc43283690b5e 0x79c0f31c9a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(18,62870636630567371377090700),(26,126457193234599),(28,95),(59,29922832695026112912244742),(113,567622228614437842636289078378078121730074),(120,1035943376841785487),(121,5030631862444457987395752072847454),(123,15503843470),(131,716156463526002742),(132,175930249535520),(165,1683603422718953213516427619811334),(166,1825580289944514897476308764278790),(182,981886983952629915),(183,3383607),(188,16980254908),(209,14698143891),(210,127008760782983),(211,1139531115805270173),(212,1657454969027035249),(218,86441664338046867269173273),(219,34156102417216046910119953),(230,702645114417979425),(233,9298086840441269624910),(242,80273610948643),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(251,911232676960712175905661231149),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(259,194621209362531),(263,13208413748962376736809),(267,6125540270295956658545212006924322),(271,100066833784966),(272,126455112851590),(275,7302553858654636807934968194465862),(276,16616688727486171559200521059907477510),(278,1878064273109434418),(288,70124486732194071539032209),(297,10994736881380184383498),(302,102266125508746),(303,128654404575370),(304,128655344099466),(311,130304208887976),(315,5111711970866114490478215791067284),(329,576493740471140384),(332,10671095865),(336,11289668611578937106450),(337,11289920813158069854226),(338,282270278373146871828672757766),(340,1040418382992457758),(344,837769598330101906),(345,1089973376620331187),(346,1089971177462849682),(347,1089973376486105234),(348,1089973376620322962),(354,14020966716625668972576),(356,133605830893749),(365,1139512972386902157),(372,1058470170803519626),(383,1396182408629731369),(392,1121521114201645228),(399,7505387856700126030729720984199195),(407,9335174031210683580598),(434,138551150198940),(435,16913465473),(450,1805998431794692162),(454,1468216364308684806),(455,1468229558448218118),(466,2028466290842674116885172300431366),(468,1486237360290619402),(469,1486246156383641610),(470,827043686533885362014318616646),(496,126456051793959),(502,1121528813870399654),(503,1040455772629549190),(504,486447588594638862),(505,8634058074443668545626),(510,255045873673483131460744527882),(516,927820695659610193),(528,1522266157712302098),(529,4206317070399232958482),(555,133055739748507),(577,563013731606028348),(578,12987052816778924777545),(579,316941969902744220258676195350),(580,57491443542417847953778846112267059206),(582,576504185160458262),(583,13651113095330943262770),(589,15772434602),(592,194620672491619),(593,194621209395299),(594,175930249535544),(596,15705358563),(597,16242229475),(598,16242262243),(604,113643749955257345566859335),(612,124807925784691),(623,1612398074985767010),(626,13282160193960348811304),(627,2028404386284037923462673126735878),(628,891425031574052344718489354278),(633,9187577560622870315190),(634,1117025214578606288),(642,8043694749126906568850),(648,1062978719843827884),(655,33853944816827836330737698),(656,307042076882518938999410982946),(657,1639378441600868396),(663,1058470170803519643),(666,16174653585),(686,109412029908191688335450154),(689,508966138500431886),(706,921139219441970303187357696050),(725,316950433453541336762848886863),(732,9335174030106943537182),(739,626470203065238493179354947723),(741,1058466322915647630),(742,28992077918),(753,14351864145614343323654),(754,4612194984015327526972),(755,14499438098204019736582),(756,14647012050793696149510),(757,14315123789751604543522),(758,2312442300355490579888528234397714),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,3449143),(763,3023169),(764,3514655),(765,3547451),(766,21270183513565901537836806884918157372),(767,3186959),(768,113260302041103),(769,3547409),(770,14462490561363849658374),(772,3449113),(773,85771571437601),(774,932325396946477086),(775,3383583),(779,136351656443961),(780,4722789838828884672534),(781,14499591230488700059682),(782,14647165183078376472610),(783,14794739135668052885538),(784,3187043),(785,12064621012759039246370),(786,16980541628),(787,1914089222441812010),(788,4722776353871411855374),(789,3186987),(790,307039356319764441765111152668),(794,134156727894235),(796,20335034462),(798,3547439),(799,3186995),(800,1338782651207984607975840436797446),(802,7600896314770914394139),(803,5866749245605387747352),(804,8855274911783164182555),(806,3547447),(807,3383611),(808,3947959049133714825242),(809,127008761307302),(810,4722636731285699297306),(812,120960977617103),(813,2515266397298923014271456770277404),(815,80273610948675),(821,3547457),(822,3318091),(823,247613397955916365074981273606),(824,127008761110663),(825,1824012830304174146),(826,80273610948709),(827,1837523629186285634),(828,711649014735487006),(831,3187019),(832,12212194965348715659298),(833,1035908187906162790),(835,3023183),(836,3481935),(837,3514703),(840,4206308054953573810194),(842,1089951383434608754),(844,1693488165703123065),(845,2842911),(846,3039579),(848,3514715),(849,32342344752912628957028366),(850,134156727894099),(852,1080944184179867760),(855,316949224343182218854402555936),(857,4169450602750603288608),(858,1058466323049701515),(860,702641815480746012),(863,316941061880101345989023178766),(865,3449191),(866,3481959),(873,2974017),(874,657601420891979800),(876,32342381650910976496230442),(883,1116972981198831736),(885,1040445877024710791),(887,4722911480553876996176),(888,1053922586415644778),(889,13577312604388663763017),(891,1085496717980573866),(892,3416435),(893,35063092006408789468790858),(894,986402131404865678),(895,3039585),(900,1090000867430719627),(902,193520556703775),(903,4722803375466290036753),(904,2064513),(905,68725987041312),(906,53332622630937),(908,25569525854),(909,11585118278274758623261),(912,62128917282895),(913,1657386792527863887),(914,4722929496601989464156),(915,28186771550),(916,28455207006),(917,28723642462),(918,98968060395688),(920,9298239962829606887517),(923,11806492700365767835677),(940,684627416971264024),(956,132505983910064),(971,1139547061341700304),(986,819735405792378934),(988,837749804301860922),(990,299613227610234528381664591906),(992,927821796849270862),(994,981864992377716826),(996,138554572284028),(997,576512433376919584),(999,563012083009699920),(1001,9298276025712023183453),(1003,37480832969646964994277410),(1005,23879015370781403396653070),(1007,21270183481376438201777797425342464032),(1009,1135006073687965820),(1088,1639378441399517228),(1089,12322934001327489499206),(1090,196819561537603),(1091,196819561537571),(1092,166029074620433),(1093,1630427866859126826),(1094,2629919),(1095,11843233051280771596310),(1096,7674777888648294695046),(1097,1117019159009239136),(1098,136351858475181),(1099,10551947470165694996502),(1100,708176663915671796788658708502),(1101,770202407363797126),(1102,113813010653326),(1103,986375739971518560),(1104,38689094467773164385648654),(1105,3449209),(1106,38689795660256485818630176),(1107,4722911482203211235360),(1108,3088753),(1109,837722313356206107),(1110,1094503917638443206),(1111,3383599),(1112,544999334170386526),(1113,4612194982365254606880),(1114,34155733486838172413583382),(1115,27717009502),(1116,3088695),(1117,576527280542302264),(1118,4722803383716721328160),(1119,576514084926259232),(1121,8855148803293056737310),(1122,2292172283754418269993867443273762),(1123,38689869460746878073749542),(1124,576527279736995896),(1125,12322934001327489499150),(1126,1058466873409683663),(1127,1117024664487215302),(1128,133605428519114),(1129,4722848419710847377458),(1130,563001634427650090),(1131,133605830647955),(1132,3547423),(1133,166033168457770),(1134,8744526876850935955470),(1135,8855419025868775497821),(1136,2482463),(1137,1080949679992578107),(1138,10551947470165694996494),(1139,10551974509357457203214),(1140,13893157006),(1141,98416425255046),(1142,166033436925966),(1143,11142887365098558701582),(1144,10604380193),(1145,15200662105624205197344),(1146,1094477525801844870),(1147,981898531575742554),(1148,282280554095039643588122443794),(1149,1396182408629731366),(1150,896342341883292443312474710090),(1151,623996742240588290207226445958),(1152,13577380165530571079721),(1153,1085493968060866694),(1154,3468177054636011896846),(1155,837771247731761298),(1156,1089970077414260850),(1157,1139543212648366288),(1158,1139543212648120490),(1159,1139547611231568050),(1160,3121505),(1161,16309248154),(1162,3514721),(1163,2892097),(1164,4612122917624391098400),(1165,10604257310),(1166,2744623),(1167,86745150360733360006496288),(1168,563009333223710776),(1169,707150362641645626),(1170,3383643),(1171,2892123),(1172,2842939),(1173,3416379),(1174,2580767),(1175,12483305530),(1176,134704335896755),(1177,14630789210),(1178,1134987379708313724),(1179,80273610948704),(1180,6862904954082770862138),(1181,127007553347786),(1182,139102919450778),(1183,1139547610761887925),(1184,837768498281513018),(1185,3481903),(1186,986402128183541899),(1187,8707800051580771631158),(1188,810742502202261534),(1189,11031603344631304355874),(1190,1414228693312036890),(1191,576517383460937742),(1192,29058449422),(1193,3416445),(1194,1747451636638875714),(1195,1139547611231699122),(1196,1094504467595583658),(1197,576493740202655758),(1198,3383631),(1199,2892111),(1200,3416411),(1201,9298280537558256320614),(1202,2744607),(1203,9298212923638247186507),(1204,139104395591825),(1205,2031745),(1206,121509995208902),(1207,990912328639307915),(1208,138548934582331),(1209,70375052902432),(1210,68725785231389),(1211,1035930179346415677),(1212,1089973374874959933),(1213,13208413754460270542886),(1214,8966135548799832473746),(1215,8633787858466026315806),(1216,8929278060856559296542),(1217,1053905541636317280),(1218,1035943376841785478),(1219,8080394566547161645196),(1220,3468159040237502382094),(1221,132505111175335),(1222,9150670557827942449320),(1223,4722789838828884639758),(1224,3481969),(1225,9298276039463032791218),(1226,136905372336297),(1227,138553096110173),(1228,129206173802669),(1229,3383659),(1230,1878064824006098994),(1231,11585118287070851473434),(1232,1094503917571063974),(1233,3449203),(1234,6494024117452704669832),(1235,29058482214),(1236,1094503917638443174),(1237,7637699726526800527495),(1238,120960977158291),(1240,1035947773277192231),(1241,3121515),(1242,139104597409853),(1243,981868288160776225),(1244,1080977169931051089),(1245,4722803382063359827990),(1246,2028404384168011861222355525255174),(1247,264949393987766173110248816646),(1248,6862832853051513225232),(1249,9298275992726473170974),(1250,1360145915297710094),(1251,1117021357562339383),(1252,576493740471091214),(1253,8633787863964255625246),(1254,11437499272096421175334),(1255,173181671800864),(1256,1396172513092231218),(1257,136351656902713),(1258,1116994970223206443),(1259,981886983817895994),(1260,1139543212648366256),(1261,37783396502000237560561704),(1262,12322906976431257542726),(1263,1612345298024710199),(1264,8486488675484553076870),(1265,129207784136843),(1266,1058466322848465038),(1267,716155363678830688),(1268,129207784038539),(1269,1441222257623359520),(1271,6774904225824438227951665614864398),(1272,1139543212648317098),(1273,132505044336838),(1274,139104060407925),(1275,792358097817877920942007975968),(1276,1139544862318485724),(1277,133605831172274),(1278,8966153560996902494342),(1279,13651108582383788974135),(1280,139102919475402),(1281,7505387898412236316570225952514151),(1282,139102986403957),(1283,990912328639144083),(1284,133605831172277),(1285,3481963),(1286,29058482190),(1287,139104060407989),(1288,11585073225236054728730),(1289,13355929156955451023419),(1290,3984978645767349035034),(1291,3416427),(1292,1139547611231781052),(1293,8486321992267675230262),(1294,139102985756733),(1295,69290938346567771454956415572857290778),(1296,76473745663680668939780263),(1297,990912328102027403),(1298,1058466873409249419),(1299,12765561280205473407007),(1300,1058466323049865370),(1301,14020088508102268911676),(1302,133605361270938),(1303,1657393389933256784),(1304,127007486197902),(1305,114363102093451),(1306,14698561690),(1307,115462613680263),(1308,12987016787981905813536),(1309,120410550648986),(1310,1914089222441615402),(1311,138555110105277),(1312,16616688737389691836617105506075492358),(1313,8539496120686536751460354921783334),(1314,139104060407869),(1315,1657391190910009447),(1316,4722803383716721164320),(1317,12987016787982039646225),(1318,8892141388778314014750),(1319,133605428519066),(1320,129207382007962),(1321,139103993290906),(1322,1058466322915647686),(1323,819734300642762767),(1324,995392284404072584),(1325,10589007612394208985120),(1326,563003286043951133),(1327,175929980878873),(1328,1966209),(1329,563016481593081912),(1330,576514084926357536),(1331,4722789871818260496410),(1332,4722848418613416312911),(1333,563003285842837578),(1334,139104597278893),(1335,8458542304514273450104985848602655),(1336,13356005721448725102666),(1337,62871485144761566481203340),(1338,1121528813870252208),(1339,5801348568476083368658189708673056),(1340,132506722214096),(1341,127007687565462),(1342,12765709902292852490266),(1343,12802616901239355179040),(1344,38689205310399632243949594),(1346,139103993348315),(1347,139103993348303),(1348,133604756594739),(1349,38689205256349839109177376),(1350,1085494518957400233),(1351,12987052816778052313120),(1352,126455716831366),(1353,38689094625413994817773590),(1354,15348267583411273302048),(1355,27918336094),(1356,4722929486155688968221),(1357,133597307232307),(1358,55616491349509745386070151),(1359,15200693646216236204092),(1360,23287824478),(1361,13208413754460270772294),(1362,174245177351909006016041879820547788390432),(1363,4722789854223926706202),(1364,4722789853673566847002),(1365,4722789852024635015190),(1366,53332622934041),(1367,114363102478471),(1368,115462614106247),(1369,1139543212648267957),(1370,1950088878576943126),(1371,1121523315976364201),(1372,1121529913046130869),(1373,127558852821203),(1374,1040455772629557383),(1375,1139547611231781084),(1376,129758143275051),(1377,11585037213481465954335),(1378,139104060317884),(1379,1121529911972389045),(1380,14020088512500852293692),(1381,136353536327863),(1382,129207382008018),(1383,70375052869664),(1384,1135043461848514770),(1385,1117025214578606287),(1386,21269615559050743809829540848082346001),(1387,103915862712458),(1388,1121528814205984976),(1389,10551893412126692425745),(1390,1441214006856777753),(1391,1657391190910009385),(1392,436900847075950624),(1393,1121528814205984944),(1394,68626344792006845190309010120823250970),(1395,1139543210836074669),(1396,1121528813870358736),(1397,139102986526908),(1398,9335137995815588069520),(1399,127007687098503),(1400,576514084724531229),(1401,4169401060405050540064),(1402,940873120095320660024565923891),(1403,1139544860908806301),(1404,1666466560019808338),(1405,33853944816845430396043308),(1406,2535581007851665260734022372622370),(1407,4722875446807511892000),(1408,10588994098295986184221),(1409,9335137983717805637662),(1410,1139547061408858332),(1411,66497856865312223794495628),(1412,14094033031),(1413,129758144512221),(1414,901329760961728956335557001259),(1415,436900847075942429),(1416,15827882929327721644112),(1417,931039717589282765553613455432),(1418,139104060145821),(1419,1666456664415027250),(1420,563003286044246048),(1421,1441218407722090521),(1422,1666456664482406450),(1423,1801502528748806162),(1424,9298276039463637147858),(1425,720663361889706126),(1426,1094504467595583690),(1427,1044962120432017577),(1428,69520909225556702613569670),(1429,990912328638914717),(1430,111838108835827811588194388),(1431,132506923581659),(1432,115462009725063),(1433,7674759853358191853704),(1434,127007687368839),(1435,297137347494716228791800496162),(1436,14056995498251604688928),(1437,316950433269001833483577294880),(1438,11843386209406458495008),(1439,103916332474506),(1440,1094503916765421707),(1441,1139540462862295195),(1442,128656484958379),(1443,1139544862318485692),(1444,1094504467595583709),(1445,100948885029553636389298190),(1446,1139544311555645621),(1447,63475173277808086433841299),(1448,127558852821063),(1449,1441220608355950633),(1450,68725785452576),(1451,517282369375258677201055587897399556145186),(1452,1139547061408899292),(1453,129207784677578),(1454,5050916748228279694519476251222048),(1455,8966135553747634798738),(1456,4722875442960160907296),(1457,13651113095329265180691),(1458,10215804678950112822160356924273177021203743819307332139276236253135757384),(1459,309517654397566396361548759069),(1460,1044962122311057576),(1461,139104597450972),(1462,995365892903387168),(1463,136905574121529),(1464,132506923630737),(1465,132506923581647),(1466,777501306705948901442203385887),(1467,1139539913106604205),(1468,11806492736649853075488),(1469,1094495670428213395),(1470,1441220608355901472),(1471,828762947891413043),(1472,1139547610493149365),(1473,1139547609687875765),(1474,139103993290939),(1475,4722888963654916227154),(1476,1612416766616059942),(1477,1139540462862180509),(1478,1139539913106366621),(1479,97318256050320),(1480,4612122919274463846432),(1481,1094498968963309715),(1482,111230510556028852398596199),(1483,12281397278),(1484,15906595026),(1485,139104933011675),(1486,132506990739659),(1487,1121529911972421813),(1488,1139544862318100653),(1489,1139547611231822044),(1490,76473745663680668939780273),(1491,127558852821199),(1492,576514084724539421),(1494,921139219441970303187357958226),(1495,120410080518298),(1496,936862535503929483),(1497,1058470171206344843),(1498,28723388447),(1499,1058460275534053515),(1500,1094495119531794579),(1501,129206508986510),(1502,132506722107595),(1503,136905372786895),(1504,129206576603334),(1505,14020088509750865256508),(1506,7490215850328657715346),(1507,8043618171433854951451),(1508,133605830336563),(1509,1058460275534078091),(1510,120410483581070),(1511,66499000698578620929720463),(1512,1139547610761617589),(1513,1044962120432017543),(1514,1044962121035997319),(1515,1044962120431968425),(1516,127007485812883),(1517,100067437764751),(1518,61479310120983581664529046252072534082),(1519,1121530463137489065),(1520,4169432588352093806624),(1521,38689795660256485818236945),(1522,5903674262249538740366),(1523,1562782060006162458),(1524,1139547610493157557),(1525,139104597410001),(1526,2974031),(1527,4722789854223926640666),(1528,1121531013564825808),(1529,1139547611097432272),(1530,136355549880497),(1531,120410080518283),(1532,104575551798932480008347677),(1533,9150679567226556440774),(1534,2150183023526277184971203076702218),(1535,57128644878783260614418486),(1536,563003285842649120),(1537,6715331001493094449206),(1538,68725987065885),(1539,1896078671618916402),(1540,10551960991959693385750),(1541,819742553489719320),(1542,1094503917571096746),(1543,12765628834750780792858),(1544,13892698247),(1545,4612194984014522048544),(1546,1085481323206942859),(1547,123615100291544634567647238),(1548,623976791237723316601894690870),(1549,562982391833165850),(1550,122407096840658888262115334),(1551,53332421337117),(1552,11806492700365566509081),(1553,819754099772031030),(1554,576512433309614109),(1555,127007687565335),(1556,1139544860908757171),(1557,8892393620048891740359),(1558,120960977551507),(1559,316941969976585272188058812448),(1560,129207784530090),(1561,8892393620597372297385),(1562,9298276039463032750258),(1563,8117414157133615882380),(1564,70427603630808318149271692),(1565,139102986313901),(1566,7637771781922016583734),(1567,601707171482019217629267410998),(1568,1121529913046163637),(1569,1085497266528559277),(1570,10551947455322220896270),(1571,16710893592),(1572,12214599737),(1573,1139544860908757149),(1574,129207784579274),(1575,139104597410011),(1576,981872140075745370),(1577,1040455772025569414),(1578,16108036281),(1579,114363102011527),(1580,1630362445917470779),(1581,9298140884736309698590),(1582,139102919475354),(1583,9150666051479267623085),(1584,28521611278),(1585,1441222253462396945),(1586,73448811289628777125167251),(1587,121509927673995),(1588,129665079103057033033113629),(1589,133605830836371),(1590,1058472916629209118),(1591,8855364996965891448886),(1592,15772295338),(1593,927841589400092687),(1594,837756402579759239),(1596,8855256877040266960950),(1597,13208386729564038815782),(1598,1058466322848104590),(1599,9298086833846011830353),(1600,9150666051479267508390),(1601,9298276032309361516649),(1602,1035890043547951183),(1603,1121523863249158325),(1604,824245603361079320),(1605,4665494006917892983032106361028630),(1606,9150639029324163661929),(1607,1116991675178483832),(1608,13355924648408021327914),(1609,132506722107533),(1610,9335169527061702738093),(1611,124806650757288),(1612,98967590600871),(1613,316950433269001833483510186016),(1614,9150404784419448447030),(1615,1012654900665982928595003260938),(1616,990912328102273181),(1617,9335169527061367193780),(1618,1139547061408465076),(1619,120410617364555),(1620,4612231017210527318076),(1621,4929066279031579845472555744329754),(1622,175929981067296),(1623,133605361016971),(1624,238051180077070),(1625,87421308977176),(1626,810742502202212376),(1627,1053941280395296874),(1628,98967590625448),(1629,927840490828922958),(1630,1035941176207327271),(1631,981870484633411611),(1632,708167594684214036332414230542),(1633,9187564043226314096808),(1634,1139547611231748280),(1635,8486484121854260568154),(1636,981897975645864011),(1637,1053944579600334891),(1638,1116994968343756832),(1639,8043483057952845250653),(1640,98967590600800),(1641,544988887534665760),(1642,711654509138894875),(1643,8486186851288941322263),(1644,126034464712438064106168349),(1645,3357573156885045174286),(1646,12987052816779059101776),(1647,1035926881885814886),(1648,3468348217263261040654),(1649,1630433370859986986),(1650,3948013091777675517969),(1651,70375052754982),(1652,576517383460937770),(1653,1117019163639873575),(1654,1085494517682217105),(1655,233104854622302),(1656,50180385245267462592221979176201240582),(1657,911233885886549804933614207020),(1658,20268277798),(1659,11806492700915456532505),(1660,16443154561),(1661,113256140365839),(1662,355805263430934550),(1663,6936696433977169445009),(1664,4722789852023024173073),(1665,11142887389289425362958),(1666,11807051242930184871992),(1667,131953811923116),(1668,16644964481),(1669,837769598330101899),(1670,72543223797119520225738892),(1671,66526762164256),(1672,232760536037143348928926007322),(1673,8744693534779314937998),(1674,6936696433977169379421),(1675,1089990966390153351),(1676,1950111968992362521),(1677,122408351372412926619615298),(1678,309521584144439989844023246866),(1679,11143175551487534530598),(1680,123315045737123898500644930),(1681,15772434475),(1682,7708226811946787259666526789664825),(1683,106390084321065885076029457),(1684,1058466873409659027),(1685,1058466322915647623),(1686,986402681496150155),(1687,117570471193471488694116358),(1688,1121530463808970936),(1689,4612194984015730294826),(1690,139103993192618),(1691,132506923425962),(1692,132506923524266),(1693,117570471175457090184601610),(1694,9335137998015349203089),(1695,1139547611231649980),(1696,38689205319406831364472861),(1697,1121528814205984849),(1698,767614100285683726121861111835),(1699,16616688732437931716369072554770653190),(1700,262474119626695491017844785186),(1701,4125806661722910743014263376384913609589063714),(1702,14942159955973921456143),(1703,166030215585830),(1704,1139543212648169648),(1705,19260588046),(1706,1053911039865626720),(1707,8670987648569691422859),(1708,6125542746176477951163530834231306),(1709,129206173704365),(1710,1414189110893436978),(1711,72845455256526777952116878),(1712,139104060121269),(1713,1139544861981777981),(1714,2515318405289453939229558491676706),(1715,1139547611231387805),(1716,12322848423588720623633),(1717,936862535235256395),(1718,8276139231400080858972935762116627),(1719,487304290122605574901487157182466651111458),(1720,10551947481162623221791),(1721,1116992773615460380),(1722,936862535503691847),(1723,1441222253194059808),(1724,66497856824778177679360139),(1725,76169189527148974882373664),(1726,117269494108169190139822114),(1727,1121528813870096557),(1728,122407096840658888262115343),(1729,1121528812259319953),(1730,1139514622124294240),(1732,1085466478256726161),(1733,4722722300228375150609),(1734,9298140877039728304144),(1735,1135039057962598461),(1736,13466420430076284846086),(1737,337599989247519875276934325816577061290015),(1738,6604510890821396422682),(1739,8043708243427744768027),(1740,206716776947813),(1741,2454419175439808037677538545704994),(1742,1360120626530181134),(1743,235304078770208),(1744,614073271440088721703009779742),(1745,1139544860908814445),(1746,76472675437228434505547921),(1747,2535548817784198423396314847182882),(1748,981886983952621703),(1749,9297978721614216740896),(1750,8117288054694580748433),(1751,39216688545572549826014866463673000076),(1752,55617266144289887205113992),(1753,76472675473257231524511897),(1754,8080601732130087682126),(1755,1117021362931564587),(1756,62128715694112),(1757,38689869402176441069002778),(1758,1612413468081176614),(1759,8486484144393913065499),(1760,8855491110951476633678),(1761,7711459685072970612876),(1762,1117005969499996217),(1763,9150404814659709632569),(1764,1139514620849135674),(1765,1139540462795194525),(1766,1080962878159519856),(1767,927827291655487521),(1768,53332622663709),(1769,55616380669045303061651592),(1770,9150670525388523765776),(1771,9298212975316300472413),(1772,122407096840672632358789126),(1773,936862535504150543),(1774,247613397955916365075853754383),(1775,1139547611097522384),(1776,128105185681579),(1777,13208386729564038815799),(1778,111829881506892948152139803),(1779,74962256293718160368271494),(1780,1080992565912535083),(1781,708177872841491411418101317646),(1782,927843788423381007),(1783,15200680128819680215100),(1784,1080947480969617441),(1785,86871619936289),(1787,981897978128842767),(1788,9298240005716868702286),(1789,7707939643711617773674649356976188),(1790,465519862336850895076083253388),(1791,8670987648569691291786),(1792,76473745663672969002844328),(1793,9335137998015013798060),(1794,8154226577188200743051),(1795,9298140900131283918875),(1796,1085494517749637296),(1797,76170370064709454267670543),(1798,124806851911818),(1799,127007486197841),(1800,8117553796212875042955),(1802,1117024664487215311),(1803,1135035761441079339),(1804,4722789842127486705675),(1805,1058470170803527819),(1806,1049409090042445880),(1807,5801308950768048777618012655312918),(1808,4722911480553876996152),(1809,136353536204871),(1810,38690238436166247341867100),(1811,1040455771018895529),(1812,8670987639219748421766),(1813,940906973449409311594649436220),(1814,138550747037726),(1815,133605360918667),(1816,435805674616520401644369838214),(1817,128103306305670),(1818,175929444204576),(1819,1837511533753065478),(1820,11584825526706189361181),(1821,708167595791306964464969400352),(1822,3948013102774603743263),(1824,104576031414278396255363101),(1825,12987016787982039638033),(1827,1058470167045030022),(1828,126455045496966),(1829,837753100084658209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fe07686191911 0x1dd222ac1df030d 0x1e7a245c1cf038a 0x11f42304557838a) (w 0x16be0e287a68b07 0x55c319c1c50cf1 0xcfc3de48c18916 0xc2458d8c211192)) (q (w 0xde23dec8b70cc2 0x198420689731b36 0x31c2f149af916e 0x2a0e5aa887e93db) (w 0x2c6e45b86ab1495 0x3bc18283fd19e1 0x21c41a85c70ee2 0x1ebc44c88e5011a))) (q (q (w 0x10c42f88230fba 0x2114407833d067e 0x17e458d874f06da 0x36e42e6863d0e56) (w 0x38d44078dd10f22 0x171e43b88b70cc2 0x220c28184bb19cd 0xf0441a88711b6e)) (q (w 0x11f423183a1077a 0x1a2c50b87910b8e 0x21dc3958a971ba2 0x203c4348a83101e) (w 0x33ca25dc0f306d2 0x7e414084db13aa 0x2046a683fd0dc6 0x1f741b687af11ca)))) (q (q (q (w 0x2d54061885f1046 0x1cac2fc88b70dd2 0xcf419f85cd0c7a 0x26b22e3c80f1b72) (w 0x21fc2e3884508fa 0x203c6e88b550f22 0x21dc1b484bb0dce 0x231225dc0f310d2)) (q (w 0xddc2a1833f067a 0x1ac433585c79322 0x17ca3b8c4990d6e 0x171c30a48c5867e) (w 0x1dc22e3c60f0cc2 0x208c3ee8a3307fe 0x35c23b8c80f10be 0x1dc441a84050b8e))) (q (q (w 0x203c42f88230fba 0x1e440a887af108a 0x2114532846908da 0x21dc25d836910d2) (w 0x273c5ba45c781e6 0x1ebc40787910682 0xd046dc88768ee3 0x203c2e3815d0f22)) (q (w 0x171e25d80f306d2 0x11a42058ddd11c9 0x1cac53288bf0bf2 0x30c42f88230fba) (w 0x211443b836d0f5e 0x3cc2e386e7101e 0x119c57049ad86d2 0x1dc44c288cd139f))))) (q (q (q (q (w 0x5840ac87910682 0x3741b4880f135a 0x3cc2e386e701ae 0xdb43d744bb8976) (w 0x12ee07984bb038a 0x1f7a2e3c0611761 0x298c2cc830709ba 0x1dc639388a30af2)) (q (w 0x1f5c134844917dd 0xc1c24f8c590a06 0x375c3f0886b0606 0x204470b887d159e) (w 0x29943898a97142e 0x1d740a287548fbf 0x4640888a5f01fe 0x2d6207fc8b70cc2))) (q (q (w 0x1f7c4d6ca6508ce 0x322a4eac4bb0a76 0x275208cc0ed0232 0x10b44c249d586d2) (w 0xffc5d980ff1507 0x2754255800d19a6 0x1ef43aa40ff86d2 0x2c6e3cd87950f3a)) (q (w 0x2c6c5498a5f0eb9 0x198407681110232 0x4665328469116e 0x20943a88469135d) (w 0x334c43088110fc2 0x1eda4d7c71314ca 0x2c6e0f481eb1552 0x2dd64398ac30f61)))) (q (q (q (w 0xbca5d5c7971021 0x19403a89931652 0x1e4c4d78deb0522 0x1cac2fc84a916ea) (w 0x11b438985cd0bf6 0x1e5c66983ff14ca 0x334c08c83ff1756 0xdb408cc4bb0e26)) (q (w 0x13d207fc36901fe 0x20441ff89938a4a 0x2ca625d871319a6 0x1ec45e58d71106d) (w 0xffc39585f9135e 0x2ca45bac36d19a6 0x2eae389836901fe 0xffc4fc86991215))) (q (q (w 0x299466988a308ce 0x3fc25d8bab0e4e 0x1a661568c6a81ff 0x1e5c49a842915a1) (w 0x12ec24c871307fe 0x1aac4ea84a901fe 0x9b464a49d5916e 0x6225d5ce0313e2)) (q (w 0xba44d781df0796 0x20943de877301ca 0x24d443588110fc2 0x1c4c2338469132e) (w 0x326a3dec4ab14ca 0x1ef24d7c5790686 0xda407f84ab1756 0x30d23dec4bb13aa)))))) (q (q (q (q (q (w 0x7c40ff81f313e2 0x149c5694bb183ea 0x10a408a8ad3930a 0x12ec4ea87bd1762) (w 0x26bc49a40ff81fe 0x1e5a3dec7b90d2a 0x19844fb49af8826 0x1e5c42349d5916e)) (q (w 0x200445f83ff16aa 0xda407f89f78976 0x8cc11e82f281ff 0x8ce29289d9131a) (w 0x380a11ec2f31522 0x1a524c6c9f104da 0x1a0c0f2865f0ee2 0x15e459d49d98cea))) (q (q (w 0x31ae1db80fe9523 0x31ac21389d91269 0x2994233846108c6 0x101c39d49d981fe) (w 0x1dbc501876a98d7 0x262c1104c778ed2 0xadc1668c289913 0x44464482f301be)) (q (w 0x275417a830918ee 0x22fc23383ff08c2 0x1c9c4d180ff14ca 0x12ac5d58a97142e) (w 0x293c1b484bb13b2 0x211a07fcb6d01fe 0x205441e88430ee2 0x22dc38587df1b32)))) (q (q (q (w 0x12ec29d83691636 0x1f123b8c0ff0266 0x11d465447bd8f7a 0x1ae434a8935069e) (w 0x1f7e0af816702d2 0x93470b8a990f15 0x27666bd897117de 0x24d2527c13302ba)) (q (w 0x276258dc7b916aa 0x4cc5278b1b02b2 0x1dc607f87710fbe 0x1dc425589e301fd) (w 0x276664482f28fbf 0x22fc1ff8acf05ea 0x1ef425d80d701b6 0x1ef607f83690fbe))) (q (q (w 0x5646bd897112e5 0x1ef425589e31636 0x26b407f877106d2 0x4640b947718976) (w 0x3fc1b489f706da 0x1dc407f88d70ee2 0x2db422e41198952 0x10944fd81f300be)) (q (w 0x1dc4254811911ae 0x1c4c5ba411981fe 0x143c29289f71652 0xda45d8805f00ba) (w 0x3fc3b881190976 0x35c06e8ad28f7b 0x46425d80ff0f7a 0x174293850e8f7b))))) (q (q (q (q (w 0x12ec07f8bb100be 0x356a3efc7710232 0x8d464b8c3b08b2 0x23fc2c5823d0466) (w 0x35c06e88d70ae6 0x3fc25d87df01b6 0x3fe3de87710232 0x4660eb81d50e5d)) (q (w 0x8ce3d48c0f0f3d 0x1e6c4e183430905 0x7143d087ad0f62 0x1e7c20b84f4847b) (w 0x93428a85030746 0x26043d4879b18b2 0x71454b8a170f42 0x16bc1b4823d1756))) (q (q (w 0x3fc25d836d11e2 0x56c460423d8956 0x30544c244598916 0x29f422783a10836) (w 0x105c5e5472f88d6 0x93428d8d588ee3 0xe2c6de85088f7b 0x11341d283a1042a)) (q (w 0x26143cf841b090a 0x14543de87a90ee2 0x16dc0a385810afe 0x1ec41a1872f0906) (w 0x22dc38b86ab18b6 0x173431e87270d86 0x1e840218a9712c2 0xe963ca879d0f4a)))) (q (q (q (w 0x12e2397c4170f2d 0x12442df83e50aee 0x29a4281851508ce 0x1e7c20d83a31426) (w 0x1ea4126872f130a 0x2a5c50b88b70e16 0x12e63d087290d12 0xe94397c4190f2d)) (q (w 0x18cc08881c50f36 0x16bc4788df30976 0x31923b8c0ff06da 0xda43b882ad0206) (w 0x3fc1b68df30916 0x243425c4771847a 0x4440e2879b074a 0x12ec319850500ba))) (q (q (w 0x11642d788f11be6 0x15dc2b943a581fe 0x4c222cc2f50b3a 0x37422c82f31c92) (w 0xe9406d80d701a2 0xdb46f988b70e16 0x3fc0d9823d0ee2 0x8f60e786b881a3)) (q (w 0x18cc1d2c3b7175d 0x3fc068836d0916 0x2eac50187a888b3 0x117a25cc7ad08fa) (w 0x109c2338985075e 0x12e43d883431952 0x1c9c54b89a3142e 0xda40e287ad0f36))))))) (q (q (q (q (q (q (w 0x12ec25584590206 0xdb42d7848b1be6 0x2b4222cc0ff01a2 0x119423e83c10952) (w 0x12e6245842508c2 0x10ac1568103169d 0x37cc22c84b90c66 0x3fc068836d0916)) (q (w 0x5740ac86328207 0x3441b6848b0206 0x105c1fd40d181fe 0x40e20b8d2c81ff) (w 0x1166495834314dd 0x295225cc2911ab9 0x12aa282c3bb1476 0xeec4f282e9072a))) (q (q (w 0x356c12e4771800e 0x10b451b47bd8a1e 0x2468b47df8012 0x134462a82f29183) (w 0x117247fc6530ada 0xf4c27a490d876e 0x26b608a89e09303 0x281a4f0c09b176d)) (q (w 0x283438049f7884e 0x295421a88cc8e03 0x281e1e3893a9407 0x23ea506c21311f5) (w 0x26c0d84a4f852a 0x2b4e6cb832494fb 0x1f9258dc1f51c8d 0x2ca63f9877b133e)))) (q (q (q (w 0x13ac266822f1329 0x91427349959986 0x173c43c4b4f8496 0x303c4234b6d8bae) (w 0x20fa5bac873106e 0xe46d04bb19c56 0x20fc6b8882e976f 0x173c2e888769797)) (q (w 0x1e7c53487a8982b 0x5142274c298f42 0x2344a74c658072 0x1ea43f9886318ef) (w 0x155c4144c8b8072 0x33ce0e2884c8aaf 0x345e41481d70e7d 0x1d22696c1d70e81))) (q (q (w 0x31c47c4d5983ae 0x35ee0e287a091f3 0x34426c3ccf30f51 0xd1c6884d97849a) (w 0x366e1d180390276 0x1404607831d1455 0x22dc50586a10e2e 0x145c2e88cef0e56)) (q (w 0x7543b5431d8072 0x2ec61a18bb099df 0x2ec42028b110e39 0x300238ec0391082) (w 0x2c4641b88270aae 0x12525d8c03914c9 0x2a845fc4da192be 0xe46ca8caa9543))))) (q (q (q (q (w 0x36561268d9a9957 0xe467b80f5111d 0x25364a68a1e911f 0x11325aac03916a9) (w 0x9346ae85031536 0x266c492864f0746 0x35644264a9b8072 0x1d940e8874299ef)) (q (w 0x35a43a841198232 0x74601c883718fe 0x32aa6acc69b181d 0x18e41434d69828a) (w 0x1a4231cc0390426 0x35ec41c4691890a 0x36f61e98b489b37 0x1984331864f1299))) (q (q (w 0x101c48f8ada929b 0xf343bc491f8072 0x51c2bf86909bbb 0x30a46558483122a) (w 0xe43d285550e56 0x5145f38c648d23 0x37d624e8ad097cf 0x37724c0c3cd1301)) (q (w 0x37ea709c3c71ab6 0xd0c6554e2b8686 0xc761d1831c9c7f 0x164a2fec0390bf9) (w 0x2f242da45938576 0xe44a64bc98646 0x19b41c483ac929b 0x16045a481f9107a)))) (q (q (q (w 0x16d420185150a3a 0x1a2c5a98b570b6e 0x2a5c395866b12a6 0x205427c84670b9a) (w 0xd0c41387c31076 0x21144208c150072 0x28ac54d8716875b 0x19b64958a6e8b03)) (q (w 0x3d445a4a6f8c22 0x272c3d548b5837e 0x2d265b6887e9397 0x2c441b68dc51191) (w 0xe441a854b09aa 0x2c4438c8e2a9623 0xf4c1e684671052 0x1c6601c8dbd0e22))) (q (q (w 0x21c43f982fd1a09 0x42c0d8807511da 0x1a42588c36d03b2 0x2c443d787a30686) (w 0x19ac31e8133028a 0xe438885cd1c7e 0x11046de848108ce 0x71454a46918e32)) (q (w 0x1c6642987af08b2 0x1fac588c2fd1191 0x13545708d7b06da 0xe442284670a96) (w 0x20e41a1871d16a7 0xf342338691104e 0x1a466de871107a6 0x1d8471581d51671)))))) (q (q (q (q (q (w 0x2ce601c87111052 0x21325abcd55109d 0x37c22c0c84f0b02 0x2db66008a9b1bde) (w 0x1dac20281d51231 0xd0c2c08b6d10da 0x160438e88388b03 0x1a4421f8ae91672)) (q (w 0x1c441e684671b7a 0x254c27a8e2a8b03 0x1a4601c8711152e 0xc76427831d1099) (w 0xe443685ab10c5 0x17f218ec31d14d2 0xc7443b88710686 0x7ca18ec71109ea))) (q (q (w 0x6c42b88091012a 0x2f242da81330aee 0x254c0d98d7b1a5a 0xd0c54b8a651256) (w 0x10a4348831d1072 0x12a4568841b086e 0x2c6a18ec0390e22 0x3c404880950852)) (q (w 0x29940998d170362 0x20a438884671956 0x76408580390686 0x155c22c8a9481e3) (w 0x119c41480f10f3e 0x3882078c0390e22 0xe4425884f0532 0x1a4612e850e8533)))) (q (q (q (w 0x1d2c57d809104c6 0x15fc2db84850362 0x254c48a813303ae 0x32ac5328483103e) (w 0xc5c3908a970e56 0x1c4414c803909f2 0x1c8442942998686 0x13d414c857f90ee)) (q (w 0x110423381d90216 0x1c766b487a28533 0x1c7238cc0390e31 0x11643d5471d8686) (w 0x1c4c2d785ab152e 0x1c4438c84f50e3a 0x119c07882990072 0x11041e383d3079a))) (q (q (w 0x3c427a83ac81e3 0xf342408467063a 0x12e2078c58107a6 0x15dc35b85710bf6) (w 0xd0c0ea8b3b092a 0x20a43b0882f0533 0x357218ec0390e22 0x106c148844d1252)) (q (w 0x16d42bb856f0ae2 0xd0c1d18a9b0e2e 0x29a21d6c039109a 0x120c3b585770d4a) (w 0xeb41a18039155a 0x12a418e87110952 0x119c078843f0b02 0x20e414c883e863b))))) (q (q (q (q (w 0x1c44233831d0ec6 0x160425480f1087e 0x33a43f642998072 0xe4287836d0486) (w 0x1d6a18ec7111096 0x143c1b6824319d2 0x1c4c0ea80390ed2 0xa64388831d087e)) (q (w 0xf4c1e3858101e2 0x20e40ea8b908533 0x10fc23382990ec6 0x42214cc03901e2) (w 0xd0c0a281bd129a 0x119c41c87a30eca 0x299218ec43f0e22 0xa6418e83ad9be6))) (q (q (w 0x119c38880f1087e 0x101442040f18072 0x6fc3d54299904e 0xe453287210eda) (w 0x11661d18a70863b 0x12e641c8d710f45 0x152c3fd84d51621 0x160601c887f06da)) (q (w 0xe40e28a7f144d 0x160439088788b57 0x21cc1d185ab0f62 0x211c42a8711106e) (w 0x1c8427a88788b03 0x20dc23385811b7a 0x3c41e98855079a 0x10fc55687728b03)))) (q (q (q (w 0x3c442a858108ce 0x2fe43c540f18072 0x2a5c4b0803914d2 0xe445b45818072) (w 0xe453288388b57 0x1a96677884c8b6b 0x344238cce410f09 0x3324126813b0682)) (q (w 0x1c7601c884d0f0a 0x122c3c281b90f45 0xe455087848917 0x25360e787829253) (w 0x213c2ef840915fd 0x2a5656284f494ff 0x162c2cc8dd50e59 0x13142b785750aee))) (q (q (w 0x1e5c2a584d509da 0x106c21e83cd0ef2 0x124c6e78581080e 0x22dc53289150e16) (w 0x1c741e9896b0e56 0x3c4220810b08ce 0x25ac532848b0072 0x160601c84670e3a)) (q (w 0x2d4a38ecdbd1301 0x160441c87830682 0xf344b583d30e3a 0x26064cd8c588b03) (w 0x1606078847f0b01 0x258442687191051 0x1c6601c8467152e 0x373c39081cf0f19)))))))) (q (q (q (q (q (q (q (w 0x1e2a550c03914ca 0x2a8438c4aad983e 0x1c662c08d0908ce 0x106c4588a89154d) (w 0x24a4425813b0682 0x34244298785109e 0x1c646de8aa10072 0x16062c08d0908ce)) (q (w 0x160441c8b0f0f05 0x3c423f803908ce 0x332409d8d968b03 0x1c6601c884d0f0a) (w 0xb2c1b082710ef1 0xc5c56c84a912ae 0xf3407885870c4a 0x2b4a3bcc58107a6))) (q (q (w 0x1adc35585fb1536 0x10146f84929849a 0x178424a84931b9e 0x24a45564a898072) (w 0x1c6421f87791512 0x16042c386250676 0x2b9238cc46701e2 0xcec4e747798276)) (q (w 0x72407885870c4a 0x20e421f87630f06 0x11fc01c85810e32 0x31a432b471981e2) (w 0x90c16583250ae6 0x13c4287899919a2 0x4ec19d85871216 0x29841bb49298072)))) (q (q (q (w 0x71c57286611252 0x161c3b287850276 0x24a601c833b087e 0x1740d881b315c1) (w 0x16e4146825d0122 0x15cc20d843717ce 0x266464b82430596 0x354427885090a1e)) (q (w 0xcec2c383171216 0xe43bc49cf8072 0x1d4c0ea8ae08ef3 0x273c54486ab0ef2) (w 0xcec21f85871252 0xcec57047798072 0x1d8c3c181c91253 0xf1c3bc8839087e))) (q (q (w 0x161c31283cd07a6 0x160423380f10e32 0x3c6078847f0072 0x2a5a2c0c03912e5) (w 0xe43e5471999b2 0x285c2bb88fc8f97 0xe8c54b8e2514d2 0x30545a448fd8072)) (q (w 0x273e2ea884692e7 0x1df43cd8b011c75 0x1ce2544c8011022 0x110254dc7470426) (w 0x101c56a4aad95d2 0x11403c814a95a7 0x24941f3844d181e 0x101c24b86ab12ba))))) (q (q (q (q (w 0x2b4a03cc0390746 0x1c4c408414b8072 0x1cca56ac80315a7 0x1ea43ce879500f2) (w 0x6746ac874880f3 0x250248fc039123e 0x2b52572c2890516 0x343c3f64afb81e2)) (q (w 0x299457fc03910a6 0xe452d4b018072 0x2c063888b0094b7 0x2bee57d836908ce) (w 0x2ab621f83cd1559 0x273c2da4afb95f6 0x29e22dac46715f6 0x1f9417e83cd1c3a))) (q (q (w 0x200c0e2879b06da 0x2bee01c8711101e 0x8442b985930549 0x50c55582eb0522) (w 0x303c1b587a3032a 0x29a44b085f50836 0x1fb430b8a970e4e 0x119c40b8829109a)) (q (w 0xe457d87110aaa 0x164e1b58556832b 0x12140668d1d1175 0x29a44b086ab181e) (w 0x1e6417e8a97116e 0x1ec43d487af0f4a 0xdac242c039038a 0x1c442aa8467032a)))) (q (q (q (w 0x16d40788afb0b26 0x3c42da8afb06d2 0x20e41b58d7a832b 0x16d455681951002) (w 0x29a4404419581e2 0x29a442645b58ffe 0x2c465348cf295f7 0x30a259cc3691601)) (q (w 0x2ce41b585571622 0xd9c568841b0b6a 0x65425480f108ce 0x2c6601c8b189623) (w 0x10fc7254b399006 0x20442338b391677 0x2ce658880f11006 0x29944144b4986d6))) (q (q (w 0x27425a9c0390e22 0x15d42fa8c490522 0x1fb457d841b0e4e 0x2bee01c84a91096) (w 0xe43888b5314ca 0x1fa438a876096a7 0x1e8a5b6c0391052 0xe442587ed18ee)) (q (w 0x6542338b529723 0x2bec21f8df296a7 0x1c442338b530aae 0xda45a481951622) (w 0x3ec0a64b119672 0x3864246819d01f2 0xdac3d08d7b011a 0x5d4109872b0bf2)))))) (q (q (q (q (q (w 0xe440087c3102a 0x5341b487ea829b 0x200441e89cf1072 0x3c40ca8b11104e) (w 0x24044ed41958902 0x282c38b84590b62 0xd3434f89251322 0x145c1d185fd089a)) (q (w 0x245466e49018072 0x276e01c84050db6 0x200c4ed8df508b1 0x202c40789010836) (w 0x119c3ff88091022 0x7d2480c367096e 0x155c58049db82ae 0x213447e884e9603))) (q (q (w 0x12145324b1190aa 0x119c1b58b011622 0x65448083670aaa 0x24041b4803901e2) (w 0x21b2242c0f1032a 0x1ba45174901880a 0x28aa580c4051336 0x213442784591366)) (q (w 0x312453f49b390aa 0x1e648f80789457 0x202c4018b0108b1 0x247e3ff88091022) (w 0x1d840ea8b3d15b9 0xe441488310fd2 0x11643698e3494ff 0x2154426884f1892)))) (q (q (q (w 0x276e0ad89da8da7 0xfac1f483a31201 0x272c35949018072 0x240404687b10f56) (w 0x1b4c24a86ab12ba 0x37f421e81b3070e 0xe43888a7f023a 0x240448e8282823b)) (q (w 0xe1c47886010da6 0x87c02084d114b2 0x90c12f826b0402 0x28c2b983390b42) (w 0x276c08e800d055e 0x119c1b48a7f06d6 0x10fc5cf849d0e22 0x1e4369411d87aa))) (q (q (w 0x5ec05c88f10c02 0x1c440ba84670266 0x1ea422c87aa80f3 0x23644cd8c090f62) (w 0x1b4c24a86b70d56 0x29fc03c8dfd0366 0x10f40768117004e 0x241cb83691612)) (q (w 0x10fc1e683d5023a 0x127448f8711173e 0x3c40ca8481090a 0x1daa013c03908ce) (w 0x1e63f9886d116a 0x47636c884d0f52 0xe442686a50929 0x97e5ab885482f7))))) (q (q (q (q (w 0x13f412f8df30929 0x282c355817b0746 0x54c227869f124a 0x5ee01c87110266) (w 0xce41b582430239 0xda421f8a7f02f6 0x1c44013841b0ada 0x1204242849d123e)) (q (w 0x9e23380f1032a 0x1e660780790465 0x1c7c335859306ed 0x292208ec7111bf6) (w 0xcec1b5817b9be6 0x29fc4d98039087e 0xda419d8711087e 0x65424e891f004e))) (q (q (w 0x9e242846701e2 0x200c28b8b3b0d65 0x1ffc40488111016 0x1d9404686be8467) (w 0xe43f68c490f46 0x1db407a8c0884bf 0x116601c87f50f56 0x1d412f8da11201)) (q (w 0x23d46fe80630366 0x15d415783350666 0xdac6298387086a 0x3104388836914fe) (w 0x97a34fc039087e 0x97e3d18765037a 0x37cc24a892700f1 0x29fc099815304be)))) (q (q (q (w 0x135445240798072 0x236422c84050996 0xdac12f84950d6e 0x29fc03c8dfd0366) (w 0x1a7c004839706d2 0x31041ea871108ce 0x97a03cc039087e 0x10fc388836b02f6)) (q (w 0xcec1b48039023a 0x1214013823300f2 0xf1c24080f108ce 0x1c8441c4027832a) (w 0x9c413884108ce 0x70c0a54027832a 0x25cc23385b480f3 0x20c4523882c823b))) (q (q (w 0x52e41b88351b82 0x1ba40a58a691915 0x25cc2338369116e 0x2b4420d811d06d6) (w 0x3c40ca80270952 0x253c3f5411d8072 0xdac3d08369011a 0xe441e89730297)) (q (w 0x3c408e88271002 0x23f208ec027032a 0x1ffc40484670ba2 0x1f220a9c8111016) (w 0x164c532417b8baa 0x70e01c817b1052 0x2bec1b5843f0639 0x54c23381c302f6))))))) (q (q (q (q (q (q (w 0x65401380f1023a 0x3c40ca815306d2 0x209c01c814a823b 0x174441e80f11002) (w 0x9c08e8841108e 0x1c844054027832a 0x200c1e683d309ea 0x3c423387ff1b7a)) (q (w 0x71451c411d804e 0x54e17e8a428297 0x2b3a0bdc71d004d 0xe44e8884b0b5e) (w 0x1fb40a58798832b 0xa920a5c7e90fea 0x2c6c1be804d002a 0x106c214844d089e))) (q (q (w 0x15542bb82c10ae6 0x15fc41a41c38072 0x22ec0e181948467 0x96c199823305fa) (w 0xdac233814b0a1e 0x1cac48a8a9712c2 0xe41b387270bea 0x47407883d3078e)) (q (w 0xda40bd80271b7a 0x33d4287411d823a 0x201c10983c707a6 0x3c43f285cd0c7a) (w 0xe438880271b7a 0x2db41d68b908297 0xdac01c8711087e 0x84c3fa417b88ce)))) (q (q (q (w 0xbec579419590ca 0x5ec08e41c383aa 0x52e0138dbd0296 0x2b1c003843713b1) (w 0xc444a0825d054e 0x14242878d5b09e2 0xf4c1e38ddd0a96 0x36f408e80f1079a)) (q (w 0x1c8208ec0270296 0x4743ff880b08ce 0x52c1b480f11006 0x20e40a6883c823b) (w 0x9c24089cf1b7a 0x4743f580f1104e 0x474078880106d2 0x200c0e78ccc804f))) (q (q (w 0x47423f877c823b 0x37b4351411d88ce 0x34620a5c7ff0f36 0x1d7435b833b05f6) (w 0x119c21f84950c4a 0xe4401877d039e 0x11fc2c3892f0fca 0x4760788027023a)) (q (w 0x1eba0a6c0390e4d 0xe43c888710e32 0x8ce01c8d0e82f7 0x119c4b58bb11051) (w 0x97e08e836b0916 0xdac233823302f5 0x4741b5848b12d6 0x8cc422417b84be))))) (q (q (q (q (w 0x4741b5848b02f6 0x97e1b5811c82f7 0xdac3cc808d0d45 0x1fcc3f587ed0ef6) (w 0x5ee08e817b0fd2 0x1992160c36b0915 0x1fa465e8e3502a6 0x3714418882d09ae)) (q (w 0x2a844274311906a 0x54a18ec96b08ce 0x212c44986650426 0xcce17e8af31c6a) (w 0x214c1b58d930f5d 0xc44233831d0666 0x2f8218ec03912d6 0x1fc43fa833389ae))) (q (q (w 0xc4418e87f90fda 0x36f408e84670e3a 0x20a20bdc96b02f6 0x73c42743119b9e) (w 0xb040bd431d8f1a 0x343c429417b823a 0x343c41a43678072 0x11fc0bd43ad8072)) (q (w 0x7143d7417b804e 0x7143cc445990a6 0xe453344818fda 0x15fe2928a94890b) (w 0x1e8a2c9c2351749 0x21344278743036e 0x29fa0dbc8390f0a 0x2b822dac8290bc2)))) (q (q (q (w 0x1a7e01c81cd839a 0x1cb42788c331989 0x1afe56c84a912ae 0x16d4060869f036d) (w 0x13bc6628d070476 0x70c65a41b783c2 0x36146118dcd1976 0x255a0e1c35906aa)) (q (w 0x70c0db84a90652 0xf341ea825f0d7e 0xcec2de835506b2 0x161c08e84670c4a) (w 0x38020dbc02702f6 0x10fc0db41c3992e 0x46451541b782f6 0x256a0e6c039039a))) (q (q (w 0x212c1098a610232 0x13c42a545b58fda 0x135461c81cc8d3f 0x180457085b4839b) (w 0x734662823b0182 0x122c0f0869f0b26 0xf5464b843f04be 0x16f41aa8359079a)) (q (w 0x47423386250676 0x6dc1978dbd0b0e 0x11fc01c802702f6 0xdb40a5411d804e) (w 0x200408e877d1006 0x9c23f80f11012 0x52c1b4811c8297 0x1c74199880a8297)))))) (q (q (q (q (q (w 0x200c6de81cf100e 0x203c3ff814b08ce 0x9c23f80f10efa 0x18920a5c11d06d2) (w 0x1df440181cf1252 0x52c078858708ce 0x9c23f8039004e 0x1aba013c11d06d2)) (q (w 0xe40cd411d8072 0x5ee01c819e8297 0x12520cdc0390931 0xe40ce419f8072) (w 0x68601c81a0833b 0x113a0dbc03908a1 0xe422641cd8072 0x97e01c84968477))) (q (q (w 0x114a199c0390925 0xe4479444d8072 0xf9e01c83e6889f 0xf921f4c03907d1) (w 0xe41f543e58072 0x114601c898e87d7 0x2282229c0391311 0xe44ba44938072)) (q (w 0x125e01c8ae0892b 0x298a24cc0391495 0xe455545938072 0x16f601c88ba8b6b) (w 0x2a5a2e6c0390b99 0xe439546af8072 0x1b4e01c87288d7f 0x186238cc0391551)))) (q (q (q (w 0xe45ae46198072 0x1c7e01c8b668e3b 0x2352390c039117d 0xe460247278072) (w 0x1cae01c88c68e53 0x1c52396c039170d 0xe461247158072 0x228601c8b0e8f93)) (q (w 0x22c245ac0391179 0xe40da48b18072 0x22de01c89ee836b 0x1c9245dc03919c1) (w 0xe466047258072 0x22fe01c8ca8917b 0x334a463c039154d 0xe469948d58072))) (q (q (w 0x234e01c88d291e7 0x287a3e7c0390f9d 0xe46a048fd8072 0x247601c8ce69203) (w 0x297248fc039129d 0xe45f749278072 0x253e01c8d009253 0x36e24b9c0391ba1)) (q (w 0xe46dd49758072 0x263e01c8aa49313 0x24124cdc03914ed 0xe45f149058072) (w 0x273e01c8e209367 0x23224ecc0391695 0xe470f48c98072 0x27be01c8a9893b7))))) (q (q (q (q (w 0x2a42452c0391149 0xe40684a1f8072 0x28ae01c8ace81a3 0x12ea521c0391935) (w 0xe407944bb8072 0x292601c8b6081e7 0x2a4a377c0390ddd 0xe46044a4b8072)) (q (w 0x297601c8e4294b3 0x30ba4eac03913a9 0xbbc48340398072 0xfc61d183f085df) (w 0x14a62948d5b0a9d 0x24ea483c3af1275 0x1940c44a63882a 0xe8c12688ba94cb))) (q (q (w 0x29de1b687f694cf 0x318c53fc88d0339 0x24c1fd4a91826e 0x2a561b487f69527) (w 0x67254bc08d07d1 0x354c0bd4a99826e 0x183c355819a954b 0x10bc066866e954f)) (q (w 0x2aa611282808cdf 0x290200bc0170451 0x314025801f044a 0x5ec0ce82850506) (w 0x8a616188d90c7a 0x17c2520c42714f5 0xa0c062801f0096 0x22bc52c819d050a)))) (q (q (q (w 0x90200fc08d0c1e 0x90610c84ed061e 0x29d2187c95f04bd 0x220252ccad904ea) (w 0x2cda555c24d0212 0x2aa410b4acf8456 0xde4114837695c3 0xcf41b942298cd6)) (q (w 0x92c2f781f905ee 0xa0c1058211048a 0x2bce335863d050a 0x6c403a8afb8b9a) (w 0x2174580c0c3029e 0x1fdc2f087d91042 0x1e3c1b5880d06da 0x7143d681b3039e))) (q (q (w 0x2540488694961f 0x60c1e680b89623 0xccc2d586aa8307 0x1bc05c4b3787fe) (w 0x2cde2f08b371673 0x2cee0be84190171 0x170a59bc46b166d 0xa2c0c0890905a6)) (q (w 0x106405f8d5f0172 0x2cec0988b3710fa 0x341c05f4b378306 0xcec0c8817900da) (w 0x2cee09882f506e6 0x5fc05c81a90b89 0x60e0c18b3b02fa 0x24a446382f9169d))))))))) (q (q (q (q (q (q (q (q (w 0x60c43e8343094a 0x17342d5866b0dd2 0x5401d8b3710ea 0x5440aa86951086) (w 0x2c3c58881b10266 0x208442e836b101a 0x1d341b687f70bc2 0x1dbc0e7878f03ae)) (q (w 0x6cc0e287ad03aa 0x7543d6876f0216 0xf340604183838a 0x2c3e46c85cc8353) (w 0x1aba0c1c18310a1 0x4ac0604b1192a6 0x62259bc06f0312 0x13da59dc06502a2))) (q (q (w 0x93438c4b3d8406 0x1dbc17d8a769693 0x19840c1837894ef 0x29de21f8a770b56) (w 0xdda5a5c08d0fb5 0xf3449d4b4f869e 0x159434e844c96a7 0x1a1e34383e68d3b)) (q (w 0x21c25abc5b90f5d 0x1a6c2264b5d893e 0x2d866c885228d37 0x2d9e34688d90339) (w 0x1e8a5b6c5e119a1 0x17843a1884d19ca 0x2b9c5d04b8791e2 0x152c2d084f1051a)))) (q (q (q (w 0x1c4420985310a9e 0xd645b64b9194c2 0x2e7e3888bd10b82 0x2e7a5c8cb9112d5) (w 0x178442544f189e2 0x2e862f0884c973f 0x2db25d2c5e10fd9 0x1c442e28a0f15ce)) (q (w 0x2f8614d880a9793 0x2f225f1c5e110a1 0x29846c187110a62 0x29825e4c96b1722) (w 0x1c425f3cb91082e 0xdba5f7ca610a62 0xd404c8bf985e6 0xb2c1fa83f90872))) (q (q (w 0x35845e885c1078e 0x2db467c8bef15b2 0x25ac5308d830a6a 0x2f9c5e48b910e22) (w 0xd42f08828806b 0x285c1268c908873 0x127c21c84bd0d82 0x376420f844c9723)) (q (w 0x148c36f86e30bc6 0x32440f482510492 0x1b1c36086a1142e 0xa7c34e46c18746) (w 0x9245b0469d883e 0x358c6074b6184a2 0x17ec3508bc9864a 0x2d8464886dd0db6))))) (q (q (q (q (w 0x2f9e1d185a90d3a 0x1b644d184330abd 0x2554648841d0dae 0x5240a385e316c2) (w 0xe2c360888717ce 0x12cc5c8837b0712 0x298429d87110b52 0x1bea360c49f0872)) (q (w 0x268c2238bad0866 0x212236cc4fd0dae 0x9445e446fb8bc2 0x51c34e41498292) (w 0x113436c823a828f 0x17c43838677083a 0x8c1c48149028e 0x221444384bf097a))) (q (q (w 0x1b6c2fd86c30d42 0x1b0427e86dd0dae 0x14c42a584d50b42 0x298438885a9093e) (w 0xe8c37d896b0b2a 0x3c45b540238872 0x24cc0118be30b0e 0x29844b580350e22)) (q (w 0x3c623c8bf28047 0x25ac3888ba10046 0x12aa011cb9f14c2 0x170428489330ef2) (w 0x119c23f83c708f2 0x14944858bf30b42 0x25ac01a87110046 0x1684278402394c2)))) (q (q (q (w 0x14c4530896b0a96 0x29843888023125e 0x29844b587111bbe 0x1fc2f087428047) (w 0xda449740358872 0x5261948ac4828f 0xdb456b850f170d 0x24cc1e28711158a)) (q (w 0x3406d80df18ba 0x52449782b70566 0xf342a3893f157e 0x8c4b58a610e22) (w 0x9342878ba081bf 0xbcc0768aa50486 0x246c4788b6d045e 0x16fc1b682710b46))) (q (q (w 0xf342a3893f158a 0x8c1e28a610e22 0x37e0a3896b01be 0xf9c5cf8cb10d19) (w 0x2e8425683a3099a 0x118c19589330a1e 0x9c45b68b43045e 0x2afc1ff8439158a)) (q (w 0x1c441e68547127e 0xf144b58a610a92 0x51e06f8ba50046 0x127412187010ac1) (w 0x299c5d08e030a1e 0xd841b781a71266 0x2b142df82710aee 0x2e940a3892f0536)))))) (q (q (q (q (q (w 0xffc21c83c501be 0x151c55f8be3127e 0xf34388896b14c2 0xa245b640df8046) (w 0x151c49f80df0516 0xf34530896b0e22 0x16842a640df8046 0x1c4406f83cf0b7e)) (q (w 0x8c1e68a6112d6 0x37c20c803481bf 0xc92011c02314c2 0x1fd201ac26904ce) (w 0x2840d840df86da 0xf9c4b28ada8143 0x5265b383e6828f 0x31741d081330fb5))) (q (q (w 0x14cc5c5425188ba 0x51434d88e48713 0x133603d819c8873 0x340c403891f0fc9) (w 0x151e2928ac489e3 0x171234dc3c50a11 0x14cc4f88e1304da 0x1b06233825e8d3b)) (q (w 0x6e40408d3b0295 0x1b660de888e8daf 0x20da36dc9910da5 0x11c447e46dd8ba2) (w 0x1bee4ce86ae88e3 0x1b4a380c4170a9d 0x11ac0cf4711947a 0x168c16983148ef3)))) (q (q (q (w 0x1e61d1807885a7 0x370a442c2290b99 0x13b42a8488f815e 0x1bc20c80c091fb) (w 0x24be07281889237 0xa3a499c2cf190d 0x1b4a4b2c203040a 0x16ac54f496b9416)) (q (w 0x17b24cec5170ba2 0x10140cd45ed857e 0x298623681b6947b 0x13a254fc58d0c49) (w 0x1a2c35f44e985be 0x152c26a88a6954b 0x2b5e2a3890a914f 0x2b6e25684ab09da))) (q (q (w 0x1c425a1cbdb07f5 0xcd423047118746 0x2d1423143358ad6 0xe8c226456b8672) (w 0x2c4658885b6968b 0x11c00c82491379 0x17e430c819d064a 0x26f6357892b0d7e)) (q (w 0x297a0a3c07d028d 0x11d445a4a5f8cc2 0x4ec5304b678ba6 0x2c461a18b1094c3) (w 0xfe25b6c5790e49 0x2f142304b87878e 0x6e439b4b8b88ba 0x45408d86a89723))))) (q (q (q (q (w 0x2e8601186ae973f 0x203a4b5c96b0a05 0x8c5154ba585fa 0x1e0c513877c978b) (w 0x51440547838eea 0x2ad42e64bc99082 0x2f6e14d8718956b 0xdf41c084fd1039)) (q (w 0x232601188c897c7 0x8c48e4be785fa 0xfe2602c21317df 0xcfc03b4c098766) (w 0x85410680810586 0x13041418a2b0b02 0x140428a854b09aa 0x534361824d12d6))) (q (q (w 0x21ba607c6d31286 0x2e8450b8c0f16e6 0x60c1b687ad0046 0x12ac1c383f90742) (w 0x30c1c88867101a 0x303e1fd83930d2a 0xbd443d8be910f9 0x28ac1198b551212)) (q (w 0x13542a8828b0512 0x8c0a686c30982 0x60c60787f70426 0xe44433880d070e) (w 0x2baa2a8cc0907f6 0xcec4bc887d08fe 0x25e6406897516aa 0x60c1fc855110ea)))) (q (q (q (w 0xfe40c189788aa3 0x1fdc0c1823292f3 0x8c53b4be986da 0x28aa43dcbe910f6) (w 0x17dc3914a7785f6 0x1714136850a8bef 0x21bc126891c97d3 0x60c5d84c09901a)) (q (w 0x303e233802310a2 0x214260ac0231109 0x171428a8541080a 0x160443e86e90676) (w 0x60c4198b550b56 0x307e6078023101a 0xffc4bc80751829 0xcec2e285150a82))) (q (q (w 0x16ac2c0887d0dd2 0x1f6442e882116aa 0x203443d87ad0306 0x25e660f8c0f0046) (w 0x4cc0a28c7d1085 0x1542607c87b0f5a 0x15464bc8875082e 0x1d460acb0f11c9)) (q (w 0x21ec3d681830aa2 0x38a2a8c023101a 0xd9433182f5026e 0x11ec08489210f1e) (w 0x30b428a887d08ce 0x1a542a5890b1212 0x25c262852919da 0x172c52a83bb0956))))))) (q (q (q (q (q (q (w 0x21ec3d681831bfe 0x40c20b8023101a 0x173431e88ec81c7 0x11ec50743658046) (w 0x2d54484878f10fa 0x1c0414582890f92 0xfe41d085010a2a 0x1abc50b836500ea)) (q (w 0x210c071886f049a 0x20340c184170aa2 0x38e4bc88750046 0x6722a8c07b06c9) (w 0xbdc17c833f1a8e 0x28ac2c088d901f6 0x1c0601185cd08a2 0x34ec191833d0bd5))) (q (q (w 0x34bc6be49098332 0x139c48486190b6a 0x242601185cd0bf6 0x21ec3d6855110dd) (w 0x1546071874d101a 0x4dc1dd8baf0f1d 0x23940ce88430266 0x183c43d87ad0306)) (q (w 0x21ec3d6807b0cc2 0x21ec03d87ac9243 0x2c3e587819c983f 0x1eb40c18c0f183e) (w 0x1d342a8802310f6 0x2c52607c80d01c6 0x1e3c19d8b158a4a 0x424548837710fa)))) (q (q (q (w 0x203443d87ad0306 0x248460780750046 0x2034071874d0aa2 0x2212071c97910ea) (w 0x1f6442e8821011a 0x8c43d87ad0306 0x22448445519066 0x1c0419f82f90106)) (q (w 0x16ac330837706f2 0x38c2a847018046 0x154653f837681c7 0x150243ec3bb1aad) (w 0xf1459946878d0e 0x17de2fb8376910b 0x24866a882391215 0x25e617d80f50925))) (q (q (w 0x61a53fc5471aa1 0x2341f54b3382ae 0x307e03d8452981f 0x37cc3b281bd0f45) (w 0x260e4c1884a984b 0x1afa247c48f0f15 0x363c1bb4c298046 0x30ce1dc850e985f)) (q (w 0x209a631cc5b0f45 0x290e41b88291486 0x213a634c08d0f4d 0x522204c9b90812) (w 0x1e24dcc84d0746 0x36543c2407988d6 0x20e442688551052 0x2b3a63bc9971006))))) (q (q (q (q (w 0x16246984acf873e 0x36c0f8430d861a 0x1b7636e8830990f 0x6dc3c18347108d) (w 0x184449589610646 0x2f0a1a3ccbf117a 0xc8c2adcc650ab6 0x1844495896112a6)) (q (w 0x1e0e23588e5028a 0xe4421481150879 0x322e23c8b589787 0x122a448ca931121) (w 0x161c2b74c9b8b06 0x1bde12b86f69953 0x2de24d6c0091359 0x177c1bb4b798baa))) (q (q (w 0x90614582409957 0x1de259dc1db1675 0x177451e47798ba6 0x3462ec80d0947b) (w 0x25e22efc5df169d 0x17744d941bd837a 0x26ce0c989da92f3 0x472452c5dd1149)) (q (w 0x17442fe411d8bb2 0x17f60dc8a908ba3 0x22422fbc5e10bed 0x174c4f74891800e) (w 0x27be2e78a1e93b7 0x1712377c5d70ddd 0xdfc3374a1f8a62 0x2a460ef8b368cdf)))) (q (q (q (w 0x3ca59bc023185d 0x178451540f38bba 0x23fe47f8a7a969f 0x2aaa5b0c1e916c1) (w 0x8c5504aab84ce 0x30be2f08bb09543 0x229a0a9c5db02a5 0x1b7452148a78bb6)) (q (w 0x290e0e78ba88dbb 0xdda2edc5db13a9 0x183c33089d58046 0x16540684cb182f6) (w 0x175e2eb89ce81a3 0x2c422e7c5cf16d9 0x177452445d58baa 0x3ce2ca80f28bbb))) (q (q (w 0x2bc247fc39111fd 0x178452145d98bb2 0x154603d8550939f 0x325a36bc6d70339) (w 0x2862521c35906aa 0x1e62524c5c307a6 0xe5c0fa4af185fa 0x2db625884be9623)) (q (w 0x244c21e81611621 0x315a588c4251c5e 0x16ec2304cc1882a 0x69407b432d865a) (w 0xf3c1fc45bb87de 0x334e09d8784999b 0x113411d81331a29 0x101428b871e99b3)))))) (q (q (q (q (q (w 0x33240a281468e3f 0x51e3a183db1072 0x28ee02b805b1475 0x239a66ece4b1005) (w 0x152a537c34314de 0x149c34d854f1bc2 0x1c4c3d84ce18936 0x1d8c07a87ea99cf)) (q (w 0x5b4028819099d3 0x9dc0c5416d82e6 0x209c0a287fe84ef 0x5145a24cef8f3e) (w 0x2104537880a968b 0x342c12e4cf390f2 0x22f45e3819c99eb 0x10a41578574917b))) (q (q (w 0x2f1e679884e855f 0x10e2679c05702e5 0x211c40888730746 0x200a67cc8370f62) (w 0x1e8c414884d028e 0x259e4b38846828f 0x34060d9818d0915 0x1f92681caf10f5d)) (q (w 0xbf443b4ba5974a 0x26e44144d058fea 0x21da4dcc7a31072 0x18044824d098bba) (w 0x34fc13c8abe9a17 0x344617e8b789a1f 0x2fb627e8bed07cd 0x374a553caa70339)))) (q (q (q (w 0x33ec3d14d15820a 0x3466235883699f7 0x34763d5808d1061 0x2042696c10501c1) (w 0xd3e4b8877d069e 0x62a2c5c58b1895 0x3464413416d82da 0x1424137851292e3)) (q (w 0x34661de8bf69897 0x29e259fcb3f0a1d 0x72c3a14a79879a 0x202a0e5c60b0f0a) (w 0x149c34f460b880a 0x162455c84f28d3f 0x66c2008d209a67 0xc243d74d41833e))) (q (q (w 0x11fc50f4d518eaa 0x2cce0728b32943f 0x1834478824d1391 0x12a42ba4d5380ea) (w 0x355615684291786 0x1e6c1a780231aa5 0x354e3d483691aaa 0xdca6abc9531741)) (q (w 0x356601185ab0cc2 0x27ae3f989eb10e1 0x200409c8cd50ef9 0xd043c04cbf997e) (w 0x356e126892899ab 0xadc06d80d30311 0x1eac0dc878c81a7 0x20d468488528373))))) (q (q (q (q (w 0x34260e78852856f 0x1d3a6b0ca2d004d 0x27f26b1c85303ae 0x353c2f549fd8012) (w 0x18e26a7c2f705f2 0x12fa6b4c24b010a 0x2fa26bec22b044a 0xf3c53a4be98a5a)) (q (w 0x129c46b4d8595c6 0x26064c086609b1f 0x36461e3893b004d 0x5e429885c508f2) (w 0xde42528cdc9b27 0xb7c2524d958046 0x16ac469891d0cc2 0x24726cbc343049a))) (q (q (w 0x1984252872705be 0x174c3924da18b56 0x1d4c0e787648ba7 0x7540e387848e4b) (w 0x127c40347538e4a 0x286c3f94db99012 0x36ee12688da9437 0x2f026dec0230b99)) (q (w 0x10945844dc18826 0x373e2fc8c289b87 0x149458541a18342 0x2b8c1178cc29617) (w 0x23742894dd187da 0xf3422e48dd8a12 0x6326e9c425078a 0x3403280eb05aa)))) (q (q (q (w 0x137e26a84de85ab 0x150a6eac1450899 0x1a041d446db8db6 0x8a21d4c4b304d2) (w 0x161c524468180f6 0x377634085cc9493 0x200c6f0cb5510a9 0x37c62758bd49bdf)) (q (w 0x25e439d8b550ea1 0x37d66e180f692f3 0xbcc12e820501a5 0x10fc0f18c7107a2) (w 0xb463a847b18aa 0xda452a8097013a 0x37d425689e50a0a 0x2af41ca821d000e))) (q (q (w 0x1f7a069cbd51be2 0x8740038e0d11fe 0xdb46124395957a 0x37c4069839491ff) (w 0x2a241a38d5281a7 0xbcc0c48291132e 0x2ae42d28da901d6 0x12a42a58abf06d2)) (q (w 0xf241e588ff085a 0x78c1d083af1782 0xf1c03a809d005e 0x315c557843f0836) (w 0x46c1c98a371822 0x3ae20980d30012 0xf2455f8979178d 0x1d42d383c709aa)))))))) (q (q (q (q (q (q (q (w 0x109417988e91262 0x28847058284868f 0x2ec41a3863d0412 0xdb421288c30b9a) (w 0x28dc1c9802306d2 0x3ac1ff8aaf0236 0xebc3ef40d381a6 0x46c1ff8aaf01a6)) (q (w 0x28aa069c0230e42 0x330401180d305ea 0x2746ee87a281a7 0x8c66087431822) (w 0x34c3e38849102e 0x34c21f88fe81a7 0x3ae1858db081a7 0x1cc13e83d30319))) (q (q (w 0xc2e08d8a3680e7 0xd1e1df85c70a1d 0xecc03485c700c5 0x13da1cac0931466) (w 0x5945af48ff847e 0x24c64898b1102c2 0x25e60a880910361 0x25f2510c09901ed)) (q (w 0xfb221dcc530876 0x2d0a544cc99192e 0xe445d386530a92 0x2d0e1e68d909623) (w 0x34dc1d8852904b9 0x44c53d45298826 0x27404d81f50852 0x76c4bc4bc781ee)))) (q (q (q (w 0x2f565aa893492f3 0x15cc26280d90879 0x1f4206cc5a10ade 0x7b60f481ed1922) (w 0x37fa62acc211a8d 0x11f4650487d90fa 0x1eb643d87ac98eb 0x21ee1ac85330b89)) (q (w 0x38e3fb836901c5 0x19da53bc02314ed 0x2ec439084690802 0x354e1828a2a9a8f) (w 0x16aa071c2fb01c5 0x37c63308da98046 0x1dbc07181831789 0x1dbe046822881c7))) (q (q (w 0x3a42b583690569 0x6340c5806d01ca 0x2ec22b5c1df02be 0x57c63e856b08ce) (w 0x1b5c09a85e28ad7 0xd2c54a82f90bd6 0x2144071856b0f1e 0xb0c19d86bf0bf2)) (q (w 0x20403a8a2b12ea 0x8a40468833010e 0x1f640c188210b9a 0x2d221a5c02310ba) (w 0x17ac697861913da 0x172c4378c09044a 0xd2c406833f082a 0x1d451589750586))))) (q (q (q (q (w 0x23441980870102 0x60c41085cd0452 0xd2e011885d0fb2 0x2b0c11282e311f1) (w 0x292c42e886f1812 0x15ae0118183101a 0x2554440840b0a81 0x3246a685e30dc6)) (q (w 0xe84513844d08d2 0x5142b584f907f2 0x1a84406833f1496 0x24ac36989910d7e) (w 0x25d416188510d5e 0x21c04080751456 0x1734114808d1066 0x21743ec81831042))) (q (q (w 0x89468f456b8046 0x1132357c63103f2 0x17bc36bc6190192 0xfe41d086af183a) (w 0x250c35f86a109f2 0x10fc25d46af8da6 0x3e43fb87df01ee 0x8c09f861901da)) (q (w 0x210c071818310a2 0x14fc27d81b681c7 0x8ac23681390502 0x21bc0fc8351044a) (w 0x1afc35088510d5e 0xb0c36989431322 0x20403a8a2b12ea 0x8a40468833010e)))) (q (q (q (w 0x1f640c188210b9a 0xc5c32e802310ba 0x11a45d841398ad6 0x9a42a0840b0cee) (w 0x26444ba885d1042 0x8c0c188510da6 0x8943bc8138844b 0x210c42886bf122a)) (q (w 0x353404380810be2 0x234419834b01c6 0x1734114853b00ea 0x8c42e81831042) (w 0xffc39040e38fb2 0x60c428802301c6 0x1a8409f86d681c7 0x315c34a41398d7e))) (q (q (w 0x30c09c88430206 0x60c3908850844b 0x9a4280434b8046 0x12f413f83fd0946) (w 0xe7c1c888670982 0x178c35d868f0822 0x53436180a51a9a 0xe841ed86d31416)) (q (w 0x105c1fd838707f2 0x160416180e310ea 0x8a404380811456 0x1f640c185cd1042) (w 0x8941a5802310ba 0xfe41d080230306 0x2960718875082e 0x1f6405280750451)))))) (q (q (q (q (q (w 0x17340c1885d1042 0x1dbc41940a58046 0x20843ec85cd014a 0x2960c1802310ba) (w 0xe84233830f07cd 0x1172071c46508c2 0x183c1d086ab0d82 0x38c099819d0292)) (q (w 0x20843ec8ddc81c7 0x1d340c1802310ba 0x50c00b40a5814a 0x2a4162834d018a) (w 0xde41bb817b033a 0x19ac46c860312a6 0x11ac12f86b70d5a 0x2943d6401780f6))) (q (q (w 0x2a64968a98814b 0xf920c1c40516cd 0x8e45eb4225888a 0xc3e6bf8362858b) (w 0x106c23183a1063d 0x4cc18fc58308fa 0xd4624e88ce8697 0x27721bbc5791339)) (q (w 0xcec5ca43e7954a 0x12f64d080a48823 0x13ee1f28491036d 0xcca2b5c46912a9) (w 0x12240524225844a 0x1274200849112fa 0x84c1c384c3044a 0x6c43ad8133087a)))) (q (q (q (w 0x45c04a836d06d6 0x6cc3b387570012 0x33c2f142258836 0x35a417582ed1a9e) (w 0x33743ad80ed0426 0x1d5c1b5836d130a 0xf6c20d87670ebe 0x1734326863d096e)) (q (w 0x8943b285e11be6 0x30a448a86a10d16 0x4646f986d30d8a 0xa12112c7650bc2) (w 0x18f4112808b042a 0x8963b285e10b9a 0x1c64105833f09cd 0x18c121891d1252))) (q (q (w 0xfa41d0844b0116 0x10c614868b07ca 0xb5616a8b3a8667 0xe1c53983ff0665) (w 0x33742f087670ebe 0x6cc1b6875b06d6 0x1d946f9809102a2 0xcce392811900ca)) (q (w 0x102244c15105a9 0xf3405c80bd058a 0x24403283330912 0x1c941128769000e) (w 0x1d946f981b30232 0xe5c58087588667 0x1d6c1998cb3087a 0x1d5c1b5836d19ba))))) (q (q (q (q (w 0x1c942f087670ebe 0x106c0d987651be6 0x2bea112c2250ed2 0x17843b3875f0eae) (w 0x180e52480a48667 0x191c0d880750665 0x37cc0d987590186 0x25465981b08667)) (q (w 0x6cc1b6875b0666 0x11fc0c643339be6 0xcce0d9833300ca 0x145429287230ed9) (w 0x11341d1876b0b8a 0x121437486a108ce 0x4cc2f085ab0d7e 0xa6c37d43338666))) (q (q (w 0x2afc2df80a50aee 0x1c8c1b9851513a6 0x16ac37485cd0cd6 0xa2c4b445cd8bc2) (w 0x11fc3ad85cd0eda 0xd7c1ae8cb50676 0x33741998df306da 0x37cc392822506d6)) (q (w 0x3682199c1190eca 0x1dac28a850f0486 0x29ac53485d50742 0xdac66e846b0bc2) (w 0x1d6c11283330ee6 0x8963b28df306da 0x23a4199c06f14e5 0x175604c85cd882a)))) (q (q (q (w 0x1d82197c32f0149 0x37cc39282250baa 0x8963b281b30232 0x6c421380950eb1) (w 0x1c9a2eaccb3146a 0x29412187730536 0x2d041e0806308fa 0x365c3b94647944a)) (q (w 0x11f416a465d8ed6 0x24403286470cba 0x5541b58cdd0baa 0xdb43ad82250ec6) (w 0x4642f08df30e4a 0x29216ac7650366 0x19b405245d593f6 0x1ce403e87e88bc3))) (q (q (w 0x1ebc46a87a280fb 0x19761c38d6a8c8f 0x352a2bac5750149 0xa5c191466d9346) (w 0x243c0524345868a 0x1a560138abe8d1f 0x132c1fd854909ed 0x1ab64fe80a48a93)) (q (w 0x202c47181b90b01 0x1c5c57a41b98046 0x8c2d588c7090a 0x138420185428d5f) (w 0x100e01185ab0dd2 0xc0c1838afd1a49 0x2c3a270c02306e6 0x1ffa2d5c023011a))))))) (q (q (q (q (w 0x16ac35fc83716aa 0x1b5e0eb80128d83 0x2c1a36dc0230db5 0x21b2139c27304e2) (w 0xd0c19146e3991a 0x11ec7084725828a 0x1fc39d474d877a 0xa6c13f8ab48eb3)) (q (w 0x2923b7c02317b6 0x129c699478f92b2 0x109621280a48f5b 0x292153c2a70149) (w 0x162405242ab8556 0x15c62b880a48b13 0x2922b7c56f0149 0x129c05245738ae6))) (q (q (w 0x163e2aa858e894f 0x2922c8c5550b21 0x155425647d991ea 0x15a62b480a4895b) (w 0x2922b6c56d0149 0x8c1bc45678ace 0xdce011837286f3 0x10b215ac5550569)) (q (w 0x8c0cd442d8aaa 0x67e011819e8337 0x16722c3c5870149 0x8c2cf459d8046) (w 0x166601185988b3f 0x2922cdc0230b35 0x10a4052442b8856 0x150601185408853)))) (q (q (q (w 0x16c229ec0230a79 0x8c2db45b18046 0x14fe011853e8b6f 0x97a2d9c0230b65) (w 0x155415c425f8046 0xace2aa82b28573 0xdd2156c2ad0149 0x8c2a143758046)) (q (w 0x114601184508a87 0x1c22249c0230925 0x28b405247098aaa 0x12ae2aa84aa8fef) (w 0x2a2a406cad10149 0x8c38748218046 0x16d601185b48e1f 0x292419cabf0149))) (q (q (w 0x8c5404843958e 0x217659080a490a3 0x292433c5551609 0x8c2de486f915a) (w 0x21d60118b128b7b 0x1b4a0a6c0230299 0x8c53446d38046 0x1c6601187189103)) (q (w 0x29230cc0230c31 0x2e6c05248ad964a 0x243e5dc80a491eb 0x29248ec55516b1) (w 0x8c610492d97f6 0x25a65bd80a492b3 0x2924cec0231391 0x9a196be))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,174245343079435780842564499699314268037137),(15,124836680667683413429583903),(17,129),(18,62870636630567371377090700),(19,133605495619790),(26,1414190210337841178),(28,38689205310399632244293664),(57,56826007555017721735520410),(59,29922832695026112912244742),(60,316950432936960438506665271313),(62,7600878292668978028559),(80,510079659085119510680716787846),(82,1982578),(84,11621714496409299034126),(104,1035928528602734689),(105,136903090692231),(108,9187573051525416239251),(111,131952066560054),(113,4442367676705420938909741954097166),(117,55315034689386229911437448),(120,1139547611097424080),(121,72544035503384064085074017),(123,15503843470),(127,1085481322938507406),(129,1085487920612253835),(131,716156463526002742),(132,175930249535520),(140,10201727009),(142,4464634536726974890016),(156,4722776351119813894163),(163,4746623651378161915600247674503200),(164,24181431311140196295327758),(165,1288047087694594070),(166,420),(169,127248408177052279909048358),(182,4462669911486872350414054800654482),(183,3383607),(188,16980254908),(189,1288047087694561294),(193,4612194978516896579613),(202,1080990366620844071),(205,193520556703776),(206,1288047087694594062),(207,193520556802080),(208,17044175241230),(209,14698143891),(210,127008760782983),(211,1139531115805270173),(212,8154253602084701175944),(218,10551785325185745502233),(219,1558296054712582170),(220,1080966175754780784),(222,576490990953766926),(225,9335174031206992150696),(229,10470162465),(230,1558296054712647706),(232,100954604024655382099796042),(233,9298086840441269624910),(242,80273610948643),(246,1630431714076123171),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(251,911232676960712175905661231149),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(259,194621209362531),(263,13208413748962376736809),(267,6125540270295956658545212006924322),(271,100066833784966),(272,126455112851590),(274,83568990887960),(275,7302553858654636807934968194465862),(276,1072094763337013057207394361358),(278,1878064273109434418),(281,8120623136),(285,1558296054712647754),(286,5756041752418271895585),(288,8892371075658583056529),(296,5131994389537594796814371133841422),(297,10994736881380184383498),(302,102266125508746),(303,1585320401323032608),(304,128655344099466),(311,130304208887976),(313,66497561703903392586506392),(315,623988277582909994478114914452),(329,576493740471140384),(332,8855419053355559501905),(336,11289668611578937106450),(337,11289920813158069854226),(338,282270278373146871828672757766),(339,100617462112370),(340,1040418382992457758),(341,99517816004722),(342,100617327632498),(343,133605830910099),(344,837769598330101906),(345,837769598330101875),(346,819754100241612915),(347,1117024662808625184),(348,837769598262722675),(352,12550635553),(354,127006882013353),(356,133605830893749),(361,134702591033512),(362,10200817688),(365,1139512972386902157),(372,1058470170803519626),(375,102266997989522),(383,1396182408629731369),(389,115462613950599),(390,9187573055923462529205),(391,76171514199764861837590708),(392,113260167282721),(398,131951865233441),(399,503678055741790088286143465109240276279323),(406,9335156003616356540603),(407,9335174026812032729202),(409,62871485144764315730059406),(410,9039999091788108751027),(418,11585073224685896048666),(419,1062978718636040331),(421,61484137663792735386316477421599547419),(423,138550948626493),(424,1117024664486985827),(434,7181131790),(435,136345884745760),(441,21475328056),(442,175925887434784),(443,4612231017211802509372),(444,21475295264),(450,1805998431794692162),(452,1139543211641249949),(454,1468216364308684806),(455,1468229558448218118),(458,114363102011531),(466,120407060594827),(468,2211005499581924213504224828604426),(469,1486246156383641610),(470,1117005962520485920),(496,126456051793959),(498,1504246261309063238),(499,4722848418062922276934),(500,1504246261309030414),(501,1504245711217672206),(502,1121528813870399654),(503,1040455772629549190),(504,3984978655114472939534),(505,8634058074443668545626),(510,255045873673483131460744527882),(513,66528037429321),(516,131955220938833),(520,111230510555992018222112829),(528,1522266157712302098),(529,4206317070399232958482),(530,14698569842),(532,14161174642),(533,120410684416114),(534,119860928594035),(540,27506087995559712257204238),(541,601708682897543649348914659462),(550,1558295504352788506),(551,1855549573440340000),(552,17594266599438),(553,171154380106678286),(554,56825306493165181198278796),(555,133055739748507),(556,136350046027809),(568,8458366497383761163933457907425306),(576,100066161770529),(577,563013731606028348),(578,576511335945879578),(579,316941969902744220258676195350),(580,66496823753066854281781387),(581,10604478497),(582,576504185160458262),(583,916146356987535491015058538524),(585,252219173399347214),(586,8388870173),(587,53332488454176),(588,1585329197751205905),(589,15772434602),(592,194620672491619),(593,194621209395299),(594,175930249535544),(595,129208120270962),(596,15705358563),(597,15436898419),(598,15705333875),(604,86446239594483646340751392),(605,74962256289190918019350625),(606,1058472919313989746),(612,124807925784691),(614,1288047087694594065),(623,1612416773058781282),(624,517290348698313165347014244998052210769954),(626,13282160193960348811304),(627,2028404386284037923462673126735878),(628,59822521210098784730594229708680224808),(632,91282533493061179851931662),(633,9187577560622870315190),(634,1117025214578606288),(637,7018540696129529389610611375349786),(642,1058466322848465050),(648,1062978719843827884),(655,33853944816827836330737698),(656,307042076882518938999410982946),(657,1639378441600868396),(660,1085496716705611914),(663,1058470170803519643),(666,16174653585),(670,1657386792527921232),(671,202317723697256),(672,202317723697232),(673,202317723664464),(675,1139543212648177852),(676,614088083290492036487918715022),(680,4722636716441554075665),(683,113260301500449),(685,517286689366230118061172669833153459150879),(686,109412029908191688335450154),(689,508966138500431886),(691,134705409843314),(692,134705409581170),(693,117269494288334069109948482),(694,124808731189362),(695,134155586912370),(696,134155586650226),(697,134154512908402),(698,124258908258418),(703,9335169526511544615100),(704,8590426144),(705,1139531116342124698),(706,921139219441970303187357696050),(707,139104933027954),(708,136905640812658),(709,1139544311152943261),(711,136355884990579),(712,138554908246131),(713,68727597850680),(716,206716307144808),(717,1693419988130267192),(718,206716307144760),(719,206716307046456),(725,43432857034778),(727,1035914782559707169),(728,1711436585663037532),(729,1711436585663037500),(730,30790016974870),(731,1711436585126035516),(732,9335174030106943537182),(733,127008761307318),(734,8121122872),(739,114363102224523),(741,1058466322915647630),(742,7637672708777998164110),(743,563016481593196636),(744,309519165923766794971811274812),(745,563013732344275036),(746,124259512238194),(747,66528037625912),(748,544988887332937757),(749,1139531660124422176),(750,62128917176352),(751,1441220607818858525),(752,1032479775902164654429017956383),(753,14351864145614343323654),(754,4612194984015327526972),(755,14499438098204019736582),(756,14647012050793696149510),(757,14315123789751604543522),(758,2312442301262406305528384630046738),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,3449143),(763,4169450602749730717728),(764,3514655),(765,3547451),(766,4722632212292036599822),(767,3186959),(768,113260302041103),(769,139104932561010),(770,14462490561363849658374),(772,3449113),(773,8855274878243026100282),(774,932325396946477086),(775,3383583),(779,136351656443961),(780,17594266632214),(781,14499591230488700059682),(782,14647165183078376472610),(783,14794739135668052885538),(784,3187043),(785,12064621012759039246370),(786,16980541628),(787,1914089222441812010),(788,4722776353871411855374),(789,3186987),(790,307039356319764441765111152668),(793,5829828728713110102049),(794,134156727894235),(796,576517380843585550),(798,3547439),(799,3186995),(800,1338782651207984607975840436797446),(802,7600896314770914394139),(803,1116979574375448606),(804,8855274911783164182555),(806,3547447),(807,3383611),(808,3947959049133714825242),(809,127008761307302),(810,4722636731285699297306),(812,120960977617103),(813,2515266397298923014271456770277404),(814,936862531476611143),(815,80273610948675),(821,3547457),(822,4694475664285441633123424192337446827991564322),(823,247616118444865889210602700806),(824,127008761110663),(825,1824012830304174146),(826,80273610948709),(827,1837523629186285634),(828,711649014735487006),(831,3187019),(832,1072094763337013057207394361361),(833,1035908187906162790),(835,38689795678261537472593934),(836,3481935),(837,3514703),(839,1139547609016713330),(840,8707921659766498492554),(842,9335174031210750623950),(844,133605830877331),(845,129758144512209),(846,1139543212648317101),(847,1121528814138687657),(848,3514715),(849,32342344752912628957028366),(850,128653061865505),(852,1080944184179867760),(854,1035941174060408946),(855,37783175028475312430604314),(857,4169450602750603288608),(858,1058466323049701515),(860,702641815480746012),(863,1135020368277913632),(864,9298086856929581457434),(865,3449191),(866,3481959),(873,424),(874,657601420891979800),(875,5387097863744826122273),(876,4722636729085937795097),(877,7584153680),(878,623994323392716757737153200160),(881,9150666053128802877545),(883,1116972981198831736),(885,1040445877024710791),(887,66528037625936),(888,1053922586415644778),(889,13577312604388663763017),(891,1085496717980688557),(892,3416435),(893,576524531696025650),(894,986402131404865678),(895,3039585),(896,247611886577249404252552691743),(900,1062974317032202355),(902,193520556703775),(903,436892596644823057),(904,4722852930459380867114),(905,68725987041312),(906,6510010393),(908,32438948806682),(909,11585118278274758623261),(910,616566985867709923647262515232),(911,309519165923789306371334471709),(912,70375254392864),(913,1657386792527863887),(914,11585118278274758623263),(915,68723436568618),(916,8389402653),(917,4722884455657577693222),(918,576524531696156754),(919,1139547061341700241),(920,9298239962829606887517),(923,11806492700365767835677),(934,986403781007876235),(937,10470228001),(940,837748700830187535),(951,4243016879569526505487),(952,73148683042801838890008711),(956,1585335794821455904),(961,2535585955985303143781221217329166),(967,1062978720179241074),(971,1139547061341700304),(982,1121529913650503861),(986,819735405792378934),(988,837749804301860922),(990,8707921659766498533514),(992,927821796849270862),(994,981864992377716826),(996,70372703862813),(997,70372771168288),(999,68727060914256),(1001,9298276025712023183453),(1003,37480832969646964994277410),(1004,842271545871089778),(1005,23879015370781403396653070),(1007,1089990970483851399),(1009,1135006073687965820),(1019,120410080493682),(1030,1135043460707532914),(1040,3579028681705518579744),(1049,1139547610761887858),(1057,1121511768218574962),(1064,3579082731498653351962),(1070,9298276035065322029170),(1075,1139547061006073971),(1079,1058473471284658290),(1082,113652309244507547402813512),(1085,1139543211641364653),(1086,1058470171944542394),(1088,481935743771099215),(1089,12322934001327489499206),(1090,914318695018381448),(1091,196819561537571),(1092,166029074620433),(1093,1630427866859126826),(1094,2629919),(1095,63172277740117775260721295),(1096,936862535235387531),(1097,1117019159009239136),(1098,136351858475181),(1099,10551947470165694996502),(1100,708176663915671796788658708502),(1101,770202407363797126),(1102,113813010653326),(1103,986375739971518560),(1104,53332488445981),(1105,3449209),(1106,508963939007725600),(1107,72846488431799449416040480),(1108,3088753),(1109,837722313356206107),(1110,1062978720179503218),(1111,3383599),(1112,66528239034471),(1113,4612194982365254606880),(1114,576514084792041504),(1115,827014676003959742973000204302),(1116,3088695),(1117,360331405865336846),(1118,86446239720617418101612558),(1119,563016481593065532),(1120,133055537864839),(1121,8855148803293056737310),(1122,123616354679162591376637986),(1123,576493741612089370),(1124,8121024568),(1125,12322934001327489499150),(1126,1058466873409683663),(1127,1117024664487215302),(1128,133605428519114),(1129,576519580202524722),(1130,66526963695648),(1131,133605830647955),(1132,3547423),(1133,166033168457770),(1134,71032730740478281788293134),(1135,8855419025868775497821),(1136,2482463),(1137,1080949679992578107),(1138,10551947470165694996494),(1139,10551974509357457203214),(1140,13893157006),(1141,98416425255046),(1142,166033436925966),(1143,11142887365098558701582),(1144,10604380193),(1145,563012083009732650),(1146,139104932814962),(1147,981898531575742554),(1148,282280554095039643588122443799),(1149,1396182408629731366),(1150,1085494517749383337),(1151,136355549880457),(1152,4722803382066648186909),(1153,1085493968060866694),(1154,189168778616193038),(1155,127008291553487),(1156,1115127104275570395223909618900013957127421958),(1157,1139543212648366288),(1158,120960977617035),(1159,986399381619105906),(1160,3121505),(1161,16309248154),(1162,3514721),(1163,2892097),(1164,4612122917624391098400),(1165,8892123365033888587912),(1166,1139547061341618291),(1167,70375656841230),(1168,1139543212648169641),(1169,707150362641645626),(1170,3383643),(1171,68725986754589),(1172,576493741612023834),(1173,3416379),(1174,9150666053678626553970),(1175,66496823744058005826723980),(1176,8966158071745503027350),(1177,136904768463029),(1178,1134987379708313724),(1179,80273610948704),(1180,6862904954082770862138),(1181,127007553347786),(1182,139102919450778),(1183,1139547610761887925),(1184,837768498281513018),(1185,3481903),(1186,986402128183541899),(1187,8707800051580771631158),(1188,810742502202261534),(1189,11031603344631304355874),(1190,981870487184031777),(1191,576491540709556241),(1192,29058449422),(1193,3416445),(1194,1747451636638875714),(1195,1139547611231699122),(1196,1441184319908610073),(1197,576493740202655758),(1198,3383631),(1199,2892111),(1200,3416411),(1201,9298280537558256320614),(1202,16107610289),(1203,9298212975317508284491),(1204,990912325082046578),(1205,576519582752784426),(1206,121509995208902),(1207,990912328639307915),(1208,9298140911124588765262),(1209,6510043165),(1210,7583793184),(1211,1035930179346415677),(1212,716158662482206859),(1213,13208413754460270542886),(1214,8966135548799832473746),(1215,8633787858466026315806),(1216,1445714861195280443),(1217,1053968764360220768),(1218,1035943376841785478),(1219,8080394566547161645196),(1220,4722884429816101527578),(1221,132505111175335),(1222,9335137998015013822650),(1223,21270163250965454835942612282781483040),(1224,3481969),(1225,9335169526511544615120),(1226,1121528813870399670),(1227,138553096110173),(1228,129206173802669),(1229,708172432675303145588157923360),(1230,32988167667726),(1231,11585118287070851473434),(1232,8338914711901907861618),(1233,3449203),(1234,6494024117452704669832),(1235,29058482214),(1236,1094503917638443174),(1237,7637699726526800527495),(1238,1035948324644380819),(1239,1139547061341700303),(1240,1035947773277192231),(1241,86446239810705903323439126),(1242,139104597409853),(1243,981868288160776225),(1244,4746623651377128618673754375143438),(1245,4722803382063359827990),(1246,11693206324639258850398830625206598190873434079250),(1247,264949393987766173110248816646),(1248,6862832853051513225232),(1249,9298275992726473170974),(1250,1360145915297710094),(1251,1117021357562339383),(1253,8855491084563197567006),(1254,11437499272096421175334),(1255,6510305309),(1256,1396172513092231218),(1257,136351656902713),(1258,21475328032),(1259,981886983817895994),(1260,12322861933837510909966),(1261,68725986557981),(1263,1612345298024710199),(1264,1058460275534192779),(1265,129207784136843),(1266,1058466322848465038),(1267,716155363678830688),(1268,129207784038539),(1269,96723216208173270867722272),(1271,37783396492990289057120288),(1272,1139543212648317098),(1273,132505044336838),(1274,139104060407925),(1275,120960977428627),(1276,1139544862318485724),(1279,13651108582383788974135),(1280,139102919475402),(1281,1058466873409667279),(1282,139102986403957),(1283,127008425771215),(1284,133605831172277),(1285,3481963),(1286,1396182411850997810),(1287,139104060407989),(1288,11585073225236054728730),(1289,13355929156955451023419),(1290,3984978645767349035034),(1291,3416427),(1292,1139547611231781052),(1293,8634112154473641828406),(1294,139102985756733),(1295,139104395690141),(1296,127007485845649),(1297,990912328102027403),(1298,1058466873409249419),(1300,1058466323049865370),(1303,1657393389933256784),(1304,127007486197902),(1305,114363102093451),(1306,14698561690),(1307,115462613680263),(1308,12987016787981905813536),(1309,120410550165643),(1310,1585329197751590944),(1311,138555110105277),(1312,1040451924338589843),(1313,1139535512979595432),(1314,139104060407869),(1315,1657391190910009447),(1317,4722776342873476685846),(1318,8892141388778314014750),(1319,11437526324480443850790),(1320,129207382007962),(1321,139103993290906),(1322,1058466322915647686),(1323,819734300642762767),(1324,1121528813870252205),(1325,1292603468309823520),(1326,1585329197751197713),(1327,226507515756569),(1328,12765583798203610259485),(1329,127007486197905),(1330,66496823744058005491163275),(1331,3948013103325701955598),(1334,139104597278893),(1335,73446855664506345344983054),(1336,13356005721448725102666),(1337,62871485144761566481203340),(1338,1121528813870252208),(1339,3691249689),(1340,16175136989),(1341,127007687565462),(1342,7637672709877644050571),(1343,1139543212648005808),(1345,73148498570856949995421830),(1346,139103993348315),(1347,139103993348303),(1348,9187564043223227007144),(1350,1085494518957400233),(1351,12987052816778052313120),(1352,66498594717059124198318225),(1353,936862535235281035),(1355,1504246261309030431),(1356,10551803340134145040398),(1357,1035927979517337616),(1358,55616491349509745386070151),(1359,139104932561077),(1360,1080977170736357468),(1361,13208413754460270772294),(1363,38689205256323997699883022),(1364,166030081343529),(1365,13430670897468655624224),(1366,136905372786909),(1367,114363102478471),(1368,115462614106247),(1369,1139543212648267957),(1371,1121523315976364201),(1372,1121529913046130869),(1373,127558852821203),(1374,1040455772629557383),(1376,129758143275051),(1377,11585037213481465954335),(1378,139104060317884),(1380,14020088512500852293692),(1381,136353536327863),(1382,129207382008018),(1383,297137347494756763937762803746),(1385,9297996736012726255648),(1386,1135009366786129952),(1387,1139543212648366268),(1388,1121528814205984976),(1389,9335142504913243177129),(1390,1441214006856777753),(1391,1657391190910009385),(1392,6125540270296067348021251699720226),(1393,1121528814205984944),(1394,8892168412026620747834),(1395,1139543210836074669),(1396,1121528813870358736),(1397,139102986526908),(1398,9335137995815588069520),(1399,127007687098503),(1400,819742001720664094),(1401,8782600301256811077245609877585934),(1403,1139544860908806301),(1404,1666466560019808338),(1407,136351656443936),(1409,9335137983717805637662),(1411,66497856865312223794495628),(1412,14094033031),(1413,1139543212648317149),(1414,901329760961728956335557001259),(1416,8892371099300633428145),(1418,1139543212648005789),(1419,1666456664415027250),(1420,68725987049504),(1421,129202415288454),(1422,1666456664482406450),(1423,1801502528748806162),(1425,720663361889706126),(1427,1044962120432017577),(1428,777497073694674804765800972314),(1429,990912328638914717),(1430,111838108835827811588194388),(1431,132506923581659),(1432,115462009725063),(1433,56826413324833400894414988),(1434,127007687368839),(1435,11807051246232075632672),(1436,7674566196924947480712),(1437,8117283551094550700171),(1438,136355549880501),(1439,8707921659766699933834),(1441,133606166733018),(1442,104576031409769848825667615),(1443,1139544862318485692),(1444,576519580135342106),(1445,2914918868503589281818),(1446,1139544311555645621),(1447,6510018592),(1448,127558852821063),(1449,127008425763018),(1450,8389091360),(1451,9335137963375833579550),(1453,129207784677578),(1454,9150638968851158327395),(1456,2515296122368783542751469303382022),(1457,13651113095329265180691),(1458,10215804678950112822160356924273177021203743819307332139276236253135757384),(1460,1044962122311057576),(1461,139104597450972),(1462,1612345298226266150),(1463,136905574121529),(1464,132506923630737),(1465,132506923581647),(1466,856730678146176996341057290266),(1467,1139539913106604205),(1468,1441220604195176480),(1470,1441220608355901472),(1471,828762947891413043),(1472,1139547610493149365),(1473,1139547609687875765),(1474,139103993290939),(1475,121509995208846),(1476,1612416766616059942),(1477,66499000698567076326113426),(1478,1139539913106366621),(1479,97318256050320),(1480,11806492700365767827485),(1481,1094498968963309715),(1483,12281397278),(1484,15906595026),(1486,132506990739659),(1487,1080964526017429616),(1488,416),(1489,1139547611231822044),(1490,1116994974383554617),(1491,127558852821199),(1492,576514084724539421),(1493,76473708765689471985008826),(1494,921139219441970303187357958226),(1495,120410080518298),(1497,1058470171206344843),(1498,28723388447),(1499,74960116142588953004081182),(1501,129206508986510),(1502,132506722107595),(1503,136905372786895),(1504,129206576603334),(1505,1094501716937072787),(1506,458784),(1507,1094501718279446687),(1508,8855419042361449373723),(1509,708172432675393188987698151455),(1510,120410483581070),(1511,66499000698578620929720463),(1512,1139547610761617589),(1513,1044962120432017543),(1514,9297816614570505494560),(1516,127007485812883),(1517,4722884429266077171738),(1518,61479310120983581664529046252072534082),(1519,1121530463137489065),(1520,8855274888140710928435),(1521,199027308986435),(1522,5903674262249538740366),(1523,8121024567),(1524,1139539913509404845),(1525,139104597410001),(1526,32644945174223510810738702),(1527,344102),(1528,1121531013564825808),(1529,1139547611097432272),(1530,136355549880497),(1531,120410080518283),(1532,6863017555619065610390),(1534,2150183023526277184971203076702218),(1535,57128644878783260614418486),(1536,563003285842649120),(1537,6715331001493094449206),(1538,6912663594),(1539,1896078671618916402),(1541,819742553489719320),(1542,1094503917571096746),(1543,1504245711217672223),(1544,13892698247),(1545,4612194984014522048544),(1546,4722776342873476685838),(1547,123615100291544634567647238),(1548,623976791237723316601894690870),(1549,562982391833165850),(1550,122407096840658888262115334),(1551,171154380106678289),(1553,819754099772031030),(1554,10604445729),(1555,127007687565335),(1556,428),(1557,8892393620048891740359),(1558,120960977551507),(1559,6510313504),(1560,129207784530090),(1561,129758144053387),(1562,9298276039463032750258),(1563,8117414157133615882380),(1564,70427603630808318149271692),(1565,139102986313901),(1566,7637771781922016583734),(1567,601707171482019217629267410998),(1568,1121529913046163637),(1569,1085497266528559277),(1570,10551947455322220896270),(1571,16710893592),(1572,12214599737),(1573,1058470170803470504),(1574,129207784579274),(1575,139104597410011),(1576,981872140075745370),(1577,1040455772025569414),(1578,29231460130434678420066483311014796621824894640134),(1579,114363102011527),(1580,1630362445917470779),(1581,9298140884736309698590),(1582,139102919475354),(1583,9150666051479267623085),(1584,28521611278),(1585,1135026963468754974),(1586,12765561280206010277919),(1587,121509927673995),(1588,1035914782559559695),(1589,6862837367098044964922),(1590,1058472916629209118),(1591,8855364996965891448886),(1592,15772295338),(1593,927841589400092687),(1594,1139531115805499549),(1595,76170960693846115024601184),(1596,8855256877040266960950),(1597,13208386729564038815782),(1598,1058466322848104590),(1599,9298086833846011830353),(1600,9150666051479267508390),(1601,9298276032309361516649),(1602,1035890043547951183),(1603,806238351946498182),(1604,1085493967993495686),(1605,1139547061408899291),(1607,1116991675178483832),(1608,13355924648408021327914),(1609,132506722107533),(1610,9335169527061702738093),(1611,124806650757288),(1612,98967590600871),(1613,9335038905074752634913),(1614,9150404784419448447030),(1615,1012654900665982928595003260938),(1616,990912328102273181),(1617,9335169527061367193780),(1618,1139547061408465076),(1619,120410617364555),(1620,1139547611231699154),(1621,175929444237344),(1622,175929981067296),(1623,133605361016971),(1624,270233571908829198),(1625,87421308977176),(1627,1053941280395296874),(1628,98967590625448),(1629,927840490828922958),(1630,1035941176207327271),(1631,8043618172539943247899),(1632,13892722823),(1633,9187564043226314096808),(1634,1139547611231748280),(1635,8486484121854260568154),(1636,981897975645864011),(1637,1053944579600334891),(1638,130306021081230),(1639,8043483057952845250653),(1640,98967590600800),(1641,702614324535320603),(1642,927827290380279867),(1643,8486186851288941322263),(1644,856711332602670283501880361034),(1645,3357573156885045174286),(1646,102264782405665),(1647,1035926881885814886),(1648,132506923581620),(1649,1630433370859986986),(1650,3948013091777675517969),(1651,9297870635223159668766),(1652,8043600154838469697559),(1653,1117019163639873575),(1654,1085494517682217105),(1655,8043708259925788049435),(1656,50180385245267462592221979176201240582),(1657,8043618172539877081231),(1658,6863008549520195027115),(1659,128652524994593),(1660,41875428490876228158385511650449162254),(1661,113260301647887),(1662,355805263430934550),(1663,6936696433977169445009),(1664,8117414156033902870561),(1665,1116992773749678110),(1666,1117024661197946937),(1667,131953811923116),(1668,136347495178269),(1669,62265509529822132948951066),(1670,72543223797119520225738892),(1671,1139547611231649965),(1672,11806479223651947700256),(1673,8744693534779314937998),(1674,6789108968389117878408),(1675,113259361976353),(1676,120410416062603),(1677,122408351372412926619615298),(1678,1080977170870697999),(1679,11143175551487534530598),(1680,123315045737123898500644930),(1681,15772434475),(1683,106390084321065885076029457),(1684,1058466873409659027),(1685,1058466322915647623),(1686,7748434236364347834515),(1687,117570471193471488694116358),(1688,1121530463808970936),(1689,1121529913650462901),(1690,139103993192618),(1691,132506923425962),(1692,132506923524266),(1693,117570471175457090184601610),(1694,9335137998015349203089),(1695,1139547611231649980),(1696,8276094666767776804783862839787552),(1697,1121528814205984849),(1698,767614100285683726121861111835),(1699,1010197761372883686390122430496),(1700,262474119626695491017844785186),(1701,4125806661722910743014263376384913609589063714),(1702,14942159955973921456143),(1703,960732748074450556284108587042),(1704,1116979579207491614),(1705,70371495903257),(1706,1094503366204514451),(1707,381),(1708,491576),(1709,576519580202524698),(1710,1414189110893436978),(1711,72845455256526777952116878),(1712,1094496219311980698),(1713,136349106503713),(1714,2515318405289453939229558491676706),(1715,1139547611231387805),(1717,936862535235256395),(1718,8276139231400080858972935762116627),(1719,487304290122605574901487157182466651111458),(1720,10551947481162623221791),(1721,1116992773615460380),(1722,936862535503691847),(1723,1441222253194059808),(1724,66497856824778177679360139),(1725,981871586695659553),(1726,1612345298024603689),(1727,1121528813870096557),(1728,122407096840658888262115343),(1729,1121528812259319953),(1730,136905372786864),(1731,128653464518689),(1732,1085466478256726161),(1733,4722722300228375150609),(1734,9298140877039728304144),(1735,1094503917570711699),(1736,1094501717876883664),(1737,1139544312562639036),(1738,1441254145541513272),(1739,576529478961291319),(1740,206716776947813),(1741,119857371365409),(1742,1360120626530181134),(1743,235304078770208),(1745,1139544860908814445),(1746,76472675437228434505547921),(1747,2535548817784198423396314847182882),(1748,413),(1749,9297978721614216740896),(1750,8117288054694580748433),(1751,39216688545572549826014866463673000076),(1752,55617266144289887205113992),(1753,76472675473257231524511897),(1754,8080601732130087682126),(1755,1117021362931564587),(1756,8634112156672665083962),(1757,1360145918250672183),(1758,432),(1759,8486484144393913065499),(1760,132506923425990),(1761,133605360787591),(1762,1117005969499996217),(1763,9150404814659709632569),(1764,1139514620849135674),(1765,1139540462795194525),(1766,1080962878159519856),(1767,287),(1768,9187564045975429071030),(1769,16309248209),(1770,12765556771658043711519),(1771,9298212975316300472413),(1772,122407096840672632358789126),(1773,936862535504150543),(1774,38689315873739144752783377),(1775,1139547611097522384),(1776,138544908034080),(1777,13208386729564038815799),(1778,111829881506892948152139803),(1779,74962256293718160368271494),(1780,1080992565912535083),(1781,708177872841491411418101317646),(1782,927843788423381007),(1783,138550948134944),(1784,321),(1787,981897978128842767),(1788,9298240005716868702286),(1793,9335137998015013798060),(1794,8154226577188200743051),(1795,9298140900131283918875),(1796,1085494517749637296),(1798,124806851911818),(1799,127007486197841),(1802,1117024664487215311),(1803,1135035761441079339),(1805,1058470170803527819),(1809,136353536204871),(1811,1040455771018895529),(1812,8670987639219748421766),(1814,138550747037726),(1815,133605360918667),(1816,435805674616520401644369838214),(1817,128103306305670),(1818,175929444204576),(1819,1837511533753065478),(1820,11584825526706189361181),(1822,3948013102774603743263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2924e4ca090149 0x8c39044f389e6 0x277662080a48e43 0x115a4f6cc3f0149) (w 0x8c39544578aaa 0x1cb6011872c8e57 0x292164c2c90149 0x30d4052495792ae)) (q (w 0x1f2601187c893f7 0x22d231ac6350149 0x8c24348b58046 0x27f62aa8c94890f) (w 0x328a504ca190149 0x15546524a198aaa 0x28ae66280a4944f 0x2924bec97d0149))) (q (q (w 0x8c4634a2d995e 0x244e48980a4918f 0x18a2524cb4d0149 0x8c46946298046) (w 0x1606011858091a7 0x292534cd3f0149 0x2ae40524a6b9ace 0x240601189009503)) (q (w 0x2920fbc02303ed 0x8c5db4a8b981a 0x2a960118d9e952b 0x26ea55ac0231b31) (w 0x8c48f49bb8046 0x1236011848c923f 0x35da494c0231251 0x8c6c54ab98046)))) (q (q (q (w 0x253e011894e957f 0x26224adc02312b5 0x8c4c749898046 0x2b1e71780a4931f) (w 0x29225dc0230975 0x2e4c05246998d32 0xa4e011829295a3 0x292a57ac5551755)) (q (w 0x15546454a4b8046 0x23062aa88c095f7 0x2a0a3efc5550fbd 0x15543b84a838aaa) (w 0xe601180388ee3 0x1b6246bc8d70149 0x9c05246d98046 0x18e60118638804f))) (q (q (w 0x292468c8d10149 0x8c242415382a6 0x8a60118228890b 0x13c2579c02315e5) (w 0x32a405244f18046 0x2c065d180a495fb 0x17f2582c0231721 0x8c5ed45fd8046)) (q (w 0x26f601189bc961f 0x1cda0dec0230379 0x26a405247378046 0x1a1e01186869353) (w 0x2924b5c02312d5 0x8c3884335866a 0x2c4e0118ba88e23 0x2922aac55515b5))))) (q (q (q (q (w 0x8c238430d861a 0x8c37d4471814a 0x154601185508df7 0x2a9a56dcbc30149) (w 0x343c0524aa78046 0x1e601180789643 0x2920e1c1c30149 0x162c0524b259ac2)) (q (w 0x2d0669980a48b17 0x2d223e5c0230f95 0x8c60a4b498046 0x2d660118d40969b) (w 0x2925afcd550149 0x8c52d42af855e 0x29be53780a494b7 0x2924f5c02313d5))) (q (q (w 0x364c0524b439686 0x2dee0118d5296cf 0x377200bc023002d 0x36440524b918046) (w 0x2e560118d5a9727 0x292498c9310149 0x2f1c0524b9b9b1e 0x2ea60118d469747)) (q (w 0x237221dc43b0149 0x8c34048dd8046 0x2eae6e980a48d03 0x365a5d8c02318a9) (w 0x3640524bb78046 0x2ee66e180a481b3 0x4e2071c02301c5 0x8c32a41398046)))) (q (q (q (w 0x8e01183e68cab 0x2921f3c6950149 0xcfc4ea40a58f5a 0xbe417b85eb0d2b) (w 0x238c40547ad8cd6 0x261e0ef898691c7 0x166a5e1c49f1921 0xbec3e54bc78af2)) (q (w 0x2f6e4e98bc497af 0x189a5fdc05d1af1 0x20bc313c6d3093e 0x331c27f4c09905a) (w 0x30363698a0b0e22 0x16da60ac3430b65 0x1cac4034c2192a6 0x25fc62c4c359012))) (q (q (w 0x1bea61fc7a70f52 0x17ec14b8d5d058e 0x5cc0c64c419b7a 0x135c63d4c55986e) (w 0x1504567853e98f7 0x322e4db8838959f 0x20244038de30fc9 0x8960ea8224991b)) (q (w 0x208264ac7030b09 0x17743ff4821880a 0x329640588031947 0xbec654c29b0b69) (w 0x32d614d8b48995f 0x30ba662c9db0ff5 0x343e3f68cc788ce 0x34960dd836b0f31)))))) (q (q (q (q (q (w 0x34ce3bd87ed1a1e 0x34fe3bd89db0fd9 0xfd46a0c5dd0fd1 0xf245cc87f5086a) (w 0x1fb42e28531079e 0x354e19d85809a8f 0x2c4c3f54d479a8e 0x7246998d471aab)) (q (w 0x1dec21f875b0fda 0x1d6c3f681c9198a 0xfea0e4c77b087e 0x1fa439c8391187a) (w 0x33161ff85dd081e 0x1c846628afb0fe9 0x11b43fd87eb13ee 0x34cc3bd8c2f08ea))) (q (q (w 0x1fb43bd8d250392 0x1ba42bb841093ef 0x1fd46d488b112ea 0x73c69f87fb123a) (w 0x1fe44fb87f10fda 0x7263bd8d330392 0x7243bd89730fc9 0x245455241c98fda)) (q (w 0x1fd2552ca3d13ef 0x7142c04cc58bba 0x2ebc1e5818d0676 0x7240af87ed08f6) (w 0x34ce0e287ec9a4b 0x30f469fc12b0171 0x1ce40378c370322 0x1fd451e8a5d0fd2)))) (q (q (q (w 0xffc2338bff123a 0x1c4c46a8c2f0ff6 0x1fe461489151a66 0x1e643f681c9087e) (w 0xf5c5834a5d8fd6 0xd6c23f85c51706 0x6fc6d581c90882 0x34943f58a5d0eb6)) (q (w 0x343a1ebc7990fda 0x29763cc87ed038a 0x10bc396849d1c29 0x275419f85f30cee) (w 0x22c451e87f10fd2 0x1f9c3d987ef0fea 0x36a435586610fca 0xc0c1cf87ed185e))) (q (q (w 0x2ffe3fc8597060e 0x102c33b88c513a9 0x15641a587ea918b 0xcfc4948321028a) (w 0x3dc3cb42498492 0x100447387e900ea 0x17cc353867708ee 0x27e43f982490c3e)) (q (w 0x15e43fd88c50fea 0xc0c18385770af6 0x1ecc3f7859f0b32 0x1f940e481750fce) (w 0x17e438586610ff2 0x17ec0a689a31852 0xffc3698a0b1b7a 0x36a4355870d185e))))) (q (q (q (q (w 0x9263f68799038a 0x286a1a5c5971789 0x1fec25b872d1216 0x19dc6908875085e) (w 0x1fbc30d85f30d9a 0x1c2c3f687e70f66 0x2ffc34a853b1b52 0xd2c2de8303060e)) (q (w 0xffc12484d5073e 0x1aac0e2870d185e 0x1fb43fc8da90cc2 0x29741eb87e50f32) (w 0xffc2ee89468493 0x23421a5c7ed0e42 0x7543f643d7878a 0x73c3f644778eb6))) (q (q (w 0x2e403281068ab3 0x11fc3bd461b8362 0x24bc3da46958ab2 0x2bc04880951806) (w 0x5e2353cb23015f 0x4c2353c6a702fe 0xd7c0838c23046a 0x1a9c0c88b3b06ba)) (q (w 0x5e2353c0af016e 0x19408381b10302 0xb4a057c0af0d4e 0x41c09885c3046a) (w 0x186c032817d0302 0x2be05780bf0172 0x300c3da80e51b59 0x2be0578091012a)))) (q (q (q (w 0x300c6d28db31845 0x41e057803b007e 0x5f634a81b30902 0x5f40c0c5590ef5) (w 0x75c3f6417d88ee 0x5f60be82d38e72 0x15660c081b31671 0x1ef230dc1b31645)) (q (w 0x11ac2f287f3079e 0x5440aa87eb078a 0xdac3f283430c36 0x1fb420c87f50902) (w 0x15641ff83d1016e 0x6040be87fb0366 0x24404a87b48ab3 0x60468a87b48c37))) (q (q (w 0x15640d98131005a 0x15c52e81888263 0x6cc098809100ca 0x1202098c5590302) (w 0x156409880e50c36 0x106468341318302 0x1ab22acc0b70172 0x261c0c48b930132)) (q (w 0x156430d814f111e 0x1bc2c988950902 0x1fec0d9843f0ff2 0x4a417a818102fa) (w 0x15ca094c131025a 0xd8a096c0dd01b6 0xedc1ec413184e2 0x1fac07282790f6a))))))) (q (q (q (q (q (q (w 0x119c2358189031a 0x6040be87fb0366 0x39401381888ab3 0x22fc240861b1226) (w 0x5f43fd81b30676 0x164039417d8302 0x6cc0c380e50f6a 0x2640be40738302)) (q (w 0x1564039817d8902 0x5f2039c7f90fda 0x3a422a818908ce 0x6040d980731846) (w 0x300c24040738ff2 0xfc01d818100e6 0x4a405580b10166 0xb3c18a4073887e))) (q (q (w 0x12046018b228157 0x4a401d81810366 0x1a1a039c2d300e6 0x15ca058c5170746) (w 0x1cc23b40b38522 0x5f61da88d08253 0x22d20c0c3b51941 0x11e459042cf88d6)) (q (w 0x17141eb8ae685a7 0x158218ac53308f2 0x1684536447785be 0x1714138854d08f2) (w 0xc5457d853308f2 0x12066848790862b 0x156610283591431 0x310a30dc075123d)))) (q (q (q (w 0xd7c29981cb0832 0x19c56280bc8d0f 0x19e29982890122 0x1a563be81cf1005) (w 0xdac130807104f9 0x29fc24581b300ce 0x14cc34381cb0512 0x1c623f838880cf)) (q (w 0x804661406780ce 0x203c6dd886884c3 0x1a1e36286d284fb 0x1c0c36884e90b09) (w 0xbdc17c861f0be6 0x1edc353cbc509d3 0x98c2d4853b100a 0x5344d186c300ce))) (q (q (w 0x13a416f8b6c8d9b 0x15dc2b081eb178a 0x14ec36683590b82 0x19c29982630b52) (w 0x1b360a689a30d86 0x17142e085a114f1 0x14cc3668db906b2 0xd66255869d0b2a)) (q (w 0x15645d2833b0f95 0x1da2366c53313fa 0x2f1417d86d1887e 0x19c16e86cd06b2) (w 0x1e241a0898886b3 0xfcc27446cd9b7e 0x7a4121883b13e2 0x284419082fd0276))))) (q (q (q (q (w 0x16a429d83410e6e 0xa6c255806704c6 0x1b0c6de85fb0cd6 0xd64366814d1346) (w 0x1e2a1f9c31500e2 0x1a742474737893e 0x123e29985c10aee 0x27c417e873709d1)) (q (w 0x123c19d826d0f96 0x1b341f987770f0e 0xa6c0a686c31346 0x16a429d84ab06b2) (w 0xc54038806704c6 0x15dc58e826086b3 0xfce29985c113fa 0x1f2a247cc710959))) (q (q (w 0x123c4f88db705fa 0x35fc1368ae70642 0xc5c14d83f30676 0x17ec1ac806705ba) (w 0xc860a689a31b7a 0x13ac6bf8ad70959 0x97c401426184c2 0x166c2bb85bf08ce)) (q (w 0x199433488a3122a 0x13544078ba506ea 0x334c41c43f38a9a 0xffc19083f2891f) (w 0x27f419d827115ce 0x19c1ac82610ab2 0x1602130c2dd0a66 0x1aac12f406780ce)))) (q (q (q (w 0xd662bb85bc8643 0x171418a89af004d 0x14cc033833b1412 0x171418a8b4304c2) (w 0x98429980670676 0x1fac5a6879880cf 0x1b406042618fca 0x1dbc0d043158512)) (q (w 0x14ce08989e687e7 0x153603a8af31b79 0x156642581cf0f11 0x32ac33389910a7d) (w 0x268446b89128ccf 0x175419a86348d9b 0x78405c43358d9a 0x10f451b802b00fa))) (q (q (w 0x52c0ce80ed00ea 0x59430787990252 0xf5421f819f0d56 0x57c0b489ed079a) (w 0x4a440689130266 0x11e423386cd084a 0x12a203ec3350fda 0x109421e8397076a)) (q (w 0x1e620b2c8d100fa 0x3b409481170c32 0x1094230813302ca 0x1fd441087ec82cb) (w 0x1fa41cc84c50a96 0xe1c1e28b99075e 0x5943da80d7087a 0x234423083a100be)))))) (q (q (q (q (q (w 0x1f603e84250252 0x30ba059c5770165 0x1f43f684670252 0x346461687b480fb) (w 0xebc0e4847b155e 0x117c0ac87b482cb 0x27cc55784350e9a 0x72423d83af0826)) (q (w 0xf563678874866b 0x228c2cc839f0ce6 0x30bc0a6872108e6 0x12dc4ca87f9193a) (w 0x1fb409487e70fde 0x1fd2262c4ad0fea 0x369c1bb4335866a 0x8ac33986cf10ea))) (q (q (w 0x32742c98599073e 0x1f9c3d987ef08e6 0x1fa239bc7f90fda 0x2b6448e474d8b76) (w 0x1d3420287f50a62 0x119c256846b0ff6 0x1fb4617872107fe 0x2fcc57d476f8252)) (q (w 0x1ef426287fa8f7b 0x1c841ff8c2f08ce 0x1fb409485dd0fea 0xb0c32d48218fd6) (w 0x32ac45282690456 0x19ac20287231c6a 0x28f435889910d6e 0x286c410874c8cb7)))) (q (q (q (w 0x1274542849d0886 0x18b4219842f0abe 0x7240ba87e70fde 0x1fb461787fb0886) (w 0x10ce0a689a30252 0x10cc20587bd0fe9 0x1fb4094872107fe 0x10ce0e487fb08fe)) (q (w 0x922316c133154d 0x72423f81df020e 0x24743fa41078882 0x1c840838739081e) (w 0x72423f87ed0252 0x268c2228bdc820f 0x5344b5840d08d2 0x1fbc50d8721185e))) (q (q (w 0x9263f981290fce 0x1fc0cd895f116d 0x9242dd87e9080e 0x92609484ad1996) (w 0x12641ff869f0fe9 0x275433489150336 0x283c2e28c230676 0x11fc094852b171a)) (q (w 0x9262ca87fb0492 0xd74611828b0695 0x1fd41c485310b8a 0x11fc3f68129080a) (w 0x286c4b5434b8392 0xec43f98ccb0ede 0x332c313440d8742 0x1fc428a852b0fe6))))) (q (q (q (q (w 0x1fa4206893b07b2 0x1ce403783ff0696 0x10cc3f581070492 0x1fb43fd81c908fe) (w 0x41e3f681290e42 0x4a43d987ef0cb5 0x111427e4249862e 0x30bc5d08a170e5a)) (q (w 0x15dc0948d470fd6 0x24ec50d87f30a2a 0x1fd457b82490fd2 0xf240ba87ed143e) (w 0xd6c2e2852b079e 0x1fec0e4847f020e 0x2cb424f8736820f 0x16641cf83850d26))) (q (q (w 0x1fbc39087f91146 0x11cc0a689a30fce 0x1fb43898c9d185e 0x2cbc63c42498252) (w 0x127412487f30942 0xe1435d8693165a 0x268c2cc839f1a36 0x1c843f584731146)) (q (w 0x32743898c2f029a 0x4a43f387ef0ff2 0x3502124c1070fda 0x41c38987eb02ca) (w 0x1fb4094872107fe 0x2cbc2628a1a82cb 0x1fb438987eb093a 0x5943fa8129020e)))) (q (q (q (w 0x13145b287f08697 0x1b0c12485950fe6 0x2e8450b814d1346 0x1a4c68d86cf0696) (w 0xcd43f48401070a 0x1c8438987eb02ca 0x4a461784730fde 0x9263f381070fda)) (q (w 0x9241da852707b1 0x1fa4203873900de 0xffc0b287f5066a 0x30bc39087eb08ce) (w 0x1fb40e481290e26 0xb2c1594107820e 0x1fa466287ec82cb 0x268c0a641c98252))) (q (q (w 0x4c0eb89368493 0xcd619f8d4a8567 0x1fb21a5c9611741 0xe1608c876514ee) (w 0xdd2206c7d310a5 0x145c313443385fa 0x11ce34486d2888b 0x28e224cc33b1ab1)) (q (w 0x46c3ef44c588ce 0x1aee20785408d27 0x24c319c633126d 0x10541fb473791e2) (w 0xbd45e2474d8126 0x15402f81888edf 0x1ef60ef8a6480ab 0x11323efc4671169)))))))) (q (q (q (q (q (q (q (w 0x21d661488218d42 0x1560d980550915 0x127c0a6829b180d 0x223e37886830f72) (w 0x2f123a6c3b30e99 0x314c44748959a06 0x7d43da836b0ae2 0x22de1268638911f)) (q (w 0x632462c42d004d 0x2312035c06b1c0a 0xb8c5e248e788f6 0x251e1b487e6923b) (w 0x6f4411843f0ebd 0x9344b5495f8466 0x26863fe838106fa 0x303c4f3c36b0f39))) (q (q (w 0xdec61489a10d16 0x257a4f6c81306fa 0x105c39e88f100f6 0x13ac4afc79d0a96) (w 0x2e8450b8be30a2a 0x2322508c4f913da 0x208c17e895f09aa 0x285c5f185151422)) (q (w 0xdac27c89ed1742 0xeec4f9495f9342 0xe044ff49ed8722 0x11cc60749f386fe) (w 0xdfc1be8dd488e7 0xdf41bd847293ff 0x20741c88dc088e7 0x11cc4094a1192be)))) (q (q (q (w 0x279c508ca111473 0x3384102851094bb 0x257c40e84a70a4e 0x2efc433495f94ba) (w 0x9244f94a5d8a4a 0x1ff24afc95f0493 0x28443ce895f06d6 0x92612487fc92bf)) (q (w 0xdec10986870985 0x257c343c81b0702 0xd6c160897492bf 0x27ce40f8a090676) (w 0xa14175819713cd 0x71440b49e785fa 0x208c119836b0f3a 0x29c428a882513e6))) (q (q (w 0xdf43698a0b09fa 0x27ce4af881f0702 0xcec30f82f91ab1 0x16545d685c10e06) (w 0x15dc1c187bb1032 0x268c2b282950e5a 0x20941bf8381029a 0xbf44da8d588707)) (q (w 0x145441283831046 0x282c12384fd14e2 0x1cb4369896b0aee 0xdfc1c0837d13e6) (w 0xb021c1c95f103e 0x119c11d881508fa 0x8cc2bb86a10b86 0xe041be872d1852))))) (q (q (q (q (w 0x1cb211dc82306fe 0xb061bf83810af2 0xb0441284990475 0x2b7211dc82305fa) (w 0x198421f875f184a 0xdac4af881f1b52 0x9945fe423b8476 0x19344f38e348583)) (q (w 0x2a8c364866b0c7a 0x207c1c0837b0426 0x166a381c2fd12be 0x1354163853f1152) (w 0x82410589a90bd6 0x257c40f87bb1032 0x8bc11880be8ebf 0x135439e89a916d2))) (q (q (w 0x150429f83ff014e 0xa1432580751322 0x257c40f82dd13ce 0x1e3c28a81b3094e) (w 0x17b2118c7031036 0x17d437482e715be 0x1d7c1188637115e 0x1e3c12985150c56)) (q (w 0x1eec40c824304ca 0x207c18b80030002 0x1c0c40d82fd12be 0x15dc2ce4001903a) (w 0x129c17382910ae2 0x167a001c5f51146 0xc10489a909aa 0x8c631b80039146)))) (q (q (q (w 0x1cf2325c8a30b3d 0x150c1ff80a7017e 0x23fc11c864b0dda 0x1d44d48c8109aa) (w 0x8c414082830412 0xbf44af881f0002 0x208c381881b094e 0x1992000c1b3103a)) (q (w 0xbf400083730006 0x207441187031036 0x32e2000c5950466 0x14fc28a878f04ae) (w 0x129c4ee84d509de 0x29e6918bee8007 0x208c00189a90412 0x207c6d486e90002))) (q (q (w 0x1a1c40e84a712be 0x205a000c3830476 0xdec36986891106 0x257c001c81f06fa) (w 0x8e600082488463 0x1a1c11dc4a70b75 0x8e4118881305ba 0x600089a1103a)) (q (w 0x1952118c34b13fd 0x1ff43bf824d0682 0x58c0b4815d0916 0x67211cc81d0266) (w 0x172c03a824994b6 0xdb43ce81c5079a 0x233451484670266 0x109440b80010fce)))))) (q (q (q (q (q (w 0x1fda1a5c0031026 0xc2c32f83bd0472 0xc409834b16be 0xe00087e7084a) (w 0xef44b78c670fed 0x4cc5a54239884a 0x1e740e2837d06f6 0x8e44098913102e)) (q (w 0x362405d4239958e 0xac1e283cb0e7a 0x204c2ea89c90e1e 0x46c18584a9087a) (w 0x43f38bb9166a 0x2344001879d102e 0x5f421284610266 0x2e641e28c2a8697))) (q (q (w 0x45456889ad087a 0x5f41a5865f16be 0xc00087e711a2 0x1dfa001c239084a) (w 0x59c0ac87fd1142 0xd2e23388171226 0x244c1b4847b02d5 0xc11c80010fce)) (q (w 0x1f9c1b680030696 0x44a340038002 0xdb4118879c82d7 0x43f3816b0ffa) (w 0x1f9a001c003102a 0x2e820b5c00106da 0xc1bf8381045a 0x8c61a08e38845b)))) (q (q (q (w 0x2074409887d1029 0x1ff44d0847313fe 0x12ac5d0896106d2 0x1f9c0b5879d0006) (w 0x1d407b42398002 0xdfc1be84390697 0x205c0b5879d038a 0x1dbc17943738472)) (q (w 0xc03a89e50992 0x205c0b5879d038a 0x2eba001c0010fce 0x2a640ce877f0266) (w 0x8b42fc82910006 0x5ac3ce81c5176a 0xdcc40a83bb102e 0x119c70784868007))) (q (q (w 0x10dc51488cd0266 0x1e740e2800301da 0xeec11c881702d6 0x205443e8373102a) (w 0x1e7451c87fd06e6 0x43f3836902d6 0x20741b489a08007 0x600180010fce)) (q (w 0x2da2001c3cf1159 0x5ae2538203054e 0x5ac62582190561 0x6720b5c4a71352) (w 0x20e04182198286 0x8b600080ef193d 0x153a11cc0271601 0x145438843738832))))) (q (q (q (q (w 0x94138828e86f7 0x1e8c07a8618804b 0x7045e2437d8eca 0x67444683788383) (w 0xeec6268d2a86ff 0xe0e48b819e8703 0x32f2239c3b5175d 0xeec3fb448798d2)) (q (w 0x13be20b8c568993 0x16c2325cdab0fd9 0x16c623587791222 0x1fd43a581d70465) (w 0x454520465f90ee 0x1bb62538a848d0f 0x1c0e30b88c910a5 0x11ac2068be70ff5))) (q (q (w 0x2f9c3f540398072 0xe63818039108a 0x6cc4428b8f0a9d 0x22b434d83a10072) (w 0x129c24d892d0a4e 0x13ca01cc86f09aa 0xcac4c644f38b42 0x24b401c85250b8a)) (q (w 0x106c21288c509e6 0x126c10e80290436 0x3dc43784bd087a 0x129c0048397034a) (w 0x185c2ed88528053 0x144434e8c5e8073 0xf9c0f882af0d32 0x14ac45683b10772)))) (q (q (q (w 0xa425386ed0936 0x13ce214885c834b 0x1a761588b3d02d5 0x1a744fd82031bcd) (w 0xa427984a70792 0x149c58d83c91c36 0x1a7601484f3094e 0x342c30088dd1791)) (q (w 0x8fc68080bb0812 0x3c1b1816b1c4e 0x31b425389e913f6 0x8fe47088bc82d7) (w 0xd3c36e808d050e 0x28fc16c8d0117f6 0x32042b882090aee 0x31b40b58203054e))) (q (q (w 0x2c94293869d06da 0x22b41e78bb300a6 0x174030825904b6 0x90c01484f303e2) (w 0x3a029c4a70936 0x1862538ab71502 0x184629843512f9 0xa4006825904b6)) (q (w 0x69402984a70936 0x87c1008cf480c3 0x3642ba89a90556 0x7c421482af0d32) (w 0x126c014805300c2 0x1752029c1a5094e 0x14c5168913190e 0x14e25380290936))))))) (q (q (q (q (q (q (w 0x19846558d050f95 0x37145e240619b52 0x24743f7822881b3 0x1234046828503ce) (w 0x436989431b7a 0x1bbc20287ec82d7 0xada0d2c7f90fe2 0x69606c81a50466)) (q (w 0x21da101c36b0f55 0x9663fa821f8466 0xdac40541a5834a 0xabe1b588e28557) (w 0x17ca15bc1db17c9 0x13ce0008ba916f6 0x40bd8d810295 0x1b7621f876c8d3b))) (q (q (w 0x1b3226ec4dd0b31 0x2c2c55947038952 0x20c69d856a8e7b 0x1c8461785f90802) (w 0x3382200c0011852 0xf341ca473d8e7a 0xe5c25e475f804e 0x3852014c0290066)) (q (w 0x5a43544033887e 0x198459b44bd82ce 0x1dfe3d5819d0c1e 0x6e23cec8e30f95) (w 0x1eee0ac816102ce 0x12a446683cd0b95 0x36c06b85d50d5a 0x1eec51a40d781ba)))) (q (q (q (w 0x172e0e2820281b7 0x213a3ddc06f08a9 0x213a3f3c3ff04be 0x19243bf47f78976) (w 0x36e21380da8eff 0x2bca3fec49f10d9 0x40d981b100ea 0x77404c81b09027)) (q (w 0x76415789d483bb 0x153440542af8366 0x1984157836b0362 0x216c3ea80c31b52) (w 0xdb400087f50202 0xdb421f8258855f 0xabe157814f063a 0x2c5a18ec11300a5))) (q (q (w 0x6cc53b48158836 0x1db40a781130362 0x205e1b687f5055e 0xc5c3c681c70f39) (w 0x1db41b687f505f6 0x256427941c7855e 0x71c2a68816855f 0x1f54061836d0fea)) (q (w 0x71e155800110b6 0x2e42155c33b0db1 0x2c3464844f38002 0xaac534454d8746) (w 0x67c3bc846710f2 0x3d40a5860f0d56 0x34b20dfc6dd037e 0x44df42ab8852))))) (q (q (q (q (w 0x17a600085e88f3b 0x17ba002c0010009 0x42f845ef8002 0x19ce00086728be3) (w 0x19da40bc00112a9 0x42f146778002 0x179e00085e68bc7 0x305a40cc0011839)) (q (w 0x41fe481b8002 0x20760008d1a87fb 0x348240fc00119e1 0x46a648238002) (w 0x21be0008d3a904b 0x34ba273c00109cd 0x415248838002 0x22360008dd8854b))) (q (q (w 0x8a2451c001131d 0x45b042298002 0x7e000801e9153 0x2422456c0011379) (w 0x438048bd8002 0x23160008b588e03 0x2ea200bc001002d 0x434048dd8002)) (q (w 0x23860008bb08d03 0x369a320c0010c81 0x42b548e38002 0x600084e08ad7) (w 0x1fd4270c2fb0db9 0x1adc335837506d2 0xcec1ad88df033e 0x1b746638a688dbb)))) (q (q (q (w 0x1b76389844310f2 0x67a25ec4bd1225 0x1824355812102ee 0x1b640da86130c1e) (w 0x4860e282fb01ea 0x21e423c8d1d04a1 0x10f44938831070e 0x10fc0878d05146e)) (q (w 0x57c3c681210eda 0x64c0e289130266 0x10941b487f5109e 0x213a090c4bd0406) (w 0xda412c41778b96 0x213c09088410dba 0x2cc2da412182ee 0x64c65f40b38b7a))) (q (q (w 0x80e1028272836b 0x2c4a079c53b01e5 0x64c68541bb8376 0x12f62168a7a84e7) (w 0x2d222e5c43f0fed 0x36744ea4609853e 0x18f436ec19d0c27 0x30a46de85f90cd6)) (q (w 0x1ea42a887488fef 0x34641a7858091bf 0x40e081809b11e2 0x23fe1de841307f1) (w 0x1eaa081c3690206 0x24460b1890992ea 0x4cc2a889750e95 0x25d40dc45519222)))))) (q (q (q (q (q (w 0x122c1a781630206 0xdb4245491182c6 0x24261a78908922f 0x202c3c685fd0e95) (w 0x24c04d890912ea 0xd3c48b810300ea 0x17f609b89288207 0x346448881031289)) (q (w 0x11e4231410386d2 0x1542484c103077a 0x104c20a8ac50676 0xef42458a33199a) (w 0x15c0ae810306da 0x304c3fd41039212 0x15463fa87f30fca 0x177e3d885df0ee9))) (q (q (w 0x1fcc4048d1110e1 0x28ec1fa490990e6 0x119421a8945077a 0x183c19043f5877a) (w 0xef4666850e8643 0x24461fa805700ba 0x23fe1fa805711fd 0xfd40b489110e05)) (q (w 0x11e42e247038206 0xc943fd85150676 0x332c59487e518b2 0x5740998a1b0fe6) (w 0x2e8450b8dbd0bf6 0x244408183f502d2 0x136471b872a922f 0x1edc64682130be2)))) (q (q (q (w 0x24b665a880b100e 0x207c17f843f10e1 0x84c14d8989068a 0x218c404878b0ed6) (w 0x3d449687d110b2 0x67400c891701f2 0x18f432685fb0d86 0x36f40a686190bf2)) (q (w 0x10c1ed87031852 0x244447f815d0266 0xd1608183f502d2 0x1ea43cd8cb50d99) (w 0xbb248bc4a90f32 0x84c4968945853a 0x6844038809010e 0x1b0c6de864d07e6))) (q (q (w 0x65c27841a1829a 0x1c0c6de863d0342 0x23fc48b83450252 0x40c02183db1222) (w 0xfd40b181690266 0xef41fa80571462 0x10c6948e288087 0x40e616804303ea)) (q (w 0x22120cbc42508c1 0x71442a41a18076 0x1adc38643458f62 0x1d4463f8681077b) (w 0x10e21f9c7e110c2 0x109467c43f58836 0x381c3ed44398836 0xe5c5e9470392ce))))) (q (q (q (q (w 0x23fe43589630fb7 0x1c0c5cc8b9d08b9 0x1ec41a2808d0872 0x20dc1b48a7906da) (w 0x15ba488c38701a6 0xd1404684390b42 0x34c41b836d0f62 0x12dc25483691222)) (q (w 0x38b221cc53b11fe 0x10943508847168a 0x10e421e8c290836 0x34c41b811b10e6) (w 0x381a21cc3691022 0x20dc21e85ab084a 0xd143d8836901a6 0x1f8a08dc11b06da))) (q (q (w 0xfcc20c85350d3e 0x46c21a884310aa 0x34c1b687b1068a 0x1fc141411b8872) (w 0x149c1a3852887e7 0xf345e043478826 0xd3418385ea8873 0x19845be8581178a)) (q (w 0x71442745299b52 0xb8430c456f8f56 0x178c2f548ff918e 0x40608082b69223) (w 0x1e6a48bc1c50f55 0x325c62541c5838a 0x251e20280e2925b 0xc844724955811a)))) (q (q (q (w 0x2f843fa432188d6 0x258621f875492bf 0x15aa4b3c6ab1479 0x24540418a8f10de) (w 0x11ac3f088610bf2 0x25f61ae8a1e92df 0x23f22edc4670bb5 0x3bc2f748fd8516)) (q (w 0x8a435b8a3c931f 0x8a435b49a1811a 0x18162f386049353 0x12322e7c46b0b9d) (w 0x12d42f549ad81ea 0x91412585610bc6 0x139a4dac1e90536 0xc8c49482450496))) (q (q (w 0x7e2273cdbd0bf6 0x179c33d49bd904a 0x99e133851e937f 0x2a7228fc1450d5d) (w 0x2e5442649c9821e 0x27a614d86fa93cf 0xbfe17f8d490ac1 0x200a0bec47b02f9)) (q (w 0x27ea1b2c84d06ca 0x21524f9c1f503e6 0xe3a4fdc75103ae 0xe7416382650c46) (w 0x82c46485bd1ab2 0xa1414182fd03ce 0x1c2c31e83e9156a 0x30a46d48dbd0d16))))))))) (q (q (q (q (q (q (q (q (w 0xb1e03a8015123e 0x152c1c7c52709e1 0x13541ff840909a2 0x1d417e88c9058e) (w 0x36f431e8031005e 0xdac6b181291a2e 0x25404e843f06da 0x152e216843c858f)) (q (w 0x27ec23f84990b85 0xbf42de85930aee 0xdb4094843f1ac6 0x36c415846238396) (w 0xbf42de42ef85de 0x15cc21f85771ac6 0x36343a149ff8252 0x12166fb807f090a))) (q (q (w 0xac177843513fd 0xbbe0e580090366 0x1e5c27a8485071d 0x36f431e83ff0812) (w 0x2dac2eb865e871f 0x1fc24287430e8e 0x16f42bb838f07d2 0x4a4614868b05fa)) (q (w 0x1d6203fcd631a2e 0x8245f78285049a 0x1fc02984d119ee 0x4a417e88c909aa) (w 0x18f421e841b004e 0x1fe6b18d171b7a 0x170c10484850509 0x13542bb833b09a2)))) (q (q (q (w 0xbf446485bd1ab2 0x18f421e841b004e 0x212a1c7cd171b7a 0x1132242c74703ae) (w 0x121448f8df707c6 0x30a4350807f071e 0x10f421f841b1ac6 0x72c0aa862305de)) (q (w 0xdac1b681291a2e 0xb1c60881b10266 0x320a03fc1b3022e 0x15dc43285bf094a) (w 0x232420c83cf079a 0x1bc17e80b90b3a 0x6cc4348559100e 0xbbe6d4870b0cc2))) (q (q (w 0x31c002860701f9 0xe3e10989d105d6 0xdc417c885f09cd 0x11c1c78ba505fa) (w 0x18f448f88db03d2 0xe3e0948dbd0c9a 0x2de05f83d1016d 0x4a400a838f05dd)) (q (w 0xdb408f8193087e 0xec0d8813306d6 0x6cc08b82c700fe 0x31c271881e817f) (w 0x37a41758d59057e 0x2ad417e88fb1192 0x19340f48db70832 0x2fbc05c870b0c7a))))) (q (q (q (q (w 0x5c40378da91b7a 0x24003893100a6 0x4a421f81b1002a 0xe5c01b820906da) (w 0xdac05f807f0076 0x1fe08b81b3058e 0x1bec19d8a05069d 0x55434a829b1312)) (q (w 0x106c03f854b08ae 0x4cc05f8397087a 0xdb40d8812906d6 0x45c00481b3058e) (w 0x6c40aa875280ff 0x25408c40bf8366 0x152c03f80bf058f 0x2fe0048117072e))) (q (q (w 0x75441c8cc910e9 0x3044177c2d50d4a 0x106c03f8133035a 0xe5c21e842500a6) (w 0x6c205fc0bf022e 0x45c0d980bf058e 0x1fc16340bf80fe 0x337465a86a4858f)) (q (w 0xdac1b6812900fe 0x45c16381b10266 0x1fc08c438f8366 0x152c1e2833288af) (w 0xba422b875302aa 0xb1c0d8836b071e 0x2400381b30956 0xb1e05f807f022e)))) (q (q (q (w 0x10f420d844d1915 0xe841e2806f14e6 0x55461486a10266 0x2540d8807f0ea6) (w 0x169a199c1b3022e 0x149c2a284a90592 0x80c005828f0b12 0x2e405e83d9007a)) (q (w 0x9c05f806f0882 0x6c403f875302aa 0xccc04a81b31822 0x2c1a01ec117058e) (w 0x143c12e826d040a 0xf403783cf05de 0x4cc003843d0836 0xdac3a98155004e))) (q (q (w 0x6cc60881b100fe 0xccc1638117012a 0xcec5ca86a4807b 0x259412e8b070a1e) (w 0x1bc1e780b70406 0x106466e87530366 0xf4015806f0172 0x1d4c0aa80270666)) (q (w 0xdac0d88c110266 0x45c00381b3012a 0x1fc08c82c700fe 0x30940d088f0807b) (w 0x2ee401e81b311a2 0x1fe01e848b08f6 0x2fe01e847b0915 0x14542a08a471909)))))) (q (q (q (q (q (w 0x2c24268845b07b2 0x2a0d0c031005e 0xba414584f101d6 0x13440d084ab0ade) (w 0xc4017810f000e 0xf6413a8da90dd2 0x36f431e8b0908b6 0x10fc22c80970aae)) (q (w 0x2e403a815f00fe 0x122c03780c1017e 0x23c4612803b0366 0x15145fa41a1807a) (w 0x2c2422d83d90342 0x2e4060843f017e 0xec0d9848b00de 0x68601e88f1184a))) (q (q (w 0x5dc6c383770689 0xf4245818106b6 0x232c48b42038676 0x1a2c5d783650742) (w 0x80c0988c2914a6 0x3a4138800b0516 0x155c0d08987031a 0x2e40608075012e)) (q (w 0x6cc21f845900de 0xec24580bf00fe 0x1fe01e8c2511e2 0x63411a82710015) (w 0x16bc42540bf8182 0x272405581908343 0xa2c00580e901d6 0x30421f810f062a)))) (q (q (q (w 0x122c03781b30076 0x712055c03d11e2 0x126c6c3836511a6 0xbcc12e82910ada) (w 0x315405f833b04e2 0x24003836902e6 0x3044b2802f00ea 0x122c03781b30172)) (q (w 0x71440140bf91e2 0x14e44768af7038b 0x159c1ec863d04ea 0x133c6c383c31b7a) (w 0x4a430d81a100a6 0x239c0558bf5017e 0x240038b091182 0x1d421f810f00fe))) (q (q (w 0x25c0608031005e 0x1bc0d9803b0172 0x309401e88f10916 0xf44784031807a) (w 0x1fc01d8c2480ff 0x1bbc0d0407f807a 0x10fc22c83ff072e 0x23c461284190ade)) (q (w 0x3092055c03d0062 0x1bba05fc03d1662 0x15bc21f845907fe 0xc44788c250832) (w 0xe8c6bd4203807a 0x133c24e8bed1992 0x80403a802f09ee 0x145c0988363016e))))) (q (q (q (q (w 0x14c0c48d8701d2 0xffc0d9842d02e6 0xf4421f848b00fe 0x10642b784150aae) (w 0x684003834511e2 0xf341e785bf0406 0x2ac05f80090062 0x1fe01e8c25021e)) (q (w 0x23442bc83510e59 0xd1410181a100fe 0x2ac05f841b0b7e 0xf1421f8459079a) (w 0x23c46128419079e 0x166203fc03d0062 0x133c26a8da90e16 0x309421f84590436))) (q (q (w 0xe5c21e8567007a 0xd7c00588b10342 0x15dc16b8a3f0b1e 0x1164087848b00fe) (w 0x309420c856f087e 0x1fe01e803111e2 0x68400187cf1b0d 0x10fc22c83ff0dde)) (q (w 0xf1447884190ade 0x30941ad83450062 0x2ae01e848b00fe 0x2ac0d0842d15dd) (w 0x2403f8ca10dde 0xf34087848b07fe 0x15bc1e2843f08b2 0xc44788c250832)))) (q (q (q (w 0x1a8466c407f807a 0xc6c383a31852 0xe5c21e841b085a 0x32846cd86ef0342) (w 0x116408783ff0012 0x10642b783c5087e 0x1fc47884150aae 0xc41e881b3079a)) (q (w 0xe01e8c250916 0x106c09489e91749 0xe5c26880bf043a 0x1bbc2cc81a109aa) (w 0xd1438585930af2 0x23442c785c91b52 0x644074800318aa 0xf441e7856f00fe))) (q (q (w 0x10fc22c8419078a 0x309424588f1079a 0x1c01e803107fe 0x56422f40038366) (w 0x288c3194031884e 0x11ec24580030062 0x326c1a240318916 0xf6245842702b2)) (q (w 0xc01e83b70c65 0x3a4098403d8062 0x1fe03287bd031a 0x11ec0c582cb04ed) (w 0x18cc07284271a5a 0x309400181b3076e 0x18ca055c5a90916 0xf4055815d02b2))))))) (q (q (q (q (q (q (w 0xc6001848b0062 0xe1c3548b2f111d 0xdb40fa83eb1196 0xf41d08bae807b) (w 0x30a437d868b0aee 0x28d43e080750836 0x32cc14d81dd0362 0x4a415c801305aa)) (q (w 0xdb40eb81d50d9a 0xc49b81f50f72 0xf601881b30346 0x42c0d8805b175d) (w 0x3b465740ab8366 0x2de16a811912f2 0x4a405b847b032d 0xf40558cdd06da))) (q (q (w 0x8f449b403d8062 0x72c08581b10122 0x68c001803d0ea6 0x227a01ec0310366) (w 0xf40b18155047a 0xc600180310346 0xe8c24888a10f15 0xf64a683eb07d2)) (q (w 0x73c6b980b30f21 0x1430380fd0252 0x7b401e808b010a 0x253406e80c31736) (w 0x282c614868b070e 0xaec17f403d8da6 0x189455a85770b1e 0x91419d834f0902)))) (q (q (q (w 0xa6c65a898903d2 0x19344d1803d161e 0x36a46de814d0e16 0xc1888985096e) (w 0x4cc08f86950062 0x37421e87530252 0x219c1a78988807b 0x12a45c383c911ae)) (q (w 0x288420a83f91776 0xdb4094843f007a 0x72c34a8193035a 0x5c409987530216) (w 0xd64096403d8062 0x10fc62488531312 0xd04099836d0252 0xc40b8803d0f0a))) (q (q (w 0x1ab201ec7530d2a 0x2e544c4884d00a6 0x24dc3c2848f0682 0x2163a9810b0006) (w 0x73c3bb87871025 0x21411e80c31b7a 0xf41b681dd0252 0x72c34a80310006)) (q (w 0x159201ec7530216 0x84424e89b5083e 0x1e2c4e689e30416 0x268c0e7833d06e2) (w 0x2c3c6de814d0c9a 0x4cc65a829b1312 0x1a842db8b74810b 0x30a41a789970e2e))))) (q (q (q (q (w 0x343429385311b52 0x22e1ec85151a26 0x2ae5ca89cf0f15 0x2aa05bc5c50676) (w 0xf3c28780b7069e 0x2143af889d0116 0x4a434a8031129a 0x14402f813306da)) (q (w 0xf404881b100ba 0x6cc3a9810b0396 0xf3c28789e6810b 0x22744c4875f0116) (w 0x4cc1b681290062 0x6c402e805100be 0x42c0e5803d0122 0x1e141a081b30ea6))) (q (q (w 0x26da01ec695010a 0x894628405d844a 0x2eec37840858216 0x24e41098bef049a) (w 0x28840d882b70d06 0x4a400181b312f2 0xe52045c09906da 0xc40458085082a)) (q (w 0x2f411b80408117 0x10624483cd0172 0x42c042809100ca 0x172042c0030366) (w 0x53c49740ab8062 0x1b9c6e38358816f 0xd8c4c481c30ae2 0x6240c881330676)))) (q (q (q (w 0x7d41b681290366 0xdea05ec0030f72 0xf0c37883d9049a 0x7c43dc87c10936) (w 0x6cc05b87c503ea 0x25e404580310006 0x234c37840bf80de 0x24d4286829b0686)) (q (w 0x3f60fa81f10f72 0x216408fc8131b79 0x4b614d88d30fa2 0x1ffc40088811011) (w 0x34b420d8b3f025a 0x39422a833b02ca 0xf4c07e80c3029e 0x119c1e3802708fe))) (q (q (w 0x4a400180ab017e 0x22c042897906da 0x2ae01e806f0062 0x6cc3dc80b719b9) (w 0x6c40bf85c4817f 0x299c5db8075126a 0x7ec28680bd196e 0x1f040ff81f303fa)) (q (w 0x6cc3e281f503e2 0xdb409480310006 0x2dc02e40bd92f2 0xf141e780bf017a) (w 0x1bc05583ff079a 0x2144bc80030366 0x17601e80310116 0x24dc061814f023d)))))) (q (q (q (q (q (w 0xdb4094800312f2 0x17440188490f8e 0x32a40134085807a 0xb5424482fb0b9a) (w 0x3b40858533035e 0x4a402e8803010a 0xf401881b306da 0x2160a88a7c80bb)) (q (w 0xe4421484390959 0x247c2428a7b07de 0x1ca045c00305ba 0x6c403a808b06da) (w 0x2140018937029e 0x1ce0d981190216 0x53c0d880750115 0x1cc1b681290dae))) (q (q (w 0x42c00181b3010a 0x53c05040738232 0xc15980030366 0x164a045c1190216) (w 0x2b646b180a185fa 0x27ec1f483d30812 0x30a41e6847f0d16 0x1d4541854b070e)) (q (w 0x5441b681b10252 0x9c68b808b001a 0x42c00181b300e6 0xbf46ac40738232) (w 0xdb4094843f1ac6 0x6c4027818d0676 0xc403981190216 0x6cc02e808b02a2)))) (q (q (q (w 0x186c1fc404f807a 0xf2c1e8893b090a 0xdb409482b3016e 0x42c039804f010a) (w 0x6cc01e805d0232 0x22fa01ec0310006 0x24bc216404f8686 0x3a02ec3cd07a2)) (q (w 0x8a039c35f06ba 0x155c0188d9b07fe 0x2042c03d070e 0x1ba438b846f0f8e) (w 0x36a445f84830cd6 0x15e42b784031b7a 0x14c43383450686 0xf3c22c80851b0e))) (q (q (w 0x4441e6843f0832 0x366c0e288f1184a 0xe6401e85570062 0x37421640018006) (w 0x37941f2405d80ba 0x534587868b1346 0xa6c63882431852 0xf3c34d849d094e)) (q (w 0x409480231b0e 0xffc00183870732 0x155c0188d9b038a 0x51450a4001807a) (w 0xe8c28b85d118c6 0x106c6cd80531b0e 0x15bc37781a1068a 0x10fc22c83450686))))) (q (q (q (q (w 0x27d42de4023984a 0x224c36d408585fa 0x10fc00184bb0b96 0x159c467408b984a) (w 0x214094808b0b7e 0x6cc21e805d0046 0x10fc22c848b07fe 0xf3c4788419079a)) (q (w 0xbf424c4023984a 0x414092812902da 0xc40d980230222 0x42ab81c50916) (w 0x30941e6843f08b2 0x10544784001807a 0x1f5a000c001007a 0x83419f83431546))) (q (q (w 0x2e5424f8627057e 0x2d7c1268ac30e56 0x1b0c5d0892b1b0e 0x172a011c145029a) (w 0xba424e8aa3068e 0x1e8c1c380230762 0x7140688acb0f8e 0xe5431980311b36)) (q (w 0x1b0c001800111e2 0xf40d08459029a 0x90c24e849a8047 0x1d41c386390986) (w 0x5343618bbb1782 0x36ec6c3405d8426 0x18f4011812900ba 0x23c40d081c51b7a)))) (q (q (q (w 0x270a011c03d0002 0x119c23f86a118ca 0x127c0c48c290e5a 0x361c072842901ba) (w 0x10d43a68bc10c66 0x68403780230836 0x6cc24581c51b36 0x447880310006)) (q (w 0x8e01e8c25007a 0x305202ec03d1849 0x9345e140858af2 0x2e8450b808b9b0e) (w 0x154c14485108157 0x166445884d50ade 0x15e447884ab0002 0x1c5c04280ab0a2a))) (q (q (w 0x36a4385834508b2 0x366c01185570342 0x2ae01e81c50062 0x155c6cd808b0389) (w 0x22c29588668117 0x2e8450b80ab08fe 0xf4018848b0342 0x414356408b8046)) (q (w 0x149c523856e8157 0x1ba41dc83d90a2a 0x356205bc4591b52 0x1e8c19d80d11a06) (w 0x361c1d18b4519b2 0x1a8400181b3016e 0x19422c81a11852 0x44c2841b11e2)))))))) (q (q (q (q (q (q (w 0xc46cd81c5004e 0x17405586330aae 0x22c24580030046 0x186c05c40b7807a) (w 0x2e205ec0650246 0x2f40c48cf3024e 0x19405b81110252 0x6cc47881a10c66)) (q (w 0xf424580010006 0x22c0558031004e 0x3092011c02300ba 0x8e011803d087e) (w 0x9c21f804f08b1 0x7141a283c716a6 0x8c01e803108fe 0x10bc211405d88ce))) (q (q (w 0x285c0db844d09fa 0x14546148ba10d42 0x361c1e183a307b2 0x30c00684b71736) (w 0x22e2ab8d9b0266 0x28c1a285311a19 0x9e45d08953010a 0x28e00181b30a2a)) (q (w 0x1a2c35084fb19f5 0xf641d08c290c52 0x155c1c3808b0146 0x7146cd8459087a) (w 0x10fc09980dd17b2 0x17403781890322 0x401e80310366 0x3940118105001a)))) (q (q (q (w 0xf4245803d11e2 0x6446798d3e80bb 0x23c424581b31a02 0xd1402780268117) (w 0x119c1e3847f16a6 0x71401180010116 0x19421f84590062 0x122c001805d0c66)) (q (w 0xd12027c03d11e2 0x122c233847f1592 0x14ac5098d868117 0xf64548807f0a2a) (w 0x2e8450b89530116 0x122c03281c50366 0x14541f8407f91e2 0x9c54583d91b0e))) (q (q (w 0x164679855700fe 0x403a873700b6 0xc46cd81c50046 0x18cc032843f08b2) (w 0x23c4245800300ba 0x22e027833b007a 0xf641d185151429 0x1ef402a8d870266)) (q (w 0x1946cd802700a6 0x28e2ab88f10916 0x21628a8d570109 0x122c032805507b1) (w 0x61403f405591e2 0x28c0428055078e 0x49c0958073068a 0x3dc05c8557007e))))) (q (q (q (q (w 0x194027833b0116 0x7146cd863308b2 0x17421f848b11e2 0xf401880030366) (w 0xf461280230002 0x122c0af89128003 0x39415540238002 0xc31987d902ae)) (q (w 0xc62458c250002 0x2a2c03a891f0341 0x96c03283b900c6 0xc40ad83690252) (w 0xf647880010916 0x18c39b802707b1 0x56c011800d0006 0x4245803100ca))) (q (q (w 0xffc058404f91e2 0x366c0bb8539009e 0x155c03a803d1b0e 0x34041ad834506ae) (w 0xc0318737004e 0x1940ad8023001a 0x122c00088f10062 0x106414580c0809f)) (q (w 0xd4c007803f009e 0x1cdc0138d0106ae 0x309400181b300c6 0x40ad800d0046) (w 0x23c4245803100ca 0x3a41a98186809f 0x318c2f2834480ab 0x3404046833b06b6)))) (q (q (q (w 0x155c01383a31176 0xa2c1ff8177082a 0x3c01f89a50172 0x366c121825500b2) (w 0x15401e8d870046 0xc40ad88f100ca 0x6cc0008c250916 0xfc1e280b88047)) (q (w 0x3c1ab806a807b 0x8c027805b007a 0xc40ad806500aa 0x122c61280010366) (w 0xad419c402391e2 0x95401ec3690063 0xd5c599863302b6 0xc0d9820500da))) (q (q (w 0x23c42458c250002 0x15401e404f8046 0x201ec1b30002 0xa2c48d405d86d2) (w 0x173c624859280c7 0xe946198d9b0a2a 0x18c0bb83771b0e 0x6cc21f845900ba)) (q (w 0x3c01f815b0046 0xcec4788c25009e 0x122c000835b068a 0x1540068023007a) (w 0x4612848b02b6 0xcac68040238366 0x8c02c80b9079a 0x56c02a800f007e)))))) (q (q (q (w 0x122c61280010366 0x6a2007c04f11e2 0x4401f8d15046a 0x55c07280550312) (w 0xc0d9800f0c66 0x23c42458c250002 0x122c478806f009e 0x27ca000c00106d6)) (q (w 0x1984157400383fe 0x1c5436a400f9b52 0xdb43da80010466 0x41bc4011926e) (w 0x13545b840239be2 0x19c701849d097e 0x17743b6403d8426 0x421f8c490ec2))) (q (q (w 0x13e00081a5007f 0x27ac02ac43f0ed5 0x4027803d1b76 0x36a433082fb096e) (w 0x5343618dbd0c7a 0xdac1b68c110046 0x21fa01ec011012a 0x139c1a18773087e)) (q (w 0x36ec251404f8962 0xe1c6a7854b0c42 0x12fc2608887095e 0x18f4361803d009e) (w 0xbf417c8dbd029a 0x54109802305f6 0x45c0d881550266 0xf6008809503b6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,33),(1,9298275986130812846194),(2,1805962143481282566),(5,98967590600839),(7,2028481148238765653701084945055769),(8,87420973432966),(9,657604719695413264),(11,2535548817784124672431222895665169),(15,15238852620564675428383),(17,56),(18,594274089973228445239405060236),(19,121510666289266),(20,129208119517298),(24,465521978768795551508016021619),(25,1080990919330226329),(26,1414190210337841178),(28,9335169514963114655776),(30,393712388218273168955401527351),(31,9187559525879837564952),(32,3245579248972706901931601628848262),(33,14698537099),(41,129208119640178),(42,136904902000664),(48,1117024661197520928),(51,139104395567159),(56,139104395567261),(59,29922832695026112912244742),(60,37782879903088132489469969),(62,120408737988662),(65,10551947481160811274251),(80,68727597850679),(82,1121525515335147634),(83,15772434470),(84,11621714496409299034126),(85,1035941174261735538),(87,42041297947469305047510936610424291382),(89,7748177509188844838934),(104,1035928528602734689),(105,136903090692231),(107,8486488647446805201010),(108,1117005969499996192),(109,131956093378672),(111,131952066560054),(113,542281209391555010140188172302),(117,55315034689386229911437448),(120,1139547611097424080),(121,8486326506313602703457),(123,15503843470),(127,1085481322938507406),(128,5866771764703640297614),(129,8670960626971927199878),(131,12214755382),(132,175930249535520),(141,76171514199738469934137458),(142,4464634536726974890016),(144,131953945624688),(148,12214255649),(156,409868250168680467),(163,4746623651378161915600247674503200),(164,24181431311140196295327758),(165,1288047087694594070),(166,420),(169,127243907139973097386860582),(178,851282596369686643),(181,100060859990047),(183,3383607),(188,16980254908),(189,1288047087694561294),(190,129207314391154),(192,1058466873409495197),(193,4612194978516896579613),(202,1080990366620844071),(203,120960977158258),(205,193520556703776),(206,1288047087694594062),(207,193520556802080),(209,14698143891),(210,9150666050928169631776),(211,1139531115805270173),(218,981886983817388059),(219,1558296054712582170),(220,1080966175754780784),(221,53332421107741),(222,30238650343438),(223,5050914236986641284683454893776922),(224,3758350353),(227,131952066846832),(228,131955221250102),(230,1558296054712647706),(232,100954604024655382099796042),(233,9298086840441269624910),(242,80273610948643),(246,1630431714076123171),(247,91819019944070),(249,98416089710726),(250,124804368777350),(251,111234457600773039487164461),(252,14905419600110310195234),(259,194621209362531),(263,13208413748962376736809),(267,6125540270295956658545212006924322),(268,10551947455322220773387),(271,1117024656499859488),(272,126455112851590),(275,7302553858654636807934968194465862),(276,15975330746489054158862),(278,15089589791725851959306),(280,1414162721943052317),(281,8120623136),(284,9335174030110030938226),(285,1058472919918100594),(287,91584174453979592094113806),(288,8892371075658583056529),(292,3579082699059637731342),(296,5131994389537594796814371133841422),(297,10994736881380184383498),(300,1117024661197946912),(302,102266125508746),(303,1585320401323032608),(304,65893320177534707198853134),(307,33853944816827836263628834),(311,130304208887976),(313,7600707099806568538138),(318,91283050001895239558455351),(329,32988167716896),(332,8855419053355559501905),(336,11289668611578937106450),(337,11289920813158069854226),(338,34456525915544701768908806),(339,100617462112370),(340,1040418382992457758),(342,100617327632498),(344,837769598330101906),(347,5866771763054372855950),(352,2150183024433192946639856491315210),(354,127006882013353),(359,563003285842821152),(361,1139547609620652146),(365,1139512972386902157),(372,1058470170803519626),(389,115462613950599),(390,9187564043223428407410),(391,76171514199764861837590708),(398,1058472916696588402),(399,503678055741790088286143465109240276279323),(400,309514329630138465305336471566),(406,9335156003616356540603),(407,9335174026812032729202),(410,33798608172834084806772845579677294219875745857570),(419,132506923425978),(421,15503843343),(423,138550948626493),(434,128655343484942),(435,136345884745760),(441,132506990280849),(442,175925887434784),(446,5829855727215828008986),(447,252219173399379982),(448,1058470171944542343),(449,176478126571552),(450,100065759854688),(452,1139543211641249949),(454,1468216364308684806),(458,114363102011531),(466,120407060594827),(468,2211005499581924213504224828604426),(469,1486246156383641610),(470,1117005962520485920),(478,237501021814815),(490,122115380277620310331408456),(491,120960977608818),(496,126456051793959),(499,9335174027361251868786),(502,1121528813870399654),(505,166031557738513),(506,63774194625391914270318606),(510,31133529438102815655477258),(512,2028481148238765635681188743208983),(516,131955220938833),(518,1135043460169924701),(520,111230510555992018222112829),(528,1522266157712302098),(530,14698569842),(532,14161174642),(533,120410684416114),(537,1441218405239021600),(541,571996609321662447126827810930),(546,4612203994514123972650),(550,1558295504352788506),(551,1855549573440340000),(552,17594266599438),(553,171154380106678286),(556,136350046027809),(568,1032495794575179479080858001434),(569,129207314391194),(571,111829918476946136319320103),(579,69520835506141546326319119),(582,43432857034774),(585,252219173399347214),(586,8388870173),(587,53332488454176),(589,15772434602),(592,194620672491619),(594,175930249535544),(595,129208120270962),(596,15705358563),(597,15436898419),(598,15705333875),(604,86446239594483646340751392),(605,9150666050926625734753),(606,8523377660582100615283),(610,12987503185538090393632),(612,1058466322848104562),(614,1288047087694594065),(622,1693419988130259017),(623,1612416773058781282),(624,1121528256127246391),(626,13282160193960348811304),(627,30225359365397191783038982),(628,33801217365467661710479232388333880489371964375074),(631,132505043869831),(632,11142887389289694806030),(633,450378656582459409),(634,1117025214578606288),(642,1058466322848465050),(648,1062978719843827884),(655,37783175028475312430604319),(656,307042076882518938999410982946),(657,1639378441600868396),(660,14315236417679198011424),(663,1058470170803519643),(666,16174653585),(670,1657386792527921232),(671,202317723697256),(672,202317723697232),(673,202317723664464),(675,1139543212648177852),(676,614088083290492036487918715022),(677,981893580485443699),(678,901329760961728956335557140559),(680,623994323982922532387329327136),(682,9335137993614417010803),(685,517286689366230118061172669833153459150879),(686,109412029908191688335450154),(689,508966138500431886),(691,134705409843314),(692,134705409581170),(693,14315123814493904920648),(696,134155586650226),(697,134154512908402),(698,124258908258418),(703,9335169526511544615100),(704,491552),(705,1139531116342124698),(706,921139219441970303187357696050),(707,139104933027954),(708,136905640812658),(709,1139531664151781490),(711,136355884990579),(712,138554908246131),(713,68727597850680),(716,206716307144808),(717,1693419988130267192),(718,206716307144760),(719,206716307046456),(725,43432857034778),(728,4612208495364301086752),(729,1711436585663037500),(730,30790016974870),(732,9335174030106943537182),(733,127008761307318),(739,114363102224523),(745,563013732344275036),(746,124259512238194),(748,544988887332937757),(749,1139477232419799072),(750,62128917176352),(751,96723363439837994205577246),(752,1032479775902164654429017956383),(753,1751918947952836614),(755,1769933346462318598),(756,1787947744971800582),(757,14315123789751604543522),(758,2312442301262406305528384630046738),(759,1823976541990764550),(760,1841990940500246534),(761,15089887040847405711394),(762,3449143),(763,4169450602749730717728),(764,3514655),(765,3547451),(766,270248416054075421),(767,3186959),(768,113260302041103),(769,139104932561010),(770,16321753051493542756696070),(772,517972784979329043),(773,8855274878243026100282),(774,932325396946477086),(775,3383583),(777,11807276326699319648270),(779,136351656443961),(780,17594266632214),(782,14647165183078376472610),(783,14794739135668052885538),(786,16980541628),(787,517973337956999210),(789,3186987),(790,5718927555996428787726),(794,134155586986098),(796,56628540162062),(798,3547439),(799,3186995),(800,143617366974359995321851920390),(802,7600896314770914394139),(803,1116979574375448606),(804,8855274911783164182555),(805,1135007167762841632),(806,3547447),(807,3383611),(808,3947959049133714825242),(809,127008761307302),(810,270248416054083610),(812,120960977617103),(813,2515298595528410143043874063646748),(814,936862531476611143),(819,508966138500579360),(821,3547457),(822,4694475664285441633123424192337446827991564322),(823,247616118444865889210602700806),(824,127008761110663),(825,222657816199240),(826,80273610948709),(827,224307083640904),(828,711649014735487006),(831,3187019),(832,15975330746489054158865),(833,1035908187906162790),(835,1040451924338860179),(836,3481935),(837,3514703),(839,1139547609016713330),(840,8707921659766498492554),(841,981898530502271091),(842,102265050841121),(844,124257096065138),(846,122414291183437625738649622),(847,1121528814138687657),(848,3514715),(849,32342344752912628957028366),(851,33801217365467661710479232388333880488271714467872),(852,1080944184179867760),(854,1035941174060408946),(855,37783175028475312430604314),(857,4169450602750603288608),(858,1058466323049701515),(860,702641815480746012),(861,1657386792527863825),(863,1135020368277913632),(864,9298086856929581457434),(865,3449191),(866,3481959),(870,1017933924792713330),(872,136904633532440),(873,424),(876,270246216292581401),(877,7584153680),(878,96725208690652785714389006),(881,9150666053128802877545),(883,1116972981198831736),(885,1040445877024710791),(886,1139539913844940914),(887,66528037625936),(888,1053922586415644778),(889,13577312604388663763017),(891,1085496717980688557),(892,3416435),(893,63779392602162),(894,986402131404865678),(895,3039585),(896,30226060341671992343396383),(897,41875428490870181241535359303859560462),(900,1062974317032202355),(902,193520556703775),(903,436892596644823057),(904,486447589735653418),(905,68725987041312),(906,6510010393),(908,32438948806682),(909,11585118278274758623261),(910,616566985867709923647262515232),(911,309519165923789306371334471709),(912,6510215200),(913,1657386792527863887),(914,11585118278274758623263),(915,68723436568618),(916,8389402653),(917,517972787932479526),(918,63779392733266),(919,1139547061341700241),(920,9298239962829606887517),(926,139104396075234),(951,1515552),(952,71032472508611135775236211),(956,1585335794821455904),(959,623994322211908986230142140430),(961,2535585955985303143781221217329166),(967,1062978720179241074),(971,1139547061341700304),(974,32342455257716895141478406),(982,1072173343515256495552285917216),(986,819735405792378934),(988,837749804301860922),(989,6936682921528952782993),(992,927821796849270862),(994,981864992377716826),(996,3959685149),(997,4026990624),(999,68727060914256),(1001,9298276025712023183453),(1003,37480832969646964994277410),(1004,842271545871089778),(1005,127558852468871),(1007,121502545084448),(1009,1135006073687965820),(1011,12987588806708575305760),(1019,32437740757006),(1022,8855491060922825105507),(1030,1135043460707532914),(1034,1666456670857748530),(1035,213311967363144),(1036,14942272545964605792262),(1037,15089702383366206349318),(1038,14942425704640249831496),(1039,6125535306748698934758688518455302),(1040,1932094273424539674),(1041,15053106169082507141192),(1042,1823976542863245327),(1049,1139547610761887858),(1057,1121511768218574962),(1064,3579082731498653351962),(1070,9298276035065322029170),(1079,14351814606019314769930),(1085,1139543211641364653),(1086,1058470171944542394),(1089,14351832620417824284678),(1090,914318695018381448),(1091,196819561537571),(1092,166029074620433),(1093,1630427866859126826),(1094,14942272559708702466054),(1096,936862535235387531),(1098,1116992773749473310),(1099,10551947470165694996502),(1100,708176663915671796788658708502),(1101,770202407363797126),(1102,113813010653326),(1104,53332488445981),(1105,307045703955184262902748815392),(1106,508963939007725600),(1107,72846488431799449416040480),(1108,307042983687595643459164323846),(1109,837722313356206107),(1110,145657469609199642671983077534381105168402),(1111,3383599),(1112,66528239034471),(1113,4612194982365254606880),(1114,53332488618016),(1115,481941788937347086),(1116,3088695),(1118,136122750940485778154724214206602305159174),(1119,563016481593065532),(1120,119856365101171),(1121,8855148803293056737310),(1122,123323420671525002857275424),(1123,32989308665882),(1126,1058466873409683663),(1128,120960977551474),(1129,58827899101234),(1130,66526963695648),(1132,3547423),(1133,166033168457770),(1134,15052993577442152669216),(1135,70727990267159723423039514),(1136,435578046205519662110949182453532078579718),(1137,309515236545922659105659748386),(1138,10551947470165694996494),(1140,13893157006),(1141,98416425255046),(1142,166033436925966),(1143,11142887365098558701582),(1145,563012083009732650),(1146,139104932814962),(1147,981898531575742554),(1148,282280554095039643588122443799),(1149,1396182408629731366),(1150,1085494517749325969),(1151,18136064266755552825303066),(1152,436899197002973213),(1153,1085493968060866694),(1154,189168778616193038),(1155,127008291553487),(1156,792357796619918102712984354848),(1157,1139543212648366288),(1158,120960977617035),(1159,986399381619105906),(1160,247603725516224686323537100806),(1161,14698102898),(1162,3514721),(1164,4612122917624391098400),(1165,8892123365033888587912),(1166,30239187271703),(1167,6912663566),(1168,1139543212648169641),(1169,707150362641645626),(1170,3383643),(1171,68725986754589),(1172,32989308600346),(1173,3416379),(1174,1058456975187476648),(1177,136904768463029),(1178,1134987379708313724),(1179,80273610948704),(1181,127007553347786),(1182,139102919450778),(1183,1139547610761887925),(1184,837768498281513018),(1185,3481903),(1186,11437499269896189689875),(1187,542281209981927381692559122446),(1188,810742502202261534),(1189,11031603344631304355874),(1191,30788406132753),(1192,29058449422),(1193,3416445),(1194,66196436765371994835517471),(1195,1139547610090455154),(1196,1441184319908610073),(1197,32987899232270),(1198,3383631),(1199,8855274924974552252467),(1200,136899801104408),(1201,9298280537558256320614),(1203,1855545175393820704),(1204,990912325082046578),(1205,58830449360938),(1206,121509995208902),(1207,583966414772609378673503750622413647503383),(1208,9298140911124588765262),(1209,6510043165),(1210,7583793184),(1211,1035930179346415677),(1212,716158662482206859),(1213,13208413754460270542886),(1214,139104395632797),(1215,8633787858466026315806),(1216,1445714861195280443),(1217,1053968764360220768),(1218,1035943376841785478),(1220,517946946456313882),(1221,132505111175335),(1222,9335137998015013822650),(1223,122404993754203550075928582),(1224,3481969),(1225,9335169526511544615120),(1226,1121528813870399670),(1227,138553096110173),(1228,129206173802669),(1229,708172432675303145588157923360),(1230,32988167667726),(1231,11585118287070851473434),(1232,34155844189820612941971487),(1233,3449203),(1235,29058482214),(1236,13023851694695525900302),(1237,7637699726526800527495),(1238,355814609279770649),(1239,1139547061341700303),(1240,1035947773277192231),(1241,86446239810705903323439126),(1244,4746623651377128618673754375143438),(1245,436899193714614294),(1246,247603725516224686324409581583),(1247,1472695771055865862),(1248,6862832853051513225232),(1249,9298275992726473170974),(1250,1360145915297710094),(1251,1117021357562339383),(1253,8855491084563197567006),(1254,11437499272096421175334),(1257,136351656902713),(1258,21475328032),(1259,981886983817895994),(1260,12322861933837510909966),(1261,68725986557981),(1262,1121520564580032626),(1263,1612345298024710199),(1264,1058460275534192779),(1265,129207784136843),(1266,1058466322848465038),(1269,11807033228536776048672),(1270,1085496718316495055),(1271,37783396492990289057120288),(1272,1139543212648317098),(1275,23689920544),(1276,1139544862318485724),(1278,9335169526508390031475),(1280,139102919475402),(1281,1058466873409667279),(1283,127008425771215),(1284,1139547610761625714),(1285,3481963),(1286,1396182411850997810),(1287,139104060407989),(1291,3416427),(1292,9335169523759611019379),(1293,8634112154473641828406),(1294,139102985756733),(1295,139104395690141),(1298,1058466873409249419),(1299,1139547057784520819),(1300,1058466323049865370),(1301,1139547610493157490),(1303,1657393389933256784),(1305,114363102093451),(1306,14698561690),(1313,1139535512979595432),(1314,139104060407869),(1315,1657391190910009447),(1316,1139534963089514610),(1317,409860003831472150),(1318,8892141388778314014750),(1319,11437526324480443850790),(1320,129207382007962),(1321,139103993290906),(1322,1058466322915647686),(1323,819734300642762767),(1324,1121528813870252205),(1325,157786428899360),(1326,76473450479741744094765171),(1327,226507515756569),(1328,12765583798203610259485),(1329,127007486197905),(1332,1139547609687883890),(1333,1139547607540146290),(1335,37783138157505163081015310),(1336,13356005721448725102666),(1338,1121528813870252208),(1339,3691249689),(1340,16175136989),(1341,127007687565462),(1343,1139543212648005808),(1344,1121520564311597170),(1346,139103993348315),(1347,139103993348303),(1348,9187564043223227007144),(1350,1085494518957400233),(1351,12987052816778052313120),(1353,936862535235281035),(1354,9150404802557564420126),(1355,1504246261309030431),(1356,10551803340134145040398),(1357,1035927979517337616),(1359,139104932561077),(1360,1080977170736357468),(1361,13208413754460270772294),(1362,508960089508904992),(1363,3579028655864109285390),(1364,166030081343529),(1365,13430670897468655624224),(1366,136905372786909),(1367,114363102478471),(1368,115462614106247),(1369,1139543212648267957),(1371,1121523315976364201),(1372,175925551767584),(1373,127558852821203),(1374,1040455772629557383),(1375,355817358729936913),(1376,129758143275051),(1377,11585037213481465954335),(1380,14020088512500852293692),(1381,136353536327863),(1382,129207382008018),(1383,7464223873909382567510261274869794),(1384,1017933924591100018),(1385,9297996736012726255648),(1386,1135009366786129952),(1387,1139543212648366268),(1388,1121528814205984976),(1389,1040445325658185842),(1390,1441214006856777753),(1392,6125540270296067348021251699720226),(1393,1121528814205984944),(1394,8892168412026620747834),(1396,1121528813870358736),(1397,139102986526908),(1398,9335137995815588069520),(1400,819742001720664094),(1402,76473708761182573218447475),(1404,1666466560019808338),(1405,1139547061341610099),(1406,1139547610090717298),(1407,136351656443936),(1408,1139547611097432178),(1409,9335137983717805637662),(1410,1441184320109928477),(1411,66497856865312223794495628),(1415,517946396431958042),(1416,8892371099300633428145),(1417,53332421115933),(1418,1139543212648005789),(1420,68725987049504),(1421,129202415288454),(1423,1801502528748806162),(1424,1139547609687761010),(1425,720663361889706126),(1427,1044962120432017577),(1429,990912328638914717),(1431,132506923581659),(1434,127007687368839),(1439,8707921659766699933834),(1440,1121525514999603314),(1441,127008425853042),(1443,1139544862318485692),(1444,58827831918618),(1446,409860003831472142),(1447,6510018592),(1448,127558852821063),(1449,127008425763018),(1450,8389091360),(1451,9335137963375833579550),(1453,129207784677578),(1454,9150638968851158327395),(1455,1053956124540297330),(1457,13651113095329265180691),(1459,1139543212379570290),(1461,139104597450972),(1463,136905574121529),(1464,132506923630737),(1465,132506923581647),(1467,1139539913106604205),(1468,1441220604195176480),(1469,2751725593),(1470,1441220608355901472),(1471,828762947891413043),(1472,1139547610493149365),(1473,1139547609687875765),(1474,139103993290939),(1475,121509995208846),(1476,1612416766616059942),(1477,66499000698567076326113426),(1478,1139539913106366621),(1479,97318256050320),(1482,58827899101210),(1483,12281397278),(1484,15906595026),(1487,1080964526017429616),(1488,416),(1489,1040456322385174642),(1490,1116994974383554617),(1491,127558852821199),(1493,14698553458),(1495,120410080518298),(1498,28723388447),(1500,120406120915058),(1501,129206508986510),(1502,132506722107595),(1503,136905372786895),(1504,129206576603334),(1506,458784),(1507,13872514559911175979064),(1508,8855419042361449373723),(1509,708172432675393188987698151455),(1510,120410483581070),(1511,66499000698578620929720463),(1512,1139547610761617589),(1514,9297816614570505494560),(1515,32989040082969),(1517,136351656902688),(1519,1121530463137489065),(1523,8121024567),(1524,1139539913509404845),(1525,139104597410001),(1527,344102),(1528,1121531013564825808),(1529,1139547611097432272),(1531,120410080518283),(1532,6863017555619065610390),(1536,563003285842649120),(1537,6715331001493094449206),(1538,6912663594),(1540,70730646877534465519370282),(1541,819742553489719320),(1542,69521277926230652866912298),(1543,1504245711217672223),(1544,13892698247),(1548,623976791237723316601894690870),(1549,562982391833165850),(1551,171154380106678289),(1552,1878069771338743868),(1553,819754099772031030),(1554,10604445729),(1555,127007687565335),(1556,428),(1558,120960977551507),(1559,6510313504),(1560,129207784530090),(1562,70730646787462470421659686),(1564,70427603630808318149271692),(1565,139102986313901),(1566,7637771781922016583734),(1567,896339319089276680710371368990),(1568,517972786523103285),(1570,10551947455322220896270),(1571,16710893592),(1572,12214599737),(1573,1058470170803470504),(1575,139104597410011),(1578,4462669911486872350414054800588938),(1580,1630362445917470779),(1581,9298140884736309698590),(1582,139102919475354),(1584,28521611278),(1585,1135026963468754974),(1589,6862837367098044964922),(1590,1058472916629209118),(1591,8855364996965891448886),(1592,15772295338),(1593,927841589400092687),(1594,1139531115805499549),(1595,76170960693846115024601184),(1597,108203325485551235583762470),(1598,1058466322848104590),(1599,9298086833846011830353),(1601,9298276032309361516649),(1604,1085493967993495686),(1606,886435798775119776134854410298),(1607,1116991675178483832),(1608,13355924648408021327914),(1609,132506722107533),(1610,990463861641951598581708652594),(1611,124806650757288),(1612,98967590600871),(1614,9150404784419448447030),(1617,7600896290027943182368),(1618,1080977172749303840),(1619,120410617364555),(1621,175929444237344),(1622,175929981067296),(1624,270233571908829198),(1626,517972784979566618),(1627,1053941280395296874),(1628,98967590625448),(1629,927840490828922958),(1630,1035941176207327271),(1632,13892722823),(1633,9187564043226314096808),(1635,14831853600),(1636,981897975645864011),(1637,1053944579600334891),(1639,8043483057952845250653),(1640,98967590600800),(1642,927827290380279867),(1643,8486186851288941322263),(1645,3357573156885045174286),(1647,1035926881885814886),(1648,132506923581620),(1649,1630433370859986986),(1650,3948013091777675517969),(1651,9297870635223159668766),(1652,8043600154838469697559),(1653,1117019163639873575),(1654,1085494517682217105),(1655,8043708259925788049435),(1661,113260301647887),(1662,355805263430934550),(1663,6936696433977169445009),(1665,1116992773749678110),(1672,11806479223651947700256),(1673,8744693534779314937998),(1678,1080977170870697999),(1679,11143175551487534530598),(1681,15772434475),(1683,106390084321065885076029457),(1684,1058466873409659027),(1688,1121530463808970936),(1690,139103993192618),(1691,132506923425962),(1692,132506923524266),(1694,9335137998015349203089),(1697,1121528814205984849),(1698,767614100285683726121861111835),(1701,4125806661722910743014263376384913609589063714),(1703,960732748074450556284108587042),(1704,1116979579207491614),(1705,1548320),(1706,8043600124599484022813),(1711,72845455256526777952116878),(1714,2515318405289453939229558491676706),(1717,936862535235256395),(1718,8276139231400080858972935762116627),(1719,487304290122605574901487157182466651111458),(1720,10551947481162623221791),(1722,936862535503691847),(1726,1612345298024603689),(1727,1121528813870096557),(1729,1121528812259319953),(1730,136905372786864),(1732,1085466478256726161),(1738,1441254145541513272),(1741,119857371365409),(1745,1139544860908814445),(1748,413),(1749,9297978721614216740896),(1750,8117288054694580748433),(1751,39216688545572549826014866463673000076),(1754,8080601732130087682126),(1755,1117021362931564587),(1756,8634112156672665083962),(1757,1360145918250672183),(1758,432),(1762,1117005969499996217),(1764,1139514620849135674),(1765,1139540462795194525),(1766,1080962878159519856),(1767,287),(1768,9187564045975429071030),(1771,9298212975316300472413),(1773,936862535504150543),(1775,1139547611097522384),(1776,138544908034080),(1777,13208386729564038815799),(1780,1080992565912535083),(1781,708177872841491411418101317646),(1782,927843788423381007),(1783,138550948134944),(1788,9298240005716868702286),(1793,9335137998015013798060),(1795,9298140900131283918875),(1796,1085494517749637296),(1798,124806851911818),(1802,1117024664487215311),(1803,1135035761441079339),(1809,136353536204871),(1816,435805674616520401644369838214),(1817,128103306305670),(1818,175929444204576),(1822,3948013102774603743263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ba027c0010b01 0x3c3ad803b08fe 0x1c4c3fd804f067e 0x1fb43f487b30fde) (w 0xdb4000803d0fd6 0x45c0d881551822 0x3e008809503b6 0x25c419d8a6901b1)) (q (w 0x466483a3172a 0x23f4005403d804e 0x162c1ff886d1abe 0x20bc6eb87210bba) (w 0x734226803d109a 0x1a84099836d0002 0x55460880271852 0x106c04a81db0362))) (q (q (w 0xf608b8397087a 0xcec1a18b67108d 0x20fc3908b950532 0xe5c2a5803d1072) (w 0x5540998c110002 0x2540ed81170362 0x21ac0138a1c807b 0x32d41268711172a)) (q (w 0x20b441e88630e26 0x554000803d1096 0x30440ed81b10266 0x692027c117012a) (w 0xcec2e28a690a4a 0x2e34005822309ce 0x5400080270b16 0x90c61882e88017)))) (q (q (q (w 0x21ac0058b0f0956 0x212c42b883d0e26 0x152c029400b8002 0xdb4027800b072e) (w 0x6c40998155001e 0x45c04a8c1103b6 0x14a005c36b0022 0x2c3f8803d020e)) (q (w 0x4408b800f06da 0x3e29588328017 0x202461483a31041 0x152c21e80290836) (w 0xf64008117072e 0x196c4058b010e5d 0x5d400087131022 0x200401388050f6e))) (q (q (w 0x55460887ff007a 0x76c08b81b10266 0x2214174404f812a 0x12ac1c3802b186a) (w 0x201c109804f0a96 0x1f9440187ff007a 0x6c409981550016 0x4404a81171822)) (q (w 0x2e1b5836d03b6 0x622008c3c71b59 0xae1b9806f07a6 0x18f400882e909e1) (w 0x261425580d51b7a 0x76c004836d0d5a 0xadc04c8075029e 0xcec67f403d8226))))) (q (q (q (q (w 0x76c00081c712ea 0xd92027c0d5029e 0x119c1e9850f185e 0x2b4144818904ba) (w 0x354008804f0056 0x1d40a781db0002 0xdac0058113056e 0x362416581868023)) (q (w 0x2a22015c02b00de 0x106453a85350516 0x13e07280e70882 0x76c027802b01c1) (w 0x9a015c113029e 0x1bc0c4818702ca 0x17743b0404f81c2 0x19845e28add1892))) (q (q (w 0x13c07281c91b52 0xf4008802b038e 0x68c1b5836d0002 0xadc04c814f03b6) (w 0x102005c00b0226 0x194048800703b6 0x2e00589790216 0x36f2008ccfb1371)) (q (w 0x1004525402b8452 0x24041ee8a60807b 0x19cc36784e48083 0x16609f8618809f) (w 0x6e00d801d0e55 0x12e025804d12d5 0x30ba026c34317ad 0xcfc570405d8bb6)))) (q (q (q (w 0x196253873c80c7 0x20e2035c7130ee5 0x22e44e6406d9156 0x1aa2039c4d50b3e) (w 0x79c143407f81b6 0x228c3fc408583d2 0x1ec2045c7f10fde 0x271c3f9409196aa)) (q (w 0x1fd204ac96b178a 0x1f943bd87f30e3e 0xf7c0db40998fd2 0xcec4ea40a3916a) (w 0x2e945e240ad962a 0x1fe2058c145015f 0x216205bc85f0802 0x2e636f84af0a9a))) (q (q (w 0x1034235896f0ff5 0x17e40ce86190146 0x201411440bd9852 0x21461485f911ca) (w 0x46de863d011a 0x200430985aa817f 0x18f404680bf1b36 0x2fe0c98dbd0cd6)) (q (w 0x205c1d181390bc5 0x17e404187ef0fe6 0x21bc05c40c19852 0x11a454780c1007a) (w 0x7b448a80a3016e 0x67404486190106 0x2672051cc290bf2 0x8cc3f540b78676)))))) (q (q (q (q (q (w 0x3065aa88468173 0x16aa06ac08d0451 0xc2430240dd828a 0x1458f40e1853e) (w 0x163c4fc4005885e 0x17643c0897d08fe 0x3722072c829106a 0x13cc58a873b19da)) (q (w 0x1edc40785d90efa 0x2d32073c803100a 0x39407380fd8696 0xc1c5e240e5817e) (w 0xcfc41281f901cf 0x2b0c5ca829f052e 0x20bc6de8b4d0bf6 0x1efc3ff8cef106a))) (q (q (w 0x42e05f81931056 0x2a4c03780b518a9 0xe447048a070a92 0x1df439d8dc9082e) (w 0x203c40185d909e6 0x2a340c988050f6e 0x3f407284ad0216 0x1fa2037c0e50216)) (q (w 0x2d4a05ac835195a 0x3822085ca5d078e 0x12b4088cb110826 0x2fc03780e501b2) (w 0x39605f86be80df 0x1bc07280fd15a9 0x1fa4688883680df 0x2042089c7ff106a)))) (q (q (q (w 0x45e4078ba50b26 0x4661c4858b192d 0x1e0466a846d092d 0x47e05f88290ffe) (w 0x5e40cd833b13ed 0x32ea091c82907fe 0xe242c5812311fa 0x339439f8027023e)) (q (w 0x1bc3ff8065105e 0x2094321411f817e 0x49e2768b26824b 0x4ae1c4858b1281) (w 0x21444dd841b184d 0x4ac0da89d70efa 0x2d0c1c88803024e 0x4b62988a0e8257))) (q (q (w 0x1bc0c9812b06dd 0x228435c412b823e 0x2bb404b8937199e 0x4c61c8889107f6) (w 0x4640a7c1ef0ca5 0xfec0988aed012e 0x2b6c5a184131122 0x64c08cc391024e)) (q (w 0xdbc095811f00de 0x2d5441b411f8326 0x39608f80e48257 0x105c2778a930f71) (w 0x1adc3bc88028263 0x2b6c098873b0d02 0x20443db88050722 0x1be037811f01ca))))) (q (q (q (q (w 0xe8403a83f51595 0x104c1c8893b07f6 0xdba037c06f01ca 0x1be03780e58326) (w 0x8246de824d134d 0x42c256883f0ca6 0x82403a89c4823f 0x2002098c4d307f6)) (q (w 0x2fc0378827023e 0x209c40081930232 0x200205fc0bf00de 0x1d44ce41198182) (w 0x1bc05f8118823f 0x2e9c104807280df 0x1bc07240738ca6 0x101446a406f8002))) (q (q (w 0x546401880b017f 0x4e20adc7ff101e 0x19fc12681638756 0x18f42f58ae10c0a) (w 0xc241818307067e 0x292c6de8081010e 0x20d40158bc512ea 0x374418882b0f7e)) (q (w 0x20e20b2c2dd096e 0x209c4228841017e 0x596037815b02ca 0xf20b6c86f0bd5) (w 0x1bc3fa87d510b6 0x37145a7403d8bba 0x1bc0b28ca5007a 0x20e201ec16515fe)))) (q (q (q (w 0xf441388410bba 0x664015403d80de 0x5c62d5848d02cb 0x5ce40287b70ffe) (w 0x32ac330860f1ae1 0x5de207844e82eb 0x20140b2834b08a1 0xd2c0ce41658f6e)) (q (w 0x59661485f902ca 0x1d45534179807a 0x214c3a788e9081e 0x5e407e803c82ff) (w 0xfe41d8883e81fb 0x1d457083ff049a 0xcf40158bc511aa 0x19ac31e8cab067e))) (q (q (w 0xb7401e84b71b7a 0x211441d87c302f2 0x3f441c806f1082 0x1be17e8b4e807b) (w 0xf407e80b91089 0x16ac418403d8002 0x11a433940b99792 0x177457f40fd83f2)) (q (w 0x90c28a878e82f3 0xcfc19e8ae1159e 0x250c3308cab1c6a 0x12dc30a860f1322) (w 0x12cc29f418585ba 0x93457041878962 0x62e11987e48313 0x17120d0c08d0fed))))))) (q (q (q (q (q (q (w 0x68e29284791aa6 0x184c0d4c08d0255 0x6b66de863d0cd6 0x6b60d685ab0255) (w 0x68e01e81730346 0x6be5aa82330ff5 0x6720d9c1a302b5 0x183c2398133011a)) (q (w 0x21dc1a0879112ce 0x19220dac877154a 0xf40c9813308e6 0x6d405f85ab0346) (w 0x6d60d981a3007a 0x1864064857b16c5 0x17cc44185e30cee 0x20419f86f90bd6))) (q (q (w 0xc0c183840b010e 0x235401589751742 0x1efc41a81c3978a 0x68c0da88311056) (w 0x2d5443f41a38366 0x21243e381708367 0x71611987ec836b 0x68c0dac1b51051)) (q (w 0x726376803c8347 0xf40e4842510b9 0x278c48941a38346 0x14c01485d511d6) (w 0x27b401e41c9894e 0xffc31641cb8346 0x3dc49d850500ea 0xf40d183bb0722)))) (q (q (q (w 0x1e140ac8936839b 0x1d41a086fd0ee2 0x2124427802b12ea 0x72c0e688030f8e) (w 0xf40d180430776 0x7365a981028397 0x68c0e584a710f9 0xd0c56441a3807a)) (q (w 0x68e00081a28397 0xf520e7cc2f1005 0x201425b81cf103a 0x36a438585791006) (w 0x2ed448a8a8f101e 0x1ffc40788031022 0xe920e7cafb0a76 0x2bec0d641d582ba))) (q (q (w 0x6b601e81cf007a 0x1fe43c8829b0461 0x22bc14141cf901e 0x21dc6db808d12ce) (w 0x1ffa0ebc83510a6 0x70c418415182a2 0x6840edc82b0f7e 0x212467d802a83bb)) (q (w 0x75c0a881dd0f8e 0x40d681a30326 0x2af434386e6835b 0x68c01e8043095a) (w 0x4460d184ad0222 0x1664183839f009d 0x194c34381ee809f 0x12b40ebcabd0086))))) (q (q (q (q (w 0x7b60d181ad007a 0x62c08382fd00e5 0x68c256811103da 0x68c2568e15035a) (w 0x2d22039c001035a 0x280409983a10aba 0x44620d824d18ba 0x11e40468e2304a1)) (q (w 0x2344ce418b884a 0x62c43f83431b6e 0xf40398835101e 0x6b60d1819308b2) (w 0x10940eb8e0d14f5 0xf40d681d78086 0x23fc58241ad80e6 0x36a433081370682))) (q (q (w 0x217c3ee870083db 0x203c0c98459106a 0x65a0d6c1ad0ff2 0x30bc30c84670266) (w 0x7c62128a7b01da 0x116442981ad007a 0x20420d6c0730326 0xf40c5877d13b6)) (q (w 0x7ee40187ff00e6 0x109459a89231225 0xf403981fb0886 0x10946f680e283f7) (w 0x20320fec7ff0326 0x11ec4b4890d03ea 0x109459a818b03ff 0x86e09989128407)))) (q (q (q (w 0x876039803d0b56 0x20bc3228cd51729 0x7ec0d18193043a 0x1aac233819e843b) (w 0x36d4112cda9032e 0x109459a821d0406 0x267a101c073007a 0x1e1409b8cfb0152)) (q (w 0x62c42a81ff0326 0x2cd4101884d1052 0x1cc01e81a3084a 0x119c52d40a983f6) (w 0x36c3c68b8b1532 0x64c04680e3080a 0x335412686548317 0x64c0c5882f0c8a))) (q (q (w 0x7cc0fa85d483f7 0x109423e8969121a 0x39400080a883ff 0x80e24e85708153) (w 0x2a20f3c1e70501 0x75e01e807303ae 0xbf453d80ed0165 0x1dea059c07d084a)) (q (w 0x87619d8341143e 0x6b40eb80b30151 0x20d201ec03d00e6 0x1ce42f87dd02e2) (w 0x20fc42681bb0f15 0x542f186de8153 0x20c068854d0272 0x20243f28db90746)))))) (q (q (q (q (q (w 0x1edc3ff880f1006 0x2ce61485f91002 0x6b661485f91795 0x13d428a8c0d1811) (w 0x6ee39083ff049a 0x4e427e80891151 0x33244148b4d1922 0x6b40dd89831072)) (q (w 0x12ac39e853b0b52 0x2cc01e8ba1142e 0x12ac39e8ba1142e 0x22629d85a9007a) (w 0x222059c3410bf9 0x8cc407408995f6 0xf4255873c835b 0x1a840a280a28377))) (q (q (w 0x23445b40a39852 0xb74051883d107e 0xb740d680d90972 0x2e8450b8c290bf2) (w 0x172051c03d0326 0x2bec05141d7974a 0x14ec2d480890376 0x28e2558b728113)) (q (w 0x34427984ef0e75 0x6ee40787b7100a 0x26ba118c0750fed 0x2b0a044c089007a) (w 0x8d66de85fb0536 0x17211bcc1101a1 0xc7c3c2423d85fa 0x8da128c133026e)))) (q (q (q (w 0x329405780f3012e 0x202c6d481770e76 0x22401e880f1006 0x33bc05f8bc881e7) (w 0x16ac0ed40bf8326 0x22403980bf817e 0x95616e81a483b7 0x64c0ed84b91051)) (q (w 0x12ea0edcc290bf2 0x1eb471a425b9822 0x2c3c07c80470bc6 0x6403a825b0ff2) (w 0x21dc44c8145169a 0x64c42f87dd108a 0x17e46d486611b7a 0x1a4c068425b9852))) (q (q (w 0xcf419f8d6484db 0x1fd40308bc5148e 0x1ba43f887ef0f66 0x9b4119803d1b52) (w 0xbca12dc03d04b6 0x104417a858f059a 0x25ec4ba8bc50412 0x36a437488e9070e)) (q (w 0x71403a814d0d86 0x213c5a68a4b01da 0x96c41c88531096 0x2242d4803d03b6) (w 0x1ca079c0f309f2 0x202a0edc4ab10fa 0x21f4044825b9946 0x9b601e80f30956))))) (q (q (q (q (w 0x19840c98d1d0db9 0x18f461485f91b52 0x1efc0e142719b7a 0x70e46a84051056) (w 0x22407981dd03b5 0x21f20eec03d04da 0x21f40ee426d8956 0x77601e80f30956)) (q (w 0x11f45014275836a 0x14f405983ff0f0a 0x142428985150486 0x135c37482750776) (w 0x200c425884f1b52 0xf425581db03ba 0x542059c0f30112 0x2fe0448073017e))) (q (q (w 0xf404486930975 0x8d43fc40bf817e 0x382079c84510e2 0x6c5e28ac30102) (w 0x1ecc3f582611496 0x17ec0c987f30fe2 0x2fc05780f31b7a 0x3cc037803d0166)) (q (w 0x2fe05980bf015e 0x146419e829f07f9 0x291c4ba8ac30102 0x212c4278b4d18f6) (w 0x2134401884910a6 0x36a437480bf1072 0x36f42fd814d0d86 0x2fe01e80890166)))) (q (q (q (w 0x1cc0e1827102b5 0x25aa070c08902b6 0xc1c040827f0752 0x291c63d89750606) (w 0x201c6dc8bc50056 0x1edc40788091016 0x1b0c6d486e9100a 0xea2079c03d029a)) (q (w 0x13fc040833d1afa 0x127c4ba8bc512d6 0x21c443b8db70056 0x1b0c42f87dd10d2) (w 0x39c3eb4151829a 0x106c0998c41006a 0x13fc1d0845d08c6 0x37a424f847d12d6))) (q (q (w 0x1f54432886d0372 0x285c6de85fb0b52 0x1f340c440359742 0x1c62073c86310ae) (w 0x220c2f18aab053e 0x12cc2f985eb0dca 0x39c26b8a47110e 0xcfc3fb83070102)) (q (w 0xd44ba8bc5067a 0x12ec00a80f302a2 0x36a4374866105ba 0x36f431e814d0d86) (w 0xf40c98ba1142e 0x196201ac3db0886 0xa6c23e85650836 0x21c43fc81cf093e)))))))) (q (q (q (q (q (q (q (w 0x17ec0a689a310d2 0x8cc3f840f39b7a 0xcf404083a882a3 0xac523820d12d6) (w 0x286c63d8ccb00c2 0xf6c37487f30fde 0x54426b88871b52 0x1bc01e814d0d86)) (q (w 0xd405780f304b2 0xf404480b301c2 0x6d201ac0bf0886 0x6741c3807511d2) (w 0x212c42782511546 0x260c426880310a6 0x268c50b80bf006a 0x5345d085f90d86))) (q (q (w 0xf404480b31852 0x2263898800806b 0x1c4c43f40b39022 0xc1c13340bf908a) (w 0x2df42d9881b1252 0x15e4462834316f2 0x3743e1883b108e 0x1c5c35586610a76)) (q (w 0x72c41b40e19b52 0x34400a80e112e2 0x36a438b80b3017e 0x200c6b8882881c3) (w 0x3ce61485f91072 0x30a435081450179 0x211c68887ea817b 0x38405f8113017a)))) (q (q (q (w 0x36a433080f30166 0x13e45978035007a 0x147a05ec03d0956 0x21f443f88450fa6) (w 0x2fe407887f0686 0x2044389826d1001 0x1d411b81ae81c3 0x30a42fc81931bd6)) (q (w 0x38443e8b550227 0x37bc01e84ab017e 0x1c9205ec0bd006a 0x193c49289530ab6) (w 0x2fe1a186610cc6 0x204440385791161 0x44a070c80f1016 0x21e42ee883710fa))) (q (q (w 0x2d5407084ab10fe 0xd405e803d01c2 0x14a205ec0351bde 0xb7408b40e18c7e) (w 0x158406780e10542 0x53433589a316fa 0x36e46de85790e5a 0x20143db880f1022)) (q (w 0x20dc20b8aae81c3 0x25ac3a883a10342 0x21840688e1709e6 0x21ac439849f0fc2) (w 0x8d434b84208227 0xcfc07c84310be6 0x16d42b28561067a 0xa6c17e8433041e))))) (q (q (q (q (w 0x1b0c4d181130ff6 0x36f424f814d0cd6 0x21fc43087e110e6 0xd405e80e110d6) (w 0xff45f74113807a 0x3845aa8112822f 0x44e01e8035017a 0x25c01d810d006d)) (q (w 0x177418488370ee6 0x320c43f80d10b3e 0xdc03787fa806f 0x2a8c3a88209070e) (w 0x21e424f817718f6 0x1c2c435887f10e6 0x2d540a686c31b52 0xd401e80e10226))) (q (q (w 0xd601a8def017a 0x161418c852309fd 0xcfc2f986e50e0e 0xde0a689a3067a) (w 0x17ba037cd7d0b02 0x6744b580190092 0xa7c18d83190c32 0x17cc0fc87070b0a)) (q (w 0x30a42fc833d067e 0x148204bc14d1346 0xc0c1838a4704d2 0x31c14b88ac817b) (w 0xfe2070c619118e 0x228c5e441138762 0x6262f888dc82b7 0x1ffc05880d1002a)))) (q (q (q (w 0x50c40787b7100a 0x5601e8801027e 0x203c00a81bb03ad 0x2014703815b007a) (w 0xf401a8807101e 0x26bc67740159006 0x2102058c1930342 0x20ec70380b11146)) (q (w 0x2c60a28845107a 0x13e44ba80bd1789 0x1b209fcda90dd2 0xd401e80150162) (w 0x67c2338196802b 0x200c01a82248163 0x6e620983fa82b7 0x36a435581330161))) (q (q (w 0x10942c187848163 0x4dc09980350162 0x4dc0588854826f 0xd400a813302b6) (w 0x17142b3898c802b 0x1132058c52513f2 0xe8409c81b7000a 0x20439d841707f2)) (q (w 0x1edc0c984cd1bda 0x67400c80750d42 0x1630c8c290bf2 0x201c40288a31005) (w 0x203c40080051016 0x1601e8015006a 0x38d409bc1530cc9 0x26bc2d5883482a7)))))) (q (q (q (q (q (w 0x21dc660817e8377 0x1cc42984bb0726 0xb840e0417f8376 0x2eec121874f0e32) (w 0x36dc46d41bb9a6a 0x1d438088350376 0x36f430c8b4d0c7a 0x21fc422817f0ff2)) (q (w 0xf442f87dd10d2 0x240a0bfc005002a 0xf145658b3f000e 0x149405885c509ea) (w 0x31c08b4007804e 0x2d24040833d067e 0x20ac0ce824d172a 0x16ac2fc882d105e))) (q (q (w 0x1c058cc290c32 0xf401a80e5135e 0x20ac3df80bc800f 0x16ac6558e35105a) (w 0x1ba433081931a3a 0x373c0ce81bb9b52 0x1c01e80b109f2 0x2c600a800502fe)) (q (w 0x17e40ce8075046d 0xf40bf80b11852 0x212409f41c1802a 0x4fe427884b0f8e) (w 0xcf419f830711f1 0x21244ba8bc51692 0x4fc42782dd109a 0xd401e86190382)))) (q (q (q (w 0x54002817f000e 0xf1c0ef8dae827f 0x1da419d83c90796 0x10cc20a889d0f12) (w 0x1fc43a381ed01ea 0x7066d486610326 0x70455184af1145 0x53436188e9070e)) (q (w 0x9646d4817700ea 0x140bf8007006a 0x17e40ce86190162 0x5401e813f1852) (w 0x1e0bf813f038a 0x1d442a82370d81 0x140bf8847169a 0x6bc003803d002a))) (q (q (w 0x16002817f000e 0x1ee2003c1931bd9 0x10c21280d70616 0x67403a80070163) (w 0xf40ad8c290bf2 0x1e01a8005002a 0x4fe23c83d70f2d 0x109418581f30ba9)) (q (w 0x12a40adcad10086 0x13e40dd807282ff 0x1ce61485f9033a 0x2e641488a45118d) (w 0x11e403984a90baa 0x7d40ad4073884a 0x280402f80730616 0x1d4212891301ae))))) (q (q (q (q (w 0x4fc61485f9033a 0xc2c06b893480bf 0x6a402184251226 0x30a42fc819d00ea) (w 0xd401e800700be 0x2802003c005002a 0x109436684a9076a 0xf40038035000a)) (q (w 0x1b340be84a8802b 0x20443fd81ed0f26 0xd401e8007002a 0x2eac4c94005800a) (w 0x20043898802800f 0x1402fcb55002b 0x35e1a6858080e7 0x49615181250339))) (q (q (w 0x4fe01a821b00e5 0x1d448980b11bd9 0x2042f185288163 0x4fc058819c82b7) (w 0x1cc01a8c290bf2 0x145aa803d0326 0x234423d877c8163 0x12a440183b5124e)) (q (w 0x1401a803d0d9a 0xf60588ba500e6 0x1f2c03e821b11fd 0x1cc058803d0686) (w 0x198a002c035000a 0x400240358bc2 0xf62938ad8800b 0x20dc3a88e070e1d)))) (q (q (q (w 0xcec56b407390aa 0x2d5440140b18b02 0x4fe1ff872100e6 0x1427580b1007a) (w 0x5f620c890a8163 0x2c40d4c4190079 0x8fc14240b1800a 0x10fc0f18601160e)) (q (w 0x8bc49f8c991afe 0x377c29883cd07a2 0xfb410481931b0a 0x262c14641af800a) (w 0x6bc09f8a5914ea 0x1405884ad07da 0x2a245c08cc2827f 0x10642758a5911fa))) (q (q (w 0xd3c24b8c76835f 0x23438141bb932e 0xd0c32841c1906e 0x70e4008827107e) (w 0x200c67d834312b5 0x4cc0e081c30b62 0x15dc16c81bb031e 0x24cc4ca82f11a62)) (q (w 0x324c47e8a890a2a 0x8240c98a5915b2 0x13ac265838707da 0x12b409f81af155a) (w 0x4fc20c80050162 0x2942538ce08163 0x377c2988bea814b 0xd3c610413f8b0e))))))) (q (q (q (q (q (q (w 0x36540c88663132e 0x24cc2d382f505a2 0x2c1c0dd418f8b12 0x2ba40f1818f061e) (w 0x29456c85151926 0x2fe20c7c4eb027e 0x10fc0c741918ad2 0x1409f819300e6)) (q (w 0x1ffc03c8808831f 0x19ac084873b1002 0x51c039870d0d6e 0x64c09f818f07fe) (w 0x1ce00280b1014a 0x23f4544830d06dd 0x14058819314b2 0x1ce039841900e6))) (q (q (w 0x10fc390806d06f9 0x2141144079820e 0x1b8455540858c7a 0xc141808acf0c3a) (w 0xdfc4c88661048a 0x239430a860f120a 0x20e4036884f0eca 0x33ec40187c71092)) (q (w 0x178c2b5819e814b 0x183c48a889701de 0x19843348081010e 0x1efc677876106fe) (w 0x102c71a882b0ffe 0xc8a058c193080a 0x91407e413f96fe 0x214207ec655092e)))) (q (q (q (w 0x17cc33b841d08d2 0xc1418080fd067e 0x1efc67787610162 0x1014205882b0ffe) (w 0x29414c80b90326 0x1cc25b85950326 0x2a9a052c005087e 0x2e60c98bc91a3a)) (q (w 0x8b457086e51555 0x23404087bf0ec2 0xb0c13480851bda 0x38d465585410962) (w 0x26444d980b9114a 0x1ac4335863d11b2 0x10fc0c9870d0d6e 0x336c2958ac08173))) (q (q (w 0x1b467d80110292 0x2e440188291072 0x4616e84b70326 0x294008819300f1) (w 0x1e0a008c00500e6 0x21e44058343011a 0x2fc6554079880a 0x1ffc41b89710686)) (q (w 0xa6403c80a59062 0x213c1a1817480f3 0x200c414883910aa 0x97c06a86b6817f) (w 0x1edc400881108d6 0x23419040d5900a 0x259a07ec84110f2 0x208a0a3cd710c1e))))) (q (q (q (q (w 0x7c54b88b3073a 0x19a44ae891504be 0x211c1a18cab0cc2 0x3f40a387c31076) (w 0x294413401f81aa 0x7e05f8079003e 0x202c3fa83431311 0x204203ccbc910f2)) (q (w 0x4400f40a5859e 0x182c3ff401180e6 0x38f4007886c803f 0x2dba06ac831004e) (w 0xcec33380b109aa 0xf9c5348515087e 0x7c06a8587004e 0x61442640b18532))) (q (q (w 0x20e44278d711c7a 0x200c3e388491052 0x35405880b881ab 0x2c625b859505ba) (w 0x10fc19d86d90ec1 0x6fc202802714d2 0x31bc14c801f028a 0xcec36c8c468173)) (q (w 0x35603687ed0c06 0x2c406a80b90e41 0x21e468e8a6e8163 0xd465540b98326) (w 0x2e420288370686 0x20da00fc299003e 0x29448c803581ba 0x2c405f801f0232)))) (q (q (q (w 0x7e00280730022 0x303a039c43f0ee5 0x1b7c2f180a58716 0x1a2c50b80830a9a) (w 0xe8c5d081390bf2 0x1ffc6dc88091852 0x382041c7b7100e 0x285c5e28d7d006e)) (q (w 0x5345d0849f0d86 0x20b441587bf105e 0x5142d580050b2a 0x14ec2d4873d0106) (w 0xd456940838956 0xd0c23586ae806b 0x20c5698145006a 0x20e11c8ad2806b))) (q (q (w 0x210c153843705e5 0x1a7c5b887e30b4a 0x31fc29a811b1912 0x8e436040b187fe) (w 0x7c01a8083028a 0x1bc5e24035800a 0x211c39e883f093e 0x1f0c400853b0b2a)) (q (w 0x53436184ab1076 0x2d54400406f907a 0x145d08a1700de 0x153a00fc035003e) (w 0x4f41fe406f8a4e 0x8e406040838282 0xd4002801f1002 0xd606e8172803f)))))) (q (q (q (q (q (w 0x3bc5bd833f1379 0x10fc3b08cab12b2 0x36a45258b4d0cc2 0xd441588310f7e) (w 0x7e00f800502e6 0x1f0c41d8171104d 0x24b200fc0f3003e 0xe1c2338b77024e)) (q (w 0x276454b825f0742 0xffc114868d0d6e 0x5f44858b810e76 0xd627587b7100a) (w 0x248a05ccaad14a1 0x67c23a877d0fb6 0x4cc0ce860f0d56 0x1427584430172))) (q (q (w 0x37b400280351022 0x2ef201ac7ff0326 0x10d4071845d07fe 0x12b42658aad09d6) (w 0x64c6f680bf89d6 0xd601a80050ffe 0x36140fe8ae518d5 0x2a2206ac30d0ffe)) (q (w 0xc342c382d317be 0x1401a80d481bb 0x1edc40289a0806b 0x7c01a880b0ffe) (w 0xef41ff803c806b 0x4cc046819d11b2 0x23405f403d8172 0xf6002801f007a)))) (q (q (q (w 0x36d205fc1231bbd 0x2e627580b90fb6 0xfb4104824d0525 0x2e4256882f01ab) (w 0x20dc1a1871d03a6 0x1400f803d017e 0x30ec147403d806a 0x16842958c4e8173)) (q (w 0xed416d83d8817f 0xffc20484790a56 0x4cc52940e19702 0x3841de88d9033a) (w 0x2fc002801f011a 0x30e2070c005003e 0x1aa40ea806903c2 0x36c23c86710172))) (q (q (w 0x10fc1ff8409080a 0x140c984ad156e 0x144718827280d3 0x118c32481e100ae) (w 0x37a435483b703aa 0x19c405c88a50326 0x109c0028479156e 0x135403480e3003e)) (q (w 0x12b400f808d087e 0x146002803d01c2 0x17141af81e10049 0x10146e682db0a6e) (w 0x38a012c3ff0812 0x2e0423c80251576 0x3842568ab700a2 0x7c0c9843f011a))))) (q (q (q (q (w 0x4fa012c03d000a 0x674308892b0b4a 0x7542398b9f0266 0x258c1a181930efe) (w 0x146263808d096e 0x278c034cb5b08c5 0x1443388b1b0782 0x21437a405181b6)) (q (w 0x234459854310c2 0x144070c4050173 0x2892028c00509aa 0x1aa4046877f08f6) (w 0x64c20280db81b6 0x64c06d40f38fb6 0x2141de40db8fb6 0x36c04680b90962))) (q (q (w 0xf401a805101e6 0x922028c01f004a 0x36e0c986490e62 0x36c0ea867100fd) (w 0x94028808d095a 0x1354070801f007a 0x267206dc025006a 0x2346f488790686)) (q (w 0x1a345a88a9681c3 0x101405c84b1010a 0x36c256808d01c2 0xf401a802500a2) (w 0x118c2958708804b 0xed461640518782 0x14455b8c4a8173 0x2e0405c87c10782)))) (q (q (q (w 0x4ac23c80bf0fb6 0x171429b8cba80a3 0xcec4ba40bf953e 0x2adc4188479017e) (w 0x94028812b095a 0xd400f8005007a 0x2e646a180e2804b 0x7ea01ec425011a)) (q (w 0x1460e4842508f6 0x144486895500fd 0x142128b35007a 0xf600f8035004a) (w 0x10940cb8b351b69 0x20dc38e846703a6 0x335424b405181ba 0x199a05fc46708fa))) (q (q (w 0xcec28a8b8109aa 0x2c8453488331976 0x4ac2c38bdf017e 0x9401e80511062) (w 0x9600f8005006a 0x27c4701826b14fd 0x6840b94035931a 0x127c0888af8807b)) (q (w 0xd4417847916d6 0x20b4255812b0ffe 0x285c0a689a30ffe 0x1862028c01f1742) (w 0xcfc47081f9131e 0x21c0408305067a 0xac5e289750ec2 0x1efc4158005087e))))))))) (q (q (q (q (q (q (q (q (w 0x20c43ff8da90cc2 0xf6012803d00a2 0x119c46883c917e1 0x67430786ab033e) (w 0x12a431a89130266 0x101c39d8ae500de 0x251c071880b07fe 0x14604684251086)) (q (w 0x385a037c1090161 0xa4419183270686 0x23d403784a90aea 0xe84607406f884a) (w 0x10f423d838711a2 0x1bc0c5815d173e 0x183c49586890cc2 0x4cc0ce86110c2a))) (q (q (w 0x10944a380e31226 0x940028051011a 0x1afa012c01f007a 0x3352028c00511ea) (w 0x1be4ba833b14d6 0x7c01e802500a1 0x12b40d74025836a 0x1d7201ec4eb02fa)) (q (w 0x1c9c4354051887e 0x2fe01280e48163 0x1d7206dc1f5029d 0x10fc03a8ce911ca) (w 0x11442fc80f501ee 0xe4447480751852 0x41408780da81bb 0x3862bb86fa81b7)))) (q (q (q (w 0x1fd466588f30ff5 0xac2071ca1b0fe6 0x3ce57e89570852 0x3f641e871310d5) (w 0x492082c0751775 0x18642fc80c7057e 0x4466148b49172a 0xe3208cc39d0719)) (q (w 0x3ee07d80f9137e 0x21c14e82950f39 0x5342fa845105da 0xbac15e82a48237) (w 0x114109808705da 0x4960cc891e8247 0x19340a5812302f5 0x1f7c694412391b2))) (q (q (w 0x279452a860d07fe 0x14042bb8da2824f 0x119c22384490df6 0x4ae6178ba1142e) (w 0x1cec4088d271015 0xf34468413f9002 0x52648383af028f 0xa5c620844b064d)) (q (w 0x18220a7cdbd0bf6 0x53c0fc83fd111a 0x189c2818519074e 0x285c3d987ef1436) (w 0x1fc410a820d1742 0x1e8c2ee87aa829f 0x25aa0b9c79f02bb 0x268c2b2841b194e))))) (q (q (q (q (w 0x101c3234175829a 0x21f440a88cc82f7 0x5443268a0c830b 0x2bc14d82dd1b7a) (w 0x1aea057c00105ba 0x17fc285808f0a2a 0x353c00c80470486 0x84c48f88db05da)) (q (w 0x198414d83db1c6a 0x193431e8da90dd2 0x21dc43480011b7a 0x203c42987dd10be) (w 0x2be2558005015e 0x2bc0c5c00104a9 0x54a057c4ab15ea 0x203c26b82dd174a))) (q (q (w 0x201c40580010426 0x411940af815e 0x2aac35d808e82a7 0xbb42ff86e10032) (w 0xc641258d4f0c3a 0x1ba431e864d067e 0x2fbc17c82f70cc2 0x36a46de8061123e)) (q (w 0xf6c00282dd178a 0x443b885f0fba 0x54c429886919d6 0x23e0c582dd015e) (w 0x23c2c0833b0afd 0x177441b408f8002 0x203c00081b2815f 0x2a1a047c08f02a6)))) (q (q (q (w 0x67c62441538956 0x119c301833b0f96 0x54c6d486ab001e 0x7a0c5c08f05ba) (w 0x62c0b984ab150a 0x3c47a8026803f 0x23c0c5801f031f 0xb741b7401f8002)) (q (w 0x236c02382c08317 0x65e3db8807123e 0x161c4ba833b0c49 0x44c04e86a88343) (w 0x6840e387e713c2 0x7c0a9800f08ce 0x7e0478da90d56 0x27625a84af0ac1))) (q (q (w 0x2b745e282dd007d 0x273201fcda90cc2 0xfc405819509c2 0x63c6de864d05ba) (w 0x7e000808f003e 0x25d455c82f7032d 0x1984402880b178a 0xfe6de863d1b52)) (q (w 0x40a089c2fb00e5 0x40e1dd838116b6 0x37ac04080871179 0x2ae419f87b10fc2) (w 0x36a43308cab16aa 0x1eaa0cbcdbd11b2 0x1ca03cc19700f2 0x36a43308b5515ba)))))) (q (q (q (q (q (w 0x1cc5aa887880e7 0x23c27c803f003e 0x44c4e6401f8002 0x36f4326886b0426) (w 0x1ce1a3801e807f 0x44e32b89150ef1 0x65e00f84ab165d 0x6be5aa87150ee5)) (q (w 0x6ce42a804d188d 0xfe0598b55007d 0x65c01f81b31005 0x7c2558035011e) (w 0x6ac51a403f8002 0x12744ef8387087a 0x53436186cd084a 0x1b42059c2dd06de))) (q (q (w 0x2cc403886b009a 0x2c1a789d4809b 0x204416784070e76 0x36a433087ff1002) (w 0x65e5a08ce08167 0x2c0e883e3123d 0x12744ef80410f26 0x20dc4358847032e)) (q (w 0x1b0c61486a10d16 0x2cc5aa818f029a 0xb740c7804d06de 0x23c039803f003e) (w 0x200c0848854803f 0x36a4330818f003e 0x4047803f00e6 0xfe1ae8948803f)))) (q (q (q (w 0xbe417b833f0cd9 0x2d54020c975029a 0x1f7442f8877178a 0x7c25b84f90466) (w 0x1292026c1ad0536 0x402640738cd6 0x23e4b98790809b 0x2b66d48661015a)) (q (w 0x214c056810910fd 0x6b46d486610466 0x5545d7404d809a 0x136000804c815b) (w 0xa4029831d0875 0x68c6368029894e 0x13602682dd003e 0x7c16e80dd0021))) (q (q (w 0x2c3a54011809a 0x14241e38be880a7 0x16fa059c52b0a22 0x3762c6852b198e) (w 0x1344058add00a1 0x170423f836080a3 0xa6c2b085770b7e 0x268c06e852b00a2)) (q (w 0x1346d4814d0cc2 0xf1c4cc40dd893a 0x15842bb85bf0b82 0x268c29680510536) (w 0x36a40a680dd0cc2 0x2f12028c0b3093a 0x2124427829b0082 0x13e402888030f8e))))) (q (q (q (q (w 0x7c2d48595096e 0x1c841c24041809a 0x242c0be83ff087e 0x13416e804109d6) (w 0x1a2020c001003e 0x1192028c3b50a5e 0x2c3c2b281330836 0x1a60a689a30536)) (q (w 0x1a2059c0bf0f35 0x37624e82430a0e 0x55602183bb0d21 0x2cc0c180ad0ef9) (w 0x202c40188110ffe 0x2fdc34a804101ba 0x554121825d00d2 0xed4028849d0a1e))) (q (q (w 0xa6c39187fe80d3 0x1ba44d1856512be 0x106c6f78da9029a 0xf3c5cc8001120e) (w 0x7c16e80690a2a 0x146028849d0082 0x2e3c56684350589 0x34e46c28b71155a)) (q (w 0x7c026805109d6 0x46008879a80a3 0x5344d1809d00f1 0x4414d804105ba) (w 0x270408087b88023 0x1d744f086eb0e76 0xbec1a783ff081e 0x20045e28975059e)))) (q (q (q (w 0x10400f880b1022 0xcd2034c19307b6 0x2f144ba8ab905ee 0x2743f0887900f3) (w 0x268c06087130536 0x13e46d4814d0cc2 0x440348595096e 0x104026801f1bde)) (q (w 0x10fc0d740118002 0x134408885500d3 0x4028805f0082 0x347c2d6847680a3) (w 0x18f44d1862b159e 0x36f40a685eb0dd2 0x25d417b82f91b52 0x20144058811178a))) (q (q (w 0x7c25b84f90f6e 0x17e020804d0b2a 0xffc0c286ff0335 0xa6c1dd893b16a6) (w 0x37bc43e849d00be 0x98c020801f0022 0x7c0268bbf00a2 0x2d5405788788023)) (q (w 0x37840208011194a 0x460088041194a 0x1644698843f0625 0x7c02682dd0022) (w 0x14410082050082 0xb7411d40118002 0xaa405f801f0022 0xa400f801109f2))))))) (q (q (q (q (q (q (w 0x416e801f0022 0x7e3fe88648023 0x1e7430f829d1929 0xa04132801b0083) (w 0x136c65582f7050a 0x202c5e2821309ae 0x201c6dc8c8d1012 0x198416e87b7100a)) (q (w 0x1b0c6de863d1b52 0x136008814d1346 0x2b74438801100a9 0x36a4330886d0466) (w 0x372c4d840518022 0x7e41088515111a 0x2f1455c8281159e 0x36ec432815112ee))) (q (q (w 0x79c19d833d067e 0x1441268cb511a6 0xb74026829b013a 0x18f46d486e90cc2) (w 0x16a40a689a31b7a 0xfdc3ff404d8002 0xe841f183ff00ea 0x29c45178285070e)) (q (w 0x202c408821313be 0x1ba44038db91012 0x1b0c6de863d1b52 0x445d08a17029a) (w 0x36ec058405f809a 0x142056c29b049a 0x13402f80ad0002 0x79a026cdbd0c7a)))) (q (q (q (w 0x16ec12d405183d2 0xd34567405f9006 0xb7402f40af8a2e 0x17e008804d095a) (w 0x259c104865301b1 0x198471a82810c2e 0xb746de863d1b52 0xb744f5821f049a)) (q (w 0x2c66d48661095a 0x36a4330807910d9 0x5344d1829b013a 0x1e66de863d00a2) (w 0x178c06680e10b81 0x2b3c10880450a2a 0x38d414088ed0bd6 0x36a437486611572))) (q (q (w 0x1440a689a3013a 0x32d41268dbd0c7a 0x234c19f833d0676 0x4ac42040458536) (w 0x14a059c133127a 0x1e34059883107e6 0xcec1a08045109e 0x1e41268cb511a6)) (q (w 0x18f425b80b10b2a 0x1342d4829b1b7a 0x11602f818b0022 0x20da029cb5510e5) (w 0x37bc4b381af0066 0x36a443c804d095a 0x14c14d824d0e4e 0x4008805f008a))))) (q (q (q (q (w 0x3cc1658a9e8067 0xcc16e804592ae 0x24542628832809b 0x32ac2fb86690a2a) (w 0x119c28a86b280bf 0x17c19d8a691412 0xdbc5d187ff00bf 0xb740d6804d0952)) (q (w 0x200c40580110066 0xd343748ace80f3 0x2f144ba8da905ee 0x238c58c40b18466) (w 0x2f144ba840b05f2 0x2e8c2dd40b38f9e 0x1e405988108183 0x202440287b71006))) (q (q (w 0x1e6000880b0022 0x9f43718be710e1 0x446de863d0466 0x22341d440b38002) (w 0x81c5a480950096 0x7e435e821105be 0x17cc4b38281159e 0x214c6db82f7067e)) (q (w 0x25d44f58ab910be 0x18f40288233178a 0x36a46de86610dd2 0x1e4019801105ba) (w 0xb7412c80b3096e 0xb7407240958002 0xb74060836e8167 0x25402684a90066)))) (q (q (q (w 0x17c3cf40dd8022 0x1e12070c7a30f56 0xcec1a0805f14d6 0x2a82037c97500de) (w 0xe8441981a708ce 0x32444b585151082 0x213c6f4883118b2 0x2e8450b806f10da)) (q (w 0x1e405980dd01c2 0x254026849d0066 0x1e2019c0010022 0x13604a803300d2) (w 0x1ec447480750379 0x10fc06083910ee6 0x1346f7406985ba 0x21c2019c0010066))) (q (q (w 0x8cc6de863d04fa 0xd2c6e2404d8022 0x1d3c5e283f311da 0xb746de863d0016) (w 0x36dc438880f0316 0x23c02680110466 0x136119880f10a6 0x234c62c82910405)) (q (w 0x170c2df833b0a2a 0x136000804c80df 0x2fca03cc34113a9 0x1c8461783ff08ce) (w 0xcc04ac803011f 0x91c46d40b3809a 0x3862988dd081bb 0x152072c8f50471)))))) (q (q (q (q (q (w 0x3ce6de863d1b76 0x8443e68077006d 0x4f40a08d45067e 0x218c1268b4911a6) (w 0x193431e859501e6 0x2745d08a171b7a 0x4060a689a30536 0x2c8a079c2fb01e5)) (q (w 0x25dc47681d900ea 0x1da45a488d30266 0x4042dc80f310c6 0x2f1417b82fb05f2) (w 0x16a429d80110536 0x2cc6de863d00ce 0x12a4022804d0066 0x2ce026801105ba))) (q (q (w 0x384256876f1455 0x4416e80b309d6 0x2ce000804d0066 0x24240568cad101d) (w 0x18f46d4866105ba 0x40600880b31b7a 0xbdc095c2f91add 0x201c10980dd178a)) (q (w 0x1edc40288091b72 0x36f431e80330a76 0x506008814d0d86 0x21cc43180f300e5) (w 0x4042ca8141015a 0x440598dbd0c7a 0x1b3404440738002 0x4403984a905ba)))) (q (q (q (w 0x1ce40180b31022 0xfe41c38b891779 0x21fa044c4130372 0x2b66d48661195a) (w 0x18f44398dbb10d5 0x1cc00880b31b7a 0x2134389883e81e7 0x1cc5aa80f28203)) (q (w 0x2cac1b740738002 0x276c389877d1002 0xbd46988a790ace 0x13ac4088803178a) (w 0x2cc0198995095a 0x4402682dd00e6 0xcfc3eb8c5881e7 0x2d542c088730fc2))) (q (q (w 0x3cc5e282f705f2 0x127429d8ba1142e 0x1cc0598033132a 0x4008804d05ba) (w 0x7d40f783ec8023 0x136048879a8067 0x443f28b550ff5 0x2ce008810680e7)) (q (w 0x3ce2138cc7179d 0x154200ac0151021 0x443fa8739081e 0x2f637480bc8283) (w 0x5466d48061178a 0x2f65e28da90179 0x1fe43f88b5502a1 0x1ecc3f781290fea))))) (q (q (q (q (w 0x55627c80110fca 0x1e9c5aa80bd12e9 0x1ebc3cd87950f4a 0x13e41b680050f56) (w 0x1ce205ec00102aa 0x1dec3f681770016 0x1e640308da90682 0x1f9409487f50ff2)) (q (w 0x26aa0aac0050022 0x12ec461803b021a 0x82447680750f46 0x1bbc6a88bef0c7a) (w 0x1e9c5e2824d1b7a 0x1eac3d7879b0f52 0x2f60aa80bd000a 0x2f20bbc3ff0cb9))) (q (q (w 0x2f6000815506da 0x1eba0aacd511789 0x1e8c0088799046e 0x6442e0417d800a) (w 0xd4292833b0956 0x2f143d882f50b02 0x5f4016802f0212 0x3446d486610f36)) (q (w 0x1e643d780bd0f46 0x23ba016c0050022 0x18f4016817d00ea 0x2f6a016c0051b7a) (w 0x4460181b103b2 0xbc03c877a805f 0x36a433080110fca 0x1fe452f8c0a805f)))) (q (q (q (w 0x44016802f1b52 0xa1412583fc805f 0xcf419f80c30506 0x1d404d89d50f6a) (w 0x36f4330863d005e 0x1fbc3f2802d1b52 0x1fea017c0110fe2 0x2754084833b0afe)) (q (w 0x13d203ccda90cc2 0xf8204dcaaf19c6 0x26c1ff8bef0e42 0x285c03c8ccb0fe6) (w 0x443f28ba1005e 0x4016836d017a 0x165c555853e805b 0x1af437284a10ac2))) (q (q (w 0x268c10b85f30632 0xc1c33086e90c7a 0x36f40a6833d067e 0xbe4ba8bc51b52) (w 0x1ec462d834313dd 0x1e8c636810b13da 0x13e4636802f0f56 0x4425b87950f4a)) (q (w 0x1401687af0f36 0x18f419e8062805f 0x18e6de8975178a 0x24ec09883a11115) (w 0x285c1ff824d0722 0x36f45d088d50c7a 0xb43cd802f0f52 0x143d180050f5e)))))))) (q (q (q (q (q (w 0x41c11d402f8002 0xbc1b6802d0022 0x10ac0b0846080f3 0x13a04dc0430f6a) (w 0x1fec037805d0aee 0x26c3f5871308d2 0x1c2c50b83ff0dd6 0x36a45d0872108ce)) (q (w 0x1f9425b8063185e 0x1fe401787ef0f66 0x1fcc01680b30022 0x1e400887ed1996) (w 0xb6000802f06da 0x13cc01581050e75 0xbe3db88050f36 0x1d403d8bbb0ea1))) (q (q (w 0x30a45aa85f91bd6 0x134255887d009f 0xb2017c02f02a6 0x171c59f405d8342) (w 0xec41e6852b0c06 0x18e016800f1a6a 0x132449187290ef9 0x1be01680d30886)) (q (w 0x24c04286b7027d 0x1cea03cc80500ea 0xfe41ff8415002e 0x20143db83bf00f2) (w 0x1a4200bc8111002 0x16c411085150402 0x15dc2d181910762 0x10a415681150ae6)))) (q (q (q (w 0x200400b87b90d32 0x200c031881100de 0xb41b780d30f36 0xbc0314017805e) (w 0x143c121865480c7 0x4cc0ac834f1732 0xeec58d842b1452 0x1be01680d30086)) (q (w 0xdbc037804f0121 0x5e017801700c6 0xec469a8a631135 0xdbc069802f81ee) (w 0x732027c017005a 0xb41b780d30776 0x298c04f4063802e 0x200c07b83b100f2))) (q (q (w 0xb41b780d30f36 0x1be031804f002e 0x32c419d818d069d 0x3402b84bd01da) (w 0x2d4c1e8809f03c6 0x1d41d88bc114c6 0x34c21f80f70722 0x13c00b802d06de)) (q (w 0x13c037809100c6 0x2a041d88c4a801b 0x5c00684a7156e 0x36000802d06de) (w 0x209432087050b09 0xb0c00bc0870102 0x2e844ba802b0df2 0x36e45e287b90186))))) (q (q (q (w 0x165400887b7100a 0xb4069807f001a 0x2272027c04306de 0x30c08b4057875e) (w 0x1d240098745049a 0x1ec04080e700ae 0x18f419e833f00ea 0x36f44ba8bc50fee)) (q (w 0x10c069807f0022 0x13c016800d06de 0x372c3ba40138b52 0x1e6c61f83410a2a) (w 0x25d40098a170676 0x34c03f800d1742 0x4e021836f005a 0x111406180870f39))) (q (q (w 0x20443dc802b1afa 0x201440488071b72 0x25d4161814d0d86 0x385c08b404f978a) (w 0x39c061808110c2 0x2f543fb833f16aa 0x18f41618051009e 0x446de8975178a)) (w 0x1fc0068013009a 0x10c1b7802d01a6 0x27 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,33),(1,9298275986130812846194),(2,16644522015),(3,76473708761182573487153266),(5,10671595665),(6,1080993117078241438),(7,1139547610694778994),(8,1523767),(9,594280740172216624801960058912),(10,1135026965347516448),(11,4125806661722910723193922866702604712036941839),(13,517972787932028935),(15,8855491124144945102947),(17,56),(18,927843790100889631),(19,121510666289266),(20,8671010148424208343154),(21,450378656582459406),(22,16644694202),(23,9335110974216951021702),(24,465521978768795551508016021619),(25,9187564043220945027206),(26,1139543212648317114),(27,4036603680928788265304912132200573380002644002),(28,9335169514963114655776),(30,9335174030110902853747),(31,76471531734596662999621662),(32,276878198151856822903196080689049770859957377495744518),(33,14698537099),(34,9335174021861546049650),(37,58830448975883),(38,1135009371282210846),(40,2474019),(41,1135035756071837728),(42,136904902000664),(44,409845160357314579),(46,9334984848682131529760),(47,76473745082646489094283296),(48,1117024661197520928),(50,1139543212648358002),(51,139104395567159),(52,76171514154715667061686327),(53,9297843613625395445784),(54,981886979790856219),(56,139104395567261),(57,138550948839456),(59,29922832695026112912244742),(62,120408737988662),(63,1080984316354281584),(65,255045873415228714428810911771),(66,1950113616380551182),(68,13208954238095219023910),(69,5030607089134385638533765771214880),(71,1139547611096424480),(72,1134993971475644446),(74,9335174030107882242080),(75,1382809556954843590091062144868479267229663263),(76,39881586467482248629499642078407606304),(78,203417369485362),(80,68727597850679),(81,1085496718249287795),(82,12322888955435275247623),(83,15772434470),(84,1053962170041974815),(85,1035941174261735538),(86,1135043453861158944),(87,61147023404446352143336129904047980578),(88,37783101313562658608529440),(89,12483739763),(90,11807033213143613030432),(91,103906667659278),(92,129207382007955),(95,113262180171807),(96,1040445325591175282),(104,1035928528602734689),(105,136903090692231),(106,616566985868164792705037590560),(107,8388976672),(108,1117005969499996192),(109,1040445323644952714),(110,1360145918250639405),(111,131952066560054),(112,9335174030110903517366),(113,623994323983120692976802488374),(114,1139547611097317490),(115,6125867125758188055376654693204012),(117,55315034689386229911437448),(120,1139547611097424080),(121,542280304800434412935956930592),(123,15503843470),(125,193140409412957761349448032266),(126,9298194960917522554912),(127,1085481322938507406),(128,1053962167961600032),(129,129207784661199),(130,129206508986383),(131,12214755382),(132,175930249535520),(136,282282669899700407778874220570),(137,1418702608608747552),(140,1468231208118312966),(141,19109822904840388575423500195379535894),(142,4464634536726974890016),(143,78619108261920),(144,131953945624688),(145,1072090532207288853195393327126),(146,463901000269520919),(147,581898014790596469112980111390),(148,12214255649),(149,3991996744684384869592982976155753736374108194),(150,139104395952309),(155,97020761649607368019206182),(156,409868250168680467),(160,623994323982922532391624646688),(163,120410550648946),(164,127008291545202),(165,1288047087694594070),(166,420),(167,318542514434560526362806688835797975908391),(168,337599988517150096800377001192080147759136),(170,1116979579207286814),(173,2535600812170365878114905330147334),(174,1080950777289375774),(177,817072465820229488886891569162),(178,8523328109435152498719),(181,100060859990047),(182,2028377149487147582856308617043978),(183,3383607),(184,450403395728310303),(185,1080977170870042654),(186,66194370739048437453832234),(187,932323193627697223),(188,1116992770729959456),(189,74959230424126897762058257),(191,8634112174820781645938),(192,1058466873409495197),(195,24696987749),(196,2028481148238765541104496117104646),(202,1080990366620844071),(206,1288047087694594062),(207,193520556802080),(208,1139547602573729824),(210,9150666050928169631776),(211,1139531115805270173),(212,1121528814138876049),(219,1558296054712582170),(222,30238650343438),(228,129208120205426),(242,80273610948643),(248,69823546688956921161187359),(251,111234457600773039487164461),(252,14905419600110310195234),(255,1139531112785166450),(263,13208413748962376736809),(268,10551947455322220773387),(270,9335137968866881658934),(271,1117024656499859488),(275,7302553858654636807934968194465862),(276,15975330746489054158862),(280,78619041071135),(281,8120623136),(285,1058472919918100594),(286,1139477232688226336),(288,8892371075658583056529),(297,10994736881380184383498),(300,1117024661197946912),(311,130304208887976),(329,32988167716896),(340,1040418382992457758),(390,9187564043223428407410),(406,9335156003616356540603),(407,9335174026812032729202),(419,132506923425978),(421,15503843343),(435,136345884745760),(442,175925887434784),(449,176478126571552),(452,1139543211641249949),(454,1468216364308684806),(458,114363102011531),(470,1117005962520485920),(496,126456051793959),(510,31133529438102815655477258),(512,2028481148238765635681188743208983),(518,1135043460169924701),(530,14698569842),(532,14161174642),(537,1441218405239021600),(546,4612203994514123972650),(552,17594266599438),(553,171154380106678286),(568,1032495794575179479080858001434),(579,69520835506141546326319119),(582,43432857034774),(585,252219173399347214),(586,8388870173),(589,15772434602),(595,129208120270962),(596,15705358563),(597,15436898419),(598,15705333875),(614,1288047087694594065),(622,1693419988130259017),(623,1612416773058781282),(628,33801217365467661710479232388333880489371964375074),(631,132505043869831),(633,450378656582459409),(666,16174653585),(671,202317723697256),(675,1139543212648177852),(682,9335137993614417010803),(689,508966138500431886),(697,134154512908402),(703,9335169526511544615100),(704,491552),(707,139104933027954),(709,1139531664151781490),(717,1693419988130267192),(718,206716307144760),(725,43432857034778),(732,9335174030106943537182),(733,127008761307318),(745,563013732344275036),(746,124259512238194),(750,62128917176352),(751,96723363439837994205577246),(755,1769933346462318598),(756,1787947744971800582),(757,14315123789751604543522),(758,2312442301262406305528384630046738),(759,1823976541990764550),(760,1841990940500246534),(761,15089887040847405711394),(762,3449143),(764,3514655),(768,113260302041103),(769,139104932561010),(775,3383583),(780,17594266632214),(787,517973337956999210),(789,3186987),(796,56628540162062),(798,3547439),(800,143617366974359995321851920390),(805,1135007167762841632),(806,3547447),(809,127008761307302),(821,3547457),(823,247616118444865889210602700806),(825,222657816199240),(826,80273610948709),(828,711649014735487006),(832,15975330746489054158865),(833,1035908187906162790),(836,3481935),(839,1139547609016713330),(846,122414291183437625738649622),(848,3514715),(849,32342344752912628957028366),(851,33801217365467661710479232388333880488271714467872),(858,1058466323049701515),(865,3449191),(866,3481959),(872,136904633532440),(873,424),(877,7584153680),(881,9150666053128802877545),(887,66528037625936),(888,1053922586415644778),(889,13577312604388663763017),(891,1085496717980688557),(892,3416435),(893,63779392602162),(905,68725987041312),(908,32438948806682),(909,11585118278274758623261),(910,616566985867709923647262515232),(912,6510215200),(917,517972787932479526),(926,139104396075234),(956,1585335794821455904),(974,32342455257716895141478406),(988,837749804301860922),(989,6936682921528952782993),(994,981864992377716826),(996,3959685149),(1003,37480832969646964994277410),(1004,842271545871089778),(1005,127558852468871),(1019,32437740757006),(1030,1135043460707532914),(1036,14942272545964605792262),(1039,6125535306748698934758688518455302),(1041,15053106169082507141192),(1042,1823976542863245327),(1049,1139547610761887858),(1079,14351814606019314769930),(1085,1139543211641364653),(1092,166029074620433),(1098,1116992773749473310),(1102,113813010653326),(1106,508963939007725600),(1107,72846488431799449416040480),(1111,3383599),(1119,563016481593065532),(1120,119856365101171),(1121,8855148803293056737310),(1129,58827899101234),(1130,66526963695648),(1132,3547423),(1133,166033168457770),(1135,70727990267159723423039514),(1140,13893157006),(1147,981898531575742554),(1149,1396182408629731366),(1159,986399381619105906),(1160,247603725516224686323537100806),(1161,14698102898),(1162,3514721),(1164,4612122917624391098400),(1165,8892123365033888587912),(1166,30239187271703),(1167,6912663566),(1168,1139543212648169641),(1173,3416379),(1178,1134987379708313724),(1181,127007553347786),(1185,3481903),(1186,11437499269896189689875),(1188,810742502202261534),(1189,11031603344631304355874),(1191,30788406132753),(1192,29058449422),(1194,66196436765371994835517471),(1195,1139547610090455154),(1200,136899801104408),(1205,58830449360938),(1206,121509995208902),(1210,7583793184),(1214,139104395632797),(1215,8633787858466026315806),(1216,1445714861195280443),(1225,9335169526511544615120),(1226,1121528813870399670),(1229,708172432675303145588157923360),(1230,32988167667726),(1233,3449203),(1236,13023851694695525900302),(1238,355814609279770649),(1239,1139547061341700303),(1240,1035947773277192231),(1249,9298275992726473170974),(1251,1117021357562339383),(1253,8855491084563197567006),(1257,136351656902713),(1258,21475328032),(1261,68725986557981),(1262,1121520564580032626),(1263,1612345298024710199),(1269,11807033228536776048672),(1270,1085496718316495055),(1272,1139543212648317098),(1278,9335169526508390031475),(1280,139102919475402),(1283,127008425771215),(1284,1139547610761625714),(1285,3481963),(1291,3416427),(1292,9335169523759611019379),(1293,8634112154473641828406),(1298,1058466873409249419),(1299,1139547057784520819),(1303,1657393389933256784),(1305,114363102093451),(1306,14698561690),(1313,1139535512979595432),(1316,1139534963089514610),(1318,8892141388778314014750),(1319,11437526324480443850790),(1323,819734300642762767),(1324,1121528813870252205),(1336,13356005721448725102666),(1338,1121528813870252208),(1339,3691249689),(1340,16175136989),(1341,127007687565462),(1347,139103993348303),(1354,9150404802557564420126),(1357,1035927979517337616),(1359,139104932561077),(1361,13208413754460270772294),(1364,166030081343529),(1366,136905372786909),(1368,115462614106247),(1369,1139543212648267957),(1372,175925551767584),(1375,355817358729936913),(1382,129207382008018),(1384,1017933924591100018),(1388,1121528814205984976),(1390,1441214006856777753),(1393,1121528814205984944),(1397,139102986526908),(1398,9335137995815588069520),(1400,819742001720664094),(1405,1139547061341610099),(1406,1139547610090717298),(1408,1139547611097432178),(1409,9335137983717805637662),(1417,53332421115933),(1418,1139543212648005789),(1421,129202415288454),(1441,127008425853042),(1443,1139544862318485692),(1444,58827831918618),(1450,8389091360),(1451,9335137963375833579550),(1454,9150638968851158327395),(1455,1053956124540297330),(1459,1139543212379570290),(1469,2751725593),(1473,1139547609687875765),(1474,139103993290939),(1475,121509995208846),(1482,58827899101210),(1483,12281397278),(1488,416),(1491,127558852821199),(1500,120406120915058),(1501,129206508986510),(1502,132506722107595),(1503,136905372786895),(1504,129206576603334),(1506,458784),(1507,13872514559911175979064),(1508,8855419042361449373723),(1510,120410483581070),(1512,1139547610761617589),(1517,136351656902688),(1527,344102),(1536,563003285842649120),(1538,6912663594),(1548,623976791237723316601894690870),(1549,562982391833165850),(1551,171154380106678289),(1553,819754099772031030),(1554,10604445729),(1556,428),(1559,6510313504),(1566,7637771781922016583734),(1567,896339319089276680710371368990),(1570,10551947455322220896270),(1584,28521611278),(1585,1135026963468754974),(1591,8855364996965891448886),(1592,15772295338),(1593,927841589400092687),(1594,1139531115805499549),(1597,108203325485551235583762470),(1598,1058466322848104590),(1601,9298276032309361516649),(1607,1116991675178483832),(1611,124806650757288),(1614,9150404784419448447030),(1621,175929444237344),(1627,1053941280395296874),(1628,98967590625448),(1629,927840490828922958),(1630,1035941176207327271),(1637,1053944579600334891),(1640,98967590600800),(1643,8486186851288941322263),(1647,1035926881885814886),(1648,132506923581620),(1650,3948013091777675517969),(1651,9297870635223159668766),(1652,8043600154838469697559),(1653,1117019163639873575),(1661,113260301647887),(1662,355805263430934550),(1665,1116992773749678110),(1673,8744693534779314937998),(1678,1080977170870697999),(1679,11143175551487534530598),(1681,15772434475),(1688,1121530463808970936),(1690,139103993192618),(1691,132506923425962),(1692,132506923524266),(1694,9335137998015349203089),(1701,4125806661722910743014263376384913609589063714),(1705,1548320),(1706,8043600124599484022813),(1717,936862535235256395),(1718,8276139231400080858972935762116627),(1722,936862535503691847),(1726,1612345298024603689),(1729,1121528812259319953),(1748,413),(1749,9297978721614216740896),(1756,8634112156672665083962),(1758,432),(1762,1117005969499996217),(1773,936862535504150543),(1777,13208386729564038815799),(1780,1080992565912535083),(1783,138550948134944),(1788,9298240005716868702286),(1795,9298140900131283918875),(1796,1085494517749637296),(1817,128103306305670),(1818,175929444204576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x16420f80c70ac9 0xac37c82c3002e 0x2f144008ba112ea 0x2014405879b1b72) (w 0xb42ca80110f6e 0xe6c1c6404f801a 0x7e426d84c10db6 0x19ec0a686c307fa)) (q (w 0x20404388250bce 0x15e6d486e9030e 0x2d2430c80ef00a9 0x156016829f027a) (w 0xb0c19f805701cd 0x444ba8bc50fee 0x15e6de863d07b6 0x2f1455480970649))) (q (q (w 0x37a4436801f1792 0x14402a805710b6 0x2e846de892b0c7a 0x13c006802d0b2a) (w 0x15e2d480558026 0xe9c2f98d6d07f9 0xb0c19f820d0df2 0x16045f78ba112d6)) (q (w 0x1e843d4824d178a 0x1e543d287a712fe 0x16542d4804f00ae 0x13e009800d005a) (w 0x1bcc0fc857d0ce5 0x35f423582470ba6 0x111428b89750586 0x201c6dc8bc51002)))) (q (q (q (w 0x14440288091016 0x1ba431e86c316aa 0x36f40a68def00aa 0x4c026800d1b52) (w 0xcfc0414013809e 0x9340888bef067a 0x1a0c0f2867512ea 0x2b4403f86f10f72)) (q (w 0xb406980110086 0x68400a404f8952 0x1c6202ac02d1016 0xa440d08de91792) (w 0x13c02a84a912ae 0x4440294057805a 0x1545aa80571c0e 0x36f431e804f00a2))) (q (q (w 0x4c006836f0022 0x2d540d087b0809f 0x4c027879b0f56 0xb0c0574013805a) (w 0x5941a587f6809f 0x2dc30140538026 0x172202ac0f700ea 0xcec1ff8515140e)) (q (w 0x1d414988a50ac6 0x3dc10484d50b42 0x1542568653174e 0x1ea45aa824d0f62) (w 0x14c3cd87ab0f46 0x36006802d0026 0x93424f8aa9012d 0x32009cdbd0c7a))))) (q (q (q (q (w 0x14e051800d8002 0x15601680950019 0xb4006841301e1 0x11fc0968cb680af) (w 0x266c0548d8300e2 0x30a42fc800d00ae 0x32031c053005a 0x2e52037c02d011e)) (q (w 0x1b4009cbc50026 0x1bc42487c71096 0xb42d4859500c6 0x3ca02ac05700aa) (w 0x11440ce80ed0266 0x1cec20b8bcd00ea 0x201440187b909e6 0x341b780d30f6e))) (q (q (w 0xb461485f90086 0x104c1188bcc80af 0x21ca02bc00d00ae 0x4c43540638202) (w 0x16543f088611c0e 0x540318b55005a 0x2efc02a805300ae 0x32009c00d005a)) (q (w 0x104c4b64015868e 0x14e57e84351602 0x3401680150952 0x1a0435b877880ab) (w 0x1ee420983950e76 0x200c408880116be 0x5fc06987b7100a 0xb400a801300aa)))) (q (q (q (w 0x1d4202bc36f001a 0x24d44398ce5072a 0x1ec4ce4063908e 0x1f1412683950e82) (w 0x237a036c413107e 0x306a038c6f1072a 0xd0c2098071049a 0x1c40a2806c80e3)) (q (w 0x2d7c20980630686 0x15400a817f00ae 0x34016836f01a6 0x2ef41fc40138026) (w 0x345df801280af 0x109c5004013805a 0x34c02186790122 0x1e840378ce680c7))) (q (q (w 0x25fc4b583a100c6 0x1e9c3d1802d06de 0x1e6c00a87a9049a 0x47c1fc40638026) (w 0x2d7c20986790766 0x18c02a87b10686 0x34c00a87a9049a 0x1e6c016800d06de)) (q (w 0x340168bbf0026 0x2e5c3f2400d8002 0x4e00681930022 0xdb42558a8700e5) (w 0x69c3f54015801a 0x25ac3bd814f0742 0x332c3f987c917de 0x443fa8a1b01c6)))))) (q (q (q (q (q (w 0xdb40064055801a 0x4c00a805500c7 0x4402e80de8027 0x18c0394015801a) (w 0x302009c013002a 0x4c0068011020e 0x2602006c00d06da 0x20cc10e83750a2a)) (q (w 0x13ac6988a7905ea 0x161c022849d0952 0x1fcc3f2802d020e 0x30043f540138022) (w 0x4c3fd810700fa 0x443f287ed068e 0x360008063001a 0x3400880bf0f31))) (q (q (w 0x3401281728027 0x2c04c40138026 0x3400887fb0282 0xdb405940158026) (w 0x4a016c013004b 0x17c3fd404586da 0x1f43f581a51232 0x443f287e918de)) (q (w 0xb4009836d001a 0x31bc46a87f880ab 0x4c1b6800d0022 0xa402f801480bb) (w 0x17400680110fd2 0xdb4009802d00aa 0x1143fa40138026 0x1fb2009c0130022)))) (q (q (q (w 0x40088013008a 0x3ac526891a8027 0x34400ac03b021a 0x1e643d780130f46) (w 0x2522014c011000a 0x1e6412089fd12fa 0xb600280130022 0x1ec4016835f007d)) (q (w 0xa4120879b16aa 0x4c00880050f32 0xee002804c805b 0x9c2c583891291) (w 0x34016803b03fe 0x143cc80290482 0x4c00a80130022 0x55400280110f32))) (q (q (w 0x140aa4015800a 0x1e8a00ac01503be 0x34399879f02f6 0x1e6a00ac015000a) (w 0x543ba80050f92 0x2fa002c001000a 0xaf43eb4015801a 0x2f146be803711a6)) (q (w 0x98c3d4897f187e 0x14ec2d485b9006a 0x1e543cd85950026 0x2e8450b87a70f4a) (w 0x39425586d30d8a 0x343cd8b550f62 0xa60098005002a 0xb62dc8b0314b1))))) (q (q (q (q (w 0x289401940358026 0xce27587db0172 0xd0c3d484ad01a9 0xcc3ba40378f62) (w 0x1e8c38e847518c6 0xd401b8aad0f62 0x1e6400280290026 0xce00a879b0022)) (q (w 0x1ccc526841914e9 0xb43d88343157e 0xcc154830d049a 0x543cc879b0f3e) (w 0x4c00680110052 0x94002c001000a 0x1ce420388d4802b 0x276c41b40258ff2))) (q (q (w 0x92014c8290f02 0x1fb400687e90016 0x3552012c0050022 0x943bd807d0022) (w 0xdb400880150fda 0x5403e4025800a 0x4012402d8022 0x3940058c18804b)) (q (w 0x9400a80050026 0x1fb400687e90fca 0x2e008802d0fd6 0xa4423886630211) (w 0x3943fd81130e36 0x540128013001a 0x4ec3f681290682 0x1dec3f2802d0fd6)))) (q (q (q (w 0x141b680110016 0x12005c317000b 0x111443f400d8242 0x271c5e3401190d2) (w 0x1fcc43888730dc6 0x21da009cda90e16 0xd5400240118022 0x9612b8004802b)) (q (w 0x12016c7d90009 0x59c002403382d2 0xde0af8004806b 0x1201dc3310009) (w 0xce4002403f82ae 0x1361ad8004808b 0x1202ac00b04a5 0xdac002405d86d2))) (q (q (w 0x18e19b800480bf 0x12036c3290009 0x2e14002406f8656 0x1ce487800480e3) (w 0x1203ccb830009 0x2f44002407f93ba 0x23e35a80048107 0x12048c00b1a3d)) (q (w 0xcb400240939492 0x25e5218004812b 0x190204cc6f70009 0x21ec002409b8016) (w 0x28e0c08004813f 0x12054cc750009 0x2c2f640058062 0x2be00581228063))))))) (q (q (q (q (q (q (w 0x2baa005c00b002d 0x5e02680a908fa 0x31c0648a1b0ac9 0x109440640a981f2) (w 0x11e45758a008167 0x1fec64e855e816f 0x2d7443440b99436 0x1fc422287fa817b)) (q (w 0x1345898790817f 0x3ec36582268183 0x137c1fd40c790de 0x1fd2068c49f00ae) (w 0x186205fc7f3017e 0x30a42fc819d0032 0xd401986828033 0x21cc6418de28067))) (q (q (w 0x1fc201ac7fb10d6 0x61c67582fd02a2 0x1ba41408051178a 0x34e36989431b52) (w 0x121a06ac06f144d 0x37e140828311b6 0x1b4c0d289430252 0x2092071c4ab0206)) (q (w 0x7e4040868502c6 0x61c14189b10be6 0x34c140834d0692 0x36a4374806100a2) (w 0xf6c12c86d31286 0x38c0008895034a 0x13e40128cb90446 0x8cc05f40258486)))) (q (q (q (w 0x4008c0130022 0x9606a8243004a 0x34e22881250339 0x289a06ac22b0a7d) (w 0x38e00080610676 0xd428b80d50f39 0x30c24d80130022 0x61c1148005010e)) (q (w 0x2f14028833b0586 0x1ba44a186c500c2 0x36a43698dbd112a 0x96407180250956) (w 0xd61488044804b 0x37a012c0010049 0x207a022c4ab150e 0x9fc06ac0050186))) (q (q (w 0x2ae402280e38486 0x2f14161833b0cc2 0x36f4114808712ea 0x61c369894300a2) (w 0x1fa2022cda90dd2 0x12ac0b58045150e 0x9944a58090808b 0x84c46d8ab901cb)) (q (w 0x13e402287a70f32 0x1b4c4a180510cc2 0x61c4ba8bc50586 0x1b42022cda90dd2) (w 0x1b4c4a1824311b6 0x39e6d4866115ba 0x1b3c0fc821303ed 0x1406185ef103e))))) (q (q (q (q (w 0x942ca8ab901ce 0x2f14161833b0cc2 0x8a4040808712ea 0x1b4c4a180511b7a) (w 0x39e6d486e9030e 0x1fac12180cb02e9 0x2a402c80050c32 0x286c3f9800b0186)) (q (w 0x942ca822901ce 0x2e8437c8dbd0b52 0xcec369894300a2 0x61c4ba8bc50586) (w 0x2e0228da90dd2 0x2ae4121801b01a9 0x1ea410988db123e 0x11400587a70f32))) (q (q (w 0x14419d82c3030e 0x1ba44a18975178a 0x2e6d486d30cc2 0x17e40698a871a39) (w 0x1fd43d584ab1852 0x1a9a022c00b10ca 0x1be44a186c501ba 0x7c4368ba10da6)) (q (w 0x216c3fa8865008a 0x16542d4800b0faa 0x20640fc400b804a 0x18641a68045907a) (w 0x37c48e886b0206 0x2ae44ba8bef11b6 0x21c5e282f70cc2 0x36a437481870056)))) (q (q (q (w 0x356369894300a2 0xbdc015808701c6 0x14455c81870676 0x19842558975178a) (w 0x1b4c4a18da90dd2 0x1d45dd8c7281bf 0x1fbc279802b0e72 0x15206fc0df0f66)) (q (w 0x17ac02380e38c56 0xa04142834d0692 0x1ec410989751572 0x1e543d287a70f32) (w 0x1b4c330894301be 0x21aa06fc4f91b52 0x12027c863009e 0x236c40f82430186))) (q (q (w 0xbdc043804f0426 0x2ae40c382290676 0x36f44ba8bc500a2 0x250c6d486e90cc2) (w 0x5dc63940c38da6 0x29c413f872b00ea 0x2fc3f9802b145e 0x1fbc3f887fb1436)) (q (w 0x2e8450b80c30f66 0x1e7a061cda90dd2 0xf7414283a11bb6 0x28bc538838707fe) (w 0x1ec4109897f0e56 0x30c3d387990f52 0x1b4c50b86e91286 0x165406f8ba11b52)))))) (q (q (q (q (q (w 0xa5417b82e68187 0x1d45dd8d1c81bf 0x1f54279874b01a6 0x2f12073c85b0f56) (w 0x7c43680dd0256 0x17d406f80e701d7 0x5342fc89430d8a 0x21940ca8c290da6)) (q (w 0x30c3ea885b0fea 0x401285950016 0x14940378a188017 0x9600584ab13e2) (w 0x99442f80bd09d1 0x7a45e285810466 0x1b4c362853b180a 0x21a2061c14d1346))) (q (q (w 0x16a406180ef8466 0x14546a98a1881e3 0x9fc04240f38c4e 0x1fa403a80fe8203) (w 0x130c1c3816b0452 0x1a0439c80f30202 0x1fbc3f88a1b0fe6 0x1b146de80f10f66)) (q (w 0x90c01a40f18da6 0x84c07982e70676 0x1ebc3d48af1152a 0x17d407887a70f32) (w 0x960058025029a 0x1d2465b8d83105d 0x37425884e8806b 0xd45e2849f1bc6)))) (q (q (q (w 0x7a448f808d00f6 0x250c2ca853b11b6 0x5344d186d30d8a 0x20b44d686d0806b) (w 0x337c34087471b06 0x19c01a87cd10ae 0xd60838dbd0b52 0xd43cc806716ad)) (q (w 0x12ac012859519c2 0x17e406940258016 0x35c03b40d39852 0xe841c381390986) (w 0x105c42283f907f6 0x1d3c06f822318fa 0x1ec1198c8f106a 0x1d4043808d0102))) (q (q (w 0x9410980ad01a6 0x1b1400584ab0132 0x1de0a685f50da6 0x1dc43480a110d5) (w 0x1c2c2ce4077804a 0x1dc44a40ad85fa 0x36f43f7808480ef 0xfe41d0813881af)) (q (w 0x56c63e84170fd6 0x35c03a808718e6 0x1fec3fc84f30e72 0x1dc3d987ef0f32) (w 0x46a03bc0250016 0x2fbc127824702da 0x2184439849f041e 0x293c36986c50fc2))))) (q (q (q (q (w 0x3c60a685f50426 0xbf40ad84b10b35 0x268c6d4870b0152 0x34c0438579029a) (w 0xbf417582e703d6 0x84c0a685f501e2 0x23407f883481e3 0x247c3a7838700ea)) (q (w 0x1f7405e84f313be 0x1b4c36280f110be 0x21ac2bc80ac817b 0x2b66d480bd10d2) (w 0x6c28d80491221 0x12631c862712d6 0x1243ce801d123d 0x277c2b08a4f053a))) (q (q (w 0x1ec44bf8213041e 0x1e9c4e187af0f52 0x1b1405687950f4a 0x5344d185f50da6) (w 0xafc33788be803b 0x1caa056c0cf0136 0x12c05682150042 0x30a42fc8451033a)) (q (w 0x13740a689a30ac2 0x22fa010cda90e16 0x17c43f682bf1046 0x8404380810136) (w 0x1fcc2b084dd019e 0x1fec50d87f9193a 0x1fbc3f887990172 0x1c2c4d1801d0f66)))) (q (q (q (w 0x2c03b8da9029a 0x46425f4021804a 0x1b42025c21313be 0x1d1a03bc45101ea) (w 0x23403d882d1b06 0x12ac670800a8137 0x1b4c3628088815b 0x2e603a82130113)) (q (w 0xaf46be879d0091 0x186417582ed0196 0x378c395839d018e 0x20dc41587bf093e) (w 0x23404080b9105e 0x14ec10980d3010e 0x17d436986c50b2a 0x1de03b8049829a))) (q (q (w 0x2ec004812f1c65 0x9bc13d8d13000a 0xa2402b854f04f2 0x20b43a38cdf082e) (w 0x1d4046807b0136 0x1e9a002c04900ee 0x154a004c0750112 0xf8c27e85150832)) (q (w 0x24300879f149a 0x378c4ef84d5123e 0x1e9c3d4897f0426 0x1b4c3628a0b000a) (w 0x2c0108025015a 0x360c63980d6800b 0x26461184f30e72 0x263cc87ef0f66)))))))) (q (q (q (q (q (q (q (w 0x31cc52b841701a1 0x243f980d700ea 0x1fc43cc86d30d8a 0x2c2558021000a) (w 0x12ac05340058002 0x2e07780098426 0x14005852b0105 0x8625580d48017)) (q (w 0x219461485f901cd 0x2c24d82430042 0x38c2f5400b8956 0xbe407282808043) (w 0x84c012c9751c6a 0x1e543d287a70f56 0x198400282bb0016 0x13e436989431b52))) (q (q (w 0xe7407d400b820e 0x378c395824f00af 0xa041ed81870236 0x38d402882f913d6) (w 0x5454f81a504b2 0x250c6d486e90cc2 0x1de10986d30d8a 0x136c0b880fb0235)) (q (w 0xe74258824f03d2 0x1cac36986c51bc6 0x4410f80898426 0x20401040118026) (w 0x247c0c382650112 0x38d402882f90502 0x36a4374866112ea 0x4e10986d31286)))) (q (q (q (w 0x4c3ea885b01d5 0x84c03b80110b2a 0x1b4c36289430576 0x13c54f88688023) (w 0x25d471a82fd0676 0x198400887cd10ca 0x1592008cda90dd2 0x1e7414e82ed0192)) (q (w 0x136c140891f0036 0x1ea44bf82131bc6 0x443d287a70f56 0x1b4c36289430576) (w 0x460a689a30bea 0xe1c1ff8d6b12d5 0x31ec55186ef04fe 0x8603a86d30d8a))) (q (q (w 0xffc1d08d750e55 0x2fc5178a710202 0x843fc8a9f0ff6 0xac19d807518e6) (w 0x1fd450d87f312ea 0x1ecc3f787f10f32 0x1ba4505800b0022 0x146d486d31b7a)) (q (w 0x4663086d28017 0x20b40a58c7d0089 0x82c48e8075069a 0x16040b585f90422) (w 0xaec6148bef0022 0x1e9c42b87cd000a 0x862558d2310d6 0x1401085250105))))) (q (q (q (q (w 0x542bf40458016 0x2c00280450042 0x3e44a240098012 0xff431880908043) (w 0xe840db81391032 0x105c3f583f908d6 0x204639834d18fa 0x1fb439c8075010e)) (q (w 0xaec27980850b02 0x1e643f787b309f2 0x250c61486a11b7a 0x2c00287fb0da6) (w 0x15fa004c0090fe2 0x2400a85250106 0x5b2004c00b000a 0x1144123824f0416))) (q (q (w 0x1b4c4a18011050a 0x1da407487ba808b 0x160417d87890676 0x1ec3a38bc5092a) (w 0x215c3e682bb008a 0x218c3d3800510d6 0x2e1c03c404f8012 0x1d1c20b80ef00ef)) (q (w 0x1d4046807b105a 0x215c3e682bb008a 0x143d38863009e 0x2752022c0090016) (w 0x12c24f805504ca 0x17a42f8862f0cfa 0x84c0108087011a 0x2582010c04703d2)))) (q (q (q (w 0x84023cbc505f6 0x36a43308c05123e 0x5342fa86d30d8a 0x2c004801d008a) (w 0x81401085b8803b 0x1984602891f0186 0x17d436986c51b52 0x11400e85a9029a)) (q (w 0x76004800b000a 0x93c12380a907f9 0x250c008828508a2 0x860a689a30da6) (w 0xe1c28181010e55 0x105c1fc83fb0742 0x8403a8c7314ae 0x1b4c5058dbd0576))) (q (q (w 0x286c3cc87f10fde 0x2c004801d0fe6 0x126a002c001000a 0x2600284ab00c6) (w 0x207a005cbbb14ad 0x32ac55c82f705c6 0x215c432801d9c6a 0x136407d40218f9a)) (q (w 0x12fa022cde30e56 0x1f5400f89df00ae 0x7e10986d30d8a 0x1efc6f180570e55) (w 0x3f4425404b905e 0x843a384ef0066 0x250c6d48661105a 0x133400c85ab0da6)))))) (q (q (q (q (q (w 0x4cc30c8c290bf2 0x13c02480bc809f 0x268c09986190152 0x1260028009029a) (w 0x12400f80df0025 0x2a4040804f0426 0x4cc2d58619033a 0x17d461485f9000a)) (q (w 0x4e004814d1346 0x4e00980471129 0x6dc236803f0f11 0xcc1d088f70d06) (w 0x13bc1fc83fb1466 0x1d1c4258021082e 0xd2010c133105a 0x1d2420b80c300ee))) (q (q (w 0x105c39a40338b52 0xe1c1ce83fb01f6 0x1b140198de30e56 0x12a019c2130da6) (w 0x84c02240358426 0x216406f8024807f 0xcc00f8051007e 0x2040108213006a)) (q (w 0x640ce80a900ea 0x4cc30c84cd0b56 0x236431e8da90cc2 0x30a43508dbd0c9a) (w 0x660a689a30d86 0x8cc5e2822b0081 0x1b0c6f189a30036 0x37c5f78247029a)))) (q (q (q (w 0xa146de864d0426 0x25fc1098dbd0c7a 0x1e9c3ca87a50f52 0x1400985a90032) (w 0x20c2002c1070012 0x3e407b882b003a 0x23404380750c32 0x18f40288da90cc2)) (q (w 0x7dc0fc40099b7a 0x5c3c040138d9e 0x209434e8135104e 0x25d455c82f70026) (w 0x20ac4188e350466 0x36a43748661011a 0x36f431e805111b2 0x206400940178332))) (q (q (w 0x2407b80168033 0x5e03a8005096e 0xd2c00dc08d0759 0x12b4002801701c2) (w 0x764a88dbc802f 0x74172809d0109 0x11446de814d1346 0x7e48e8284803b)) (q (w 0x57400bc0170039 0x742dd879e803b 0x7600b84ad000a 0x5c25680e11129) (w 0x33ea00bc01d000a 0x763cf87ab0bba 0x2d5a00bc017020d 0x352a010c0670466))))) (q (q (q (q (w 0x268c132802505be 0xbe417b86610c7a 0x36f44ba814d0022 0x12dc1198bc51b52) (w 0x1e943ca84f90b52 0x843d58005002e 0x44010801c8023 0x14008807501ee)) (q (w 0x1e040268b148023 0x209c330860f188a 0x4457d816b016a 0x15dc453401d802e) (w 0x862928b470a8e 0x8400a8d3d1975 0x23430088351b8a 0x19c0088005003a))) (q (q (w 0x1bc6384015802e 0x2b6401e828d0aaa 0x149400a80e115c6 0x56002801700ce) (w 0x36f4228863d003d 0x6c00fc011003b 0x1c441340218022 0xbe417b80130d3a)) (q (w 0x25d437488d90332 0x36a46de8009178a 0x1efc4158595096e 0x8400f8d1d011a) (w 0x440028017002a 0xbc03888c08023 0x44002801701ee 0x29dc3aa4011820e)))) (q (q (q (w 0x5600e80468027 0x5400bc0a10f5d 0x56008801d0f62 0x209416f80cd0df5) (w 0xbdc2d681f9004a 0x19ac31e851d05f2 0x240588bc512ea 0x20ac25b8d1d1b7a)) (q (w 0x1200fc08d0f7e 0x20dc00f86010352 0x13e400a8011011a 0x5600a801b000a) (w 0x543d88017008e 0x37e405840158022 0x23468e87bf106e 0x4400284b7003a))) (q (q (w 0x30bc429401f802a 0x6c00e4021881a 0x12b4002801f132a 0x272c058401b802a) (w 0x1e5400284b70f56 0x6c00887b1002a 0x744ca8016803b 0x1ec400a84ad000a)) (q (w 0xa1200ac01b0022 0x127420d856505ca 0x268c07685bb14f6 0x36f40a684510c7a) (w 0x1407b8014802f 0x1400a801700ea 0x6e25685ba802f 0x1c843d081271185))))))) (q (q (q (q (q (q (w 0x541c887a30e26 0x5c00280110f62 0x144f68014803b 0x340c08e401f803a) (w 0x1e8c63189c30f5e 0x540088005177e 0x6c00f801d002e 0x160838005002a)) (q (w 0x4606281430311 0x216a002c05d0009 0x5625884b30a7e 0x362002c0010009) (w 0x17c002401782f2 0x24841e2850e800b 0x27c2e28c9700de 0x1c39e80271566))) (q (q (w 0x1fa2003c0050a4a 0x2f1200dc76105f6 0x5ac00d401d984a 0x1d5417d87988037) (w 0x6e612801d0036 0x34e200ec0af1b79 0x6a00fc91300c6 0x5c006401b80ba)) (q (w 0x4e0098798804b 0x2f0200dc05f0035 0x1400783cd086a 0x1a3c0368602801f) (w 0x6c2208005001e 0x142538a86801f 0x28240378d36804f 0x264a017c0050a4a)))) (q (q (q (w 0x9e013802f0826 0x8e02e89d30045 0x2f6c00281a10019 0x2efc220402f80ba) (w 0x14a019c01b005e 0xcc25489af000a 0x3094007801b005e 0x1ba400a8084801f)) (q (w 0x1de2017cda91b7a 0x1d5c3b180339352 0x1a40de87650ece 0x3dc03a80050292) (w 0x1fb401987fa806b 0xd43d987ef0fd6 0x1d4002814900ba 0xe0c56e403381ee))) (q (q (w 0x1d543cc8c630f46 0x17400681490066 0x2efc00780050036 0x109455840338036) (w 0x141dd80731636 0xf600d80358086 0x2ee41d7814707ed 0x142ea802d0726)) (q (w 0x6c01e84a90086 0x743b4402d8066 0x207a01ec00514ee 0x204180834d07fa) (w 0x25d402c863d010e 0x36f42288b7b178a 0x1d6c3f887eb0ff6 0xfe01e87b30fde))))) (q (q (q (q (w 0x2e02e80750015 0x10607a806b0ec9 0x335c07c82f9103d 0x54028864b0586) (w 0x33a4374863d010e 0x36f45e28975005e 0x4c02e803f1b52 0x3c002805d001a)) (q (w 0x33a2017c02d0066 0xf602e803d0082 0x1403f85351845 0x12a40058228807f) (w 0x13cc39c8d83007e 0xf43d987ef1b7a 0xbc016800f00ba 0x174009801b0066))) (q (q (w 0x36ac3f5400b8046 0x17c000800a801f 0x20b44aa884a8017 0x2bc41640138f4e) (w 0x6e0028dbd091a 0x72200ec0050039 0x11ec0514023800a 0xbe21f800a805b)) (q (w 0x177c0ce819f19f5 0x1b1c33588d9122a 0x10f41c389df0d92 0x2cc001849d021e) (w 0x28d450084670266 0x4c1da802d159a 0x109400680ab011e 0x8c017800b000a)))) (q (q (q (w 0xe01a800500fa 0x1740018005003d 0x1411d80248007 0x33f441a4013805e) (w 0x32f4175401f99d6 0x124c330808d02de 0x7e00f82fd1c6a 0x307c22981050e9d)) (q (w 0x2eec54d402399d6 0x198403a816f05d6 0xbf471a894f0926 0x86200fc01f0046) (w 0x136447480fb00ea 0x17e426184bf070e 0x236c31b863b0d86 0x21a43ee8ceb108a))) (q (q (w 0x227454d402387b6 0xa04141888900ea 0xbf471a8661115e 0x34d41d882430046) (w 0x7c00b8a87093a 0x7e009802f0006 0x1fbc3f881510ff1 0x4c27c801f0f66)) (q (w 0x4da00fc5a9005e 0x1ebc71a821309ae 0x7c3cc8d030f4e 0x4e009802f000a) (w 0x8200fc0050019 0x3c3f640218466 0x4c011c021001f 0x174001802f003e)))))) (q (q (q (q (q (w 0x25c1e689208027 0x141978a091066 0x14032401f8a4a 0x9400f8006804b) (w 0x1e00980270026 0xbc00380030045 0x5a001c00100ba 0xd9c002800d03e2)) (q (w 0x21c00c8008800f 0xac55c884505ee 0x18425b8233178a 0x36a437480150cc2) (w 0x34369894300a2 0x1e0178007000a 0x30f406d842914f5 0x1449d80f700b6))) (q (q (w 0x31bc20787390016 0x1fe43fa88d507fe 0x1e01780070fda 0x26002806d16cd) (w 0x242b9809516cd 0x260038005084a 0x8f442280c116cd 0x2d0c0178039000a)) (q (w 0x2e00280070012 0x382404b828b15d9 0x2d0c2dd8b670826 0x1345b34013800a) (w 0x31cc3f486a30ef6 0xc3f980050026 0x2c3f680090fd6 0x16ac0144007800e)))) (q (q (q (w 0x144898133006e 0x260028149000e 0x1c004802f0041 0x1e0038009001e) (w 0x1094489803b016d 0xc25480050baa 0x12a400280b3000e 0x2601780070006)) (q (w 0x1f7442284011069 0xc2005c23d10be 0x37447d84330446 0x212c1f0885319a2) (w 0x2c42487c7109a 0x6c0d280f900ce 0x5342fa8da90cc2 0x1404986d31286))) (q (q (w 0x3740b6400b8952 0x21a417b8081003a 0x8cc5e2802b1572 0x26bc4f5801500a2) (w 0x36a437486610016 0x1c00186d31286 0x42005c009005e 0x67422883a3014a)) (q (w 0x1fbc3d98c730fd2 0x32008c6d30d12 0x1400889af0116 0x1fc43f587f30b52) (w 0x2c3f68c290bf2 0x2401780070006 0xbc00480210007 0x22540048003001e))))) (w 0x17c000805d005e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h24 h32 h55 h59 h61 h95 h96 h97 h102 h107 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4055,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z906 82),Z2016,Z3384⟩,⟨(R u23 Z314 23),(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),(R (R Z2378 u106 106) u112 112),Z3665⟩,⟨Z539,(R u32 Z1406 32),(R (R Z2724 u55 55) u61 61),Z3841⟩,⟨Z705,(R u34 (R u1 Z1669 1) 34),Z2978,Z3949⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4097,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z966 u87 87),(R Z2086 u43 43),Z3493⟩,⟨(R Z349 u87 87),Z1256,Z2511,Z3739⟩,⟨(R Z588 u44 44),(R (R Z1469 u31 31) u61 61),(R Z2778 u38 38),Z3880⟩,⟨(R Z750 u31 31),Z1852,(R u108 Z3111 108),Z3971⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4129,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1021,(R (R u108 (R (R Z2275 u100 100) u106 106) 108) u112 112),Z3559⟩,⟨Z405,(R u18 Z1297 18),(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨Z632,(R u32 Z1503 32),(R (R Z2883 u24 24) u55 55),Z3908⟩,⟨(R u32 Z785 32),Z1898,(R (R Z3225 u125 125) u128 128),Z3994⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4151,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1075 u87 87),(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨Z455,Z1344,Z2664,Z3813⟩,⟨Z657,(R Z1547 u96 96),(R (R Z2934 u59 59) u61 61),Z3928⟩,⟨(R (R Z826 u96 96) u112 112),Z1967,(R u63 (R u32 Z3274 32) 63),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,Z2021,Z3434⟩,⟨Z318,Z1224,(R u63 Z2396 63),Z3684⟩,⟨Z544,(R u32 Z1413 32),(R (R Z2747 u119 119) u125 125),Z3854⟩,⟨Z719,Z1752,Z2995,Z3955⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4105 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z984 18),(R u107 Z2106 107),Z3500⟩,⟨(R Z378 u24 24),Z1268,(R (R Z2537 u97 97) u114 114),Z3756⟩,⟨(R u108 Z601 108),(R u95 Z1474 95),Z2783,Z3884⟩,⟨Z761,(R Z1874 u38 38),Z3177,Z3976⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4133 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1032,Z2285,Z3575⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),Z2636,Z3792⟩,⟨Z638,(R u32 Z1513 32),Z2904,Z3913⟩,⟨Z790,(R u102 (R u98 Z1937 98) 102),(R Z3229 u128 128),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4156,(R u102 Z277 102),(R u102 Z277 102)⟩,(R u18 Z1094 18),Z2330,Z3618⟩,⟨Z497,(R (R Z1364 u31 31) u59 59),Z2673,Z3826⟩,⟨Z664,(R u127 (R u95 Z1592 95) 127),Z2947,Z3934⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1983 u55 55),Z3321,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z934 23),(R Z2034 u38 38),Z3462⟩,⟨Z328,Z1235,Z2450,Z3697⟩,⟨(R u107 Z548 107),Z1429,(R Z2751 u125 125),Z3864⟩,⟨Z723,(R u107 Z1789 107),(R (R Z3016 u106 106) u114 114),Z3959⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4110,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),(R u34 Z2125 34),Z3524⟩,⟨Z385,Z1282,(R u34 (R u18 Z2557 18) 34),Z3761⟩,⟨Z612,Z1479,(R u102 Z2793 102),Z3896⟩,⟨(R Z772 u111 111),(R u102 Z1881 102),(R Z3198 u61 61),Z3980⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4138 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1043,(R Z2300 u61 61),Z3591⟩,⟨(R u65 Z437 65),(R u82 Z1328 82),(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨Z646,Z1525,(R (R Z2910 u119 119) u128 128),Z3917⟩,⟨(R u32 Z794 32),(R u102 (R u98 Z1944 98) 102),(R u63 Z3266 63),Z4007⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4160,(R u102 Z289 102),(R u102 Z289 102)⟩,(R u82 Z1113 82),Z2339,Z3635⟩,⟨Z515,(R u95 Z1372 95),Z2691,Z3830⟩,⟨Z669,(R u32 Z1618 32),(R (R Z2960 u123 123) u125 125),Z3938⟩,⟨(R u82 (R u65 Z862 65) 82),Z1991,Z3327,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4087,(R u1 Z99 1),(R u1 Z99 1)⟩,Z952,(R u102 Z2053 102),Z3467⟩,⟨Z335,Z1247,(R Z2460 u44 44),Z3733⟩,⟨(R u107 Z557 107),Z1452,Z2757,Z3874⟩,⟨Z735,(R (R Z1795 u97 97) u100 100),(R (R Z3092 u44 44) u59 59),Z3964⟩⟩,⟨⟨⟨Z158,(R Z4124 u112 112),Z158,Z158⟩,(R u82 Z1009 82),(R u108 (R u107 Z2205 107) 108),Z3540⟩,⟨Z401,Z1287,Z2597,Z3765⟩,⟨Z622,(R Z1498 u125 125),(R Z2801 u114 114),Z3901⟩,⟨(R u32 Z780 32),(R u102 Z1888 102),Z3220,Z3986⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4143,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1059,Z2311,Z3596⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),Z2653,Z3806⟩,⟨Z651,Z1535,Z2921,Z3921⟩,⟨Z804,(R u102 Z1955 102),(R u63 Z3270 63),Z4011⟩⟩,⟨⟨⟨Z307,Z4164,Z307,Z307⟩,(R u82 Z1120 82),(R u102 Z2363 102),Z3642⟩,⟨Z524,(R u32 Z1399 32),Z2700,Z3835⟩,⟨Z694,(R u32 (R (R Z1631 u24 24) u31 31) 32),Z2966,Z3942⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2008 u111 111) u119 119),Z3337,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4056 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z907 82),Z2017,Z3399⟩,⟨Z315,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R u63 Z2385 63),Z3668⟩,⟨Z541,(R u32 Z1407 32),(R (R Z2726 u55 55) u61 61),Z3847⟩,⟨Z706,(R u34 Z1716 34),Z2990,Z3951⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4099,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R Z2088 u43 43),Z3495⟩,⟨(R Z352 u87 87),Z1259,Z2512,Z3741⟩,⟨Z593,(R (R Z1470 u31 31) u61 61),(R Z2779 u38 38),Z3881⟩,⟨(R u95 Z753 95),Z1866,(R u108 Z3113 108),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z194,Z4130,Z194,Z194⟩,Z1023,Z2276,Z3560⟩,⟨Z406,(R u18 Z1299 18),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨Z633,(R u32 Z1504 32),(R (R Z2884 u24 24) u55 55),(R Z3909 u112 112)⟩,⟨Z786,(R Z1904 u97 97),(R (R Z3226 u125 125) u128 128),Z3997⟩⟩,⟨⟨⟨Z244,Z4153,Z244,Z244⟩,Z1076,(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨Z459,Z1349,Z2665,Z3816⟩,⟨Z659,(R Z1548 u96 96),(R (R Z2935 u59 59) u61 61),Z3930⟩,⟨(R (R Z828 u96 96) u112 112),Z1971,Z3317,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4061,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z922 23),Z2028,Z3445⟩,⟨(R u23 Z319 23),Z1227,(R u63 Z2398 63),Z3686⟩,⟨(R u107 Z545 107),Z1423,(R (R Z2748 u119 119) u125 125),Z3858⟩,⟨Z720,Z1765,Z2998,Z3956⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4106,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),Z2109,Z3512⟩,⟨Z380,Z1271,(R (R Z2538 u97 97) u114 114),Z3758⟩,⟨(R u108 Z606 108),(R u95 Z1475 95),(R u102 Z2787 102),Z3885⟩,⟨(R u95 Z762 95),(R Z1875 u38 38),Z3194,Z3977⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4135 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1037 23),Z2294,Z3577⟩,⟨(R u1 Z423 1),(R u82 Z1319 82),(R (R Z2641 u119 119) u123 123),Z3793⟩,⟨Z639,(R u32 Z1514 32),(R (R Z2906 u119 119) u128 128),Z3914⟩,⟨(R u32 Z791 32),(R u102 (R u98 Z1938 98) 102),(R u63 Z3235 63),Z4003⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4157,(R u102 Z282 102),(R u102 Z282 102)⟩,(R u82 Z1103 82),Z2332,Z3619⟩,⟨(R (R Z509 u66 66) u106 106),(R (R Z1366 u31 31) u59 59),Z2678,Z3827⟩,⟨Z665,(R u127 (R u95 Z1595 95) 127),Z2948,Z3935⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1984 u55 55),Z3323,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4079,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z935 23),(R u102 Z2040 102),Z3463⟩,⟨Z330,Z1236,(R Z2456 u44 44),Z3703⟩,⟨(R u107 Z551 107),(R Z1441 u96 96),(R (R Z2752 u119 119) u125 125),Z3866⟩,⟨Z724,(R u107 Z1790 107),(R (R Z3017 u106 106) u114 114),Z3960⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4111,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),(R u34 Z2134 34),Z3536⟩,⟨Z386,Z1283,(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨Z618,(R u95 Z1484 95),Z2794,Z3897⟩,⟨Z777,(R u102 Z1882 102),(R Z3199 u61 61),Z3983⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4139 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1048,(R Z2302 u61 61),Z3593⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨Z647,Z1532,(R Z2911 u128 128),Z3918⟩,⟨Z795,(R u102 (R u98 Z1948 98) 102),(R u63 Z3267 63),Z4008⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4161,(R u102 Z293 102),(R u102 Z293 102)⟩,(R u82 Z1114 82),Z2341,Z3637⟩,⟨Z517,(R Z1391 u123 123),(R (R Z2696 u100 100) u114 114),Z3831⟩,⟨Z670,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R (R Z2961 u123 123) u125 125),Z3939⟩,⟨(R u82 (R u65 Z864 65) 82),Z1997,Z3328,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4091,(R u1 Z100 1),(R u1 Z100 1)⟩,Z953,Z2064,Z3488⟩,⟨Z341,Z1248,(R Z2461 u44 44),Z3735⟩,⟨(R u107 Z558 107),Z1453,Z2762,Z3875⟩,⟨(R Z747 u31 31),(R u34 Z1800 34),(R Z3093 u59 59),Z3965⟩⟩,⟨⟨⟨Z172,Z4125,Z172,Z172⟩,(R u82 Z1010 82),(R u107 Z2211 107),Z3542⟩,⟨Z402,Z1288,Z2610,Z3773⟩,⟨Z628,Z1500,Z2859,Z3902⟩,⟨Z781,Z1892,Z3222,Z3989⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4145,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1069,Z2320,Z3602⟩,⟨(R u65 Z449 65),Z1337,Z2654,Z3808⟩,⟨Z652,Z1536,Z2922,Z3923⟩,⟨Z805,Z1958,(R u63 (R u32 Z3271 32) 63),Z4012⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4165,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1121 82),(R u102 Z2364 102),Z3644⟩,⟨Z529,(R u32 Z1400 32),Z2710,Z3837⟩,⟨Z701,(R u34 (R u1 Z1663 1) 34),Z2968,Z3944⟩,⟨(R u82 Z901 82),(R (R Z2009 u111 111) u119 119),Z3339,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4057,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),Z2019,Z3424⟩,⟨(R u23 Z316 23),(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R u63 Z2390 63),Z3670⟩,⟨(R u107 Z542 107),(R u32 Z1411 32),Z2736,Z3848⟩,⟨Z707,(R (R u34 (R Z1729 u2 2) 34) u38 38),Z2991,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4101,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z972 18),(R u107 Z2102 107),Z3496⟩,⟨Z353,Z1260,Z2513,Z3745⟩,⟨(R u108 Z595 108),(R (R Z1471 u31 31) u61 61),Z2781,Z3882⟩,⟨(R u95 Z756 95),Z1867,(R u108 Z3117 108),Z3973⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4131,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u23 Z1025 23),Z2281,Z3572⟩,⟨(R u1 Z417 1),(R u18 Z1303 18),Z2623,Z3789⟩,⟨Z634,Z1506,Z2898,Z3910⟩,⟨(R u32 Z787 32),(R u102 (R u98 Z1932 98) 102),(R (R Z3227 u125 125) u128 128),Z3998⟩⟩,⟨⟨⟨Z275,Z4154,Z275,Z275⟩,(R u18 Z1081 18),(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨Z486,Z1355,Z2670,Z3817⟩,⟨Z660,(R Z1549 u96 96),(R (R Z2938 u59 59) u61 61),(R Z3931 u112 112)⟩,⟨Z830,(R Z1979 u55 55),Z3318,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z924 23),Z2029,Z3452⟩,⟨(R u23 Z320 23),(R (R Z1229 u87 87) u96 96),(R u63 Z2402 63),Z3688⟩,⟨Z546,Z1424,(R Z2749 u119 119),Z3860⟩,⟨Z721,(R Z1768 u43 43),Z3004,Z3957⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4108,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z995 u24 24),(R (R Z2115 u97 97) u106 106),Z3517⟩,⟨Z382,Z1277,(R (R Z2539 u97 97) u114 114),Z3759⟩,⟨(R u108 Z607 108),(R u95 Z1476 95),Z2788,Z3886⟩,⟨(R u95 Z764 95),(R Z1877 u38 38),Z3195,Z3978⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4136 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1038 23),(R Z2297 u61 61),Z3579⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),(R (R Z2642 u119 119) u123 123),Z3794⟩,⟨Z643,(R u32 Z1515 32),(R (R Z2907 u119 119) u128 128),Z3915⟩,⟨Z792,(R u102 (R u98 Z1942 98) 102),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4005⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,(R u82 Z1107 82),Z2333,Z3620⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),Z2680,Z3828⟩,⟨Z667,(R u127 (R u95 Z1598 95) 127),Z2958,Z3936⟩,⟨(R u18 (R u1 Z840 1) 18),Z1985,Z3324,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4083,Z88,Z88⟩,(R u23 Z936 23),(R u102 Z2041 102),Z3464⟩,⟨Z331,Z1239,(R Z2458 u44 44),Z3704⟩,⟨(R u107 Z554 107),(R Z1442 u96 96),Z2753,Z3868⟩,⟨Z725,Z1791,Z3071,Z3961⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4112,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),(R u108 (R u107 Z2198 107) 108),Z3538⟩,⟨Z387,Z1285,(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨Z619,(R u95 Z1485 95),(R u102 Z2795 102),Z3898⟩,⟨Z778,(R u102 Z1886 102),(R Z3200 u61 61),Z3984⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4140 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1057,Z2307,Z3594⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),Z2647,Z3803⟩,⟨Z648,Z1533,Z2912,Z3919⟩,⟨(R u32 Z796 32),(R u102 (R u98 Z1949 98) 102),(R u63 (R u32 Z3268 32) 63),Z4009⟩⟩,⟨⟨⟨Z300,Z4162,Z300,Z300⟩,(R u82 Z1115 82),Z2345,Z3639⟩,⟨Z518,Z1394,(R (R Z2697 u100 100) u114 114),Z3832⟩,⟨Z671,(R u32 (R Z1629 u31 31) 32),(R (R Z2964 u123 123) u125 125),Z3940⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2005 u111 111) u119 119),Z3333,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,Z963,Z2070,Z3489⟩,⟨Z344,Z1251,Z2488,Z3737⟩,⟨Z559,Z1455,Z2768,Z3878⟩,⟨(R Z748 u31 31),(R u34 Z1802 34),(R (R Z3094 u44 44) u59 59),Z3967⟩⟩,⟨⟨⟨Z173,Z4127,Z173,Z173⟩,(R u82 Z1011 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3543⟩,⟨Z403,(R u18 Z1290 18),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨Z630,(R u32 Z1501 32),(R Z2880 u55 55),Z3904⟩,⟨(R u32 Z783 32),Z1893,Z3223,Z3991⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4147,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1070 u87 87),(R (R Z2323 u111 111) u125 125),Z3603⟩,⟨(R u65 Z450 65),Z1341,Z2655,Z3809⟩,⟨Z653,Z1545,Z2932,Z3924⟩,⟨Z808,Z1959,(R u63 Z3272 63),Z4013⟩⟩,⟨⟨⟨Z309,Z4166,Z309,Z309⟩,Z1126,Z2365,Z3651⟩,⟨(R Z534 u43 43),(R u32 Z1401 32),(R (R Z2721 u55 55) u61 61),Z3839⟩,⟨Z702,(R u34 (R u1 Z1666 1) 34),Z2971,Z3945⟩,⟨(R u82 Z902 82),(R (R Z2010 u111 111) u119 119),Z3341,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4059,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z2020,Z3427⟩,⟨(R u23 Z317 23),(R (R (R u23 Z1155 23) u31 31) u55 55),(R u63 Z2392 63),Z3680⟩,⟨Z543,(R u32 Z1412 32),Z2745,Z3849⟩,⟨Z718,Z1746,Z2992,Z3953⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z974 18),(R u107 Z2103 107),Z3498⟩,⟨Z362,Z1265,Z2525,Z3746⟩,⟨(R u108 Z600 108),(R (R Z1473 u31 31) u61 61),(R u102 Z2782 102),Z3883⟩,⟨(R u95 Z758 95),Z1872,(R (R Z3119 u123 123) u128 128),Z3975⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4132,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1027 23),Z2283,Z3574⟩,⟨(R u1 Z420 1),(R u18 Z1306 18),Z2624,Z3791⟩,⟨Z637,Z1510,Z2901,Z3912⟩,⟨(R u32 Z789 32),(R u102 (R u98 Z1936 98) 102),(R Z3228 u125 125),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z276,Z4155,Z276,Z276⟩,(R u18 Z1083 18),Z2329,Z3617⟩,⟨Z491,(R (R Z1363 u31 31) u59 59),Z2671,Z3823⟩,⟨Z663,(R Z1550 u96 96),Z2946,Z3932⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1982 u55 55),Z3319,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4063,(R u65 Z29 65),(R u65 Z29 65)⟩,Z926,Z2031,Z3460⟩,⟨Z322,(R (R Z1230 u87 87) u96 96),Z2444,Z3689⟩,⟨(R u107 Z547 107),Z1428,(R (R Z2750 u119 119) u125 125),Z3861⟩,⟨Z722,(R Z1770 u43 43),(R (R Z3015 u106 106) u114 114),Z3958⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4109,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),(R u34 Z2122 34),Z3521⟩,⟨Z383,Z1280,(R u34 (R u18 Z2551 18) 34),Z3760⟩,⟨(R u108 Z609 108),Z1478,(R u102 Z2789 102),Z3895⟩,⟨(R u95 Z767 95),(R u102 Z1880 102),Z3197,Z3979⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4137 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u23 Z1039 23),(R Z2299 u61 61),Z3589⟩,⟨(R u1 Z426 1),(R u82 Z1325 82),(R Z2644 u123 123),Z3799⟩,⟨Z645,(R u32 Z1516 32),(R (R Z2909 u119 119) u128 128),Z3916⟩,⟨(R u32 Z793 32),(R u102 (R u98 Z1943 98) 102),(R u63 Z3265 63),Z4006⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4159,(R u102 Z288 102),(R u102 Z288 102)⟩,(R u82 Z1109 82),Z2335,Z3632⟩,⟨Z513,(R u95 Z1368 95),Z2682,Z3829⟩,⟨Z668,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2959 u123 123) u125 125),Z3937⟩,⟨(R u82 (R u65 Z859 65) 82),Z1988,Z3325,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4085 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,Z941,Z2047,Z3465⟩,⟨Z333,Z1242,Z2459,Z3706⟩,⟨(R u107 Z556 107),Z1447,Z2755,Z3873⟩,⟨Z729,(R u107 Z1792 107),Z3086,Z3962⟩⟩,⟨⟨⟨Z139,Z4113,Z139,Z139⟩,(R u82 Z1008 82),(R u108 (R u107 Z2200 107) 108),Z3539⟩,⟨Z400,Z1286,Z2594,Z3764⟩,⟨Z621,(R u95 Z1487 95),(R u102 Z2799 102),Z3899⟩,⟨Z779,(R u102 Z1887 102),(R Z3201 u61 61),Z3985⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4141,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1058,Z2309,Z3595⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),Z2652,Z3805⟩,⟨Z650,Z1534,Z2920,Z3920⟩,⟨(R u32 Z797 32),(R u102 (R u98 Z1950 98) 102),(R u63 Z3269 63),Z4010⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4163,(R u23 Z306 23),(R u23 Z306 23)⟩,(R u82 Z1119 82),(R Z2354 u38 38),Z3641⟩,⟨Z520,(R u32 Z1395 32),(R (R Z2699 u100 100) u114 114),Z3833⟩,⟨Z690,(R u32 (R (R Z1630 u24 24) u31 31) 32),Z2965,Z3941⟩,⟨(R u18 Z890 18),(R Z2006 u111 111),Z3335,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z964 u87 87),Z2083,Z3491⟩,⟨(R Z347 u87 87),Z1254,Z2499,Z3738⟩,⟨Z565,Z1464,(R Z2776 u38 38),Z3879⟩,⟨(R Z749 u31 31),(R u34 Z1811 34),(R (R Z3096 u44 44) u59 59),Z3969⟩⟩,⟨⟨⟨Z184,Z4128,Z184,Z184⟩,(R u82 Z1012 82),(R u108 (R u107 Z2259 107) 108),Z3553⟩,⟨Z404,(R u18 Z1293 18),(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨Z631,(R u32 Z1502 32),(R (R Z2881 u24 24) u55 55),Z3906⟩,⟨Z784,Z1894,(R (R Z3224 u125 125) u128 128),Z3993⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4149,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1072 u87 87),(R Z2324 u111 111),Z3613⟩,⟨(R u65 Z452 65),Z1343,Z2656,Z3810⟩,⟨Z654,Z1546,(R (R Z2933 u59 59) u61 61),Z3926⟩,⟨Z814,Z1962,(R u63 (R u32 Z3273 32) 63),Z4014⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4167,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u23 Z1141 23),(R u102 Z2375 102),Z3661⟩,⟨(R Z536 u43 43),Z1403,(R (R Z2722 u55 55) u61 61),Z3840⟩,⟨Z703,(R u34 (R u1 Z1668 1) 34),Z2977,Z3947⟩,⟨(R u82 Z903 82),Z2011,Z3382,Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
