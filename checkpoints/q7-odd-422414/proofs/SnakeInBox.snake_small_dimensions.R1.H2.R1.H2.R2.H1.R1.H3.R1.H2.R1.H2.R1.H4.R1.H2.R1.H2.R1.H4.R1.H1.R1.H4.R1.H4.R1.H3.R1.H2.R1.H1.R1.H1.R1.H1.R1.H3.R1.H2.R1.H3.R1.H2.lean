import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101167352135830) (lf 8389369947) (lf 3211609)) (node (lf 10134659219) (lf 35738221944865) (lf 136905372803273) (lf 14362001443)) (node (lf 837755303000948874) (lf 14832738507) (lf 4501537042520553046066) (lf 16241279043)) (node (lf 1515687) (lf 14564368595) (lf 68727732084829) (lf 1515687))) (node (node (lf 13355901063) (lf 16711622839) (lf 778327) (lf 9664053264)) (node (lf 1237015) (lf 680003) (lf 1071986469458690250) (lf 16107044910)) (node (lf 8117414157133615890572) (lf 122609573945547) (lf 112434528969722038816768052) (lf 131955757547606)) (node (lf 7315365933) (lf 4353854988144777674774) (lf 1056831) (lf 7315365933))) (node (node (lf 13624270987) (lf 103366643826842) (lf 1859683) (lf 10200924184)) (node (lf 14429905047) (lf 47834057990151) (lf 138554573168874) (lf 138550679928886)) (node (lf 18143888220177) (lf 62127843434513) (lf 7986667575) (lf 133056611369066)) (node (lf 16174686353) (lf 8120901719) (lf 8658034801) (lf 16174686353))) (node (node (lf 13892706443) (lf 95509714816837451367415836) (lf 16040648871) (lf 100066027552796)) (node (lf 7969714099905612644488) (lf 15638012103) (lf 1958095) (lf 12885639232)) (node (lf 88521223381137) (lf 50033618231379) (lf 136905574121688) (lf 88521223381137)) (node (lf 4094107701) (lf 1117012018962530504) (lf 3162407) (lf 4094107701)))) (node (node (node (lf 1204363) (lf 35737953558581) (lf 51133398229021) (lf 3309929)) (node (lf 10403111059) (lf 4722659250934043246624) (lf 1925227) (lf 16643981347)) (node (lf 103914386186389) (lf 14027432077) (lf 134706483716275) (lf 16912449603)) (node (lf 1450121) (lf 14832836821) (lf 4722929499901061201980) (lf 1450121))) (node (node (lf 10268778631) (lf 136902151184537) (lf 6376054863) (lf 9664225296)) (node (lf 118207768879251) (lf 1728707) (lf 1071985919098699946) (lf 102266795671606)) (node (lf 10805764239) (lf 131405532684431) (lf 139104664576213) (lf 827482)) (node (lf 4058562945784431853582) (lf 122610110881991) (lf 1007679) (lf 4058562945784431853582))) (node (node (lf 7453250302387237781643) (lf 35738222026805) (lf 133056612294850) (lf 10201096216)) (node (lf 48932092911641) (lf 14430052551) (lf 1957999) (lf 113262180548666)) (node (lf 2214830097) (lf 7583965201) (lf 66528440393785) (lf 136355548954736)) (node (lf 63225878470707) (lf 5973385241) (lf 8657969217) (lf 63225878470707))) (node (node (lf 97316511015053) (lf 139101174472861) (lf 130857454583974) (lf 13087506460)) (node (lf 7969822190145161560200) (lf 1663051) (lf 4722875450107926216752) (lf 136352327729216)) (node (lf 864779649611399312) (lf 102158438002440724053245970) (lf 1121530463204868280) (lf 864779649611399312)) (node (lf 1499191) (lf 1117012018828214424) (lf 3350935) (lf 1499191)))) (node (node (node (lf 2617368583) (lf 35737953542169) (lf 139103053717661) (lf 3309941)) (node (lf 14161240211) (lf 106115288670369) (lf 4501501009324950503466) (lf 12885426222)) (node (lf 103914654638229) (lf 8707854109071898132620) (lf 134156727894194) (lf 128656685744206)) (node (lf 1908873) (lf 14832803989) (lf 139104664395965) (lf 1908873))) (node (node (lf 2885902347) (lf 4501284810151336230938) (lf 6241853521) (lf 9664413712)) (node (lf 100615582834823) (lf 1679555) (lf 68726792478765) (lf 113261912113206)) (node (lf 14966513807) (lf 8781650092566125297806) (lf 136355885498580) (lf 16643981402)) (node (lf 35737416622125) (lf 8191327264458147414166) (lf 778303) (lf 35737416622125))) (node (node (lf 1171471) (lf 68723570860085) (lf 958565) (lf 10201284632)) (node (lf 119307280507029) (lf 13893165191) (lf 7449960527) (lf 131953878499386)) (node (lf 4362346521) (lf 132505178595473) (lf 66527500640313) (lf 138555109113976)) (node (lf 133602945163411) (lf 103972048106303450790821912) (lf 3326211) (lf 133602945163411))) (node (node (lf 7674566190327676371080) (lf 138551351550108) (lf 1621357445551784008) (lf 128653330300956)) (node (lf 50031738707979) (lf 129206375243915) (lf 132507057660081) (lf 14362001475)) (node (lf 1315106070263595042) (lf 963886882651390098) (lf 8389615675) (lf 1315106070263595042)) (node (lf 4353710855362368126998) (lf 50033349713947) (lf 3260741) (lf 4353710855362368126998)))) (node (node (node (lf 10134610055) (lf 12953526455) (lf 138553297895580) (lf 3187075)) (node (lf 117108525703317) (lf 106115221553312) (lf 130307900334283) (lf 14362001454)) (node (lf 8117288054694580748428) (lf 4058707078566841499662) (lf 133605831098546) (lf 138552290541646)) (node (lf 129205167022219) (lf 48934106587207) (lf 139104060407996) (lf 129205167022219))) (node (node (lf 11476770955) (lf 103916399648923) (lf 423388948413939744) (lf 136349106503696)) (node (lf 14429642899) (lf 1745101) (lf 139104396091627) (lf 128655075131446)) (node (lf 122056529363086) (lf 5436465229) (lf 8121147479) (lf 16241279077)) (node (lf 62126769446957) (lf 999917328870719638) (lf 8658067577) (lf 62126769446957))) (node (node (lf 113809185431691) (lf 68723839311925) (lf 15637995687) (lf 133051108442136)) (node (lf 119309428007063) (lf 5436416009) (lf 1974511) (lf 12885450816)) (node (lf 12953329821) (lf 941365585509941392) (lf 4722911483302723125304) (lf 12953329821)) (node (lf 133053122240658) (lf 119311441666201) (lf 3227941) (lf 133053122240658))) (node (node (lf 7674638256168252833928) (lf 4228341815) (lf 1974505) (lf 138548935098396)) (node (lf 102814874558611) (lf 1679437) (lf 1085498367650955440) (lf 15704342595)) (node (lf 1499303) (lf 6241820755) (lf 8255266907) (lf 1499303)) (node (lf 101717107957911) (lf 4501428942383386017818) (lf 3293511) (lf 101717107957911))))) (node (node (node (node (lf 1138823) (lf 101167352037526) (lf 6241869853) (lf 3318163)) (node (lf 10403094675) (lf 4722659250934311747632) (lf 16712081641) (lf 737315)) (node (lf 1286173) (lf 15906480331) (lf 4501537042520552914994) (lf 16241942642)) (node (lf 1368201) (lf 14832804051) (lf 68727732084797) (lf 1368201))) (node (node (lf 13356032135) (lf 136901614297241) (lf 778319) (lf 100065222246416)) (node (lf 47832447000599) (lf 811075) (lf 1071986469458690218) (lf 16241279022)) (node (lf 10805797015) (lf 114912858300559) (lf 112434676543674628493180980) (lf 133055269191766)) (node (lf 61026184060971) (lf 122610110882003) (lf 1007735) (lf 61026184060971))) (node (node (lf 11476885643) (lf 103366643761306) (lf 13060772240729089523746) (lf 100065759117336)) (node (lf 118209782145159) (lf 12027664485213765386246) (lf 131957302051020) (lf 105565599039546)) (node (lf 35736342732825) (lf 7583965261) (lf 13798705064518622036022) (lf 136355146301546)) (node (lf 132504104607889) (lf 5973401625) (lf 1056889) (lf 132504104607889))) (node (node (lf 13892706439) (lf 106115557187741) (lf 130857454813382) (lf 102265050841116)) (node (lf 7969822190145161576596) (lf 14564335817) (lf 1974385) (lf 128655746220096)) (node (lf 106113677893785) (lf 63228026200147) (lf 136905574121656) (lf 106113677893785)) (node (lf 7852204085) (lf 977398781112287384) (lf 3162419) (lf 7852204085)))) (node (node (node (lf 1597579) (lf 35737953558553) (lf 68725718605853) (lf 3342697)) (node (lf 12013723795) (lf 4722659249834531618848) (lf 59930564976683) (lf 16912449571)) (node (lf 121506572230805) (lf 15906611405) (lf 134706483585203) (lf 16913031292)) (node (lf 1908913) (lf 16443449557) (lf 4722929499900524331068) (lf 1908913))) (node (node (lf 10268844169) (lf 16711622809) (lf 14967038159) (lf 13087408144)) (node (lf 10268893319) (lf 1859779) (lf 1941613) (lf 105565330604086)) (node (lf 14966595735) (lf 8781650092566125297862) (lf 139104933028053) (lf 15704342618)) (node (lf 4058562945784431820814) (lf 119311441649815) (lf 974959) (lf 4058562945784431820814))) (node (node (lf 86321394720907) (lf 35738222026797) (lf 827491) (lf 13087473688)) (node (lf 3246879176145877778452) (lf 118210990497927) (lf 7584211051) (lf 117660227125306)) (node (lf 4362346525) (lf 132505178595533) (lf 66528440295513) (lf 138554572243056)) (node (lf 92487031301390908245950482) (lf 8120901705) (lf 1056833) (lf 92487031301390908245950482))) (node (node (lf 114908697059469) (lf 105565801365660) (lf 130857051930790) (lf 113260167282716)) (node (lf 1269787) (lf 58829979639883) (lf 4722875450107926020144) (lf 138551351017536)) (node (lf 319523) (lf 133605092925651) (lf 8389615731) (lf 319523)) (node (lf 65424767508531) (lf 67626206978131) (lf 3178821) (lf 65424767508531)))) (node (node (node (lf 4764852231) (lf 66524816023605) (lf 139103053652125) (lf 3342709)) (node (lf 14161436819) (lf 106115490054320) (lf 4501501008774590709802) (lf 548910)) (node (lf 121508719763613) (lf 1695823) (lf 134156727763122) (lf 131955220676686)) (node (lf 1044936280432230536) (lf 16443416725) (lf 139104597410012) (lf 1044936280432230536))) (node (node (lf 5033517067) (lf 4501284810151336165402) (lf 6241853473) (lf 128652524994576)) (node (lf 118207768879239) (lf 1745091) (lf 68727060930637) (lf 117659958689846)) (node (lf 87971266216078) (lf 8781650092566125265038) (lf 138554908754132) (lf 16912449626)) (node (lf 35737416622097) (lf 999917878962176150) (lf 4722915986902753198142) (lf 35737416622097))) (node (node (lf 43433863553039) (lf 68723570860077) (lf 16040927459) (lf 10201374744)) (node (lf 101715631349911) (lf 14430036103) (lf 7449960495) (lf 133053390143546)) (node (lf 4362346513) (lf 132505178579089) (lf 4722911483303528562776) (lf 4362346513)) (node (lf 133603213598867) (lf 136903762043093) (lf 3350935) (lf 133603213598867))) (node (node (lf 7674638247921714299016) (lf 4362592315) (lf 1621361843598295112) (lf 131951865233436)) (node (lf 10537361555) (lf 129206509461643) (lf 1085498367919587536) (lf 14362894422)) (node (lf 1368103) (lf 1089987672217763986) (lf 8255332459) (lf 1368103)) (node (lf 4353710855362368028694) (lf 4501428942933745877066) (lf 3293509) (lf 4353710855362368028694)))) (node (node (node (lf 11208351879) (lf 106115288719513) (lf 138553297830044) (lf 3219847)) (node (lf 116558434312338) (lf 1597507) (lf 130307900334251) (lf 737326)) (node (lf 8117414157133615939732) (lf 4058707078566841466894) (lf 2007157) (lf 14362034262)) (node (lf 12483649674) (lf 65426915254343) (lf 1056891) (lf 12483649674))) (node (node (lf 13624254603) (lf 103916399583387) (lf 576512435524665376) (lf 138548129792016)) (node (lf 118209782145171) (lf 116561924391106) (lf 132507057873101) (lf 131953610063926)) (node (lf 122056529330318) (lf 5436465225) (lf 8121147447) (lf 16643981413)) (node (lf 62126769446929) (lf 1777753) (lf 8658067569) (lf 62126769446929))) (node (node (lf 9731956871) (lf 35738221912093) (lf 16040878279) (lf 136349643374616)) (node (lf 119307817394325) (lf 7047159881) (lf 16175194319) (lf 13087801408)) (node (lf 10805780625) (lf 1080978823360118928) (lf 136905641238745) (lf 10805780625)) (node (lf 133053390676114) (lf 136903762043033) (lf 3260709) (lf 133053390676114))) (node (node (lf 1812127763) (lf 4228341807) (lf 16712016073) (lf 376867)) (node (lf 102814874558603) (lf 5436448843) (lf 1085497268139327664) (lf 15705071722)) (node (lf 1368199) (lf 7852433491) (lf 8255266875) (lf 1368199)) (node (lf 100617327796375) (lf 1810525) (lf 3162443) (lf 100617327796375))))) (node (node (node (node (lf 1204359) (lf 100617260679318) (lf 51133398294557) (lf 3309923)) (node (lf 12013707411) (lf 4722659250934311747616) (lf 16175145161) (lf 16107044899)) (node (lf 121506840682651) (lf 14832771277) (lf 4501537041969656250418) (lf 16643981379)) (node (lf 1908903) (lf 16443416787) (lf 4722929499901061333084) (lf 1908903))) (node (node (lf 7305658333200028598407) (lf 12953526425) (lf 6376087639) (lf 102264245534736)) (node (lf 10268893331) (lf 1630403) (lf 1071986469458493610) (lf 16643981358)) (node (lf 10805797007) (lf 122609573945543) (lf 139104933028083) (lf 136353804124246)) (node (lf 61026184060967) (lf 119311441748167) (lf 1007727) (lf 61026184060967))) (node (node (lf 13624369291) (lf 102816283967642) (lf 13060808269526108487714) (lf 102264782405656)) (node (lf 7896026202252887867526) (lf 118211393167559) (lf 138554371817676) (lf 12482797626)) (node (lf 2214830105) (lf 5436448785) (lf 2039929) (lf 138554169589866)) (node (lf 131954281685136) (lf 66526426882073) (lf 8658034753) (lf 131954281685136))) (node (node (lf 927820697673220230) (lf 139101174472891) (lf 130857454813350) (lf 105563585773596)) (node (lf 7969822186296669536392) (lf 15638077641) (lf 62129856716849) (lf 131954281152576)) (node (lf 106113677893777) (lf 63228026216531) (lf 136905573990584) (lf 106113677893777)) (node (lf 4094074901) (lf 1117012018962530456) (lf 3211577) (lf 4094074901)))) (node (node (node (lf 1597587) (lf 66524816023607) (lf 8389369941) (lf 3244397)) (node (lf 14161207443) (lf 106115557171361) (lf 4501501009324950700106) (lf 12214255662)) (node (lf 103914386186381) (lf 14832738445) (lf 133605898215603) (lf 117661569302606)) (node (lf 1515657) (lf 14564368533) (lf 139104664527069) (lf 1515657))) (node (node (lf 110511187435657) (lf 1531963) (lf 1827031) (lf 113259361976336)) (node (lf 12282175639) (lf 11953940565911115726914) (lf 68727060930667) (lf 12214362166)) (node (lf 14966546583) (lf 8191291231262545068174) (lf 1135043461982863572) (lf 16107044954)) (node (lf 4058562945234340462606) (lf 122609976631495) (lf 974911) (lf 4058562945234340462606))) (node (node (lf 112710479126669) (lf 35738222026781) (lf 860261) (lf 113259898847256)) (node (lf 3246879176145877778440) (lf 14430101703) (lf 7584211023) (lf 12482986042)) (node (lf 35736342700049) (lf 114912858316945) (lf 66528306077785) (lf 136355683172466)) (node (lf 102816619585683) (lf 5973286937) (lf 3162371) (lf 102816619585683))) (node (node (lf 114910844559503) (lf 138551351550138) (lf 1908841) (lf 117658213859356)) (node (lf 50031738724379) (lf 99740291233316286277107722) (lf 4722875450107657584688) (lf 13825065027)) (node (lf 417827) (lf 133604958691475) (lf 8389615723) (lf 417827)) (node (lf 65424767508519) (lf 51133398278171) (lf 3195205) (lf 65424767508519)))) (node (node (node (lf 9597689991) (lf 66524816023577) (lf 138553297895628) (lf 3252619)) (node (lf 7748434236364146507923) (lf 106115490054304) (lf 131407546245347) (lf 1597486)) (node (lf 103914386137229) (lf 61028331806795) (lf 1099011914909499570) (lf 133054732320846)) (node (lf 1400875) (lf 9003002018649834406036) (lf 139104597409980) (lf 1400875))) (node (node (lf 9597722763) (lf 4501284809600976371738) (lf 5973352481) (lf 131951059927056)) (node (lf 118209782161559) (lf 1679561) (lf 110016382146554406048989228) (lf 12214550582)) (node (lf 999887088542466190) (lf 8781650092016033906830) (lf 138555110105300) (lf 15704342629)) (node (lf 62126769446959) (lf 972895731106496662) (lf 1958111) (lf 62126769446959))) (node (node (lf 43433863536647) (lf 68723570860061) (lf 15638225095) (lf 128653061865496)) (node (lf 119307817394327) (lf 7896134315035445444742) (lf 7449731119) (lf 136351925076026)) (node (lf 10805813401) (lf 132505178546321) (lf 4722911483303528562744) (lf 10805813401)) (node (lf 102266796662930) (lf 119311441764505) (lf 3178789) (lf 102266796662930))) (node (node (lf 7674638256168252850316) (lf 4362592311) (lf 16712081641) (lf 133051376877596)) (node (lf 10537361547) (lf 927853687049044106) (lf 1085498367919587504) (lf 737347)) (node (lf 1324087979878400006) (lf 1744981) (lf 8255332443) (lf 1324087979878400006)) (node (lf 4353710854812276670486) (lf 4501428942933745877018) (lf 3342661) (lf 4353710854812276670486)))) (node (node (node (lf 13355835527) (lf 136902151184567) (lf 1826911) (lf 83572547584016)) (node (lf 116558702747794) (lf 581699) (lf 130307900137643) (lf 827438)) (node (lf 8117414157133615939724) (lf 4058707078016750108686) (lf 68727597867123) (lf 14362124374)) (node (lf 15704875146) (lf 4353854988144777773126) (lf 1056887) (lf 15704875146))) (node (node (lf 10403045515) (lf 102816351084699) (lf 576512435524599840) (lf 85772107743256)) (node (lf 12282159239) (lf 1630279) (lf 139104127639757) (lf 133053121708086)) (node (lf 122056126677134) (lf 7583965263) (lf 7986896983) (lf 16912449637)) (node (lf 12953460881) (lf 5973401685) (lf 1056893) (lf 12953460881))) (node (node (lf 113809185431687) (lf 68723839311917) (lf 16040878247) (lf 138548666662936)) (node (lf 119309428007061) (lf 14027399367) (lf 1958123) (lf 113262583201856)) (node (lf 12953329817) (lf 1080978823360086160) (lf 136905641238713) (lf 12953329817)) (node (lf 3825639475) (lf 136903762026649) (lf 3309861) (lf 3825639475))) (node (node (lf 3422773267) (lf 4228309039) (lf 2040041) (lf 12214255651)) (node (lf 12550627475) (lf 6241787981) (lf 1990771) (lf 16107044931)) (node (lf 12282290311) (lf 7852466261) (lf 8255135803) (lf 12282290311)) (node (lf 828762948696850582) (lf 6241869909) (lf 3162451) (lf 828762948696850582))))) (node (node (node (node (lf 1597575) (lf 1515577) (lf 68725718605901) (lf 3342691)) (node (lf 14161191059) (lf 4722659250934311682080) (lf 16712016073) (lf 16241279011)) (node (lf 86322065875085) (lf 15906513101) (lf 134706483716307) (lf 16644595832)) (node (lf 1515697) (lf 14295916693) (lf 4722929499901061333052) (lf 1515697))) (node (node (lf 84122371432583) (lf 16711688377) (lf 6376087631) (lf 105562780467216)) (node (lf 100615582834835) (lf 1663171) (lf 1062978719843958954) (lf 16912449582)) (node (lf 14966595739) (lf 122609439695047) (lf 136905641320661) (lf 138552827412566)) (node (lf 4058562945784431853606) (lf 119311441748119) (lf 1007711) (lf 4058562945784431853606))) (node (node (lf 13624500363) (lf 1548349) (lf 16309379299) (lf 105563317338136)) (node (lf 1253401) (lf 13893181639) (lf 138554573168844) (lf 13087752250)) (node (lf 35736342732817) (lf 7583965257) (lf 66528440393817) (lf 133057014022256)) (node (lf 1466419) (lf 8120901717) (lf 1056881) (lf 1466419))) (node (node (lf 1187857) (lf 139100906021021) (lf 127558517047462) (lf 10469531676)) (node (lf 7969822190145161576584) (lf 15638143177) (lf 4722875450107926216784) (lf 133053792796736)) (node (lf 106113677861009) (lf 50033618214931) (lf 136904768684216) (lf 106113677861009)) (node (lf 7852236853) (lf 1117012018962432152) (lf 3277117) (lf 7852236853)))) (node (node (node (lf 106662426919046) (lf 66524279136281) (lf 8389369885) (lf 3285391)) (node (lf 12013756563) (lf 106115557105825) (lf 4501501009324950700074) (lf 12482723886)) (node (lf 121508719730843) (lf 15906480269) (lf 134156727894226) (lf 13825163342)) (node (lf 1908921) (lf 16443482325) (lf 139104664527037) (lf 1908921))) (node (node (lf 13490069641) (lf 4501284810151336230954) (lf 1827023) (lf 117657408552976)) (node (lf 14429659287) (lf 1646787) (lf 68726792478797) (lf 13087719478)) (node (lf 14966546575) (lf 8781587041621250719886) (lf 138555110105330) (lf 16241279066)) (node (lf 1450033) (lf 999917878962176198) (lf 909375) (lf 1450033))) (node (node (lf 112160656171146) (lf 68723839311931) (lf 893029) (lf 117657945423896)) (node (lf 101715094462613) (lf 118211393151111) (lf 7584210991) (lf 128655343566906)) (node (lf 2214797329) (lf 132505178595529) (lf 66528305946681) (lf 138554706460786)) (node (lf 133603213631667) (lf 8120901657) (lf 3293443) (lf 133603213631667))) (node (node (lf 6493974569610265067656) (lf 138551150198940) (lf 66528037642313) (lf 10469720092)) (node (lf 50031738707987) (lf 129206509478091) (lf 132507192107185) (lf 13826023502)) (node (lf 811043) (lf 133605092909203) (lf 8389615707) (lf 811043)) (node (lf 4353710855362368127014) (lf 67626206978123) (lf 3227973) (lf 4353710855362368127014)))) (node (node (node (lf 10134560903) (lf 11511308765289750364184) (lf 121510263619740) (lf 3342711)) (node (lf 86321931657363) (lf 106115489988768) (lf 131407546245291) (lf 13825065006)) (node (lf 6936696433977169445004) (lf 4058707078566841499718) (lf 1099011914909499570) (lf 136353267253326)) (node (lf 58827831894059) (lf 1761367) (lf 139104597278908) (lf 58827831894059))) (node (node (lf 10403029131) (lf 103916399648939) (lf 576512435524665424) (lf 133050571571216)) (node (lf 12282159251) (lf 1745097) (lf 110016824868412175078228012) (lf 12214640694)) (node (lf 122056529363094) (lf 1712209) (lf 8121147507) (lf 16107044965)) (node (lf 62125695688721) (lf 999917878962077846) (lf 1949918) (lf 62125695688721))) (node (node (lf 9731956875) (lf 35738221977629) (lf 16040927399) (lf 131951596797976)) (node (lf 101715094462601) (lf 1646665) (lf 16175194347) (lf 138550948364346)) (node (lf 10805813393) (lf 1080978823360118984) (lf 4722911483303528431672) (lf 10805813393)) (node (lf 133053390700723) (lf 136903762043081) (lf 3195173) (lf 133053390700723))) (node (node (lf 7674638256168252850312) (lf 4362592303) (lf 16175145161) (lf 136349911810076)) (node (lf 12550643867) (lf 1053955576127045770) (lf 1085498367919390896) (lf 1597530)) (node (lf 12282290311) (lf 5973385299) (lf 8255332411) (lf 12282290311)) (node (lf 101717107957927) (lf 4501428942933745811482) (lf 3211591) (lf 101717107957927)))) (node (node (node (lf 11208417415) (lf 12416639129) (lf 778331) (lf 85771570872336)) (node (lf 116558702772373) (lf 614467) (lf 131407411962027) (lf 15704342574)) (node (lf 8117414155484147122316) (lf 114912858300615) (lf 66528306159701) (lf 128657222615126)) (node (lf 4094009387) (lf 4353854988144777773078) (lf 1056879) (lf 4094009387))) (node (node (lf 11476787339) (lf 103366643826858) (lf 576512435256164384) (lf 10200834072)) (node (lf 14429642887) (lf 47834058006599) (lf 139104396091597) (lf 136351656640566)) (node (lf 1318945) (lf 5436465169) (lf 7986896951) (lf 131957099724906)) (node (lf 16174817457) (lf 5973401673) (lf 8658067521) (lf 16174817457))) (node (node (lf 13892722831) (lf 68723839311901) (lf 15235342503) (lf 10469359644)) (node (lf 6789122479188201341064) (lf 14564270279) (lf 16040943823) (lf 117660629778496)) (node (lf 12953329809) (lf 1728595) (lf 136905641107641) (lf 12953329809)) (node (lf 4094074931) (lf 136903761928345) (lf 3326245) (lf 4094074931))) (node (node (lf 5570256915) (lf 1581121) (lf 1908937) (lf 12885426211)) (node (lf 12550627467) (lf 14027432139) (lf 4501537042520553046098) (lf 16107724912)) (node (lf 1450151) (lf 7852499029) (lf 2072701) (lf 1450151)) (node (lf 101167352135846) (lf 6241869901) (lf 3277139) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d4e0db81bb0d21 0x1d4c31081b50c4d 0x1d5621183168ea7 0xeca3abc33d099a) (w 0xaea3acc2010a16 0x6cc144475b85c6 0x1d241e786568ebb 0xd361a683308ebf)) (q (w 0x1d8610581bb0511 0xaea3b1c44708c5 0x9d4346476587b2 0x15f42d9476784ee) (w 0x1dae0c082008ed3 0xaac250476d840a 0x81c100476f854e 0x1dce00c83328ee3))) (q (q (w 0xccc3bac2ff0eb5 0x176430a860c8eef 0x73c11f44b7896e 0x1de60da82888bb3) (w 0x1dee39684030ce5 0x19ca3bec0f30271 0x53c21f477f849a 0x9ec34847818692)) (q (w 0x2ce05983b68f07 0x1e162bc857b0d99 0x1e1e13982750d51 0x1e2620f84210e35) (w 0x1e2e35285390d31 0x1e3629c85410d7d 0x1e34392853b0d65 0x1dde3bb83348f1f)))) (q (q (q (w 0x1a3a3c8c1970351 0x10fa3c9c27704e6 0x55433647958782 0xf3c38d864f0806) (w 0x4fc21f843d0782 0x1e662a884ec8f2f 0x3a3cdc289087e 0x18642f1479d83a6)) (q (w 0x72e0b881cb0baa 0xa0a2f1c0c10279 0x11841db479f849e 0x12e427944618b6e) (w 0x1e8e1ed85668f43 0x1b5a3d2c5250a25 0x1b0a3d3c6eb04c6 0x1e9e3d3826904ce))) (q (q (w 0x4ea3d4c4810ac1 0x2bc09b47ab815e 0x1aca3d7c6990f5b 0x1ec609b80ad015e) (w 0xa1a3d9c6f3001d 0x6fc14c47b584e6 0x48613481208f6f 0x1ee6366856f0dad)) (q (w 0x1b823ddc5cb0d85 0x1bdc00747bd8b96 0x1f06385800e8f7f 0x3a3e1c6db001d) (w 0x3cc07a87c58d8e 0x1f2613782948f8f 0x1d92195c2cd0655 0x184387476587aa))))) (q (q (q (q (w 0x71c11847cb8f7e 0x1c9c29c87508f9b 0x1c5c29d86b08f9f 0x1b7c2a086aa8fa3) (w 0x1f56357800e8fa7 0x1f5e10d80ad01bd 0x1b7c359820d0e49 0x1f6e2a086c08fb3)) (q (w 0x1f7635983c10d7d 0x5c42f2861b0bad 0x179611182008baf 0x3fc3efc0610271) (w 0x1aa413e868e8fc3 0x1ac43f0800e8fc7 0x15ac2c447e18d5e 0x1f9e2f582ac8fcb))) (q (q (w 0x1fa6360827d0d4d 0x1fae36585390da9 0x177a238c4cf08e1 0x4da2e9c1710ba6) (w 0x1fb607e85df814a 0x8123f7c5250ac9 0x5743eb47f188c2 0x1fce13282408faf)) (q (w 0x1fd61208043047d 0xa523fbc03f0489 0x1843e147f984ca 0x3fc07e87be8ff7) (w 0x1ffe25f84f28ffb 0xee23fdc7fb0db9 0x1a42400c2a50552 0x1d9e3b386ab04fa)))) (q (q (q (w 0x200e37485370dcd 0x2016355853b0dd1 0x201e36f853d0dcd 0x16da25bc4b702e1) (w 0x149428848098992 0x203622384a29017 0x1462407c4210879 0x16e43744811888e)) (q (w 0x11d43a548138b7e 0x205e1b283f4902b 0x1ba240cc5250ac1 0x1c8240dc5c10b92) (w 0x12fc27b481d88ea 0x172c2e186e8903f 0x208e2e186be9043 0x1e14367857d0e55))) (q (q (w 0x93c1268678904b 0x20a62b585b2904f 0x20ae37083650dcd 0x1a44416c4d50db9) (w 0x85e2eb8216905f 0x3a2ebc695001d 0x42c04e48319002 0x3a419c0830722)) (q (w 0x170c3a448358dde 0x73410048378b8e 0xb9c27c40a7814e 0x134c350483985c6) (w 0x132c34f483b8e7e 0x1a9241dc83b099e 0x155a41ec6990782 0xb44199483f8a3a)))))) (q (q (q (q (q (w 0x210e0e482309083 0xe601c803f00dd 0x13e427a83070989 0x4da423c18f108b) (w 0xa12424c0af02aa 0xf3c2ab484b8296 0x213e2568584909b 0x4da280c1c90a01)) (q (w 0x6dc275485181e6 0x2fc05c800e90a7 0x215e0cb81ac90ab 0x173242cc19d0489) (w 0x16c31845cd8c32 0x6bc0d5485b8ffa 0x39c1c6809c90bb 0x6cc0d4485f81be))) (q (q (w 0x218e1a484ea90c3 0x162a432c20f1099 0x841994867895a 0x21ae28d858690d3) (w 0xa1a436c33709d5 0x71c0f8486f835e 0x21ce123828490e3 0xa2243ac17303e5)) (q (w 0x83432d4877835e 0x65c35248798416 0x834348487b8daa 0x108c387487d8d1a) (w 0x83c2ab487f883e 0x220e1a782ba9103 0x221620782550b11 0x12a2443c0630275)))) (q (q (q (w 0xa22444c043008a 0x7240f7488b841a 0x146c1238596911b 0x22460da84ec911f) (w 0x1c1a449c0510351 0x13aa44ac6db041a 0xe2c29848978956 0x226e255848c9133)) (q (w 0x1ba44ec2190525 0x11dc279489f837a 0x228e12382869143 0x17f2452c38f0b31) (w 0x155a2fec5eb0c32 0x18642fd48a78a36 0x22a605181f08bf7 0x165a455c51d0e31))) (q (q (w 0x14ac2cb48ad84ca 0x22c60d784ea915f 0x18d2459c4f90dc9 0x6d445ac6a10366) (w 0x22d63a988b4916f 0x1ba2194c3290b6d 0x10742db48b9841e 0x2541c6809e9177)) (q (w 0x22fe25684ea917b 0xcd627082cd0669 0x1992195c4e10655 0x8c1dc48c184aa) (w 0xe2415d48c3803e 0x1b7403187fa918b 0x231e16783b88ff7 0x1582464c1970d85))))) (q (q (q (q (w 0x72428148cb8a66 0x81c2368566919b 0x23460c58566919f 0x139a469c4410919) (w 0x192c00748d5895a 0x23660de807491af 0x17342f548db80ae 0x14d22e6c2ad0002)) (q (w 0x61c14a45eb8b22 0x15c09c48dd852e 0x23860e7820491bf 0x1622471c1cf0489) (w 0xe2c2c948e58a36 0x23a6292859291cf 0x23ae38d80ed0cd9 0xaea2c8c59104e1))) (q (q (w 0x172c375402f805e 0xb7c16a48ed8b7a 0x106415c841a91df 0x106e1a4843e8833) (w 0x2ca478c0610275 0xe3c28748f38eca 0x23de12687b491eb 0x23e62d4859b0509)) (q (w 0x169c2cd83c30875 0x15840c785648b4f 0x203626e880c91f7 0x1462432c53b10c9) (w 0x14dc2d948fd839e 0x24062de85b291ff 0x15f440b4903883e 0xb9416e8468902f)))) (q (q (q (w 0x241e2858530920b 0x1312484c5c50509 0x17242d9490b8616 0x243e0df84f4921b) (w 0x2446266833d0631 0x15b426584ad0919 0x245623a84f89227 0x58c14a49178b6a)) (q (w 0xd9c1b085cc9233 0x6bc23684f886c3 0xd9e10a82890ab2 0x124a2e6c90b09e5) (w 0xcfc21f490b85d6 0x10ac16683b89237 0x15bc20083f6923b 0x248626a85b2923f))) (q (q (w 0x1442491c15b0275 0x163c2634925839e 0x7540bf824309f2 0x143c28c81790b6a) (w 0xb8416e837108ca 0x16d425182d5056e 0xcf42734927888e 0x118c0c2846a9253)) (q (w 0x24b622385b51257 0x170c200856f0b09 0x149c29486a50d4e 0xb2428782bb0a36) (w 0x1a6c4968927075a 0xbcc17880450956 0x16d434a84a90946 0x752493c009088e))))))) (q (q (q (q (q (q (w 0x111c49385190332 0x28c1d0492d8012 0x15c0ad8132925f 0x24ce43885129263) (w 0x1a9a49ac33f0631 0x16e449bc6a10972 0x16f449b49398b82 0x100c21d49378b8e)) (q (w 0x24f634d865f1277 0x238a49fc56f0d4d 0x11e423249418332 0x131c4a2c1791287) (w 0xae4223850f0a52 0xf3c21d49478b6a 0x252e200843a9293 0x24b24a6c1bd0531))) (q (q (w 0x9a414a492d928e 0x253e2008584928f 0x66a4a8c40f0875 0x146425489538f3a) (w 0x1a5449684470b6a 0x15c44a7869a92ab 0x1a94353868f1272 0x146c29385290f3a)) (q (w 0x255424c850f0a32 0x12662558695125a 0x100c35382670cbd 0x253c353492d8802) (w 0x80a4aac51b0a52 0x25660bb8957843e 0x24fe294893f12a9 0xab24aac2631231)))) (q (q (q (w 0x9a448c45f58bea 0x131c0bd894292b7 0x257601184649287 0x111c28785291285) (w 0x12662da84990572 0x19024afc4df0b6d 0x35c0374961816a 0x146c255894e92c7)) (q (w 0xa124a7c6a70ade 0x259e127896582a2 0x16ca4b4c3370879 0x12542db496b8ade) (w 0x1256255893f0a1e 0x1a6a49fc1990f39 0x66a24ac499092a 0x10ea24cc1d50012))) (q (q (w 0x4fc09c496d827e 0x954076823092df 0xebc01083b292e3 0x25d60a8843a92e7) (w 0x10ea4bbc337086d 0xf1444049798296 0x25f60df829292f7 0x12524bfc5bd0d4d)) (q (w 0x841014495926e 0xcf427549378046 0x260e1dd84369303 0x66a4c2c3bb0875) (w 0x12624c3c03f127e 0x11940118179127e 0x12a429a847d08c6 0x111c26e850f0a32))))) (q (q (q (q (w 0x125415d8303097a 0x171c49444958d2a 0x16f420f89768933 0x107c1f949778802) (w 0x262e210839c9313 0x16da4c6c2e907e5 0xf0c4ba498f89ae 0x10da4c8c6410d22)) (q (w 0x100434b8993867a 0xdc415c84c6932b 0x266626e85b6932f 0x11f423281810acd) (w 0x1a5c23689289337 0x24a61d6842b08c6 0x11f44cec17908c9 0xaec1c088fa933f))) (q (q (w 0xab24d0c4bd0a4a 0x26844a745ef8bde 0x1a5a4a7c695092a 0x265c2158929099a) (w 0x12ac4a785110126 0x266435084dd088e 0x1a6c34a84951342 0x253e2a584e69253)) (q (w 0x118c232802305a9 0x1e2c41e839c932f 0x107c4cc83ad0d32 0x24ac15e849506be) (w 0x1a6c22384dd1252 0x24a623a8560875b 0xbcc25489870661 0x261e26e8447001e)))) (q (q (q (w 0xb44235801b0665 0x261e26e8447130e 0x13742238479132d 0x261c41e89769347) (w 0x10bc25c86a70d2a 0x1a6c28889291346 0xdb41b58381070a 0x1a541d684bb0576)) (q (w 0x25fa1b6c447092a 0xdb449c86a51342 0x26221b6c4950d2a 0x3ac1fa43ad8802) (w 0x24e619e8982892b 0x10f24bbc3fb086d 0x51421d497f8802 0x26862af8200930f))) (q (q (w 0xfa24d1c1530c41 0x26961d783b9016a 0x1a6a2f9c5f30559 0x14d428749a78802) (w 0x26ae0a182849353 0x3a4d6c35309ed 0x4ec07989af80b6 0x197c31080f510aa)) (q (w 0x4fc0a581530f5e 0x16ca42ac3970d2a 0xfbc18c49b18b7e 0xab21f7c43d0b66) (w 0x3b41fb45fd8bfa 0x9e434749b38afa 0xe5604c8394936b 0x128c250804705e9)))))) (q (q (q (q (q (w 0x12cc2038584936f 0x21f410a8960880f 0x164c35349618d22 0x10f24dcc3fb0802) (w 0x98c12049bb87f6 0x254e1688952937b 0xbd24dfc2370335 0x1a5a4e0c0470d2a)) (q (w 0xaf435082e90eae 0x1a5449589531256 0xae44e04953808e 0x270e16683ae9383) (w 0x16dc193847908c5 0x146440689531382 0x13741b684470942 0x265c1d4899a864f))) (q (q (w 0x16644d4847d08c6 0x203428c8047137e 0xc9c15d82ef0602 0xdb422384a10d2a) (w 0xc9e26e85b709ba 0x4ea4a9c47509e5 0x26fe2da8137007a 0x24224e0c0650279)) (q (w 0xaf418d49c5842a 0x27261058288938f 0xdc24e5c21d0ac9 0xa9416a43718552) (w 0xdce154837285ab 0xbda17ac2a705e9 0xa9c3ba42f7854e 0xcae215832a8eeb)))) (q (q (q (w 0x23ba45ac27f1169 0xe3c2f548ef854a 0x148e22885228bd7 0xbb2161c29d0585) (w 0x113423942ed853e 0x1486228852088e7 0xda2227c44f0969 0x5ac0ba43698542)) (q (w 0x5d60b7844482d7 0x11c20b7c16f0885 0x10ac4634443889a 0x11c62e18864888b) (w 0x256225ac42f11e1 0x107c48f48658162 0x1e062e38780918f 0x4f23cfc2730f3d))) (q (q (w 0x171c20d48f1885a 0x5b60b681ca923f 0x1e5a0e5c56f1205 0x10841d047898f12) (w 0x1e5e2b783f28743 0x10fa481c5cb0875 0x107c4a549598846 0xd8615083609297)) (q (w 0xfd24e6c5c709cd 0xf0c49749cf883e 0x27462a085b2925f 0x1e6a4b3c27312cd) (w 0x173c000479b8b8a 0x62e880008b9f 0x5c22e8c5d502e1 0x17740b845d58bb6))))) (q (q (q (q (w 0x176e2f682ac82e3 0x150a156c5f10559 0x18642f045438c2e 0x176e30d85da8bbb) (w 0x17522f0c6150bdd 0x183c15645d58c1e 0x17b630185f8855b 0x17ca2e7c6030b9d)) (q (w 0x17a400045ef8c06 0x5d615181748003 0x5d20b7c2a302dd 0x112c0b741758896) (w 0x112e1c2890682df 0x3a2f4c2ab001d 0x1c0c00745f18536 0x17e637f800e8be7))) (q (q (w 0x3a301c669001d 0x1bec007460f8e0e 0x185e315800e8c2b 0x244230cc5bf0f3d) (w 0x170c3c4461b8846 0x19a62de894a8c57 0x24ba3c4c425102d 0xb4c1b8479f8a82)) (q (w 0x1a3240bc093001e 0x241e13c8691043a 0x143c1b880930a21 0x24be2bc85b29223) (w 0x3124e9c2eb07e5 0x10c0ce49d58032 0x24048885893af 0x276e12787b493b3)))) (q (q (q (w 0xe7a4eec2eb07f1 0xe0c47a49df8146 0x14441c2851891eb 0x244e175891293c3) (w 0x16da4f1c4d1125d 0x13642db49e588a6 0x27a626885b293cf 0x16da4f5c4c509e5)) (q (w 0x27be34b89ed89c2 0x174a4f8c0f70481 0x27a434f49f384ba 0x27de3c585b293eb) (w 0x4624fcc5271251 0x27ee07a8139006a 0x27f605e80b70bd1 0x80a4ffc08d06e1))) (q (q (w 0xfc0ce4a0182fa 0x281609c82451407 0x13da503c25f050d 0x89414a487790ee) (w 0x282e1af85129413 0x402506c4ab11a5 0x2dc1004a0f800a 0x11d42e64a1183a2)) (q (w 0x1dc60e387708b9b 0x21be23a886f09f1 0x175a509c2650b31 0xdbc1dc4a1585a6) (w 0x286616983b8942f 0x1e5a50dc9990d3d 0x136c2db479785d6 0x162c25584f6943b)))))))) (q (q (q (q (q (q (q (w 0x1a3c3c98906943f 0x288607683f4920f 0x139a511c4cd09cd 0x12ac4584a258956) (w 0x2f405b85d69163 0x28a61338596944f 0x20fa515c9f50d2d 0x15d447f4a2d8a6e)) (q (w 0x28c626685b2945f 0x12e44db4a338d2e 0xa144478556946b 0x28de02d813a911f) (w 0x1a8251cc5730b65 0xaf44954a3b9462 0x1a8429b8a32947b 0x28fe25685869467))) (q (q (w 0x290626882eb062d 0xa22521c8ff0d49 0x15d42d94a45829a 0x292629e85b2948f) (w 0x14ac525c4c30b25 0x14dc2ba8a30949b 0x246610d8918949f 0x164a528c01d0771)) (q (w 0xdb42614a538a62 0x1a5415d85291372 0xcf4351843714ab 0x13344fb4a578d42) (w 0x3041d949f78d2e 0xedc40b820494b3 0x16dc06089bf08c2 0x14ec346842d14b2)))) (q (q (q (w 0xae435086951462 0x27dc34d8a570d4a 0x1ed2230c6970d42 0x13cc0d783531346) (w 0x66c251481789ea 0x26e42cc8507125a 0xbc44c689a387f6 0xd7c22389b70942)) (q (w 0x28ac1b6832709ae 0x1e2c351869b0d2a 0x16d43ac49f78d4e 0x1a444b0887d102e) (w 0x91c49682690d1e 0x81c25f89b90b32 0x1d66201865f07f6 0x1a3c3488479102d))) (q (q (w 0x1664123892d04d2 0x197c1fd84d9097e 0x2834287487d8806 0xaec294836b1372) (w 0x240a506c69510fa 0x11e42794a2b8296 0x295a52cc30514af 0x296e26c8437066e)) (q (w 0x17f41b44a5d897e 0x110444d8a5a8bfb 0xaec294836b0a1e 0x13441758a0d14ba) (w 0x128244dc6a30d2a 0x26e44d1850705e2 0x26364c684a09347 0xdac15d89a3088e))))) (q (q (q (q (w 0xdb419384d706be 0x1a8c34a889b0d3e 0x1a6c34b846113ee 0x24b42cc44618d4e) (w 0x2854495489b87f6 0x203422384dd0332 0x27de193836f06da 0x295a50ac9930d41)) (q (w 0x1a544db84a105fe 0x297622384d706da 0x1a7c1b6889b142a 0x11842be85790d1e) (w 0x1a8c353869b0d2e 0xc403d800088c3 0x6175849107f2 0x17d2018c5751465))) (q (q (w 0xafc16083ff0002 0xbac1ce839f07e6 0xaec34f837509a2 0x1a5425584bf0972) (w 0x633d86930d3a 0x13d427981c106b1 0x16cc264807b88f2 0x13f41fd8a530572)) (q (w 0x14dc2ba83650002 0x10da000c6970d4a 0x16cc1fcc3f3062a 0xd9401880010cf7) (w 0x1a9429b86970d32 0x4c16140018aea 0x133418c87570027 0x293c3524031867a)))) (q (q (q (w 0x28ce2ba8a428587 0x294c03dc2b900f5 0x1324268869f0972 0xfec16186a11466) (w 0xfe2521c4fd0d2e 0x2bc32043f98aea 0x1a4421681510766 0xcfc27b86210386)) (q (w 0xd7c21b843b066e 0x134434f84b907f2 0x28c43508a330992 0x1a9c34b80011486) (w 0x62ba86a50a6e 0x11821fcc3650cf5 0xeca000c69b0002 0xaea230c42d015e))) (q (q (w 0x1664521c4110826 0x297e21685b6949f 0x29861f9835f08c1 0x1a6c51784c914bd) (w 0x16ca531c6a5107a 0x253e19e84ab129e 0x111c26e835f1319 0xbac530498d864e)) (q (w 0x253c530c98d0d3e 0x29961e786410d36 0xdac533c8d30a1d 0x1a7c15d82eb0a52) (w 0x1a54255836d097e 0x1a5c53286a114c2 0x29961e786410d36 0x15e434789f70d3d)))))) (q (q (q (q (q (w 0x20f434d8a650afa 0x1a9c53186a30d4a 0x1a8452e869e93ef 0x297634b84cd09a2) (w 0x299634f82eb0061 0x29a61e083cb06da 0x295419384dd1345 0x1a845348a650d46)) (q (w 0x176c2fb86a30782 0xf1c349869d07fe 0xdac1ca49a38796 0x64407343958a52) (w 0xa14103875912c2 0x16641348691048e 0x100c32f83fb097e 0x197c4d183950576))) (q (q (w 0x27dc1fd84330806 0x190453186a314ba 0x1a54000883d079e 0x1a9c34d86970d4a) (w 0xe5649c86a08003 0x1d6634b82c30d41 0x24e62ed85f70061 0xbac49c846f09cd)) (q (w 0x12ac237c36d0d3e 0x133435286930d3a 0x1a8c1cb86a1067a 0x25862be8a309273) (w 0x2d44d1c17912ad 0x1a3c4b0853b0d1a 0xfa41f089391136 0x1d643518a550572)))) (q (q (q (w 0x1a841ca83ff07fa 0xe5635386970d4a 0x1a9c3acc4b913e9 0x24e62ba86a50a6e) (w 0x294a473c38911cd 0x132447382bb14b2 0x1a5427e8939145e 0x299a49cc6a70d4a)) (q (w 0x15e417585290702 0xdb425f869f0576 0x296a4b0c6950956 0x1a8c52e89610776) (w 0xe5435386971272 0x28ba49cc69b0002 0x27de25c869f09a2 0x13f44fb88e714a5))) (q (q (w 0x258434b49f78d4a 0x1a9c3518a5d0d36 0x239c43e82ba92c3 0x24e41fd89f712c2) (w 0x1a5c34a8001072a 0x4a000c6a70d36 0x176c18c83170bee 0x19021cac3cb0862)) (q (w 0x2341b9493990aa 0xb2421683b7075e 0x20f41dd8001056e 0x2154504869092c3) (w 0x1f940d0844e90ab 0x11dc231444f8b0a 0x25824fbc2c909b2 0x4fc21e49618626))))) (q (q (q (q (w 0x258627e896114ab 0x188423b815b0001 0x258419b833f09e6 0x1a8418986a70972) (w 0x134434f84c90586 0x1a941e786411466 0x91c216885492c3 0xfd242ac51d0fca)) (q (w 0x215421e4a5986be 0x1784306844e90ab 0x1344349869d0672 0x296c52a885494b7) (w 0xf2c16189610a3a 0x1904519883d078e 0xa5a1e5c6a5079e 0x197c13488558386))) (q (q (w 0x53c0a286910c42 0x24b0c13f02a2 0xcdc09f84f308ee 0x1a9c25c84370876) (w 0x132416186a10626 0xf2c51984d10d3e 0x17841b183f294ab 0xcec19c844f0c1a)) (q (w 0x10dc28e84d1062a 0x1a94349869d14aa 0xc561e58a330586 0x1ea1b1c1511271) (w 0x1a7c25c8a53056e 0x1a9c51984c909a2 0x1a8418a83fb0802 0x1ee18984fd0586)))) (q (q (q (w 0x253a161c2c908c5 0xeec5304315899a 0x1a941e78641107a 0xeda1e5c07b0d46) (w 0xf2c164844f885a 0x28ec29d868d016a 0x190441e83bb062a 0xc5635086a5079e)) (q (w 0xda22f0c44713ed 0x17841b6436980fe 0xb8416e84f28c1b 0x16cc2f08a5c9273) (w 0x27a434f83150626 0x253e03d86a3107a 0x28ce27b82e509e9 0x255a52ac0af076d))) (q (q (w 0xdac28783b508be 0x1a5425f82bb0a52 0x5e42344957816a 0x255c52dc4770592) (w 0x1a8c25585850d4e 0x5f4235495789b2 0xbc41b785d705a6 0x178425089b7064e)) (q (w 0xbc626c8695088e 0x14ec34689570795 0x190418a894f0a8e 0xeec41e86a5079e) (w 0xda41f943cb80f6 0x4c18b4369918e 0x17fc1b440138632 0x1a742c284af055a))))))) (q (q (q (q (q (q (w 0x802156c2eb0d26 0x27dc1da850d030e 0x255c1e589391466 0x151c34684d9016a) (w 0x20f41dd894f0a76 0xf3c320807b0d46 0x2ca18ac3150d4a 0x13743b140b385a6)) (q (w 0xda618a8992862f 0x1a9a1dac1c309f1 0xdec15d8585097e 0xdd6255869506ea) (w 0xdb415b84471351 0x1a8403d86a30972 0xc5433d835f06d2 0x111c4db437b93ea))) (q (q (w 0x1a5426b8327056a 0x19ec1af86a30626 0xc5403d837b13ea 0xbc21bdc3690d42) (w 0xdd42fe42f18c1a 0x1a741fb83f300fe 0x234c4fb407f8d26 0x10dc19d833900fe)) (q (w 0x14e42d583150956 0x1a34178869f05d6 0xdec3c586a50a76 0x1ec35183690d42) (w 0x10b41b1407f8626 0x10ec27b81c30d22 0x10dc19b833f0c42 0xdec3c584d900fe)))) (q (q (q (w 0x1fe18a83690d42 0x1a9c51887590d41 0x111c25043158802 0x1a7c1bac4dd06d3) (w 0x1a741ca82e905d6 0xf041fe83ff0d26 0xf2e0d787b486f7 0x1a4426c847909ea)) (q (w 0x226c12382690d1e 0xc5451886a10b32 0x1a9c201865f07f6 0xc5603f84330802) (w 0x1a841bd84311449 0xbac1ca437b8d46 0x1a341bd82f10d3e 0xc542d5853b0a96))) (q (q (w 0x1a4c34e883d0782 0x1ec35186a50626 0xbc603f83fd07fe 0xc562ac81e30a45) (w 0x28321bdc36b0a1d 0xbac246844113ee 0x1a9c255860d0d3e 0x14a41bd43958802)) (q (w 0xc5618a855286f7 0x134434f84471469 0x1a5443e84d90b66 0x28c435086a30626) (w 0x1fc20086a700f6 0x2d605a83b687e7 0x1e2c03f85ab0729 0xe5603d86a307e6))))) (q (q (q (q (w 0x26e42948a5b0575 0x1a5443e84d9072a 0x1a8c03f84010d4e 0x14ec346878b00f6) (w 0x4a1cac6a507e6 0x1a742ed85f7067a 0x11fc18b40138d26 0xb2400982eb0d3e)) (q (w 0x12ac23786a305ae 0x1ec35186930d3a 0x16ac03f83fd07fe 0x1a941f985390f16) (w 0x4e1ca86a1067a 0x11a42da8363087d 0x9a4348817908fe 0x1a8419e85990592))) (q (q (w 0xd8e09f843e80f7 0x4c03d84010002 0x1a341ca86a1067a 0xbc41f9853b0f16) (w 0x100420186a70cbe 0x1a94189807f07f6 0x4e26b87a08003 0x182a03dc0c31431)) (q (w 0xb241d7407f8ba6 0xe5628e884e85e3 0x1192000c0010d35 0x10fa170c46b05c2) (w 0x99412143f3867a 0x11be10382848863 0x11fe34d85791435 0x2246c5a30739)))) (q (q (q (w 0x24fc493447f88fe 0xb840e9817b0bae 0x16d434a84470a32 0x111c51e44af864e) (w 0x16d4257835f091a 0x1a3c41e869908fe 0x1a7c2ba86a30afa 0x6000869b0af2)) (q (w 0x111c1b48301136d 0x123616983b686d3 0x4a257c1d90489 0x90a291c2e305ce) (w 0x22a3c19901f6 0x802000c47f085a 0x3ac3e6447f811e 0x178625584fa8a97))) (q (q (w 0x27622a7c54f0b11 0x275c12045f78126 0x17fe26384a08bfb 0xad426c847713d5) (w 0x183623b80128c17 0x27233dc1cf03fd 0x1a7607380e90102 0x184a3acc2eb0631)) (q (w 0x103c21e46138ba6 0x1e2e07582308ec7 0x21ba3d0c1c30531 0x2fc24647cd92d2) (w 0x21be19e843c909f 0x81243ec21d0525 0x2f40be88c783b6 0x173626c85cc91a7)))))) (q (q (q (q (q (w 0x249e16483d7076d 0x271a49cc3bb0ac9 0x253e09e83b700a2 0x12824abc3810ee9) (w 0xf4c15d49b78976 0x11ec23149c787ae 0xb0e23d82c293af 0x10da4ecc0c30919)) (q (w 0x265a206c40d077a 0xaea506c46305be 0xa6250cc3df07ba 0xc143ad4a1b8452) (w 0x61c2b3475b8712 0x8a42b34a2589ea 0x159c0c08466946b 0x23c0ec4a3d8592))) (q (q (w 0x163c52dc23f0486 0x8ac2b34a5d892e 0x1a84531c47514c3 0x190400085b3099a) (w 0x1a9c20083f90786 0x1a8c34d85750a7a 0x299e0e6820494cb 0x2664532842d0d31)) (q (w 0x12e423a8a2494cb 0x14f451d8a2589ba 0x1a8c34d85750002 0x8842b34a6594ca) (w 0x2662535c47d14d3 0x299434c8a6d885a 0x1a8c2ba89e894cb 0x2352537c69b0d3e)))) (q (q (q (w 0x235623a86a1067a 0x2532ca6514dd 0x29ac3464a6f88fa 0x43518a650a7e) (w 0x18841a983b494cb 0x19a40a8814f0d22 0x13644e383db0c82 0xfe4350869908ea)) (q (w 0x15d400086951462 0x100453283bb0d46 0x11d450a4a718d36 0x1a6c50ac4010776) (w 0x240a539ca650002 0x1a440a88a758776 0xf6c32084d9076a 0xcf419f86a10c42))) (q (q (w 0x29cc53bc437066e 0x1004538853d0d32 0x29941dd86a30d36 0x5444ac4a718002) (w 0x80a539c2690d22 0x157c0bc84670756 0x100c32f8a730b2e 0xf6c32083bb07f6)) (q (w 0x14fc34683bb086e 0x1ffa539c53d0d32 0xcdc19e86a109b2 0x29bc4cc844914e6) (w 0x271c53886a70d36 0x2994351853d0d32 0x1a6421686950002 0x28ea3ffc6a30a7a))))) (q (q (q (q (w 0x1a6c2ba8a6f88ea 0x27d2539c0010d46 0x1a8c34d85751332 0x29ee01088ee94f3) (w 0xaec34788170d21 0x239c44d824704d2 0x1a5429184b90b32 0x28ec201865f07f6)) (q (w 0x15d4216869907f2 0x29941dd86a30d36 0x16d45398a710d4e 0xea423143f994f2) (w 0xfe42248a0d102f 0x1ffc5398a790b6a 0xfe653283130d2a 0x10043ffc36d1319))) (q (q (w 0x226e34d82e70b46 0xb7c50683a5064d 0x1a5418b844709ba 0xe964d08510864f) (w 0xc4c1fc889b064d 0x111c26e899a9137 0x1a9c44d83f90002 0xdb44dc87fe9137)) (q (w 0xc4c19385a305ce 0xda447447ff8a4a 0x1a5426e847b06da 0xc4c3ff856106db) (w 0xfe444d869b0a4a 0x12b44e647ff8002 0x2854000489b867a 0xed44ba8690931b)))) (q (q (q (w 0xcfc350862109b2 0xed621b8337067a 0x24d0c1511205 0x263420083bb14ee) (w 0x273620089929373 0x190250ac24f0f99 0x874111869112ea 0x28ee20080010ac6)) (q (w 0xf8c305c2e30c15 0x157c2848201015a 0x15043468a3b0a4e 0x273435084d9141a) (w 0x41fc898d0776 0x1ffc35389b90d32 0x1a424c6c6950626 0x197c123826912ca))) (q (q (w 0x81c1fd84030b2e 0x190423e8563076a 0x429283bb07b6 0x8842b149b987f2) (w 0x150434689cd88fa 0x263429289b90d32 0x24c6c00107f2 0x11b434f85ab11aa)) (q (w 0x26e6115864091ab 0x1a9c2008001076a 0xf341e482ac876b 0x26e420083f909fa) (w 0x159c1cb85a3076a 0x1a9c46a85610a36 0x288a156c0010d3e 0x11d4350833d095a))))))))) (q (q (q (q (q (q (q (q (w 0x8744c843b588da 0x100400085670446 0x1a642a0868d076a 0x1a7c00086a7055a) (w 0xed629288fa855b 0x2634156800107f2 0x2c450042ad8ffe 0x1ffe0e782408163)) (q (w 0x2156c2ad0d35 0x2356156856f14de 0x27d41fc8313064d 0x1a6c156856f11aa) (w 0xc4c1b648d58d4e 0x263615685b286db 0x4189836d064d 0x24ba193c3f911aa))) (q (q (w 0xc9c34f84d1055a 0x15bc4c642ad8d36 0x1a7c223899a864f 0xfe419384c909a2) (w 0xc9e35382ad0002 0x1a6a1b6c2bd062d 0xab41da4327864e 0x6000832707f2)) (q (w 0xab622384dd0585 0x4e2161c1590cbd 0xaea193c05f02ae 0xd941ce43f98976) (w 0x26360a7864091ab 0x1dce1678773076d 0x277a4c8c00113dd 0x293415d49b98786)))) (q (q (q (w 0xd240a4843c93bf 0x12a401f833093df 0x26da4fac4df05e6 0x1f924dbc4df05de) (w 0xadc20b4a238a3a 0x6e60dc85d29477 0x5b2526c265047d 0x87414a416d83ba)) (q (w 0x17bc308852083bb 0x1486309852094cb 0x184e0f3837d14c9 0xeca532c2f30661) (w 0x1612537c36f0176 0x139a309c58b0c26 0xd32538c5850a9a 0x287434b434d85de))) (q (q (w 0x220e1a5888294e7 0xaea53bc36f0765 0x148e25c852311ce 0xf82473c18709f1) (w 0x4e253cc2b50572 0x56414b4a7d808a 0x2a0623c890e94ff 0x2822541c1d30489)) (q (w 0x524348865f04d2 0x2584320813f02a6 0x2a162da899a92c3 0x1412543c47b0ac1) (w 0x10bc4c84a89838e 0x11a2000c0010d2e 0xdca4c8c17d05a2 0x2344e14a8b8702))))) (q (q (q (q (w 0x2a36166842b076e 0x2472547c42b13d9 0x140a548c0910112 0x11f45304a938a36) (w 0x138416389d6952b 0x17bc3088314858f 0x184621585b6862b 0x18824ebc2b90985)) (q (w 0xd941cf4a97923e 0x29563b28a549533 0x4da54dc0f30269 0x14744404a9d816e) (w 0x235629e88d49103 0x13e254fc3c50d49 0x2a8e2418aa1837e 0x170c35285cb0d22))) (q (q (w 0x158a552c5c70d42 0xaec1138aa78716 0xb8c241890f097e 0x1a942e586910d2a) (w 0x1a9c2e386a10b86 0xa4a554caa50b7a 0x89c2b48aab8b1e 0x2aa4241890f09e2)) (q (w 0x1a942e58691154a 0x1a9c2e386a10b86 0x2aac2b144f18b7a 0x1582552c1bf044e) (w 0xfda554c5930eb6 0x1a3c0768aab8806 0x166413482650cbe 0x1a442cd86950eb6)))) (q (q (q (w 0x2ab62de86a70b96 0x2ab4557c2270acd 0x120c0df8aa509f6 0x13c426b869f05d6) (w 0x1a4435286a10d4e 0x172c2e185c70b7a 0x1e22278c6970d36 0x13c40004aa581da)) (q (w 0x1a4426d8aa289e3 0x1a842e186a50b96 0x100c21c4aad8b8e 0x165c134865f1563) (w 0x188415d89610a56 0xd441a5834f0eb6 0x1a541dd8aad066e 0x1a942e586910d36))) (q (q (w 0x1a842de86a70b86 0x2840f849618b8e 0x120c1138568955b 0xd2c1a782bb0a56) (w 0x1a9c26d89611546 0x16f434886a50d42 0x1a542e585c30b8e 0x197a000c4f10002)) (q (w 0x4fc0ac834b92a2 0xe2c29944f18532 0xd8a551c56312c3 0x2dc0ed43638b42) (w 0xe82559c1ff0406 0x1e04310436d86da 0x2ade0ac8294956b 0x265621789950d35)))))) (q (q (q (q (q (w 0x4fc54bc165152d 0x4fc00085a10696 0x2b409d4ab9852a 0x2b44c6891e9577) (w 0x1a341018621131b 0x1a3c13c817f037a 0x1a8255ec00104c6 0x247a55cc3bb1572)) (q (w 0xeec0de86210292 0x2b06433869e957f 0xeec55e8abf0cbd 0x42d08ab909e2) (w 0xa5a278c3bb0d42 0x8643464ab9830e 0x2af6131868f04f2 0x4ea55fc5a11445))) (q (q (w 0x26645604ac380be 0x91c55e865f081e 0x42d485a11572 0x4fc1dd8a969583) (w 0x2b0409f834b1582 0xd2e1dd80010b42 0xd2c1dd85a11329 0x1a9c27880010d42)) (q (w 0xd240de86208697 0x414c85a1086e 0x18841a4843c89e3 0x2a5e4688298932b) (w 0x2bc560c18901cd 0x1a9441e83cf0c82 0xa644d384f1152e 0x168421d44f18d42)))) (q (q (q (w 0x2b1e1e18698958b 0x42d0815f1329 0x13c43508995827e 0x1a9c4d386a70696) (w 0x514112864089e3 0x2ae455e865f0876 0x269e4d380010b42 0xec407083870139)) (q (w 0x3fc2eb801d002a 0x1ebc3f6813b01ee 0x9e4347842d015e 0xf04320821b0d1a) (w 0x89c352883d079e 0xb0a1d8c001134e 0x13c41d88995081e 0xb0e1a586a70d42))) (q (q (w 0x3a1a5c4471255 0xeda1d8c01f011a 0x99c33044f1859e 0x1ebe20084030d82) (w 0x1ac24cac5790d71 0x240a4d3c6b909a2 0x3cc3ea4abd8806 0x2b2e0ca81a89593)) (q (w 0x240a566c3c3087d 0x4fc48f4acf881e 0x2b4e10a86be95a3 0x1e6a56ac33d0f35) (w 0xf3c3214ad7836a 0x2bc3214ad98d7e 0x2b76201843c95b7 0x1afc3ee83cf15b5))))) (q (q (q (q (w 0x2b7e22384a895b7 0x1ad2570c145087d 0x132c45f4ae38802 0x2b2607a8ac8917f) (w 0x2b961e18421087d 0x1aca573c1990489 0x29405c86430786 0x2bae2b886a895d3)) (q (w 0xa1a433c56d10cd 0x78c2c44aed836a 0x28aa0f1c259050a 0x8441424aef8806) (w 0xd4c40f4af18492 0x2bce0d88170903f 0x247257ac91b0d61 0x100c4e74af786de))) (q (q (w 0x2bee217880895f3 0x2bf61c583810a1d 0x2bf257fc2670485 0xe041b84b01888e) (w 0x2c16217895e9607 0x2c1e35884d50d19 0xe044ff4afb95f6 0x3fc07e87d493ff)) (q (w 0x128c18182f49613 0xadc1f34b0b8952 0x89414c43e587ca 0x16ca586c1bd07cf) (w 0x2c3e2e384cf04f6 0x16ca588c1d30481 0x62403a4b138b96 0x64403c4b1580e2)))) (q (q (q (w 0x108c2e38436962f 0x15342c24b19867a 0x171c5388b188a9b 0x12b419e84c90d7e) (w 0x4ec00e83b68b0b 0x2c6626e86b894e3 0x57c14c45858b0a 0x57c56886229637)) (q (w 0x2bd2568c2770d56 0x188c56886bb09b6 0x9dc355813f02be 0x2bd607f819c95a3) (w 0x16b42ab4b1d847e 0x1aec4338b18963f 0x23c11f4b1989b2 0x17c3584b218486))) (q (q (w 0x2c8e1a4833d0c46 0x1ae254cc53d1531 0xbac1fb4b259332 0x123e0cb848e964f) (w 0x124a594c1730355 0x6ec2764b2b8882 0x22ee27088ba965b 0xec61d783b1076d)) (q (w 0x3a43ac87508d5 0x124a597c08b0032 0x2a241024b31832e 0x2cd617f83589667) (w 0xeda59bc20b0509 0x22c0074b399516 0x2cf60ea85189677 0x255e1998957076d))))))) (q (q (q (q (q (q (w 0x7d259fc1bb13b5 0x5443284b4182e6 0xca619483b89687 0xeda5a2c14711ed) (w 0xb3e16784450702 0x225a420c4e11081 0x66c2544b478682 0x2d2e05c81369693)) (q (w 0x235a5a6c2e708d1 0x11aa5a7c64f0172 0x1f641444b51859a 0x2d5616482ba96a7) (w 0xee25abc2cd1255 0xc2c20b4b599672 0x2d762cb859516b7 0x1ed25afc5110472))) (q (q (w 0x6d44e44b61836a 0xcd44ab891c96c7 0x14c0d54957859a 0x21fe45d887e96cb) (w 0x165245dc197045d 0x90c12084970896 0x6c00e846a8897 0x2ca6594846696cf)) (q (w 0x1eca5b4c1b50351 0x3125b5c0bd016e 0x19b25b6c0030012 0x5cc0d348f791ee) (w 0x7fc05e8b3a96df 0x2ac3df4b718406 0x18c4204b73814a 0x2dde0d9828696eb)))) (q (q (q (w 0x4e21fcc83907f1 0x12042794b7981ea 0x7525bec4db16f7 0x165418084a7046e) (w 0x24425bfc4bd0b26 0x24c5bf82a9138e 0x2bf429285110a1e 0x12a25bfc52511f6)) (q (w 0x2cb25c0c4a30606 0x2cb626685c90682 0x1c3a5c1c3a31221 0xcf43164b858cd2) (w 0x2e2643f8000970f 0xfca5c5c6690dc1 0x15044dc43f38b8e 0x2e3613e82c29373))) (q (q (w 0x266224cc4cd0931 0x2bf657e850f1706 0x1c6a5c1c1870ac5 0x23ea5c7c6b50a82) (w 0x131c2514afd95fa 0x9e435a4b819702 0x9f44da4b918d9a 0x2e4e13d868c936b)) (q (w 0x2e562d885a10879 0x273a5cbc4030d69 0x9e45c94b9986ca 0x221e21788869727) (w 0xdca5cdc0ff0485 0xd0445f4b9d8706 0x97c2058866973f 0x16541c785309743))))) (q (q (q (q (w 0x16845cf4ba38b32 0x14444f08534973f 0x1e0e3c186c2974b 0x2e9e05280fd0279) (w 0x8125d4c2eb0dc1 0xd9427f4bab811e 0x10b41e086de975b 0x2ec619f843c975f)) (q (w 0x2ece07e80ff0f85 0x1a445d9827b0d85 0x1d625dac76702fa 0x1d662d885af067e) (w 0x2afa5dbc2e105a9 0x87c3b34bb98816 0x111c2354bbb844a 0x2efe2238464977b))) (q (q (w 0xc725e0c15b146d 0x16a45cc4bc385d6 0x144c1c18370978b 0x14c25e3c42d0b2e) (w 0x2c7412048a5914a 0x2f26201869a963b 0x14ba5e5c7590c45 0xd24389452f914a)) (q (w 0x100c33c48a5867e 0x100c5e24bcd8802 0x247c5c3843e978b 0x19025c3c5b10b42) (w 0x2be25e7c65f028a 0x19943708bd18b52 0x1a6c5e8865e97a7 0x19dc1e7863c97a3)))) (q (q (q (w 0x1cc41e7865097ab 0x1e0e3c9878297af 0x168448d47938432 0x2f661e7891b8b62) (w 0x119a5edc4d91071 0xb4c102850d031e 0x1b0c13c86aa97bb 0x2f2c35847878f0e)) (q (w 0x100c1fa4bcb8d72 0x2f861e7878097bf 0x2e4a5f1c4b909e9 0x3cc5a54be58f26) (w 0x1e4c5f287e297cf 0x10b407e8b4a8f27 0x230c0118b388fc7 0x22f645e83b29697))) (q (q (w 0x1cc25cac33f1729 0x2f2c35a4bd997b2 0x2f9606088309797 0x16a434d892d139d) (w 0x1b8457c866497d3 0x230c1af8be904ee 0x3fc07e80f71062 0x7dc122823f01d6)) (q (w 0x3043c9842d0b52 0x8843b34af98ece 0x1a8c4968abe97d3 0x91c35286a70d36) (w 0x1ba42008a22925b 0x9dc37087a70dce 0x16840b48267125a 0x2fa4123822d1776)))))) (q (q (q (q (q (w 0xedc00e883100ae 0x299c47083730702 0x1e4c11c813d026e 0x1d9c060842d040a) (w 0x15c02d8830925b 0xa2a55fc0c1085a 0x1fea145c5a1116a 0xa2c37086e31786)) (q (w 0xaf42db89e709ba 0x14455f892d0772 0x8e409b813d027e 0x81c2d885af048e) (w 0x8143c98a67085a 0x1ea145c7670182 0x3fc418801d1672 0x1b8449d866480f7))) (q (q (w 0x16c42d0893c925b 0x24ec13b892c9277 0x16c42d083b30776 0x1a6c5ef865e925b) (w 0x24b41af8bd304ee 0x178c09f80eb01ee 0x10b42d885a90276 0x24b63b380c10f26)) (q (w 0xd409b811f02d1 0xedc00e883101fe 0x10b41c083870706 0xe1e1b98abf0182) (w 0xee400e8b9b1061 0x299c145892d070e 0x2eec3c98af911c2 0xa2e3b380c1085a)))) (q (q (q (w 0xe1e01f801d1061 0x8f441888c30409 0xee41c385e301fe 0x192496c42d0182) (w 0x22f409e891d02ae 0x2407e87e3039a 0x304216892d000a 0x3040c08a66917b)) (q (w 0x11a2496c7930ece 0x23841b9493b89ba 0x20c41db801b0702 0x10b409e803f070e) (w 0x1d9c14588bd0182 0xe1e4968bbb0f26 0x8f4418817d0409 0xa2c496838701fe))) (q (q (w 0x1e4c21687670182 0xe1e0298bca8517 0x1ac245ec01d0279 0xe1e13e8623070e) (w 0x22f2496cb3b1381 0xa2a45ec42d017e 0x2f64318493d844e 0x1ad257cc70f0ca2)) (q (w 0x29ca5e1c69b04fa 0x188434f82c30eb2 0x2b6c56847598b62 0x9f43ea4a7384fa) (w 0x16845394adb8bae 0x2f244a44a738b62 0x29cc320865f0d4a 0x90c01f85b7027a))))) (q (q (q (q (w 0x168410c8adb01fe 0x1e4c2168bbb0b62 0xa340ac813f127a 0x24c48e4a738516) (w 0x103c4a44bc98482 0x198435f86c11293 0x16c42d0827d0c86 0x1925e5c13f1776)) (q (w 0x3f405c813d1792 0x1e4c2168a730012 0x29ce145828d02be 0x197c35389490d49) (w 0x2eec2d885a10c82 0xa2c0ac813f127a 0x2f260be88e09293 0x2f34337840f0e65))) (q (q (w 0x2f4c4e78af897a7 0xe041db88bd01d6 0x4fc5dd85a906e6 0x2fc5e4800502be) (w 0x24f40ac89491796 0x1e4c1458a73085a 0x22ac38a48bd86be 0x273e5e9843a9157)) (q (w 0x168445e89730776 0x29cc0ac813f0b62 0x155a45ec42d0516 0xdca57cc5ad0b42) (w 0x2f2445e8445059e 0x1e4c21689491796 0x141458159127a 0x2b42167ca73017e)))) (q (q (q (w 0x16c42d0827d15b2 0x90c225819c888b 0x112e1af8bd101d6 0x25cc1858389082d) (w 0x146c22585950b2e 0x190435283cf15f2 0x81c2db8219088a 0x56449e842d1776)) (q (w 0x29cc001828b051a 0x2b6a167c793059e 0x90a222c42d17ca 0x112e07f8139007e) (w 0xa2c45ec2651571 0xa2a4a4c793059e 0x2c624b9c2cf11ba 0x9f433086c10816))) (q (q (w 0x8145e184d90586 0x91c2d885a10b6e 0x1a945dc86a2840b 0x812539c65f0d4e) (w 0x6c07b89730472 0x10b405f813b026e 0x25243c982cf0516 0xb0c26b8758840b)) (q (w 0x1d665e185b70b62 0xe1c2c284d70d75 0x2f0c330840b0b52 0x9f43f0827d0d82) (w 0x15c03080510eb2 0x16dc09c844b04c6 0x111407f81370182 0x24f4145842d0fc6)))))))) (q (q (q (q (q (q (q (w 0x1e4c16782051292 0x16b42d08880840b 0x2f3c21d428b878a 0x1aec13e86a0859f) (w 0x1acc13e8698870f 0x4e45978240888b 0x1d6655c87668b0b 0x247a3c9c5250b29)) (q (w 0x6723f0c5b10786 0x2eec5b682431332 0x8143ac812b0246 0x22062d88ac48eb3) (w 0x9f432083c3027e 0x24f610284451776 0x24f44a4c4031785 0x1d9c0ac827d0cbe))) (q (q (w 0x19844a4843a927b 0xf0c2d0813f02b2 0x16c43b3893d0c86 0x24f65dd8205088a) (w 0xa5c13189870cc1 0x1d9c2d885a1030e 0x11145dd86430786 0x61c14b87af040a)) (q (w 0xb3a3d7c6b50ece 0x19042d885a10786 0x3dc10284451776 0x197c20187af04fa) (w 0x1ebc13e80f71786 0x126c48782c2859f 0x146c5028517093e 0x63c5398b1f1506)))) (q (q (q (w 0x2cec352808d078a 0x89c1318265018a 0x2db43ac8019048e 0x16c42d081370272) (w 0x81422282070ece 0x1ebc13e86410d2a 0x1a8a062c2cf1776 0x13e418384c506da)) (q (w 0x63c0c3890f0516 0x1a9c16182270d4a 0xf0c05185b10b5a 0x22f45dd827d0c82) (w 0x11143b380c50b6a 0x9f434d87af040a 0x112c2c240c58f5e 0x194098895e8517))) (q (q (w 0x281414c8767037a 0x2cec09880c50ece 0x192167cadb001a 0x4dc2178299037a) (w 0xb3e0628767059e 0x188c5748145123d 0xb0c13e86610c86 0x9940df81bd070e)) (q (w 0xa6414a80a504c6 0x3143b385b10266 0x203a167cadb059e 0x19843118b230292) (w 0x6fc1c382c304fa 0x11141318265179a 0x16c2168299052a 0x16c42d08133026e))))) (q (q (q (q (w 0xdb65e180c50ece 0x16d414c818b08d1 0x8400c801f0272 0xdb6062876706da) (w 0x188c0a48349101d 0x11145e6827d0cc2 0x16c42d0842d0586 0x1d9c13282630897)) (q (w 0x2e7c5924517870e 0xe1c31186b10b0b 0x6f428b813900c2 0x6bc13287e9037e) (w 0x2f0c3b380c50532 0x6fc5c6836d059e 0x99406285b10532 0x3143b382950ece))) (q (q (w 0xe1c2258766859f 0xa640d7858486db 0x1ac41c386230ece 0x1fa42d88887171a) (w 0x9f4311444b8ece 0x16c416145178c42 0x1f8422245858ece 0x3fc07e8adb017e)) (q (w 0x112c28b8387059e 0x3f456d81bd06da 0xa6407b81bf01fe 0x2f0c3b38265018a) (w 0x198428b8141059e 0x6fc0de858504fa 0x1d9c13280c50532 0x9f432182cf01ee)))) (q (q (q (w 0xdb422580ab0b0a 0x31414c81bf037a 0x3fc07e8adb01ee 0xb3c3b382651786) (w 0x2ac014885e8283 0x3140a08294859f 0xc2c26140c58ece 0xdb60c480de8283)) (q (w 0x112e07e80a50265 0x22022c2c34912fd 0x146c505469587f6 0x1ad413a86e08eb3) (w 0x1bac13a86c08f5f 0x188c13a86268fc3 0x220611382988fd3 0x22f62ca81410b2d))) (q (q (w 0xe3c5218305082d 0x252626784ec921f 0xd6e1ad82b506b9 0x3821aec2b906b1) (w 0x9941494973805a 0x261e2e5828892ff 0x2282505c9e10575 0x243c2cc48a189b2)) (q (w 0x136427a490f8b2a 0x109c5174a7388ea 0x28862be8a209507 0x25fa55cc87f1341) (w 0x172c4b24ac5844e 0x2b4625c859492cb 0x158a56cc5cb1391 0xd5415d4adb844e)))))) (q (q (q (q (q (w 0xb9c16f831695d3 0x2c7e26785b29633 0xcb619685b5065d 0x28fa197c4db09f1) (w 0x170c3a84a3f8b76 0x8740ff4b2f8b7a 0x2b660a88ad8971b 0x2e7e35f83c50c85)) (q (w 0x196a5dcc21d0acd 0x193a5e4c3c10786 0x86414c4bcb879e 0x2dc5d58a9c97a3) (w 0x142c04981da9757 0x2f245e5872497b3 0x2f7e2018a209793 0x1d125f4c1270b6d))) (q (q (w 0xf0c3864beb85d6 0x2f641004bed8c9a 0x20c43d94bd98766 0x2fc61e1865497df) (w 0x2f625f9c3c30cb1 0x241c4e580c1085a 0xf3c1e186a50d32 0xeec5c987830c82)) (q (w 0xa62483c27b045a 0x57405680e70312 0x2eec1dd87830d1a 0x241c13c827b045a) (w 0x158c1c583f884f3 0x2fba1fcc567108a 0x3042f180ff01fa 0x2f662418844920f)))) (q (q (q (w 0x2f225fac1bb09d5 0x1b7a5fbc3bb0ace 0x6a25fcc6b304ea 0x10042fd82ed0066) (w 0xa7c20684370fce 0x2524275844d0966 0xc6418d82bf0b8e 0x1ec2019c33d0846)) (q (w 0xa52176c6b3085a 0x1ac2206c22904c6 0x2aaa259c6bb067a 0x171c4a445fb8afa) (w 0x2aae3c785b28fcf 0x1e425fdc4d30b65 0x52c143479189a6 0x1f525ffc24d17fb))) (q (q (w 0xf8a600c0a50156 0x1122601c2b50572 0xe9c4ff44498556 0x2e760488b9c93ff) (w 0x2daa4a9c4d912a5 0x10b42f14b6b8182 0xcd621583348bc7 0x2dd2602c1671619)) (q (w 0xf045e54b75885e 0x2a0626c8a809797 0x3002206c1630819 0x10ac4e14c01815a) (w 0x276e2df89da9387 0x22fa193c42f064d 0xd3c5be48bf8b76 0x288e2dc8a2296fb))))) (q (q (q (q (w 0x2a62433c5bb10cd 0x2ac5e04c07884a 0x2f8e26b8be29783 0x25c25a8c4e116a1) (w 0x10ac3b949718ade 0xb0e43f82c28ee7 0x21ba578c27315e1 0x15ec247486f8b8e)) (q (w 0x23ce00388f2891f 0x259a3cfc4210f3d 0x16e451649678b7a 0x234e00288d2945b) (w 0x2cfa52ac42d14a9 0x10ac4ab4b3f8b92 0x2d8e13a8b6292af 0x2b3a5abc4e116ad))) (q (q (w 0x15044bd4acf8296 0x23fe2dc88fe92f7 0xc2518c5c71461 0x16fc2c440318846) (w 0x302e20f843c9813 0x78a606c5790925 0x9dc0d441e38b7e 0x2e862e48ba0981f)) (q (w 0xe72541c4d11505 0x170c21f439d8852 0x2b6613a8ad88853 0x21da608c2770ef1) (w 0x17141b34c138b8a 0x253e216894e86cf 0xca43ac53b10e9 0x9cc50a4033899e)))) (q (q (q (w 0x1f3626c87cc942b 0xbd260ac41f0875 0x305e25084a3008e 0x2352210c4211371) (w 0x108c4374425884a 0x123e269848e90df 0x2bba46ac4d11135 0x108c1f949b9883e)) (q (w 0x255e270895687e7 0xb3a577c5c916c5 0x10b448342cf800a 0x236e0af88da920f) (w 0x242a47fc56b11fd 0x108c5184b6389a2 0x278e21389e28847 0x1d8a1b4c4dd06d1))) (q (q (w 0x5444e247638b7a 0x28c626e834a938b 0x2852608c5c91821 0x172c3e64a158b96) (w 0x294600c8a508f9b 0x288a604c25f1811 0x257416a4c198816 0x283a4aec317088e)) (q (w 0x2f445c94c1b8006 0x307e2178a1c983b 0x57c310833f0d2e 0x18ea60ec27b183a) (w 0x19aa610c719067e 0x1e0a611c61f067e 0x1e0a60ec22d183a 0x4ac14c4c25845a))))))) (q (q (q (q (q (q (w 0x9e42d88362984f 0x2f3c21f4363983a 0x16c42d082991776 0x9ec6128c1d04f2) (w 0x5645e8436386c6 0xd8e6128b9306c6 0x2a7260ec0190405 0x24428c4c2981e6)) (q (w 0x2e1c45286349857 0x2e1e2d885a1087e 0x256255acab50c81 0x5143324c2d867a) (w 0x30c605b800e985f 0x30ce05b847f1539 0x244261ac4030c61 0x2b409b4c3791ea))) (q (q (w 0x5740af8ab49873 0x2e4c13c85b117a2 0x9ec1b186a1184a 0x11e023819a86c7) (w 0xdd2251c4a30942 0x251a023c80d008e 0x1fc239494782b2 0x5fc4c6820280ff)) (q (w 0x1a4413c85b10432 0x18845c9836304e6 0xe4c04d427984f6 0xd8c0de827888e7) (w 0x9e613d82730d22 0x16524c6c1af117d 0x5fc5594ab5914e 0x3096201880e9727)))) (q (q (q (w 0xd8c13c81bf0d41 0x9ce13d82730d22 0x165a13cc4750ac5 0x2edc235426b84d6) (w 0xd8e05b847e84f7 0x1ecc5b5842d1001 0xaf41d0447f800e 0x1c8c28e8726976f)) (q (w 0x30f610282009877 0x165a57cc3cf15f1 0xe141d94c3f914e 0x310e17584909883) (w 0x902622c30f009d 0x12e45094c478112 0x22760df889c9893 0x19ea625c1cf1749))) (q (q (w 0xd0445f4c4d82f2 0x17562ea85e6989f 0xaac15382b10bfd 0x3146207886e8bcf) (w 0x27be2d885a113dd 0x10f2629c25f10cd 0x13742524c558296 0x3166123886698af)) (q (w 0x73c33d801f0401 0x31765e4843a98b7 0x23120dcc1b90be9 0xecc1dc880105be) (w 0x317e1e28c06918b 0x22f45d189d70a61 0x307600d8c1c93af 0x318617282e30acd))))) (q (q (q (q (w 0x912631c1cf0a65 0xf145164c658112 0x319e05d8200945b 0x9ea634c1790405) (w 0x1d642c44c6b82f2 0x2a8c5dc475987ea 0x31b61e0843a9547 0x159a637c56f0b11)) (q (w 0x89c23e856312c2 0x9cc062864498e3 0xe5c05f8b4e98e7 0x17de2fb8512969f) (w 0x13d427c84bf06b1 0x31de139823298eb 0x31e62b1858f09e9 0x31ee00082730d1d))) (q (q (w 0x1e4263ec0c107c5 0x163c540479184e6 0x25f64be84830ac6 0x124263fc5250ac5) (w 0x32062bd819709a6 0x21fc3318ab10d99 0x320e2bd82329563 0x3216139827d0d51)) (q (w 0x25f2421c5771085 0x9942ca4c87844e 0x322e1e18c069913 0x32362bb85730d9d) (w 0x323e0e4853f03e1 0x185a648c5c30b65 0x1872649c6030292 0x223264ac149028a)))) (q (q (q (w 0x21fc21b488d84e6 0x32661e785c3192f 0x2ac264dc0530631 0x18940a486c9067e) (w 0x21fc2d94ab18cc6 0x327e26c8464993b 0xa5a650c351065d 0x9cc1184ca382be)) (q (w 0x14d61c58534994b 0x2332653c47d155d 0x220c00948cd86ca 0x1504391452d8a5a) (w 0x146c49c4ca98a7e 0x32ae2c4843b1273 0x32b645b87530dc9 0x32be26a84d30e21))) (q (q (w 0x32c62e485c50e91 0xaac15482b31351 0x32d60e785129967 0xfda24fc49f0339) (w 0x84c1414cb78afa 0x84e2d6859d0492 0x18bc0a985cb1145 0x54c1434cb986a2)) (q (w 0x96612c89f29977 0x4e44f9c0f50f65 0xa2e1458136997b 0x100438d4cbf81ee) (w 0x6a4008816a9983 0x9242e94011834e 0x5ae0da82870496 0xc9a2a6c54d086d)))))) (q (q (q (q (q (w 0xb8415d4cc381ee 0x331e07985de998b 0x462e885dd0021 0x1c8a2e8c4471951) (w 0x17763928537088e 0x1eca664c05d1081 0x71c5054ccb9782 0x153e2a7843a999b)) (q (w 0xa1246fc0f511bd 0x1524142454f8a9e 0x15242d185888a93 0x3dc0ac828a8a93) (w 0x9cc1424ccf84c6 0x334e13985b299a3 0x335625d82ef0949 0x111c255886b15f9))) (q (q (w 0x9cc64e486b901a 0xa1266cc57119af 0x28342b34cdb8b7e 0x3cc0994cdd903a) (w 0x27841b84cdf814a 0x3ac65249e18a32 0x33662dd8cd899c3 0x32922c2c5bb0b09)) (q (w 0x23ac3ac4ce391d6 0x103c2de85710e36 0xaea3acc66d04aa 0xd4c1aa8a1913f2) (w 0x15c44d84917922e 0xf2e2e583ca9363 0x228a672c47917c5 0x15f438d4ce784e6)))) (q (q (q (w 0x33ae2e5828699d3 0x1bcc3c789170b6d 0x33be1c1841699db 0x2ffa678c2730ed1) (w 0x28642b34cf38b96 0x33d611584bf0906 0x210a67bc87f19e1 0x724671484384e6)) (q (w 0x14942cb4ce38aee 0x33ee56e871a99f3 0x19b21f3c15d07cd 0x6d44ed4cfb99f6) (w 0x1c846608a1499fb 0x11ba67fc4c9099e 0x13641fc4d0184e6 0x1bcc390881d14e6))) (q (q (w 0x3416220848e9a07 0x27ca640c2eb1901 0x18bc1938bc101e6 0x5440a9866d0c9e) (w 0x93c66d49f38296 0x336e36582730e4e 0xbcc3d980a51535 0xd44664805f0662)) (q (w 0x54c336864f0c5e 0x336c09f814b02a2 0x1c8438f870d085e 0x132426784d309aa) (w 0x1e3c3ec85b30d32 0x1b7c2df857104e6 0x2a6e43f87270d96 0x1c3421789f319fd))))) (q (q (q (q (w 0x27ca66dc69909aa 0x6d439049f3885e 0x9cc4d8872699ff 0x12ec1a989529a0f) (w 0x1c8440e85671432 0x15c42c44d098de6 0x146c660824f0b7e 0x341c65485d115fa)) (q (w 0x342e359872719b6 0x9cc30c81ed034d 0x207426c8844834f 0x69c0d781b50e42) (w 0x341c685871f032e 0x1b2c43f8a9b19b6 0x1b7c39386990d66 0x2a6e13981ee83db))) (q (q (w 0x8ba446c88d0e45 0x341e0e48cdb84e6 0x1c7a685c57118ed 0x307c3864d0d917e) (w 0x343e26784d50e42 0x740ac80210265 0x11ac21788eb05aa 0x1374223899905c2)) (q (w 0x343c2d94d1181d6 0x1b2c2b8869904e6 0x1e3c39385bd10fe 0x34560df88809a27) (w 0x1c6c20088670e42 0x23ae0ac88ea9a2f 0x3446688817f1101 0x345e4758d170e3d)))) (q (q (q (w 0x34460f68d110d95 0x346612382270529 0x1b2c4758d111a2e 0x3446689872703da) (w 0x95411881c70eb1 0x15c413981590cda 0x65c435871e8463 0x15c434c8d0b032a)) (q (w 0xd2468647598b7a 0x34643ac486b8c5e 0x1c9c3658d110462 0x8c6689887f03da) (w 0x1c823acc27317f5 0x15c41398d15163e 0x21fc65488eb0b7a 0x3362475c7231086))) (q (q (w 0x56468a8721099e 0x32a447582550cda 0x1acc3658d130462 0x7b60f687270d32) (w 0x11a118c5cb19ad 0x1c8438f82558972 0x7b434c84cf09a6 0x2fee13985b311d7)) (q (w 0x22342e5887f0d96 0xa0a446c6b30d96 0x16cc66cc273034a 0x1a643658273111a) (w 0x1e3c67485cb10fe 0x223636586df0fb2 0xaea685c2730505 0x29cc41c8381097e)))))))))) (q (q (q (q (q (w 0x6d439084d91252 0x7ac2898d0b035e 0x7ae29286f3038e 0x342e35985d116fd) (w 0x7ac68588bb0e3d 0x23ac359827319a6 0x1a640f6887f0b96 0x14ac44141eb8d96)) (q (w 0x12e44a98aa91a17 0x1354390881d0e1a 0x16cc686c6f3099e 0x7ac65487590e3e) (w 0x1a6435986cb04e6 0x7ae2e5887f03da 0x1c8c688c44716fd 0x344e2bd85770e3e))) (q (q (w 0x7b4365888d03d6 0x172c5fd41eb8dbe 0x1b2c43f86df0f1e 0x290c23b852c911b) (w 0x12e42cc85950822 0x1354390871f0e1a 0x2fee37984cf09a6 0x1a64139888d0b66)) (q (w 0x91c2e5887f03da 0x1b2c0f5824d0cda 0x1b2c674878f0dbe 0x111c247871e911b) (w 0x12ac20889110882 0x123e292879319f2 0x34362698d0d0e3d 0x9cc2478ca90b66)))) (q (q (q (w 0x19b412385cb10fe 0x7ac4468ce9049a 0x1a6435986cb0dbe 0x9a45fd41eb83da) (w 0x1b2c475872319c6 0x7ac0f686990d66 0x21fc36582730b66 0x33a439285c30f1e)) (q (w 0x11f456d488d8d96 0x7b40f58ce38a4a 0x2c3a68cc88d1a2f 0x1acc3658d191952) (w 0x321c390869910fe 0x344c0f581ed111a 0x22360f686cb111a 0xcb2587c09303a9))) (q (q (w 0xbbc0cd803f08aa 0x220c20b8cd5136e 0x16642ca838f0a5a 0x1c8438f870d0972) (w 0x134c26a88eb17f6 0x1a6437984c9099e 0xcb6446824703da 0x16ca296ccd30d95)) (q (w 0x1c943c785c3065a 0xcb643f86cb04e6 0x5063c9814119f1 0x345c196488d9a22) (w 0x343443f852c91d7 0x321c39085c70d32 0x7ae0f581ed065a 0x1acc0f588eb1951))))) (q (q (w 0x13da0f5c6cb19d2 0x33120f6c4b909ae 0xcb626e84470a52 0x119a296c2471949) (w 0x2fba475c93b0892 0x1ec433680f501e6 0x4fc0a58bc1015a 0x2714142862f0c9e)) (q (w 0x7a413986190366 0x7ac365824f0b96 0x26c230cc6990e4a 0x1eca49dc27310fe) (w 0x26c6099893100b6 0x2e940e381d10f16 0x1c9c2b882730bba 0x1e2e0f580ad0d96)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6308741166),(8,18278913336523845708099275674716815394),(9,1139543212648366288),(23,954875284208885897),(24,12027786090100822720584),(25,20771479608894411059501318760839897102),(28,6494024117452704669832),(35,133606502391994),(61,4908892834447809662251129562611855),(63,36271648855093902892695586),(83,842274297670213779),(88,101167351931015),(89,999917878961709191),(90,8191327264457341984921),(98,102816552321087),(144,76472675527300427052908684),(160,9335174031211019190460),(181,67959377712737765838363694259453050912),(182,34458075464566542386429970),(183,23757406307),(184,1819509228529090594),(186,23757471843),(211,2535595863433667105373334754680874),(220,18777373889419200718953653516160606242),(229,563014831990071358),(238,1121502422705299616),(241,37783433282878050847334432),(245,117660227911766),(246,1139543212648169648),(258,14429921343),(265,4464648029931456340016),(267,297135834677153679078179749912),(280,549504033107746875),(298,1139544312562671802),(300,15089999657227778498594),(309,9335151500565276999836),(313,516155),(316,136905574195384),(317,8781668110263102259334),(325,8191228170421394473114),(342,1121529913650372809),(353,138554572808238),(355,136904365957321),(359,828750302836629639),(362,963883583378350214),(368,130857051955366),(374,6715335503443319767094),(376,999917878962176201),(378,113263389532298),(379,128656686538890),(394,1427416492866919709398011996156749585058431042),(395,133606435258566),(403,113809990828177),(404,8191322758109539254415),(405,118211460325578),(406,76473598089725328739549350),(407,1085495067505451184),(410,118211393175694),(421,133606636609734),(422,71939757236698009872507022),(429,131955422773392),(430,959381633421082768),(432,2028466291749516060052333485178886),(433,101167351947411),(435,40047821101525890471377577928273690649),(436,8966180598542350532802),(438,6789199044230358679700),(440,117661972979858),(441,133055135768722),(442,133606502392010),(445,1139544311555875029),(451,131953610063935),(458,316950433490470860305430569052),(462,4353827965996922167366),(464,531473140380385302),(466,75264598406563314047271062),(470,563017029738184778),(472,67103352950434546278785162),(474,139104933011672),(485,797172872199495712),(498,136354006220952),(499,12953452697),(503,21270041529267106620783295823748530190),(505,62128313196576),(508,5111783787106347415652768666812592),(515,38690238463189494776160333),(518,1121502422637977753),(524,16913244316),(525,4722875441310490427409),(528,47834259185689),(529,549504033309188158),(530,517963990832963654),(532,544987237864570912),(536,1139516821147566234),(545,1621356895795740719),(546,117659958689855),(548,16242262243),(549,842261101517365390),(551,118761685827734),(560,118761685926041),(567,6825871803763126665248),(568,66528238559257),(569,134700376170642),(575,878302542450212950),(582,999917878961684615),(583,5132066197313576331450871770996783),(586,5719040153687721467986),(588,62129655578703),(591,131406874632330),(593,1071986469458690234),(599,8929066404872709161106),(601,1080977172481056822),(602,113810192121995),(603,307042076882518952194087419938),(632,8191327264457945694343),(640,36876591452328370553446455),(651,100065222320144),(656,297140974715023048830643175458),(657,9335137998014409965762),(662,851247403742150682),(663,1117027414004564156),(666,138555110105305),(673,15053083661530871545910),(675,1058449279075721355),(676,2596457950851631942132952361041952),(677,6604632503404632440891),(678,2596457951153937256092490911154256),(679,21270183535853053485342288740220370976),(706,4612194976868434444305),(712,1103503417627091100),(723,553993337540182041),(742,9298280541963685699792),(743,14942159955973048975366),(744,1058470721364090935),(745,1842027226665943074),(746,1427696060947857442),(747,80273610948654),(748,1094478076094898346),(749,14499591248083033849922),(750,9150643531281301692502),(751,999887088542490771),(752,1085495067505197165),(753,118209782169742),(754,1121496924475826326),(755,1135039063466533059),(756,124804368777350),(757,136355885326525),(758,3318087),(759,14942313105852063088706),(760,80273610948675),(761,1089951383434608754),(762,15052993570294320398402),(763,9003105611335123484819),(764,1080944184179867760),(765,3468397754109376307226),(766,1053945679448522923),(767,76171182144862937689981130),(769,702641815480746012),(773,1135039612953764041),(774,1139543212648169673),(775,1116972981198831736),(776,15973671119),(777,1427417854162581457445396562946634865632149570),(778,1053922586415644778),(779,657604719695413264),(780,614085362764581430072789442616),(781,62127709175822),(789,117658549690448),(820,68725584363552),(829,1094477526137757862),(842,121501940965408),(846,65289816507427531120648328),(937,105562780868657),(938,495439944778072134),(939,62127709175878),(940,38690127764705704931713071),(941,121510599205058),(942,38688024583651682209234961),(943,1117024659184681049),(944,316946804609817446646217383953),(945,563001635836788765),(946,977399330331181209),(947,12886392895),(948,38689980154717171209453627),(949,100617260687510),(950,12282380438),(951,130857723322563),(952,100615380738099),(953,8781623074816718921863),(954,119311240405195),(955,589326562089671427694869889166),(956,38689795484596856347287584),(957,131951865233501),(958,999887088743768206),(959,8855139778499468304443),(960,508958440845156369),(961,12886425663),(962,12483256427),(963,105565600006207),(964,4243165518152532975642),(965,2810231495502911354907491720369104889959858236),(966,136351656632407),(967,136353804632183),(968,481917598943272974),(969,1139547611231781052),(970,4722911470107442675744),(971,37782879889577884168896591),(972,316949224232560298457716695088),(973,2454451369739659004851612786491424),(974,8965991420966902775942),(975,47833453879321),(976,1085473625417711761),(977,1121523864993988761),(978,1139547611231568050),(979,851266649557827642),(980,1121530463808848073),(981,999917325514907790),(982,999917325514915993),(983,105565330817087),(984,8191075029340083896374),(985,963850593868234838),(986,4722659249834732945440),(987,132504104665248),(988,138550948356154),(989,105565599572026),(990,12885958746),(991,80273610948698),(992,1134987379708313724),(993,864771402066083904),(994,837749804301860922),(995,837755852756664378),(996,9298028310144627245212),(997,657604169670803534),(998,616566980813153411068942843936),(999,1135043459901522039),(1000,1117005969500332110),(1001,963875885588340800),(1002,819735405792378934),(1003,869295343665315976),(1004,9150548936445525671993),(1005,1135007169977966679),(1006,1117010367546597430),(1007,999912927468404875),(1008,1135012671428460607),(1009,118210050654355),(1010,4722929496602459209788),(1011,508963937866612783),(1012,864791193677455376),(1013,1117010367815278650),(1014,999901932352118931),(1015,1139547611231617208),(1016,8191327264456335310998),(1017,1139516821147631770),(1018,103366643826827),(1019,842270997189091467),(1020,1139516821147680928),(1021,864771402401169472),(1022,102814740168794),(1023,1094478076094898330),(1024,122060220686486),(1025,1117025761380720704),(1026,1116998272918937664),(1027,1089988770453708864),(1028,1818735),(1029,1139547611231699122),(1030,133606502391978),(1031,576511335677427744),(1032,133606435078322),(1033,136352327803005),(1034,1135044010932404336),(1035,8781695138459077517527),(1036,1139547611231748312),(1037,136352327802993),(1038,1121524414682103894),(1039,9335137999662871871633),(1040,16644571265),(1041,136351656714294),(1042,15704998011),(1043,1134992872366907451),(1044,38690238445174546309562430),(1045,1089976668779077696),(1046,927847083804196911),(1047,113262583472192),(1048,8191322725120096682118),(1049,14832328853),(1050,927821796849270862),(1051,16644964481),(1052,1085498366644265136),(1053,16108044399),(1054,136353803870254),(1055,38690238458686994794610744),(1056,999913480378237063),(1057,517946946456313882),(1058,9298244511517399384240),(1059,9298244511517398999216),(1060,999917325313589401),(1061,4722659250934311747613),(1062,4722911483303528169497),(1063,122060287959175),(1064,999887088743792787),(1065,38689795687284129957011473),(1066,1085473625686147217),(1067,33249407921889691792883726),(1068,1053945129088532618),(1069,842258352066740240),(1070,6530642832140206915598),(1071,55616491363022193669849224),(1072,33247858395380902785064974),(1073,4722875450107925757969),(1074,12282175623),(1075,563012083009683516),(1076,71939277558301695017074823),(1077,70730056302506427810496560),(1078,7711315545692685828144),(1079,62128581632032),(1080,6604465837232668205078),(1081,6973445756352803045408),(1082,589327770314104860232867307542),(1083,4888650045273050192476414616731680),(1084,1116976274834137143),(1085,1116994970223206443),(1086,1121502422705299632),(1087,95),(1088,136902151110816),(1089,1085484072456282306),(1090,4722929499901060931613),(1091,113810192121991),(1092,1071985919098314891),(1093,38690090632502035633012768),(1094,9335174031211018813622),(1095,42041297813759992265004813484311380000),(1096,38689795687281930933903407),(1097,5276264235128024588330),(1098,1116999922856960055),(1099,8744333213820420489264),(1100,136355885498585),(1101,4612194985665601798223),(1102,132504104698039),(1103,7121163868116389822600),(1104,132506990543049),(1105,6973445756352802979872),(1106,131955220422673),(1107,9039481123398356762680),(1108,35666521691354353029759001),(1109,9298248997517256466510),(1110,1139544860908855483),(1111,1139547609688088764),(1112,8744553898448700424272),(1113,71939646493174924548374592),(1114,131951059542065),(1115,1080943079768596527),(1116,9150449786876590481433),(1117,36876185380734129878220847),(1118,1139544862251368636),(1119,563012083009585200),(1120,7084252354570109820987),(1121,999917328870465671),(1122,8191349782456284315798),(1123,8929061901822569136274),(1124,7084387452663326171179),(1125,9298280542513307254996),(1126,302093037177474007727421743159),(1127,136903694032953),(1128,136903694680241),(1129,133053390708871),(1130,563012083009781839),(1131,684627416971264024),(1132,7674714817361918148748),(1133,936854835097075851),(1134,12953551008),(1135,999887088743751819),(1136,1094477526070509718),(1137,1094477526070542490),(1138,9039481125597648486460),(1139,1085498367650955449),(1140,1139547611231781084),(1141,133056477839526),(1142,16913006721),(1143,977398780709625990),(1144,118207835979918),(1145,8191322754810400415879),(1146,133605831188693),(1147,529885489643861556370325504032),(1148,553978492321464352),(1149,16712106200),(1150,1094498968359362743),(1151,4612231017211601076286),(1152,4612235522460495888446),(1153,423388948413816864),(1154,130855911104678),(1155,7932942225440269975638),(1156,4464404833902378024992),(1157,36876296263881448235851818),(1158,36876591438814822623879230),(1159,9335115465721481019580),(1160,1099011914909532372),(1161,4612194984015730270287),(1162,1121528814340014256),(1163,616567590699996018531475071121),(1164,869298094457725081),(1165,396360202146021393),(1166,118211594543254),(1167,508958440845213713),(1168,38690127764698557099524143),(1169,999883239983292558),(1170,1099011914909311159),(1171,1121518367435989142),(1172,136905574195416),(1173,15973761222),(1174,549707644280561925062374015110),(1175,38689980154724318236598334),(1176,693638465322098827),(1177,604188189162971132675796426774),(1178,4058707078016749674510),(1179,109413756493959),(1180,136901546647641),(1181,563014831989858363),(1182,101717040701503),(1183,73450914385104509913620614),(1184,8966176068551893532811),(1185,9298231000168224358535),(1186,132507124908215),(1187,139101174431901),(1188,4722875446807511826479),(1189,576529477887787040),(1190,106115221422225),(1191,534855082416361340200658010191),(1192,4722929484506018873373),(1193,136905372827856),(1194,869297544769020057),(1195,118211392749710),(1196,576509136184401952),(1197,1139516820946133145),(1198,73451025250241278253842632),(1199,15772401871),(1200,138554908754137),(1201,458091013175300982749267083404),(1202,292768064666533913),(1203,562985691509096473),(1204,941322697173598240),(1205,38690238445171796456726590),(1206,725149915059814488),(1207,122056126611489),(1208,4612095880082298912797),(1209,65289410570967669760229521),(1210,4722789871818059030553),(1211,995365892702011472),(1212,4722789871818059030557),(1213,4722911482202070376473),(1214,1139547611097211064),(1215,1139516821147680944),(1216,4722875450107926011952),(1217,977351494192562256),(1218,977351494192562208),(1219,292768064398032928),(1220,549489738181656650),(1221,531473140380483654),(1222,797205861105492048),(1223,16175161566),(1224,1071984268556034183),(1225,4722875441310759321679),(1226,1053942376617959478),(1227,71939646574251814482936002),(1228,1925342),(1229,136905171419352),(1230,130857454813367),(1231,136905171419319),(1232,423388948413816857),(1233,12282175638),(1234,614085362801592058547415859383),(1235,1053955574717079606),(1236,9298276039463033012434),(1237,38688024583653881836445721),(1238,8892402629995448893585),(1239,873778601790660746),(1240,529886699529213650742514163798),(1241,3468402267055859392541),(1242,12482764855),(1243,1085496717980852429),(1244,50033685176349),(1245,995365892701945888),(1246,869297544366366874),(1247,131402378166411),(1248,67102983740807103183405190),(1249,118761685926095),(1250,544971293200973849),(1251,1121515618656944322),(1252,38688024583651132520529945),(1253,1121530462130938039),(1254,16712106167),(1255,9297861645066536943648),(1256,38690127728669760617431095),(1257,36876185524866912287866959),(1258,7896026202252887867535),(1259,9335169527061636006076),(1260,999917878961954951),(1261,562985691509030944),(1262,36876185524866361928048666),(1263,626472924366164548418442690754),(1264,1094498968627724434),(1265,4722897966455654572094),(1266,15638225118),(1267,1974494),(1268,38690127764705704931876926),(1269,76171219038350535755956428),(1270,1818831),(1271,508957339655839761),(1272,103366643826845),(1273,963884125482655777),(1274,8670987650219026014347),(1275,132506319511753),(1276,1121529914053034197),(1277,8191345248616529952907),(1278,124806851911818),(1279,14564352151),(1280,101167351906439),(1281,15704875151),(1282,8634076128429630292122),(1283,38690238206454624839532573),(1284,106115489857689),(1285,8966135545502237212850),(1286,71939646574253464287297730),(1287,837755303000883335),(1288,133603012305043),(1289,1139540462862344379),(1290,5050916750343899865333177101279264),(1291,8966117537150907105427),(1292,1121515617918664857),(1293,1121502421899804825),(1294,16175055055),(1295,4888650036809388863586282358145084),(1296,3468402267056396263453),(1297,563016481593065532),(1298,1139547611097555160),(1299,100615448510510),(1300,1139544860908806301),(1301,423388948413816861),(1302,4612231017210057261081),(1303,38690090857708407898202174),(1304,16309379270),(1305,1085498367919333552),(1306,1121523865061171353),(1307,999887088273989767),(1308,38689980177243966513332286),(1309,121509726724252),(1310,9187523508080217874633),(1311,4612235521361185693756),(1312,3948026620171965292614),(1313,1139532215182966941),(1314,38688024583651682276286481),(1315,38689980177243965640892478),(1316,38690127751196555317272638),(1317,9335151511563212128460),(1318,1139516821147631786),(1319,9335115460773275992221),(1320,999917328870269063),(1321,9335169527061367455956),(1322,968386083359834265),(1323,132507124990160),(1324,7785075489943191248922),(1325,1089974476467519658),(1326,626471715514154437430172147894),(1327,1949911),(1328,136904768684185),(1329,136905372663961),(1330,71939757236698559762514059),(1331,842273746773524627),(1332,136904768684215),(1333,16711876791),(1334,1925335),(1335,8966117537701804040339),(1336,8191327264454791577735),(1337,136905372827824),(1338,977332802360451104),(1339,8966117537701803770003),(1340,136354006221005),(1341,977398780709626007),(1342,999910728445051019),(1343,106115489988765),(1344,16175169729),(1345,38690090857706758429335614),(1346,136904366088408),(1347,136905573990601),(1348,6604483882421463040082),(1349,133055471313042),(1350,118761685901459),(1351,1761487),(1352,118211392790675),(1353,9039454100151123722290),(1354,16711876761),(1355,1121515067424571552),(1356,4243174525351855054870),(1357,4353697344563486015526),(1358,999899733328871571),(1359,1116941641694167065),(1360,1085498367650955457),(1361,76171514204269011489194167),(1362,4243165518152532975645),(1363,1121523865128444088),(1364,76473745668182069678317762),(1365,614082943732089369670984646718),(1366,5571448169104933314610),(1367,136904768684225),(1368,7600896313670597541946),(1369,1089973376754573478),(1370,626468993438311981215732400184),(1371,106115490054301),(1372,50583440990233),(1373,999899733328863374),(1374,3468397761806360379421),(1375,968374534997680271),(1376,7969822199491480199318),(1377,999912927468372113),(1378,1139547607875936432),(1379,117653717237785),(1380,819741454247182390),(1381,6309281903255759478798),(1382,4722789869068742819865),(1383,563001636373930013),(1384,1139544862318485692),(1385,9150404751430072582169),(1386,2454451369739659000348013159120928),(1387,2454451369739659004851612786483232),(1388,35737819283481),(1389,136905574121665),(1390,4722789871267766075421),(1391,1094505567106973866),(1392,4722789869618498609177),(1393,100063947497526),(1394,576508586428203033),(1395,1058448728715903115),(1396,8892285521561663324305),(1397,837769594638655542),(1398,38689795484596856615723040),(1399,4169256924873861890073),(1400,4722659249284574347289),(1401,122105197422654854925770786),(1402,128655411208347),(1403,1094492920843780243),(1404,544999330814558233),(1405,12214722614),(1406,1121530463943221474),(1407,1139513521471725722),(1408,133606435135701),(1409,119311374639250),(1410,1925327),(1411,113261912383542),(1412,842273196279382070),(1413,8781708649256818393226),(1414,106113610752145),(1415,116010960470195),(1416,1094478076094660755),(1417,4501537039220608606270),(1418,936836693155233932),(1419,8597119583838905966732),(1420,133606435135689),(1421,106115221553297),(1422,128655478448306),(1423,38690127764709003466620975),(1424,103366643761299),(1425,819733754846781494),(1426,122058005364790),(1427,36876185524866912287842330),(1428,574472489842630757337639804942),(1429,8375371309098996416554),(1430,508963937799643153),(1431,16913465473),(1432,36876296263881447094837295),(1433,453136230334535913870138818642),(1434,941365585442832528),(1435,38688024583653881769361433),(1436,73148203409443723760812178),(1437,873796744135131270),(1438,8966135548799832473746),(1439,4612194960923368357905),(1440,6161743979463571816470),(1441,83568924041249),(1442,4722659249284238778385),(1443,71633577687616884580941841),(1444,8781708649256550088842),(1445,73148203409419531283742855),(1446,1071976021816295590),(1447,968357492902936600),(1448,124259244040358),(1449,41210408780411559450621062945066844192),(1450,968390481809039554),(1451,15168364751),(1452,8929224049003488002194),(1453,130306960687260),(1454,1139544860371943580),(1455,626471413319534461378024931483),(1456,38689795484595757036986400),(1457,4501487493027436552234),(1458,33248374904215516744040465),(1459,130857051480199),(1460,34156212980577554080808974),(1461,100615448510550),(1462,963870386017198219),(1463,6161707950666083065898),(1464,873799495061913738),(1465,84122774093914),(1466,13960339591),(1467,38688024583653881232490513),(1468,999887088743727243),(1469,9187564047075276095689),(1470,1121528814205788361),(1471,9335174031210683580598),(1472,9298240007917839073450),(1473,136905574121649),(1474,927810248621277216),(1475,8855364976074566393888),(1476,507950),(1477,864759853837975584),(1478,1121502422369714342),(1479,117659958960218),(1480,102266795933759),(1481,1089973376754573489),(1482,414374600655503377),(1483,100061799694365),(1484,4501523518525920698394),(1485,103366643761291),(1486,133055739748507),(1487,9150404799260976144438),(1488,4612194984015260295197),(1489,1139547061408858300),(1490,1135043461848514738),(1491,999901931882307726),(1492,864749957629435968),(1493,999899733731573907),(1494,36876591452328370553708631),(1495,1004408278140788800),(1496,4722789871817454780433),(1497,864793943195304000),(1498,864782948078452799),(1499,896281202939060246),(1500,1121523865061171383),(1501,12416393279),(1502,1094505567106941094),(1503,1094505567107219622),(1504,122056059527303),(1505,12214550591),(1506,4243161012352271491098),(1507,76473561196230583176806546),(1508,136353804386393),(1509,117657945710681),(1510,138548934844507),(1511,85772107890721),(1512,106115154444448),(1513,16912711773),(1514,1116978479696125980),(1515,136349643128921),(1516,9298280541963954241712),(1517,132505715417264),(1518,601703846640858365572064395399),(1519,423388398255300637),(1520,544997683627237393),(1521,1139543212648366256),(1522,8191322743262038540422),(1523,999917325514940563),(1524,15973228699),(1525,9298212923638247186507),(1526,963883580156223566),(1527,8191029988944757440598),(1528,1053925882802675799),(1529,1089954680358510679),(1530,38689795687284129957158929),(1531,1044952773643403353),(1532,963875885588070463),(1534,4722659250934311682077),(1535,4722659250934244573213),(1536,84122774093878),(1537,119311374590104),(1538,12953264273),(1539,517963990832963606),(1540,4612235521359776063517),(1541,576511335945863200),(1542,4058765635258407272490),(1543,4058576456583313965070),(1544,508942495779250208),(1545,4888650045273050160951217225138208),(1546,576511335945928736),(1547,8781713157805590560972),(1548,4612231017210325729309),(1549,102265051635847),(1550,101167351849095),(1551,1974479),(1552,1135020365459718225),(1553,927827294809628700),(1554,4722776358269860708381),(1555,1004408832125173911),(1556,999899733328896147),(1557,1094498966211616915),(1558,576522880616620064),(1559,864776894657339417),(1560,873798943158386822),(1561,999900284628238483),(1562,79171078561808),(1563,1099011914909589718),(1564,999899733328871577),(1565,9298249001915302977622),(1566,968374537145204799),(1567,626464157735033522699033575480),(1568,9039904513996642492566),(1569,36876296268389995665547306),(1570,130302598029450),(1571,846779546229465235),(1572,9335137998014611202235),(1573,9298276039463032807607),(1574,133603213639863),(1575,4612194984014454849553),(1576,563012081130143773),(1577,4612194984015327404061),(1578,4722789871817522159645),(1579,129758144315562),(1580,851249056633938012),(1581,1094477526137757831),(1582,74961296707188074933354528),(1583,4464630029828476837910),(1584,136903225057464),(1585,9298262511619103187123),(1586,842270998262898835),(1587,968375087236792467),(1588,12349530262),(1589,8781668110263102398598),(1590,4722911470107778277408),(1591,4722929496600915697724),(1592,138555177189569),(1593,819743103312715800),(1594,626470506440729327969150304400),(1595,549472143847800858),(1596,626472924403076057560434278576),(1597,12483018798),(1598,8006841801074392891543),(1599,1139547611231748280),(1600,3984978655114472939567),(1601,3947882487940049616922),(1602,102266795712559),(1603,139104932995265),(1604,1139544861982597307),(1605,517963990765346838),(1606,128655343706227),(1607,4243030392569445408790),(1608,4501550554418611208254),(1609,5756041755717075517473),(1610,83572547657757),(1611,70374918914128),(1612,66526628151321),(1613,33248928387619565565501457),(1614,576527830432464958),(1615,132506722255014),(1616,1085495067438088337),(1617,106115489988753),(1618,549472143847866394),(1619,16711876801),(1620,133055269232695),(1621,5050775591933961418681427186647072),(1622,1080969473349263407),(1623,128656685785135),(1624,136355549028417),(1625,138555110088899),(1626,1099011913835569335),(1627,3468402267055859392538),(1628,4888590615990878593067447453466672),(1629,4722659250934311682065),(1630,549710060877723473718491005014),(1631,8191228170421394473117),(1632,117656133541974),(1633,113812004118673),(1635,999887088743817363),(1636,999913480378261639),(1637,67103278884206483952713814),(1638,8966135545502237212723),(1639,999905782857687197),(1640,4722659249834733010976),(1641,4722915986902753198139),(1643,576527830432464955),(1644,316946200146898634333009338407),(1645,549472143847866410),(1646,5050909319080170719112001827504214),(1647,720662262310920334),(1648,698125016478736434),(1649,139104933011649),(1650,139104396075184),(1651,6973445756352601653280),(1653,292768064666468384),(1654,40380189022005442638623264743470587990),(1655,121510196510876),(1656,4722897968105123438651),(1657,292768064599359517),(1658,9335174030111305908377),(1659,576525630872182843),(1660,1139547611231649980),(1661,64683287310046093348831264),(1662,4612194960923368480800),(1663,8855400972984204533807),(1664,6825871803762992439328),(1665,76171514078141832502313046),(1666,1022376496222134319),(1667,4501523500931586908202),(1668,616565171852056946365273342038),(1669,76473745672688416541237442),(1670,9335174015259442331695),(1671,117655193960495),(1672,1139547611231772854),(1674,136905372475552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7445d2844116c5 0xbac65b80eb1362 0x18bc3c5871f032e 0x24ec2a4813f02a6) (w 0x10044e2864f015a 0x1864217870d0e36 0x7ac13986991a1e 0x93c2b885cb10fe)) (q (w 0x186639286cb0e4e 0x1c8c38d84011445 0x1c9c12786190f17 0x9ea30cc7250d96) (w 0x33844d8493b888e 0x153c09f81530c5e 0x8040e3871b0802 0x7ac1398a11015a))) (q (q (w 0x93c2b885cb10fe 0x193c10386cb0e4e 0x1e2c3928619042a 0x1b2c393824f0e4a) (w 0x176c30083d08a9f 0xd4e1a98ae887a3 0x34022edcb610e41 0x1b2c393824f0b96)) (q (w 0x18662e587b48c03 0x6bc50f85cb12d1 0x21fc38d840113b6 0x1c9c12785710b96) (w 0x704317478b8d96 0x6bc6078053143f 0x8bc03e816c95d3 0x6c414282730466)))) (q (q (q (w 0x1a6438f819713b6 0x9cc38e878b09ae 0x93c2b885cb03d2 0x7ac27e86cb0e4e) (w 0x3d443287b280fb 0x88c0568a111362 0x54c336864f0c5e 0x1f409f814b02a2)) (q (w 0x1a6203ec1eb0a9e 0x1c84365872719fa 0x152c4d8407d80fa 0x88c0568a110402) (w 0x5440a9864f0c5e 0x15c4139807d027e 0x153c3658727049e 0x93c1e5407d83d6))) (q (q (w 0x5b636f86cb0e4e 0x153c0b686011a05 0x93c2e58b610dbe 0x1b7c34c86cb0e4e) (w 0x7ac1118d0882db 0x8cc2248cdc8467 0x8ce0f582230de6 0xcf421b89390fc9)) (q (w 0x332a1e5c24f0b96 0x8cc2da89bf1866 0x2b4660870d0796 0x193c31789f30446) (w 0x5b409f815102a6 0x1c9c2a7807d0e46 0x21fc36f81eb0d96 0x172c3da86ca80fb))))) (q (q (q (q (w 0x8ce519890e82db 0x290a1e5c5370e45 0x1fbc63f8cf905ce 0x28cc439890e8a97) (w 0x1bcc25c818703da 0x81c2e586cb04e6 0x18060c7899c8a9f 0x81c2a787790e41)) (q (w 0x153e2e586cb04e6 0x1e2e2e58ce70d95 0x23de3798a4311ed 0x2e4a450c3551141) (w 0x153e12a81eb0a9e 0x24e62d984d50e19 0x26762e5887f1972 0x6cc31783511271))) (q (q (w 0x7b4519890f133a 0x1c8c29b85770a9e 0x9cc37984b904aa 0x1c942e5887f0d96) (w 0x95636f807d0d32 0xcb22a7c1b50f15 0x290c2cc8597097a 0xa1c123824d0cda)) (q (w 0x9cc379817905c2 0x111c0da85cb0d96 0x10ea196c72103d6 0x147c1e384ff06f2) (w 0xd1c30385f502de 0x15dc3cd816b0686 0x6d419687230a6e 0x122412a8721099e)))) (q (q (q (w 0x9cc340871d0de2 0x1b7c2e5887f0d96 0x5ae392869900fa 0x134c365857b0461) (w 0x1864125801082df 0x1a0438e816f0426 0x134c39281e904e6 0x5be0f586cb032e)) (q (w 0x13d423284ab1a09 0x13e2109c47902f2 0x1b2a118c47706aa 0x5bc0d781eb0426) (w 0x9cc008416f8e3e 0x92c0da819709a6 0x1c842e58b610492 0x1a0436581eb03d2))) (q (q (w 0x5ac38f816f0e3a 0x1292008c6990dbe 0x8840ca85670eea 0x1bcc441870d15d2) (w 0x5be4dd859882d7 0x2f8c554852b02d5 0x343437984b90026 0x84a0b5c1eb08ea)) (q (w 0x7ac36587b5035e 0x11244cf42138e3e 0x956126866d091e 0x1b2c0b58213048e) (w 0x1c820b5c1eb0b96 0x1b7c008816b0a9e 0x11a2109c07d0d32 0x5e4535832d85be)))))) (q (q (q (q (q (w 0x7ac2cc88f708f6 0xcb41f143438d96 0x159c2958a1902f2 0xcb611086f30ac6) (w 0x11ec15d8a43115d 0x19b41a184bd065a 0x9cc3798287049a 0xcb62e581eb0d96)) (q (w 0xcb20b6c1b502d9 0x5ac39081b50426 0x1a6436f807d0022 0x153c12a816c8427) (w 0x1b2c0f5816b0e42 0x5b65b78ab282d7 0x1a64008821302d5 0x26c2008c07d0dbe))) (q (q (w 0xac06f80970212 0x18320b5c0ad043e 0x12e42cc8a4306aa 0x177421142138de6) (w 0x1c8438682730946 0x1b2c38d857d0426 0xcf434c84d5112e 0x6d438682130e42)) (q (w 0x5ac2e582130e42 0x1eca109c1eb0d32 0x1ec409d8bc1007a 0x95605681e91852) (w 0xc2196c8a1149d 0x17b4521872105ae 0x12ac3028599065a 0x124c248853702ea)))) (q (q (q (w 0x65c17586f30b66 0x1c94109871f0af6 0x172c43f86cb04e6 0x1c3434c84d502d6) (w 0x54c317871b13e6 0x52c33681510c9e 0x159a018c1eb027e 0x5ae111847b07be)) (q (w 0x88c101817903d5 0x54432780ad0062 0x1f436f81eb0022 0xc626c85da8023) (w 0x1c8438681b515a9 0x1c9434c84d909c2 0x21fc26486cb04e6 0xb5e1fd886e8427))) (q (q (w 0x1a642e582470061 0xc636f80110d96 0x19b42a581b502d9 0xa1c3bc824d040e) (w 0xc426c8721036a 0x1c7c1098699032e 0x1b2c13986f309ba 0x1f436f85cb03d6)) (q (w 0x18ba018c0110992 0x54c336864f04aa 0xc409f814b02a2 0x1b7c0f580110b6a) (w 0xc62558c808023 0x13d203ec053181d 0x864008416d87f2 0x84e008894d03d6))))) (q (q (q (q (w 0x1caa12ac20d0509 0x1baa196c56d0ade 0x83433043439716 0xd5619f880e868f) (w 0xde621d83c10e2e 0xf1e5e9842f11da 0x1d321fcc56b0e5d 0xf1a23bc5390a7a)) (q (w 0x100439843c7827e 0x19a435a448f8ea2 0x13fe0d9888a8927 0xf1a28fc0a1180d) (w 0x19a431843c782aa 0x18ec31c83c1027e 0x11e465043c7878e 0x176e13882408a9f))) (q (q (w 0x124a1e3c15b078d 0xd142fa44938776 0x9821a2c3bf077a 0x100463742618baa) (w 0x150429e86bc8bab 0xfe62b783f88bbb 0x17b62b6856b0e81 0x5b2303c86f0e7d)) (q (w 0x135435346818906 0x1e2e26a80008e3b 0x1504217866b0b66 0x1f34389479b84ea) (w 0x16cc00087b1899e 0x1e2c12f82750a82 0x150413a85b3085e 0x23b43cd813f11da)))) (q (q (q (w 0x1e6e26a87b08f17 0x10bc3188bb10e1d 0x1e2c2b7815b027e 0x1e2e0aa83c711da) (w 0x1ec65e6840f0cdd 0x56c3588bb10c45 0x4fc3d8878b085e 0xe823c5c15511da)) (q (w 0x10f215fc2bf077e 0x56c61087b197a6 0x23b409f878b085e 0x2a4c2b2478b82aa) (w 0xd94334880f8776 0x71c0e786750a7a 0x91c12f82410cde 0x73c2ed48978446))) (q (q (w 0x2f4c44b8caa9143 0x49c11188ed027e 0x49c450872e912f 0x225e44b856f0ad6) (w 0x1d3c457c5750e65 0x16cc13b86a691ef 0x23b421787190e3a 0x49c450874f0a7a)) (q (w 0xf1c0aa878b112e 0x49c450874f115e 0xf1c0aa878b112e 0x10bc5d886dc878f) (w 0x103c476813f0c4e 0x56c37581550cca 0x31b43a843c7878e 0x10ec1e086388e3b))))))) (q (q (q (q (q (q (w 0x132c389437986f2 0x308c3ca478b89a2 0x11d435d47958cee 0x22860df8680912f) (w 0x2294316833d0c69 0x22be1fc88f6914b 0x7c21e3c15d078d 0xf0c32348f7841a)) (q (w 0x45bb8b8a9273 0x23e610588f8933b 0x10044ddc33f0e1d 0xf8a4f9c43b087e) (w 0x15942b1838905ce 0x2a4e1f18566949f 0x120c24385e70575 0x2b561f986ba890f))) (q (q (w 0x2b4e43c8ad30c85 0x21e643c88b90c8d 0x22e60008caf0b65 0x159a574c6690ca1) (w 0xe2c6314b6188ea 0x2dbe23a82790ace 0x2e2e32382770c81 0x140a5e6c3670e95)) (q (w 0x1e4a281c3650aea 0x21825adccf916b6 0x15e43a04861832a 0x318e2d98bfb8aea) (w 0x2c7a072c09d01c9 0x2af433a86730aea 0x2fec2a385f2957b 0x12fc2cc4b1f8aea)))) (q (q (q (w 0x90a636ca430576 0x291c3a64c6f9596 0x328610687789903 0x2c82655c21f0401) (w 0x32e60ec8009033a 0x331638885730e29 0x16d424181c109e9 0x26060da89809997)) (q (w 0x335615584bd1431 0x8ac66ec47d18fd 0x133c25c871299c3 0x16ca673c4d5195e) (w 0x10fa662c5dd198a 0x33d41dd8ce9914a 0x163c0ec800d11f6 0x340e275872c9a03))) (q (q (w 0x13ac682ca470e8d 0x12e44528cad1a06 0x339c2558d011972 0x291c3704d018002) (w 0x3402684c6e71a07 0x32ba680cce10bba 0x15e43884d0d9a22 0xeec47d4d138e1e)) (q (w 0x286447d4d179206 0x129415583011a33 0x23a429285b516fe 0x1b8449786e29a37) (w 0x343468d8d170fa6 0x1e4c474823707f6 0x305268bc3970a4a 0x289468dc4030776))))) (q (q (q (q (w 0x133c387866b0e26 0x248268ec4d5195e 0x318c397872b0ae6 0x33162ee8001198a) (w 0xcfc0d988a302dd 0x2a520b7c70f0c62 0x347e2cc83fb130a 0x2a544a983bb1579)) (q (w 0x8dc62b82f505fe 0x1774662816f1a3e 0x345c68e81d90012 0x347468480011a02) (w 0x46808d170bba 0x158c2418ce882df 0x163c47d822b0776 0x26161fd8984957b))) (q (q (w 0x4fc4748cc5876a 0x19ac68d8a949a03 0x1f268bc4d50e1e 0x1c3c318807d8366) (w 0x347652387149a37 0x347403e8a470c6d 0x345c68480011a36 0x65455e8d010bba)) (q (w 0x4fc0b78241048a 0x55400083c7085e 0x27420b7c15b024e 0xeec21c4abd8aea) (w 0x8ac24185670873 0x1994372833f0806 0x172c2e386dd0c4e 0x4fc3de815502b6)))) (q (q (q (w 0x332a0b7c16f085e 0x100c3ca4cf599ea 0x13fc318437986f2 0x41bc87310d6a) (w 0x135426787128f2b 0x18e410686229a03 0x342614382850366 0x1b823cac8210f29)) (q (w 0x56c410879506f2 0x5bc217813f02aa 0x1e5629e8a4682df 0x345e36e80530c4d) (w 0x31d415b883901c9 0x5bc09589a281cb 0x34040e08ce482df 0x9dc3e14d1b995e))) (q (q (w 0x31d45c34d1d8bae 0x6142b383bb07be 0x2eec10185b502fe 0x16d40724c758ece) (w 0x20f413b86e881cb 0x3945c383970782 0x31d40c1817f030a 0x554095815b0406)) (q (w 0x5bc5dd8767014e 0x29e217813f078e 0x272072c4011815 0x1cb204ec0830726) (w 0x18c20b7c74b0802 0x1d2a1e3c63b0802 0x1c8a41ec67304be 0x17bc5794b878ad6)))))) (q (q (q (q (q (w 0xcfc0aa8cfa9817 0x10bc09f870d0c5e 0x1b7a63ac42d014e 0x29c63a85cb085a) (w 0x31d612a8748814f 0x1c32053c15b014d 0x1b7a67dc42f085a 0x10b468fc69904ee)) (q (w 0x13544b586cc9a43 0x1aa436486d70a82 0x349626a89d09a47 0x5543318c250d99) (w 0x1b24312833f184b 0x2ffc3354d27827e 0x135431681550366 0x15f45a2866e9a53))) (q (q (w 0x2d162a081b30b66 0x15045a287690c61 0x6cc5ff4b4598f6 0x5545a286230cc2) (w 0x10bc6938d2918f6 0x29c63d87830022 0x103c3cd4b458b96 0x1e6e26a87190cd6)) (q (w 0x2d12693c23112b9 0x33c43704b4582b6 0x33c6361842f105e 0x146c29288cd0dcd) (w 0x34ac21c89289a57 0x55433287bd0806 0x1b9421786dd067e 0x166c47688210b8e)))) (q (q (q (w 0x4409f862719e2 0x2d1436186ab0fa6 0x309221cc15b014e 0x10bc364833f027e) (w 0x1ef605380110c4a 0xa2412b825b042d 0x56c3de4217850e 0xf7415589108f7b)) (q (w 0x152e3f785250a96 0x19aa488c15b1a51 0x2d16126861f16ca 0x2d9638780ed0cd5) (w 0x32923dacb450f69 0x187c318824d01da 0x5cc0e387b50366 0x55409582030402))) (q (q (w 0x88c2178911027e 0x31ec3c184390f7a 0x6cc10b47b5814e 0x19bc39486830c62) (w 0x31c3da857d02aa 0x1ef42a281e9027e 0x29c63d87830872 0x15c4399468382b6)) (q (w 0x1ed60bc8ab28e53 0x16ca3dec3c11371 0x14e43b44911904a 0x11442268552968b) (w 0x19ac4dc870e88a3 0x154e38b83c102aa 0x5540ad83790d99 0x1ef43184c25827e))))) (q (q (q (q (w 0x19da3dec6390c3e 0x1ef419f862b17fe 0x10bc612855302aa 0x29c3c180110d06) (w 0xde4318455382b6 0x6cc0ad813f02aa 0x4463d842f0aa6 0xde62e58683014e)) (q (w 0x1b84313840306a9 0x5540ad86dd0cca 0xde4008813f085e 0x28cc59a4355814e) (w 0x16d425c84a503da 0x154c0cb86e28aa7 0x6b40d58195035e 0x80c313817300a6))) (q (q (w 0x10bc095815b0dba 0x20842e382230dca 0x1b0c1aa859f11da 0x1e0c63d843906f2) (w 0x81c10140a7814e 0x198429d867686ab 0x8ce11981ec86f3 0x2c4a053c42d014d)) (q (w 0x174c1a244398a82 0xaac1528462868b 0x1fbc1ee8b5a8aa7 0xf7c4ae89608c57) (w 0x11d42da82790ace 0x1e6c12f87188d07 0xc24243479b8cd6 0x62c293807700de)))) (q (q (q (w 0xc262da85670aca 0x121e39784030ce9 0x2fec39585730e5d 0xa143bc883c8f7b) (w 0x2cd60ca8c0e907b 0x2d6e12085470f39 0x159a5fdc6690d81 0x120650c82bb0902)) (q (w 0xaac5ffc2a51255 0x3a2678c5b5184b 0x464015804d1432 0x6145594d29812e) (w 0x80a695c5670fde 0x15f439441838306 0x21ee43d87428e53 0x1c6438a822b0fdd))) (q (q (w 0x1cfa696c56f0aea 0x34be3a587471a22 0x305a698c5370e29 0x73c6554d338556) (w 0x290c0e08a329a6b 0x207e2da881e9a6f 0x153a650c5c51941 0x16d4340454f8382)) (q (w 0x111c63546818446 0x6042324d398b6a 0x166269dc5b5031e 0x2b46344d3d86d2) (w 0x45dd87671a7f 0x350e217870e9a83 0x13546a2c2771625 0x35260a58a069a8f)))))))) (q (q (q (q (q (q (q (w 0x2dcc0994d4b8b96 0x19ba6a6c0f70a8e 0x28345424d4f9a92 0x354e01580de9aa3) (w 0x349613b85cb1a49 0x9dc2e58b8f0b65 0x35566a08d4309aa 0x3dc6a68b6716b5)) (q (w 0x355e22386f70b6a 0x54c6ab8a070cdd 0x281e39982770b96 0x3dc6a6805b16b5) (w 0x18c46a78d578dee 0x22bc2b6872b140e 0x9dc2e586cd0e66 0x281e0538d411aaa))) (q (q (w 0x353e3c78d471a85 0x20d26aac27713a1 0x3dc2a381330156 0x52c3cd4d598896) (w 0x32bc3648d590cd6 0x10e23cdc27709aa 0x144217879b04ee 0x12c06881168873)) (q (w 0x90c0ce80d1952a 0x356e22580f71362 0x356c6aecd490cd9 0x2ac3d94d5b8b96) (w 0x357407b85471362 0x1c34029862f1ab6 0x10bc13b85cb0872 0x1c9a21cc0510896)))) (q (q (q (w 0x9dc2e5843913a2 0x10e6028842f0f36 0x3dc09980d11801 0x3446a4866081a3) (w 0x14c31186c10b96 0x10bc13b84390d62 0x274435440d180a2 0x172c3cd80d10022)) (q (w 0x1440538d4104ee 0x2b3c33540d1885e 0x1c6438b8d590782 0x10e626a8caf0e1a) (w 0x35126a4c2770b65 0x10bc21c8d5b8f1e 0x24843644d5f80a2 0x3443c78d5f1ac3))) (q (q (w 0x350413b85cb085e 0x2ac3e040d1814e 0x3dc2a381331abf 0x8ac07345478896) (w 0x1f04013843b0776 0x2f4c2e5812d01fe 0x357a6b1c6790296 0x112c12181330332)) (q (w 0x357c6b1871c9abf 0x151c5e986790296 0x112c38c80530c76 0x1c9c36b8745085e) (w 0x144068856f0af2 0x281c0538d410b96 0x1c762b78d4481a3 0x35746b2c0f718dd))))) (q (q (q (q (w 0x9dc2e5871d0a82 0x4cc0558b5a9abb 0x1e6c6ae4d6781ee 0x8ac3414d5d885e) (w 0x35ae6578d011ad3 0x4bc12181950352 0x357621782771aba 0x35926b6c4d50e39)) (q (w 0x35be21786b109aa 0x35bc330814b042d 0x151413b85cb018e 0x31ba10bc67d0d6e) (w 0x357410b4c6f825e 0x10bc21c871c842f 0x2d9c49f44398f1e 0x1c5238ec5b5088e))) (q (q (w 0xf04106871d107e 0x1c3437786b10e2e 0x1e3c2e584d5195e 0x4bc12082430b66) (w 0x10bc10b878f0872 0x350413b85cb0ade 0x85e0688a07014e 0x13542e585791aa9)) (q (w 0x358c61083ee8873 0x151c6af86790296 0x150413b85cb0896 0x1c6421c874509aa) (w 0x31bc39386c1085e 0x10bc38c84d504ee 0x10bc6a3871887df 0x2f4c4bc86788873)))) (q (q (q (w 0x1c74121483f8b96 0x20fc07b85470482 0x15e445787451966 0xfbc3a883c10872) (w 0x85c39386c10a82 0x34450380a71a82 0x10bc2b78d6081a3 0x4435486d70a82)) (q (w 0x9dc2e58a0701a2 0x52c4c340d19a82 0x1ef4692871a842f 0x10e62da8b0a87df) (w 0x1664487830d00e1 0x2a541ef8a19097a 0x18c437b87fd004e 0x2dca2a3c05100a6))) (q (q (w 0x151c12181330332 0xfbe0288ce107de 0x90409981c71559 0x261c0a5866f01ee) (w 0x2e3c1f78731041a 0x350c0538d4104ee 0xc2c68c43ef80a2 0x1ef4292879319f2)) (q (w 0xb3a2a3c6f71a8e 0x9043fe883f8456 0x25e62258d4d03b2 0x2141158d5300c9) (w 0x90c0ec8199000a 0x25e409781310482 0x151e5c7854719c2 0x261c0a58d650cdd)))))) (q (q (q (q (q (w 0xfbc2a38731041a 0x10bc6a184d50d6a 0xfbe0538d4104ee 0x151e0a581530c3d) (w 0x9dc2e58caf18c5 0x20fc41a4979885e 0x112c21784d51ab2 0x20fa503c1990b66)) (q (w 0x20fe055813301ee 0x20fc2f98575140d 0x2a5241fc1990896 0x1bbc4a985990eb6) (w 0x281e26a8d0119ce 0x25e441f80510352 0x65421782770b96 0xfbc6708a5b1952))) (q (q (w 0x85a41fc0a71a82 0x24bc3a18671041a 0x32bc13b85cb01ee 0x32bc6a44aad885e) (w 0x15e447b87429617 0x14409980a11616 0x6a421782770b96 0x90412181c7032a)) (q (w 0x10bc13b8caf155a 0xa41c480e091ef 0x165c1858833082e 0x10e42f485090b2a) (w 0x2c8409680f701fe 0x10e6217823f0486 0x135467386ef1a79 0x83410b866a9067)))) (q (q (q (w 0x2ab621787171ab2 0x2c2e2da8c251acd 0xa420b8a7901c1 0x27424d85e90b32) (w 0x8f45e389e10a52 0x27621c8199025a 0x24fc3018895042d 0x27412081330156)) (q (w 0x66413b844b1616 0x20fc3c788f70872 0x224c0538d4107de 0x23dc21c81951066) (w 0x35041f7842f04ee 0x4b641f878f014e 0x35142ba82170ce9 0x172c07b8c81041a))) (q (q (w 0x291c2f9421784ee 0x135410b81330156 0x9dc2e5844b155a 0x1e3c4bc8a5b0332) (w 0x2e8c67381a8842f 0x296c0ca821700a2 0x9dc217883f025a 0x4b61f780a71a82)) (q (w 0x338435e85dd148d 0x1acc1f782770b96 0x4b421786b109aa 0x135449742179a82) (w 0x27241fc42f0d62 0x4ca04ec0f701fa 0x664600809d1126 0x1ac426a8439032a))))) (q (q (q (q (w 0x28bc35e4895885e 0x1afc41f86b9112a 0x1ac426a82170f1e 0x172c1f7812d085e) (w 0x4b60538d4104ee 0x14943c984bd1a31 0x12e44c086d0842f 0xfbe26a85cb0956)) (q (w 0x244410b8a470da5 0x1aa42a082770b96 0x244241fc4d50d9a 0x225621786c909aa) (w 0xf042e583ef1569 0x10bc36486d5041a 0x20fc44a86a90a82 0x150421786c919e2))) (q (q (w 0x34409680110d52 0x3466a082770b96 0x4b6056822318d1 0x35121f7c1cf1639) (w 0x2256217883f995e 0xf2e23b83cb0e49 0x16ca47bc0ad1345 0x5f42f449798f7a)) (q (w 0x9043fa80fd13c2 0x22523fac1cf11c2 0x1fac2d948958f7a 0x34647b80d09347) (w 0x1b4c2a5c54b0c55 0x268c11189110a7a 0x34621680d08c57 0x268e2da84bb1359)))) (q (q (q (w 0xcdc21b85810aad 0x16062ac846d09f2 0x1c4c396854113c5 0x172c35d873f0e42) (w 0x18ba4d6c1b504ee 0x16d42a08ca919da 0x16d45ec89ac94f3 0x1cfa4d6c42f035e)) (q (w 0x1d12556c74b0ada 0x2ad619687330af2 0x1c4c3968ca913c5 0x18ba585c6bb0e7e) (w 0x25e25b3c6f319ea 0x2d9c2ee842f195e 0x172c4d68ce11616 0x10bc0d981b504ee))) (q (q (w 0x2c4a4bcc0d11a82 0xf042ac49ad8f1e 0x10bc3c7883e9617 0x3825b3cab5107f) (w 0x1cb25e3c3890722 0x165a612c73f0af2 0x13e4294833712ee 0x207c11884790576)) (q (w 0x1cc4318881f8782 0x1ef42e585b50dee 0x1d0c40f863292ef 0x16d44bb85790df6) (w 0x1ad240fc7bd0b96 0x15e438f4977932a 0x20fc612881f0e36 0x6cc0da81af16ce))))))) (q (q (q (q (q (q (w 0x207e06889791a82 0x340435d89d10e41 0x20fe0da82770b96 0x8c4121849b132d) (w 0x18b4097847514e6 0x16d426a879b0dde 0x11d4693479b885e 0x29e42ee862312f3)) (q (w 0x6cc0d785b51a8a 0x2c4a4cac42f107e 0x1e6c4ca86b314f2 0x6cc0d78277107e) (w 0x15bc396479b885e 0x2864531483f8e96 0x1bdc31889a3132b 0x15bc4bc863a96cf))) (q (q (w 0x1e6c457883f16ce 0x6cc0da81af0b6a 0x20fc2d9479b885e 0x9dc2e58d0112f3) (w 0x2572631c78f036a 0x1f92637c5b508f2 0x2e1428e82818502 0xf041188c6f0e2a)) (q (w 0x1c6438b862d0802 0x6cc2e584d50e1a 0x1f962da81af18c6 0x26b613b8d4f135a) (w 0xf04337814b12a1 0x1c6c39886311aae 0x31ba5c2c5cb0e66 0x18ec637c5b50462)))) (q (q (q (w 0x26b44578b850ade 0x6cc0d7879b18c6 0x10bc0538d4101a2 0x2af43a3479b903e) (w 0x281c35d87210e5a 0x120c5f149ad99c2 0x35124d6c42f135a 0x2af62178a079a02)) (q (w 0x17e4055805b0265 0x10e404e8b110332 0x1cb455e85750e8e 0x6d44d6878f116a) (w 0x2762e58277035e 0x166448783051a65 0x2f8c0f684b905ca 0x16d43cd809d135b))) (q (q (w 0x3440d780a71a82 0x243a04ec81f085e 0x2f8c0f684b905ca 0x1b3453c8d6d0dae) (w 0x1aa436386d10d92 0x6bc217881f013a 0x350406881b3036a 0x34d45248746813b)) (q (w 0x34043688721107e 0x10bc0da82770b96 0x2dbc10042e5815a 0x2c4a3cdc0ad0446) (w 0x25aa40fc4770f7a 0x1c9c39287230a6e 0x1fd43cd881f0e36 0x2c4a3cdc0ad0b96))))) (q (q (q (q (w 0x2094340881f8fd6 0x9dc657879b0d8e 0x274172842f035e 0x3052340cd4101a2) (w 0x100428e83c10502 0x1c3c38c87150e2e 0xa062e584d50e1a 0x22bc21782771626)) (q (w 0x4b41e580ad1a6a 0x38a28ec0ad1a6a 0x286424085650726 0x13542b7881f0446) (w 0x1b2436686d71346 0x1a0428e86c70c4a 0x9dc21780ad05ca 0x350406881b3035e))) (q (q (w 0x1d1a172c09d014e 0x1c843968d350f2a 0x6d413b8d010da2 0x26c21c9c0ad085e) (w 0x21940e6800f01fe 0x2b4379862f1956 0x225409684768903 0x2b40d987f50902)) (q (w 0x44412862a88ef 0x10bc13b8caf08ee 0x3504068809d05ca 0xe4c4d680a70b96) (w 0x16d404e82e5085e 0x3440d78d410b96 0x834141409d885a 0x1c44256871281a3)))) (q (q (q (w 0x25242368a6085cb 0x1dd40cc80488727 0x1440998b1516e6 0xf7450c8033009a) (w 0x54c31883930776 0x352c33780f719d6 0x15b42f38d43067a 0x172c2da832d0ade)) (q (w 0x20fc6a0824704ee 0x9dc2e58cba8067 0xc2409880e68093 0x3a184c02b0456) (w 0x15c02d875b1a52 0xac115806f00f2 0x25721c9ca19009a 0xc241ef83930316))) (q (q (w 0xc2621785b501ee 0x18ec1848bfd0cf1 0x15e43a285e70092 0x2af445780330e66) (w 0x91c13b85cb0b6a 0x15bc21140339a82 0x1c6c38687210e4e 0x10bc6a082770066)) (q (w 0xcc0da89788067 0x350413b85cb1a02 0x35a46574033885e 0x10bc13b85cb0b66) (w 0x11de5fe866e87bb 0x70431881531339 0x120c531816d0776 0x1bdc2e585b50456)))))) (q (q (q (q (q (w 0x18ea240c2470ade 0x1c2c18440498092 0x15e43a2804904e2 0xf7445784810e66) (w 0x1261238d4104ee 0x1c2c07b839314c5 0xe4e1ee8d408613 0xcb62b78b670659)) (q (w 0xcb431d830904e1 0x1240d781b30726 0x19da019cd410066 0x8343984049868e) (w 0x83438b43098d6a 0xc24141432d8d62 0x9dc1a3c5cb0ade 0x2e0411b8ba48727))) (q (q (w 0x1ccc2bc8745088e 0x318c55e88af0726 0xe4e21782470b6a 0x172c26a832d0505) (w 0x172c2d9842f04ee 0xd1a1eec24704ee 0x3443a84347848e 0x172c1ee83470d82)) (q (w 0x32ba1a3c24704ee 0x26407443dd8fca 0x353c1ee85b28903 0x160228ec2770b96) (w 0x1c6c39883090782 0x6bc2e5851d0ade 0xf746a2451d8b6a 0x1d121eec42f0e66)))) (q (q (q (w 0xf74457857918de 0x6cc28e87330c76 0xcc1c98347035e 0x10bc04e80a71a82) (w 0x219c4ae86b88067 0x1aec23e8a9507be 0x1e3c2da85dd0a82 0x2a541ef895c868f)) (q (w 0x32a4433871f08fa 0x16d41a387210d66 0xd1e12384010f1e 0x1e21c9c7db0e4d) (w 0x1a0c2628307061e 0x8ac665802b0382 0x287c53c43dd8c46 0x1f340a983dd0a82))) (q (q (w 0x10041a3878f048e 0x9dc0198b8f0726 0x10bc04e80a71a82 0xcc69180108067) (w 0x350413b85cb085e 0xd1e2e584768067 0x52c53a43dd84ee 0x19d223bc66b1a5a)) (q (w 0x34bc576814b076a 0x15e42bf82770b96 0x264c339451d8aea 0x14741dd89030296) (w 0x11de50385cb08ee 0x14945bf8cd50b25 0x100c33886750a3a 0x15e42ba847707f6))))) (q (q (q (q (w 0x91c21783dd140e 0x12414143dd84ce 0x9dc2e58bfd0b96 0x11de201886e8093) (w 0x99c12383dd0091 0x99c123834687bb 0x31fc5238674868f 0x19ac26a84830456)) (q (w 0x147613382770b96 0x100c48183bb14c5 0x10bc1a3851d0296 0x91c024434784ee) (w 0x35041ee834704ce 0xeec1da8d048093 0x9dc2e5843b0b96 0x1dec39686730296))) (q (q (w 0x10bc0a58d0118ea 0x9dc2e586bb0ce6 0x8ac63c4347836a 0xf760d785b50906) (w 0x172c335832d1095 0x19bc184884a8a3b 0x99c12382770b96 0x15e467286708b03)) (q (w 0x14740d785cb1242 0xd4622451d84ee 0x25a427b807900ee 0x172c1e086390056) (w 0x14740a584030876 0x10bc2da85cb0b02 0x91c13381af0366 0x19b43ec884a8a3b)))) (q (q (q (w 0x1241a383dd0a3a 0x350413b85cb04ce 0x33aa024c247014e 0x3444369434784ee) (w 0x16cc36688250aea 0xf7626a82770b96 0x172c1ee80d10da9 0x1b24354824704ee)) (q (w 0x339441240d1885e 0x6bc0da86d11242 0x12421786c901a2 0x2746a082770b96) (w 0x11f42b140498066 0x32a2068c22b013b 0x33842ee43dd99c2 0x1243c783dd0d66))) (q (q (w 0xce47b842d0066 0x35aa024c0f51261 0x9dc2d983dd885e 0x172c01987291a82) (w 0x16063948d448a3b 0x19aa2c9c7290b65 0x172c141462b8296 0x8c46664283849e)) (q (w 0x18b42238a9b1346 0x6bc0d98281034a 0x1ac438c832d0506 0x13546578d010dde) (w 0x356a0d2c2770b6a 0x10bc28e81a50e52 0x2332118cd410066 0x1c542ca851d8a36))))))))) (q (q (q (q (q (q (q (q (w 0x3434673870f0d62 0x3502340c5a509aa 0x1cba3bac5cb1a92 0x15dc41286f7042e) (w 0x350434087750afa 0x10bc019822d0022 0xf0445342178462 0x339c38b832d0b2a)) (q (w 0xcb66a285cb09aa 0x172c4c983fb187d 0x34dc2cc46818782 0x18c4340872d0972) (w 0x261c0a581530cde 0x1bdc6a182770b6a 0x1cb425c82328d03 0x1a04119c1af036a))) (q (q (w 0x209437b87310612 0x8c410b832d0afa 0x446a085b5085e 0x340210bc033045a) (w 0x88c2178caf0d06 0x350413b85cb0b26 0x31a2118c2170066 0x2b41418309840e)) (q (w 0x8bc0e38ba48507 0xa0c14081a3088e 0x13546578719049e 0x68e394842f04ee) (w 0xcc6a082310b02 0x5ac487422f842e 0x1654419852f12a6 0x339c6578d010dde)))) (q (q (q (w 0x10bc6a2816b89aa 0x15dc2a5872e8463 0x8c611182310afa 0x8cc39883090d01) (w 0x35142be88250dee 0x10bc056816b0462 0x35042da8217045e 0x5ae019822d0022)) (q (w 0x10bc1ee81a30349 0x1d14200872a8347 0x1ca40d18d48834b 0x68e0198d410b96) (w 0x8340e48cd91535 0x110428d8bac842f 0x128c5548715045f 0x16d423a8953008e))) (q (q (w 0x32bc67385a5045a 0x11e26a86ef1a02 0x61c55982170d61 0x111c672817f0e2a) (w 0x91c11685b50946 0x13546808caf19ce 0x13546a180470e2e 0x11e11680110b96)) (q (w 0x144210bc5b50945 0x34e2118c50f161e 0x85c2c7823110ca 0x15dc412872f088e) (w 0x10bc0238d450afa 0x8b46a0816b0346 0x245a023c42d0066 0x15042ee862319e2))))) (q (q (q (q (w 0x68e1158c7e82d7 0x8c210bc52504f1 0x1ae40cb82eb1656 0x1ad435885251a22) (w 0x168c2d5822d0bba 0x8c6096842f0a82 0x54c31181c102d5 0x5ae2a085b5142a)) (q (w 0x1ae422388e515f9 0x10040b586bb10ce 0xe4c2ee86b5049e 0x4b42a085a30b96) (w 0x23dc3c7416b8462 0xcc116801102d6 0xce21680471a82 0x3542023c0f10b9d))) (q (q (w 0x8c623a816b8b6a 0xbfc119c4790025 0x16d425c8375182e 0x60c0734281888e) (w 0xa0e49786e08307 0x1122023c0ef008d 0x1b9411884750346 0x1b6c47688210b8e)) (q (w 0x15e42d9842f085a 0x10b43e987670dc6 0xcc370842f105e 0x1d9c3b486c281df) (w 0x10bc417842d0fa6 0x2aa400941a38dc2 0x1992196c4750972 0xfec20185970f4e)))) (q (q (q (w 0x1d9c2d943dd8afe 0x10bc417842d0fa6 0x1bac68886e68947 0x1b84251856f0aea) (w 0x10e438e82408a97 0x199407b82671ace 0xcc25144398806 0xcf421c84368947)) (q (w 0x1bac37382810dca 0x2ebc251856f0aea 0x29c0d1854b0dd2 0x1b8421786dd0db6) (w 0xcb2053c0ef0066 0x1b943738231045e 0x23b441085c71a22 0x1b8407780a70b36))) (q (q (w 0x10b421786df0fa6 0x1b82053c0330db6 0x20142d940ef8af2 0x8be2ba86e08347) (w 0x2a12140cc070dc1 0x1402118c23107b6 0x1e0c2d9432d8882 0x4b609680a68873)) (q (w 0x31aa251c4030cc9 0x29c05885b50892 0x8040e784388a03 0x29c3708579015a) (w 0x14e434884d31042 0xcc09686e90dbe 0x10e601986e30a02 0x1b7c29c84d30505)))))) (q (q (q (q (q (w 0x1ba441084391776 0xcc34886e3025a 0x340a141c42f085a 0x200c373882f1042) (w 0x1b0a019c033025a 0x2c4635412d8aee 0xcc22380a70b6a 0x10b4053821f0506)) (q (w 0x2c65dd8d3e8067 0x29c058842f0065 0x29e20b85988067 0x3234369857b0e81) (w 0x9940df89d68163 0x1c8c2b9871e8507 0x14062b987448873 0x7aa058c0b11171))) (q (q (w 0x2c605885dd085a 0x1e8c236889b112d 0x994504454b8452 0x2c4019857382ba) (w 0x1d1429f88288163 0x28e42c0ccaf0d72 0x164e0008caf0162 0x1ac4360854b0d65)) (q (w 0x177429b853f0d7e 0x2c42c08caf0b26 0x32a2058c0330002 0x278c3a0454b885a) (w 0x1af438a854b0e5e 0x321c3a140b18162 0x251a2a5c7450e7e 0x26cc3684581844a)))) (q (q (q (w 0x17ea2c9c6730ef6 0x321c36a867701da 0x170c2e385810b26 0x20540b545938066) (w 0x16f42e3870b165e 0x1c4c643871682d7 0x10b40b5859305d6 0x11242e185c70066)) (q (w 0x171c2e185bd0a96 0x1cb22c9c0330162 0x10b40b58731190e 0x2c42c985c30b8e) (w 0x1d2a0b5c0330892 0x171c3858b2f0462 0x5ac05885730b7a 0x2442058c0330892))) (q (q (w 0x1c420b5c001195e 0x3372118c6c90af6 0x10b455585938452 0x1a722e7c001195e) (w 0x11a416a88ef056e 0xb3c0c4818b02fe 0x57421685b50532 0x2c42e780328bf7)) (q (w 0x1a0611287b68b9f 0x1a0e398853b0d69 0x173a34ec17f08c9 0x164c41b45cf904a) (w 0xcc2e7815d0d02 0x15e439840b18162 0x15cc05845938e86 0x6fc50d40b18066))))) (q (q (q (q (w 0x10b43c789108ae7 0xcc2b98001195e 0x1c762b886ce8b9f 0x173e019815d0b9d) (w 0x173c597815d0ae5 0x337a2b9c0b10066 0x173e002800900ca 0x8406f81090265)) (q (w 0xf7c23482d5003a 0x2a5423e818902fe 0xa5450d85b5085a 0x1b5a16ac0330452) (w 0x9ba3bac57b0ada 0xcc114829505aa 0x16f43a542d58162 0x2c0c24047958b8e))) (q (q (w 0x1e3c0b5437186e2 0x2c42b9879505aa 0x1aa42bd86b882d7 0x1b440cb873e85ab) (w 0x18ec45f86348903 0x10b40b5479b8c66 0x22943ca87b082d7 0x5ac09f816302ce)) (q (w 0x5ae05880330ae6 0xcc0ae86810065 0x1e8e4c18a348ae7 0x2f4c0de818b114a) (w 0x10361f38795081a 0x32bc3e6c7950b65 0x10b4206878f156a 0x15cc0b580010066)))) (q (q (q (w 0x2b410140b18162 0x103614c816b82fe 0x2c43edc15d0436 0x59c3d040b18066) (w 0x1fd619e88be8fcb 0x103240ac17f0405 0x6dc316440d82ba 0x321463d481f8e26)) (q (w 0x1032414c15d018a 0xcc05888291776 0x10363db80328163 0x17ee019895b0bf5) (w 0x1ee22eec8110bb9 0x17742d987298e52 0x6242e7837103aa 0x10b40f5826f161a))) (q (q (w 0x340414c82950162 0x1e5401988290002 0x1ec21b8c5fb081a 0x5741b8440d914a) (w 0x15c43a743718066 0x15ac36945718aee 0x32422b5c5710dae 0x8941b845718a76)) (q (w 0x15c438b43718066 0x1a0c2d945718d62 0x17762b786308b9f 0x112a2fdc1bf07cd) (w 0x112e0cc800f00ca 0x2f4c1f3818b0f45 0xa54132879512aa 0x57458688a5044a))))))) (q (q (q (q (q (q (w 0x17762ee863a8f47 0x1e3c3e68447115d 0x2e042168d010f46 0x57414a82650b6a) (w 0x9942f3844b044a 0x5741678295161a 0x42b980b10b6a 0xdc411289551052)) (q (w 0x14e438b40b18066 0xcc3ed80b086e3 0x293c2cb4033885e 0x195c0a886e48163) (w 0x15d42be86d28897 0x1b342bb872e8ae7 0x15f432245e78ae6 0x14ec3a447a38ca2))) (q (q (w 0x293c67c47b18d76 0x15d432c47b98a4a 0x15f435447cd8ca2 0x205c4cd47db8d6a) (w 0x31fc55948118b6a 0x20ce0bc881788fa 0x1c5a425c4b91501 0x2a0244ac64d079e)) (q (w 0x2c9a44bcd0119ce 0xf3c36a489b8af2 0x18e41e7861c914f 0x10ec21e8895067e) (w 0xcdc19e88b29173 0xf0c55848b38b6a 0x2052466c6cb0c8a 0x86414a82930256)))) (q (q (q (w 0x23de0af894c91cb 0x1c343648b450e2d 0x2446217842d1a86 0x10fc19f8c351845) (w 0x9944a389111172 0x225c10c88f711ca 0x33a244bc033085e 0x86447b889712fa)) (q (w 0x34ac5e44897885e 0x239413288970776 0x225e019842d0432 0x251c47b82651199) (w 0x225c139821911ca 0x225e217842d0066 0x2336327814f0c5d 0x325431e814f0c3d))) (q (q (w 0x8644a388f71223 0x27c244bc033112e 0x15d436186e7039e 0x51433285b30afa) (w 0x14e41e186e1087e 0x1e9a48bc42d0dbe 0x10fc0a286650ed2 0x1ba44598539122e)) (q (w 0x15fc1108187031e 0x1b84217882f0dba 0x1b7c01986470786 0x1da48bc42d112e) (w 0x644101812b0262 0x189c0e088b3030a 0xcdc19e833f0dca 0x11ca0c2c42f0dba))))) (q (q (q (q (w 0x3dc120811b039a 0x14e43dc86e888e7 0x15f42d986df100e 0x4fc2cb84730d86) (w 0x1994370843707f6 0x10bc417843f028a 0x61421686df0786 0x225c0198647122e)) (q (w 0x14e441986e88f73 0x1ee413387a70ed2 0x61421f81450cca 0x10bc417857f122e) (w 0xcc32383c30dc2 0x1e9e21688970dbe 0x1b7a3dccbc50dcd 0x347248bc42d159a))) (q (q (w 0x73401c813300b6 0x3dc120824303f2 0x5140a786650c4e 0xcc3238917027e) (w 0x63c459818d0f06 0xe621786dd030e 0x245e1338ae10cc9 0x61c0c788b30072)) (q (w 0x191c1e1842f0dba 0x1e0c21686df0066 0xf7423986648073 0x10dc09f814507f6) (w 0x191c1e186e1087e 0x245c0c2842d0dbe 0x9cc3c18039030a 0x191c36f83c30f4e)))) (q (q (q (w 0xe6019842d112e 0xf7632e83cf0ea1 0x3082239c8a70c89 0x1e9e21f843b0802) (w 0x19ca44bc4751771 0x5ba453c74b081e 0x5be21d83c7123e 0x245e45c840107b9)) (q (w 0x248632e83c30e4d 0x195a3d3c9170f4d 0x21ba48bc63d18a2 0xf0c390892f97a6) (w 0x220248bc921122e 0x2a8a498c1bd02ca 0x8640bf818b0cf6 0x225419e875e929b))) (q (q (w 0x1eda4adc43b087a 0x25760ac87b78432 0x5ba1b8c3710e19 0x23dc14c818b17ee) (w 0xcc0ac895d0432 0x25a64e7895d885a 0x31744b483bb112d 0x25745e9842d0066)) (q (w 0x1cc429c871a92d7 0x25a448b8bec92f3 0x25ac4ae842d0066 0x4ac6344917885e) (w 0x19340a2866a8257 0x1944200865c92bb 0x1d224b4c3c7029e 0x19ca4b5c7210a72)))))) (q (q (q (q (q (w 0x90a4bec657028a 0x2fdc21b498381ee 0x25a40df818b114a 0x4fc10c88f70532) (w 0xcc216842f122e 0x1c64172858a922f 0x4741c8809a85cb 0x63c4594391822e)) (q (w 0x10bc36e8185030e 0x1b7c20083c3086e 0x1bac323842d0dc2 0xe60198039122e) (w 0x1e820c2c7750e39 0x59442a471d82ca 0x1cfc2bd86d08f43 0x17b4280874e9167))) (q (q (w 0x1dd40c287448a03 0x17b61a488be830b 0x1dd61a481b7117d 0x27ca48bc40110dd) (w 0x1e9c1e3873317ae 0x156c23147a79172 0x1174625499d875e 0x73c10088e1043a)) (q (w 0x2ec06185e888bb 0x9fc01c89989347 0x9fc01c89e6935b 0x1c5419f86369363) (w 0x1b5c0cb8744939f 0x16dc22b8aa293e7 0x21bc3a34a07843a 0x287e29b8748942b)))) (q (q (q (w 0xeda51acd310e2d 0x27fc2874a39859a 0x1fbc22b84530406 0x1c3a523c52518fe) (w 0xfa2524c6c90afa 0x293e1d983b905be 0x138419a82a70eed 0x31042984777859a)) (q (w 0x20544bf48999132 0x298623c8844902b 0xeac4774a63837e 0x27b42338a758042) (w 0x80c5c685630a12 0x29e60bc8ca708fa 0x1cba542c9ed19d1 0x62c2324a958806))) (q (q (w 0x14f42114a9b82f2 0x246e1e1891a9557 0x2af613f80391509 0x197432a88bf0cad) (w 0x26643cd8abd029e 0x80c0608bc9035e 0x29e414c89ed114a 0xe40ac89b102f2)) (q (w 0xf0c390479b84fe 0x27b42064a798cae 0x9fc01c879b1222 0xd24339440d9362) (w 0x219c396479b8c3e 0x2b865f8871e959b 0x1b2a593c0f50fbd 0x1e6a365c6450786))))) (q (q (q (q (w 0x1d2a3cdc43f12a2 0x106e3cd863b0836 0x254631e83c30cd9 0xa62595cbc90835) (w 0x2d1620681591726 0x1b2c490888512a1 0x115c22c8385133a 0x159428d8ab30a66)) (q (w 0xe4551841b0776 0x1124488856b04fe 0x10344d88b45135a 0x1036488879a870b) (w 0x1d443a583490851 0x1036488840d0c76 0x3041db82cd1171 0xf745ea8bc9081e))) (q (q (w 0xe41c2840d0776 0x26c45a2891104fe 0xf7660e800e870b 0x2dc21c2c8f70709) (w 0x115e007840d82fa 0x28da22cc05714f9 0x30409d4533817a 0x108c4ae4565957e)) (q (w 0x286a365c43b12fa 0xacc0c183e102fe 0x30740078831055e 0x4ec01e8a110406) (w 0x60e0ae80ad026e 0x30a405681db0401 0x5740c187c902ba 0x60e13f8039070a)))) (q (q (q (w 0xe165e489b10835 0x20c23cdc06112ad 0x221601e80651522 0x4ea4cec0f5026d) (w 0x22160608137110a 0x13ea0c1c2190305 0x2a643df49ad898a 0x2dc05085f316d6)) (q (w 0x18e4029871694fb 0xce20e80329533 0x2d3a20ec0c11879 0x13644a24ab3815e) (w 0x2b7e26e8ade928b 0x8d2414c8290ecd 0x9cc4b8423584e6 0x11fe005847e92e3))) (q (q (w 0x320a483c397120d 0x109c5204b4584e6 0xd3626f834c9483 0x337a5a7c41f17bd) (w 0x11f44084b6782aa 0x237e0ab88de9023 0x311a5b1c57916c5 0x17243bc4b6f8116)) (q (w 0x161620f858496ff 0x22ea3aec2770eb9 0x10ac3bb48bb8af6 0x159621685648eef) (w 0x17da03fc44d00fd 0x15ec3ac444d83a6 0x69e2d581a68bef 0x15ca3acc4d51301)))))))) (q (q (q (q (q (q (q (w 0x9dc27f4981963e 0x2c7e26a807c89ff 0x20ca5c2c27d1941 0x170c2ab48338442) (w 0x2e9626a81a89727 0x1752445c2751115 0x134c42b45d58b7a 0x2b7620f8adc975b)) (q (w 0x22822a4c59d0a91 0x170c2a648a1990e 0xc5622883148a9b 0x1eaa20fc41f145d) (w 0x1eae0ae8451885a 0x11fa2d8c5b11051 0x9cc647447f801a 0x109e213889a9053))) (q (q (w 0x1d6244dc2731175 0x171427f47598b92 0x22ee49e80c489ff 0x222a49ec27319e5) (w 0x16b42a4488b8b8a 0xd7615b835c8a93 0x1f8c09b807b0275 0x904091845c80f7)) (q (w 0x73c626828d0b6e 0x9fc01c818318e2 0x56409f841a88bb 0x11740ae8bc902be) (w 0x2f4618441b9362 0x4dc0568b2a88bb 0x5be4d8816e945f 0x5430783c10f65)))) (q (q (q (w 0x4ec0b783bb01ce 0x3fc07e8385015a 0x60c13f8039145e 0x90a073c41b1362) (w 0x98c09c816f9406 0x5442f438581ee 0x4dc09d80ff1926 0x39c48880ad0fda)) (q (w 0x60c13f8039070a 0x62c14c40e78836 0x39e20d80e71546 0x15c0568bc914f9) (w 0x217e2998139026e 0x17e43e083950be5 0x3fc07e860f0c2a 0x2f4c299850110be))) (q (q (w 0x253414c4385870a 0xe40738385072b 0x106c4d8818304fe 0x313413f80391332) (w 0x1e9a073c2190306 0x178c60e800f00c2 0x57c09f839708fe 0x30410081cd02ba)) (q (w 0x4945a58906870b 0x7341c2841b8182 0x281c06082030402 0x178a1c2c0c10406) (w 0x8641c2416f82de 0x39c0c1827f0072 0x294400e8b38870b 0xe41c2807a8a03))))) (q (q (q (q (w 0x39c060818304fe 0x73c10c820080f7 0x60c07380c100f6 0x2e8c24b85b680f7) (w 0x9fc01c84310506 0x187a073c07b04ca 0x247c0c1c6310806 0x2052141c43b0ef6)) (q (w 0x25fc07381238246 0x130c05340e780f6 0xabc15a8b710332 0x158c2b3852b07c6) (w 0x994218817f0316 0x321c4bf815d02b2 0x86403d80e70246 0x29c10c8294814f))) (q (q (w 0xa0a053c07b04ca 0x4fc13f803913ce 0x5745e4815f02b2 0x251c0de828281cf) (w 0x48e03d80e70532 0x38c01e80830201 0x2f2405681370276 0x9fc01c81230776)) (q (w 0x1ec4a380e7014e 0x2f240568ac081c7 0x76a091c2990776 0x2b409b81fd0106) (w 0x5fc0c489110fae 0x38c14c8947037a 0x39c03d827f0072 0x53c32240e3814e)))) (q (q (q (w 0x86407142838c4a 0x38e13f803913ce 0x29c071821d0f69 0x57c09f8a84814f) (w 0x18e2071c27f0072 0x291a1c2c62f0a72 0x16dc07384c3843a 0x9fc01c807b014e)) (q (w 0x2f2410d812281cf 0x1e9e0de8bd08247 0x251c14c816b1221 0x217e452843682d7) (w 0x48c55e821902d5 0xa5a091c07b01ce 0x279c091416b89de 0x39c3d3827f0072))) (q (q (w 0xe405385b70986 0x2312053c07b04fe 0x165c185816f173a 0x99406088991746) (w 0x3f40be883081cf 0x23842ec82410086 0x30413280e7039e 0xd7c5a78bd681cf)) (q (w 0xeec5ea84730766 0x9fc01c80e701c6 0x56405380c100f6 0x9fc01c899902ba) (w 0x38e13f803913ce 0x24b2073c0c11029 0x23c04985e30652 0x39c0ed80050012)))))) (q (q (q (q (q (w 0x874100839708fe 0x16da073c15f0182 0x38c10e80e7148e 0x29c03d827f0072) (w 0x30cc60e883081c7 0x30409b813b007a 0x29c071821901cf 0x313a053c27f0072)) (q (w 0x15ec32240e3836e 0x15f431841238caa 0xaa4287416f8c4a 0x130e05e88868653) (w 0xb0a277c08d0a31 0x56413747a7814e 0x197c60c869a84df 0x3a40ac6a30d4e))) (q (q (w 0x20543524899839a 0x1e9e4f387a6902b 0x253615282b31349 0x31ea4d2c349078d) (w 0x161431249b1814e 0x4dc4df81008b0b 0x281e22d83b8937f 0x1452507c03d141d)) (q (w 0x7441dc845f0a6a 0x2fbc1b78bab14de 0x4dc09d803d141e 0x31da29ac3970182) (w 0x5f45ee4a0f848e 0x3d409d8bef14a2 0x3040738c29026e 0xbc415d4a2f872e)))) (q (q (q (w 0x14d65178534948f 0x275a517c8f51351 0x15dc36849d784ca 0x1d241e0872094fb) (w 0x2a8e2bb86d4950b 0x275a55ec4030e61 0x9941f787a71332 0x279c4d887a71332)) (q (w 0x1e9e0e68c6687df 0x25324ebc20501cd 0x293a4a6c2af0552 0x74405d85130716) (w 0x304205dc36f14de 0x53c3134a4f842a 0x1b0c0a886449583 0x2ce60ab8a9c9657))) (q (q (w 0x2d2e33988df0c69 0x19925d7c15b0fd9 0x2bfc0b44bb9978a 0x4f409b8057007e) (w 0x2f461338cbe95ff 0x90259acb350489 0x15d43874bd59132 0xd546084bdd8e2a)) (q (w 0x3f407b860286ab 0xcc25f8c0ff17bf 0x16602c82f309be 0x1efa5fecac10c8d) (w 0x1b8260cc7c50afa 0xecc0084c318afa 0x1cb2619c3bb0782 0x11dc3364c358afa))))) (q (q (q (q (w 0x144a61ec70d0e36 0x58408b4c3f86d6 0x10fc27282889883 0x25364a6800e89cb) (w 0x1b22618cc310d85 0x128c3704c478aee 0x139627285b28947 0x1b72627c26717a9)) (q (w 0x277637186e113ba 0x1cc261acc350da1 0x30e262ec6d50afa 0xcdc1b34c6382aa) (w 0x1004127854886cf 0x2e1e5c387268a93 0x18c24a6c94d0f65 0x23c61549bb9376))) (q (q (w 0xc8e19182f49857 0x319e0a981510c39 0x2ecc07f814b17bd 0x1661a8805897bf) (w 0x1052635c14b0c05 0x5243134c6f91ea 0x334a2a3c5470cca 0x1dc46524c758e52)) (q (w 0x140263cc2850ee3 0x14a461f4501800a 0x7441b78518987f 0xaa415283ae9903) (w 0x17a45ff800e9907 0x29960308a6497ff 0x2a341d885e916a1 0x268c50b42cd859a)))) (q (q (q (w 0x13a24d1c4490bd2 0x3fc3fb44e9836a 0x22123fbc907039e 0xbcc16648858aca) (w 0xb3626f87730656 0x1b043118b3f0d51 0x1a9407187488ee7 0x1c5c3a887430c72)) (q (w 0x285e05f8a36920f 0x195a51bc0b914ed 0x221a53bc635029a 0x2b4c1444a8d8156) (w 0x323e1238b36967f 0x324e07e80ff0bf1 0xaea538c0bf14e1 0x28c4144c958dfe))) (q (q (w 0xaa40068b3c9943 0x93c4334ca58556 0x2fc03188f09957 0x32ce25c8c1691e3) (w 0x1aaa65dc53b0d71 0x109c399487990f2 0x1cfa665c7450e32 0x1b52666c78b099a)) (q (w 0x2b34395488b9116 0x334e0cb8ba4959b 0x335600e8019076d 0x33662dc85bb0e91) (w 0x10ea66fc53b13c5 0x18b43268895029e 0x23b421e4ce190fe 0x33a643f813f02b2))))))) (q (q (q (q (w 0x33b636e824f05c9 0x54c3164cf191da 0x54c3194cf38dba 0x340e43f843c99eb) (w 0x229463d881f117d 0x1c44389883511be 0x21fc4d94d0590fe 0x54c5e086329367)) (q (w 0x31ec3c886e30c2a 0x4dc02880f501e6 0x21fc09f80af0276 0x2d0e5a186e09a1b) (w 0x346637181510ca9 0x2b3268ec87f0875 0x1d2a566c6e1049e 0x1e5421d4d239326))) (q (q (w 0x32ec3a14d2590fe 0x288651086709977 0x349e15a82b70829 0x192694c4d914bd) (w 0x2f0430a4d2b99aa 0x33d40a888df0caa 0x2ec643f8bb09a5b 0x34aa697c8050395)) (q (w 0x2bc09b813b01ea 0x55407a8c389a57 0xf3c4ec86471062 0x9cc69780c10876) (w 0x134437488ed085a 0x278a418c87f0dc2 0x55469549d9900a 0x326c31d4d2b885a)))) (q (w 0x308643f87191842 0x326e36e84d10dc5 0x34be39584d10e1d 0xda4223830b18dd) (w 0x18df 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6308741166),(8,117660630597718),(9,1139543212648366288),(23,954875284208885897),(24,8744238626131537256495),(25,1826969),(28,8228072085981321756719),(35,122407096840672632358789126),(36,707149264204210315),(44,8892389111500119351435),(61,9298028308491601166383),(62,4058639516323945988113),(63,4427691495237074911266),(78,16712106168),(83,869295341987151919),(88,76473745668169972097417368),(89,999917878961709191),(90,8191327264457341984921),(93,74962366933644158732271763),(98,102816552321087),(104,16712106137),(113,4612194984014454841361),(114,576529477887721504),(115,999917327125766304),(119,105561371533376),(144,76472675527300427052908684),(145,1053944577587634200),(149,122607896027297),(150,864793391291850816),(160,9335174031211019190460),(181,8892407134144026869920),(182,623997044324505297010971574448),(183,102264246067216),(184,1819509228529090594),(186,23757471843),(193,85771571404816),(194,138554170097787),(209,5030513005691547559612610664464446),(210,138554169442397),(211,309520977762821076142776508458),(220,18777373889419200718953653516160606242),(229,563014831990071358),(238,1121502422705299616),(241,37783433282878050847334432),(245,117660227911766),(246,1139543212648169648),(258,14429921343),(265,963872585577275478),(267,1139547611231822008),(279,105561371598912),(280,1053955574985613390),(281,139104396075216),(282,549471593488007194),(298,38690090632502035968614432),(300,15089999657227778498594),(304,307039355139028688265558638620),(309,9335151500565276999836),(311,1135013221654544545),(313,516155),(316,136905574195384),(317,8781668110263102259334),(320,7084067686645966045206),(321,837753103238774817),(325,8191228170421394473114),(342,1121529913650372809),(351,531472590087725078),(353,138554572808238),(355,136904365957321),(358,71032583229623922027258050),(359,828750302836629639),(362,1053944579600900150),(363,121503618818080),(368,130857051955366),(370,5111761502068839011908662646652988),(374,6715335503443319767094),(376,999917878962176201),(378,113263389532298),(379,128656686538890),(388,12282150969),(394,174245177351918909838624457204208132227138),(395,133606435258566),(401,941364485930737802),(403,113809990828177),(404,134156727894211),(405,118211460325578),(406,68611041800172726217302071),(407,1085495067505451184),(410,118211393175694),(417,1135012665119735840),(418,2028461339989285086507948331778065),(419,292766964349526048),(421,133606636609734),(422,8670969627573977489550),(425,1085484072456175761),(426,55314481242003827188949024),(429,131955422773392),(430,117112015798416),(432,2028466291749516060052333485178886),(433,101167351947411),(435,40047820886123415834520529503980355609),(436,8966180598542350532802),(438,6789199044230358679700),(440,1117010369157455950),(441,133055135768722),(442,133606502392010),(444,1116992773615968284),(445,1139544311555875029),(450,1117010364996706320),(451,131953610063935),(456,56825417187140972361957516),(457,1135024766056366199),(458,76171513983567890132426912),(462,4353827965996922167366),(464,531473140380385302),(466,75264598406563314047271062),(470,563017029738184778),(472,67103352950434546278785162),(474,139104933011672),(483,138548129538064),(485,136355683942519),(488,2434136767347830231678982132613144),(494,7158165463545855205514),(498,136354006220952),(499,12953452697),(503,9150584965792367902814),(505,62128313196576),(508,16241369211),(515,38690238463189494776160333),(518,873799495061684359),(524,16913244316),(525,4908892834447809662257727370649746),(526,118209782366271),(527,4722911481653858361406),(528,47834259185689),(529,549504033309188158),(530,517963990832963654),(531,481935743771074586),(532,544987237864570912),(536,1139516821147566234),(540,1089999767046414422),(545,1621356895795740719),(546,117659958689855),(548,16242262243),(549,1080969473886650401),(550,1099011915446182035),(551,118761685827734),(552,118208238657678),(555,873799495061749898),(556,999910728445075595),(558,106664910053514),(560,118761685926041),(567,6825871803763126665248),(568,66528238559257),(569,1116994972370542650),(571,508956790973792285),(575,13087727702),(576,8855491099955487432747),(579,133051376877661),(582,999917878961684615),(583,138555109081181),(585,977381183086575648),(586,5719040153687721467986),(588,62129655578703),(591,131406874632330),(593,105563586011200),(599,8929066404872709161106),(601,1080977172481056822),(602,113810192121995),(603,307042076882518952194087419938),(609,113811735707783),(626,21270122678718304364390731042414592032),(628,38689795687284131567771695),(631,1094498966211584147),(632,8191327264457945694343),(639,4464404830053214715921),(640,8929224049000266719367),(641,4353954082180255375410),(651,100065222320144),(654,606627495841284146276619214903),(655,680106771759169623),(656,297140974715023048830643175458),(657,9335137998014409965762),(662,851247403742150682),(663,1117027414004564156),(665,999899733328797831),(666,623996742166765302708092461216),(673,15053083661530871545910),(675,105563586428961),(676,37783396511001387219771424),(677,8633945489401927565418),(678,309521886523441827242746544208),(679,16174932113),(681,15973810371),(690,968374535937212561),(693,138554706968699),(696,614080525880423112216727371838),(697,133053390217307),(704,139101174210713),(706,56220363837385566910365728),(712,1103503417627091100),(713,136355146326136),(723,553993337540182041),(728,12215066687),(742,9298280541963685699792),(743,614073270333257064481047658558),(744,1058470721364090935),(745,1842027226665943074),(746,68727262109756),(747,80273610948654),(748,1094478076094898346),(749,9298023807094353002650),(750,138548129783824),(751,999887088542490771),(752,1085495067505197165),(753,118209782169742),(754,1121496924475826326),(755,16241868923),(756,124804368777350),(757,136355885326525),(758,563012083009323025),(759,14942313105852063088706),(760,80273610948675),(761,1089951383434608754),(762,15052993570294320398402),(763,4722897966455855734831),(764,1080944184179867760),(765,16174817433),(766,1053945679448522923),(767,76171182144862937689981130),(768,130857051824311),(769,702641815480746012),(771,8855491055973680406560),(773,1135039612953764041),(774,1139543212648169673),(775,1116972981198831736),(776,15973671119),(777,1427417854162581457445396562946634865632149570),(778,1053922586415644778),(779,657604719695413264),(780,292766965087731744),(781,62127709175822),(789,927827290380312609),(820,68725584363552),(829,1094477526137757862),(832,132504104468633),(833,136351656632410),(842,121501940965408),(846,130857454813361),(869,326705303029424657140298002604198208405566),(910,1085473625417687185),(916,16912957563),(937,105562780868657),(938,495439944778072134),(939,62127709175878),(940,508966136822898735),(941,121510599205058),(942,4722659247634904252433),(943,1117024659184681049),(944,316946804609817446646217383953),(945,563001635836788765),(946,977399330331181209),(947,12886392895),(948,38689980154717171209453627),(949,100617260687510),(950,12282380438),(951,130857723322563),(952,55313890820063541456216090),(953,623978001565707162109170073632),(954,563012083009314833),(955,977399330868158606),(956,38689795484596856347287584),(957,131951865233501),(958,999887088743768206),(959,8855139778499468304443),(960,508958440845156369),(961,12886425663),(962,12483256427),(963,105565600006207),(964,4243165518152532975642),(965,131955220668523),(966,136351656632407),(967,136353804632183),(968,481917598943272974),(969,1139547611231781052),(970,16913399937),(971,37782879889577884168896591),(972,316949224232560298457716695088),(973,118211392749707),(974,8965991420966902775942),(975,47833453879321),(976,1085473625686122641),(977,102264782938136),(978,1139547611231568050),(979,968376736571383955),(980,1121530463808848073),(981,118210453250190),(982,999917325514915993),(983,105565330817087),(984,1117024661198004336),(985,963850593868234838),(986,133053390717111),(987,132504104657056),(988,599221010811164825022881832986),(989,105565599572026),(990,16242262139),(991,80273610948698),(992,1134987379708313724),(993,864771402066083904),(994,837749804301860922),(995,837755852756664378),(996,9298028310144627245212),(997,657604169670803534),(998,133051108515864),(999,1135043459901522039),(1000,1117005969500332110),(1001,963875885588340800),(1002,819735405792378934),(1003,869295343665315976),(1004,9150548936445525671993),(1005,102266796204086),(1006,1117010367546597430),(1007,999912927468404875),(1008,1135012671428460607),(1009,118210050654355),(1010,1085473625417654417),(1011,508963937866612783),(1012,864791193677455376),(1013,1117010367815278650),(1014,999901932352118931),(1015,1139547611231617208),(1016,8191327264456335310998),(1017,1139516821147631770),(1018,563012083009577008),(1019,8966085996559346000006),(1020,1139516821147680928),(1021,864771402401169472),(1022,102814740168794),(1023,1094478076094898330),(1024,122060220686486),(1025,1117025761380720704),(1026,1116998272918937664),(1027,1089988770453708864),(1028,1818735),(1029,1139547611231699122),(1030,133606502391978),(1031,616549754653358691810852618290),(1032,136904366088407),(1033,136352327803005),(1034,9298276038908578332718),(1035,9335173999871179284646),(1036,1139547611231748312),(1037,136352327802993),(1038,1121524414682103894),(1039,8855364976073895190575),(1040,16644571265),(1041,136351656714294),(1042,15704998011),(1043,1134992872366907451),(1044,517946396499173398),(1045,1089976668779077696),(1046,927847083804196911),(1047,113262583472192),(1048,188591442939134203295060293997757491482839042687983648),(1049,139104932544695),(1050,927821796849270862),(1051,16644964481),(1052,1085498366644265136),(1053,16108044399),(1054,5111761478491907553588130760482848),(1055,138554572234864),(1056,999913480378237063),(1057,517946946456313882),(1058,9298244511517399384240),(1059,9298244511517398999216),(1060,999917325313589401),(1061,139104396075201),(1062,4722911483303528169497),(1063,122060287959175),(1064,999887088743792787),(1065,38689795687284129957011473),(1066,1085473625686147217),(1067,33249407921889691792883726),(1068,1053945129088532618),(1069,842258352066740240),(1070,6530642832140206915598),(1071,72543149884024840212152408),(1072,51685637364989677113843726),(1073,4722875450107925757969),(1074,12282175623),(1075,563012083009683516),(1076,71939277558301695017074823),(1077,70730056302506427810496560),(1078,7711315545692685828144),(1079,62128581632032),(1080,6604465837232668205078),(1081,6973445756352803045408),(1082,589327770314104860232867307542),(1083,4888650045273050192476414616731680),(1084,9150449851754151936057),(1085,1117021362931564587),(1086,1121502422705299632),(1087,95),(1088,136902151110816),(1089,1085484072456282306),(1090,8191322743262978130054),(1091,113810192121991),(1092,1071985919098314891),(1093,74960263297668294092652576),(1094,9335174031211018813622),(1095,42041297813759992265004813484311380000),(1096,38689795687281930933903407),(1097,5276264235128024588330),(1098,1117005967486820430),(1099,1121528812863496375),(1100,7158178974346951868550),(1101,481918149437308975),(1102,132504104698039),(1103,7121163868116389822600),(1104,9187564047072457400504),(1105,6973445756352802979872),(1106,131955220938833),(1107,1135039057962598493),(1108,35666521691354353029759001),(1109,9298248997517256466510),(1110,1139544860908855483),(1111,16913416315),(1112,8744553898448700424272),(1113,1080992565912625264),(1114,131951059542065),(1115,1080943079768596527),(1116,614080524773717556881561190432),(1117,102816753827903),(1118,1139544862251368636),(1119,563012083009585200),(1120,7084252354570109820987),(1121,999917328870465671),(1122,8191349782456284315798),(1123,8929061901822569136274),(1124,7084387452663326171179),(1125,9298280542513307254996),(1126,963853892805378081),(1127,136903694032953),(1128,136903694680241),(1129,133053390708871),(1130,563012083009781839),(1131,684627416971264024),(1132,7674714817361918148748),(1133,936854835097075851),(1134,12953551008),(1135,122056327962763),(1136,1094477526070509718),(1137,1094477526070542490),(1138,122608500048055),(1139,1085498367650955449),(1140,1139547611231781084),(1141,133056477839526),(1142,16913006721),(1143,977398780709625990),(1144,118211392782471),(1145,8191322754810400415879),(1146,133605831188693),(1147,12953518225),(1148,4538191809097368862745),(1149,16712106200),(1150,1094498968359362743),(1151,4612231017211601076286),(1152,4612235522460495888446),(1153,423388948413816864),(1154,130855911104678),(1155,76171477301774765199065208),(1156,4464404833902378024992),(1157,36876296263881448235851818),(1158,36876591438814822623879230),(1159,9335115465721481019580),(1160,85772108693537),(1161,4612194984015730270287),(1162,1121528814340014256),(1163,563012081935835168),(1164,869298094457725081),(1165,3210089287832788213777),(1166,118211594543254),(1167,508958440845213713),(1168,1135024764043100249),(1169,999883239983292558),(1170,1099011914909311159),(1171,1121518367435989142),(1172,136905574195416),(1173,15973761222),(1174,549707644280561925062374015110),(1175,1134992875588280352),(1176,136902150955153),(1177,604188189162971132675796426774),(1178,4058707078016749674510),(1179,109413756493959),(1180,864774697312247872),(1181,73451025250231382111993990),(1182,35738087718941),(1183,73450914385104509913620614),(1184,8966176068551893532811),(1185,9298231000168224358535),(1186,16175087799),(1187,139101174431901),(1188,4722875446807511826479),(1189,576529477887787040),(1190,74961591994714741292449878),(1191,534855082416361340200658010191),(1192,963856092365529116),(1193,136905372827856),(1194,869297544769020057),(1195,118211392749710),(1196,576509136184401952),(1197,614090802635468669987196731424),(1198,927827295346475041),(1199,15772401871),(1200,138554908754137),(1201,458091013175300982749267083404),(1202,292768064666533913),(1203,562985691509096473),(1204,1134990678645514273),(1205,1117024663345487984),(1206,725149915059814488),(1207,122056126611489),(1208,562999985160208413),(1209,65289410570967669760229521),(1210,4722789871818059030553),(1211,128655075270710),(1212,136353804116058),(1213,4722911482202070376473),(1214,1080949682677350433),(1215,1139516821147680944),(1216,73146948769602194700722267),(1217,103366643761309),(1218,995414823251197984),(1219,292768064398032928),(1220,549489738181656650),(1221,531473140380483654),(1222,797205861105492048),(1223,16175161566),(1224,1071984268556034183),(1225,4722875441310759321679),(1226,1121528812058198169),(1227,71939646574251814482936002),(1228,1925342),(1229,136905171419352),(1230,999887088743792779),(1231,136905171419319),(1232,423388948413816857),(1233,579424553117143850369313489030),(1234,1134986278518628433),(1235,1053955574717079606),(1236,9298276039463033012434),(1237,38688024583653881836445721),(1238,76171219020335036124201136),(1239,873778601790660746),(1240,869296994945859678),(1241,414381198463688733),(1242,12482764855),(1243,1085496717980852429),(1244,50033685176349),(1245,113259362074705),(1246,869297544366366874),(1247,72241508914100322320957586),(1248,67102983740807103183405190),(1249,118761685926095),(1250,544971293200973849),(1251,1121515618656944322),(1252,38688024583651132520529945),(1253,1121530462130938039),(1254,16712106167),(1255,1089984369185931345),(1256,38690127728669760617431095),(1257,36876185524866912287866959),(1258,7896026202252887867535),(1259,999917327058468927),(1260,5030513005691547492048169886810174),(1261,562985691509030944),(1262,579418205149367337196844482586),(1263,626472924366164548418442690754),(1264,1094498968627724434),(1265,4722897966455654572094),(1266,15638225118),(1267,1974494),(1268,38690127764705704931876926),(1269,76171219038350535755956428),(1270,1818831),(1271,508957339655839761),(1272,103366643826845),(1273,9298212957725321977899),(1274,8670987650219026014347),(1275,132506319511753),(1276,1121529914053034197),(1277,8191345248616529952907),(1278,124806851911818),(1279,14564352151),(1280,101167351906439),(1281,15704875151),(1282,8634076128429630292122),(1283,8818566106408799584406),(1284,106115489857689),(1285,8966135545502237212850),(1286,71939646574253464287297730),(1287,851247403742085146),(1288,133603012305043),(1289,1139540462862344379),(1290,8929305058264329347104),(1291,999917325514842247),(1292,1121515617918664857),(1293,1121502421899804825),(1294,16175055055),(1295,1117024656970113136),(1296,579403090403656071765643903035),(1297,563016481593065532),(1298,1139547611097555160),(1299,100615448510510),(1300,1139544860908806301),(1301,423388948413816861),(1302,4612231017210057261081),(1303,9298276039463033086162),(1304,16309379270),(1305,1085498367919333552),(1306,1117025762320244814),(1307,1094496769738989715),(1308,999917878962151574),(1309,121509726724252),(1310,9187523508080217874633),(1311,4612235521361185693756),(1312,481935193277063238),(1313,1139532215182966941),(1314,38688024583651682276286481),(1315,67103352950442243934224578),(1316,113262180917326),(1317,9335151511563212128460),(1318,1139516821147631786),(1319,4464621008332886638617),(1320,999917328870269063),(1321,9335169527061367455956),(1322,968386083359834265),(1323,132507124990160),(1324,7785075489943191248922),(1325,1089974476467519658),(1326,626471715514154437430172147894),(1327,1949911),(1328,1135039613222338736),(1329,1135039613222338753),(1330,8781708647057929658507),(1331,842273746773524627),(1332,136904768684215),(1333,16711876791),(1334,1925335),(1335,8966117537701804040339),(1336,999917878961766535),(1337,136905372827824),(1338,119310837670039),(1339,8855121781696299016225),(1340,1080981568514555993),(1341,977398780709626007),(1342,1080966173405634672),(1343,106115489988765),(1344,16175169729),(1345,38690090857706758429335614),(1346,1117024663345430617),(1347,136905573990601),(1348,6604483882421463040082),(1349,133055471313042),(1350,113810192146567),(1351,1761487),(1352,118211392790675),(1353,75264192524147749270519960),(1354,133048558133277),(1355,1121515067424571552),(1356,9150512881256066572303),(1357,130857051807921),(1358,999899733328871571),(1359,1116941641694167065),(1360,1085498367650955457),(1361,1116994970424639603),(1362,4243165518152532975645),(1363,1121523865128444088),(1364,76473745668182069678317762),(1365,4501523530070524289086),(1366,1135039063197180016),(1367,136904768684225),(1368,7600896313670597541946),(1369,118207634554904),(1370,16913350779),(1371,106115490054301),(1372,50583440990233),(1373,999899733328863374),(1374,136347495669789),(1375,968374534997680271),(1376,864770297587572761),(1377,999912927468372113),(1378,1139547607875936432),(1379,117653717237785),(1380,819741454247182390),(1381,6309281903255759478798),(1382,72544183117864100659150907),(1383,563001636373930013),(1384,1139544862318485692),(1385,1116992773347090489),(1386,8855256858896579870752),(1387,2454451369739659004851612786483232),(1388,35737819283481),(1389,136905574121665),(1390,576510785451458589),(1391,133606435012778),(1392,1053959970750283865),(1393,100063947497526),(1394,576508586428203033),(1395,1058448728715903115),(1396,684615868742893592),(1397,837769594638655542),(1398,38689795484596856615723040),(1399,4169256924873861890073),(1400,4722659249284574347289),(1401,122105197422654854925770786),(1402,128655411208347),(1403,1094492920843780243),(1404,544999330814558233),(1405,12214722614),(1406,1121530463943221474),(1407,626464762345783013125536268427),(1408,133606435135701),(1409,119311374639250),(1410,1925327),(1411,113261912383542),(1412,842273196279382070),(1413,4722911483302723117112),(1414,106113610752145),(1415,116010960470195),(1416,1094478076094660755),(1417,4501537039220608606270),(1418,936836693155233932),(1419,8597119583838905966732),(1420,133606435135689),(1421,106115221553297),(1422,128655478448306),(1423,355820107844632593),(1424,103366643761299),(1425,819733754846781494),(1426,122058005364790),(1427,999912927468429451),(1428,574472489842630757337639804942),(1429,864793393237540897),(1430,508963937799643153),(1431,16913465473),(1432,36876296263881447094837295),(1433,453136230334535913870138818642),(1434,463043377573797680209449050126),(1435,38688024583653881769361433),(1436,8191178613780848468113),(1437,873796744135131270),(1438,8966135548799832473746),(1439,614073271218727776875710906400),(1440,6161743979463571816470),(1441,105563317551137),(1442,481918149437243418),(1443,71633577687616884580941841),(1444,8781708649256550088842),(1445,8855437030921435578384),(1446,1071976021816295590),(1447,50033282474013),(1448,124259244040358),(1449,41210408780411559450621062945066844192),(1450,968390481809039554),(1451,15168364751),(1452,8929224049003488002194),(1453,601709890642780653209114591366),(1454,1139544860371943580),(1455,626471413319534461378024931483),(1456,136905372663992),(1457,481939042305957930),(1458,927827290380263451),(1459,86321931640974),(1460,34156212980577554080808974),(1461,100615448510550),(1462,963870386017198219),(1463,103366643605651),(1464,873799495061913738),(1465,84122774093914),(1466,13960339591),(1467,38688024583653881232490513),(1468,999887088743727243),(1469,9187564047075276095689),(1470,1121528814205788361),(1471,4169256928722756689952),(1472,9298240007917839073450),(1473,136905574121649),(1474,4464621008333423632416),(1475,1135040161366630486),(1476,507950),(1477,105563317329944),(1478,1121502422369714342),(1479,117659958960218),(1480,102266795933759),(1481,545000433883217976),(1482,414374600655503377),(1483,100061799694365),(1484,4501523518525920698394),(1485,103366643761291),(1486,133055739748507),(1487,9150404799260976144438),(1488,4612194984015260295197),(1489,1139547061408858300),(1490,2914864813214439653390),(1491,999901931882307726),(1492,864749957629435968),(1493,999899733731573907),(1494,3947882487389488463886),(1495,999901931882307729),(1496,576511335140163601),(1497,864793943195304000),(1498,864782948078452799),(1499,896281202939060246),(1500,475416127435712008451416121370),(1501,12416393279),(1502,1094505567106941094),(1503,1094505567107219622),(1504,122056059527303),(1505,12214550591),(1506,4243161012352271491098),(1507,8154420235271450837128),(1508,136353804386393),(1509,117657945710681),(1510,2810217878390610458066540088819204722218237977),(1511,85772107890721),(1512,9335052407079487930525),(1513,16912711773),(1514,58639839069354975732777094),(1515,136349643128921),(1516,9298280541963954241712),(1517,132505715417264),(1518,133054732394574),(1519,864793943195303969),(1520,544997683627237393),(1521,1139543212648366256),(1522,8191322743262038540422),(1523,999917325514940563),(1524,15973228699),(1525,9298212923638247186507),(1526,963883580156223566),(1527,8191029988944757440598),(1528,102814740168732),(1529,1089954680358510679),(1530,38689795687284129957158929),(1531,1044952773643403353),(1532,963875885588070463),(1533,9297978718315480530976),(1534,864774701003046945),(1535,130851682730118),(1536,84122774093878),(1537,119311374590104),(1538,12953264273),(1539,517963990832963606),(1540,4612235521359776063517),(1541,16617053857906804223007045228454862882),(1542,4058765635258407272490),(1543,4058576456583313965070),(1544,508942495779250208),(1545,4888650045273050160951217225138208),(1546,576511335945928736),(1547,8781713157805590560972),(1548,837749804301860987),(1549,102265051635847),(1550,101167351849095),(1551,1974479),(1552,76169927342866529786609711),(1553,927827294809628700),(1554,131957099815024),(1555,1004408832125173911),(1556,999899733328896147),(1557,133605830647955),(1558,576522880616620064),(1559,864776894657339417),(1560,105565599522880),(1561,67103131485916270311710809),(1562,131953878589552),(1563,1099011914909589718),(1564,999899733328871577),(1565,9298249001915302977622),(1566,7896134290840417386528),(1567,1139544310817661106),(1568,56825306493165181198278796),(1569,36876296268389995665547306),(1570,130302598029450),(1571,927843786075037774),(1572,9335137998014611202235),(1573,9298276039463032807607),(1574,133603213639863),(1575,626456299680560257235109888134),(1576,563012081130143773),(1577,4612194984015327404061),(1578,4722789871817522159645),(1579,129758144315562),(1580,851249056633938012),(1581,1094477526137757831),(1582,136351925100664),(1583,4464630029828476837910),(1584,136903225057464),(1585,999899733127544985),(1586,842270998262898835),(1587,83572547919905),(1588,12349530262),(1589,5756041752418271633441),(1590,76473450376141908490027165),(1591,9298253517066514055362),(1592,138555177189569),(1593,819743103312715800),(1594,76169189401042688831897659),(1595,549472143847800858),(1596,30409133081970023036149760904057323546),(1597,12483018798),(1598,8006841801074392891543),(1599,1139547611231748280),(1600,1094498968694874259),(1601,122060287959235),(1602,102266795712559),(1603,139104932995265),(1604,1139544861982597307),(1605,517963990765346838),(1606,128655343706227),(1607,57126467636042162480873497),(1608,4501550554418611208254),(1609,1080966725309087856),(1610,1080980472493310064),(1611,70374918914128),(1612,66526628151321),(1613,1053955575388168256),(1614,576527830432464958),(1615,132506722255014),(1616,4243142982560129671193),(1617,106115489988753),(1618,133603750527158),(1619,16711876801),(1620,133055269232695),(1621,4612194984015327404091),(1622,1080969473349263407),(1623,128656685785135),(1624,136355549028417),(1625,76473450493254742402777292),(1626,1099011913835569335),(1627,3468402267055859392538),(1628,8929278077354871537843),(1629,1117021362663121002),(1630,549710060877723473718491005014),(1631,8191228170421394473117),(1632,117656133541974),(1633,113812004118673),(1634,76473745663670216733474848),(1635,999887088743817363),(1636,999913480378261639),(1637,9298212968720438624282),(1638,1080992567254704207),(1639,999905782857687197),(1640,4722659249834733010976),(1641,32341680539510592244146190),(1642,999917878961627271),(1643,576527830432464955),(1644,136355549028477),(1645,549472143847866410),(1646,139104933011640),(1647,38690090821669164511903799),(1648,74961001559291693955252302),(1649,139104933011649),(1650,139104396075184),(1651,1139541011677962287),(1652,1134995627320246352),(1653,292768064666468384),(1654,343044507442773455231107445382045843963963),(1655,121510196510876),(1656,41875550224947931546752533128700084283),(1657,927847086018904097),(1658,1053921484755968033),(1659,576525630872182843),(1660,1139547611231649980),(1661,14965981262),(1662,4612194960923368480800),(1663,8855400972984204533807),(1664,131955220668463),(1665,70374918848544),(1666,39881586507102374663308351757712597070),(1667,4501523500931586908202),(1668,5030488235405966308936566201245728),(1669,76473745672688416541237442),(1670,38884422104013052148221437888044597281),(1671,117655193960495),(1672,1139547611231772854),(1673,128656685883470),(1674,136905372475552),(1675,7600923328665922953231),(1676,1053947876122378273),(1677,1139523965154091055),(1678,70374918914080),(1679,117660629778495),(1680,122608432103487),(1681,623994320071933517206301376591),(1682,1135039053667434528),(1683,16913244361),(1684,1974487),(1685,7969961827022645960848),(1686,70730351508969946721296417),(1687,128656685785178),(1692,73450914515723744326377606),(1693,15168430265),(1697,14966014030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31d2698c441145d 0x2c5c27d4d33845a 0xc2c18281c302ca 0x21fc4804165861a) (w 0x24062418a6889f7 0x1c423cbc87f0f2d 0x16cc3c5c78b199a 0x34ca58bc87f04e6)) (q (w 0x34ce43f878b19b2 0x34d63d888671975 0x4fc0ab8549120d 0x34d4216822d0a6a) (w 0x34cc20c824f07f6 0x14d409f88308a93 0x2014116842d146e 0x34cc2a486dd0dc6))) (q (q (w 0xfec566841907f6 0x29c468245499a52 0x8b42168a3702b2 0x1f4403d8c7a9063) (w 0x1fa483c87f19b2 0x139c16d854d0d12 0x94c19e84ad086e 0x34d43d88cbb04a2)) (q (w 0x10b443f8cd907de 0x1ca41fd8d33120e 0x1524694878b045a 0xdbc0ea44e798de) (w 0x8b43948cec8a93 0x1b9443386e28a9b 0x1fe16d807e920f 0x21ba16dc8df0c29)))) (q (q (q (w 0x29c6213873f1a5a 0x34741be81e30a41 0x162c2c484b104e6 0x4fc3d6844a83c7) (w 0x10b4342873703c6 0x31ea0f1c4fd10ce 0x12c643f837d836a 0x276c0a88d0d0ca9)) (q (w 0x3ac0f1873f0962 0x28dc116872914e2 0x78e2a68907085a 0xcf421b807f11a9) (w 0x19fc36e86e50dc6 0x21fc127825104a6 0x31bc2a281e304a3 0x139c69483fb0832))) (q (q (w 0x16ec2df86e483c7 0x15820f1cd2903c6 0x94e1c788f508a6 0x15840ea84530a21) (w 0x10b442744b19396 0x148421386148a43 0x8a41c880eb01ea 0x146c2c48247052a)) (q (w 0x20c420a830d0962 0x1ca41fd899904a6 0x10b42db8a37045a 0x78c694841902b2) (w 0x115428741e389ce 0x152428842538ac2 0x12c64e5850f08ab 0x78a2a4c227152d))))) (q (q (q (q (w 0x94c1d741e38b7a 0xfec6378acc84a7 0x139c65381e31a52 0x34ac0a7865c83c7) (w 0x14843e088df0c76 0xfec20c886f146e 0x78c38c8d290e96 0x23b463a41e3885a)) (q (w 0x139e43f822d0f16 0x1ec44028cab1975 0x8b40aa853509ce 0x31bc20c83fb13ce) (w 0x78c693838907d2 0x3474433844a89cf 0x14d44c9873e8a6b 0xf6c2e68cf104a2))) (q (q (w 0xfec63784e70a8a 0xc141dd822d0e52 0x23b40f18389082a 0x41409d425190fe) (w 0x2942273c0c10bc6 0x14d643f883514b2 0xfd430a835f14a1 0x173c29a887f084e)) (q (w 0x3ac07a80f31012 0xfbc3d580af026e 0xfec1f4887f02c6 0x349c20c872904e6) (w 0x9440f185bd0712 0x56468a4163845a 0x53c498862c87eb 0xfd632683f51a4a)))) (q (q (q (w 0x18d229ac3050b99 0x195c68e814f1262 0x14d443f85bd1326 0x10641dd83fb07ea) (w 0x58c1ed8389082a 0x58e637825103c6 0x58a128c55b0a1d 0x3ac6654163885a)) (q (w 0x10b40aa80af026e 0x10641fd83e918de 0x58c0f183891a4e 0xf6c4ba865c87eb) (w 0xfec37588ed07ea 0x21fc0f181630776 0xfec29a8d228a9b 0x31ea29ac87f0e32))) (q (q (w 0x14d43ca81651842 0x1d1417584d1045a 0xeec43f87190e66 0x10542a683f518de) (w 0x78c1c481630832 0x9340cb8b4482c7 0x1b745b2866b0e22 0x9cc4f18a2082cb)) (q (w 0x30459e41e390fe 0x1b921faca370766 0x23ca29ac81b1962 0x52c1bc454d8596) (w 0x21fc0d14589900a 0x16ee4e98cba8347 0x16fe43f8bd70875 0x31ea2e6c9a10c99)))))) (q (q (q (q (q (w 0x59643f822d02ca 0x173e3d8847706f1 0x5a402b84950bc5 0xecc442894d06be) (w 0xe5c58b85cf0182 0x21fc2908a371042 0x19dc56b86728cff 0x1e2c13988a5127a)) (q (w 0x11dc37247ad90fe 0x56c65687ad0cca 0x78c2e78c7b110a 0x209433f846106be) (w 0x5942908821045a 0x24f20b2c87f146e 0x1b84337872d06fa 0x59643f822d02ca))) (q (q (w 0x78e2908a371109 0xdf6370814b0cdd 0x4fc0f1858919ad 0x2084116882502ca) (w 0x2d3c33541658f16 0xfec0b2467f8e1e 0x22542e6416593ce 0x1b7452182c914aa)) (q (w 0x1eb643f841307f6 0x325240dc86f0f61 0x3041db82c910de 0x104c20883fb1036) (w 0x4fc0f185ba9063 0x20841fd8c9d1062 0x104c2088a4706be 0x21fc139878b0f5a)))) (q (q (q (w 0x16ee5a185be83c7 0x78c52182c914aa 0x2084116882507f6 0x58c0b2841313ce) (w 0x25c05480e082cb 0x59621681648153 0x78e25c84d71465 0x111c185837b082d)) (q (w 0x934668436986d2 0x20c615a8a3a8f5b 0x592427c1d50a21 0x2ff20b2c42d1332) (w 0xed40b248d598ce 0x172c372416582c6 0x116c1fa48f38b8e 0x206c2d943f5875e))) (q (q (w 0x9cc41b8ce11222 0xedc05788db10fe 0x754288845b0bd2 0xe0c20b8305061a) (w 0x20941fd852107ea 0x20dc1f7822d1012 0x279c43f85b7146e 0x65c5b145b382ca)) (q (w 0x1cc42e0872c91b7 0x5640b585b6920f 0x594134859504d2 0x22f20b5c5b302c6) (w 0x5940b585b304d2 0x170c38b416b82c6 0x16fc2e78c9c8b67 0x19fc46e813f02ba))))) (q (q (q (q (w 0x20dc1f783f506be 0x2024412827307f6 0x279c0b585eb045a 0xfd643f81650b6e) (w 0x21ea2dfc15911b9 0x170c398467f8b86 0x17ac2df8164927b 0x20da0b2c16b07ea)) (q (w 0x24aa0b5c3ef13ce 0xfd626e84470592 0x25360b1836902c9 0x104c20883f50575) (w 0x10b40b28163129a 0x1b720b2c163076a 0x162421d43f58c56 0x1932315c87f1042))) (q (q (w 0x16ea4a6c6dd1572 0x52c33945bb8eca 0xfd421186e512eb 0x10ea4d0c87f0876) (w 0x19c24e5c87f07ea 0x1b924dcc6e31372 0x3ac65b477f8efe 0xbac68e813f1872)) (q (w 0x18ac4e589b910fe 0xeec13983fb1342 0x20c41f489e70a6a 0xda42be81650712) (w 0x28ac337462b82c6 0xeec1fd862b0dc2 0x1b72315c87f02ca 0x1d9422584230b9a)))) (q (q (q (w 0x173643f83bb0876 0x21fc3e889930f61 0x139c55f885e8fa3 0x2ec29a887f07f6) (w 0x14d41dd83fb0fa2 0x9cc1fd85cd0eca 0x104c4f3853502ca 0x16ec2be81630c56)) (q (w 0x279c29a862b0826 0x10b40b2816307f6 0x139e13485be8177 0x20c41f4803313cd) (w 0x30aa29ac1650712 0x26fc09b836f140e 0x10ec09f80af0b6e 0x10b441b887f045a))) (q (q (w 0xfec41883e90a6a 0x139c0b283890776 0x237205dc0bb02c6 0xc144a944e784d2) (w 0xe2420b830b0a6b 0x112a2ddc1650176 0x10dc1fa85cd867a 0x16ec43f88f30876)) (q (w 0x59405d83db0776 0x58c05d8ce307f6 0x2ec1eb81631486 0x6f444040bb82ca) (w 0x10520b2c15f02c7 0x329221bc2b10566 0xe5c11680bb08fe 0x1d442e286ea8177))))))) (q (q (q (q (q (q (w 0x244c368443b9026 0x11fe36486cf0dae 0x28ba2ddc27715d9 0x2fba315c3af08b6) (w 0x1f461cb80c10fee 0x25323fbc4d914c1 0x2ec43134813912a 0x337c35448958dba)) (q (w 0x253636a86c90d9e 0x23824c9c79d10b1 0x3a4d0c17d0186 0x1ffc02189b981f2) (w 0x276437149bf8bb2 0x212621688489397 0x21221d2c9ff0749 0x16f438c49d381ee))) (q (q (w 0xd7c698891293b3 0x1b3c36b86d10f2e 0x26fa503c3fb0d92 0x17ae4d089250bd6) (w 0x27c408781131409 0x281c2db862b0a1a 0x18ae05d84191a52 0xfa2492c43b1395)) (q (w 0x18ac1c489bf93a6 0x10646948a071a4e 0x3272315c42d0176 0x237c46b49cb9036) (w 0x272c6338151140b 0x274c2908813124a 0x1cfa21dc43b0f16 0x1d9c21d4813867a)))) (q (q (q (w 0xdbc2f5842d137e 0x349c31588f51352 0x106405d83fb140e 0x304221dcd29156a) (w 0x116c2db45eb840e 0xe4247ac3af0c57 0x23b42f480fb12da 0x2c42492c87f0776)) (q (w 0x204a07cc92501f2 0x21fc18e831b05d6 0xf6c1fd80f89027 0xee207cc9c7061a) (w 0x23d407c82d3017e 0x106421d844108fe 0x125207cc0bb1a52 0x1434120887f07f6))) (q (q (w 0x11fc55a80f906be 0x10b405d8d290882 0xb9647682e481f3 0x14341d782bd1025) (w 0x4e40288a03048a 0x2ec23f82e50f16 0xb961fd8441156a 0x73c110817903fd)) (q (w 0xb9621682e4892b 0x1f8c2f488df10bd 0xb941dd842d10fe 0x44c087824711da) (w 0x1064220847f01f2 0xb961fd80bb1a52 0x21642868a510271 0xb4c0bd84690b6a))))) (q (q (q (q (w 0x44c23e82e50006 0x110423f80f9021e 0x106421d8d290176 0xb960da87f481f3) (w 0x1b5c36186d118f6 0x11fe43f86c90d9e 0x33a2409c13f15dd 0x3dc1458157114a)) (q (w 0x3ee07d89b890bf 0x23d61fd885f08fd 0x112c68c88670dd5 0x237c4528d0318ce) (w 0x4e450182450f3a 0x219e12388ed13a6 0xb4c1d8847d08cd 0x43c08988670006))) (q (q (w 0x20441fd847f11ea 0x217e1fd885e9023 0xe8c1d4825108c5 0x11f459442518b6a) (w 0x1441d588df195a 0x1e2c09c81371326 0x1d9c43f800104a2 0x73c1d288fc8003)) (q (w 0x11f40bd84668747 0x44c1d1800105a6 0x2044128885f021e 0x2ec21d80f908fe) (w 0x1a6a000cd290832 0x1cac39684ad0eb2 0x438787330dc2 0x10b466740019a52)))) (q (q (q (w 0xcf44c68a7e81f3 0x1b5c3688c590d92 0x2294681410f8d9e 0xfec07c810e8227) (w 0x34a420c80bb0002 0xe3c47d400198de 0x43e43786d081f3 0x9463dd87871299)) (q (w 0x21fc331814b1309 0xe8c494810e8747 0x1b0c1fd86630296 0x2a1a1d1c5250f76) (w 0x104c52183a5938e 0x94429283a30753 0x2ec36486cd0002 0x1b344da894c84a3))) (q (q (w 0x2ec36a85c30d52 0x158422984b08747 0x1440af88d88757 0x1d6c30d8ab1061a) (w 0x16dc1d583bb138e 0x1b2436686cf05d6 0x464386d10a4a 0x14941d4842d0176)) (q (w 0x94600082510746 0x9421b4c3690001 0x1b8a128c42d1332 0x32421d1c6e113c6) (w 0x344c2b843ab90fe 0x181a21dc87f0f16 0x11fe41083fb13c6 0x11fc4f1814b0ce1)))))) (q (q (q (q (q (w 0xcf462a447f9042 0xfec23f866f0e5a 0x20841d1887f1042 0xe8c2c4881a8747) (w 0xe8e69483fb0876 0x10ee338814b0dc5 0x248a1d1c7670745 0xda41d1447f815e)) (q (w 0xa2c0ab88b88747 0x99c1fd80f713a6 0xe8c43f80011042 0x4fc65f44b184a2) (w 0xe8c12882670962 0x2e4a1d1c42d0002 0x15e432844b197ae 0x20dc4ad45718caa))) (q (q (w 0xfec46e813f10fe 0x28222c4c9e704ca 0x9942c4860782ba 0x10b400082510746) (w 0x3e61c480f88747 0x6340398057135d 0x16262298c7f030e 0x27fc09e8aff135d)) (q (w 0x23ec2c4850f16be 0x44a408c52502d2 0x44e2c488f31222 0x2d7c47d89ff026d) (w 0x279c40881130a1e 0x14941fd85b7089a 0x3e420b830d060a 0x3e600083a304a2)))) (q (q (q (w 0x149407c83db11f5 0xda421680010746 0xe0c216825281f3 0x322418589c716ba) (w 0x149412880f904ca 0xe9207cc0010746 0x3e452184130a4a 0x43a07cc0010746)) (q (w 0x52c36483fb13ce 0x2ec331842d0d86 0xb2405a8b2a821f 0x1b5436185c5087a) (w 0x21ba05ac87f067a 0x1b4405a83d91656 0x43c521842d13ce 0x405d83fb0d92))) (q (q (w 0x10c2ec40b581f2 0x26843e8410f8ffe 0x268a05ac0f9016a 0x140048c8108b6) (w 0x10b407c85b7016a 0x3e205ac42d1332 0x10b443f80b502d6 0x1eec0008cc5016b)) (q (w 0x2ec36186630296 0x2d429283a910fe 0x171c4d841138002 0x12540898c870da2) (w 0x2ec00080f9016a 0xdd437d400190fe 0x1b6c13a85c519be 0x3447e87d5054e))))) (q (q (q (q (w 0xaac15480070016 0x3644aa40b58e0e 0x320c400841707d2 0x10b415882b3055e) (w 0x143c2c68525016a 0x1bdc37786c7086e 0x2ec00082ab0552 0x2d645587168003)) (q (w 0x2ee29d853f0e99 0x2ec35e85370d7d 0x1c64268874481f3 0x5ae43f843e8227) (w 0xfda128c87f0f01 0x21fc1cf425390fe 0xc6643f8318854f 0xc7218dc87f0635))) (q (q (w 0x21fc481431d90fe 0xe7e43f891e86d3 0x27421d1c87f11fd 0x21fc4a743a590fe) (w 0xfa643f87628753 0x10a21fbc87f159d 0x21fc5f0442990fe 0x10f643f8a2a886f)) (q (w 0x32da21fc87f18f5 0x21fc2fb458990fe 0x17de43f89e88b1b 0xe2363c87f1625) (w 0x21fc486403990fe 0x29e43f80a68ec7 0x24d203dc87f00f5 0x21fc365478190fe)))) (q (q (q (w 0xfbe43f83ee8d97 0x13923ddc87f13b9 0x21fc56b44e590fe 0x1da643f87688fa3) (w 0x16f43a38c870e9d 0x120c55748118b8e 0xca615583289037 0x23a429284bf0576)) (q (w 0xa9e05182a690bf 0x219e175840b1365 0x1ea629287a910bd 0x217e2d0859f0351) (w 0x32a2280c0190a01 0x2a54681487f951e 0x19d40ad8637067e 0x21fc38a859d02aa))) (q (q (w 0x100439748ab827e 0x24401e85f29173 0x118446cc13b026e 0xf6c2168521015e) (w 0x22ae45580bb1952 0x1d862d6859d0ec1 0x2a5443f886f0e29 0x23d62008bb090ff)) (q (w 0x251a47fcc710175 0x21fc33a88ff044e 0x2bbc5c4487f8176 0x196443f86e70b5a) (w 0x24c433a487f9156 0x1b9c0a781450c6e 0x196405d887f02a2 0x297c65440bb9156)))))))) (q (q (q (q (q (q (q (w 0x2ee05d874709b2 0x11f453588ef08cd 0x22ae224846a90ff 0x13840be82d11332) (w 0x240e09f828691ff 0xeca486cc111711 0x30c278491f885a 0xbec68144f18856)) (q (w 0x340a17dc3ff1312 0x802491c33907fe 0x29c5c449258182 0x16b42ce86e7126b) (w 0x5aa4a6c0bb0d7a 0x2b432c494f866e 0x253405d86bd02a2 0x10bc46f848692ab))) (q (q (w 0x347431b833d0e2a 0x25542ce839f02d6 0x2fcc05b80bd0be6 0x1af405680c10e46) (w 0x99c41944878176 0xe441b488b90e9e 0x253407a81570096 0x1c8c5f980bb0d7a)) (q (w 0x2a541b4495b8796 0x2fcc4aa894d0cea 0x1af406080ad0e46 0x112454d496d8176) (w 0x273c197842f14ca 0x136405d86bd066e 0x25b44ad816b08ea 0x2f42f989550b3a)))) (q (q (q (w 0x2b43918bf3016e 0x3041e584870e8e 0x2452197c0bb0d7a 0x22e43a7448789b2) (w 0x25562958928922b 0x4da4adc40f1811 0x27b24b6c0f702ae 0x8846344985885e)) (q (w 0xcbc05d86bd131b 0x28e24d1cd290796 0x16b43e849a98856 0xcbc18447d18b56) (w 0x253460880bb0d7a 0xc264d187470d46 0x318c0798bc10be5 0x19d431b80330092))) (q (q (w 0x5440a581530cb2 0x1af44a6832f0612 0x3cc2f940bb8176 0x1260248bc1026e) (w 0xc2602d80570be5 0x3272197c337192d 0x12431b494d899e 0x19640a5867502a6)) (q (w 0x3272024c13f02a2 0x237c2f949a38176 0x18dc02480a50156 0x52c0a986590cea) (w 0x251c638404982a2 0x26be1d5874d0452 0x333c2f349b18176 0x135405685b11362))))) (q (q (q (q (w 0x53c35187150cb2 0x237c5bc863700c2 0x124373813f0e06 0x2ac05285f29363) (w 0x22e4273874e9373 0xcdc64c48b9827e 0x2ec21187151992 0x26fc498874c937f)) (q (w 0x179c32c88550e8e 0x4e407b86d304e6 0x26fc086889e937f 0x17cc09c80171172) (w 0x124373813f0612 0x26e432c814f0c6e 0x1a465140179362 0x17842c54069822e))) (q (q (w 0x83c2ac832f08da 0x16f4211874d0e8e 0x1d3c2b581bd1262 0x1a4123826304d2) (w 0x1c54351827d0176 0x9a448a4069864e 0x2fcc03483fb0236 0x22439186bd0272)) (q (w 0x5c05c8081016e 0x26e432c814f0c6e 0x124373813f1362 0x70c4b187e4802f) (w 0x2062e3894c80d3 0x9cc03487470d46 0x3fc01b85730da6 0x26e402b81390e5e)))) (q (q (q (w 0x5140a486590c6e 0x4fc05d80170cea 0x4da00bc0490dce 0x26ba034c017027e) (w 0x9cc351871509aa 0x17cc36985e700c6 0xf405d80f301ee 0x108c3a340898276)) (q (w 0x179c13982250fca 0xc2438a80fd0da6 0x19d40a4863700be 0x2ec034813b0112) (w 0x5c02486e7027e 0x3cc184813a8093 0x51431b8675026e 0x5c0248659029e))) (q (q (w 0x135464e4017827e 0x2b9a034c7150093 0xc1c62b408981fe 0x12c07a81188613) (w 0x15ae6168714865f 0x15ce2d4859b111d 0x2aea2f0c2770ec5 0x1c5432c805f02b6)) (q (w 0x139461686bd042a 0x171400b80bb170a 0x293c32c44e584ee 0x17c00b813b02b6) (w 0x4e407f85e68e9f 0x293c32c815b1372 0x1a8c02f80170e9e 0x171400b84e50ad6)))))) (q (q (q (q (q (w 0xeca272c6a30e9a 0x2e1435e853311b2 0x1c8c32c815b015e 0x13941dd83c1079e) (w 0x1396351874d002e 0x15ae0a880330cb1 0x18da3a7c15d026d 0x5ac38a834900be)) (q (w 0x2bc46054763985a 0x216436982fb0f22 0x1d043de835f0126 0xf341e4898f0766) (w 0x1a1c38087390776 0x172c004872f002e 0xbfc19142fb8e46 0x263c3de8c9c8647))) (q (q (w 0x1b9c13b85cb0176 0xf243b187468793 0x4f437385cb002e 0x179a1e4c7230172) (w 0x6d40498c9d166a 0xeec17d87470766 0x2e409e80510792 0x9dc2e580bb0e46)) (q (w 0x33943a342fb8dce 0x1ef445781af036a 0xf0416687228793 0xaea166c7030776) (w 0x11941638181154e 0x133c2f042c788fa 0x1b4e1dd894e879b 0x1c062e188110e99)))) (q (q (q (w 0xe421787590e29 0x12e43a386a30b36 0x2ee23a0c4ab0f7a 0x24e23b1c0eb01ee) (w 0x301c06086df015a 0x1f0c4a086e70dc2 0x2dc05e86df1766 0x1a42408c0a10182)) (q (w 0xf0c68e48598072 0x8045dd888f8c8e 0x1ee244fc4030b42 0x3ac408889f039e) (w 0x1ee637080f70cca 0x4fc0a485330c4d 0x106e62d841a913f 0x1b7c4eb820516e2))) (q (q (w 0x3fc07e86db0f72 0x2ecc07b8665113e 0x1b923dcc5a110b2 0x734632489f873e) (w 0x23665d483189173 0x262248ac0b70ecd 0x11045b1493986ca 0x21624a6c1951283)) (q (w 0x21663b385b70b42 0x253e43f8c5f0dd1 0x191c0508c8b0dc1 0x2ecc47186e7015a) (w 0x9cc3618767017a 0x26be1e183f292c7 0x253a42cc4e110b1 0x2b432380a102f2))))) (q (q (q (q (w 0x20441cb86e10892 0x2f427e82730d86 0x242a4a7c8590ece 0x16bc2d489e10882) (w 0x216436e81950dc6 0x258c4a786e7039e 0xe5c48a87671022 0x204637082730d86)) (q (w 0x1baa42cc17911c1 0x5a41e18c4f1296 0x7341008bbb0c8e 0x1fec031806100be) (w 0x1b6c09b813d027e 0x1b8440882730d86 0x1d9c2d086910072 0xb4445541698626))) (q (q (w 0x5a45d987b9176a 0x13f413986c309c2 0x1d8c36141698ece 0x191a168c6e104e6) (w 0x25b463186271236 0x4fc36e82730d86 0x1d9c3488039026e 0x223a3b1c8110b42)) (q (w 0xe44088137027e 0x100c2d087670d22 0x22523dcc6e10cca 0x199420187b902b6) (w 0xb4409b813f0ec6 0xe4370881102d2 0x5a63b385a10d22 0x9cc36188590ecd)))) (q (q (q (w 0x5a60b486e71022 0x80a168c89f0c4d 0x2fc07e842d0836 0x10b44eb80c48837) (w 0x2fc05c87c28ec7 0x1b7c06087668f73 0x814634481182d2 0x1d9c40881690dbe)) (q (w 0x20462ba8c9c82d3 0x23ca07dc0fb16b5 0xf8a447c82112a6 0xcc2b38c61085a) (w 0x13d455481870a56 0x23b441085b50906 0x14ae44788f30db6 0xcc2b38c6107c5))) (q (q (w 0x16d424184f5030e 0x14ae2e5852a911f 0x16d42418b8309f1 0x16d415e8462912b) (w 0xaec1c08932913f 0x23ec35588390146 0x149410381870442 0x16d42d0859d18fe)) (q (w 0x23b424186db097e 0x208447985cb0a56 0x1b9c1e184249157 0x112444f85cb1156) (w 0x120c25c86e11156 0x2084479852b11da 0x327a44fc5cb0dbe 0x159c29281810892))))))) (q (q (q (q (q (q (w 0x191c44f89c70ac2 0x12e436d8483132a 0x14ac47985cb097e 0xbd2295c82111da) (w 0xec62245618602 0x279a01dc33100e6 0x28c60340738a56 0x1ce03988f28a57)) (q (w 0x208623a84d90aa5 0x227e32380a30d55 0x33e243ccad310f1 0x320c37948ab84ce) (w 0x23ce2a9899691db 0x13644cd8a250891 0x3272485c4831032 0x1cc681491580e6))) (q (q (w 0x12e43b7890e9237 0x24ce3b38b88921f 0x253e25082ff182d 0x118a4b1c49b14b5) (w 0xa224cac99705ba 0x29ec2b347998f32 0x136c27b49978406 0x52c68144f786a2)) (q (w 0x1cc3ae8b889363 0x51432749b984fe 0x1eca4dfc66d044a 0xcc5e088df175e) (w 0x273e0a586de9397 0x27460a889cb0c9d 0x26fa109c13f0425 0x6f414b829904c6)))) (q (q (q (w 0x273c109c13f0426 0x26fc4e8866c937f 0x84e10980110dbe 0xcc09f8b671979) (w 0x233431781490cda 0x98c12149bf8426 0xfc63181eb139f 0x331c4df87b3007a)) (q (w 0x1b7c0a4866d0066 0x84c466862f02a6 0x42448c49bf827e 0x3dc00a81eb0fae) (w 0x26fc055874f0276 0x233436f866d0066 0x18bc09f81530292 0x12438642138426))) (q (q (w 0x233661c81ea8faf 0x99c38d84010e4d 0x246a48cc3fb023a 0xcfc48c89cf0426) (w 0x18401a803f0e1a 0x4e431780ab0f66 0x23343f689cb026e 0x307409d48cd82aa)) (q (w 0x7ac3d98b6b0436 0x3dc07a80f30022 0x13e210dc155119a 0x4623d9c47909b2) (w 0x272c0f548cd812e 0x246e1098d029233 0x1ae22e7c5cf0d05 0x193a4dfc71f0a82))))) (q (q (q (q (w 0x193a4e4c0331392 0x1acc109803315de 0x55c3b0862e9397 0x272c10d8cbf0c9e) (w 0x1acc10986f30e42 0x27244f3421b83d6 0x1acc2d6859d0436 0x23a4393421b8426)) (q (w 0x1d6445f83fb0956 0x26fc386833d10de 0x16dc4cc872109c2 0x32a43c7821313ce) (w 0x61c24347618d66 0x1c8440e8bf7066e 0x100c4e58d1d1a06 0x19b43b08033171e))) (q (q (w 0x1e3c2ce82130436 0x167410988a28437 0x19b210dc21b0b5a 0x100420187271156) (w 0x86c5c4476187f6 0xd24681421b8b5a 0x20643698894903b 0x2e3a369c2130a4a)) (q (w 0xeec2ce82131296 0x32a463f8393194e 0x22ae3c782270d66 0x1d845d881650c5d) (w 0x84c2178b8f0e1a 0x1e3c3598ca90b3a 0x1fd41c9416583d6 0x279c390822718fe)))) (q (q (q (w 0x5942db84e10e1a 0x32a410d86df0f1e 0x5963c7847d0d66 0x2c643b0c03307c5) (w 0x266457e8527194e 0x1b7c0b2871f088e 0x1acc654878f0436 0xb7c293876082cb)) (q (w 0x137418b8afd1336 0x1acc65484471332 0x1d8210dc78f08fa 0x11f44cd846305be) (w 0x2f6467f44638b6a 0x6bc65388190dbe 0x22ac36f47f588fa 0x1d845ed8721036a))) (q (q (w 0x16d43fa847d035e 0x5942d68b890436 0x1fd63c786b31952 0x6d439086d30fed) (w 0x1fd42938adb0dbe 0x6bc3598ca90b3a 0x2e243c7847d02ca 0x30b210dc21b0b5a)) (q (w 0x89c440816717ee 0x6dc38686df0c5e 0x16dc39084e1036a 0x84c5c4821b13ce) (w 0x5940d785ad0b3a 0x32720b2c78f08fa 0x149c23141678ada 0x86e223899915fa)))))) (q (q (q (q (q (w 0x1c9c28d856d147d 0x91c11382650ac6 0x1cc2dd86de88c7 0x86c38f847d08c6) (w 0x7ac10982470d32 0x15b40a0872688c7 0x138c10d85e10e3e 0x133c5c446d39712)) (q (w 0x5945fc86df0da6 0x6f443546d388c6 0xa4c10d8727035e 0x11f4369822718fe) (w 0x59464e421b88c6 0x32742bc871a88c7 0x111438f81650da7 0x132c10d87250b82))) (q (q (w 0x2f2461647f58e3e 0x84c217870d0066 0x266410d87250b82 0x84c5a9421b8fea) (w 0x594408871a8feb 0x22ae1098adc90d7 0x1b7a21cc4391939 0x178626782650bc2)) (q (w 0x16dc65f84e11879 0x2b642f0864f0066 0x1a640da82130de6 0x252e2ba871a8bc3) (w 0x1c8c0b286b30bc2 0x1b7a2f0c1eb0436 0x17860f585e10ff2 0xf8a3fcc4370e49)))) (q (q (q (w 0x158c475838b05be 0x5fc0c587f9194e 0x5744bf862f0c9e 0x17840f5821b02be) (w 0x1fe61098aee8bc3 0x193c01989990871 0x1a642e384cf0ff2 0x59435985e10dbe)) (q (w 0x32722f0c21b088a 0x86c2e385e1170e 0x1a64267844502ca 0x1fe61098c108bc3) (w 0x21ae391844510d5 0x178410387f90d31 0x1c8c20f871a8ff3 0x111439285c10436))) (q (q (w 0x1b7c1138699099e 0x118a10dc5e10ff2 0x146c57c4463888a 0x2e8c3ad890a8bc3) (w 0x11e400984b90b32 0x228c3fcc4490027 0x1b7c03982130de6 0x1c842228ce5035e)) (q (w 0x2e8a4e4c4490436 0x12e44e48c8704ca 0x86c390844903d6 0x296c24d8a809393) (w 0x7ac224821b0e42 0x30ec2dc85869397 0x2a0463884ab0e4a 0x86c39089cb048e))))) (q (q (q (q (w 0x16e64e48b870e4e 0x1c9c2558cc10b15 0x162e1238073170e 0x258613c896116c1) (w 0x272e3928a73030e 0x272c484c20d1211 0x1b7c10982470b16 0x272e27f862e8b17)) (q (w 0x84c5c98bcb1232 0x1acc106869902ca 0x272461d85b90dbe 0x2e1c393895b0cda) (w 0x272461d85b90dbe 0x84c4dc862e9233 0x256e22285b90dbe 0x256c0e0896314e5))) (q (q (w 0x27242dc858b0892 0x1acc10d8721088a 0x81c48c872503d6 0x1c8448c872512c2) (w 0x1f5a2c5c9c90436 0x16e634c844502ca 0x1c6a3ebc3371235 0x1c9c19b821301ca)) (q (w 0x1c7c2dc834f121e 0x1c8434c846309a6 0x10043eb434f8436 0x22ac33682670e4e) (w 0xd3c19b81eb0e36 0x21aa1a7c7231296 0x118e34c870d09aa 0x16e610d8aa10e41)))) (q (q (q (w 0x1f5e36f84450fe9 0x16e43eb82c71335 0x21ac269871f136e 0x1c8437984f9035e) (w 0xd3c2c586990436 0x86c390847908c6 0xd3e2698c9c858f 0xb1c26484d70871)) (q (w 0x111410d872102ca 0x321c2e18724858f 0x86c39085bd0e4e 0x1b4a163c2c700e6) (w 0x111434c84d30b86 0xa4c0c78be30e3e 0x7ac1328165037e 0x86c3908c870e4a))) (q (q (w 0x13442bc8c428873 0x162e109887288c7 0x1bcc43b83531395 0xd4c27c45b98426) (w 0x13fc144862f035e 0x16e425f82bb090a 0x149429487250fb2 0x1c8435982130de6)) (q (w 0x2fe403982c70436 0x121634c84390dbe 0x12e438f84d30da5 0x1b7c2c586990b2a) (w 0x1c8421c807317f2 0x1f6227fc1650436 0x121427f8207042e 0x10e4163821b0e42))))))))) (q (q (q (q (q (q (q (q (w 0x85e10d872109b2 0x10e610d84790e41 0x1a640b3c4d302cd 0x85c39385bd088a) (w 0x327a242c71f02ca 0x86c390844702fe 0x12162428439058e 0xc5c22382dd1415)) (q (w 0x13fc0b3871e89ff 0xc1c39385bd0de6 0x59e26c84f909ea 0x250c18f893f0951) (w 0x211418b8447132a 0x7ac0b286f302ce 0x13d418386b304fa 0x10e424284d909f2))) (q (q (w 0x86c39082c7042e 0x20ac3dd41658d32 0x31435441678f7a 0x8bc37341eb84e6) (w 0xef41df85f4842f 0x8be039816a8437 0x4da163c4031365 0x1e4439f431f9592)) (q (w 0xefe603872c877b 0x1d3221cc5391939 0x121635e86e7170a 0xe52254c1d90111) (w 0x2b943224395843a 0x13fe1e08d1c89eb 0x340c68e83370599 0x5844b942cd802e)))) (q (q (q (w 0x153615a854c8a53 0x2e222c5c15107e5 0x16e625585a90eb2 0x1cb22dfc2670b7d) (w 0x12e42dc87470aea 0x179c2df82170f7a 0x18c4431872c8b73 0x22d425585a50b36)) (q (w 0x1ef42df82170972 0xbec47885f28c5f 0x55432c8bf30e46 0x18dc3a3828b073e) (w 0x18bc2ba8703002e 0x12e45c48bdd064e 0x16fc2d285a90f7a 0x16e42f380f704ce))) (q (q (w 0x11741108a0085f7 0x6a2193c00f03b2 0x4f45be8051116a 0xc9c0028b6f125a) (w 0x2e240ca85a51486 0x90c2cc852f0b52 0xbec0ab85bf042e 0x179c13380f70482)) (q (w 0x344c086f68353 0x6a42ca4327800e 0x3dc17d83270516 0x7620d4c5e704ce) (w 0x257c5ee428b814e 0x2f745f98c2c85f7 0x10bc019856b0e46 0xbea193c59b085a))))) (q (q (q (q (w 0x6a433a840310de 0x1ef44578327002e 0x1ef42f381990e5e 0x19d420189b085f7) (w 0x8cc2cc833704ce 0xbec3a383278972 0x1ef445785e70b36 0x166c19342fb8e5e)) (q (w 0x1cbc3de88af0bce 0xcf45828bdc864f 0xc9c3a387bd0a5f 0x16e61338982864f) (w 0x100c0a583271a05 0x166c17d85b90cea 0xbee39788af0bce 0x13ac1a4815f0c6d))) (q (q (w 0x284c25585a50b36 0x99446e8c490e8e 0x22bc3de82fb042e 0x21343a643278bce) (w 0x81c11287cd158a 0x146c19381af0526 0xbec10b8265115a 0x22bc2f385a30b36)) (q (w 0x179c1328ca285f7 0x7b43a383490c6e 0xc9e3de88af066e 0xc9c10b83c90d45) (w 0xfec2cd8d03035e 0x166c681432785f6 0xcc21e4c2fb07f6 0xf2419b842f1126)))) (q (q (q (w 0x125c3a3875917ba 0x169425584b9093a 0x2e2419387bd115e 0x1ef2198c1950b52) (w 0x1fe450a43c9960a 0xf245ee85610942 0x1ef40cc83fb0e06 0xbec45783310bce)) (q (w 0x96c17c84b68793 0xa1c33a841704ae 0x1d1c5ee87590352 0xf242da84d709be) (w 0xfe42cd8595071e 0x1ce43438489115e 0x16a45c4832705f6 0xcc43de85e70332))) (q (q (w 0x16a42cd88a28353 0x7b4297874685f3 0x340c45787bd066e 0xcc617d83fb0b36) (w 0x135c0f681e3121d 0x6f440e863683c7 0xbec1fd81bf0e8e 0x7b610b859b0662)) (q (w 0x7b419382f90352 0xd7419082cc85f3 0x25540e082330e9a 0xc0429185b9082e) (w 0x179c2cd82f918ae 0xcc417d83fb0e06 0xb3645787bd0972 0x90c52d80ff16e1)))))) (q (q (q (q (q (w 0x61c38185e70352 0x6a619881ed02fe 0x16441b483bb0ad1 0x22bc2f381a904ce) (w 0x62c0c382fb07f6 0x6a619881ed04fe 0x91c5d1874109c9 0x7140d48287090a)) (q (w 0x166c5c482cd0e8e 0xcc419388af0b52 0x19d20d4c1ed04fe 0x85c3e681450b7e) (w 0x22bc2f3856b0066 0x19ba00bc1a9002e 0x10c20d4c1470b72 0x169414a81251596))) (q (q (w 0x99402885a91712 0x1cb20f6c8af0bce 0x63c3988be3086e 0xa4431887cd044e) (w 0x15d43de815f02ba 0x7b446e88af002e 0x7b645785e704ca 0x6dc396818f17c5)) (q (w 0x15d43de8ca30c62 0xa4c2d48b89002e 0x179c4578265035e 0xcc5a141b783da) (w 0xa240f6c13f026e 0x63c5f1872d036a 0x764047808b030e 0x15d43de88af0b36)))) (q (q (q (w 0x85c2d48b89002e 0x18c2166c207036e 0x15d42cd805b148a 0x6dc10b81b5002e) (w 0x315a17cc5a91712 0x15c0208631168e 0xbe400787cb0332 0x1ef42d2859b036a)) (q (w 0x85c2d48b890dee 0x5c2ba85e7036e 0xbe45f1872c85f3 0x61c0c7821f0f9a) (w 0x5c2ba87bd115e 0xb342f381cd040e 0xbe62dd872c859b 0x73437b819907b9))) (q (q (w 0x91c0d48b7685f7 0x1ff402b82430c62 0x22bc2f3859b0f7e 0x16a45c480170aea) (w 0xbec60e81b7042e 0x15d43de85e7039a 0x1920d4c2cd002e 0x1f340198baf12be)) (q (w 0x2c840f6824711f2 0x14004808f0116 0x1ad40db82170f7a 0x179c00b85750352) (w 0x2da2045c1a903b2 0x1442d48b890b4a 0x6dc0458195042e 0x6a4009872c8353))))) (q (q (q (q (w 0x5c2ba86f7115e 0x179c04582370f7a 0x22e02083228027 0x65460781af19c9) (w 0x1694119808b18ae 0x85c02885a91712 0x22bc3de84b9036e 0x18c40d98b348117)) (q (w 0x2e242d280fd175e 0xb3a0d4c0330b52 0x85c0d487bf040e 0x5c2ba8051036e) (w 0x4943de80130112 0x2cd414485e701ee 0x1efc02d86310366 0x2e243de80890352))) (q (q (w 0x4c2cd80510b52 0x179c2d281b7042e 0x19ba0d9c0170aea 0x6cc0f6814701ee) (w 0x6a43df805b0c62 0x14400b857516e6 0x4c04481b7042e 0x27c20a3c5e70f7a)) (q (w 0x218442d41a984ce 0x16942d48241047e 0x22c17c41b380a2 0x51c5a181b3048e) (w 0x166c0db82170026 0x2e2400b85750bce 0x339439640138b52 0xa1a045c1af036a)))) (q (q (q (w 0x22c123859b1686 0x2e242f38265042e 0x1ef400b85750b52 0x240c09d4147915e) (w 0x22c0a38b730066 0x16a45c487bd0b36 0x5c2ba82470026 0x22bc2f38265042e)) (q (w 0x2dcc019813c8117 0x1ef4044808a8367 0x2b4254408b8bce 0xcc0d98ba7027a) (w 0x1ef40458239028e 0x179c00980170aea 0x51e0cc8b9a8117 0x6ce3de80331331))) (q (q (w 0x9040fe81770ff9 0x8f42068bd4836f 0x15d437b845d036e 0x1ef40458147002e) (w 0x10343df41b78bce 0x15d437b81b71642 0x1ef40458147002e 0x26643de41b78bce)) (q (w 0x16a42cd877883db 0x105c29a873083fb 0x7641c785570352 0x12e42cc8ad10a36) (w 0x2d0c10581fd0e5a 0x179c2d1859b04fe 0x16a45c487bd115e 0x1f341e186b50116))))))) (q (q (q (q (q (q (w 0x15d4216871b0366 0xa2c120423d802e 0x8f410b8295024e 0x179c2d48b890b36) (w 0x7b60f681b70116 0x6cc00b85751685 0x22c09f8295047b 0x18c4128872c850f)) (q (w 0xa264bf81bd037e 0x8cc5d18c61121d 0x85c577872d0972 0x10b438d83c30512) (w 0x3f45b7813d0b6a 0x6dc35a828703da 0x5c2ba87bd115e 0x179c00985a91712))) (q (q (w 0x4e0d987cd0116 0x61c5f181fd0e59 0x85c11e8207031e 0x2e2400b8575115e) (w 0x6de00987bd0b52 0x257a0f6c4b10e61 0x15d43de8bdd1a86 0x89c0f641fd802e)) (q (w 0x81c0d985a30a36 0x5c2ba81b70026 0x1cb425588528027 0xcfc0098ad10b2a) (w 0x16942cd815f0c62 0x2e2400b85750f7a 0x22bc0db808b0b52 0x6dc04588dd03fa)))) (q (q (q (w 0x5e1dd83f28027 0x301a045c61b0e31 0x14f43df8365101e 0x17cc0fc80a1038e) (w 0x4c5b581cf039a 0x91c2ea41b3839e 0x7b61e1861c836f 0x32720fec53d0175)) (q (w 0x7f464e42178026 0xa0614086de847b 0x6ca143c2ff0611 0x342c27941b3817a) (w 0x2f4c68e428989b6 0x73c0fc89608517 0xbe613b8168859b 0x327217dcb8b158e))) (q (q (w 0x29d447542ff85f2 0xa26121858f0512 0xa2411b87f91289 0xb3424189010ac6) (w 0x7ec0fc81cf01fe 0xbfa144c1b30016 0x1e5405342cd80e6 0x2522184c4310603)) (q (w 0x109434d4323995a 0xc2618482c2864f 0x73c22484e1133d 0x304001887e8663) (w 0x7ec0d983310892 0x301c3874331839e 0x1cc17f86a086d3 0x2e2417d8c0685ff))))) (q (q (q (q (w 0xf26351869b0d32 0xf340fe82130b75 0x1cc0a382470026 0x133c16643c98792) (w 0x4c1e488070d22 0xbfc5828d008793 0xf2439086a103fa 0x10c418442ff8026)) (q (w 0x73c198819905fe 0x2b406082890142 0x29a0d9c1b301fe 0xa1c1ab42898b8e) (w 0xbfe0d9898c850f 0x2392184cbc50cbd 0x2cbc03d433184ca 0xcc4161807b8662))) (q (q (w 0x1ec40a4357913a 0x98c1238331039e 0x309a03dc2ff06ae 0x1ec10081ff02fe) (w 0x1844000407b8432 0xe6c18d43318b6a 0x1b5c2c286cc86af 0x9bc14943c98da2)) (q (w 0x2392137c21d00f6 0xc02137c26f051e 0x1ec21f826f0f6e 0x1eda137c07b1066) (w 0x29a095c2190256 0x1ec21f812b106e 0x321c4ec412b84de 0x11b4274426f8b66)))) (q (q (q (w 0x20e41f1428f9712 0x136413c8b610716 0x9f460f82c28603 0x9f434b827502d2) (w 0x814468829287bb 0xf0c1e784450d4a 0x9942d886410776 0x1a821fcc2730d1e)) (q (w 0x81414981bf073e 0x3140af8621027e 0xfe4139868f04ca 0x6fc2f088bc881b) (w 0x105e139868f04ca 0x83c20b88bb12fd 0x9cc34785b10c82 0x7a413e827502d2))) (q (q (w 0x1a9434a8cf8882f 0x994062813f082e 0x2c141fc82730d1e 0x9f40f4827502d2) (w 0x1a8c6038bc2882f 0x10340b280a3082e 0x16c432083dd07f2 0x9d413e81690d2e)) (q (w 0x261434b427583d2 0xfe654f8c0687bb 0xbe42d080a70b61 0x7741328394881b) (w 0xbe42d080a683bb 0x28744f786ba872b 0x2e5c217815f0c46 0xbe40f581590cc2)))))) (q (q (q (q (q (w 0x9d41ee83950d62 0xe560af8ac284eb 0x205a20bc2751269 0x1c4a10cc1790432) (w 0x105c2e3842593da 0x29a21bca1d082f 0x9d45c4843704de 0x80a20bc12b082e)) (q (w 0xaa447e44378366 0x2dbc222c00f0bd2 0x23424f88fc890b 0x127642c80091172) (w 0x1c4c3168bed073d 0x111446f84e119e6 0x279c24e841704e2 0x216405e80ad0182))) (q (q (w 0x293c38b42718b6e 0x19ac32684950286 0x13845c487130dba 0x2b44f3841704ea) (w 0x9c413385b710b2 0x43c05e848484e3 0x7fa138c85904e2 0x166c12a4437886e)) (q (w 0x88421b449d8b52 0x26ac338449f82ee 0x87c32a8ab504ce 0x166c0bc867b040e) (w 0x1b8c3de82470b52 0x12a41328ab48953 0x43c37d845c8953 0x5f4222445d8f7a)))) (q (q (q (w 0x1ffc22e88e101fa 0x11163de84a9021e 0x1ef222ec10f0909 0x26ac3704485989a) (w 0x16a42cd866f0ae2 0x11142bc826504ce 0x117410f8247040e 0x2ad424287bd017a)) (q (w 0x11161e08b92843f 0x121410f818111c1 0x6d4240421f8f7a 0x12a61fd8572890b) (w 0x10ea10fc21f1049 0x6a41bec37d0af2 0x17f4526443b904a 0x10ec25bc2650963))) (q (q (w 0x333221dcab5104a 0x1c0403944e58626 0x13ce095807289d3 0x143a291c42d146d) (w 0x13745df452f8a4a 0xcc61988c368a6b 0x298a137c26f00e5 0x10b4073455789b2)) (q (w 0x15ae0798b3881cf 0x16ea23fc42d08fd 0x55c19745738b92 0x15d60aa8cc6865f) (w 0x1ca01cc4f30071 0x320c1d845858f6e 0x16461398bac8763 0x28322cacb9504e9))))) (q (q (q (q (w 0x89c45045b38aa6 0x172621688848b77 0x20422f0c27319a5 0x154c4ca45e78a7a) (w 0xeae29c83aa8aa7 0x34221d0c53d0741 0x9dc41e45f384ee 0x68e03981a28bfb)) (q (w 0x3272308c27318f1 0x29d453445c58b8a 0x1384110820308ce 0x119e23e817908ca) (w 0x39a317c4d71965 0x5a40d140e78836 0x3be07786e28347 0x2cdc077441b850a))) (q (q (w 0x19662bc86148c6f 0x293411f8c8f01dd 0x2ad421d859b15ea 0x15c410f89770b52) (w 0x91c13286368ceb 0x15c44bb86750482 0x10ec10f85a90b36 0x19643fe4637956a)) (q (w 0x1fbc2f9465981fa 0x4e40ad80d501a6 0x99450180ef027a 0x1ef42cd82470476) (w 0x2e2410f8ab50876 0x2c7431b80330b52 0x49423782ce81a7 0x6a421d85a90b36)))) (q (q (q (w 0x18dc1238a4d01de 0x3fc32c8ab5047e 0x92092c0d3048a 0xa40bd81250c56) (w 0xcc1cb87bd13c2 0x3fc32c80ab01fa 0xa631b80d3048a 0x34e37c857b0d89)) (q (w 0x1bea014c0291049 0x25da092c6f70af2 0x2432167c21f041a 0x10b44f38c250b52) (w 0xa40b282cf0876 0x12dc07742cf843e 0xb3e4128ab5059e 0x166c12382650835))) (q (q (w 0x106e10388250b52 0x106c67c841316b9 0x11f440c8c7f138e 0x164c40585250556) (w 0x2ad461f843b059e 0x1ef410f802902ca 0xb3e28383ae8053 0x10fa161c0a70585)) (q (w 0xfbc03d841b814e 0x57c31c407b8b86 0xbac2e1859f0f02 0x10ec0af8a988877) (w 0x1d0c39885c30626 0x1a941f78585131e 0x1a921f7c12b082e 0x1ec1f787490512)))))))) (q (q (q (q (q (q (w 0x102420285ee80f7 0xe4601a83908513 0xfbe33b85c10ce5 0x101636885c10da9) (w 0x18d210cc21900f5 0x14c5c4440980a6 0x57c31a443b882e 0x94a21dc5a10876)) (q (w 0x1cb43bd80ed05d6 0x105c27989990a96 0x40c2cd807b0a8a 0x40e2e386d10afe) (w 0x25fc0b9885d1711 0x87421d8103086e 0x171c2d0859f00f6 0x8643ca41038f2a))) (q (q (w 0x1ec081821983ba 0x86610c807a8207 0x8642e381590ce5 0x86620d81038206) (w 0x106e03d821d12fe 0x1ec10e817f086d 0xb0a10cc2190836 0x182a081c2190206)) (q (w 0x86603d8103190e 0x158c10c838b18f9 0x80444b847501aa 0x8740ee898f05fe) (w 0x356081812b00f6 0x776029815f0c75 0x1d1210cc98f0205 0x1b5c0ee82190b22)))) (q (q (q (w 0x354081812b190e 0x1ec10e8299082e 0x29e2de80a683bb 0x40c0df817303ba) (w 0x40c095898e83bb 0x8660df81028257 0x86443e82471135 0x29c36b812b0e8a)) (q (w 0x71c06a8103190e 0x10fc03d81dd171a 0x29e117807b81aa 0x19a206acae50c8d) (w 0x100432841038786 0x5ac68183c31242 0x253c52b412b872e 0x8544b341dd8976))) (q (q (w 0x46e136811a8433 0x18ea10ec53b1939 0x8be312862713b6 0x1cca161c04105ed) (w 0x1c643a5808b17d6 0x1b9410687488117 0x22c414942f78d76 0x77431742ff8b32)) (q (w 0x1c5c1f9874883bb 0x106e48b86cc882f 0x295a054c1610151 0x12ac3ac41618b6a) (w 0x11be577864c8877 0x1ac225bc4010e31 0xeec334446f88de 0x13ce1e786468977))))) (q (q (q (q (w 0x209c331825f0dad 0x16165e6865c84bf 0x2d4225bc4b70e1d 0x9542c9459182e6) (w 0x3bc123837d0f52 0x22b42cb8a291496 0x16a42cd836b0a16 0xa40e78977156a)) (q (w 0x127212ac8250026 0x99413380ef06fa 0x73c4bb8ab5048e 0x127641280130052) (w 0xbc6216825505e1 0xbc415d862b06f5 0x10b40928255075e 0x164a12ac013156a))) (q (q (w 0x2ad447482f1893a 0x23ec17843af8026 0xbc655a83af0b1e 0x81c10682ff01dd) (w 0xcac689833d03e2 0x12fc1d98c250142 0x164c2858303060e 0xbc467c85970b32)) (q (w 0x16942d4859b04aa 0x2ad421681c70b46 0x4c01481cf12ee 0x32fc1be4255904a) (w 0xbc60928825027e 0xbc217fc50d1385 0x2ad4412837d04ce 0xc2c64480ee85e3)))) (q (q (q (w 0xb142c982bb041a 0xecc1db87ef0a16 0x7d40f780a1040e 0x71c09285a30b52) (w 0x20940e78977085a 0x95400082ff06f6 0x16440098ab50052 0xa412a800105fe)) (q (w 0x2e142c941ef8026 0x5c0f741f5984a 0x99446e41ef9a26 0x2ad409f82f104ab) (w 0x7bc61242c5904a 0x138421682c513ce 0x55c29941ef94be 0xbfe0b48914858b))) (q (q (w 0x1b021bec14f02d5 0x1ec0b243af95d6 0xeec21e40118022 0x34742e68c96893b) (w 0x14364cc88248a17 0x163e372833d0db9 0x20922c8c33d0da1 0x14342928331088e)) (q (w 0x23e2198c7290026 0x1e8c3ed8c3102a2 0x12f450c8cf9048e 0x89c292832911f6) (w 0x11f463f88e90442 0x209400987290662 0x24404787a48663 0x30c40a887a28a1b)))))) (q (q (q (q (q (w 0x1736452816a8b83 0x2492305c33118b9 0x7244b8462b840e 0x1b4426586ce8c5f) (w 0x19663c78c9c8c6f 0x85a0d1c0ef0345 0x93436e467583fa 0x32bc5c4424d8cd6)) (q (w 0x1a3e0df87b28d0f 0x1a56328820b0dc1 0x1cfa34bc0850231 0x11a2359c72d08c6) (w 0x1b4e0bc867b031e 0x42380c34117e9 0x1c0e0fe83cb086e 0x26ea391c03318c5))) (q (q (w 0x34740b58c230806 0x5640af8c228e5f 0x29cc18384868e73 0x1d362238c2a8e83) (w 0x10b41b583d50765 0x2c641d882e08ef3 0x1374223842d0592 0xec60a88d1c85c3)) (q (w 0x69e0cb81a70b19 0x1ea631e814b0c8d 0x143e2cb8cef0a1d 0x1b841108a830dd1) (w 0x5a437186e700e6 0x5e453382030ff6 0x1b9e06088590bc6 0x1b9a3dbc4d50745)))) (q (q (q (w 0x13745de46e794da 0x1f2e00d801d0f77 0x5a4039841f0dc1 0x2c6415d47cd8dd2) (w 0x15bc1d547d79602 0x1fbe1e784288fb3 0x1fd602d80ab0269 0xdf2407c0090135)) (q (w 0x13844c8437d867e 0x205e09f84c2902b 0x130c5e0813f01a9 0xcdc217807b00e6) (w 0x10bc420807b0f86 0x1ec3e1805d0dbe 0x20761e0842881ab 0x1fea413c4411511))) (q (q (w 0x1b92415c07b0626 0x279c23683370646 0x1ec03988151082 0x9d45c4882b0072) (w 0x1ec06a87c30626 0xc4c217827081ab 0x103e2078c528647 0x20ae189827111fd)) (q (w 0x80a41ec3c11315 0x10bc4154841831e 0xc0c784569057 0x21160038815000a) (w 0x257a426c01910d1 0xcc3d1442b8856 0xdd2429c60b042a 0x4c41587290972))))) (q (q (q (q (w 0x9d440b8c1290b7 0x1406a84db0626 0x12e442d83210006 0x354394860b10a6) (w 0xc4c7842d1056 0x205206ac21f000a 0x205c053432188da 0x29a26dc3370776)) (q (w 0x205c008860b0782 0x29e26d84f1066e 0xc4c13a88911711 0x35461a85a500e6) (w 0x136e190807b1862 0xc4c13a83551711 0x5bc02e83330046 0x213426d88170692))) (q (q (w 0x30c406a8c3509be 0x17610f80a700f6 0x10b44298b0b0021 0x182c618832100ba) (w 0x20ac2d1807b00e6 0x2784046885880bb 0x1972046c1cf11fa 0x4a053c6510ade)) (q (w 0x7443b640d58646 0x4c02e80d51832 0x10bc43689f48643 0x12ac25c8c35036a) (w 0xc4c13a84a11712 0x1ec61885a500e6 0xbcc26f80d50e52 0x4c2238321043e)))) (q (w 0xa3c29a4321843e 0x1cc189827502f2 0x4c03d8c310b4a 0x87c25c8c350956) (w 0x147c0d50e52 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605495595214),(8,14362820694),(9,1982587),(11,119304595562528),(20,15704932475),(23,954875284208885897),(24,8744238626131537256495),(25,1826969),(28,122607827943471),(29,39549340355385561887852304136001405064),(35,122407096840672632358789126),(36,4722915986900672561199),(44,8892389111500119351435),(46,113811735502971),(52,599225243416750193356694863919),(57,1572993),(61,1581239),(62,4058639516323945988113),(63,4427691504582923747362),(64,549504033309048879),(68,129205167079563),(69,9298240005716868825102),(70,1094498968627798199),(78,16712106168),(83,138548666654744),(84,65289927066290934544212104),(88,76473745668169972097417368),(89,999917878961709191),(90,9298276038911934242894),(93,16241320050),(98,102816552321087),(104,16712106137),(105,128655343706179),(106,113812004331643),(113,4612194984014454841361),(114,576529477887721504),(115,7932942225992777425031),(119,128655746359360),(124,136355683680375),(125,73450914385105060206190726),(129,562999987039109145),(135,1094478076094898315),(137,1135035762783256687),(141,623988277804297944960393756820),(144,76472675527300427052908684),(145,1053944577587634200),(146,15705071739),(149,9297843630667557634080),(150,864793391291850816),(160,9335174031211019190460),(163,129205234262155),(176,132506990665936),(177,136902150979729),(178,14362787926),(179,73148646090758643333464090),(180,12885426239),(181,70374650413088),(182,623997044324505297010971574448),(183,102264246067216),(184,1819509228529090594),(186,23757471843),(193,85771571404816),(194,138554170097787),(209,9150639008438073278528),(210,138554169442397),(211,316950432936816305724792897583),(212,139100771729565),(217,1121499123834839191),(219,103912238383195),(220,18777373889419200718953653516160606242),(229,563014831990071358),(238,9335137999664885547214),(241,1139543212648005808),(245,100066296062006),(246,684626314170916880),(247,15705235579),(250,614090803668355699088503988256),(254,16241320023),(258,14429921343),(265,14362001441),(267,1089941486487584830),(268,563016478237351961),(269,15052993573043837698114),(270,4722915988552020377655),(271,15704973435),(279,76169411023194641223909392),(280,1053955574985613390),(281,139104396075216),(282,549471593488007194),(286,8928800659505318387774),(294,7600923335263932358715),(296,62128312754193),(297,549489738181591066),(298,139101174456480),(300,15089999657227778498594),(303,1135009371148263485),(304,307039355139028688265558638620),(309,9335151500565276999836),(311,132504976629838),(312,1094496767792570446),(313,516155),(314,639039),(316,136905574195384),(317,8781668110263102259334),(320,7896071217903967928342),(321,837753103238774817),(323,8855495616205808009386),(324,122407429003680743806222365),(325,1134992876594987040),(327,130306020925563),(339,4353827965996921970713),(342,1121529913650372809),(351,531472590087725078),(353,128656686538895),(354,999899733127471239),(355,50032745603101),(358,864758206584176687),(359,74055672591455035493900486),(360,8855301925679783215136),(362,1053944579600900150),(363,121503618818080),(365,70730351508969949339107434),(368,1094503916497346698),(370,4612194984014454988847),(374,6715335503443319767094),(376,1053964371481288737),(378,113263389532298),(379,9150666030035837517881),(380,12885418031),(381,963875883574829119),(383,864758206584176704),(384,9187564033877646639256),(388,47152350125982890085171226),(394,174245177351918909838624457204208132227138),(395,133606435258566),(396,495439944778072078),(397,495439944778039310),(398,495439394686681102),(399,67102098324117011582468150),(400,113811735625851),(403,517962341498273838),(404,16376553667),(405,118211460325578),(406,68611041800172726217302071),(407,990878239617589387),(408,16711630971),(410,118211393175694),(417,1135012665119735840),(418,2028461339989285086507948331778065),(419,292766964349526048),(421,133606636609734),(422,8670969627573977489550),(423,4722915986902551609391),(425,1085484072456175761),(427,35969601818099635010002958),(429,131955422773392),(430,117112015798416),(432,2028466291749516060052333485178886),(433,101167351947411),(435,40047820886123415834520529503980355609),(436,7600576520709833605142),(438,6789199044230358679700),(440,1117010369157455950),(441,133055135768722),(442,133606502392010),(444,1116992773615968284),(445,1139544311555875029),(446,576509136116850705),(450,1117010364996706320),(451,131953610063935),(456,465513817597058845589155995787),(457,1135024766056366199),(458,999912929682964625),(462,4353827965996922167366),(463,62128312811537),(464,517962341498273814),(465,563016481593212990),(466,4722915982503162921015),(468,65289927052778483911098447),(469,549505682375368766),(470,563017029738184778),(471,1135009372893569078),(472,576511335744413721),(474,139104933011672),(478,72544182757539843632652302),(479,8854955130916289830934),(483,138548129538064),(484,9298239979324428468256),(485,136355683942519),(486,549504033309073455),(488,2434136767347830231678982132613144),(494,639022),(498,136354006220952),(499,12953452697),(500,68724845707293),(503,1117024659453255708),(505,62128313196576),(506,927847086824210465),(507,68725382848541),(508,74957643977119359962390550),(514,1117024661466521658),(515,38690238463189494776160333),(516,8855085735304879267855),(518,10268172335),(519,563012083009462301),(523,9150666037728257966112),(524,16913244316),(525,6862751807501083557920),(526,118209782366271),(527,4722911481653858361406),(528,47834259185689),(529,549504033309188158),(530,131956294418510),(531,481935743771074586),(532,66526359715872),(533,15772344527),(536,1139516821147566234),(539,1121499123901980838),(540,4722915988552020582462),(541,1067415239395909679),(542,50583440990237),(543,1523758),(545,1621356895795740719),(546,545000433883209784),(548,16242262243),(549,1080969473886650401),(550,1099011915446182035),(551,118761685827734),(552,118208238657678),(554,73753441132043929946374326),(555,873799495061749898),(556,999910728445075595),(558,8965964399369407094918),(560,118761685926041),(561,486447589735653418),(563,16711958711),(567,510086307918688286936800813088),(568,66528238559257),(569,1116994972370542650),(571,508956790973792285),(575,118207768830094),(576,8855491099955487432747),(578,72544183090809514660061227),(579,136905372598448),(582,999917878961684615),(583,138555109081181),(585,977381183086575648),(586,136905506644151),(588,62129655578703),(590,119303186161693),(591,136901748514951),(593,105563586011200),(596,5131754199547896714633355968577568),(599,8929066404872709161106),(600,9335106449725327892658),(601,1080977172481056822),(602,113810192121995),(603,138552290287694),(605,119305400967200),(609,113811735707783),(626,131957099716687),(627,139101174235293),(628,16241401970),(631,1094498966211584147),(633,864774699459747904),(634,56220658998787250755944480),(635,1085497266461343889),(637,563017031550353470),(639,576527278931632160),(640,1089993170043920519),(641,4353954082180255375410),(645,72542633411219573229420623),(646,1139547611231117459),(647,76473561196232233518071964),(651,100065222320144),(654,606627495841284146276619214903),(655,680106771759169623),(656,14497276039),(657,133605160050835),(660,65289410557456870878118033),(661,4243161012903638130713),(662,851247403742150682),(663,1139547611231699154),(665,999899733328797831),(666,133606435258534),(673,15053083661530871545910),(675,105563586428961),(676,136903694753952),(677,8633945489401927565418),(678,999917328266371207),(679,16174932113),(681,8781695138458473472206),(683,138554640253121),(688,121509860958346),(690,968374535937212561),(693,999899733127487633),(696,128653062004760),(697,508942496047685664),(698,122056328028307),(704,139101174210713),(706,2810217878391178372963989487137095786686824480),(708,414381198463688730),(709,508955141706620953),(710,576525630670594095),(711,1080977173152145472),(712,1080966170586767418),(713,136355146326136),(714,50581762998289),(723,553993337540182041),(728,12215066687),(729,8781695138458674839758),(732,139100771664029),(733,1121528814339899585),(735,139101174456477),(736,864793393238073377),(738,4501550554418610970686),(740,968374535937212550),(742,8855364976077250953248),(743,74962256073003291491557408),(744,1058470721364090935),(745,1842027226665943074),(746,68727262109756),(747,80273610948654),(748,1094478076094898346),(749,9298023807094353002650),(750,138548129783824),(751,999887088542490771),(752,3947959048583220944910),(753,118209782169742),(754,1121496924475826326),(755,4722884457306039967806),(756,124804368777350),(757,833228057832972320),(758,563012083009323025),(759,14942313105852063088706),(760,80273610948675),(761,614073270923579871696223854624),(762,15052993570294320398402),(763,4722915986902551748670),(764,1080944184179867760),(765,16174817433),(766,623994321104969183787210891296),(767,76171182144862937689981130),(768,130857051824311),(769,702641815480746012),(771,12953551001),(773,12483256440),(774,1139543212648169673),(775,1116972981198831736),(776,3712052378170168827653900531400730),(777,1427417854162581457445396562946634865632149570),(778,1053922586415644778),(779,657604719695413264),(780,292766965087731744),(781,62127709175822),(789,118209782366265),(791,4612203982416274448413),(795,1080992565912526906),(812,74961296842296065633665086),(820,68725584363552),(826,1089941485950525502),(829,1094477526137757862),(831,1117021362931638315),(832,132504104468633),(833,136351656632410),(835,128656685785150),(839,16174940353),(842,864774697379110967),(843,66497524733845255006347404),(846,130857454813361),(857,8855491059273289031722),(867,549504033107746878),(869,39881018436209064592321533520886038590),(873,1094505564623823031),(883,7932964745640181710912),(896,38689795687284129890050065),(897,8929188003163032305783),(910,1085473625417687185),(913,100615851294873),(916,16912957563),(919,7600761199083632918560),(924,927847636915593244),(928,136905372573872),(934,133606434627731),(935,999905230484349078),(937,105562780868657),(938,495439944778072134),(939,62127709175878),(940,508966136822898735),(941,121510599205058),(942,4722659247634904252433),(943,1117024659184681049),(944,1004422028278268104),(945,118210050654271),(946,977399330331181209),(947,12886392895),(948,4722897968104921874491),(949,100617260687510),(950,12282380438),(951,130857723322563),(952,55313890820063541456216090),(953,623978001565707162109170073632),(954,563012083009314833),(955,977399330868158606),(956,1094492921246458006),(957,131951865233501),(958,999887088743768206),(959,8855301932278463569979),(960,495439394686246926),(961,12886425663),(962,12483256427),(963,105565600006207),(964,4243165518152532975642),(965,131957100494959),(966,136351656632407),(967,136353804632183),(968,481917598943272974),(969,1139547611231781052),(970,16913399937),(971,4612167954171159003215),(972,21270102383928393440998323840176488480),(973,118211392749707),(974,8965991420966902775942),(975,47833453879321),(976,1085473625686122641),(977,102264782938136),(978,1139547611231568050),(979,968376736571383955),(980,864776900562919448),(981,118210453250190),(982,4722659249284775673885),(983,105565330817087),(984,1117024661198004336),(985,16174940336),(986,133053390717111),(987,4612231017209520439343),(988,968379483135492160),(989,133606434980006),(990,16242262139),(991,80273610948698),(992,1134987379708313724),(993,864771402066083904),(994,837749804301860922),(995,837755852756664378),(996,9298028310144627245212),(997,133606434529415),(998,1116998268422570048),(999,1135043459901522039),(1000,36574396877382818128584736),(1001,963875885588340800),(1002,819735405792378934),(1003,1094503916631589058),(1004,4612231014461546881086),(1005,102266796204086),(1006,1117010367546597430),(1007,999912927468404875),(1008,1135012671428460607),(1009,118210050654355),(1010,1085473625417654417),(1011,508963937866612783),(1012,864791193677455376),(1013,1117010367815278650),(1014,999901932352118931),(1015,66525822451737),(1016,8191327264456335310998),(1017,1139516821147631770),(1018,8191075029340084379783),(1019,138554640253104),(1020,9335142504913243226300),(1021,864771402401169472),(1022,102814740168794),(1023,1094478076094898330),(1024,122060220686486),(1025,1117025761380720704),(1026,1116998272918937664),(1027,1089988770453708864),(1028,1818735),(1029,1139547611231699122),(1030,133606502391978),(1031,116558434312331),(1032,4722897970854976249918),(1033,5940360534230187761689),(1035,113811735502881),(1036,1139547611231748312),(1037,136905372664001),(1038,66526292607008),(1039,8855364976073895190575),(1040,16712081603),(1041,136351656714294),(1042,15704998011),(1043,8375628020875564834898),(1044,517946396499173398),(1046,927847083804196911),(1047,113262583472192),(1048,14832705692),(1049,139104932544695),(1050,927821796849270862),(1051,16644964481),(1052,1085498366644265136),(1053,16108044399),(1054,545000431937011782),(1055,138554572234864),(1056,128105386918038),(1057,517946946456313882),(1058,13893034119),(1059,9298244511517398999216),(1060,118208037339289),(1061,139104396075201),(1063,9003105606937009897618),(1064,999887088743792787),(1066,1085473625686147217),(1067,33249407921889691792883726),(1068,133603213631638),(1071,580990743364321294),(1074,12282175623),(1075,4612167953620597694493),(1079,62128581632032),(1080,6604465837232668205078),(1082,589327770314104860232867307542),(1084,1116998272919207993),(1085,1117021362931564587),(1088,136902151110816),(1089,1085484072456282306),(1091,113810192121991),(1092,1071985919098314891),(1093,74960263297668294092652576),(1094,9335174031211018813622),(1095,75264524664626316098306257),(1098,1121530463808905424),(1100,7158178974346951868550),(1103,7084369463005371957271),(1106,131955220938833),(1107,1135039057962598493),(1108,35666521691354353029759001),(1110,1139544860908855483),(1113,1080992565912625264),(1114,131951059542065),(1115,1080943079768596527),(1118,1139544862251368636),(1119,563012083009585200),(1120,7084252354570109820987),(1121,999917328870465671),(1122,8191349782456284315798),(1123,8929061901822569136274),(1124,7084387452663326171179),(1125,9298280542513307254996),(1126,66496823744058005826723980),(1127,136903694032953),(1128,136903694680241),(1129,133053390708871),(1130,105563317993505),(1131,684627416971264024),(1132,58032498107127562383130638),(1133,3948044634570407501871),(1134,12953551008),(1135,122056327962763),(1136,1094477526070509718),(1137,1094477526070542490),(1139,1085498367650955449),(1140,1139547611231781084),(1141,133056477839526),(1142,122060287795286),(1143,977398780709625990),(1145,8781695138458473447624),(1146,4722929482856147451921),(1147,12953518225),(1149,16712106200),(1150,1094498968359362743),(1154,130855911104678),(1155,136355549028442),(1156,4464404833902378016800),(1157,139104932995288),(1160,85772108693537),(1161,4612194984015730270287),(1163,563012081935835168),(1166,118211594543254),(1167,118761685926038),(1168,1135024764043100249),(1169,576510785384718368),(1171,1121518367435989142),(1172,136905574195416),(1173,15973761222),(1175,1134992875588280352),(1176,136902150955153),(1177,12886392878),(1179,109413756493959),(1180,4501523518525920698442),(1181,73451025250231382111993990),(1182,16644055130),(1184,1022375945392742442),(1187,139101174431901),(1190,1022411130838671439),(1192,963856092365529116),(1193,136905372827856),(1195,118211392749710),(1196,576509136184401952),(1198,927827295346475041),(1202,292768064666533913),(1204,1134990678645514273),(1205,1117024663345487984),(1206,999901932150767761),(1207,122056126611489),(1210,1080949679992610849),(1211,128655075270710),(1212,136353804116058),(1213,4722911482202070376473),(1214,1080949682677350433),(1215,1139516821147680944),(1218,207),(1219,292768064398032928),(1220,549489738181656650),(1221,531473140380483654),(1223,16175161566),(1225,73450877491616360816525446),(1227,616564265157791339876579729574),(1228,1925342),(1229,136905171419352),(1230,999887088743792779),(1232,1094492919501873287),(1233,8928800659505587011646),(1234,1134986278518628433),(1235,1053955574717079606),(1236,118761685901462),(1238,76171219020335036124201136),(1239,508954591950536729),(1241,414381198463688733),(1242,12482764855),(1246,869297544366366874),(1247,1053959972763656298),(1248,67102983740807103183405190),(1250,544971293200973849),(1251,1121515618656944322),(1254,16712106167),(1257,118210050629785),(1258,7896026202252887867535),(1261,562985691509030944),(1263,626472924366164548418442690754),(1264,1094498968627724434),(1265,4722897966455654572094),(1266,15638225118),(1267,1974494),(1269,76171219038350535755956428),(1273,9298212957725321977899),(1275,132506319511753),(1276,1121529914053034197),(1277,8191345248616529952907),(1278,124806851911818),(1282,67101175950878481436426264),(1284,106115489857689),(1287,851247403742085146),(1288,133603012305043),(1289,1139540462862344379),(1291,999917325514842247),(1292,1121515617918664857),(1293,1121502421899804825),(1294,16175055055),(1295,1117024656970113136),(1297,563016481593065532),(1299,100615448510510),(1300,1139544860908806301),(1302,4612231017210057261081),(1304,16309379270),(1306,1117025762320244814),(1310,9187523508080217874633),(1312,481935193277063238),(1313,1139532215182966941),(1316,113262180917326),(1318,1139516821147631786),(1321,9335169527061367455956),(1322,968386083359834265),(1325,1089974476467519658),(1326,626471715514154437430172147894),(1327,1949911),(1333,16711876791),(1334,1925335),(1335,8966117537701804040339),(1339,8855121781696299016225),(1340,1080981568514555993),(1342,1080966173405634672),(1344,16175169729),(1346,1117024663345430617),(1348,6604483882421463040082),(1349,133055471313042),(1350,113810192146567),(1351,1761487),(1352,118211392790675),(1353,75264192524147749270519960),(1358,999899733328871571),(1361,1116994970424639603),(1362,4243165518152532975645),(1365,4501523530070524289086),(1366,1135039063197180016),(1369,118207634554904),(1370,16913350779),(1371,106115490054301),(1372,50583440990233),(1373,999899733328863374),(1374,136347495669789),(1375,968374534997680271),(1376,864770297587572761),(1378,1139547607875936432),(1380,819741454247182390),(1385,1116992773347090489),(1386,8855256858896579870752),(1389,136905574121665),(1391,133606435012778),(1392,1053959970750283865),(1393,100063947497526),(1394,576508586428203033),(1396,684615868742893592),(1401,122105197422654854925770786),(1403,1094492920843780243),(1405,12214722614),(1408,133606435135701),(1409,119311374639250),(1410,1925327),(1411,113261912383542),(1412,842273196279382070),(1414,106113610752145),(1415,116010960470195),(1416,1094478076094660755),(1418,936836693155233932),(1421,106115221553297),(1422,128655478448306),(1423,355820107844632593),(1424,103366643761299),(1425,819733754846781494),(1426,122058005364790),(1427,999912927468429451),(1429,864793393237540897),(1430,508963937799643153),(1431,16913465473),(1432,36876296263881447094837295),(1433,453136230334535913870138818642),(1437,873796744135131270),(1438,8966135548799832473746),(1439,614073271218727776875710906400),(1440,6161743979463571816470),(1441,105563317551137),(1444,8781708649256550088842),(1445,8855437030921435578384),(1446,1071976021816295590),(1447,50033282474013),(1450,968390481809039554),(1451,15168364751),(1452,8929224049003488002194),(1454,1139544860371943580),(1456,136905372663992),(1462,963870386017198219),(1466,13960339591),(1468,999887088743727243),(1469,9187564047075276095689),(1471,4169256928722756689952),(1472,9298240007917839073450),(1476,507950),(1477,105563317329944),(1479,117659958960218),(1480,102266795933759),(1483,100061799694365),(1484,4501523518525920698394),(1486,133055739748507),(1487,9150404799260976144438),(1488,4612194984015260295197),(1489,1139547061408858300),(1490,2914864813214439653390),(1491,999901931882307726),(1493,999899733731573907),(1495,999901931882307729),(1496,576511335140163601),(1497,864793943195304000),(1499,896281202939060246),(1501,12416393279),(1504,122056059527303),(1507,8154420235271450837128),(1508,136353804386393),(1511,85772107890721),(1512,9335052407079487930525),(1513,16912711773),(1514,58639839069354975732777094),(1519,864793943195303969),(1522,8191322743262038540422),(1523,999917325514940563),(1524,15973228699),(1526,963883580156223566),(1528,102814740168732),(1531,1044952773643403353),(1533,9297978718315480530976),(1535,130851682730118),(1536,84122774093878),(1537,119311374590104),(1538,12953264273),(1539,517963990832963606),(1542,4058765635258407272490),(1544,508942495779250208),(1545,4888650045273050160951217225138208),(1546,576511335945928736),(1548,837749804301860987),(1549,102265051635847),(1551,1974479),(1554,131957099815024),(1556,999899733328896147),(1559,864776894657339417),(1560,105565599522880),(1561,67103131485916270311710809),(1562,131953878589552),(1564,999899733328871577),(1567,1139544310817661106),(1568,56825306493165181198278796),(1571,927843786075037774),(1573,9298276039463032807607),(1576,563012081130143773),(1579,129758144315562),(1585,999899733127544985),(1587,83572547919905),(1588,12349530262),(1589,5756041752418271633441),(1590,76473450376141908490027165),(1592,138555177189569),(1593,819743103312715800),(1595,549472143847800858),(1599,1139547611231748280),(1601,122060287959235),(1602,102266795712559),(1603,139104932995265),(1606,128655343706227),(1609,1080966725309087856),(1611,70374918914128),(1613,1053955575388168256),(1614,576527830432464958),(1616,4243142982560129671193),(1617,106115489988753),(1618,133603750527158),(1619,16711876801),(1622,1080969473349263407),(1623,128656685785135),(1626,1099011913835569335),(1628,8929278077354871537843),(1629,1117021362663121002),(1633,113812004118673),(1639,999905782857687197),(1642,999917878961627271),(1643,576527830432464955),(1645,549472143847866410),(1646,139104933011640),(1649,139104933011649),(1650,139104396075184),(1651,1139541011677962287),(1653,292768064666468384),(1657,927847086018904097),(1658,1053921484755968033),(1659,576525630872182843),(1660,1139547611231649980),(1661,14965981262),(1662,4612194960923368480800),(1664,131955220668463),(1665,70374918848544),(1667,4501523500931586908202),(1671,117655193960495),(1672,1139547611231772854),(1673,128656685883470),(1674,136905372475552),(1675,7600923328665922953231),(1676,1053947876122378273),(1677,1139523965154091055),(1678,70374918914080),(1679,117660629778495),(1680,122608432103487),(1683,16913244361),(1684,1974487),(1687,128656685785178),(1692,73450914515723744326377606),(1693,15168430265),(1697,14966014030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbcc60c8b3b09dd 0xa3c3b7844706ea 0x174009821f09be 0x152a02ec32101aa) (w 0x35603985c30b7a 0xb32147cd010599 0x1e6421442f389aa 0xc860da827f05f2)) (q (w 0xc8e0be86010405 0xcce05f80b90c1d 0xd5607a80570269 0x592250c05f12ad) (w 0x136e0f4854114da 0x13be07a80f30c1d 0x173a278c2eb058d 0x152e38b8379028a))) (q (q (w 0x7a42a08d2902c9 0x16b44098b888b9f 0x1ba42e787490cb6 0x11dc38b46018a76) (w 0x2bc0aa895706f2 0x1d24341854102ca 0x7a409f853b0b9e 0x13845d887168edf)) (q (w 0x18e41bc85b70806 0x1674300815f02b2 0x1a0c2a08165085a 0x1dbc0f4813f0a76) (w 0x11419a854a8c03 0x2bc19984ef0cb6 0x180409c813b017e 0x15040b2842d0b9e)))) (q (q (q (w 0x183a022c53b03d2 0x18c030833315ee 0xbac028861a89df 0x59402284ef0e2e) (w 0x14ec26d87430a82 0x14fc05d81e90d06 0x152c69487b08a97 0x152e0f4854102ca)) (q (w 0xc72300c0af0e9d 0x183c1b783b9057a 0x16ac02d80570666 0x1c5c1758051085a) (w 0x14fc05d804509de 0x136c3a1854102ca 0x11629d81e90d06 0x2fc559814f0c2d))) (q (q (w 0xb3c4fb43338172 0x10b44f582bb05ba 0x206415d82ad09b2 0x1d044e389f91252) (w 0x159a156c4751042 0x14ba167c48311ce 0x247216ec52508aa 0x44fd44558172)) (q (w 0x157c2f4809b0f92 0x7542898b3d0f4a 0xf4c1ed842d0252 0x4a605c80bf074e) (w 0xa2a26dcb790f91 0x136c0ac828b8b3a 0x75428987a50abe 0xe9c1dd8b3d0bd2))))) (q (q (q (q (w 0x2a3c09480b9017e 0x2ec116854b085a 0x7a42a081650a7e 0xe9e2ce85cc8253) (w 0x3cc42744db8776 0x13be2168159026e 0x4041b7808f0a29 0x10b409b813b007a)) (q (w 0x14540af84da8a2b 0x173c547822d09de 0x59429f80bb0252 0xd6a26dc1e90a82) (w 0x434260831100da 0x4ec14a82990586 0x157c1458159026e 0x20044e384db0a4a))) (q (q (w 0xeec21689990002 0x152c54781290b9e 0x2ec0f4854102ca 0x10b44f2406d8a7e) (w 0xee42838ada8587 0x1b416185b708b6 0x14fc05d842d0252 0x7a42a081650a96)) (q (w 0xa2c292826a80db 0x152c1dd822d0002 0x1b40f4854102ca 0x1152094c53f0176) (w 0x18c03085e906de 0x237c2e6426b8eee 0x167405f80b90bd2 0x4a41dd85cf085a)))) (q (q (q (w 0x5942a583d304d6 0x14fc05d81e90a82 0xe9e2e783a68587 0xe9c22ac15706a9) (w 0x9ac09483bb085a 0x15040b2854b07a6 0xb0c29f80bb03d2 0x9402d85cc88b7)) (q (w 0x11f40bd8563031a 0x9ac1dd85cf0b3a 0xee4283854b07a6 0xb0c22d85e905a6) (w 0x7a42a08165085a 0x472012c53f0176 0xe9c0ab804d04da 0x403683bb045a))) (q (q (w 0xaac4e3812901e6 0x942a583d304d6 0x2ec0f4854102ca 0x55c2e6411d8a7e) (w 0x1e9418780850232 0x173c2ce811d11d2 0x4a407980010776 0xf4c13582ab138e)) (q (w 0x594012836f0a96 0x14fc05d81e90a82 0x17e467e87c2804b 0x1a5c28c41198f82) (w 0x464026836f01e6 0x329446f8a17138e 0x10b4000828b02ae 0x173c116853f0176)))))) (q (q (q (q (q (w 0x15040b2854b0776 0x2e24012806d03d2 0x945ab82dd0b5a 0x14fc05d822d0a96) (w 0x17340f4854102ca 0x173c2ce802516ae 0x7a42a081650776 0x1b648b86e0804b)) (q (w 0x2de208cc2eb0c35 0x3fc2ed411d82b2 0x73c17c88e1144e 0x65460641298f06) (w 0xbac2d780ff11c6 0x3f44c9417b84ea 0x4a40be817b0bae 0x1e0c35184470d3e))) (q (q (w 0xbe42bf82ab0882 0x107404641298ece 0xbe43c186a3039e 0x4a63b3812902f7) (w 0x119413d80211081 0xa2e13a831308d6 0x1374161c7970d3d 0x1a641b282c285bb)) (q (w 0x176a161c65f0816 0xe9e04485d701fa 0xa2c0be81f70586 0x1a641b282dd0f06) (w 0x15fc094865f0816 0x9ea145c27505f2 0x9d4189846b126e 0xd9416e828b02f2)))) (q (q (q (w 0x197c20582750d32 0x31a2145c2f90252 0xa2c10282c38182 0x80c22f8b588517) (w 0x814060842d0f4e 0x102e544820085bb 0xbe40be81f7074d 0x15bc2058b330f06)) (q (w 0xd9422484410b5a 0xa2c3c182dd0d32 0x4a417c857f09fa 0x2240d983f883ef) (w 0x2840568a270c82 0x1e0c16e869903ee 0x13f4145844905f2 0x1fa2094c7670252))) (q (q (w 0x31409f815711ea 0x4a413a85a10f0e 0x10b417d83b08367 0x19040b485a11332) (w 0x25340bd41f785f2 0x3dc13a84fd11c6 0x5ee17c869f0f06 0xbac17c89390d31)) (q (w 0x1654310428b84ea 0xa2c3b1813f02ae 0x7dc34f817b0d46 0x1e0c07b872305f2) (w 0x10040d981290ade 0x3144da81ea8253 0x6ce642843e82f7 0x57c5e98bb10a2d))))) (q (q (q (q (w 0x16840bd813f02b2 0x4a403d82750afe 0x1d3444481008253 0x10b45f341f7888e) (w 0x4f40ac8c1a8517 0xb7621680bf0276 0x1af21d3c1590515 0x1a8c13e82f900f6)) (q (w 0x4e21fcc9a30763 0x287438a440b82be 0xfe426784d50e8e 0x1a43518013085e) (w 0x1a8c1d880bb0026 0x18c16e406989d2 0xb7626684fa8177 0xec603d8bb30dcd))) (q (q (w 0x1a421fcc23d0dbd 0x137449d441d80f6 0xe461c8813888b7 0xfe2235c0ed0cc9) (w 0x1ec417816900e6 0x4a432843f98f7a 0x290432a44db8cba 0x13be06083a889d3)) (q (w 0x193427dc4d51711 0x141e2d78809085e 0x4a28ac7bb00d1 0x172c64e85710f76) (w 0x190c2a08021003e 0x141c216864f017a 0x80a2cac27f1716 0x150432d86430442)))) (q (q (q (w 0x193c2e58c9d0a72 0x17045c58507085a 0x4fc2ca813301ee 0x9fc3d48c6700b6) (w 0x17361d286428b57 0x3dc2e085ab02fa 0x172c02d85950266 0x4fc63387a90a0e)) (q (w 0x9fc5c5842d0c9e 0x2e2c28386c68b2b 0x99c07d45ab84fe 0x170405385710026) (w 0x162207dc7a90c96 0x10bc69c45898802 0x16ac2a0864303fa 0x193c13f859501f6))) (q (q (w 0x20cc32e45cf885a 0x14e432d8b2b0b12 0x3ec2d585410c86 0xbac216864f0b2a) (w 0x10bc32685cf0caa 0x190c24a827f1686 0x7f429c85410cb6 0x3ec216864f0b56)) (q (w 0x17320fec27f0b2a 0x9fc5c5864f092a 0x10e432d4495885a 0x193c28385cb092a) (w 0x8f413f8b8b085a 0x10b432785070b96 0x9fc2ca80fb1716 0x193c2e5823c8873))))))) (q (q (q (q (q (q (w 0x236c1a58654892b 0x5d415e86410c9a 0x18fc16080470c0a 0x13f4326864f0c92) (w 0xd8402a831c808f 0xfb464b833b0672 0x172c329863f07e2 0x10b4327827f1686)) (q (w 0x2db202ac42f0c9a 0x15c4f0813303f6 0x116c2238b490012 0x193417482eb0caa) (w 0x196c41986428267 0x19741ce85390a82 0x11c02a89890802 0x4cc078864d0c9e))) (q (q (w 0x3ac3208b8b092a 0x10b4217827f1686 0x2622023c13f0b6a 0x10d421987550732) (w 0x2cac24a8133008e 0x141c0fe80eb0872 0x2d0c2da813f18ce 0x10bc326842d0c9e)) (q (w 0x9fc2ca80fb1716 0x285c14588d6808f 0x9fc166405591be 0x3ee407832e81e3) (w 0x4ce2998c291409 0x192c2e08bd1014d 0x11c13f87a9027e 0x1541d2864e82eb)))) (q (q (q (w 0x4fc0998c730c86 0x11c0ba85070b96 0x11e633827f0f52 0x171c32d8c870cad) (w 0x1f9c32b41338b86 0xcdc0d781c30c82 0x11b40c8807100de 0x13a44c7828682eb)) (q (w 0xaf41648b15066e 0xcd45a0864d11d6 0x1a40e4853f18e6 0x19720c8c07b0c86) (w 0x109c32a41fb8266 0x10c22c819083fb 0x3fc322813b0142 0x15c09c803702ea))) (q (q (w 0x6462de81fa82eb 0xcd456f81fd0c99 0x1164328840302ea 0x15c09c804301d6) (w 0x1952021ca1711ae 0x193412982eb1332 0x1e8c09d80ed00be 0x10c3f180b90c8a)) (q (w 0x191c09f863d0806 0x1aea021c651008e 0x2ec435841758b8e 0x1ec44641fb8c46) (w 0x15a20fecc8704ca 0x2b140c3818b0712 0x94e13285bf16ba 0x62c1c788311525))))) (q (q (q (q (w 0x16fc1298ac5030e 0xa1e2e3872c84a7 0x125c1208be911b9 0x94c52d8a13163a) (w 0x90613281fd00f6 0x67424b849b08c9 0x5fc12081d90012 0x284c52d8ac50316)) (q (w 0x99403d81fd04a6 0x22b452e8a1283fb 0x28c35d424180f6 0x261435842538cae) (w 0x10bc1ca42c180f6 0x5ac19b868e8593 0x208c1f986bb063b 0x2e7c1608255027e))) (q (q (w 0xb060fe807b02ca 0xcbe67288711639 0x9d4189890506b1 0xc1c1038181065e) (w 0x6fc3478a810526 0xb0403d878f04ca 0xcbe0fe84d902be 0xcbc05181330639)) (q (w 0x1ec0fe81651792 0x3472099c13f0582 0xefa0c1c39f0306 0x57c0c142c184a6) (w 0x2f2441b80690582 0x59409f813303fa 0x14d20c1c5bf00f6 0x34ec4bf817f0316)))) (q (q (q (w 0x9ea18ec999088e 0x25fc0ce817f0006 0x49c2178d3b0862 0x138439741278b6a) (w 0x22f428481270b6e 0x60c2df831d163a 0x2f240af813f04ca 0x95409981fd106e)) (q (w 0x1202093c2650c0e 0x10fc33f8c870b8e 0x3562e380d48307 0x1cc0c185bd13e5) (w 0x7f624583188307 0x1ca13dc25303e1 0x95459743199a2a 0x296a12ac0730632))) (q (q (w 0x1e5441b82650282 0x1cc03d818304aa 0x114c40c4255832a 0xc2c08289c70a1e) (w 0x14943c98cf90652 0x49c2188a5b14be 0x1ec3ca883704ca 0x60c12a819500e6)) (q (w 0x9562ab8072820b 0x4145978d29024d 0x26b20c1c0730306 0xe2c1f182b505c6) (w 0xa34241881b0ac6 0x90e0398c870486 0x9520c8c19100e5 0x1cc0828183190e)))))) (q (q (q (q (q (w 0x60e0df8072820b 0x1e5218ec1af10bd 0x1ec65c432f8306 0x5040eb814100e6) (w 0x60c039807b106e 0x22a40c84183865e 0x208c2d0859d02ba 0x1cc03d8165040e)) (q (w 0x71c64384d914be 0x60c0398293052e 0xcbc1138836865f 0xcbe0c180730526) (w 0x1cc1498227165d 0x1b520c1c32f0306 0x16f436b432f8b86 0x99467181d6866b))) (q (q (w 0x1cc03d88370f2a 0x321c66d832e83af 0x91c0e3859b04ca 0x336c19a432f80e6) (w 0xcd612381c70b36 0x6fc1f38d290485 0xcd411b82390632 0x60c0eb832f165e)) (q (w 0x1a20c1c10500e6 0x146403441d79a0e 0x8e61af82a6846f 0x49a121cc1f04dd) (w 0x2e8a137c07314be 0x2a0403942a789fa 0x167c2cd84908633 0xcbc175893c865f)))) (q (q (q (w 0x12ac06a8243020a 0x1cc12a8c870632 0x956082831c8487 0xa1a18cc10510bd) (w 0x207c2cf878105d6 0x90c31a80d509c2 0x171c18c80731946 0xc662e386d081ab)) (q (w 0x35218ec5c70ce5 0x50403440d584aa 0xcbe121879484ab 0x1a4405845318fd) (w 0xc641138cdb0392 0x41403d859b02ea 0x99412382430306 0xcd603980d5065e))) (q (q (w 0xfbc63b80ed120d 0x9941348335080a 0x166c06a8247065e 0x356121810500e6) (w 0x1ca197c243106d 0x1cc0af8881037a 0x14c2708712866b 0xcbc19a85c70c6a)) (q (w 0xa1a06ac24301aa 0x157455b433581da 0xcd418e88bd00e6 0x1cc0c184b10632) (w 0x72434e82350486 0x354082859b0632 0x90c0a0844900d2 0x50603981830962))))) (q (q (q (q (w 0x2d7211ac0d514bd 0x14943d28cf90706 0x1cc0ac8ca100d2 0x9bc18c823502ca) (w 0xa4c10382290322 0x1cc03d8141052e 0x5d406a82430306 0x356121807300f6)) (q (w 0x1cc121807b02e9 0xc6467181d68283 0x91c12181050b36 0x50403980d504ca) (w 0x3561218795065e 0x1c2a082c7a500d1 0x89c03941418b7a 0x75e23a85670307))) (q (q (w 0x157c2ad81bf02d9 0x50406a84d703ae 0x9e20a0c073190e 0x3520a0c1410306) (w 0x301a0b6c42d1332 0x28c63f806917ee 0x5d40ae81910316 0x1e540b6807b02ca)) (q (w 0x6460a0818300e6 0xc7414a80ed0a59 0x7242cd89470322 0x3540c18d1100d2) (w 0x1e540b681270632 0x1cc03d814102ea 0x1ec42181748323 0x9a418e80ed048e)))) (q (q (q (w 0xc640c181910526 0x1cc3ca816d024e 0x1a20b6c141050e 0x3540b681759a22) (w 0x504039879500f6 0x35442588368283 0x2e240a08b2f00e6 0x144403440738b42)) (q (w 0x506039865881ab 0x17da0b6c0731939 0xe420e418380e6 0x1220e4c7d30323) (w 0x5fc3d9404980e6 0x19542b6865c83af 0x1c642b68710846b 0x81c45485708487))) (q (q (w 0x25dc55a8cdd0456 0x5940e385a30b52 0x10b40148331039e 0x28c023889e8457) (w 0xa1e023864684df 0x1b5a18cc14f11ad 0x9cc5c8831d8252 0xcd603983a4865f)) (q (w 0x2ec21a5c073080d 0x1024389435980e6 0xe0e406806886c3 0xcc67d80a30c99) (w 0x876039821c871f 0x1a20edc4fd03b5 0x111c03443958a26 0xe9627e85308733)))))))) (q (q (q (q (q (q (q (w 0x11221dfc79d00d1 0x142403443ed89fa 0x76627e81d887df 0x5aa1b9c4fd06e5) (w 0x1cc68e416b80e6 0x1016292806887e3 0x1552203c0730ab1 0xdac034440980e6)) (q (w 0xdbe1b7806886d7 0x161a20ec07309d5 0x1cc681442780e6 0x10ce0398c968863) (w 0x1a20e7c1cf00d1 0x74c03444358a4e 0x7460e8806883a7 0x13b2142c0730509))) (q (q (w 0x13f4403443980e6 0x112627e8802888f 0x1a222cc4fd1195 0x1cc4ac446591fa) (w 0x122e47480688903 0x294a248c8e100d1 0xdec034449589fa 0xc5e18b806886f7)) (q (w 0x1a224bc07313c5 0x1cc4bd44d79422 0x13ae0398cd689d3 0x1a220fc073083d) (w 0x1cc309437586ea 0x141e27e88d289db 0x1a2284ca6f00d1 0x2c04034450f9462)))) (q (q (q (w 0x144e0398c148a23 0xc5228cc4fd118d 0x13f45ce431580e6 0x149e58880688a4b) (w 0x1a2296c80b00d1 0x176403445319896 0x155e33d80688aab 0x31c22acc79300d1)) (q (w 0x32d4034455d89fa 0x15c663f80688ad3 0x1632226c44d00d1 0x33e4034458780e6) (w 0x16360398cf68b13 0x1d722cacadf00d1 0x13f41e5459b80e6 0x167627e8a5a8797))) (q (q (w 0x1b2a2cfc4fd1469 0x13f43da45a180e6 0x16ae61f80688b47 0x14022dec0730c21) (w 0x13f407c450189fa 0x6000806881f3 0x2cfa2e0c9a100d1 0x43c03445c380e6)) (q (w 0x171e6528068821f 0x1a2291c52300d1 0x13f405a45cb9326 0x17360398922816b) (w 0x23aa2e7c0730bcd 0x238c03445d789fa 0x14be29780688bb3 0x1a2194c32900d1))))) (q (q (q (q (w 0x1cc27a45e79032 0x17de03987ac89eb 0x1a22f9c0730be5 0x1cc57245358a6a) (w 0x181e03988108c0b 0x1fe2307c7ff00d1 0x1cc27f461189fa 0x13f4039823c89ff)) (q (w 0x4ae039812a847b 0x4a138c27100d1 0x2164034401389fa 0x117622e80688c27) (w 0x2a2a257c4fd095d 0x13f43de465989fa 0x17f603985fc8cbf 0x1a233dc4fd0e05))) (q (q (w 0x1b4c034450d8a1a 0x1a0e039872e8cff 0x142a0b3c4fd02cd 0x1cc380450b80e6) (w 0x1a5e03987688d1f 0x19d21dac3b500d1 0x39233ac07309fa 0xb8403440e580e6)) (q (w 0x1a763a6806885c3 0x1a2351c7d700d1 0x9ac03441f783ee 0x1af63e5806884d7) (w 0x1a2190c0730641 0xab403446c78ef2 0x69e03981a6855b 0x1a21bec07306f9)))) (q (q (q (w 0x13f410b408d811a 0x116c034421780e6 0xfe627e83f888b7 0x7ea1a7c073069d) (w 0x13f4120407380e6 0x1a6115806883f7 0x1b42115c4fd1971 0x54456042418efe)) (q (w 0x17c079854689fb 0x10bc09f813b026e 0x1ebc09487e08d97 0x1ad409486c08da7) (w 0x1c0629f816c8dcf 0x27a381c42d17c9 0x25406d838d0222 0x19a432e409f8766))) (q (q (w 0x149c1b7809e81b7 0x10b405c87e303a6 0x44638187d4813f 0x2e221c6c0f902d9) (w 0x1a6a2d7c5af09a6 0x4a63538b890252 0xc76139831d0d99 0x1b8c36e88670cc9)) (q (w 0x1b361fd83f08d4f 0x1aea381c151008d 0x300418f47158e02 0x2b2450b8622863f) (w 0x1cbe216883106fa 0x190a3a0c14507e1 0x1cbe1dd83d90e5e 0xfec1ed87410c85)))))) (q (q (q (q (q (w 0x107c35f47418776 0x198435a8afb0e82 0x2c541be86228e83 0x1afc1ed86430a02) (w 0x1ad43a08ac9083e 0x1ac40f582bb061a 0x1d6c57d83bb085a 0x149448f83890d5e)) (q (w 0x1494358891f0e5e 0x14962e786b4861b 0x2bec0f5830d02ca 0x1cbe1dd83f0861b) (w 0x1ad43a0c40307e1 0x7ac09f87478776 0x5143a3474d8cc2 0xfc45cb86608e8f))) (q (q (w 0x1d5633083bb0296 0x1aea3a3c7470cc1 0x1eac1128b230fca 0xfc421981490c46) (w 0x1aac3a38643172e 0x1d1e33083bb0eaa 0x5943a68afb0a49 0x7ac0b645258e8e)) (q (w 0x1d3609386c08e8f 0x2bec35f841f0d69 0x54449886aa883f 0x1d6e0a286608eab) (w 0x285c1d388df0fa9 0x6f414b475d885a 0x1aac311866104d2 0x4fc0a8814f028a)))) (q (q (q (w 0x52431147638c86 0x52c3558763180a 0x54c2c086aa8ed3 0x16063b486610ec6) (w 0x2a41aa854d0fa9 0xb421680af07b2 0x14a404b87d4805b 0x237c60040a986aa)) (q (w 0x1abc52180a907b3 0x2ac08585288153 0x1abc52180a90fea 0x1c40258c008153) (w 0xeac35f410b826a 0x1f6c0548afb07be 0xb40b281eb17a2 0x188c01986af1486))) (q (q (w 0x1d8c3b486610b02 0x23343ea402d827e 0x1ac02b805b1592 0x2f04564406b8272) (w 0x37a035c06b0153 0x12c0838c01030e 0x1ac03b80710216 0x15c02d831e80d7)) (q (w 0x4fc015803300d6 0x3014355402d805a 0xb601686610296 0x1ae016875b0c85) (w 0x1c613481bd1945 0x190c03881510d55 0x1aaa016c06b005a 0x1604311406b82a6))))) (q (q (q (q (w 0x2c34311402d805a 0x19840a286430292 0x52c3554071827e 0x37a038c66100e2) (w 0x42e09f81079802 0x2a603880a912dd 0xc7e02b805b0fa9 0x14a605483df812e)) (q (w 0xf7c05480570215 0x1ba085c0710152 0xa2c18f43df830e 0x1abc3b2804d07be) (w 0x15360858071027e 0x25b4079826d1881 0x1c401680dd01b2 0xc7c1ef426d8216))) (q (q (w 0x9b6085813f04da 0x1e3c4b683af02d9 0x1abc136804d1432 0x1c4016813f03d6) (w 0x153408580d915f6 0x1c206cc10b044a 0x14a4070410b87b2 0x1c406c813f0216)) (q (w 0xc7c56485de81b3 0x3640138071027e 0x62408340278152 0x1c409f83e713f6) (w 0x9c311806b044a 0x9c03586228153 0x2b243ef87d481b3 0x15d409f8107951a)))) (q (q (q (w 0x157418b410b80e2 0x1afc07188ef0d72 0x6241d586bb01d2 0xf9c1d781bf0316) (w 0x135408b8263044a 0x1a341768849006a 0x7ac00180f516f2 0x1ac401686c1027e)) (q (w 0x188c03880d90216 0x41f040e9804e 0x3845e38229061a 0x4ec00a8d2701be) (w 0x3a460087d5026e 0x2a406c85750216 0x56038802d027e 0x1afc3ec848d02c9))) (q (q (w 0x7ac14a822901ba 0x25c3ea868d09aa 0x4dc00a81090d62 0x1ad401686c1027e) (w 0x188c03580711802 0x54c311406b804e 0x38c59240a9804e 0x1aac14c81bf0d76)) (q (w 0x1a3409b80cf0152 0x1b0409f806b01ea 0x9c3118071005a 0x25c08386b1002a) (w 0xcc038813f002a 0x7ac040868c802b 0x98c1d7875d0f1e 0x53c311875511ba))))))) (q (q (q (q (q (q (w 0x190c0a886ab027e 0x9e0168071002a 0xebc3ae878f0e8d 0x1d5446e802d04c6) (w 0x1c409f814f0c46 0x5432181510d56 0x132429a884680d7 0x1aec0c0802d00d6)) (q (w 0x6f414c818f004e 0x1aac09f814f0c46 0x9e00a864302a2 0x91c0138ae31445) (w 0x188c3aa88dd0d7e 0x4fc0a8814f0d56 0x190c038802d0d82 0x9d40b64015802a))) (q (q (w 0x1aec608868c804f 0x1c613188dc80d7 0x19da04bc51b0811 0x54c0b740a98296) (w 0x306427540cf9862 0x1b0c0a5866281b3 0x37e1dd816a81bb 0x24aa074c46b0dc1)) (q (w 0x2d32083c00b16aa 0x139c143410985be 0x4fc46e410b827e 0x324603411784d2) (w 0xa02064c8290d2a 0x9bc064416f82a2 0x42a064c21303d2 0x42c0b782130786)))) (q (q (q (w 0xd4c306416f822e 0x108c24b844b0dc6 0x1b6c5a180130dba 0x1b2c1aa87c28313) (w 0xaec0c48817085e 0x4fc0a884fd0db6 0x540b780a10a7a 0x42c59582730192)) (q (w 0x45c20884130426 0x13f421781888193 0x5a436d82bb17a2 0x42c08b80c90e06) (w 0x104409f82130a7a 0x285c3e140c98826 0x42e216828b11be 0x32409f828709fa))) (q (q (w 0x2e2404085f882df 0x4c46f8a1710aa 0xe9c216853f04d2 0x2312040c947040a) (w 0xdcc21684130666 0xb40408411074e 0x20609f80c900f6 0xe9c04080f50721)) (q (w 0x9a4064813f085a 0xa1c0a8816e8103 0x54461740818102 0x5be04080c9850e) (w 0x9cc4ae8049179d 0x1f8c05c86630592 0x6260a2853f027e 0x6f4037818d1635))))) (q (q (q (q (w 0x180c02b8139006e 0x4fc2168a170312 0xde0a2807b005a 0xdc10989510a55) (w 0xb40a280130cde 0xb60b7808100f6 0x194201bc42d0085 0x84c0938645154a)) (q (w 0xfec016863d006e 0x5b2016c16f0102 0xcc14340439a02 0x1d4c5e087c280df) (w 0x1af40774081836a 0x135417f416f8026 0x140422341898d22 0x63600c801b0922))) (q (q (w 0xe40c680130311 0x1a4400d80190922 0x236437140198ff6 0x1a4426a80510d7a) (w 0x1fec02d86270682 0x5a4355816f0e02 0x643fd869109aa 0x10742558c568033)) (q (w 0xc4c1d885d907f2 0x6e1a08bb309aa 0x104257859501dd 0x4643704039807e) (w 0x62429f85950dc6 0x6c3558bb30072 0x15c31384e3195a 0x643e18041007e)))) (q (q (q (w 0x6602887fb0d22 0x59200dc33702d5 0x1abc29e80f9138e 0x1d9a01ccafb02da) (w 0x149413986a90b7e 0xe600980390dce 0x5941f1840d0479 0x4c15c82b515f6)) (q (w 0x254a08cc0390d1a 0xe419e86bb097e 0xfb45ab4169866e 0xcac01c82ef02df) (w 0x107c19b81690d62 0x5ac36081190366 0xfca0b4c0150776 0xcac3584189802a))) (q (q (w 0xae463686bb0312 0x4641dd82b50d5e 0x99c2cc83070606 0x1b04292841302d2) (w 0x5424940398072 0x144c38740398072 0x2fb208cc2c1099a 0x5b408c8a79099a)) (q (w 0x6cc0b2853d0026 0x274146859707f6 0x321c093813f00f6 0x16cc19684f4813b) (w 0x4c653847d0a4a 0x229403d81650a7a 0x16d4643809d0a36 0x5740af813f085e)))))) (q (q (q (q (q (w 0x276216812702b2 0x57c09f842f0d05 0x10b404e8bc902b2 0x9f4373409d82ba) (w 0x27604e855c8233 0x57404e8bc90d05 0x10bc09f815902be 0x173c328409d885a)) (q (w 0x6265e483f082d3 0xe820c6c0c50639 0x2b5435841eb8146 0xe8c3984229802a) (w 0x9b60518c070e66 0x193432e87b70cb5 0x1c5c05a84e884df 0x1ad2136c26d09aa))) (q (q (w 0x9bc136801517f6 0x1b02136c1651792 0x9be00a86b50206 0x4a4019855d04d9) (w 0x2740c6842d085e 0xcc0b4418d80f6 0x9b6216807b02ca 0x212c140cd011711)) (q (w 0x634217826d0d0e 0xa36643828084db 0x11a411482bd03d5 0x1a1c0c0818f1096) (w 0x5942da828d1792 0x31c216842f00f6 0x10fa0f5c18d04da 0x7ac14c81bf1a02)))) (q (q (q (w 0x634093809d085e 0x1ec0b28675085a 0x1ec04e817b085a 0x63613985ce813b) (w 0x1ecc095c3370255 0x2e2c5bf865719ca 0x61c69d83ed0c82 0xa1c3278647040e)) (q (w 0x7ae04e842d0066 0x19a41dd8b611791 0x136c32e8aab0cae 0x8a632786510026) (w 0x159a136c47d17ed 0xfcc32b427388fa 0x2c42ad85b30c22 0xa1c2da826d04e6))) (q (q (w 0x115a139c64b0c9a 0x126c0a3859d1642 0xe9415b88f307da 0x10bc21685b5054e) (w 0x11e424c8656828f 0xfec2cb814708da 0x2f2415384ab07e2 0x1934114864b04e6)) (q (w 0x7ac04e8287085e 0xa1c0c44147885a 0x9b41f841898806 0x99c31e84030312) (w 0x19343288229028e 0x274217842d050e 0x31ac3e1414783d6 0x51e01981468313))))) (q (q (q (q (w 0x8a630b81530f85 0x9b63688b4f0ce5 0x121c1ae890b08b1 0x2fda139cbc908ea) (w 0x2cb44c3846d040e 0x29ac5e441bb8376 0xcdc3d988a4851b 0x10b414688d502d6)) (q (w 0xa3604e8033085e 0xf0c53c81bb0c8d 0x23541398bed03da 0x171431341bb82ca) (w 0x229419f84870c72 0x235426a816b066e 0x1ac41c78c0683db 0x1d9c0dd81ed0e1e))) (q (q (w 0xa340b2853d1266 0xcc009842f085a 0x121c45241bb813a 0x23540b541ed866e) (w 0xcc1f281ed0776 0x274216842f0376 0x14f400982cc8377 0xd74447849483db)) (q (w 0xfec25b823319ce 0xb3426a8caf0a26 0x350a139c53d0026 0x235400982730092) (w 0x5fc33d42738a7a 0x5943868049030e 0x6ec009842f085a 0x2f240c38b60851b)))) (q (q (q (w 0x71414682730776 0x274019842f085a 0xcfc30241bb8376 0x6ee0dd8b88838b) (w 0x1882139c09d1a42 0xcc46a8b8b038a 0x2740dd82f904ea 0x10bc14741bb84e6)) (q (w 0x10b40b2853d0026 0x85a0e2c09d1266 0x59429e8d4309aa 0x59429e82cc842f) (w 0x13545f68c0684e7 0x4c051821704e6 0x85e3b3893302ca 0x1944322851d04f1))) (q (q (w 0x10bc10b81eb028e 0x59429e80330026 0x7ae0e2809d085a 0x190c01c890b04dd) (w 0x59401981c503d6 0x13542e241c5885a 0x7ae35886ab0d7e 0x28c0f684d506d1)) (q (w 0x59429e801303d6 0x7ae5e487671266 0x194432284d50319 0x24cc0b281470c9a) (w 0x10b42178033013a 0x10bc21681c503d6 0xb320a3c033013a 0x6361e580131a36))))))))) (q (q (q (q (q (q (q (q (w 0x5445bf801b0b09 0x2ae20e2c215145a 0xf2c0c681c5091e 0xd9c0b5418d9792) (w 0x1c3439283f30e42 0xf2c5e4818d0426 0x716179870c831b 0x51c11081790cf5)) (q (w 0x63400981c5085a 0xcc0dd81470322 0x16d4216842f013a 0x5fc21b85a2838b) (w 0x51c0c8818d030e 0x10bc04e80330376 0xc020f5c5b5085a 0x14f40f5828f0442))) (q (q (w 0x10b42da818d038a 0x6ec0198013085e 0x63604e81470322 0x193432784d502d1) (w 0x10b42178b89031a 0x147c34d41698066 0x34ec413876c831b 0x1a6c1b2818d18d2)) (q (w 0xbec69085ad05f2 0x274019814702d2 0xf7204ec42d0026 0xaf419341478b16) (w 0x63c35285d7078a 0x24cc34c822102f2 0x49c5c48bbb1716 0x1a941e2814682d3)))) (q (q (q (w 0x2b45c58179086e 0x279c350816918d2 0x24cc5c486910d32 0x51e0948127013a) (w 0x1baa0b4c09d1331 0xa5a0c6c25f1182 0x100c21841bb84c6 0x7ae45a8cea838b)) (q (w 0x1b0a0f6c56d02d9 0x5b20c6c18d04be 0x18408e42178e52 0x97e1238908823b) (w 0x7b2137c5790de9 0x1a4c2d7853b04fa 0x279c21681270e12 0x10b419a86f083db))) (q (q (w 0x279c34985af04fa 0x1c1464387090ada 0x16bc59841ed83da 0x34c151829f087e) (w 0x7b4069c6c50912 0x150421686f083db 0x7a449984d1059a 0x7b437684d90b6e)) (q (w 0x78a0f6c98504de 0x261c48481af048e 0x77438441af841a 0x13641cc86f50ade) (w 0x7b458286f883c7 0x154c0eb8534841b 0xe6426c820d08f2 0x1be453681ed0df2))))) (q (q (q (q (w 0x7b437c816903da 0xa8414f83ac82d3 0xa8414e883c83af 0x25e236809683db) (w 0x83614f829d0ead 0x5a60b4826f8dfa 0x16dc0b484e10dd9 0x5a43764273885e)) (q (w 0x2cc437c416984e6 0xa8414e898a84e7 0xa364c786fc84f3 0x179c384856f03ad) (w 0x87a147c6f508ea 0x5a4356805d03c6 0x7b629c81ec83c7 0x279c382842d0de2))) (q (q (w 0x75c37a428f851e 0x34a0ebc70903c6 0xe2c1c086f90ad2 0xa3c0b486ad0a22) (w 0x18a40a9848081a7 0x34c44183530dda 0x1ab403d86d90536 0xa3c19b83bb02d2)) (q (w 0x121c0c3857081a7 0x14e413c41e388ea 0xa3c1dd8d290de2 0x75c06981e30e0a) (w 0x9c20ebc26f01a7 0x5a435686ed085e 0x133c34941d783ae 0x2cc20f1c0d30dfa)))) (q (q (q (w 0x1b142be82a3053e 0x119a137c6f503ae 0x1a4c13786f90732 0x1bc40f6870503c6) (w 0x137c52f81690d5a 0xa7c26782730dda 0x15f406986fd0546 0x1a4c37a81d70d8a)) (q (w 0x34e06986fd041a 0xcfc24083bb09dd 0x4dc09f81570c52 0x5a435680c1085a) (w 0x8c32c83b683af 0x3cc28c85f11186 0x10b406980f701ea 0x75c0b486ad0182))) (q (q (w 0x8c4c286ec8047 0x133c14686f88047 0x8c21686930b5e 0x75e26a86928047) (w 0x17c20f1c42f164d 0x1ab461481e30986 0x262a0f6c42f02d2 0x7b40aa86490786)) (q (w 0xa8414e81d70dda 0x34c01186f10a7a 0xc4c02e802683af 0x1bc429e81690d5a) (w 0xe72013c0d30046 0x1bc429e82a1053a 0x9c37680d30046 0x17940098a88804f)))))) (q (q (q (q (q (w 0xf0c3828649015a 0xa8415180270782 0x1bc429e81690d5a 0x8e0eb80d30046) (w 0x9e069853d04f1 0x2d840ebc7570df9 0x14120f6c29f053a 0x83606982a10546)) (q (w 0x83402e81ed0dd9 0x2b411185e5038e 0xf041e187050c92 0x34c29e80270776) (w 0x75a013c1690d5a 0xa7c14e86ed1a52 0x17c202ec0270de2 0x211448e879b0126))) (q (q (w 0x9c37880c100ba 0x18a2069c1690d5a 0x1b6425086930b36 0x304100820700f6) (w 0x34c02e81690d5a 0x199c0a580270de2 0x1ab403d86d90046 0x1374495402382d2)) (q (w 0x9e15582a5024a 0x1f0a02ec42d0391 0x34e2b582c511be 0x122435385990dd5) (w 0x3a42be8a0f0626 0xfec4d940e9832e 0xc433282eb01d2 0x2fc05c87c08063)))) (q (q (q (w 0x126c1bd82ba81d3 0x4c1704125897a 0x2c7c31a41698332 0x3c05f813d00b6) (w 0x6640ca823b013e 0x1b9438986ff1712 0x16a42168a130b32 0x4c41f81250002)) (q (w 0x49621586ff02d2 0x15920b4c0130719 0xfc20cbc1570516 0x17c01d41c9879e) (w 0xf0c01986508077 0x10b438d8d4307e6 0x27341f781fe83af 0x2e3c110846702f2))) (q (q (w 0x11f429a41ed885a 0x16cc19287b283ff 0xe6418b817f1336 0x120c21685b50a6a) (w 0x834034816c841b 0xbe4106872b09a6 0x1cb42dd81ed0d36 0x1a637b85b503ae)) (q (w 0xa640de814f0c61 0xcc3288b43044e 0x108a034c069027e 0x98c38c874b0662) (w 0x91c21789110baa 0x5ec10980150a82 0x158c28d813f00f6 0x6f414a818b0ae2))))) (q (q (q (q (w 0x1a41138d150532 0x8e20ebc42d027e 0x17fc00a80950ba2 0x46c2e58613077e) (w 0x10b4109813f0b6a 0x346204ac42f05ea 0x64c252817310ae 0x149c2af8b2b0336)) (q (w 0x21c0428115072a 0x3242638415012a 0x1e417383bb050e 0xbd4097813100a2) (w 0x1dc02d8057001e 0xb8c09f8c03005e 0x20e468082f911aa 0x10bc2da842d0ec2))) (q (q (w 0x99c293407983ae 0x88400a83350662 0xbe468080790ae2 0xb9c21780c90426) (w 0x3c09785b51072 0xbc03b805b00ae 0x1d84171813f1806 0xbe0eb88d5085a)) (q (w 0xba03bc1510d21 0x1dc2168761055e 0x1baa017c1d7050e 0x5b4198856f1452) (w 0xe2c0a8882f00ba 0x324034802f0712 0xa1c03b82f9085e 0x174166402f83ae)))) (q (q (q (w 0x83468040798e06 0x54437540878d0e 0xbc1da80790ade 0x1dc17c808700d2) (w 0xbe0eb842f050e 0x158c21a81090ec1 0x5fc0c3818b0ace 0xcc21685b5005e)) (q (w 0xfc44d2874a805f 0x11a203bc16b0cd2 0x16d41108179132e 0xacc1f1407988fa) (w 0x6fc40d88390b76 0x56434140878b6a 0xa6401788f7085e 0x25665383bb044e))) (q (q (w 0x62c0de8bf700ed 0x89c0178069012a 0x1de2168033010e 0xeec21788f70d05) (w 0xed420280b104d2 0xcc113802f00ee 0x11f42b84077885a 0x277c00d8894810f)) (q (w 0x16d408483e30712 0xed460183bb005e 0x21c0c084050652 0xca4351842d0066) (w 0x10b41da84051806 0x6e43a5401b8066 0x32c44a82d903ca 0xffc1fe8337019a))))))) (q (q (q (q (q (q (w 0x5ac0518965130e 0x1cf432e86eb07e2 0x1a433480230d16 0x10b40b28033005e) (w 0x81c03b801b0da6 0xbc034855f17f6 0x2fea04ac3bb0036 0xbc25d40b18776)) (q (w 0x2dfc09440cb80d2 0xf8c1718b7b0e96 0x1a8c2b184c5086a 0x10b460185b508fa) (w 0x1bac32e820b0e16 0x1b4c04a80b10196 0xbc019801b00ee 0x10bc03c409580d2))) (q (q (w 0x29ac03cc095085a 0xb3c183888e812b 0x6040ff40b18b6a 0x120c0588567098a) (w 0x2c647d8435085a 0x1d2c1f9842f0e31 0xb3a058c0b10197 0x16d405880cb111e)) (q (w 0x248447d8435085a 0xcc00d8079085a 0x40c0b240b1805e 0xd2c10d40cb885a) (w 0x195c1f885d504b2 0x32c329863f0c8e 0x10b40b288fb0a36 0x32e01184010ade)))) (q (q (q (w 0x16d4065812b059d 0x1e404a842d02ca 0xbc01980770036 0x270200dc0690162) (w 0x3cc00480050ad6 0x51433c402f816e 0x3a402b85dc80d3 0x1bac09b8139029a)) (q (w 0x4fc3858ccf01ee 0x17da034c0690e52 0x25c06a40778286 0x5cc01483990a6a) (w 0x14ec0f881f3038e 0x256169850e80f3 0x142a04bca7907e1 0x14f44b5858907f6))) (q (q (w 0x93c2be874b01e2 0x91c26a827f0e42 0x15541cc819c8163 0x150435d810f011a) (w 0x1b4412387210a7a 0x98414480968197 0x23412982bf02e2 0x3c40098c250732)) (q (w 0x2c436880cb0cd2 0x29e439086850e6e 0x8c26a827f0896 0x183c0ba85c2812f) (w 0x19cc35980f70c0e 0x6843a586d10196 0x92c0d8825b033e 0x91c26a827704ba))))) (q (q (q (q (w 0x183c13d86ba8163 0x1b4406580f70a06 0x9240ef81e70ce6 0x2c404b821104ae) (w 0x91c32b872104ee 0x2c608c8128812f 0x16c4320827d0c85 0x35613e86be8197)) (q (w 0x4ca074c07b0161 0x6cc0bd85b114be 0x3a607484d900f6 0x12c2078c07b0365) (w 0x3c4132807b0456 0x40c16b81fa8207 0x3c4062813f0b6e 0xe1c216827500f6))) (q (q (w 0x40e03d80b101d2 0x3c6081812701e1 0x3c6078807b065d 0x32c28b83c304a1) (w 0x57c0b280e9070e 0x40c03d80f1018a 0x35606a86a481e3 0x3a4132817504a9)) (q (w 0x1ec058807b01e2 0x2c43f780d48163 0x4fc065815f114a 0x1ec13a8313018a) (w 0x2c603d81b301d2 0xbe40a340c58f06 0x35606280b10197 0x354074c1790aad)))) (q (q (q (w 0x1a6a06ac2c3018a 0x3dc07582f90612 0x1242078c0b1018a 0x2342f489fd02fa) (w 0x3fc06a820501e2 0xbe434c80c501fa 0x3c606a80b1040a 0x2c406a82051a3d)) (q (w 0x2344a0869a8207 0x1a7c06a820504ea 0x31405882f90112 0x4f451381f9028e) (w 0x81406282f90b6a 0x2c406a819501e2 0x2845db867e8213 0x8142d681470c26))) (q (q (w 0x31408480d50206 0x40c1e280b105f2 0x2c406a8bbb1716 0x40c11086a48207) (w 0x40e06a80b105f2 0x184c06a8205028d 0xbe4081803f144e 0x32a01fc0c50162)) (q (w 0xfc2ec80b1040a 0x1d9c06280d501e2 0xed40d2403f8162 0x31601f816c8163) (w 0x2f22065c03f0669 0x64438183f10036 0x72a06ac401085a 0xd5c0b540f1807e)))))) (q (q (q (q (q (w 0x13ea081c03f02da 0x73c4594109807e 0x43e536865f0052 0x4561b780890bf1) (w 0x4c08a8399046d 0x4660928244822b 0x195c10581430509 0x17ca08dc03f0ce6)) (q (w 0x46c5e083db12ea 0x113c11f8b89048e 0x1aec21680f7017e 0x1b9408c8115021e) (w 0x46601f883f149a 0x4ec11f813f04bd 0xfc08786bb085a 0xaec25e848b0e92))) (q (q (w 0x4641658021003a 0x42d58a4d0dca 0x49408a86ff107e 0x4562158c24821f) (w 0xe6425e837b020d 0x3c083c4dd0706 0x74c092883f0dfe 0x4c6128115021e)) (q (w 0x43e6128013012a 0x25f208ac7b102d9 0xfc41ed844b199e 0x1bfc0e584010f62) (w 0x46601f83bb085a 0x28a4225877b07e1 0xeec20283db115a 0x4643a581150237)))) (q (q (q (w 0x2fc24685c1021e 0x254272872d085a 0x109401f83130002 0xd645a54095885a) (w 0x1d2a08ac40107ee 0x324c2e581150236 0x10b437f86e50896 0x1cb400083db0776)) (q (w 0x15c20541158e26 0x25f43bd83590c6a 0x1bfc6498ccf0b96 0x10b426e81150233) (w 0x45638983db012a 0x1aec26a821d0e91 0x4542db411b807e 0x43c08d8313085a))) (q (q (w 0x2e0208ac03f1712 0x46e0cc84dd0732 0x150401285230e41 0x4a654283f0824b) (w 0x10a095c03f0479 0x4c0624043807e 0x4c601f8280825f 0x4d2099c03f0e29)) (q (w 0xd1209ac15b00be 0xfc4218820904b6 0x1cdc342859b03d6 0xfc01186351712) (w 0x4fc0aa86730ef6 0x1d3c37281350bbe 0x51e39086bb014a 0x7ac0328ba70481))))) (q (q (q (q (w 0x1409f815b02aa 0x53601f86e50012 0x5343f68c3502d9 0x2e240a38d01029b) (w 0x1c842a080a50e9e 0x5320a3c03f0d76 0x2e2468080a50e9e 0xf6c291414d807e)) (q (w 0x26a20b8c54b0a7e 0x54c2cd4175814a 0x18d40ba83db05ee 0x2e240b8814d026a) (w 0x1d3c37286bb028e 0x1b920a3c03f014a 0x26a43bd8673093a 0x5d63bd8128829b))) (q (q (w 0x22640bdc36504d9 0x1c840ba85e503a2 0x240068005029a 0x4fc052874f0e5a) (w 0x5360a38c63153a 0x1dec0a688a50861 0x2a74631813f02b6 0x30cc1f84147828e)) (q (w 0x1b94339877b0296 0x23c2f2874900f6 0x51c0488c9301e6 0x1dea0a6c0a5000a) (w 0x13aa0bac14701e6 0x15040bfc6d1186a 0x20ec317869c8317 0x62e368872d0316)))) (q (q (q (w 0x52437282c90c69 0x51a0c9c67312ea 0x4a20cdc7211522 0x62c3a5817b0a1a) (w 0x1cb40c9819b072e 0x19cc0028c93014a 0x53435d814701e6 0x7dc3c5412982ea)) (q (w 0x1cb45cc83350992 0x5ee01f8c3501d6 0x1c840b882810189 0x146498c3502f6) (w 0x53435d814701e6 0xcc01f812902ea 0x2e244c28d008253 0x25f41f84147807e))) (q (q (w 0x4fc145414d8ef6 0x3b43b8807682eb 0x15f411686730482 0x5b203bc07b0dca) (w 0x1cb42be80ed828e 0x29e40a6417b807e 0x62e29f8124829b 0x64e01f86970e59)) (q (w 0x14fc39081750249 0xba092c17b0a82 0x261409286bb085a 0x5ec302872082f7) (w 0x195c09f8157114a 0xa120bdc9850252 0x135c1038b89012e 0xa2c390853d0896)))))))) (q (q (q (q (q (q (w 0x1c4c094872d02f6 0x1aec03d86e5130a 0x51c0b6803f024a 0x25e01f872d0afa) (w 0x4a432b80b700ed 0x64a03bc72d012e 0x1dc35d897d0316 0x1de0a38129012e)) (q (w 0x25e07e853f013d 0x1b4404b810f01d9 0x2f5204bc03f00ee 0x240068005048e) (w 0xa1403b86d101fa 0x1aec3d383b1040e 0x143f1813f012e 0x25e01f80770da2))) (q (q (w 0xfc43a581a90ef5 0x1ec0e6844b0cd2 0x29e403b86d10e5a 0x19a204fc129012e) (w 0x6a44de874b0896 0x94c60383bf029a 0x25c3908a79013e 0x1cb4004800d000a)) (q (w 0x1dc36880fd0252 0x25e06586ba80ef 0x30d204fc03f0ce9 0x104c09040b7821e) (w 0x43e01f81aa81db 0x261a090c03f0359 0xfc6754125807e 0x5b601f82848253)))) (q (q (q (w 0x304a0bdc03f0845 0x8c2f7418b807e 0x66e01185f48327 0x27120cfc02309d9) (w 0xfc5c441a1807e 0x6ae0118314834b 0x2e920d6c03f10e9 0xfc0c141b1807e)) (q (w 0x6ce01f85a08307 0xeaa0dcc03f0b89 0x8c1e841c7807e 0x72e01f821c8047) (w 0xb720e6c03f0d0d 0xfc1a741d1807e 0x12601f804883a7 0x215a0a0c03f0281))) (q (q (w 0xfc0d741d7807e 0x77e01f8700835f 0x85a0b4c03f02d1 0xfc03c41e5807e) (w 0x1dec21e86e4807f 0x1e613382650ce6 0x1d2c03c86cd0b11 0xbac1ba873e80f3)) (q (w 0x19a403c41e785d2 0x7ae61280c480f3 0x1b9431a81bd1435 0x4fc4be89750292) (w 0x6dc14941ed8ce6 0xed4113851b0e96 0x46438941b791f6 0x4fc0dd81ec8233))))) (q (q (q (q (w 0x6de0db83bb00f2 0x6ee09f807103d9 0x23420f6c3bb0a91 0x1e41dd81ed0522) (w 0x5b20dbc1b70376 0x30c22e816d848e 0x6ee3c580c48187 0x41e08d8199020d)) (q (w 0x41c2db84e10231 0x1dc2fc80af085a 0x1ec43af81b2820f 0x17e403081b70ef6) (w 0x1dc6678601027a 0x1cb403d842d0dfe 0x2546498107016e 0xfe01f80c480c3))) (q (q (w 0x1b944ba89d30895 0xed41d6874a820f 0x29b439f82eb016e 0xecc1af89850e26) (w 0x1fc208cc72d085a 0x31421687b1039e 0x2dc536878b0232 0x184c08a4119930a)) (q (w 0x9aa08dc7130232 0x46c5ab891d06d6 0x45438941198232 0x2dc1664115951e) (w 0x1ec4547871309aa 0x262208dc1a500c2 0x67c1bb84ab03ce 0x1734218833b0046)))) (q (q (q (w 0x10041cb8737018e 0x18d446f85fc8047 0x82c03b85f906b2 0x100403c80230cae) (w 0xed43a58095020e 0x69408a811b0a8a 0x184372842d0d76 0x2a3c38980b70e5a)) (q (w 0x1422011c1190182 0x13343474061885a 0x2562168a1680f3 0x75205bc07b01a5) (w 0x14e422240d380f6 0x45626e81f6820f 0x1aaa08cc83b0189 0x59208dc6bb0ee6))) (q (q (w 0x197c06241998256 0x6ce1dd8480833f 0x6de36b81810921 0x1f3c0c080c30921) (w 0x1d1401485af018a 0x81c03d86eb039e 0x27f40db40c38dae 0x73c29880c30112)) (q (w 0x8b407482210dae 0x2b40a8865c8187 0x30c03d86eb0c26 0x3a665780c48187) (w 0x3120dbc2070249 0x2324371412d825a 0x61e0c3894683ab 0x45e46a81171221)))))) (q (q (q (q (q (w 0x32ba0f3c3190c2d 0x42406241ed9332 0x29c00a865b0a76 0x1c6405a842683e3) (w 0x2a042a785350956 0x89c3fb818f0302 0x1e8438e824704d2 0x301c28a40b58386)) (q (w 0x7c396816514f2 0x17e405080bf0042 0x1dc41d81e30592 0x31c2d280b50e26) (w 0x1ec0d284cf09aa 0xd340278074816b 0x17c1a881c300b2 0x25744be8671085e))) (q (q (w 0x514063813f016a 0x69426784d50b5e 0x2dd43be87c2809f 0x10bc02f835100b2) (w 0x20bc06486e51a32 0x544063813f009e 0x13e0d284cf0b5e 0x13c3198b050c59)) (q (w 0x53c0d285af09aa 0x19542ba8614809f 0x78c217804f160a 0xa0a02cc5af027e) (w 0x3ac07b89690f12 0x7c08b81650a2a 0x8432a81390ca2 0x2a340318887017e)))) (q (q (q (w 0x13c09f85af00b2 0x193200fc42f00f6 0x13342fc40218212 0x17ec6804059906a) (w 0x13c00f8021034a 0x7c3408910803f 0x133c0d24021827e 0x31e010863500eb)) (q (w 0x31c0a480750ce5 0x1b2a00fc01f0042 0x78c5468617014a 0x13543168547027e) (w 0x7c0278287034a 0x2a3436587c28043 0x1d609f882f096a 0x2943e181e3105d))) (q (q (w 0x840a980750156 0x4fc00f82870a8e 0x21443354021809e 0x2940d2803309aa) (w 0x2ae084883480eb 0x69426a88df0cd5 0x4fc03a80ab00de 0x1bc5e04075850e)) (q (w 0xa1c417814b00ea 0x1be5828021009e 0x1d65ff84dd0339 0x1fa063c0d90f89) (w 0x4a409283f303c2 0x36607c80c480ff 0x31208bc173021d 0x542a58125809e))))) (q (q (q (w 0x10043df414980f6 0xf1c46f80950f82 0x19ba0a9c28b085a 0x1a4394856f00e2) (w 0x51409f842d0292 0x2374132866280d3 0x19dc0e5866f0afa 0x540a2804f027e)) (q (w 0x1a4273806900f6 0x4fc0b14069827e 0x2de4199414980d2 0x60609f842d0276) (w 0x186c31a81bf0559 0x2664318863305d6 0x5ea0c7c42d0a7e 0x18b444081870bba))) (q (w 0x1440c78d150c6a 0x24444c2862d0302 0x540a780690292 0x2442034c13f00f6) (w 0x7c0624037806e 0x4c03d80150a7e 0xdc09f842d00aa 0x14980d2)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510464962674),(8,14362820694),(9,1007731),(10,12214255649),(11,119304595562528),(12,7084391977708732424256),(13,16711934066),(15,106112536666145),(16,9664585761),(17,1080982120619196528),(18,977346544041123872),(19,1597563),(20,15704932475),(22,9335047880387297435681),(23,999912379256119443),(24,475416127140564098874016751663),(25,1826969),(27,968359691992440856),(28,119309226369078),(29,4827800336350776597638220719726728),(31,36574359988414762407354390),(33,1080977168454828079),(34,136349173604407),(35,83567246057496),(36,67078128787503),(39,7449354265),(42,67103315809225876547182616),(44,8855364977177434046575),(46,122608432373824),(48,972895729294139506),(52,968380032957554713),(53,8855256846250652647456),(54,7084112736385598226464),(55,129205502074913),(56,106115422748829),(57,7600878292671528353824),(58,94018043199622),(59,16107331696),(60,508966136822898705),(61,1581239),(62,4058639516323945988113),(63,2434168958624296590023826312806432),(64,549703411527411632230201958447),(67,139104932528242),(68,129205167079563),(69,9298240005716868825102),(70,1017931176080760946),(74,118208238592135),(75,8855256877590492594263),(78,1826931),(79,7718420567),(83,138548666654744),(84,1116978477548445729),(85,927821796849270895),(88,9187532509775068479581),(89,999917878961709191),(90,7121163874713660678169),(91,999899733127471168),(93,968387732291666055),(97,1135009922716500082),(98,8188248174),(99,6862846396840845164654),(100,105563586494497),(101,67077591982135),(103,864793392701202465),(104,16712106137),(105,106115355795602),(106,8228072099177542074459),(108,1116992771334234222),(109,9297843610326659235864),(110,864793393505976353),(111,14563278880),(113,4612194984014454841361),(114,68725584298016),(115,7932942225992777425031),(116,1053955570690605103),(118,76472122124978215766360204),(119,128655746359360),(120,68727396483163),(124,136351656632435),(125,8117522241875069771915),(129,36876296173799559278100494),(130,1139547609016713330),(131,66528238821432),(132,909391),(133,7932964730795029831744),(135,495422350444249102),(136,968354193495605302),(137,1135035762783256687),(138,1058448177483702386),(139,752161614132011022),(140,131957099806838),(141,623994322433396030200021958688),(142,999912929683021963),(144,495421800352890894),(145,1053944577587634200),(146,67078128410649),(147,139102583791803),(148,35738154827808),(149,67077927714903),(150,7084387458714063192128),(151,7919788142),(152,16107815023),(153,8855256877590693937262),(154,8191286698522570834065),(160,1117010367546867822),(163,1966191),(164,968380032958226465),(166,1080981568783319152),(169,9298127375040965746704),(176,132506990665936),(177,136902150979729),(178,14362787926),(179,70729761370768531268304922),(180,136351656599662),(181,5906235424),(182,103908211359776),(183,128657290551411),(184,968358042390159415),(186,118208037281825),(189,67078129066063),(191,1080966173070065774),(192,968360241212276769),(193,67078129016911),(194,138554170097787),(196,7084252366119948566561),(197,596759038729620380975490334752),(198,1135012671697158205),(200,14966775872),(201,1824012830304206920),(203,118209782194321),(204,963870384003637358),(205,1837523629186318408),(207,128650780237934),(208,66524816048153),(209,9150639008438073278528),(210,46),(211,37782879758955350617096239),(212,139100771729565),(213,2515318408009832199299096575049800),(214,71939425087171003043733526),(215,76473450479681260552118304),(216,355810761995796494),(217,119302380970016),(219,101709188038688),(220,549505682912428097),(221,1080992567254794358),(226,50033148035101),(227,67078330368087),(228,66526627758105),(230,15705161839),(231,102816619585650),(232,563017031550378063),(233,67078129016879),(234,8633941019883402027051),(235,4058765613814977445902),(236,100067571810419),(237,102266595065971),(238,9335137999664885547214),(239,67077927714871),(242,138550948315246),(243,5608467803127399104545),(245,1080992561349132398),(246,122059616018479),(247,15705235579),(248,76171477040520898311102488),(250,614090803668355699088503988256),(254,33249481911539516882378766),(265,14362001441),(268,563016478237351961),(271,15704973435),(276,7084207329024163233825),(279,76169411023194641223909392),(280,1053955574985613390),(281,139104396075216),(282,1135035759159369752),(283,124258908258418),(289,1135035762783248462),(294,7600923335263932358715),(300,15089999657227778498594),(312,999901933895303246),(323,105563317084184),(325,118208238690451),(354,999899733127471239),(355,50032745603101),(356,113812406714513),(358,864758206584176687),(360,8855301925679783215136),(362,1053944579600900150),(365,70730351508969949339107434),(370,4612194984014454988847),(376,1053964371481288737),(397,495439944778039310),(399,819735406262214710),(400,36574175502943134731853856),(401,1071980968410267783),(408,16711630971),(409,968356942677360673),(417,1135012665119735840),(419,292766964349526048),(428,50582836740113),(429,131955422773392),(432,8855364976076176875535),(433,101167351947411),(438,6789199044230358679700),(440,1117010369157455950),(444,1116992773615968284),(446,48383813427217),(450,1117010364996706320),(457,1135024766056366199),(460,15772442738),(463,62128312811537),(467,118210453282963),(468,65289927052778483911098447),(472,968376736503873600),(474,139104932790386),(478,72544182757539843632652302),(484,9298239979324428468256),(485,136353804116083),(486,549504033309073455),(499,12953452697),(500,68724845707293),(502,15705333875),(504,6174736416),(505,62128313196576),(506,927847086824210465),(514,139104933027954),(515,545000433077911608),(519,563012083009462301),(523,9150666037728257966112),(524,16913244316),(525,6862751807501083557920),(528,47834259185689),(532,66526359715872),(533,15772344527),(536,6174670880),(537,6174736464),(539,1121499123901980838),(540,508967238012370992),(541,1067415239395909679),(545,1621356895795740719),(548,1116998268691046464),(550,1099006964489412722),(551,118761685827734),(552,118208238657678),(554,999885439006548107),(557,8670933598224585375858),(560,118761685926041),(561,486447589735653418),(562,1017928977057505394),(567,510086307918688286936800813088),(568,66528238559257),(569,1116994972370542650),(571,508956790973792285),(575,118207768830094),(576,48383880978464),(578,72544183090809514660061227),(579,136905372598448),(584,842273746773524594),(591,136901748514951),(592,118211392749713),(593,105563586011200),(596,5131754199547896714633355968577568),(599,6899902032168378056819),(601,1080977172481056822),(627,139101174235293),(632,481935193209790493),(633,864774699459747904),(635,1085497266461343889),(639,66526628208672),(643,102266863411315),(650,129205905178738),(656,14497276039),(662,1139547610090455154),(663,1139547610090717298),(665,999899733328797831),(673,15053083661530871545910),(675,105563586428961),(676,136903694753952),(677,16643973175),(683,842274297670320242),(684,1139547610761625714),(686,138555176788083),(688,121509860958346),(693,999899733127487633),(697,508942496047685664),(698,122056328028307),(707,64878367170607),(708,1139547609687883890),(710,64878568759355),(711,1080977173152145472),(712,1080966170586767418),(713,136355146326136),(719,1117005965272440910),(723,553993337540182041),(727,909419),(732,139100771664029),(734,453131393597983050157349142554),(739,107214867447922),(740,968374535937212550),(741,70729318626414208002080882),(742,50033081294880),(745,1842027226665943074),(748,842273747041992818),(749,9298023807094353002650),(752,3947959048583220944910),(753,118209782169742),(755,1139547610493419634),(756,124804368777350),(757,833228057832972320),(758,563012083009323025),(764,1080944184179867760),(765,16174817433),(768,999917327729508505),(770,47834124779545),(773,12483256440),(777,102816619348082),(778,1053922586415644778),(780,292766965087731744),(789,118209782366265),(795,1080992565912526906),(812,119311172780147),(815,15704481907),(820,68725584363552),(867,968391028141899890),(897,10201079841),(913,100615851294873),(916,16912957563),(919,14563377184),(924,927847636915593244),(928,50033684906013),(934,7896075761092322623542),(940,508966136822898735),(949,100617260687510),(954,563012083009314833),(959,8855301932278463569979),(962,12483256427),(965,131957100494959),(966,136351656632407),(967,136353804632183),(968,481917598943272974),(975,47833453879321),(977,102264782938136),(981,118210453250190),(985,16174940336),(988,968379483135492160),(992,1134987379708313724),(993,864771402066083904),(994,837749804301860922),(995,837755852756664378),(998,1116998268422570048),(1000,36574396877382818128584736),(1001,963875885588340800),(1002,819735405792378934),(1005,102266796204086),(1006,1117010367546597430),(1009,118210050654355),(1010,1085473625417654417),(1011,508963937866612783),(1013,1117010367815278650),(1014,999901932352118931),(1017,1139516821147631770),(1022,102814740168794),(1024,122060220686486),(1026,1116998272918937664),(1028,1818735),(1038,66526292607008),(1042,15704998011),(1046,927847083804196911),(1050,927821796849270862),(1053,16108044399),(1074,12282175623),(1075,4612167953620597694493),(1079,62128581632032),(1084,1116998272919207993),(1085,1117021362931564587),(1091,113810192121991),(1093,74960263297668294092652576),(1106,131955220938833),(1107,1135039057962598493),(1115,1080943079768596527),(1118,1139544862251368636),(1119,563012083009585200),(1126,66496823744058005826723980),(1127,136903694032953),(1130,105563317993505),(1135,122056327962763),(1142,122060287795286),(1161,4612194984015730270287),(1163,563012081935835168),(1168,1135024764043100249),(1171,1121518367435989142),(1173,15973761222),(1175,1134992875588280352),(1176,136902150955153),(1204,1134990678645514273),(1205,1117024663345487984),(1206,999901932150767761),(1211,128655075270710),(1212,136353804116058),(1218,207),(1228,1925342),(1230,999887088743792779),(1235,1053955574717079606),(1239,508954591950536729),(1247,1053959972763656298),(1251,1121515618656944322),(1254,16712106167),(1257,118210050629785),(1258,7896026202252887867535),(1261,562985691509030944),(1263,626472924366164548418442690754),(1267,1974494),(1277,8191345248616529952907),(1278,124806851911818),(1284,106115489857689),(1295,1117024656970113136),(1310,9187523508080217874633),(1313,1139532215182966941),(1316,113262180917326),(1322,968386083359834265),(1334,1925335),(1339,8855121781696299016225),(1342,1080966173405634672),(1358,999899733328871571),(1361,1116994970424639603),(1366,1135039063197180016),(1369,118207634554904),(1370,16913350779),(1373,999899733328863374),(1374,136347495669789),(1375,968374534997680271),(1385,1116992773347090489),(1389,136905574121665),(1392,1053959970750283865),(1396,684615868742893592),(1401,122105197422654854925770786),(1409,119311374639250),(1410,1925327),(1411,113261912383542),(1412,842273196279382070),(1414,106113610752145),(1415,116010960470195),(1418,936836693155233932),(1423,355820107844632593),(1429,864793393237540897),(1450,968390481809039554),(1451,15168364751),(1462,963870386017198219),(1484,4501523518525920698394),(1488,4612194984015260295197),(1493,999899733731573907),(1495,999901931882307729),(1497,864793943195304000),(1504,122056059527303),(1508,136353804386393),(1512,9335052407079487930525),(1513,16912711773),(1519,864793943195303969),(1528,102814740168732),(1535,130851682730118),(1544,508942495779250208),(1548,837749804301860987),(1554,131957099815024),(1556,999899733328896147),(1562,131953878589552),(1564,999899733328871577),(1571,927843786075037774),(1576,563012081130143773),(1601,122060287959235),(1606,128655343706227),(1609,1080966725309087856),(1613,1053955575388168256),(1619,16711876801),(1622,1080969473349263407),(1623,128656685785135),(1629,1117021362663121002),(1633,113812004118673),(1639,999905782857687197),(1642,999917878961627271),(1657,927847086018904097),(1658,1053921484755968033),(1662,4612194960923368480800),(1664,131955220668463),(1671,117655193960495),(1673,128656685883470),(1675,7600923328665922953231),(1676,1053947876122378273),(1687,128656685785178)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x79a0a7c13f0a91 0x10ca08ec11d00c6 0xa5408680ed12d2 0x27ec1998227026e) (w 0xeec1e989c70136 0x524000864b029e 0x60408e864d067e 0xdc02a861d0516)) (q (w 0x26e034813f085a 0x152c27380a70189 0xdc02a801f0136 0x5409f842d00d2) (w 0x152c062401f80f6 0x1562168c82806f 0xdb2034c5e916ad 0x3c04183e7044a))) (q (q (w 0x26640f74083807a 0x2bc44381ed018a 0x33541ed854b034a 0x114204dc42d08a2) (w 0x2bc40086010106 0x5400f809b085a 0x33ca00fc13f00f6 0x6942a5801f0092)) (q (w 0x20e00a801f019e 0x26e21683db19a9 0x151c4e988650105 0x26c031805b003e) (w 0x113c32c83b880b7 0x29b40f74063885a 0x10b402d813a8107 0x25202dc0bf027e)))) (q (q (q (w 0x7c02d88d5027e 0x29e41280c480b7 0x12429b80a90891 0x11841ed83f5034a) (w 0x151c080809100be 0x8da024c01f0192 0x312054cbab08be 0x2a400a80cf82e2)) (q (w 0xfd426a80490772 0x151c0d2813f00be 0x23c06480af085a 0x4ec00f81010122) (w 0x324057842d027e 0x33c0c44049803e 0x4d400a83f509aa 0x16c09f80491872))) (q (q (w 0x2bc2168547034a 0x4ea024c01f0192 0x2bc2a3804900ae 0x4fc216801f0192) (w 0x17e07481a48093 0x7c05787030f71 0x26401580e0811f 0xae047813f07aa)) (q (w 0xac04cc7030215 0x237c024801f027e 0x23a015c049085a 0x2a621684a111be) (w 0xb420a83051629 0x15c02580fb0002 0xb609f80af011e 0x12400f813f0131))))) (q (q (q (q (w 0x23e07988cc8097 0x13404782b1001d 0x10b402d8455027e 0x129c2c38614809b) (w 0x14fc2f480750f8a 0x1584000830b0516 0x4fc02581a5009a 0x11540cb801500b6)) (q (w 0x10b401580a9005a 0x2d5452a404b8092 0x5d43e187031002 0x10b422a805b003e) (w 0x12401580a9005a 0x5d4114402b8096 0x10b44ce801f00b6 0x7c46a80af027e))) (q (q (w 0xae04180490056 0x3240578bdf026d 0x16c00f813f085a 0x544085402d8056) (w 0xb44e9828711aa 0x7e09f801f0056 0x54c43789e70bf1 0x1d42dc801f085a)) (q (w 0x19c66188350fc6 0x25b405f81570fc6 0x112015c42d11be 0x116062802d9262) (w 0x3a024c1570169 0x2acc024812f0b8e 0x55c04a828b032e 0x1f52024c42d11be)))) (q (q (q (w 0x2541458197005a 0x12421688df02ae 0x2ac60c8044805b 0x65c3ea802d0592) (w 0x254145842d11be 0x254034402d82ae 0x94476800e808b 0x1f5400f842d072e)) (q (w 0x11405580c50f8a 0xa2c21688df1832 0xac0cb8157012a 0x1b2401286b08057) (w 0x1260938ab4808b 0xbc2025c825003e 0x12e0258d190066 0x1fb2026c03311bd))) (q (q (w 0xcc09b405b8066 0x294026861480cf 0x3cc30a404d80ce 0x2f02026c04d01ea) (w 0x19c402680678066 0x1b8c68c8cf50296 0x4fc586404d827e 0x49432a4069809a)) (q (w 0x1ec4df804b00d2 0x312034c01f009a 0x26fc02580690042 0x8600f804d00f6) (w 0x13dc16480d70075 0x32bc0e187e506a2 0xee26481a51076 0x31436781ef0091)))))) (q (q (q (q (q (w 0xcc01d872b0b1a 0x2f042ba82da8077 0xee019803b0097 0xeec01d85491975) (w 0x100c1f8815d00f6 0xcc395804b0ce2 0x17ec39f403b8042 0x18cc010816b0692)) (q (w 0x24430a403b8076 0x5742a4404b807a 0x180466a804a809b 0x1c7c216845108c2) (w 0x57402687430782 0x1d1201dc03b0776 0x2092025c71103a2 0x121a024c1ef0092))) (q (q (w 0x18cc39f8337037a 0x2b841be83f302d6 0x1c4401d86550042 0x714338404d930a) (w 0x8439586fb199e 0x10b44f3873f067a 0x1a64c28711009a 0x1b3c01280b10861)) (q (w 0x279c39f833d00d2 0x1ec35c80210a7e 0x13421689850e22 0x26146578049018a) (w 0x110c062404d834a 0xbf41bf81930c12 0xfc4238840705b2 0xf3c10780cd0852)))) (q (q (q (w 0x32ec0d280210e6a 0xec32a804d0e86 0x1c42034c07b0d72 0x3dc30a80bb06fa) (w 0x56409b863301ea 0x1c7c21683a70056 0x12403480a10146 0xf3c03d86b90ce2)) (q (w 0xec32a804d0e86 0x1340e4874280d3 0xee010803b0caa 0x1a401d84030e55) (w 0x13632f81de8077 0x6a034cc110349 0x1d62168bc9013a 0x312047c3cb025d))) (q (q (w 0x1d0433640918796 0x12e419b818a812b 0x6a404a40998c0a 0x73c03a80d50e4e) (w 0x10b438d842d0022 0x92c30c4095813a 0x64c2e98af30143 0x173419d83fd0336)) (q (w 0x694108860507e2 0xdc44bc86890e76 0x14e421687eb085e 0x18e40e087b2814b) (w 0x12043a48337067e 0xdc429c81a51822 0x174052842d085e 0x17603a809500f6))))) (q (q (q (q (w 0x1d0c255887b08c5 0x1d4419b823302c2 0x105c38b866902d6 0x8540c840a58e62) (w 0x30d2054c42f014a 0x16d41cc81dd00d2 0x6440dc842f043e 0x10bc02e80a50152)) (q (w 0x1740f28075013a 0x6a43a0867680bb 0x25e406a80698186 0x10b40e780750a72) (w 0x1cc43348068814b 0x232034c1cf00ea 0x642054c42d0732 0x73c05480290372))) (q (q (w 0x25402e80a500d2 0x42438b4029813a 0x262034c42f00bb 0x10bc09882150b6a) (w 0x1c6204ac42f039a 0x25408486c90432 0x266217842d0022 0x2962168d0f0349)) (q (w 0x30c1cc80d51a5d 0x26404680a5012a 0xa4034842f0322 0x41a014c09d085a) (w 0x31410a81a10b06 0x70427c40958a72 0xa40a881908133 0x29630580c48053)))) (q (q (q (w 0x2a6014842d0281 0x1f6c0d783f31869 0x10bc0dc8a490e52 0x5943c68075014a) (w 0x139a055c42d0052 0x2af421786770e72 0x19a41f8816b0ea2 0x2c603a87310dd2)) (q (w 0x1e7c15e83990359 0x2ee05180b58b6a 0x2a43ed80cd841e 0x59404e80ab0162) (w 0x1e34053842d0052 0x2a6216802902ca 0x2c1a055c42f0399 0x592058c029041e))) (q (q (w 0x2c4583842d0176 0xa404e8069085e 0x1a605480ab0152 0x7740d28c110e91) (w 0x19a43a883990b6a 0x77403540a98e62 0x25436083990b6a 0x169a035c42d02ca)) (q (w 0x6e4035842107d6 0x1ad2035c42d02ca 0x10bc054806b0176 0x5943c6809d00ea) (w 0x1ae0148ad3085a 0x28c02e8ad30169 0x274035842f160e 0x176216802902ca))))))) (q (q (q (q (q (q (w 0x1ae3c685930189 0x6e455a84a907e1 0x5943c6807500d6 0x1740148ad3085a) (w 0x1d4202ec05d0156 0x1ae3748669024e 0x1d3435540958e62 0x59433480cd0153)) (q (w 0x33435a40ab885a 0x17404a809d0156 0x1d4014816500d2 0x49c0d14095885a) (w 0x2c60ac80708157 0xfc4055834317a6 0x1d4014806900ba 0x1aa04ac095085a))) (q (q (w 0x19a4054406b885a 0x1a4216802900ea 0x1d403580cd00ba 0x10b40148165013a) (w 0x326a035c05d00d2 0x10bc08940a9885e 0xfc420080a9024e 0x1a4216807500d6)) (q (w 0x33202ec09500ba 0x1ad43988165013a 0x1caa034c42d0052 0x25402e80690b5e) (w 0x1a616a80c480bb 0x19dc37480710149 0xa40b2813f0f1a 0x5440a2804f085a)))) (q (q (q (w 0x83c01f406b80ba 0x13c00a806b0146 0x27401481650f1a 0x3ba014c42d00ba) (w 0xe640ee403f8092 0x16d41f9804f8cae 0x1934323804700ea 0x36c014809d085e)) (q (w 0x1944323804700ea 0x10bc326405d8052 0x2740bd804e80d7 0x196c29c85b50f46) (w 0x10b402e81270c9e 0xa403583130052 0x19440f88668809f 0x197402e807b00ea))) (q (q (w 0xa40358029009e 0x17603a8ae8809f 0x18740d5846d0131 0xce419f833b07fa) (w 0x5ac1f88657066e 0x1d42da865107e6 0x10b4327865b0a72 0x191c023857f013a)) (q (w 0x11e014806b0052 0xa4023805d0cb9 0x1760c1864c808f 0x11e0148287008d) (w 0x1ae11a81270245 0x11c035842f00b9 0x196c29c804f0caa 0x6c21680290c9e))))) (q (q (q (q (w 0x17b4311401b813a 0x11e31b80c48053 0x6a027c8250375 0x314435d401b8066) (w 0x4a2019c6b10cc2 0x1c5a02ec597048e 0x592035c86f09fe 0x121408740718196)) (q (w 0x32c10940758242 0x26600d89e6812b 0xc8204ec1d30dc5 0x1fc21c40a39a02) (w 0x6c4cc407f867a 0x1fe266807e814b 0x1fa054c01b0b6d 0x1ac3a4407f8142))) (q (q (w 0x6d403f406b89fe 0x23e00f808e8143 0x6ea055c2310189 0x164436440b5830a) (w 0x3361eb8a3c8177 0x252067c7910041 0x16bc0104095803e 0x14bc04980d281ab)) (q (w 0x16bc01d40938a5a 0x35e07886c081a7 0x132059c01b0165 0x36e052803b0b5e) (w 0x2094070c78b006d 0x10142298ada81d3 0x24e00d85b70126 0x294049898501d1)))) (q (q (q (w 0x61407040db81b6 0x1ec022854881c3 0x1b5c3ba8624808b 0xb46538025034a) (w 0xd62074c5410022 0x1d2c39686350802 0x1504008802d01d2 0x1cb44338672805b)) (q (w 0x24bc368874b01d3 0x38405a8045005a 0x36c052803b130a 0x1ad2016c01b13ce) (w 0x1a2022c6c1122e 0x3e2034c07b134e 0x1ec01c8069194e 0x1a64c2802d014a))) (q (q (w 0x13c23b84e706f1 0x1aec35880930d6a 0x1ac435d804500f6 0x1a400d89e700f6) (w 0x1164c2802d014a 0xe7a027c0d30189 0x1a6368862508e6 0x136052883b0099)) (q (w 0x57c062857b00d1 0x29401d802d02ba 0x1a600d88090a96 0x24e2968b0f0a5d) (w 0x229422980df0bcd 0x24c4c2815f0b6e 0x134034802d00f6 0x38c335404d8036)))))) (q (q (q (q (q (w 0x19e430f8985034a 0x1c6423b873280d3 0x1a44c288a507d2 0x134016815f02b2) (w 0x1c4a034c0a50076 0x18d4453898506b2 0x1340af815900d2 0x6c09d402d805a)) (q (w 0x1a600d813c809b 0x4e2049c01b026d 0x6c54e40b58036 0x36e00d8baa81a7) (w 0x237a06fc01b1851 0x6c29940e18036 0x3b600d8c3881c7 0x2eba077c01b0ad5))) (q (q (w 0x6c13840f18036 0x3e600d82c481e7 0x2f4207dc01b1575 0x6c04041018036) (w 0x41e00d89268103 0xba05bc01b016d 0x6c300402f8036 0xb604c802c8037)) (q (w 0x29a084c01f0425 0x29406a81090a82 0x275405a402d805a 0x29e00f813f0126) (w 0xb403d80a50d71 0x1ac427886b48217 0x564330810b130a 0xb43548015008a)))) (q (q (q (w 0x116096802d80f6 0x2db2085c02d0599 0x1d64364410d82b6 0x1b9426586e28227) (w 0x14fc6468118823b 0x2940234121814a 0x2943c286ce808f 0x6d44454047808e)) (q (w 0xb436186d1034a 0x91c21d85588247 0x261436481258ae6 0xb436181210246) (w 0x44a091c1a50da2 0x48c36b84ad130a 0xb436180a50d9e 0x7f2089c1a50da2))) (q (q (w 0x1f403c80530682 0x4242a0804680f3 0x29408c40478226 0x294412407d8a96) (w 0x941da407d80fa 0x20ec1988047018a 0x254090807d014a 0x29403e83311076)) (q (w 0x940c28118804b 0x1f4c0624095814a 0x3943704113803e 0x9437589850b1e) (w 0xb408e8113005a 0x294012818503d2 0x261403f871881cb 0x151401280470d16))))) (q (q (q (q (w 0x69407281b500fa 0x39402381b513b6 0xac074407d834a 0x15040b289850e26) (w 0x1cfc0d388b7059a 0x7a4016807d0e96 0x3940128185008e 0x9605281a51076)) (q (w 0x9408485410129 0x1d1403c863a804b 0x9604c8024808f 0x1f6012802d0235) (w 0x1c8a04ac02d03a9 0xb459580dd0f8e 0xed206ec025002a 0x6342b940e59606))) (q (q (w 0x44e20289cc81d3 0x1baa066c47b0199 0xac019406d80da 0x261401286c100fa) (w 0x304446787e68067 0x28c35f8039036a 0x1aac4c281a50966 0xe601286bb005a)) (q (w 0x26140d28d010089 0x1f60d283cd008b 0x30441f985510fcd 0x2a8c2bb8c470176) (w 0x69402281b500fa 0x1a240504045930a 0x167c29b84490daa 0x26140d2802d008a)))) (q (q (q (w 0x32b468b81b0808b 0x1b8423b8665016e 0x261436e80a5012a 0x1f601c81a5005a) (w 0x3040ed85eb0401 0x1b241268618812b 0xd8a050c985005a 0x5c1d440a38bd6)) (q (w 0x28419e80a30177 0x26146808095005e 0x3a204ac1b50182 0x25403e40a3805a) (w 0xb3203ec039034a 0x4429e80450662 0x694680802d00fa 0x287c0624045930a))) (q (q (w 0x1dfc07585bc80fb 0x22dc55f81970bc6 0x25606080770dca 0x340445283610635) (w 0x1dfc1a340e98e26 0xaf404a80e9032e 0x1b940d280c100c6 0x261403b86d1005a)) (q (w 0xe601c804514fa 0x3404008853d0215 0x69401c8a7d130a 0x128c4374039808a) (w 0x25620d86d6808b 0x3a64ed81250d81 0xc2085c9850085 0x191c37085c902aa)))))))) (q (q (q (q (q (q (q (w 0xeec1e780610a42 0x1ba41f98a6d0dc6 0xb436186dd0d56 0x1afa030c985004a) (w 0x340401284b30642 0x65c0504119930a 0x340438b8321114a 0x18408c81b5130a)) (q (w 0x1fa050c039034a 0xc8436a807f8d12 0x1840da80a1067a 0x26140d28d010072) (w 0x32b468b85e080c3 0x1b84018c031016e 0x1b743558a6d0dc6 0x2614012802d0d86))) (q (q (w 0x1ac409280328143 0x2840308985004a 0x1c62019c039034a 0x26143648cfd0226) (w 0x22c4ed83c8816f 0x28c0cb822f00a6 0xcc53680b7024a 0xb403080a1036a)) (q (w 0xce01c8985034a 0x261436e80310d85 0xc6012802d0d56 0x69401880a50dc5) (w 0x18601686e1005a 0x9435887dd07e5 0x2aa045c033130a 0x5e422d40a1930a)))) (q (q (q (w 0x2f419140a3930a 0x2841cc84dd0146 0x2614680803906e2 0x4440e86d48143) (w 0xcc04580a1067a 0x207403f40a3834a 0x284008833d036a 0x69401980610116)) (q (w 0x3a4358407f8146 0xe44c280250d52 0x1fc0d28061036a 0x18401c80b68117) (w 0x286045807f034a 0x248204ac1250129 0x2b41f980a399fa 0x22c0508095024a))) (q (q (w 0x694019806100fe 0x56c117408b8072 0xc6c0288053009a 0x6d4016839b0146) (w 0x42c04a8125067a 0x18403f80a10662 0x261468080330022 0xfcc0458039034a)) (q (w 0xd842f040338142 0xb1c3398197195a 0x29b4396873f05d6 0x1b4401680250d76) (w 0x5fa01cc9850e26 0xe44b589851a02 0x40a026c033034a 0x340438988a506c2))))) (q (q (q (q (w 0x440268331130a 0x4601981a50072 0x19cc07c80e10bf1 0x29439f82eb058e) (w 0x1dc36880110e5a 0xcc35d89850e26 0x1e43674011804a 0xc437140338c4a)) (q (w 0x261401986c88063 0xb401886e08067 0x1b842518b988063 0x36c0b9810f036a) (w 0x14401e8bff005e 0xb407680fb01d6 0x15dc0128015027e 0x4244c28d0101ba))) (q (q (w 0x384007402f8022 0x1d40b3403981de 0x424016802f09ba 0x3b407589851a02) (w 0x9400a80fb00a2 0x82017c011027e 0x5cc017811503ae 0x14401e800f01b6)) (q (w 0x340406480ed01f6 0x261401680dd034a 0x5409f80e30072 0xca010c0250022) (w 0x32b428a8031019e 0x144283817d003a 0x3d407d8229034a 0x235426680df0e46)))) (q (q (q (w 0x26140168cf30a8e 0x940088015027e 0x50c32b40218042 0xe402b867301f6) (w 0x1dc09f80e30bf2 0x7428a83bc805f 0xf42fc850702fa 0xd8465680ed01f6)) (q (w 0x1dc01781a514ee 0xb401086e50da2 0x4400a813f130a 0xf4007401d804a) (w 0x2c02c80c68043 0x74003800d130a 0x1c1c00881090a72 0x14408b402f803a))) (q (q (w 0x69407d80810406 0x340058223015a 0xc40a8864a8063 0x26140058059005e) (w 0x5437f8007001a 0xb436d813f004a 0xa1a008c01d0022 0x35c35a401d82a2)) (q (w 0xb607c8038804b 0x3fc008c0990021 0xc607b8010805f 0x42019c0fd0021) (w 0x73c008403984ce 0x1361328010807b 0x42028c05b0021 0x119400840538ffa)))))) (q (q (q (q (q (w 0x186248801080b7 0x4203acb090021 0x1f8c00840779766 0x1fe2ab801080f3) (w 0x42040c44d0021 0x2fc4008408b81e2 0x2862ed8010812b 0x42051cc930021)) (q (w 0x2c400840ab93a6 0x2de2e580108163 0x4205ec5d90021 0x39c00840898112) (w 0x33e0798010818f 0x4206bc4370021 0x12bc00840db8c26 0x37e0d4801081bb))) (q (q (w 0x42070c7f30021 0xec4008408d811a 0x39e080801081c7 0x42074cbdf0021) (w 0x127c00840198032 0x30e061801081d7 0x312008c0230021 0xa43604023956a)) (q (w 0x692077c6bb0d72 0x74c01d40f1879a 0x8840bc80d681e7 0x3d6657819e81af) (w 0x3a07bc09f0211 0x1d207cc0b500ae 0x11436e40fb83be 0x198423b86b4808b)))) (q (q (q (w 0x4cc062853f0d62 0xb4c03140fd8026 0x4060ab80e681ff 0x3ec16980bf00c5) (w 0xc3c2cc40638066 0x764042811f13be 0x3f406f80391486 0x4c0b280cd00c6)) (q (w 0xe606b80a507da 0x56c02b8b6d00d1 0xe2031c0f9001e 0x1143724039813e) (w 0x1aec20786b8808b 0x14fc35586610d82 0x59401580a5025e 0x43405a402b8072))) (q (q (w 0xaa02bc05700d2 0x67406e402b813e 0x31429f80ee810b 0x69401c865f195a) (w 0x1b92015c0a50056 0x35c01540198032 0x3dc015c147130a 0x1be03780d48073)) (q (w 0x13ca015c02b0072 0x11437483f30156 0x5a201cc6dd0dca 0xcf405d40458056) (w 0x24406080c50b3e 0x1f400980450056 0x1f64c2802b0026 0x31a04fca1f025d))))) (q (q (q (q (w 0x6940da8091036e 0xbc019800f0026 0xac03e87cd008a 0x4e0a3802b013e) (w 0xae009802b011d 0x34c076801d0031 0xaa00ec13f016a 0x24aa009c01300de)) (q (w 0x264009402b89b2 0x2fc01980fe8027 0x1ec0ec80e0808b 0x1bc2ae80d880df) (w 0x694657865f00f6 0x192037c013014a 0x2e403c806902be 0x664009806f0012))) (q (q (w 0x694052865f195e 0x212004c01300f6 0xc009807b014a 0x3a001c009000a) (w 0x260018033005e 0xe00480450005 0x59429e80a501e9 0x4c03d81a50006)) (q (w 0xc0b7842b0007 0xe58280028013 0x14f4001865f009d 0x4c004807b02ca) (w 0x1c64023874a8007 0x2e840514009995e 0x25403b86150f82 0x3e019802f00a6)))) (q (q (q (w 0x1f42009cc110021 0x1b82019c6bf0966 0xed2022c4411226 0xc00f86dd0366) (w 0xc008806d0b1e 0x11e04c801f0dba 0x201405281ef0139 0x191a023c1a5008e)) (q (w 0x1405b404f8c0a 0x23540188057014e 0x163a002c0030192 0x294002804f0132) (w 0x2d2023c04702ca 0x38a00cc01900ee 0x392027c04701d6 0xf420281050102))) (q (q (w 0x11404640538006 0x29437180530186 0x11c36e80030dca 0x182022c099009e) (w 0x13e06080e302ee 0x87c02781c70dbd 0x20b402286e9014a 0x1160018047034a)) (q (w 0x114001801f0025 0x172023c879034a 0x6d400f84050002 0x13e0d280030022) (w 0x15ca029c01f1821 0x1b04012854304b2 0x3404105867d0d6e 0x4400f8397034a))))))) (q (q (q (q (q (q (w 0xb9432a40258006 0x69402980250cba 0x13c00180110a8a 0x7c2378045014a) (w 0x69402280030022 0x81c0b688bc804b 0xc0228405010e 0x13e0528025000a)) (q (w 0x26bc32182350195 0x90c2a083cc80a7 0x25a029c0530d62 0x13c0298d01155a) (w 0x11468080a5000a 0x960128165034a 0x30440f54047808e 0x21e4023878f000a))) (q (q (w 0x69468080a5004a 0x4a002c099008a 0xc01e81a50c56 0x3043b580608027) (w 0x960018005007a 0x1fa023cc110299 0x94023820702f2 0xf402281a501be)) (q (w 0x36a012c003000a 0xe12023c0050006 0x35c05080c5005a 0x2f410f8195163e) (w 0x11c4fe802f0112 0x1140128013011a 0x1406784d5007a 0x72009c1a50006)))) (q (q (q (w 0x1400980c90062 0x1622002c9850132 0x122000c0030002 0x2009c005014a) (w 0x605484e1009a 0x2c45e9872f194d 0x134c03d80710002 0x69400280a50076)) (q (w 0x3cc00240018026 0x4c000854b034a 0x12cc2184001814a 0x100c054809909c2) (w 0x1ec05886610d6a 0x600080050027 0x29406a80490195 0x1ec00080150212))) (q (q (w 0x4946894001800a 0x69405484e1184a 0x26401f8ab50006 0x7d44bb4005814a) (w 0x14052803f034a 0x101406840058132 0x2200ec0030002 0x260da804b117e)) (q (w 0x26fc1c9840f0cc1 0x62004c0090a82 0x189c0ad80670116 0x1b8c37286eb0eea) (w 0x24a00cc001034a 0x2bc1ed80b3001e 0x2d2012c001003a 0x3c42a08075063e))))) (q (q (q (q (w 0xb6000805100ce 0x15044df80290725 0x940b2802d01e2 0x7400c81b5000a) (w 0xc42012c1a5014a 0x1a402080350982 0x1b1c00782bb016e 0x2bc1ed80b3020e)) (q (w 0x3e00e80010006 0xd6c007800902c9 0x640d28005114a 0x940aa841902b6) (w 0x2614052801d0002 0x1aec00880708013 0xc052883b0012 0x1e3c1664009800a))) (q (q (w 0x244c28038801f 0xb4408084a2803b 0x740b283c109fe 0xca00ec0090dd2) (w 0x444c280430a96 0x240028003034a 0x963c7805e8023 0x1400e8011001d)) (q (w 0x69400480a51076 0x640088024801f 0x29400780a909c2 0x1604c80050012) (w 0x151c03380e900c5 0x4fc028801f01ce 0x3540118001000a 0x42400a8541014a)))) (q (q (q (w 0x2b406d4005800a 0xe0008003000a 0xc0268a090001 0x16001800102ba) (w 0x14423f80210035 0xc000806702ba 0x1ac0b180028013 0x57403d800902ca)) (q (w 0x2c40028bd30002 0x20c01b40098006 0x19404d8d010026 0x240d2801b005e) (w 0x600080030f56 0x2ad4062854100e5 0x145e981a51a02 0x40b280090162))) (q (q (w 0x6052800300f6 0x69468080a50045 0x42403d80150a82 0x26400280010006) (w 0xe1558001930a 0x2002c0070001 0xa9400040078552 0x2e00580008013)) (q (w 0x2006c00d0001 0x5c02a400f804e 0x16a008c1090de6 0x44435786f30256) (w 0x400885f88027 0x32c00680050016 0x2c377800f00b2 0x4c000800d000a)))))) (q (q (w 0x1c001800f00b2 0x2c00680050002 0x14f402d86ae800b 0xc00380010a82) (w 0xc0158004800f 0x2d5c37940058012 0xe0018001000a 0x426980a50df5)) (w 0x3c0018007018a 0x34a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h48 h79 h84 h86 h87 h90 h95 h109 h112 h115 h123 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1390 u95 95) u123 123),(R u48 Z2332 48),Z3726⟩,⟨(R u65 Z434 65),Z1620,Z2690,Z3995⟩,⟨(R Z669 u109 109),(R u98 Z1936 98),(R Z2934 u185 185),Z4097⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z2145 98),Z3183,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u65 Z129 65),(R u84 Z1429 84),(R u63 (R u48 Z2388 48) 63),(R Z3900 u87 87)⟩,⟨Z512,(R u34 (R u1 Z1668 1) 34),(R Z2747 u125 125),(R Z4030 u87 87)⟩,⟨Z723,Z1986,Z2989,Z4120⟩,⟨(R u18 Z1094 18),(R Z2195 u171 171),(R u63 Z3236 63),(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1496 u95 95) u125 125),Z2488,(R Z3922 u87 87)⟩,⟨(R u79 Z557 79),Z1764,(R (R Z2801 u86 86) u114 114),Z4049⟩,⟨Z788,Z2021,(R u63 Z3037 63),Z4159⟩,⟨(R u84 Z1227 84),(R u48 Z2229 48),(R u63 Z3269 63),(R u84 Z1227 84)⟩⟩,⟨⟨(R u79 Z341 79),Z1525,(R u115 Z2639 115),Z3944⟩,⟨Z613,(R u98 Z1828 98),(R u127 (R u115 Z2849 115) 127),(R Z4069 u109 109)⟩,⟨Z814,Z2065,(R (R Z3118 u123 123) u128 128),Z814⟩,⟨(R u18 Z1299 18),(R Z2270 u112 112),Z3498,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1395,Z2338,Z3799⟩,⟨(R u65 Z443 65),(R Z1631 u160 160),Z2700,Z4013⟩,⟨Z703,(R u98 Z1944 98),Z2947,Z4101⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u98 Z2154 98),(R Z3200 u190 190),(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u84 Z175 84),Z1439,(R u63 Z2399 63),Z3904⟩,⟨Z542,(R u98 (R u65 Z1694 65) 98),(R Z2752 u125 125),Z4034⟩,⟨(R u79 Z755 79),Z2003,Z2997,(R Z4125 u109 109)⟩,⟨(R Z1153 u151 151),Z2201,(R u63 Z3240 63),(R Z1153 u151 151)⟩⟩,⟨⟨Z244,Z1501,(R (R Z2539 u81 81) u114 114),Z3926⟩,⟨Z584,(R u115 Z1780 115),Z2806,Z4053⟩,⟨(R u48 Z792 48),(R u48 Z2031 48),Z3075,Z4163⟩,⟨Z1248,(R u48 Z2236 48),(R u63 Z3273 63),Z1248⟩⟩,⟨⟨Z382,Z1542,(R (R u115 Z2645 115) u123 123),Z3948⟩,⟨Z617,Z1852,(R Z2881 u184 184),Z4077⟩,⟨(R Z829 u112 112),Z2088,(R Z3123 u128 128),(R Z829 u112 112)⟩,⟨Z1341,(R Z2275 u112 112),Z3613,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1406,Z2374,Z3848⟩,⟨(R u65 Z450 65),Z1649,(R Z2724 u181 181),(R Z4019 u87 87)⟩,⟨Z709,Z1955,(R (R Z2960 u123 123) u125 125),Z4109⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u98 Z2161 98),Z3222,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1470 u157 157),(R u48 Z2446 48),(R Z3908 u109 109)⟩,⟨Z546,(R u98 Z1731 98),Z2762,Z4038⟩,⟨(R u79 Z768 79),Z2008,(R (R Z3015 u90 90) u114 114),(R Z4131 u109 109)⟩,⟨Z1184,Z2218,(R u63 Z3246 63),Z1184⟩⟩,⟨⟨Z300,Z1507,(R u34 (R u18 Z2561 18) 34),(R Z3930 u109 109)⟩,⟨Z595,(R u115 Z1791 115),(R u63 Z2820 63),Z4061⟩,⟨(R u48 Z796 48),Z2047,Z3091,Z4167⟩,⟨Z1277,Z2247,Z3327,Z1277⟩⟩,⟨⟨Z401,(R (R Z1552 u86 86) u90 90),(R (R Z2670 u20 20) u51 51),Z3956⟩,⟨Z638,Z1888,Z2901,Z4081⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R Z2112 u109 109),(R u63 Z3128 63),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R Z1364 u155 155),Z2294,Z3637,(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u84 Z1425 84),(R (R Z2378 u109 109) u112 112),Z3866⟩,⟨Z498,(R (R Z1657 u95 95) u128 128),Z2732,(R Z4023 u87 87)⟩,⟨Z719,(R Z1982 u167 167),(R (R Z2964 u123 123) u125 125),Z4113⟩,⟨Z1069,Z2172,(R (R Z3227 u125 125) u128 128),Z1069⟩⟩,⟨⟨(R u65 Z226 65),Z1479,(R (R u48 Z2457 48) u176 176),Z3916⟩,⟨(R u79 Z551 79),(R u98 Z1739 98),Z2781,Z4045⟩,⟨(R (R u79 Z774 79) u95 95),(R u48 Z2013 48),(R u63 Z3024 63),Z4147⟩,⟨Z1197,(R Z2222 u123 123),(R u63 Z3265 63),Z1197⟩⟩,⟨⟨Z330,Z1513,(R u115 Z2630 115),Z3937⟩,⟨Z601,(R u34 Z1812 34),(R u127 (R u115 Z2837 115) 127),Z4065⟩,⟨(R u79 Z806 79),(R Z2059 u112 112),(R Z3096 u188 188),(R u79 Z806 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2258,Z3491,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z405,(R u63 Z1566 63),(R u115 (R u84 Z2680 84) 115),Z3960⟩,⟨Z650,Z1905,(R Z2910 u128 128),Z4093⟩,⟨(R u115 (R u84 Z952 84) 115),(R u34 Z2122 34),(R u63 Z3138 63),(R u115 (R u84 Z952 84) 115)⟩,⟨Z1370,(R Z2302 u173 173),Z3649,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1392 u95 95) u123 123),(R u48 Z2333 48),Z3756⟩,⟨(R u65 Z437 65),(R Z1628 u160 160),(R u84 Z2691 84),(R Z3997 u109 109)⟩,⟨Z671,(R u98 Z1937 98),(R Z2935 u185 185),Z4098⟩,⟨(R u84 (R u82 Z999 82) 84),(R u98 Z2148 98),Z3184,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1430,(R u63 (R u48 Z2390 48) 63),Z3901⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),(R Z2748 u125 125),(R Z4031 u87 87)⟩,⟨(R u79 Z751 79),Z1988,Z2990,Z4121⟩,⟨Z1133,Z2197,(R u63 Z3237 63),Z1133⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),(R Z2511 u51 51),Z3923⟩,⟨Z558,(R Z1770 u51 51),(R (R Z2802 u86 86) u114 114),Z4050⟩,⟨Z789,(R u48 Z2025 48),(R Z3042 u51 51),Z4160⟩,⟨Z1228,(R u48 Z2230 48),(R u63 (R u48 Z3270 48) 63),Z1228⟩⟩,⟨⟨(R u79 Z344 79),Z1529,(R (R u115 Z2641 115) u123 123),Z3945⟩,⟨Z614,(R u98 Z1836 98),Z2859,Z4074⟩,⟨Z815,Z2070,(R (R Z3119 u123 123) u128 128),Z815⟩,⟨(R u18 Z1303 18),(R Z2271 u112 112),Z3553,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1400,Z2339,Z3800⟩,⟨(R u65 Z446 65),(R Z1632 u160 160),Z2710,Z4015⟩,⟨Z704,(R u98 Z1948 98),Z2948,Z4102⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u98 Z2157 98),(R Z3201 u190 190),(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1440 84),(R u127 Z2425 127),Z3905⟩,⟨(R u79 Z543 79),(R u98 (R u65 Z1695 65) 98),Z2753,Z4035⟩,⟨(R u79 Z757 79),Z2005,Z3003,(R Z4128 u109 109)⟩,⟨(R Z1154 u151 151),Z2205,(R u63 Z3241 63),(R Z1154 u151 151)⟩⟩,⟨⟨Z275,Z1502,(R u34 (R u18 Z2551 18) 34),Z3927⟩,⟨(R Z588 u140 140),Z1781,(R u63 Z2808 63),Z4054⟩,⟨(R u48 Z793 48),Z2040,Z3079,Z4164⟩,⟨Z1259,(R u48 Z2240 48),(R u63 (R u48 Z3274 48) 63),Z1259⟩⟩,⟨⟨Z383,(R (R Z1547 u86 86) u90 90),(R (R u115 Z2646 115) u123 123),Z3949⟩,⟨Z618,Z1866,(R Z2883 u184 184),Z4078⟩,⟨(R u18 (R u1 Z833 1) 18),Z2093,(R u63 Z3125 63),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1345,Z2282,Z3632,Z1345⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1407,Z2375,Z3849⟩,⟨(R u65 Z452 65),(R (R Z1654 u95 95) u128 128),(R Z2726 u181 181),(R Z4020 u87 87)⟩,⟨Z713,Z1958,(R (R Z2961 u123 123) u125 125),Z4110⟩,⟨(R u84 Z1021 84),(R u98 Z2163 98),(R (R Z3224 u125 125) u128 128),(R u84 Z1021 84)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1471 u157 157),(R u48 Z2448 48),Z3913⟩,⟨Z547,(R u98 Z1732 98),Z2767,Z4039⟩,⟨(R (R u79 Z771 79) u95 95),Z2009,(R (R Z3016 u90 90) u114 114),(R Z4132 u109 109)⟩,⟨Z1190,(R Z2219 u123 123),(R (R u63 Z3247 63) u191 191),Z1190⟩⟩,⟨⟨Z310,Z1509,(R u115 Z2621 115),Z3932⟩,⟨Z597,(R u115 Z1792 115),(R u63 Z2821 63),Z4062⟩,⟨(R u48 Z797 48),Z2053,(R Z3092 u188 188),(R u48 Z797 48)⟩,⟨Z1280,Z2252,Z3328,Z1280⟩⟩,⟨⟨Z402,(R u63 Z1557 63),(R (R Z2671 u20 20) u51 51),Z3957⟩,⟨(R u79 Z645 79),Z1894,(R Z2906 u128 128),Z4082⟩,⟨Z917,(R Z2115 u109 109),(R u63 Z3135 63),Z917⟩,⟨(R Z1366 u155 155),(R Z2297 u173 173),Z3639,(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1426,(R (R Z2379 u109 109) u112 112),Z3868⟩,⟨(R (R Z509 u66 66) u90 90),Z1659,Z2733,(R (R Z4024 u87 87) u109 109)⟩,⟨Z720,(R Z1983 u167 167),Z2965,(R Z4114 u109 109)⟩,⟨(R (R (R Z1070 u81 81) u86 86) u87 87),Z2178,(R u63 Z3232 63),(R (R (R Z1070 u81 81) u86 86) u87 87)⟩⟩,⟨⟨(R u65 Z227 65),Z1481,(R (R u48 Z2458 48) u176 176),Z3917⟩,⟨Z554,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2782,Z4046⟩,⟨(R (R u79 Z775 79) u95 95),(R u48 Z2016 48),(R u63 Z3025 63),Z4149⟩,⟨Z1202,Z2223,(R u63 Z3266 63),Z1202⟩⟩,⟨⟨(R u79 Z331 79),Z1514,(R u115 Z2632 115),Z3938⟩,⟨Z604,(R u34 Z1813 34),(R u127 Z2840 127),Z4066⟩,⟨(R u79 Z808 79),(R Z2061 u112 112),Z3111,(R u79 Z808 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2259,Z3493,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z417 1),(R u63 Z1568 63),(R u115 Z2681 115),(R Z3981 u87 87)⟩,⟨Z652,(R u34 Z1906 34),(R Z2911 u128 128),Z4094⟩,⟨(R u115 (R u84 Z953 84) 115),(R u34 Z2125 34),(R u63 Z3139 63),(R u115 (R u84 Z953 84) 115)⟩,⟨Z1381,Z2329,Z3661,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1393 u95 95) u123 123),Z2336,Z3773⟩,⟨(R u65 Z440 65),(R Z1629 u160 160),(R u84 Z2692 84),Z4009⟩,⟨Z701,(R u98 Z1942 98),(R Z2938 u185 185),Z4099⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u98 Z2151 98),(R Z3198 u190 190),(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨Z139,(R u84 Z1437 84),(R u63 Z2394 63),Z3902⟩,⟨(R u79 Z539 79),(R u98 (R u65 Z1689 65) 98),(R Z2750 u125 125),(R Z4032 u87 87)⟩,⟨(R u79 Z752 79),Z1989,Z2992,Z4122⟩,⟨Z1136,Z2198,(R u63 Z3238 63),Z1136⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),(R Z2512 u51 51),Z3924⟩,⟨Z562,Z1777,(R (R Z2804 u86 86) u114 114),Z4051⟩,⟨(R u48 Z790 48),(R u48 Z2026 48),Z3071,Z4161⟩,⟨(R (R Z1232 u86 86) u87 87),Z2233,(R u63 Z3271 63),(R (R Z1232 u86 86) u87 87)⟩⟩,⟨⟨(R Z349 u87 87),Z1530,(R (R u115 Z2642 115) u123 123),Z3946⟩,⟨Z615,(R u98 Z1837 98),Z2869,Z4075⟩,⟨Z817,Z2076,(R (R Z3120 u123 123) u128 128),Z817⟩,⟨(R u18 Z1305 18),(R Z2272 u112 112),Z3582,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1401,(R u48 Z2341 48),Z3813⟩,⟨(R u65 Z447 65),Z1644,(R Z2721 u181 181),(R Z4017 u87 87)⟩,⟨Z705,(R u98 Z1949 98),Z2958,Z4103⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u98 Z2158 98),Z3220,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨Z185,Z1447,(R u127 (R u79 Z2427 79) 127),Z3906⟩,⟨(R u79 Z544 79),(R u34 (R Z1729 u2 2) 34),Z2755,Z4036⟩,⟨(R u79 Z763 79),Z2006,(R Z3012 u114 114),(R Z4129 u109 109)⟩,⟨(R Z1155 u151 151),Z2207,(R u63 Z3243 63),(R Z1155 u151 151)⟩⟩,⟨⟨Z288,Z1503,(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨(R Z590 u140 140),(R u115 Z1789 115),(R u63 Z2814 63),(R Z4055 u109 109)⟩,⟨Z794,Z2041,Z3085,Z4165⟩,⟨Z1273,(R u48 Z2241 48),Z3317,Z1273⟩⟩,⟨⟨Z389,(R (R Z1548 u86 86) u90 90),Z2647,Z3950⟩,⟨Z628,Z1877,(R Z2884 u184 184),Z4079⟩,⟨(R u18 (R u1 Z838 1) 18),Z2100,(R u63 Z3126 63),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1350,Z2283,Z3633,Z1350⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1413,(R (R Z2376 u109 109) u112 112),Z3854⟩,⟨Z455,(R (R Z1655 u95 95) u128 128),Z2727,(R Z4021 u87 87)⟩,⟨Z714,Z1961,(R Z2962 u123 123),Z4111⟩,⟨Z1023,Z2166,(R (R Z3225 u125 125) u128 128),Z1023⟩⟩,⟨⟨(R u65 Z221 65),(R Z1473 u157 157),(R u48 Z2453 48),Z3914⟩,⟨Z548,(R u98 Z1735 98),Z2776,(R Z4040 u109 109)⟩,⟨(R u79 Z772 79),Z2010,(R (R Z3017 u90 90) u114 114),Z4143⟩,⟨Z1191,(R Z2220 u123 123),(R u127 Z3260 127),Z1191⟩⟩,⟨⟨Z319,Z1510,(R u115 Z2623 115),Z3935⟩,⟨Z598,Z1794,(R u63 Z2826 63),Z4063⟩,⟨(R u79 Z804 79),Z2056,(R Z3093 u188 188),(R u79 Z804 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2253,Z3488,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z403,(R u63 Z1560 63),(R u115 Z2678 115),Z3958⟩,⟨(R u79 Z646 79),(R Z1900 u109 109),(R Z2907 u128 128),(R Z4083 u109 109)⟩,⟨(R (R Z941 u20 20) u51 51),Z2117,(R u63 Z3136 63),(R (R Z941 u20 20) u51 51)⟩,⟨(R Z1367 u155 155),(R Z2299 u173 173),Z3641,(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1427,Z2382,Z3895⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1663 1) 34),Z2736,(R Z4026 u87 87)⟩,⟨Z721,(R Z1984 u167 167),Z2966,Z4116⟩,⟨(R (R (R Z1072 u81 81) u86 86) u87 87),(R Z2191 u171 171),(R u63 Z3233 63),(R (R (R Z1072 u81 81) u86 86) u87 87)⟩⟩,⟨⟨(R u65 Z231 65),Z1490,(R (R u48 Z2459 48) u176 176),Z3918⟩,⟨(R u79 Z555 79),Z1746,Z2787,Z4047⟩,⟨(R (R u79 Z776 79) u95 95),(R u48 Z2019 48),(R u63 Z3030 63),Z4151⟩,⟨(R u84 Z1225 84),(R u48 Z2224 48),(R u63 (R u48 Z3267 48) 63),(R u84 Z1225 84)⟩⟩,⟨⟨Z333,Z1515,(R u115 Z2633 115),Z3939⟩,⟨Z607,(R u98 Z1826 98),(R u127 (R u115 Z2843 115) 127),Z4067⟩,⟨(R u79 Z809 79),(R Z2062 u112 112),Z3112,(R u79 Z809 79)⟩,⟨(R u18 Z1290 18),Z2265,Z3495,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u63 Z1571 63),(R u115 (R u84 Z2682 84) 115),Z3983⟩,⟨(R u79 Z656 79),(R u34 Z1916 34),Z2912,Z4095⟩,⟨(R u115 Z963 115),(R u34 Z2131 34),(R u63 Z3140 63),(R u115 Z963 115)⟩,⟨(R Z1388 u95 95),(R u48 Z2330 48),Z3697,(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1394,Z2337,Z3774⟩,⟨(R u65 Z441 65),(R Z1630 u160 160),(R u84 Z2693 84),Z4011⟩,⟨Z702,(R u98 Z1943 98),Z2946,Z4100⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u98 Z2152 98),(R Z3199 u190 190),(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨Z172,(R u84 Z1438 84),(R u63 Z2396 63),Z3903⟩,⟨Z541,(R u98 (R u65 Z1692 65) 98),(R Z2751 u125 125),(R Z4033 u87 87)⟩,⟨(R u79 Z754 79),Z1995,Z2994,Z4123⟩,⟨(R Z1151 u151 151),Z2200,(R u63 Z3239 63),(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z239 65),Z1500,(R u115 Z2525 115),Z3925⟩,⟨Z565,(R u115 Z1778 115),(R (R Z2805 u86 86) u114 114),Z4052⟩,⟨Z791,(R u48 Z2028 48),Z3074,Z4162⟩,⟨Z1235,(R u48 Z2235 48),(R u63 (R u48 Z3272 48) 63),Z1235⟩⟩,⟨⟨Z353,Z1536,(R (R u115 Z2644 115) u123 123),Z3947⟩,⟨Z616,(R u98 Z1839 98),(R Z2880 u184 184),Z4076⟩,⟨Z820,Z2077,(R (R Z3122 u123 123) u128 128),Z820⟩,⟨(R u18 Z1306 18),(R Z2274 u112 112),Z3602,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1404,(R u48 Z2345 48),Z3823⟩,⟨(R u65 Z449 65),Z1646,(R Z2722 u181 181),(R Z4018 u87 87)⟩,⟨Z707,(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125),(R Z4104 u109 109)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u98 Z2160 98),Z3221,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1469 u157 157),(R u127 (R u79 Z2428 79) 127),Z3907⟩,⟨(R u79 Z545 79),(R u98 Z1730 98),Z2761,Z4037⟩,⟨(R u79 Z765 79),Z2007,(R (R Z3013 u90 90) u114 114),(R Z4130 u109 109)⟩,⟨Z1182,(R Z2217 u123 123),(R u63 Z3245 63),Z1182⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1504,(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨Z594,Z1790,(R u63 Z2815 63),Z4060⟩,⟨(R u48 Z795 48),Z2043,Z3087,Z4166⟩,⟨Z1274,(R u48 Z2242 48),Z3325,Z1274⟩⟩,⟨⟨Z400,(R (R Z1551 u86 86) u90 90),Z2664,(R Z3951 u109 109)⟩,⟨Z637,Z1881,Z2889,Z4080⟩,⟨(R u18 (R u1 Z840 1) 18),Z2106,(R u63 Z3127 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1363 u155 155),Z2284,Z3635,(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1418 u20 20),(R (R Z2377 u109 109) u112 112),Z3857⟩,⟨Z486,(R (R Z1656 u95 95) u128 128),Z2730,(R Z4022 u87 87)⟩,⟨Z718,(R Z1979 u167 167),(R Z2963 u125 125),Z4112⟩,⟨Z1038,Z2170,(R (R Z3226 u125 125) u128 128),Z1038⟩⟩,⟨⟨(R u65 Z225 65),Z1478,(R (R u48 Z2456 48) u176 176),Z3915⟩,⟨(R u79 Z550 79),(R u98 Z1736 98),Z2778,Z4042⟩,⟨(R (R u79 Z773 79) u95 95),Z2011,(R u63 Z3019 63),Z4145⟩,⟨Z1192,(R Z2221 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1192⟩⟩,⟨⟨(R u79 Z328 79),Z1512,(R u115 Z2627 115),Z3936⟩,⟨Z599,Z1799,(R u127 Z2834 127),Z4064⟩,⟨(R u79 Z805 79),(R Z2058 u112 112),(R Z3094 u188 188),(R u79 Z805 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z2257,Z3489,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z404,(R u63 Z1562 63),(R u115 Z2679 115),Z3959⟩,⟨(R u79 Z647 79),(R Z1904 u109 109),(R Z2909 u128 128),(R Z4084 u109 109)⟩,⟨(R u84 Z951 84),(R u34 Z2119 34),(R u63 Z3137 63),(R u84 Z951 84)⟩,⟨Z1369,(R Z2300 u173 173),Z3644,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u84 Z1428 84),(R u63 (R u48 Z2385 48) 63),Z3896⟩,⟨(R (R Z511 u66 66) u90 90),(R u34 (R u1 Z1666 1) 34),Z2739,(R Z4029 u87 87)⟩,⟨Z722,Z1985,Z2968,Z4119⟩,⟨(R u18 Z1081 18),(R Z2193 u171 171),(R u63 Z3234 63),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1495 u95 95) u125 125),(R (R u48 Z2460 48) u176 176),Z3920⟩,⟨(R u79 Z556 79),Z1751,Z2793,Z4048⟩,⟨Z777,(R u48 Z2020 48),(R u63 Z3031 63),Z4158⟩,⟨(R u84 Z1226 84),(R u48 Z2228 48),(R u63 Z3268 63),(R u84 Z1226 84)⟩⟩,⟨⟨(R u79 Z335 79),Z1516,(R u115 Z2636 115),(R Z3943 u87 87)⟩,⟨Z612,(R u98 Z1827 98),(R u127 Z2846 127),Z4068⟩,⟨(R u79 Z811 79),Z2064,Z3113,(R u79 Z811 79)⟩,⟨(R u18 Z1293 18),Z2269,Z3496,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z424 1),Z1606,(R u115 (R u84 Z2683 84) 115),Z3987⟩,⟨(R u79 Z658 79),(R u98 Z1932 98),(R Z2933 u185 185),Z4096⟩,⟨(R u84 (R u82 Z997 82) 84),(R u34 Z2134 34),Z3177,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u48 Z2331 48),Z3703,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
