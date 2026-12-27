import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 548871) (lf 62126769446959) (lf 118211661586583) (lf 95667175669776)) (node (lf 2951695242168969052168) (lf 66524279136297) (lf 15503777959) (lf 475171)) (node (lf 32437673631771) (lf 4228341791) (lf 67627817787443) (lf 827459)) (node (lf 30239724199943) (lf 14027432139) (lf 8255266875) (lf 30239724199943))) (node (node (lf 13355786375) (lf 132504104607889) (lf 16711885013) (lf 95667712540696)) (node (lf 12013723795) (lf 136901614297241) (lf 1925227) (lf 16643981347)) (node (lf 18144022421519) (lf 106115490054304) (lf 66528306159669) (lf 126458199326806)) (node (lf 7046766631) (lf 13893197967) (lf 1007679) (lf 7046766631))) (node (node (lf 5033287691) (lf 7852171315) (lf 6375989279) (lf 10940022812)) (node (lf 47832447000599) (lf 67623924949019) (lf 132507057873101) (lf 105565330604086)) (node (lf 35736342732825) (lf 118210990497927) (lf 8121147479) (lf 138553901154406)) (node (lf 96218878664843) (lf 1728595) (lf 3350935) (lf 96218878664843))) (node (node (lf 918828891648401546) (lf 4353710855362368127014) (lf 893029) (lf 11677319198)) (node (lf 963870386017198214) (lf 68723839311901) (lf 1892559) (lf 15704342586)) (node (lf 811043) (lf 14564270217) (lf 4722911482203211497528) (lf 811043)) (node (lf 15906218125) (lf 14564368533) (lf 3342675) (lf 15906218125)))) (node (node (node (lf 1204359) (lf 62126769446929) (lf 118211594469526) (lf 113259361976336)) (node (lf 7674566190327676371080) (lf 66524279119897) (lf 66527500754985) (lf 548899)) (node (lf 10537361555) (lf 1581121) (lf 4501537041969656250418) (lf 16241279043)) (node (lf 100617059377319) (lf 14027432077) (lf 139104664527037) (lf 100617059377319))) (node (node (lf 11208417415) (lf 32439284441139) (lf 14564270233) (lf 10201096216)) (node (lf 14161436819) (lf 106115288604825) (lf 549497984988561450) (lf 11677417518)) (node (lf 3468267126628559306774) (lf 614467) (lf 136905641320629) (lf 136353804124246)) (node (lf 15637749927) (lf 14027448525) (lf 576527830432333886) (lf 15637749927))) (node (node (lf 9597722763) (lf 12685058227) (lf 1704096) (lf 105563585773596)) (node (lf 47830836371463) (lf 4501284810151336230938) (lf 139104396091565) (lf 126456051843126)) (node (lf 106113677893785) (lf 963883583378350214) (lf 7986896951) (lf 138554169589866)) (node (lf 3288703019) (lf 16309199059) (lf 3309861) (lf 3288703019))) (node (node (lf 43432789811215) (lf 101717107957911) (lf 531481937547378726) (lf 548894)) (node (lf 101715094462613) (lf 139101174472877) (lf 1974385) (lf 16912449594)) (node (lf 1859747) (lf 58829174300683) (lf 136904835801273) (lf 1859747)) (node (lf 279249568330465294) (lf 52232775721031) (lf 3342691) (lf 279249568330465294)))) (node (node (node (lf 1335443) (lf 97318524493969) (lf 136903762043093) (lf 131951059927056)) (node (lf 7674638256168252833928) (lf 106115288719541) (lf 136904835915945) (lf 14362632278)) (node (lf 103914654638235) (lf 4722659250934311682080) (lf 133605898215603) (lf 13825253454)) (node (lf 127005875364007) (lf 423382350740144198) (lf 16980476092) (lf 127005875364007))) (node (node (lf 84122371432583) (lf 92484965266054652776169490) (lf 14161633435) (lf 126454038577176)) (node (lf 99516339658901) (lf 7084382990303170461848) (lf 15772442827) (lf 117659421818926)) (node (lf 1318945) (lf 1745097) (lf 139104933028021) (lf 16107044965)) (node (lf 12416524425) (lf 16174948559) (lf 8658034801) (lf 12416524425))) (node (node (lf 11476885643) (lf 12416622741) (lf 63229100089443) (lf 126454307012636)) (node (lf 100615582834823) (lf 35738222026805) (lf 1135039063399170220) (lf 136351656640566)) (node (lf 12953329821) (lf 14027399367) (lf 113038991888536552793096246) (lf 136355683172466)) (node (lf 12684992683) (lf 133605092909203) (lf 3309863) (lf 12684992683))) (node (node (lf 25840603750407) (lf 101167352135830) (lf 128108608643271) (lf 15704342558)) (node (lf 101715094462601) (lf 864795044384964764) (lf 16175145169) (lf 126456722931776)) (node (lf 1482915) (lf 15772262603) (lf 1121530463204868280) (lf 1482915)) (node (lf 792729753094504590) (lf 4353854988144777773126) (lf 3342711) (lf 792729753094504590)))) (node (node (node (lf 2617434119) (lf 132504104607917) (lf 14564384921) (lf 85772107743256)) (node (lf 10403094675) (lf 106115288719513) (lf 1117024664621465768) (lf 16107044899)) (node (lf 720662262378037388) (lf 106115557105825) (lf 1099011914909499570) (lf 133054732320846)) (node (lf 8486322024707295297670) (lf 114912858300615) (lf 1056863) (lf 8486322024707295297670))) (node (node (lf 900812294115631238) (lf 819754100241744018) (lf 1654938) (lf 136349643374616)) (node (lf 17044108140563) (lf 67624059232307) (lf 62129722712109) (lf 133052584837166)) (node (lf 18144022437905) (lf 56630687948871) (lf 1135041812513849524) (lf 128658296356966)) (node (lf 32438747504683) (lf 16174948553) (lf 3227907) (lf 32438747504683))) (node (node (lf 95118293049483) (lf 1499191) (lf 128658297348258) (lf 136349911810076)) (node (lf 118209782145159) (lf 33539064504349) (lf 1974447) (lf 13825065018)) (node (lf 864779649611399312) (lf 14564335817) (lf 4722911483303528562776) (lf 864779649611399312)) (node (lf 11879686285) (lf 14564368595) (lf 3195187) (lf 11879686285))) (node (node (lf 113809185431687) (lf 1515577) (lf 128108608413863) (lf 16912449566)) (node (lf 7969822190145161576596) (lf 4362592303) (lf 132507057660081) (lf 136352327729216)) (node (lf 98967590600866) (lf 15772246155) (lf 8389615723) (lf 98967590600866)) (node (lf 35737416622121) (lf 4353854987594686316566) (lf 83572547584016) (lf 35737416622121))))) (node (node (node (node (lf 548883) (lf 62125695688721) (lf 118761685926086) (lf 100065222246416)) (node (lf 114908697059469) (lf 66524279136281) (lf 1044962122311188646) (lf 1335354)) (node (lf 32437539397643) (lf 4228309039) (lf 4501537042520553046098) (lf 15435874371)) (node (lf 56628540203047) (lf 15906480331) (lf 13946297033705831350330) (lf 56628540203047))) (node (node (lf 10134610055) (lf 8855301943827497320616) (lf 14564368537) (lf 100065759117336)) (node (lf 14161207443) (lf 106115288703129) (lf 549498535348551754) (lf 16644333688)) (node (lf 17044242358287) (lf 106115489988768) (lf 68727597867061) (lf 128657222615126)) (node (lf 11879653543) (lf 936862535504150670) (lf 974943) (lf 11879653543))) (node (node (lf 2885902347) (lf 4094107701) (lf 14564335777) (lf 95667980976156)) (node (lf 30238650327059) (lf 67623924883483) (lf 139104127639757) (lf 12214362166)) (node (lf 35736342732817) (lf 127008023109831) (lf 8121147447) (lf 131957099724906)) (node (lf 129204227498123) (lf 12470512450370236071954) (lf 3277079) (lf 129204227498123))) (node (node (lf 1171471) (lf 4353710855362368126998) (lf 1892455) (lf 12214255646)) (node (lf 963870385950048390) (lf 106115557138589) (lf 1892527) (lf 16107044922)) (node (lf 1368227) (lf 15638012041) (lf 136905641238745) (lf 1368227)) (node (lf 1433647) (lf 16443416725) (lf 3318163) (lf 1433647)))) (node (node (node (lf 1335431) (lf 106114751783085) (lf 1777753) (lf 117657408552976)) (node (lf 7674638247921714299016) (lf 35737953443865) (lf 66528037642281) (lf 13825064995)) (node (lf 10537361547) (lf 70922862567481) (lf 134706483716307) (lf 16643981379)) (node (lf 100616656707719) (lf 15906480269) (lf 16980541676) (lf 100616656707719))) (node (node (lf 13355901063) (lf 63225878454323) (lf 16711884953) (lf 113259898847256)) (node (lf 7748434236364146507923) (lf 136902151184553) (lf 15906726115) (lf 105564793733166)) (node (lf 3468267126628559306766) (lf 680003) (lf 139104664576213) (lf 138552827412566)) (node (lf 12416589993) (lf 114912858316945) (lf 8658067577) (lf 12416589993))) (node (node (lf 10403029131) (lf 12148170901) (lf 14497218720) (lf 113260167282716)) (node (lf 47832447049751) (lf 4501284810151336165402) (lf 132507057627309) (lf 128655075131446)) (node (lf 10805813401) (lf 1035941177416278150) (lf 7986798679) (lf 133057014022256)) (node (lf 4094009387) (lf 14295916691) (lf 3326245) (lf 4094009387))) (node (node (lf 43433863553039) (lf 101717107859607) (lf 531481937547149350) (lf 13825064990)) (node (lf 119307280507029) (lf 139101174472861) (lf 70926084186161) (lf 12885450816)) (node (lf 10773348927599370633250) (lf 12175328511995280900106) (lf 136905574121688) (lf 10773348927599370633250)) (node (lf 279249018239107086) (lf 52232641470487) (lf 3342701) (lf 279249018239107086)))) (node (node (node (lf 89070240874630) (lf 106114751783057) (lf 119311441764505) (lf 133050571571216)) (node (lf 1812127763) (lf 101717107974297) (lf 136905372803273) (lf 15435874339)) (node (lf 103914386186389) (lf 4722659250934043246624) (lf 134156727894226) (lf 126457662455886)) (node (lf 127005875298439) (lf 423382350740144142) (lf 139104597409980) (lf 127005875298439))) (node (node (lf 92919001325703) (lf 92487031301390908245950482) (lf 1720522) (lf 128653061865496)) (node (lf 954862087250813074) (lf 9150418326558640242840) (lf 1062978719843958954) (lf 126455514972206)) (node (lf 18144022470681) (lf 1745101) (lf 139104664330421) (lf 16241279077)) (node (lf 15637881001) (lf 14027448465) (lf 8658034753) (lf 15637881001))) (node (node (lf 13624369291) (lf 16443187381) (lf 106994141352965631956762658) (lf 128653330300956)) (node (lf 118207768879239) (lf 35738222026797) (lf 1974507) (lf 138550679928886)) (node (lf 10805780625) (lf 14564270279) (lf 2039929) (lf 138554706460786)) (node (lf 11611234445) (lf 16309182611) (lf 3326247) (lf 11611234445))) (node (node (lf 43432789794823) (lf 828762948696850582) (lf 128108608643239) (lf 16107044894)) (node (lf 119309428007061) (lf 1135011022027194524) (lf 16175145137) (lf 128655746220096)) (node (lf 1417385) (lf 13758980235) (lf 136904768684216) (lf 1417385)) (node (lf 1450033) (lf 4353854988144777773078) (lf 3187075) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 106114751733905) (lf 136903762043081) (lf 10200793112)) (node (lf 12013707411) (lf 136902151184567) (lf 1080992019110232232) (lf 16107462768)) (node (lf 846764701413228692) (lf 106115288670369) (lf 133605831098546) (lf 136353267253326)) (node (lf 1384489) (lf 14027448523) (lf 1056831) (lf 1384489))) (node (node (lf 900812294652502150) (lf 1089971177462849698) (lf 14094516378) (lf 138548666662936)) (node (lf 17044108140551) (lf 33539064422427) (lf 68726792478765) (lf 136351119769646)) (node (lf 35736342749209) (lf 118211393167559) (lf 1135043461982617780) (lf 131956831289446)) (node (lf 32438747488267) (lf 14027399313) (lf 3260675) (lf 32438747488267))) (node (node (lf 112710479093899) (lf 31339772796967) (lf 133056343859362) (lf 138548935098396)) (node (lf 819738705199775878) (lf 68723570860085) (lf 1925351) (lf 14362001466)) (node (lf 319523) (lf 15638077641) (lf 4722911483303528562744) (lf 319523)) (node (lf 15906250925) (lf 16443416787) (lf 3277107) (lf 15906250925))) (node (node (lf 927820697673220230) (lf 66524279136309) (lf 15504007367) (lf 11678277678)) (node (lf 7969822186296669536392) (lf 4362592287) (lf 132506789224625) (lf 138551351017536)) (node (lf 1368103) (lf 1053955576194228362) (lf 8389615675) (lf 1368103)) (node (lf 26941189333009) (lf 119311441748167) (lf 85771570872336) (lf 26941189333009))))) (node (node (node (node (lf 9518817198302440800262) (lf 62126769446957) (lf 118761685926038) (lf 9664151568)) (node (lf 114908697043081) (lf 35737953542169) (lf 1908841) (lf 12885426211)) (node (lf 32437673615379) (lf 4228309023) (lf 4501537042520553046066) (lf 15704342595)) (node (lf 88858040197222780681601030) (lf 13758980237) (lf 2072701) (lf 88858040197222780681601030))) (node (node (lf 11208351879) (lf 8855234388183685070992) (lf 136903762026649) (lf 10201022488)) (node (lf 12013756563) (lf 136902151184565) (lf 549498535348551722) (lf 16912769148)) (node (lf 52228882915351) (lf 106115221553312) (lf 139104933028083) (lf 131955757547606)) (node (lf 12416524455) (lf 1712209) (lf 974911) (lf 12416524455))) (node (node (lf 5033385995) (lf 4279914871868140961812) (lf 1769680) (lf 100066027552796)) (node (lf 47830836371475) (lf 2287666513556575436826) (lf 139104127639725) (lf 113261912113206)) (node (lf 35736342700049) (lf 118211393151111) (lf 7986896999) (lf 133056611369066)) (node (lf 783720904639398026) (lf 14430150867) (lf 3178789) (lf 783720904639398026))) (node (node (lf 25839664226311) (lf 4353710855362368028694) (lf 65427854647335) (lf 475166)) (node (lf 1253401) (lf 139101174472885) (lf 1695919) (lf 16241279034)) (node (lf 1400995) (lf 8560262142083443769480) (lf 136905641238713) (lf 1400995)) (node (lf 279249568330498086) (lf 1098997070630109332) (lf 3162467) (lf 279249568330498086)))) (node (node (node (lf 1204363) (lf 97318524526737) (lf 66526426882073) (lf 126453501706256)) (node (lf 7674638256168252850316) (lf 66524816023593) (lf 136905372803303) (lf 13825761358)) (node (lf 85772310036618) (lf 4722659250934311747632) (lf 134706483716275) (lf 16912449603)) (node (lf 127005875314855) (lf 1062963875027697804) (lf 139104597409980) (lf 127005875314855))) (node (node (lf 13356032135) (lf 32439284424723) (lf 136903761928345) (lf 117657945423896)) (node (lf 29139004497941) (lf 136902151184537) (lf 15906726091) (lf 11677491246)) (node (lf 3468267126628559273998) (lf 811075) (lf 139104664576181) (lf 15435874405)) (node (lf 11879653513) (lf 14027448521) (lf 8658067569) (lf 11879653513))) (node (node (lf 10403045515) (lf 16443154611) (lf 14497218720) (lf 117658213859356)) (node (lf 84023517546404981246148614) (lf 4501284809600976371738) (lf 139104127393965) (lf 131953610063926)) (node (lf 106113677893777) (lf 1035945575462789254) (lf 7986798647) (lf 136355548954736)) (node (lf 4094042157) (lf 16309215443) (lf 3162407) (lf 4094042157))) (node (node (lf 25840603750411) (lf 100617327796375) (lf 531481387455791142) (lf 14362001438)) (node (lf 101715631349911) (lf 139100905971869) (lf 16175177937) (lf 113262583201856)) (node (lf 1384611) (lf 13893214411) (lf 136905574121656) (lf 1384611)) (node (lf 11879702695) (lf 47834326425623) (lf 3285391) (lf 11879702695)))) (node (node (node (lf 1543626759) (lf 132504104607919) (lf 14564384969) (lf 136349106503696)) (node (lf 3422740499) (lf 136901614297269) (lf 136905372803241) (lf 15436374118)) (node (lf 103914386186381) (lf 106115557171377) (lf 134156727894194) (lf 128656685744206)) (node (lf 6715398561535624495238) (lf 423382350740111374) (lf 1056891) (lf 6715398561535624495238))) (node (node (lf 110511187370119) (lf 133602945179827) (lf 14094516378) (lf 131951596797976)) (node (lf 954862087519248530) (lf 9150449853405299277976) (lf 1941613) (lf 128654538260526)) (node (lf 18144022470673) (lf 14228750536) (lf 1135043461982863540) (lf 16643981413)) (node (lf 15637749897) (lf 16174948557) (lf 8657969217) (lf 15637749897))) (node (node (lf 13624500363) (lf 12685058197) (lf 106994141370980030466244642) (lf 131951865233436)) (node (lf 118209782161559) (lf 35738222026781) (lf 1974503) (lf 12885426234)) (node (lf 12953329817) (lf 15638012103) (lf 66528306077785) (lf 138555109113976)) (node (lf 15906218155) (lf 1089988771796639890) (lf 3309867) (lf 15906218155))) (node (node (lf 43433863667727) (lf 101167352037526) (lf 15638257863) (lf 16241279006)) (node (lf 119309428072601) (lf 4362592315) (lf 16174948529) (lf 131954281152576)) (node (lf 1482921) (lf 15772278987) (lf 1121530463204868280) (lf 1482921)) (node (lf 35737416622125) (lf 4353827965996922093590) (lf 3219847) (lf 35737416622125)))) (node (node (node (lf 9597689991) (lf 132504104607913) (lf 119311441666201) (lf 10200834072)) (node (lf 14161191059) (lf 101717107875993) (lf 1117020816129196200) (lf 16241279011)) (node (lf 846763051944411276) (lf 869298094524989600) (lf 2007157) (lf 138552290541646)) (node (lf 3288670247) (lf 114912858300559) (lf 1007735) (lf 3288670247))) (node (node (lf 1138699) (lf 1089970077883973778) (lf 6376054863) (lf 10469228572)) (node (lf 30238650343447) (lf 67624059232299) (lf 110016824881924623227781164) (lf 138550143057966)) (node (lf 35736342749201) (lf 113812943986823) (lf 8121147507) (lf 133056342933606)) (node (lf 58827831894059) (lf 16174948497) (lf 3293443) (lf 58827831894059))) (node (node (lf 95118293082253) (lf 30239992635415) (lf 133056612294818) (lf 286750)) (node (lf 963853893275631750) (lf 68723570860077) (lf 1925327) (lf 827450)) (node (lf 352291) (lf 14027399305) (lf 4722911483303528431672) (lf 352291)) (node (lf 12684992653) (lf 14295916693) (lf 3350935) (lf 12684992653))) (node (node (lf 927837190347636870) (lf 35737953558553) (lf 15504007335) (lf 12214255651)) (node (lf 7969822190145161560200) (lf 4228341815) (lf 1085497268139327664) (lf 13825065027)) (node (lf 30239724216359) (lf 5436448843) (lf 8255332459) (lf 30239724216359)) (node (lf 62125695688745) (lf 119311441748119) (lf 9663922192) (lf 62125695688745))))) (node (node (node (node (lf 1138823) (lf 62126769446953) (lf 118761685827734) (lf 105562780467216)) (node (lf 6493974569610265067656) (lf 66524816023605) (lf 66528037642343) (lf 12886237248)) (node (lf 32437673615371) (lf 4228243487) (lf 4501537042520552914994) (lf 16107044931)) (node (lf 88859811120682653817520134) (lf 15906513101) (lf 4722929499901061333052) (lf 88859811120682653817520134))) (node (node (lf 13355835527) (lf 1466419) (lf 16711885001) (lf 105563317338136)) (node (lf 14161240211) (lf 136901614280857) (lf 549498535348355114) (lf 100067235512366)) (node (lf 2287540397372235497486) (lf 581699) (lf 136905641320661) (lf 133055269191766)) (node (lf 11342766217) (lf 62127843434513) (lf 778303) (lf 11342766217))) (node (node (lf 5033517067) (lf 12416622771) (lf 1769632) (lf 10469457948)) (node (lf 30238650327047) (lf 4501284810151336230954) (lf 139104396091597) (lf 117659958689846)) (node (lf 88521223381137) (lf 127008023044231) (lf 7986896983) (lf 136355146301546)) (node (lf 1053936882281627786) (lf 133605092925651) (lf 3195173) (lf 1053936882281627786))) (node (node (lf 25840603766799) (lf 4353710854812276670486) (lf 531481937547378758) (lf 12885426206)) (node (lf 48929945346057) (lf 106115557073053) (lf 1080992568866095278) (lf 16643981370)) (node (lf 1466531) (lf 1663051) (lf 136905641107641) (lf 1466531)) (node (lf 279249568330498062) (lf 1761367) (lf 3309923) (lf 279249568330498062)))) (node (node (node (lf 1335435) (lf 106114751783081) (lf 14564384981) (lf 128652524994576)) (node (lf 7674638256168252850312) (lf 66524816023577) (lf 136904835915977) (lf 14362001443)) (node (lf 1286173) (lf 4722659250934311747616) (lf 134706483585203) (lf 117661569302606)) (node (lf 100617059360903) (lf 1695823) (lf 16980541628) (lf 100617059360903))) (node (node (lf 7305658333200028598407) (lf 63225878470707) (lf 9150562459341049888920) (lf 10201374744)) (node (lf 86321931657363) (lf 136901614182553) (lf 130307900334283) (lf 113261375242286)) (node (lf 3468267126078467915790) (lf 1679561) (lf 139104933028053) (lf 15704342629)) (node (lf 15637815465) (lf 114912858284177) (lf 8658067521) (lf 15637815465))) (node (node (lf 13624270987) (lf 12685090997) (lf 1859683) (lf 10469810204)) (node (lf 100615582834835) (lf 1548349) (lf 1080994218401956012) (lf 133053121708086)) (node (lf 10805813393) (lf 1035945575865442438) (lf 7986667575) (lf 138554572243056)) (node (lf 11879686315) (lf 14430134419) (lf 3211559) (lf 11879686315))) (node (node (lf 43432789794827) (lf 101167352135846) (lf 15638257891) (lf 15435874334)) (node (lf 119307817394327) (lf 139100905906333) (lf 16175177905) (lf 117660629778496)) (node (lf 1417379) (lf 113813212455051) (lf 136905573990584) (lf 1417379)) (node (lf 11745419407) (lf 65426780905495) (lf 3252619) (lf 11745419407)))) (node (node (node (lf 2617368583) (lf 106114751766673) (lf 16711885015) (lf 138548129792016)) (node (lf 5570256915) (lf 106115288719529) (lf 136904835670185) (lf 15704809578)) (node (lf 6936696433977169445004) (lf 106115557171361) (lf 134156727763122) (lf 131955220676686)) (node (lf 8486285992611741450374) (lf 423381800648753166) (lf 1056887) (lf 8486285992611741450374))) (node (node (lf 110512261243017) (lf 133602945163411) (lf 1720474) (lf 133051108442136)) (node (lf 1237015) (lf 33539064487979) (lf 68727060930667) (lf 131953073193006)) (node (lf 35736342749213) (lf 1630279) (lf 1117027414004367540) (lf 16912449637)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 3162371) (lf 8560118009301034123400))) (node (node (lf 86321394720907) (lf 16443220149) (lf 133606435250403) (lf 133051376877596)) (node (lf 118209782145171) (lf 68723839311931) (lf 1974479) (lf 548922)) (node (lf 12953329809) (lf 13490512009) (lf 66528306077753) (lf 12953329809)) (node (lf 12685025453) (lf 5973385299) (lf 3162419) (lf 12685025453))) (node (node (lf 113809185431691) (lf 100617260679318) (lf 15638257831) (lf 16643981342)) (node (lf 6789122479188201341064) (lf 4362592311) (lf 132507057856721) (lf 133053792796736)) (node (lf 1482925) (lf 13893197963) (lf 8389615731) (lf 1482925)) (node (lf 26941189365777) (lf 4353854988144777674774) (lf 3244411) (lf 26941189365777)))) (node (node (node (lf 11208302727) (lf 132503030800529) (lf 136903762043033) (lf 10939990040)) (node (lf 10403111059) (lf 136901614297257) (lf 1117024664621220008) (lf 16241680498)) (node (lf 846764701413179532) (lf 106115490054320) (lf 68727597867123) (lf 14362124374)) (node (lf 3825541159) (lf 14027448519) (lf 1007711) (lf 3825541159))) (node (node (lf 1812062219) (lf 1089971177395601554) (lf 6376054815) (lf 10469269532)) (node (lf 47830836387863) (lf 67624059232283) (lf 139104396091627) (lf 12214288438)) (node (lf 18143888220177) (lf 127008023060679) (lf 8121147495) (lf 136354877866086)) (node (lf 90068884532266470469812234) (lf 8855378520966094717072) (lf 3326211) (lf 90068884532266470469812234))) (node (node (lf 774704907479523466) (lf 65424633258023) (lf 827491) (lf 1335326)) (node (lf 963870386017198226) (lf 68723570860061) (lf 1925295) (lf 15435874362)) (node (lf 417827) (lf 15638143177) (lf 4722911483302723125304) (lf 417827)) (node (lf 15906349229) (lf 16443449557) (lf 3244363) (lf 15906349229))) (node (node (lf 1187857) (lf 66524816023607) (lf 127008828350631) (lf 12215148598)) (node (lf 1269787) (lf 4228341807) (lf 1990771) (lf 14362001475)) (node (lf 56628540153895) (lf 7315497035) (lf 8255332411) (lf 56628540153895)) (node (lf 35737416622097) (lf 119311441649815) (lf 10939924496) (lf 35737416622097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aaa3abc3cd0805 0x181a3acc2030412 0x1d663ac86010402 0x1d6e193832d08cd) (w 0x119a3aec3590669 0x19c0f3475f8a7e 0x1d8e0ff83128ec3 0xc4a3b2c18308d9)) (q (w 0x107419a47678412 0x121c29f8558883b 0x1dae14783128ed3 0x16a23b6c2fb0259) (w 0x9fc130476f8a7e 0x5ec23442f785ee 0xdd4219477184de 0x1d761c0875c8ee7))) (q (q (w 0xd1419a836f0025 0xebc19a436f8676 0x60c0f243ab8756 0x1dd61008312875f) (w 0x9c23bbc2d50ca9 0x15043904779816e 0x152c394477b8a7e 0x1ac23bdc77b0e7e)) (q (w 0x1b423bec6bb0a82 0x1b1a3bfc5410a9e 0x1dfe3bf87290a86 0x1e0629f85430d91) (w 0x1e04368854d0e7d 0x1e0e0de81e68f03 0x1e1e33087858cca 0x14ea2ebc5f30bad)))) (q (q (q (w 0xb6c2c3478984a6 0xea291c5ab0a46 0xd64203401f803e 0x121c235478b86a2) (w 0x157a3c7c53f0f1b 0x14fc2d58791890e 0x1e5605e812c8f27 0x1d723cbc2470471)) (q (w 0x10dc223844907b2 0x107c2b947998872 0x1e7629285168f37 0x1b523cfc2fb0621) (w 0x4a3d0c6e905d6 0xa7407b47a38d22 0x1e9e17a83108f4b 0x19923d4c21d0649))) (q (q (w 0x1a9400947ab85fa 0x1ebe34380128f5b 0xbca341c6830025 0x1ec6190832503ae) (w 0x108c19a83a90891 0xc8a3d9c4470852 0x1ed6174859103b6 0x10723dbc36d0871)) (q (w 0xea419a44138826 0x1caa3dcc6ed083b 0x1c3a3ddc679087e 0x1bba3dec66b087e) (w 0x19b23dfc667087e 0x1ef63de8441087a 0x1f06224875d0865 0x1f0e39585410ea9))))) (q (q (q (q (w 0xcd429b83870b15 0xbd418086668f8b 0x19fe33f80128f8f 0xba43e4c20b0645) (w 0x1b1c13f87288f97 0x64413b47cd8dde 0x1f4610581788f9f 0x1af23e9c6a50d7a)) (q (w 0x5e23e9c7d3041e 0x1a940bc46918d22 0x1b6c2a086e68d4b 0x19b42a086768fab) (w 0x1064215877e8faf 0x1f6e2a186768fb3 0x17060b585c10b95 0x15ba2e5c3770871))) (q (q (w 0x83c3e847dd8a4a 0x1f7e1e784048fa3 0x1f860b1816704ed 0x1f8e37c853d0ded) (w 0x19e23f2c5250a29 0x16ac37c47e78b56 0x16cc33b47e98b5e 0xed422247eb8cce)) (q (w 0x15cc2978493066a 0x16cc39447ed8ade 0x1c741d8874e8fdf 0x16c42da86f88fe3) (w 0x95c0d781788fe7 0x1fd60eb856f0ae6 0xba43fbc2190645 0x18ec2d686348ff3)))) (q (q (q (w 0x1ff620b85728ff7 0x1ffe0b1816704dd 0xc84192842b0fea 0x19823fac29902aa) (w 0x10fc3584801825a 0x92413748038cc2 0x1ffc3e881ed100b 0x198418086a8900f)) (q (w 0xc1c17f86649013 0x1f42406c8091017 0x1f463ff8191100a 0x1ffe35784410cc1) (w 0x1992402c3770865 0x196a407c6790af6 0x16a2408c2d705aa 0xb8435e48138aee))) (q (q (w 0xbe433048158c86 0xc1c35548178cce 0x19ca40bc81705f6 0x1c6a3c6c66f0f1a) (w 0x1ca240cc6770882 0x4a40dc677087e 0x1f84009467b8cf6 0x1a3634680128fc3)) (q (w 0x207633a84510ce1 0x1e3205ac24b0169 0x7a2125c6770a7e 0x58c0cb478d860e) (w 0x152c2a28726903f 0x19bc08086509043 0xe1c26848238dbe 0x209628f855c89a3)))))) (q (q (q (q (q (w 0x209e16f81bd0595 0x20a60b981770565 0x20ae2d385990ec5 0xba416c22f0591) (w 0x93c179482f868a 0x20ce0f981e69063 0x16643c848358646 0x20e60de81ea906f)) (q (w 0x17cc2db483b8b4e 0x16de0b580050b8a 0x98a41ec51f0ced 0x169c2cf850707d6) (w 0x20fe0f981e887d7 0xc4241ec83d0cf1 0x14742c3484185c2 0x211614182649087))) (q (q (w 0xc4a423c7cd061d 0x9fc31c484983e6 0xbcc18f484b84fa 0x5cc0ba884d843a) (w 0x1b9c0de86ba909f 0x214e0c1826490a3 0x4a42ac2830ab9 0xb3242bc023013e)) (q (w 0x21662d3859f045e 0x116a42dc18303d5 0x60c0f4445b82d2 0x98242fc20310bb) (w 0x147428248618306 0x219616a830e90c7 0x162a433c22f04c1 0x9fc3334869897e)))) (q (q (q (w 0x21b610181e690d7 0x98a437c3df0a6d 0x21ce1418871817a 0x19ca43ac22f04c5) (w 0x2dc1324877842a 0x21ee28e858e90f3 0x162a42cc1bd10b1 0x14da43ec59104ae)) (q (w 0x21fe2c8858b04ae 0x21a440c3db07a9 0x13e426748838436 0x221625a859089f3) (w 0x1c72443c2cf0621 0xec422248898a3e 0x22361b080909117 0x223e35b81ff0c21))) (q (q (w 0x223a448c40d0abd 0x223a449c1e30402 0x168c41b488f8eb2 0x22560de81e4906f) (w 0x66244bc2830df1 0xcd20ccc4e509c2 0x103c44cc41506da 0xcec20783349137)) (q (w 0xf3c44ec409080a 0x1a1c1bb836d0026 0x35c1bb87ae913f 0x199a44fc7bf113e) (w 0x228e37688a18882 0xcec203489f913e 0xf6444c48a5882a 0x1efc01684070812))))) (q (q (q (q (w 0x2284376889f0052 0xe8c3c587b89133 0xf640128899071e 0x1efc01684070812) (w 0x10ea44fc8a30052 0xeb43dc48a7879a 0xfec22248a98dda 0x22a421c804d0746)) (q (w 0x1bb41e783c50f5e 0x22b619d83349157 0x10ca457c40f0889 0x226444f88a11156) (w 0xb7c32448998f7e 0x22c6243855a913f 0x22ce012802d0745 0x22d621983c50f7d))) (q (q (w 0x1bb445488b31155 0x228445a84330f7e 0xdb445783349157 0x22ac3df83990676) (w 0x66437648ab9146 0x1a1c44c86670882 0x1be414188368333 0x102c20c84170c4e)) (q (w 0x135c20386f10dea 0x226436087bf09c2 0x228c0cc80291156 0x22661ef83348333) (w 0x22ae20784150669 0x75c17848af880a 0xa0c13a86c0916b 0xd1420448b784f2)))) (q (q (q (w 0x22ee41b86f49173 0x101c1c083510669 0xd8441748bd888a 0xdbc19a87af080e) (w 0xddc34383c5079e 0xdb40cc889d06da 0x21121b7c8a10dda 0xcd2417c5a70b46)) (q (w 0xdbc3df4845884e 0x22fe054843686df 0xdb422288ab0f7d 0xad21b7c36f073a) (w 0xdbc451439d82e6 0x111445088a886df 0x228e0de86d49143 0x1bc426b88b71175))) (q (q (w 0x199c22086ed09c2 0x1be4313840b0332 0x1efc2038419082e 0x15cc12985388333) (w 0x92417848b78ad6 0x10cc1fd87be9177 0x6660cc836f088a 0x7c21b7c51f0ab5)) (q (w 0xf1444e48c183a2 0x110437688a90752 0x6660cc86670f7e 0x22ac3dc836d0745) (w 0xac2018415081e 0x1a1c42b809f0f5e 0xe6420146878dda 0xdb445587b9888a))))))) (q (q (q (q (q (q (w 0x1bb4343843510af 0x1a1e0cc86670882 0x10dc454c0530865 0xf1445046878d0e) (w 0x6660cc868707fa 0x126a343c183105d 0x20be2b5856f0366 0x1efa450c1af0ae5)) (q (w 0xeb420e41998332 0x1efe2d38782883b 0x9dc13881a5103d 0x187e30f80129187) (w 0x15721cfc39f0805 0x231e28b88c58a3a 0x2326192824f0645 0x232e0ba8177044a))) (q (q (w 0x233627184df08b1 0x233e114822d0b6d 0xaca0b6c16d0025 0x234619183210356) (w 0x1452469c3b90669 0x10bc22348d5889e 0x162a46bc32f0666 0x236619a83df099e)) (q (w 0x236e224875d088d 0x23762d185990abd 0x9ba46fc2970641 0x65e0ba8291032e) (w 0x2376243827911b9 0x238619281d70641 0x238e2248359088d 0xcd4472c3df0b15)))) (q (q (q (w 0x892473c3b509da 0xc942b688e1035e 0x1abc21e86b091d3 0x23b6292858a91d7) (w 0x1012477c3530691 0xdc421c48f1879a 0x23d61e4843691e7 0xc3a47bc2d50f4d)) (q (w 0x15aa47cc5a10b2a 0x15ba47dc4970836 0x101247ec56b0366 0x180a47fc40906a6) (w 0x4a2480c6a700ce 0x29408649038b3e 0x10fc05f8128920b 0x55c1db8448920f))) (q (q (w 0x242e29e85a89213 0x1012486c101120d 0x14c1bd490f882e 0x14da488c4370866) (w 0xc3a489c24d0a1e 0x53c1df49158b66 0xccc1988445088e 0x24662da85a8922f)) (q (w 0x128a48dc51d0ab1 0xea48ec579096e 0xcd21abc02106ae 0x211248fc4290846) (w 0xed446948458842 0x2486034812a91a7 0x248e18081010251 0x24962fc81350c31))))) (q (q (q (q (w 0x244046801d0075 0xee1a18408803b 0xfda046c7590625 0x1a40964927816e) (w 0x24ae034876c9253 0x4a2496c0cb07ed 0x16a2497c3050196 0x68c40f4931901a)) (q (w 0x24d619c83f69267 0x9d249bc0ff120d 0x16a249cc18b053a 0xc14353493b8af6) (w 0x1da63b486b6927b 0x1d7a49fc1310251 0xc14438475f890e 0x25060aa87b290e3))) (q (q (w 0x1e424a1c4f70ad5 0x54c1df49458a7e 0x251e2698445088e 0x1aca4a4c54b0b51) (w 0xac20247698ed2 0x1a41ca494b8806 0x253e19c86ae929b 0x21524a8c4ad0865)) (q (w 0x8741914855881a 0x25560aa832092a7 0x255e4a5834b0805 0x11124acc417105d) (w 0xa440f495b882e 0xfda4aec26f04e2 0x10ca4afc621017e 0xf6c41749618706)))) (q (q (q (w 0x259619c83f092c7 0xcd44b3c3870889 0xfc24b4c3c7082e 0xe1c222896b8816) (w 0x137447586b10782 0xcd4422896292db 0x13744a7896c92c7 0x19824a7c6b10a96)) (q (w 0x23ac4b2496d920e 0x25a44a7896292df 0x11124a7c6b312a2 0xcd442283db1286) (w 0x13064a8894f0982 0x102c1e6896f0d61 0xf0426e84450d5e 0xe1c35d853f12a2))) (q (q (w 0xcd2260c6b30982 0x13064a884c10792 0x13024a7c29704dd 0x8d428a44c189b6) (w 0x12342b549698a52 0x25c61ed856a92df 0x4a24b9c4dd12ad 0x23b435e4975817a)) (q (w 0xdc421949778b5a 0x25ee0d4849a92f3 0x1a4330497d8ae6 0x26064bc833492ff) (w 0x144c28d824d0a75 0x14fc2d885589307 0x25243584985890e 0x262620b8956930f)))))) (q (q (q (q (q (w 0x15ba4c5c0690725 0x12c4219498d884a 0x149c4c8c513131f 0x10342ac49939302) (w 0x251c35b8621090e 0x1ac429f84dd09a6 0x264c35d833312e6 0x26041ef851d0d66)) (q (w 0x55440b49739322 0x24f649e86609323 0x1af44cac52b0b15 0x264c35d89730b56) (w 0x130626d84c11302 0x205a4b9c3430805 0x16b42d4481782ae 0x25962a589649303))) (q (q (w 0xfe24c9c7690d75 0x26443108661017e 0xce42a5896b088e 0x180449086609323) (w 0x111422383b70262 0x10e44c8896b01fe 0xcd42a5833906e2 0xf341e486b111d6)) (q (w 0x1abc35984c10782 0x16c435d44c189ba 0xa6c2b7496b92ee 0x7e0d3801e92ef) (w 0x116205ac09b0169 0x59c11e41a782d2 0x6560b18194847b 0x71222cc16908b9)))) (q (q (q (w 0x5940e341c582ca 0x8fe0b3823e838f 0x8e211dc1670475 0x59c3cb423982ce) (w 0x1e5e184888e88bb 0x148a447c1691199 0xca41b545238af6 0x6fe0ae81be86d7)) (q (w 0x8c2119c15f0465 0x56c0c2423182be 0x12f623084bc830b 0x61a1e1c32b0785) (w 0x584229418782b6 0x5860b0845488a7 0x24e222ac2990d7d 0xc543e848cd81a2))) (q (q (w 0xfae2a483ea8fa3 0x65a413c57b104d 0x20343c3419782e2 0x24e617e82668f0f) (w 0x98a439c30510e5 0xc044864991860a 0x24862208920921b 0x19ba496c54f1259)) (q (w 0x1ffc400424b8496 0x20064018800932f 0x122dec5bd0009 0x16e400245bf8b7e) (w 0x162dd80048b73 0x5aa2ddc5c502d5 0x17240b545c58b8e 0x15462f8855082d7))))) (q (q (q (q (w 0x17922c1c5f70b05 0x17cc2e645c78be6 0x17362fa85d88b93 0x16e22e2c5f50b89) (w 0x17b400245b98bde 0x16f62f185bc800b 0x16fa2e9c5dd0ba5 0x58c00945bf8bba)) (q (w 0x5c60b8801282c7 0x4a0b4c1690025 0x59c009416582ca 0x5be0b7801282cf) (w 0x4a2ecc65f0025 0x1a7c00945dd8d2a 0x179634d80128bc7 0x4a2f6c6410025))) (q (q (w 0x1a5c00945ef8d46 0x4e2ff80128be3 0x5e2005c00b02f1 0x440bc400f801e) (w 0x5e619684528023 0x5e20b0c32d02c1 0x117c0b0417988be 0x114e1ed891282c3)) (q (w 0xbda22fc38709f1 0x10fc49742f78a86 0x17ce18a880689f3 0x21ca2fac2ff104d) (w 0xee447345f78a86 0x1906099890c8bff 0x259232fc43f1259 0x136c2604695887a)))) (q (q (q (w 0x1a5e134845c8983 0xf7c34dc39b0889 0xf2428984331222 0x1a7e26081a7066a) (w 0x1a8e007800b02cd 0x201e00480a31185 0x1e9a413c54d0b51 0x44408648e785ae)) (q (w 0x146c05289830b22 0x1ac44b68620921b 0x4c4486895b0856 0xe0c1c08449088a) (w 0x10cc07f880d06e6 0x244e19981a7086e 0x1ad435485811261 0x244c1e686b10a96))) (q (q (w 0x200c35984c10d3e 0x130434f8913079a 0x24b649086609227 0xfcc497c0bf0cc1) (w 0xdcc48649658a96 0x10bc1e684370866 0x131c224844502aa 0x1af435586b7076a)) (q (w 0x1aec2d585b30b62 0x1a7c19984c1034e 0x25ac35b490d9226 0x2a4ccc387076a) (w 0x1aac27e8219043a 0x59c4b585af0d6e 0x158c1b983830d7a 0x10cc05285290a4a)))))))) (q (q (q (q (q (q (q (w 0x266e21b85130a36 0xdb430080690d5d 0x3fc3218439029e 0x2fc483812d1246) (w 0xf044b246438262 0x10ac35886211336 0x2664222895b0816 0x1acc4898599121a)) (q (w 0x1a7e34f84c1034e 0x146a046c08d0d55 0x2642486c51507b6 0x138435749138196) (w 0x266e3be85a892cb 0x2676260838f1221 0x1ada4cfc28f061d 0x25924d0c6b5123a))) (q (q (w 0x248a4cec69f133a 0x77c26749a3817e 0x26724d2c58b0b1e 0xc424cec3350792) (w 0x149c4b74815902a 0x26a61738322934f 0x262a4d5c4d50d6d 0x16fc2f4498b874e)) (q (w 0x53c22449ad82f2 0x17824d8c3b7135f 0x2c33d45e18b7e 0x26aa4d9c00f0022) (w 0x241a4dac6af1316 0x11cc13749b78276 0x26ee065812c9373 0x1ad435485810b51)))) (q (q (q (w 0x1df63be880d0982 0x26741c08433079a 0xd9c1b689b4937b 0x198421783cd0866) (w 0x1a7c48481550c02 0x26d622284490666 0x26824dfc5810d51 0x1af44c1844f09aa)) (q (w 0x164416789149343 0xa3c1b383831342 0x10641e686210866 0x4c44da86ab0efa) (w 0x1a7c2608449088a 0x1aec4ce880d0666 0x68c137477d937a 0x23a4112850f1343))) (q (q (w 0x23a614d832511c2 0x15bc23b850f04dd 0xa6c47484430ae6 0x10cc2d4854f0d4e) (w 0x1ad42bc8381076a 0x1a44b248e99212 0x198431080bf025a 0x23a4224813102aa)) (q (w 0x25b2474c9090c02 0x20524b2c0ff028a 0x10ac22381310296 0x10e43cb89650c42) (w 0xedc1c083b50c02 0x3fc1e08436902b 0x24de49b843692cb 0x112433086430d51))))) (q (q (q (q (w 0x2054222842b0c42 0x190e35e88e90d56 0xf3440ac3810865 0x124400748e992b6) (w 0xb9418b856d021a 0x3fc4b649b58222 0x111421586210262 0xe0c1c384390892)) (q (w 0x23a4358864311da 0x1a7c260880d0efa 0xd1c20444c1933a 0x10cc1b687fe8c87) (w 0x26742608803079a 0x1df621089a68983 0x26aa4b6c3b10891 0xf4c4da49a78b62))) (q (q (w 0x14942c784330872 0x1af41c184cd0d56 0x1aec2d6896b0b6a 0x266434f8449134e) (w 0x1a7c4d584c1133a 0x1a7e22885028983 0x25ae15282ab1365 0x10344ccc0bf07e5)) (q (w 0x269e3108661133b 0x101a4d5c3db0b1d 0x89c3bc49b5816e 0x1ee63dc84328ef3) (w 0x26124dec39b0865 0x138435949c18a3e 0x27161e289569387 0x16a24e3c3c107e1)))) (q (q (q (w 0x272e35a89c98afa 0x10144a5809f0cf5 0x19ee219843700a6 0x5544d349cd878a) (w 0x273e4e686b0934f 0x1aa44e8c57f0b51 0x4e448349d38a7a 0x275e269891093ab)) (q (w 0x1ae435d880d13a5 0x273440149d98982 0x277625b858693b7 0x27644ed840f1005) (w 0x75c11249d9866a 0x111a4edc3250642 0xcd44ec89df8842 0x111426983be93c3))) (q (q (w 0x2444278897093c7 0x11144f183bf12e3 0x258c21949e38842 0x222c4f2c4e10736) (w 0x108440b844513c6 0x205e4f0833513b2 0x163c262824f1365 0x14bc47e856f0b16)) (q (w 0x279e05f812c93c7 0x1acc4f4c5450b51 0x27b629789a493d7 0x24da4f7c0ff086d) (w 0x136c310866112c6 0x2784098894709a6 0x10844e686b1102e 0x10e249bc33513b2)))))) (q (q (q (q (q (w 0x258e1b3894781fe 0x151c40b89371395 0x276421089cd0d62 0x24de26086b9066a) (w 0x108444589e50889 0x14bc2c549e1866a 0x27c626e89ca93cb 0x27343588547126e)) (q (w 0x108440b84c10d72 0x23aa40bc9d9066a 0x278419a8421139a 0x201a40bc9d9102e) (w 0x261435948078152 0x24de295851291d7 0x21fa2f5c5c10bd5 0xf1c28948e591ca))) (q (q (w 0x14b428a49d98a56 0xfcc1e0851293c3 0x190e06c864293e7 0x71233dc3cd0cf5) (w 0xd1c20349f583a2 0x27e61a0833493ef 0x27ee21c80a707a9 0x27f6199837112f2)) (q (w 0x18824ffc8d30891 0x266620584291332 0x257e205842912bd 0x157a500c5c702f1) (w 0xe52501c28f0816 0x103c223497f92fe 0xed440b4a0593fe 0x141a503c4450772)))) (q (q (q (w 0xd443ab45078782 0x21fa504c4150896 0x1aa2505c3870666 0x274c35c4a0d8afe) (w 0xdec21c49d38d76 0xf5400680a7141f 0x9e42af4a119222 0x257e19c895e9427)) (q (w 0x28564e9867b1335 0x130450a84151335 0xce44bf499b93a6 0x18041d284db0d66) (w 0x25fe4e984c10776 0x11144bf89bf0d69 0x19ec358497f9336 0x19824bfc9d312fe))) (q (q (w 0x1ac44cd859d12be 0x274c260897f082a 0x24441e0899892bf 0x130420a86b1065e) (w 0x19844af86b309b6 0xe3c4cd859d12fe 0x884192495f93a6 0x1ae426d89ea92ff)) (q (w 0x266e14d831e9333 0x8f24dfc4c70b15 0x274e13b8275048e 0x104620d84110669) (w 0x27da4f5c0510389 0x109419a49f781b2 0x27bc27c4425885a 0x285e1568324942b))))) (q (q (q (q (w 0x28661988493116d 0x10ca50dc1010595 0x130c19a49fb93f6 0xab42b94a1d8b22) (w 0x204073812c943f 0x39e08484368103 0xa40d2826b0329 0x15b20cac4070906)) (q (w 0x116a135c531052a 0xd6c45b4a2189b6 0x3fc4964a238662 0xedc1c086010872) (w 0x24b622284470262 0x65435985450d3d 0x28442b585730a3a 0xcc41ad83510782))) (q (q (w 0x116449688171222 0xe3c22289990d6a 0x1ae4506895f0d72 0x151c4fe89ca925b) (w 0x24b442284170d62 0x1642496c6b912be 0x15ca4ccc4c505de 0x283624889cb853e)) (q (w 0x205e1988333102d 0x14e2512c38112b5 0x1a9a513c49b02ea 0xa7c15786210182) (w 0x28ae1e9851a9453 0x1042516c1df0b1d 0x144a517c3cd12c2 0x28bc47649c7938e)))) (q (q (q (w 0x28c6264858c945f 0x232519c35b0889 0x1112046c13102a2 0xeec0464a35874a) (w 0x281a046c445088e 0x1aca503c4c1084e 0x19ec35884db1292 0x257c49684c1084e)) (q (w 0x25242bd86a89293 0xa6c0ac49498d7a 0x16a42a786a70542 0x252435a8579011a) (w 0xd6c1dd857304f2 0x19ec22284470d62 0x109c35e8a070d6e 0x2364af892d0982))) (q (q (w 0x109c2928a330ad5 0x2344af892d0982 0x1dcc1ec89fa811b 0x24b60d7849a8cf7) (w 0x27ea4a4c3d90ee5 0x14bc417495f86da 0x14bc19a4a078662 0x28de262858c9467)) (q (w 0x23435785451385 0x28ee1ed87729473 0x257a51ec9ed0669 0xd6c2b54a3f8666) (w 0x27964f283349483 0x2343578a3913e1 0x130c43f49f18d72 0xb944d94a39866a))))))) (q (q (q (q (q (q (w 0x5fc2344a4385d2 0x534190417f8912 0x291614d83208913 0x14fc3b4851d13e5) (w 0x35c20247698d66 0x149c28949f387a2 0x29261248238948f 0x1abc4e1857713d1)) (q (w 0x270e35e86b9011a 0xea073c3d301cd 0x21fa01dc0a7013e 0x12a24f4c333098e) (w 0x14944c94a4b82f2 0x160416449938a3a 0x133c3db80ff0d52 0x145416781df044e))) (q (q (w 0x234357858b0b1e 0x69c26b89930d6a 0x29364f386609327 0x2002527c77b0b51) (w 0x4c45264801817e 0x294620b89fa949b 0x1ac4310892f0ed1 0x109c20a84290d76)) (q (w 0x135c27081a70816 0x130404686af09ba 0xcec20147699386 0x13043b48987079a) (w 0x1ad435985791386 0x1abc35e84dd09c2 0x89c137433b811a 0x27c427089928d6b)))) (q (q (q (w 0xcec22284dd0816 0x2343578817083a 0xcee298856e811b 0x28ca3b4c5310b1d) (w 0x290c2c8858f098e 0xc7a249c493092a 0x14c42b648178b12 0x86410e896b1366)) (q (w 0x25ac40b856c925f 0x163a40bc92f0992 0x1494520496b8a5a 0x205c27e49878982) (w 0x2442249c493125e 0x131c25f833507b2 0x19840348800902f 0x27fc30081311003))) (q (q (w 0x108448486b10c42 0x1aac42284170856 0x16ac2d786b70d76 0x262c35b492f8b5a) (w 0x55c24986610c02 0x180440086b08927 0x13f40eb89b3043e 0x124c35585b50d6e)) (q (w 0x16442c585310ac6 0x27ec31083670706 0x105c21584210982 0x11240988427108a) (w 0x234357892f0d7a 0x130440b88e48927 0x1ac41e089a69003 0xcbc20a84d31222))))) (q (q (q (q (w 0x16c435586b71002 0x112424986bb0b66 0x1abc49786bd0b2e 0xe044fd4493811a) (w 0x205e42284170842 0x1aec40085b10d6d 0x124c1ac84c1102e 0x234357892f0d7a)) (q (w 0x200626b86b68927 0x105c21084c112bd 0x205e2498427108a 0x2002497c3a91089) (w 0x124c40b86bb0b62 0x20062228493811a 0x1ac433080bf132d 0x19843108069139a))) (q (q (w 0x1804223813102aa 0x1adc35588d3077a 0x23435e85ad0b5e 0x205e40086af0926) (w 0x12ca4afc2ab0ae5 0x43422d84e700a2 0x10cc52183cf0922 0xe042c889fb0872)) (q (w 0xd6c1df833312ce 0x261c223815702a2 0x1a9c05e8996930f 0x20044c385730536) (w 0x1a40aa86210262 0x55c30086af0cc2 0x111c35b85b50d56 0x261e0468493102e)))) (q (q (q (w 0x93c4d98a2907f1 0x24442ba83390782 0x1ac426484f70d66 0x27944b7858f10d2) (w 0xed41dc852f139a 0x165c40b898711a6 0x20043578493011a 0x55452686208aeb)) (q (w 0x124c223866100d2 0x180435785b30d56 0x20042d886b7077a 0x273c04685750d76) (w 0x1aec2d886b711a6 0x124c04688010aea 0x1af44f18a3c8aeb 0xeb41d886b70b5a))) (q (q (w 0x180622283a9083a 0x1aec2d8888b0d6d 0x23424985750c02 0x124e1ef8538811b) (w 0x95c2b645758ada 0x198622b85148c03 0x1abe01480a302c5 0x101a359c345080d)) (q (w 0xa3c36848018832 0x21a62bd86be902f 0xc424b7c0750255 0xa1418749878402) (w 0x15144e8498b85a2 0x44007867e9327 0xf6428949978016 0x9242c749a787be)))))) (q (q (q (q (q (w 0x27361ba867a9387 0x273e21c80a70865 0xc824f1c3b30891 0x26a24f8c2e30546) (w 0x26c448f49a9842e 0x28ce17183209453 0x2440da83630039 0x75c0ed8590836b)) (q (w 0x290e0de84a49483 0x20ba526c17b03d1 0x140a45bc8b7144e 0xa3c3ba4a27907a) (w 0x6f42544a538332 0x295e13e826294ab 0x8e252cc0a102cd 0x296e28d8513049a))) (q (q (w 0x102420283530695 0x146a52fc3cf14bb 0x93428d4a61879a 0x16da531c3cd0a26) (w 0x8e428d4a658396 0x295a533c3cd14c6 0x239a52bc5a30b4e 0x64413a4a698412)) (q (w 0x23de0a188f694d7 0xd1445c83d9080d 0x169c2cc831094db 0x9d4148823c94df) (w 0xcfc19a4a7184ee 0x69411e827094e7 0x29d64e9881f02ea 0x181253bc2010f4d)))) (q (q (q (w 0x9342c64a798406 0x29f60f981e494f7 0x29fe1af8355080d 0x274a540c1bd058d) (w 0x79a541ca75004a 0x5ec0f24a858402 0x2a261b384a6950f 0x794163817b0d69)) (q (w 0x2a2e47a83348d6b 0xb1a4d5c9ab086d 0xb6e17e822905b6 0x7a217ec41d0895) (w 0x7fc1884a8d80c6 0x2a464978448951f 0x168c34f4a93888e 0xd4c1a64a958b3e))) (q (q (w 0x169c2cc876a952f 0x2a6e22885049533 0x15b254ec4c30b15 0x2a7419a835f08ba) (w 0x149428a85130152 0x11742b74a9f934e 0x145428980a9153e 0x24843324a9f8a4a)) (q (w 0x24ea550c6d90c0a 0x1d42fe4aa38b5a 0x19c3044aa580d6 0x232553caa50cd6) (w 0x105c3de4aa98ffe 0xc1c18186629557 0x2abe03a812c955b 0x2ac6065854f07e5))))) (q (q (q (q (w 0x192a559c1310891 0x2ad636c866b0202 0x1b8c33981010ca9 0x2ae62da874e956f) (w 0x15c255dc3cd0a25 0x199a2b8c35906b6 0x1bda55ec6ed00ea 0x178a55fc6130426)) (q (w 0x2a560c00f0016 0x1a8a561c20f0416 0x1152562c20f0416 0x1a0a22ac3050602) (w 0x1762563c00f0016 0x2b26008800f0016 0x11543d5c7ab0cc5 0x139448844558532))) (q (q (w 0xc1418086be9597 0x2b1a567c7ab159b 0x2ab449e4ac78022 0x2ab640e8468927b) (w 0x2b4622a87c70cc9 0x22c2569c0110f5d 0x2b4a56ac5a50b36 0x1e22569c00b001e)) (q (w 0x1b5256bc515121a 0x11543e38ad105f6 0xdbe243836e88ab 0x1bba34ac3c10d29) (w 0x162a568c6f10672 0x147c56a4a2d945a 0x6ac0d281f095ab 0x14d62c8853495b3)))) (q (q (q (w 0x127256dc88f0a29 0xf3411e4a7f94fe 0x10142b3851295bb 0x2b86127858e95bf) (w 0x2b8e2248389023d 0x9da572c3d114b9 0xaac0054ae7831e 0xe0c4554ae9854a)) (q (w 0xa5c148800e95d7 0x2226444871895db 0x2bbe26984d5034d 0x1b222c6c5250b19) (w 0x94c2c74af188a2 0x2bd6051843695e7 0x19c257bc2ab0649 0x102c2234af9896e))) (q (q (w 0x10144a580da95f7 0x2bfe243846895fb 0xcd2580c4db0ce1 0x25ea581c3b70776) (w 0x15b42b78b0586be 0xf7c198897c960f 0x10e229ccb070a72 0x19c24bec3790216)) (q (w 0x432584c1bd09a6 0x234c2224b0b80a6 0x2c3e26a866e961b 0x2b82588c52f1619) (w 0x2b86298856f0a62 0x2c4e2b189bf1089 0x162a58ac4c71089 0x15142334b178a62))))))))) (q (q (q (q (q (q (q (q (w 0x2c66176858e88cf 0x15a40d9835f093d 0x2c6e14d826e893f 0x2c7626b84e10935) (w 0x189258fc45501f1 0xc82590c6e7081a 0xa6c2b945f38be6 0x2c9614b83249647)) (q (w 0x2a411e4b27841e 0x2cae126850f1653 0x1114586835b12f5 0xd6c26c849a965b) (w 0xcc419983be965f 0x2cce126826e9663 0x2cd62028b2b04e1 0x176259bc29b12ee))) (q (q (w 0x63c0528b2b1152 0x43259cc27504e2 0x2ce404f80dd000e 0x103433b829b12ee) (w 0x2ce630d840b0cda 0x2cee0c4820f03e1 0x13422284e3165e 0x36406b85d900a2)) (q (w 0xa6c4bb8b23166a 0x163c41e8504966b 0x298c1268675103a 0x82c1378ac9044e) (w 0x7c40d3831b0632 0x2cec271866f09be 0xcdc3ab8aac8a0b 0x136433984870f1e)))) (q (q (q (w 0x14140bd878f89be 0x14402684e30cde 0x29c2024aad8cee 0x2cd4556810d01ae) (w 0x168420581511672 0x2bec56783010b4a 0x35c2ec4aad8f8e 0x29c259ac4051296)) (q (w 0xf3c2ec818f01b2 0x19ba538cb35079a 0x1e3e0bd81910f1e 0x136440e8aff0ce5) (w 0x5ec0c8866f09be 0x82c0f84aff879a 0xe0c2678055009e 0x136426f887f0872))) (q (q (w 0x168426f881d144e 0xf0418086750b4a 0x2cd6271866e944f 0xf341e28aff144e) (w 0xc0453886770b4a 0x1540278504944f 0x29c4513878f0876 0x102c33b840d0cda)) (q (w 0x2bec56785a50b42 0xc0430d8aad0f8e 0xe6427189888877 0x100c1aa8445086a) (w 0x64459643999646 0xe641e28b2b04de 0xe6659189770536 0x9bc051818f01b9))))) (q (q (q (q (w 0xe6421b8b2b04e2 0x255a1ccc9770536 0x10ea1aac40306aa 0x1f1c567840b0732) (w 0x23041794399955a 0x2b1418f443b8632 0x93411e85250876 0x69c28d443b84da)) (q (w 0x82c174831e8a0b 0x149411e80110f1f 0x28411e48c1849a 0x164a513c27504de) (w 0x2032538c333099e 0xd7422543998732 0x2c7c07e80d10072 0x82c1098ac904aa))) (q (q (w 0x5541908325041e 0x1eac1cc840b08aa 0x203417a83010cce 0xb9c1718ac881fb) (w 0xd761c5806084ab 0xe6610e82191591 0x1eae1d883bd154d 0x14fc556c4db0cdd)) (q (w 0x25d6099897495ff 0x265a156c2ad12a9 0x4aa58fc21d0432 0x4aa596c1010266) (w 0x103c20e4b398202 0x22ac2254b3b8892 0x2cfe08085f4967b 0x2d064698b030449)))) (q (q (q (w 0xb7c5a1c1010591 0x2d1e03a86c4968b 0x27c222fc1db08bd 0x16bc47349f18292) (w 0x1a8e00886a291cf 0x2ac216dc57b05b5 0x3645734ab1887e 0x5fe2a1817e95cf)) (q (w 0x26ea17ac2f51315 0x1604521498b887e 0x240e2d089029377 0x2a12521c5b514d1) (w 0x153c42a4a6985f2 0x2a1626f8aca90ab 0x2672565c5ab1215 0xbe40f3499d887e))) (q (q (w 0x279e21f89e69693 0x29425a5c43d07e1 0xbe43ba4a518842 0xbfe17f86b4969b) (w 0x37e06f800901c1 0x2b2a070c3051315 0x15044ce46b58aee 0x26062bc89809317)) (q (w 0x2d324cec5451391 0x14ec28a4acb8b6a 0x63c4e94b4d921a 0x1c004810c969f) (w 0xa44172831e96a3 0x2d56148831e96a7 0x5825abc84512ed 0x2440f4b598bd2)))))) (q (q (q (q (q (w 0xce45a54b5b847a 0x1c7419c87409697 0x2d7e011827496bb 0x25ea5b0c4d91019) (w 0x15b42b8826f0322 0x2c1a2b8c2570492 0x277433c4b638322 0x166c28e852513bb)) (q (w 0x3725b2c3010b42 0x144c0778b6787fa 0x19c411e8b6512ee 0x2d7c05082490ce6) (w 0x223c0f7827504de 0x2b3c14d830109be 0x58a0f7c80d059e 0x2d9c2894b65801e))) (q (q (w 0x7440e3823d000e 0x9bc0f880a10492 0x266c4bb8b6301de 0x10ea5b3c29b064a) (w 0xa6c192826f02a2 0x298429c443b81ae 0x6241368ac90f1e 0x95c18084e30876)) (q (w 0x203426f888f16ce 0x2d8414d832503de 0x19b20f7cacf1336 0x169405b81ef126a) (w 0x138c33780fd0b4e 0xc0440684e50cd6 0x147446089dc83df 0x9d41388b630312)))) (q (q (q (w 0x19cc26f867103de 0xa6c4cd82cf101a 0x2d8418085a10b36 0x2d8c13a41ef959e) (w 0x7be0f787c68877 0x19b42d385a51269 0x2dc180866b01fa 0x924453823c9183)) (q (w 0x2b3c453c26f063e 0x70402a8aed0f8e 0x35c06c85d900a2 0x1f1c56781f11182) (w 0xc04271866f09ca 0x16942cd8a1280ab 0x7bc180867701fa 0x1764026804f114e))) (q (q (w 0x121c3e38acf01ae 0x2d8433981ef0cee 0x8c18084e30cde 0x55c2fe404f80aa) (w 0x372453c3a70383 0x15402780a10046 0x554567827504de 0x16942cd8a130f8e)) (q (w 0x7bc33b848701fa 0x138c3378b610ce6 0x284c192404f8602 0x19dc3378487009e) (w 0x16942cd84e30ce6 0x7bc5b080fd0602 0x121c3aa404f8f8e 0xf3452e40558e82))))) (q (q (q (q (w 0xc7c1248adc9183 0x29742af827904e2 0x63c07e85a50b36 0x19bc0f78677090e) (w 0x2d84339804f0322 0x341808acf0f8e 0x298426f881c926b 0x5ec2d28469089e)) (q (w 0x19bc0f78677090e 0xc045b086730322 0x24d40278acf04da 0x2a45098270926b) (w 0x24d42ec80d714ba 0x63c07e85a50b36 0x19bc0f78677090e 0x19cc567804f0322))) (q (q (w 0x92a49ac30116c2 0x19ac49a866d0672 0x64433781ef02f6 0xc045b08acf009e) (w 0x1292027c80d09ca 0x14520f7c5bb1402 0x1394406493588fa 0x934583824a93bb)) (q (w 0x13a413a827102f6 0x82c564829114d6 0x1f1c180804f041e 0x9ba125cacf101a) (w 0x249c1254a0183da 0xa4411a8a008497 0x83c567820b1592 0xc04027880d0f8e)))) (q (q (q (w 0x2806172858e924f 0x14744938675107a 0x2b2407e8677130a 0x13c3e3820f0416) (w 0x92a493c301101a 0x249c4ad866d0672 0x19ac07e85a70b4a 0x203459a830113ba)) (q (w 0x138c406424b8602 0x5ec46a8468924f 0x20f433a823504de 0x121c2ac851d1402) (w 0x16942cd89270cde 0x82c564829101fa 0x2b3c027880d041e 0x3f618086770f8e))) (q (q (w 0x64459784431645 0x92c2b8832104de 0x2b2414884e901fa 0x13c406820f0416) (w 0x15663e38acf0602 0x1564126844312ed 0x13a407e85710642 0x83c1058ac90522)) (q (w 0x2b3c180804f101a 0x163a07ec24b0f8e 0x442ee424b85e2 0x83c1058ac3001e) (w 0x3c00885ee8ab3 0xa4414d85718016 0x1caa46ac1ab0416 0x1f1a4eec7270a3e))))))) (q (q (q (q (q (q (w 0x13c40680fd10ee 0x354138404f8602 0xc0622184fc81fb 0x2b614480ad0489) (w 0x91626485351461 0x5a2144c1570641 0x1f1e005800f0022 0x3c43bc01102c5)) (q (w 0x184c1d387189463 0x2b7622885089587 0x2bb63a7851f0e95 0x2a6e2d285a11535) (w 0x2cbe1b688450889 0x2cd6367851f0da1 0x2d9e155820f063d 0x2aea5b4c3cd1295))) (q (q (w 0x28842594b6b8a3a 0x2db6229858e9443 0x19925b7c5250b1d 0x945af4b71809e) (w 0xd6c1ac857296bf 0x2dd6422857296e7 0x2dde20b842b01b9 0x9ba5bcc2030bf9)) (q (w 0x15d459141918322 0x2df619c866a96f7 0x161a5bfc155088d 0x2e0625b85ad0a3e) (w 0x2e0e15481550649 0x1f1a5c2c2ab0ad9 0x2e162b68b85054a 0x2e1e14a829f0f8d)))) (q (q (q (w 0x2e26316843f0c35 0x2e2e31584410c35 0x2c00780110c3d 0x16941f7812c971b) (w 0x10e407f82cc87df 0x2c2f84b8f809e 0x5925c8c011001e 0x2d320b2c0110016)) (q (w 0x2d3614d82970f8e 0x44007800b0d19 0x2e5602782ca9727 0x1e0a404c8090119) (w 0x11444dd4b97809e 0x2e6e27785909733 0x2a045c84b9d863e 0x13c26c84d31366))) (q (q (w 0x2a024d9c22f0afe 0xb3c4d94a81809e 0x1a8c3f28ac1158e 0xb9417480110f8e) (w 0x9bc4cb49b3973a 0x4400581631366 0xb94174800f0d46 0x19c3c649b3973a)) (q (w 0x2e86292856c973f 0x129a5d1c75d13f5 0xb2a5d2c581037a 0x15fc4164ba78b02) (w 0x15cc2c48300905b 0x87424a8af70ada 0x234a180cb9d1366 0x13f44d9c58b0a5e))))) (q (q (q (q (w 0x2e742b2858a973b 0x2ea62c88301062a 0x131c4228b110ad5 0xc5c2264b119752) (w 0x2c442b284f70b1e 0xc045d484c7108a 0x15340c188668603 0x1ac38c44f78606)) (q (w 0x15fc2be86e090cf 0x2ea62a6873c9623 0x2eae06580bd0c59 0x2eb6117854904c5) (w 0x2ebe35f81bd0d95 0x47c08d804b00c1 0x199405f86da8097 0x2fc36340618c4a))) (q (q (w 0x4a5d8cbab0c46 0x2c2ee4bb3801e 0xc825dac00f0022 0x445604bb785ca) (w 0x19c0c1878c9583 0x2ee630286df0cca 0x6f430780670ce1 0x2ef603387829777)) (q (w 0x1d5a5dfc3cd086d 0xe5a5e0c35106b2 0x13c5514bc38882 0xce403a83969547) (w 0x2f1e0808974978b 0xc325e4c04f0591 0x4ec5654bcb8402 0xb3c5e54bcd851e)))) (q (q (q (w 0xbe19b802e9797 0x9f45e7c13b061d 0x24c116826697a3 0x12444af4bd3809e) (w 0x2f5e03a878c97ab 0x2dc25ecc0670ed9 0x13c2d44bdb85f6 0x2f7e2c7872a97bb)) (q (w 0x2f862a4854f0e4d 0x1bd25f1c1011791 0x1ce23acc8930eb2 0x7a43c186cb0306) (w 0x16d42d9874c97cb 0x2fa625b89ba97cf 0x27aa5f5c2130645 0x10ba4f5c4b309be))) (q (q (w 0x85c1914bed87be 0x2fc619c839497df 0x4a21cec1770739 0x7ba5f9c04f1762) (w 0x14f429f859d051a 0x2fd6033812a83df 0x204a5fbc0670cd9 0x792409c7271042)) (q (w 0x5c0c34bf98372 0xbfa00bc1e503ce 0x9ec2e04bfb84f2 0x6243484bfd8502) (w 0x16ec2e4801697ff 0x300647386da8b93 0x144a601c2791595 0x13c4234c058152)))))) (q (q (q (q (q (w 0x301e215856e908f 0x13c5e8cbd10c59 0x4043264c098d8e 0x30362bd8bdc9817) (w 0x4941644c0f8b5e 0xdd43de412590ea 0x304e1d9844a9823 0x304a60ac4e50f79)) (q (w 0x247c2234a299452 0x290a60cc9b1182f 0x16bc1874c1b827a 0x182c60c864c983b) (w 0x8bc0278124983f 0x4dc60f412597ba 0x4ec3168131027a 0x30861738690983f))) (q (q (w 0xc9417382a90d21 0x209c3634c238646 0x5443cc4827809e 0x3fc080864d184b) (w 0x1c842bd8826984f 0x1364392482789c6 0x209e41385ad1853 0x5260a489f11845)) (q (w 0x12a413c8270db5 0x12e51988d704a2 0x3082128cc15104d 0x54419188c915ee) (w 0x308e5a1864c904f 0x27c4107820b0d21 0x5ec0f841498292 0x30861718c209857)))) (q (q (q (w 0x1932616c1510641 0x4e409a862d13e2 0x84c105860b0d22 0xa942b74c2f841e) (w 0xb7c5e44c318a52 0x30d65e886c69867 0x247a61bc0ff0f31 0x13c5a24c398752)) (q (w 0x1a4261dc57b168b 0x221a61ec2ed05de 0x19843904887809e 0x130c60b4661890e) (w 0x22c261fc5810e46 0x1474394877f0f9a 0x138c56d87e50e42 0x136439285b5111e))) (q (q (w 0x310637782510e56 0x16a2614c5b51851 0x13c094804f057e 0x31161c3891e9887) (w 0xc4a623c4c3034d 0x10742224c498b6a 0x13c6218c349897 0x2f845ee4c359762)) (q (w 0x1eca621c7270afe 0x313e3de8c4d8296 0x313c6148c430d8d 0x2f72614c6db0dde) (w 0x10942b94c438afe 0x313e15784c7092a 0x1a42628cc411851 0x19b2627cc4f0992))))) (q (q (q (q (w 0x8bc2bf804f1686 0x1bbc16a86c70e4e 0x193416a8b4298a7 0x19b4377804f18a2) (w 0x3104393822f0afe 0x1b6a5a1c6db0d8e 0x311a628c6ef108e 0x2e8421285130922)) (q (w 0x8e415788fd0152 0x23b42c782ed187a 0x1cac6148c510a4a 0x1bba623c2511686) (w 0x77c45d4847908e 0x1494476858f1177 0x311c3268c53108e 0x1b6c1288b430e56))) (q (q (w 0x23b44a1844c908f 0x1cac614814b0a4a 0x10ac2da872504a2 0x1bbc42385b30e52) (w 0x13c42385951846 0x2d0c113866d0db6 0x164c0a3835c908f 0x5dc126811b023a)) (q (w 0x8ec00680a50136 0x7841ae423f847e 0x46c08e814703c3 0x296c00680a50136) (w 0x163c2c8850d1656 0xb3c16a864d047e 0x1cac36d8b43108e 0x1c9a11fc6ef04a2)))) (q (q (q (w 0x1b6c113822f1882 0x165c131435d8d8e 0x2ec413e804f1812 0x164e31686c70cda) (w 0x21d2423cbc70c99 0x7825a1c72717c2 0x26c08d811d029e 0x2cac52d800d014a)) (q (w 0x31042c785910a1a 0xb5432682cf0e56 0xd7411f86ef0b26 0x9f45a186db04a2) (w 0x13c11f862d1762 0x19b437786c70db6 0x26e377866d183e 0x27fa0f0c52515b5))) (q (q (w 0xf8408f423f93be 0x164e027882c86bb 0x111c22484231605 0x277e2c08722905b) (w 0x22ee0f088bb11d9 0x12a56dc22f1791 0x2fca025c14902a2 0xb94129832102aa)) (q (w 0x18b20a4c2e50b1e 0x9e4141832102aa 0x27ec60884ce9687 0x16442968533147e) (w 0x4040a487bd0b1e 0x84c10a804b0c9a 0x1a44172866d185e 0x2552025c20b041e)))))))) (q (q (q (q (q (q (q (w 0x12c36d41498546 0x12e04d82510e56 0x25d24aacaf3063d 0x2f1e0808af3809e) (w 0x18b4175864d0db6 0xb9417486911706 0x26c02582510e56 0x30263368c150d8e)) (q (w 0x5543168af30d8d 0xc8c0a8864d0202 0x19b404d804b1812 0x1c9a025cc150db6) (w 0xb943b44af38afe 0x83c10586910ed3 0x8e44478c049813 0x164c393852503c2))) (q (q (w 0xb3c02586c70db6 0x26c128872b05ca 0x19b4413864d0202 0x944395804b1812) (w 0x2fca0f0c09b0db6 0xc8c1568131182a 0x1934336810103c2 0x1cac0258c09104e)) (q (w 0x12e04d86db04a2 0x163204dc2e90d21 0x15fc3918727098a 0x80447341e18b02) (w 0x209e26a872484a3 0x30161288bf38e42 0x13c3e68c1f061d 0x19b437782d70b5e)))) (q (q (q (w 0x308e0a9844a9813 0x10ac392860b077a 0x239c61a820103fe 0x15346024c298b5e) (w 0x1bbc60f86c71852 0x1ac43958c090cda 0x239a602c04b0db6 0x135c3924c09983e)) (q (w 0x30143de8c090402 0x12c35886db0cda 0x3072602c6ef0e56 0x2f4c5e44c0985ae) (w 0x5e44dd4bd3845a 0x6d60da84fc983b 0x99250dc04f1435 0x2ec44c84c299762))) (q (q (w 0x30be0be82609323 0x8bc61ac04f058d 0xa061408c2e9883 0x30be0f5825d025d) (w 0x1534623c4db0e41 0x309c2bd8b9498a3 0x1cac36d8c050cda 0x16ac3bf8c0c98ab)) (q (w 0x315e36d872b0e52 0x80c03387830e45 0x1074392860b1292 0x112422383b10766) (w 0x19340a88c570f7a 0x1b6c0278c5505be 0x3014395804b0d62 0x16ac6064c558cda))))) (q (q (q (q (w 0x316626e87bc98af 0x31540de872318ae 0x1cac35887290efe 0x2fca62ac6db0096) (w 0x1a425f9c1eb0306 0x30bc3634c578432 0x316e4d88844985f 0x1c3c3058c139826)) (q (w 0x544617807500ce 0xb3416582df0c9a 0x19b4613857b009e 0x31760ab8a92985f) (w 0x2fce0f3820317e5 0x2fca62fc1511525 0x1ef462e860b00ce 0x19b4363804f185e))) (q (q (w 0x6040be88ce97e7 0x1c92617c1b90376 0x16a42d68c6189a6 0x6f4391857b009e) (w 0x1cac6028c5517e6 0x318e02586b10db6 0x318a628cc510d8d 0x6f43918c5118b2)) (q (w 0x1cac3588c5517e6 0x2fce36d804b180a 0xc82602c4d50e41 0x2d640bf4c51854a) (w 0x5fe11688cf0b7e 0x1f9439182271501 0x8046304b59953e 0x209e100882698ab)))) (q (q (q (w 0x115c39181bd03ca 0x2d663908b59009e 0x129a631c457153d 0x19b2442c045110a) (w 0x4043364c658246 0x9e418f82eb0c9a 0x7ac0f98c6504ca 0x13c1658c6783ca)) (q (w 0x121c6304c698306 0x6e00d846b18c3 0x17a40b08c6108d1 0x5fc00d826517fa) (w 0x1c8c63481bb0372 0x13c347871f0dfe 0x319c5d341618306 0x16da0bfc04f037a))) (q (q (w 0x6ec0dc827b0036 0xb1c140826104ce 0x13c347871f0dfe 0x8bc0b0401b8306) (w 0x5fc391801b02c3 0x26a00dc18317a6 0x12e44dd409b85ca 0x179c26a81790e4a)) (q (w 0x40c0bcc5bd119e 0x1a3c38f86ff0c9a 0x40e11684ff0e42 0x40c175888502f1) (w 0x30bc26d82cb0e46 0x1a3c38f86ff045a 0x60439084ff009e 0x2f7436d410382fa)))))) (q (q (q (q (q (w 0x5fe00a88ce82f3 0x16f2130c4911709 0x1a42036c07100da 0xa94155809b03c2) (w 0x13c0e68bf880e3 0x7860548238839b 0x5fa13dc52b0b1d 0x6f45d381eb007e)) (q (w 0x7d439284d30e46 0xbdc132820103f2 0x1a3c38f86ff061a 0x7d60c185b3009e) (w 0x5fa140cc5503c9 0x7ac132804103f2 0x10602784a703ca 0x1c94305814f13fd))) (q (q (w 0x1c8a0bfc20103fe 0x164425a82810082 0x1a3c38f86ff056e 0xb4c1678183009e) (w 0xef422441f583ea 0x60c0fa82f683f3 0x13c413830c83eb 0x1f340fa87210b66)) (q (w 0x2fcc394877f0dde 0x1b6c363804b0d62 0xb1e027830c8503 0x1dfc3e681f5188d) (w 0x1bbc02586b10e52 0x11ae5f986db0d8e 0x1a3c38f86ff0081 0x16ec2e38c1c8083)))) (q (q (q (w 0x11ac391804102fa 0x8bc15b8591096a 0x1f340fa868f0e3e 0x12c35887290efe) (w 0xb4416982cf0d8e 0x2fcc37786db0502 0x7d462387228083 0x11ae1de89ae83eb)) (q (w 0x164425a8a89171d 0x16de5d8866c8973 0x1040fa81bd0971 0x1bbc3e68281059e) (w 0x12c35886c70db6 0x1063bf872917e6 0x13c1658c6504c9 0x311a0fac04f03d6))) (q (q (w 0x6c62342818306 0x12e639186c70037 0x1c9a0fac1bd03e9 0x40e0c1822f0206) (w 0x7d22f3c15713c5 0x40e36384b90206 0x5aa0fac1831809 0x7940fe866d00da)) (q (w 0x1c7c37f81cd03d6 0x2ec20e6c04f0d1e 0x7f633687bd1282 0x157420e840b0889) (w 0x1ef42c7851d0a56 0x40c167872717ba 0x30a225cc6c7045e 0x315a2f4c6c7009e))))) (q (q (q (q (w 0xc840a483230552 0x17a4336482782aa 0x7d416788270efe 0x40c25c85b10e4a) (w 0x40e363877f0e52 0x9e40278a7d0649 0x7d6141862d02aa 0x1c8c26d81610e41)) (q (w 0x58612d81f5037a 0xadc41381cd0e49 0x96c3168161059e 0x8a411681030506) (w 0x12c35886c70db6 0x1043bf872917e6 0x6f400d87228207 0x2f7200dc6c7186a))) (q (q (w 0x1b1c027826303fa 0x1354430872082c3 0x13c0b085b10e4a 0x6c1678b430d8e) (w 0x12c35886c70db6 0x1043bf872917e6 0x17dc316401b8206 0x6f426987228083)) (q (w 0x2392081c04f059a 0x5862248447188a 0x5820e6c7bd17b9 0xe0c42241f582aa) (w 0x30f4476894711fa 0x1614080864d17be 0x11a45ac41fd8a4a 0x1494215856b090a)))) (q (q (q (w 0x19b4363804f17a2 0x96e1678b6e8453 0x1bfc1148c2f0595 0x1b1c027868f0e3e) (w 0x113c12d866d03fa 0x2d62114c2270fca 0x1b1c114854d04be 0x313c2c5422984b6)) (q (w 0x97e2928c07054e 0x18b45d8813b0251 0x16642da872504be 0x19b40fe804f0452) (w 0x13c0fe825b0592 0x7320fec66d0dde 0x16a2114c14b0f66 0x8a43168bb114ae))) (q (q (w 0x13c09282d50c9a 0x496363822f0cda 0x404326814b0f31 0x8bc4c8422981fe) (w 0x8a4081425f8d8e 0x4942da872504be 0x40e363822f0cda 0x1ecc0a58c530c99)) (q (w 0x4963638be1039a 0x8a4092830b0b25 0x2f84081827d0c5a 0x1b6c33681fd0e4e) (w 0x2fcc02586b10d8e 0x163a081c6ef0036 0x49629282ab0136 0x7f628983d30471))))))) (q (q (q (q (q (q (w 0x26c24881a70fca 0x162c5b784c305ca 0x4943ee8ba1108a 0x40c00d8bf30a4a) (w 0x309c56d86c6824b 0x4e409342298cda 0x182a12fc04f00ce 0x2ec40e6825f0bce)) (q (w 0x8a416782ad0c5a 0x1b1a0e6c66d184e 0x8a63368c270b26 0x9e4190804f127d) (w 0xb3c1568bb110ea 0x309c0e685990452 0x736363804f0cda 0x8a626d84590905))) (q (q (w 0x73212fc2cf0b25 0x40c092872717c2 0x1ac436386db0036 0x1654163401b8096) (w 0x40e2c0872318aa 0x12c35882810d8d 0x1b6c00d85810e46 0x40c15c82f6824b)) (q (w 0x1b1c39487cd024a 0x1ac436d801b0dde 0x12ac476404b8096 0x1c8c0258103953e) (w 0x2fcc2bf87270b02 0x18b2025c6db0036 0x13c0aa8151108e 0x157c28e8660824b)))) (q (q (q (w 0x102c0e6c7270aba 0x1b1c1138125088e 0x1c942cf859d0b2a 0x1604391857f09a6) (w 0x1b6c02587290036 0x1060aa8040824b 0x2942c782e50471 0x16542ae81cd0a3a)) (q (w 0x12c26987250b3a 0x6c2c087230afe 0x111c2058bf30db6 0x1b1c09280410f32) (w 0x27aa020c04b0e52 0x1d743e082e90a16 0x11244ca858b0b22 0x55461f8799088e))) (q (q (w 0x15fc39385810e46 0xa0c020866c824b 0x49431686c70e52 0x1b6c5f9801b0096) (w 0x49626188448083 0x10403888ed0fba 0x15fc39187270096 0x1b6c5f9801b0b02)) (q (w 0xa5414f86908037 0x12e11a895c8083 0x264a038c2510d61 0x93429c41cd809e) (w 0x1e9c36d4263960e 0xa9e5ff8a268503 0x1e8a15bc53d0e4d 0x16045ee40cf819e))))) (q (q (q (q (w 0x2e841af892c8573 0x264c39342c78fba 0x126c1af856e8597 0x270a166c26b0a62) (w 0x8d44f042f78a62 0x12f2234c4570617 0x13c16544b98bd6 0x15ca165c72116de)) (q (w 0x10b6150848f085a 0x12f63c180750cd9 0x17a6124824f04dd 0x11122f5cc010ddd) (w 0x17ac3954661923e 0x182c0bf8bbc8bd7 0x1e6421b814f0792 0x2e9c07f81010c9a))) (q (q (w 0xefa0bfc1bd009e 0x238c60c84bf0986 0x52c2c887b30892 0xb54147864d0c5a) (w 0x13c3d38313059e 0x28aa3e6cc550b66 0xb543264827846e 0x211402087ec908f)) (q (w 0x289a430c4c70992 0x10415348758312 0x5ec51340418036 0x52c42342a783d2) (w 0xa3c31683110f66 0x1dd6100804f0eea 0x28fc29788451895 0x138c53b86b0908f)))) (q (q (q (w 0x221636d82d70b5e 0x15ec02784d5149d 0x293a496c6db0b5e 0x13c4968725110a) (w 0x1bbc36d85af0af6 0x24b626b87bc910b 0x1c63de84e500e1 0x24b439286db0dde)) (q (w 0x111a442c72b110a 0x5fc409493f908a 0x5fe16b85af009e 0x4b40bd80b704e9) (w 0x1c8c0bf866c9027 0x135426986b10e42 0x1b6c377872b09b2 0x11241db893e82ff))) (q (q (w 0x2542eb82329323 0x40449185bb0592 0x53c316864d05ea 0x13c347871f02a6) (w 0x16bc2bd801b04b2 0x151437786db05ae 0x81c39586db181e 0x1ac42718721040a)) (q (w 0x182c44289910402 0x1c9437785eb0412 0x1ac20bfc66d02fe 0x1c92102c201182a) (w 0x1cac0bf892d00e2 0x1ca2038c6ef0db6 0x221c165417f8f9a 0x293a103c7250b6a)))))) (q (q (q (q (q (w 0xb2e39182c98b02 0x16cc02784e309be 0x134c16545d78e52 0x16cc36d804f09aa) (w 0x5fc35842cb8e52 0x16cc5ee417f8bae 0xc4a2f5c6db0b02 0x164425a85eb03de)) (q (w 0x29dc16782d305a2 0x1c940bf8723037a 0x1c7c2eb86b10596 0x1c436d804f0d1e) (w 0x5fe37787290b66 0xb220f7c1531059 0x3154392872309aa 0x5fc2eb86b10402))) (q (q (w 0x1b6c02787290b66 0x159c17f417f8dde 0x6f4167852f161a 0x1c8c2c8858b0b02) (w 0x136426988610d62 0xa02164c01b0db6 0x133402042818b6a 0x164429785311422)) (q (w 0xa04167825b0b1e 0x1c9437784e509be 0x106038817f0592 0x14bc165c4ad13f5) (w 0x96c168c58f0b22 0x1c943778281059e 0xa06038817f0592 0x81c27084bd0e1d)))) (q (q (q (w 0x10435882810e46 0x1bbc36d804f0592 0x1112020c17f00e2 0x2e742c584f10ac6) (w 0x22ec5b7420790c2 0x1c8c2c081791042 0x138c26f814f0e42 0x80430586b11322)) (q (w 0x81c39285b50412 0x1b6c0bf804103e6 0x10603886ef0036 0x1dd20bcc06b1691) (w 0x1c9460a86b10b32 0x1b6c3778041125a 0x163a0bfc0410f7a 0xb3c12d8207908e))) (q (q (w 0x5fc39487bd0f4e 0x166403886ef0db6 0x81439240718082 0x1bbc0208071125a) (w 0x1bbc60f866c8083 0x1a42020c04100e3 0xa4414b8c2117de 0x30820bfc01b0082)) (q (w 0x5fc19083250436 0x8544ae417f8082 0x2fba102c29b091a 0xa4414b86910136) (w 0x26a12dc01b0082 0x96c19083250436 0x9fc187409b8082 0xa0613f864484b7))))) (q (q (q (q (w 0xb262a085470ea1 0x2ac225ec06901c1 0xcac1fc45d78782 0x7fc3cf45eb864e) (w 0x15e42bb87448d1f 0x1c7e19c87648d63 0x4b23bac54f1225 0x152c36447cd80ce)) (q (w 0x9f447c482d8a9e 0x21865a38662908f 0x205e42588170c45 0x212e42588970c4d) (w 0xf9c5d880c10c35 0x189c17c8620910b 0x5960078164910f 0x19d20bcc1ff02f1))) (q (q (w 0x9ba44bc6711392 0x1ac30348bb82c6 0x293413a49138dda 0x264e03a8b389323) (w 0x264609680b71321 0x2eca4cac18d144d 0x1a8a4e4c00b0022 0x15ec37149e1849a)) (q (w 0x14bc2b74a2b8e9e 0x29de2bf8718949f 0x1d1a45dc1671175 0x14f438c485190a2) (w 0xa4c11a80fc94fb 0x2b6e0de82fe9513 0x1ca23bcc7791791 0x2ab215bc2c9056e)))) (q (q (q (w 0x153c38f42c98a9a 0x1c5425b87168e3f 0xa061408658955b 0x20b4390854d0d8d) (w 0x2c00885ec905b 0xbb45634b39801e 0x151c39e42ed85de 0x19ba410c8210e42)) (q (w 0x17925a1c6770a7e 0x2d1e007800b0022 0x15b238fc4510e3d 0x16542844b498a52) (w 0x7cc5eb4b598b2e 0x2e3e2bf86d4970b 0x198a0e7c1cf02c9 0x1b225cec6750a92))) (q (q (w 0x1b3a5d9c5490a8a 0x2e425d4cbb31752 0x1d125decac70b02 0x2f4658886e50b02) (w 0x9125e9caa703d1 0x1d438a424585d2 0x15f62be874897bf 0x2fce36c85810e29)) (q (w 0x1b7c37188b10dcd 0xba417287c697f3 0x2ffe07f812e97fb 0x300617482e51779) (w 0x301637385810e8d 0x303e33885810cc9 0x1b825bccb790ce5 0x4044904c158af6)))))))))) (q (q (q (q (w 0x16042bc86e8983b 0x1b643c18714983f 0x1afc2c086ca9843 0x1b8c0de8742984f) (w 0x18143c1860e9853 0x30fe60e8614987b 0x31160ba81770449 0x311e36c80750cc9)) (q (w 0x182253cca790dc5 0x19d2627c7170406 0x2adc4904c538afe 0x1d4a62ac6110ce6) (w 0x1b9262bc57f0af6 0x15de62b86e90aee 0x2de2630c5410e35 0x17ea632c1e9025a))) (q (q (w 0x2adc10186050202 0x302e60586da98cf 0x7a2634c37902d9 0x11445ac4c6b96f2) (w 0x86c148857096b3 0x31b61918321042e 0x4a2637c6410fa9 0x302c4b74c71956a)) (q (w 0x1d44f34c738e1e 0x31de5de85a898eb 0x181219dc2950675 0x1f3263cc12d00ce) (w 0x2ad448347cd817e 0x18463c4ab58c56 0x85c1108b4698f7 0x241c03385f898fb)))) (q (q (w 0x2fd43364c7f8256 0x15043484c818c16 0x1ea614b87a89907 0x1d32630cc610e1d) (w 0x289a642c7250a82 0x85c18e4c878bd2 0x307c60a431d829a 0x322603389e6982b)) (q (w 0x19ca645c4e10ef5 0xbac2444c8d9546 0x323e35187e48913 0x2dbc51682e517fa) (w 0xc918a4a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,727939572995843260595935985704),(13,14362787926),(14,515043509127709532471063355532),(15,109962371203209),(23,6124994650490130194503),(29,1040449725315375251),(32,14362869846),(37,73450729872625577655386280),(39,516155),(42,9298276032309361516649),(48,117657945194519),(54,122406174417886809864421391),(56,117660629778465),(64,15620234283016632912183898308027228174),(70,95663820357678),(77,1139528364207513686),(86,36574285958212751206883353),(90,116560246309013),(103,64684283546847403920375894),(111,117659959230615),(112,391843406298734606),(115,16308740243),(126,968375087236792473),(129,1139547611231772854),(146,1139547610829119705),(164,106115490029721),(176,1139547061408235673),(177,91819019944070),(178,98967590625448),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,92918531571846),(183,95117554827398),(184,99515601338502),(188,355820107844632593),(191,963858291724787798),(194,10846928735012546469894),(195,10847144912192706764806),(200,1040432681274720431),(202,574474002033400409435051335854),(203,69520355895311878990446726),(204,12885680192),(211,15705358563),(218,596758433233548811791408177292),(223,10994736881380184383498),(224,106113676853264),(226,95669055742090),(227,128654404575370),(230,576523981135003707),(231,98967926169768),(240,116010692018355),(247,1253521),(250,1139547061408506009),(252,16174547089),(254,9003105606936741445811),(258,616566985941803192001534238888),(259,9335174030659518324924),(276,1089998668676251814),(280,11289668611578937106450),(281,11289920813158069854226),(284,100067639189650),(285,133053122248883),(286,133052988022930),(287,16712081568),(290,76473708765689469166059693),(293,9335151485171308789916),(296,4612194960923368480800),(298,869298643206905886),(301,38690090632502035968614432),(303,851243555451494426),(304,75264635322574957832405161),(305,623997044361407791257462661287),(309,1139547610493149365),(317,139104530112700),(320,9150404801458388541468),(324,106115490054289),(339,599218596354145338991917260814),(342,136902151209113),(347,136355683942519),(348,576525630670880827),(355,76473745663680668939780273),(356,129200602669086),(357,1090001417723887828),(358,626472924366146514227314466984),(360,9335174030660927668412),(365,562982392705753130),(374,1139514620849135674),(378,4722659249284574347289),(379,139104932503731),(382,118761484574880),(383,455617247314543112849207975978),(384,139104932995265),(389,1139544311555612853),(398,7121289990348513452177),(413,1139547609419407541),(426,8597218685024632193230),(427,109412682498185),(430,8006846298075407032460),(437,1486246156249423882),(439,316950433453563861359129321528),(460,1085473625149415454),(462,1116998273120706712),(463,972895731106586831),(469,116562259992721),(471,3800308532600855978026),(481,1522279351851835410),(501,35063091947850996377903154),(503,35969011513273277734969358),(520,136903762043084),(521,119311441690777),(526,14228791503),(530,136903761952921),(534,1121523314298642585),(541,75264635363083714307678358),(553,136355885244595),(554,12416393279),(556,16242262243),(557,16242229475),(558,101717040849042),(559,130307833077937),(563,517971138665267270),(564,9335147005214604058805),(565,16174522513),(580,1139516820946133137),(585,1135041812513890484),(591,131957033476281),(604,2515296122368525333366585419956258),(606,3210089283434741751825),(608,133604085973038),(616,1135039063399211180),(635,4243215040154167599151),(636,391843406298734618),(642,1094503367748239538),(643,7785075503138941591602),(657,563016481123033141),(666,9150688575525389566132),(668,623997044361407791257462669479),(680,123314861355260900778098742),(684,8486371567602402451558),(696,1116991675178483832),(698,76171514204269013099806900),(699,16913416315),(702,1135035757280321651),(705,14610379820359375208506),(710,1139547611231781052),(713,517946946456313882),(731,963870386016665623),(732,14647012050793696149510),(733,14315123789751604543522),(734,14942159955973048975366),(735,15089733908562725388294),(736,15089887040847405711394),(738,14499591230488700059682),(739,3187043),(740,138851822311333313209921278889463568990242),(741,13892796555),(742,3219763),(745,3350823),(747,950307905725718559),(748,80273610948638),(750,1035908187906162790),(752,12507189738243388162054),(753,1089951383434608754),(754,1080944184179867760),(755,13893116049),(756,103916131229862),(757,531476438915244054),(758,702641815480746012),(759,1116972981198831736),(760,1053922586415644778),(761,7121271975400516739232),(762,4612167936026263920666),(763,544965794837291033),(767,139104395927761),(768,1121523863249158325),(783,684627416971264024),(800,391845605254864921),(801,1040449725516931207),(815,396364600662482975),(816,13960315033),(829,8929282596899229655242),(831,819735405792378934),(833,80273610948666),(835,36573806500493921026777110),(838,927821796849270862),(839,38688024574639534145527825),(840,963869287847886934),(842,950316152130297935),(843,101716839293074),(845,14497210571),(847,36876591452328371157786706),(849,98968060395688),(850,1135006073687965820),(855,116009685147786),(856,133056611459195),(857,972895730904776839),(858,563016481593081918),(911,34760565381070958293868591),(939,133605160050886),(940,8855301942176215605295),(941,64878166204483),(942,119311240405195),(943,544997684231815238),(944,2287612463763440263185),(945,38688024583651682209234961),(946,4353895526037841174575),(947,38689795484596856347164689),(948,139104932602037),(949,38690090632502035163119641),(950,3468280637427441385486),(951,4722915988551550877758),(952,55617340012309531570528354),(953,15772303567),(954,391843957598208031),(955,8855139778499468304443),(956,55617339760076063580045335),(957,136354878636151),(958,1121529914053157077),(959,136353804632183),(960,136354878374007),(961,3947882487389555646478),(962,3947882481342174445582),(963,783685162256023566),(964,1135043461982617785),(965,118211527385238),(966,216198623187427342),(967,1139516820946280621),(968,38690090871220856651710520),(969,4612231016111619637304),(970,28412044404924499361996814),(971,1080959577744744497),(972,1310874),(973,1121523864993988761),(974,1139547611231568050),(975,4722659249833994616863),(976,851266649557827642),(977,963850593868234838),(978,55314591967526261657600136),(979,4722659249834732945440),(980,1085473625350676640),(981,132505177284623),(982,1134987379708313724),(983,864771402066083904),(984,9298028309044847181980),(985,13892845721),(986,139101174341792),(987,13893214362),(988,118761685926095),(989,138552827412575),(990,14362984543),(991,3948031106177258872846),(992,119311240413344),(993,1135043459901522039),(994,76473708765673527321362612),(995,124806650757288),(996,869298093920985248),(997,1139516820342284448),(998,232759023809836061782322651153),(999,1040432131183337622),(1000,8523265060698026549423),(1001,9298028306845622304814),(1002,136353804116026),(1003,136353804115998),(1004,119309226680439),(1005,136347428249630),(1006,1139547611231617208),(1007,118761685434515),(1008,824241204979908742),(1009,1117025761380720704),(1010,1139547611231699122),(1011,138547123134494),(1012,136352327803005),(1013,136352327802910),(1014,1139547611097399480),(1015,1117010363989803073),(1016,1135022013384884302),(1017,136352327802993),(1018,136902151168153),(1019,1085473625686253728),(1020,1139543209829310624),(1021,1135039057694302232),(1022,136904768676024),(1023,113261375381550),(1024,118210788794518),(1025,117659421892654),(1026,14094557323),(1027,1035943925054292115),(1028,11677712430),(1029,516143),(1030,1425471),(1031,16912441374),(1032,1134992872366907451),(1033,455617246281534440924537675790),(1034,14094573773),(1035,1116992773347090489),(1036,136353267253343),(1037,136353804124255),(1038,1089999759597133854),(1039,1035923583082487942),(1040,133056343752823),(1041,126454307012635),(1042,38690238458686994794610744),(1043,133605830877331),(1044,1116994424628682904),(1045,3505174138770073845777),(1046,126458199982199),(1047,9187577558973267247304),(1048,1135011022362738844),(1049,797171222059499534),(1050,58337607492787600865181710),(1051,4464621029226829250616),(1052,3947882487389488463886),(1053,3948031106177191690254),(1054,1135043453391888414),(1055,797171222059466766),(1056,38690238206454624839532573),(1057,9039481125597648617532),(1058,16711885004),(1059,4538191809097368862745),(1060,6530723898583773806624),(1061,1116998270905163831),(1062,623994624701735413707848360092),(1063,9298244486775031799964),(1064,1117021362126258219),(1065,35667111987164711735386134),(1066,4722911482202070376473),(1067,118211594543307),(1068,34760565345026766501437466),(1069,3800308532600788828174),(1070,3800308532600855977998),(1071,34155954712645874974072846),(1072,927841582420713487),(1073,9039454100151123853362),(1074,38688024583653332080656413),(1075,8929151935873978343439),(1076,100063947743286),(1077,864757652734271518),(1078,4169243409676597600270),(1079,1117027414004408500),(1080,4353683833214512390169),(1081,4464643520833666670617),(1082,8929052894624254124201),(1083,6641602578041531351174),(1084,5571448169104933314598),(1085,16980082805),(1086,16980476085),(1087,1139547061408858324),(1088,1103514963975757970),(1089,58336906516558436010918024),(1090,819738700904062999),(1091,864786796167815192),(1092,9298248997517256466510),(1093,16175005903),(1094,65591900464948588764602508),(1095,1859759),(1096,38690090871215907775381529),(1097,1080943079768596527),(1098,3947882487389555646502),(1099,73148645739437190938083358),(1100,134704738697416),(1101,119311441715403),(1102,968389382498779286),(1103,7084252354570109820987),(1104,1121515066820534441),(1105,864749956622573611),(1106,118211393167510),(1107,7121168354119737008158),(1108,14094131339),(1109,14564384972),(1110,968390482010407111),(1111,118211594518678),(1112,38690090871222506590363704),(1113,936862535503896711),(1114,864795044385005724),(1115,623997044361407791259610415304),(1116,968389382498336903),(1117,828762946549137542),(1118,972895731240755350),(1119,12013748371),(1120,8966153565948462940294),(1121,8486326530506415587462),(1122,9039481123398356762680),(1123,601702334265841999153923293240),(1124,106115020226720),(1125,8855306449626147848336),(1126,100616656593031),(1127,16616688732438838669006218255830958086),(1128,74960522106096258303393944),(1129,16174973137),(1130,7121276479000144109688),(1131,1117010369090683032),(1132,76473413581742299393097900),(1133,14228742304),(1134,6825840304956765888600),(1135,869298094457823392),(1136,106115221528736),(1137,1646752),(1138,1139547061408858329),(1139,562985691509030944),(1140,136905506873549),(1141,69519654639778162639831086),(1142,139104933011692),(1143,977398780709625990),(1144,133605160050838),(1145,15772262554),(1146,16309199002),(1147,4722659249284238778385),(1148,553978492321464352),(1149,1121530462063894697),(1150,136905573990569),(1151,118211594494102),(1152,6715398548333900587023),(1153,553960348433203222),(1154,98416760938634),(1155,3210012709596625584153),(1156,13758898321),(1157,4722915988552356184126),(1158,133605831123122),(1159,136903627784342),(1160,128656954998988),(1161,7600923328665922953231),(1162,4464404833902378024992),(1163,1080982672120594589),(1164,4501537040869876047934),(1165,9039481123398356893784),(1166,563012083009732682),(1167,14564294809),(1168,2914864804417272758289),(1169,3468253615829677219862),(1170,5756068777307792465944),(1171,1892415),(1172,28412671625748202878320657),(1173,28412671639259001760432145),(1174,16174989407),(1175,136903761993935),(1176,783696712094892126),(1177,1035925232752582790),(1178,1099011915244781735),(1179,1139544311555858642),(1180,4353697344013394558998),(1181,4722929497700561305659),(1182,12215238719),(1183,16711778464),(1184,13893116057),(1185,9187577559523492823249),(1186,4722911480553876947000),(1187,1654811),(1188,129207180632271),(1189,118761685926023),(1190,3468348217262992515089),(1191,869295345343209638),(1192,15906726098),(1193,1085473625686220960),(1194,1139516821214765232),(1195,8486475169637500305608),(1196,9187577558973267239112),(1197,16711868624),(1198,8486331036855090659496),(1199,1121523865061171369),(1200,15906521293),(1201,614427),(1202,679963),(1203,15906570445),(1204,1121529913046130869),(1205,139104529907893),(1206,16174932128),(1207,28412671625756449282711578),(1208,616566985978800279435137892556),(1209,1040450275608510671),(1210,28412044404923949471973401),(1211,1121530462130938039),(1212,15772303565),(1213,1080992019110232231),(1214,15771869323),(1215,1085473625417711761),(1216,4612217505313006010430),(1217,9298276039463033012434),(1218,544999334170386520),(1219,38689795484596856615723040),(1220,9187514494833246453960),(1221,544983389170819097),(1222,1121530461929537689),(1223,15772442834),(1224,3732416481538330180594455690862606),(1225,232756605958250883965906051101),(1226,8929264564356697718953),(1227,819754099772031030),(1228,139103992914077),(1229,1121502422705299632),(1230,4722884455657577889854),(1231,38690090632502035968426009),(1232,828762948696940713),(1233,28412966760142583349092377),(1234,1139544862251368652),(1235,133605831155925),(1236,869289846577012881),(1237,139102516641946),(1238,282281160218219458583758716934),(1239,13959930001),(1240,13758603409),(1241,1139547611097563345),(1242,118761685827607),(1243,3210026236888182112281),(1244,8597223194669492920498),(1245,486447590205251631),(1246,14094573775),(1247,139104597450957),(1248,4612231017211802476632),(1249,139104596959411),(1250,8486475169637701632200),(1251,604188189753266960628835868742),(1252,810742502202146832),(1253,1121523865061089449),(1254,1090000317004300495),(1255,1654931),(1256,4722897970853902270523),(1257,1089971726278901906),(1258,3210012709046534217745),(1259,132505245696204),(1260,1139544311555875029),(1261,72542670448848202592682128),(1262,9298249001915302977622),(1263,1053959968803962939),(1264,134702188298408),(1265,13892845713),(1266,1139547610761756872),(1267,3210012709596625575950),(1268,1139547061408899277),(1269,8707921672961711767707),(1270,9335174029561348923596),(1271,1720347),(1272,106115020071065),(1273,1094493471136735379),(1274,103915527168138),(1275,1040450275608289415),(1276,968390481809039495),(1277,133055269994698),(1278,133056679297229),(1279,16174973088),(1280,139104597057717),(1281,65588948625576935450746905),(1282,16174997664),(1283,9335174029561080512725),(1284,133605092827296),(1285,1139547061408637133),(1286,1121523315305275561),(1287,1053955576193826954),(1288,8929278091650200617164),(1289,6825871834553210699864),(1290,945803754194862111),(1291,1121502421899804825),(1292,9298280542513911234761),(1293,4501275802401184669725),(1294,1139539912569716924),(1295,1121523865061171353),(1296,1090000867967975594),(1297,9298280542512233455817),(1298,136903627743435),(1299,1089972277175812262),(1300,932333094333259921),(1301,138554572234864),(1302,16980541613),(1303,1139547611231625431),(1304,810742502202335366),(1305,869295895300276381),(1306,1769553),(1307,1139544861915447469),(1308,9335169527061300281544),(1309,134705946730703),(1310,9335174029561348849864),(1311,133055269953741),(1312,16979992749),(1313,4612194960923368357905),(1314,1121502422705299616),(1315,1121529913046376658),(1316,103916064104594),(1317,106994436554917855330123818),(1318,752135225852944398),(1319,1139547609419653304),(1320,136905439781066),(1321,3894539593125353214127489931280409),(1322,4501487493026295537711),(1323,3505174138220519301142),(1324,98416425255046),(1325,1094498968359321746),(1326,8486470663288824971398),(1327,8486470661086043594886),(1328,133605831139506),(1329,133605831139509),(1330,16616688737389691836617105506075492358),(1331,1094498968694866066),(1332,508942495175229454),(1333,1040432681274695830),(1334,968391031765778567),(1335,427877702755024928),(1336,76473561182725833286451372),(1337,1040449725651321031),(1338,73148498413213370851410054),(1339,1089984367776350267),(1340,1080943079298834479),(1341,1139540460714762419),(1342,1089984367642468430),(1343,9150634525731381903510),(1344,4501487472134567903279),(1345,73148498413213370851410063),(1346,14094532783),(1347,752135225852944426),(1348,1094492919233421465),(1349,133604354621594),(1350,644048834796052518),(1351,38688024583653881232490513),(1352,136903761977504),(1353,16711803040),(1354,4280162597888548659282),(1355,1035947225669755014),(1356,4464539943539661078553),(1357,4280162597888548397106),(1358,139104597401805),(1359,9335174031210683580598),(1360,7600707110803429654554),(1361,563014832191422523),(1362,79170139185167),(1363,113259361722383),(1364,113261375111214),(1365,136903761969247),(1366,8855491110951476633678),(1367,28412671625756449282711574),(1368,396364601467789343),(1369,1703969),(1370,510078449900743698256652140575),(1371,131951865233435),(1372,1135039056150757441),(1373,134156727894231),(1374,927847080649941007),(1375,8929021365024385925136),(1376,1089970077414260850),(1377,8929151952371149840465),(1378,7121253958802984001682),(1379,98967590600762),(1380,98967590600734),(1381,508942495779250208),(1382,12214329375),(1383,1491007),(1384,8486466149785069477952),(1385,864790096045736000),(1386,37783396492999085888364600),(1387,9298276039463032791218),(1388,833262149740863630),(1389,455617247314754782582188408879),(1390,36876591447820373215297586),(1391,75264598406562216347639958),(1392,139104932790453),(1393,923341288442667156),(1394,73450730012249808406995078),(1395,968374537145409671),(1396,1121502422503882887),(1397,130306692276427),(1398,9298249016208954138736),(1399,1974499),(1400,8486321992267675230262),(1401,1089988765822926907),(1402,10336002195),(1403,1121502421899878560),(1404,1053911039865626654),(1405,1310809),(1406,7969961829223346929810),(1407,129200737411102),(1408,15503015966),(1409,14228791441),(1410,1080992019110371495),(1411,9187577558973266985127),(1412,1085399948943777822),(1413,111610900471954),(1414,16175005908),(1415,16174071838),(1416,15704481907),(1417,1139547611097538777),(1418,1139547611097571545),(1419,139104932954293),(1420,139104596959389),(1421,1121502422369714342),(1422,128106997809320),(1423,8892199938323725557814),(1424,1116976276444995642),(1425,1121523865061171383),(1426,869295345208991904),(1427,869295345141883040),(1428,133055068405939),(1429,16443400371),(1430,28412044422938347981447182),(1431,136903157997771),(1432,1080981022584717456),(1433,1103483076057931942),(1434,9150675031733708955702),(1435,9187451444437322227862),(1436,810742502202245148),(1437,119311441715360),(1438,118211460300960),(1439,4612167936026263937053),(1440,7822360836893427728552),(1441,136354877857822),(1442,4612235490020875821085),(1443,1080962878159519856),(1444,1121529913448792245),(1445,4353895520541424107599),(1446,623995229164649726271867469996),(1447,8929048386624566739079),(1448,10470252679),(1449,1139516820879220912),(1450,869298094457921712),(1451,1121530461325631671),(1452,4759777943804996894770),(1453,73148498399705322359160999),(1454,9298194954321929101383),(1455,101167351849095),(1456,1974335),(1457,75264635363083714307678375),(1458,6641602578041531416710),(1459,1121502422705234089),(1460,133605160050823),(1461,133605831139445),(1462,1139547059328090291),(1463,139104933011644),(1464,516126),(1465,136903225057464),(1466,136904768585912),(1467,1121515614361501830),(1468,1080943078694838302),(1469,623997044361371742119478616244),(1470,927798153926205470),(1471,14497095833),(1472,37783433413509931254767676),(1473,106114684625049),(1474,797180567908302879),(1475,1121521114201645228),(1476,117657945497624),(1477,113259898986520),(1478,810742502202212376),(1479,105561371598912),(1480,1053941280395296874),(1481,927840490828922958),(1482,549472143847800858),(1483,481917598943272974),(1484,4243237584543737667631),(1485,139104395690161),(1486,133053121749022),(1487,216198623187427345),(1488,1139547611231748280),(1489,1089990421198307537),(1490,486447588594638895),(1491,3947882487940049616922),(1492,133056343490679),(1493,963853886832238615),(1494,4243030392569445408790),(1495,1053942371987087403),(1496,963870386016215063),(1497,126456051982451),(1498,1035926881885814886),(1499,1139516820946329760),(1500,8486150824142263681071),(1501,8633724777281158995983),(1502,1053941280395296891),(1503,16309215386),(1504,133605092892873),(1505,355825057190371342),(1506,31133308234819161901359135),(1507,3468253628474060939289),(1508,549472143847866394),(1509,57126467852216594332057647),(1510,4464621008332886630425),(1511,38688024583653881836462105),(1512,16242262139),(1513,7600707110802758688806),(1514,1121523315305357481),(1515,355810761995763743),(1516,28412155049360144600317969),(1517,532543),(1518,576527830432333883),(1519,8634004026296579121167),(1520,133055269232695),(1521,4501275802401721540637),(1522,579425458335079908276324130830),(1523,136355549028417),(1524,4612194984015730008111),(1525,869298093920878737),(1526,9150688561780017922200),(1527,869298093786661009),(1528,3800452665383265624078),(1529,128656685883470),(1530,28412044368895702343041041),(1531,963817602411536399),(1532,614090803520804293638116294712),(1533,453122928829822459365372059690),(1534,1139535513248047272),(1535,5718914035301874843662),(1536,9335106449725394845819),(1537,833228057832972320),(1538,136355146326136),(1539,136905573728409),(1540,4611978786491987329056),(1541,963856087935868955),(1542,576529479699775547),(1543,15704481822),(1544,129206979223647),(1545,1121510117407432849),(1546,138554169598075),(1547,13691519129),(1548,87971467567249),(1549,4612194960923368349713),(1550,23878572599384038466363409),(1551,16912441451),(1552,70729760857329034072547342),(1553,118761215697041),(1554,12953297050),(1555,128655075270710),(1556,1080992560945946667),(1557,792729753094307879),(1558,106115490054301),(1559,2028404386284037923464322595741730),(1560,1121529912375124149),(1561,4612235490020875804698),(1562,549472143847866410),(1563,1310747),(1564,119311039062169),(1565,562982392370028573),(1566,70727473388998603401461774),(1567,5030394144707617907916225254776861),(1568,4501523500931586908202),(1569,576525631207751739),(1570,1080963428250927248),(1571,113253590360079),(1572,4169256928722756698144),(1573,14497251535),(1574,13892821145),(1575,8855364976073895190575),(1576,1121502422705283232),(1577,133049161834526),(1578,72541305209608672157089824),(1579,138554706452539),(1580,15772336223),(1581,136903761567889),(1582,136903090774161),(1583,136903090774173),(1584,1117010369157455950),(1585,9335174031210683621558),(1586,4868134860019759460165512201420814),(1587,72541305209574035393077275),(1588,1058457524204880006),(1589,72540862118419996803842062),(1590,74960522106096806716907640),(1591,74961296558546743013384217),(1592,510078447760880844511591522326),(1593,4340945733629218387598021392334879),(1594,26297051441430848226975769),(1595,579410346393877263435799707710),(1596,356555143358607962715596251158),(1597,4340812032478197999595854682652703),(1598,7121253957702868148336),(1599,3083282814899334867620781778788378),(1600,529881861612024113820478996506),(1601,7896017206049890050167),(1602,1117024663345487984),(1603,1089975026022015142),(1604,26296424184570101287297041),(1605,136353804836983),(1606,8855000170211500843038),(1607,76473745663672969002844328),(1608,1139547611231428776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e843ee835f1639 0x325627088209927 0x31c64058aaf18e1 0x325e3a185810dc5) (w 0x1d4a122c1770489 0x1d222bec6b10afa 0x1ce2358cc1f182a 0x297260fc6df0b02)) (q (w 0x326613a8409005a 0x120613a84810811 0x1d5a64dc98f15ad 0x145c23d878907be) (w 0x244264ec3cd15ae 0x1e0a64fc7890666 0x5340bf47838406 0x77c0ed831e82ff))) (q (q (w 0x2d320e1c1c30966 0xc725a6c2910d46 0x11fc204431d85ce 0xc841718b6488ff) (w 0x47218ec31d029a 0x5344d4405980b2 0x1b7c29f86e6823b 0x35c06c81689353)) (q (w 0x14f429f873c96cb 0x328e2a287509943 0x2a8a1abc3570115 0x14f430a4ca58a8a) (w 0x30ec32c4ca78c26 0x297261dc6e70eaa 0x1ad43a54ca989ba 0x6f43a44cab8e9e)))) (q (q (q (w 0x315c4854cad8dd2 0x1cfc652874c98af 0x329637387550ea2 0x315e3748c570ea5) (w 0x201c4e9802d14e9 0x2652658c407195f 0x134c2be499582ea 0x3284651873e9967)) (q (w 0x328e655874c9943 0x1d32655cca10b51 0x29f438d4cb58a7a 0x32de2a2873a94fb) (w 0x32e638985450e31 0x230a4efc9df0db5 0x2e5265dc6a30016 0x2dc6384cbd837a))) (q (q (w 0x3c0058876997f 0x2ff4255859090ef 0x28de1748a369983 0xc7a661c525160d) (w 0x3316137895d0346 0x14dc26683db1221 0x28da663c58f0b22 0x14d617484c50a6a)) (q (w 0x32ea08dc14d0235 0x8d4564414d852e 0x2a9c3c34cc992ba 0x19d2665c1e316f2) (w 0x58c58d4ccd9216 0x11dc2b641638022 0xac1ff88ee999f 0x1434270848319a3))))) (q (q (q (q (w 0x124413a8b1b0ada 0x892669c18d17aa 0x302c64041db83b6 0x15dc2d44c819016) (w 0x2b04485857099ab 0x311412b899a99af 0x3e41ee80b499b3 0x336e06a80fd080a)) (q (w 0x16a40f484650729 0x137431544658406 0x6bc179899a99bb 0x14e45134cdf82e6) (w 0x3386016881e8a73 0xbca671c80b0b51 0xc94470821b0096 0x2d6c513404b8642))) (q (q (w 0x6343514b5b92ba 0x35407e8a8904ea 0x2bce57986da9513 0x1c8a672c0671321) (w 0x20e2673c7390a96 0x18343898ce980d6 0x33a43874ceb8dbe 0x33ac2a586db0c16)) (q (w 0x21360b9884c99d3 0x33ae39d854b0e49 0x1a0a676c6b10b51 0x13c35a4cef97ba) (w 0x1fde17387f68d6b 0x33c630a806b0e35 0x3052433c8670c25 0x78c3ac4c158b0a)))) (q (q (q (w 0x221612c88848eb3 0x10263ec21b18f9 0x13c162417f82fe 0x2e9e0278ba6858b) (w 0x9125f8c43d17e1 0x5dc29a42458602 0x25d618289748a6b 0xfba21ec43d1789)) (q (w 0x125410243ef8b46 0x2f1617c8762840b 0x28a2540c5811501 0x57c6174a29828e) (w 0x30660a38c18985f 0x1a3a679c30310b9 0x4f45ec468f827a 0x319e6338b7897b3))) (q (q (w 0x2f92230c4610971 0xbe418644b9809e 0x57e0af88ce861b 0x99a467c441155d) (w 0xa6c5bd4aaf8606 0x20609c808096f7 0x2eb23c2cb710f09 0x14ac4d24bad809e)) (q (w 0xd661ac8a2297cb 0x233a511c30718e9 0x15e45c04cf5860e 0x27ae26189ea9703) (w 0x261267bc3a309cd 0xccc50748899112 0x2b1a507c43707aa 0x310c5604cf997ba)))))) (q (q (q (q (q (w 0x31145aa4c43958e 0x15043054cfb85ca 0x33f66308cf100d6 0x33fe30585410c29) (w 0x2e5a641cc830ae1 0x1c8c3928d018406 0x1d3468087469a07 0x33f467f8d030a82)) (q (w 0x12ac0d34cff8faa 0x2c9610d8b248957 0x32625dbc291176d 0x5360a682711652) (w 0x2d5413884ef14f5 0x9140a6829105ca 0x1ac5f8424589ae 0x17ec3e6861894f7))) (q (q (w 0x184c3e686369653 0x2df65be866e8f9b 0x341630a840d0bf1 0x341e36f83390db1) (w 0x16a243dc87b1309 0x2fc2684c80b181e 0x342e3358aa7114e 0x134c26e866f0ce6)) (q (w 0x19b40ab8d0909b6 0x2ca40808c7a9a13 0x28ec5984b2998fe 0x163c4378537088a) (w 0x2ca64058b289a1b 0x343e309857f0c09 0x18dc688c57f0c49 0x2ca65948c809a27)))) (q (q (q (w 0x4c40a8815702aa 0x16043124d099a12 0x8dc5854d158c66 0x345e28d84370866) (w 0x135468cc4e119fd 0x34243bd84db02ae 0x2d5c66c85389a13 0x33664058cd48a73)) (q (w 0x202c44b84dd1a15 0x19b433781570ce6 0x1fd40a881311652 0x33640ab8d090602) (w 0x19c444a8664912f 0x5ec5948b79112b 0x4c444b84db144e 0x202c3fa81510536))) (q (q (w 0x55c684830119f6 0x257244bc1e319b2 0x25a41138b79109a 0x6f416f8c3505fe) (w 0x19e431e86710cca 0x78c0d386b11652 0x32343324cd98536 0x33642698b290cf2)) (q (w 0x225c0ab81510262 0x2de2646cd090fea 0x6f416f82ff09aa 0x19e431e86710cca) (w 0x323426d86b11652 0x55c0a8829b0262 0x2b6a17fcd090fea 0x303c3328c8d96f2))))) (q (q (q (q (w 0xb3c0928b290ce2 0x1f74292858b16de 0x4c444b82ff0602 0x1fd40ab81510536) (w 0x151c33a41259a12 0x151c3e642ff8cda 0x19c10189908f9b 0xa6c3e6860b0e4a)) (q (w 0x1fd40ab813109aa 0xbfc410880b1a12 0x80c3c647cd824a 0x19c426a8c8c912f) (w 0x152c16f866f09b6 0x19b433c863d0cca 0x3402594c59d0536 0x31ea646c6db00ce))) (q (q (w 0x19042fc4c7b9016 0x33665cb80670bf6 0x336431989a30ca5 0x80c3074c7b98f6) (w 0x31fa66cc1bd1852 0x31ee4058c7b18ce 0x182c3918c8d0e49 0x204c6744c7b98f6)) (q (w 0x4c467384d7154e 0x31ec26a880b0536 0x208c63f48138262 0x136c640880b0a96) (w 0x5440988b291026 0x34243fa812502ae 0x130c1c18cf6824b 0x3740158b5f108a)))) (q (q (q (w 0x330c58d8275046e 0xa6c3ee83010fea 0x334c2378c8e9027 0x162c2c782e91026) (w 0x1f742928cfb0886 0x1f3409283011742 0x78c684829b02ae 0x1f3602a8890824b)) (q (w 0x204e46b83bf0891 0x1b6a35ac6b514f1 0xd7422348919642 0x2ca609c85fa86bb) (w 0x186a63dc2b719c5 0x4cc32a4925924a 0x2e8c2244c7f8ce6 0x323609989229903))) (q (q (w 0x474669c2e30ae1 0x31ea674c65919c7 0x4cc5944c7b8aee 0x108c4ff4b29924a) (w 0x3c0b14cf7888e 0x2dea0b1c6a30016 0xc72684c175035e 0xbcc513800b0022)) (q (w 0x17a4667895c863b 0x276c18e824904ae 0x342452281d703c6 0x31ec092829b064a) (w 0x95c102856c999f 0x2d6a102c29b0492 0x333c1028b7b091a 0xa6c52283251a12))))))) (q (q (q (q (q (q (w 0x123609281e318f6 0x2394409894908bd 0x112422388e31902 0x12340928325164a) (w 0x108c3e284489293 0x2edc4a48b7f0852 0x111a3e2c125091a 0x1f14621494991ca)) (q (w 0x12345db832105d2 0x163a3e2c2b7024a 0x31ee2238b7b90de 0x4942468ccf976e) (w 0x342c1748c429a17 0x12345db87c5052e 0x2e523e2c2b7024a 0x2e440de8c43986e))) (q (q (w 0x134c5638bd11a17 0x1fe43d48ccf059e 0x4942468bb70f8a 0x289c0d188768f8b) (w 0xa6c522832505d2 0x4942468bb70f8a 0x1f1609288de891b 0x2d1c46fcaa3158d)) (q (w 0x346e14886a5199f 0x138468ec8e31025 0x1b8c37387930dbe 0x347e02786db1642) (w 0x1ba2690c7910dbd 0x348268fc04f1a3e 0x1b9c3718d219642 0xe9c5f84d238db6)))) (q (q (q (w 0x1f363e6863a9a4b 0x16a42bd872b0eaa 0x24ee49d874e9a4f 0x33b426d8d231a4e) (w 0xa6468d82171a3e 0x494191832104f2 0x33f45cb4ced8f8a 0x1f543918c8b19fb)) (q (w 0x33f2645c77b09b6 0x322c2a0874709c2 0x85c3bd84db0faa 0xa443e28ced1906) (w 0x494190832303e6 0x8646418cf89917 0xc8419186b10522 0x4943e28c8b09a6))) (q (q (w 0x78c35889308f8b 0x1dec5928d189917 0x95c49a85e899db 0x33b46418935846a) (w 0x75c0928c8b0ef6 0x3492645c48d0f8a 0x1b7c36c8ced80d6 0x1b6c3718cf98c0a)) (q (w 0x17ae2f586fe99fb 0x136c68cc77b1545 0x1d04676871c9a37 0x33f468d872b0c2e) (w 0x136c26e8125164a 0x33f4027893b1916 0x1dec26e8125164a 0x1a8a49dcc8b09b6))))) (q (q (q (q (w 0x24ec4ae8cfd846a 0xc540eb8c8b09b6 0x24ee3e2848d03c6 0x199462381330259) (w 0x1b7c270880b00c2 0x1ba437382790f26 0x1b6c59086250dc6 0x2b1c17386470532)) (q (w 0x24ec19288c9052e 0x1ac45ee87c5024a 0x196463786769643 0x31ca637c5410c72) (w 0x193427087d70266 0x1dec2d282990c5a 0x2c8464182e718de 0xc9414c82971192))) (q (q (w 0x1f163e281251276 0x1dec36d8d210dcd 0x112c446801c9643 0x34643e6872a803b) (w 0x2a8c3aa47cd8ef6 0xa6413c8b210f9a 0x1dec092893b064a 0x1b8a3e6c7c509b6)) (q (w 0x1dec3e6874f181a 0x111a3e2c7c509b6 0x234c26a81a7134e 0x1f1409284d30892) (w 0x103431947c5891a 0x238c19a47cd8e46 0x111c46b89a7111b 0x78c0d384e71282)))) (q (q (q (w 0x236c28884329277 0x233421188ef0906 0x6bc5928d1d16fe 0x68c4a7893b09c2) (w 0x12340928297064a 0x445de8cee91df 0x23bc3da800b001e 0x24ee09287c5176e)) (q (w 0x320c270821719fd 0x2edc191893b0ef6 0x24ee09287c511de 0xba46008d0b158d) (w 0x2edc477893b059e 0x27aa477c7c5024a 0x112421983bf0a22 0x23342148c690872))) (q (q (w 0x253c11b8d1d16fe 0xa5c59283250346 0x23bc26e812502e6 0x89249dc7c5091a) (w 0x1122590c1e30f6a 0x85c2c7852b1682 0x123409283231642 0x2c8649d81e30f8a)) (q (w 0x14542c488db0965 0x2ff40b286a3121a 0x23bc49d8b2105d2 0x4943e28bb7091a) (w 0x1a8c48689fe8967 0x12cc3fc87a915de 0x123409287c5176e 0x12360a882f2824b)))))) (q (q (q (q (q (w 0x19da259c1cd0dcd 0x147c31d47c59876 0x19dc4d1865891df 0x243639486390dce) (w 0x195249dc04f19a9 0x2c8631a86731346 0x1c745a0c06913cd 0x1cac33c86170c76)) (q (w 0x30ee14883209803 0x19ba634c4df0d61 0x1b7c31886511346 0x2c8437149a38e42) (w 0x139436c4b218e4a 0x1841fb833918df 0x13c36d86df1122 0x16a409288090ef6))) (q (q (w 0x1dec092880918d2 0x2024271815518e7 0x82c6694c83824a 0x322e1928321041e) (w 0xc923e4c2e70f91 0x1f4a2f9c2990be6 0x17cc63947d3999e 0x4944048c8309c6)) (q (w 0x19cc67286108be7 0x89c3b84c739016 0x121c28f84511536 0x7cc63e8c728ee3) (w 0x31ce63f86349537 0x111a63fc1390c29 0x80c3064c839156 0xcdc4da4ccf8e76)))) (q (q (q (w 0x336e20c8cda99a7 0x68c40f802d1001 0x2d6a40fc0d504ea 0x1f4a677ca270346) (w 0x1f4e105820f03c6 0x1b8c37087710dbd 0x16a402786e90dca 0x1cfa3b8cca10d62)) (q (w 0x12ce3b887510966 0x1b943718ad50dbd 0x1ac42d4804f0dd2 0x329425982791942) (w 0x1dc65b585868967 0x69c3e9831f059e 0x1b8425b84b30d62 0x17cc406804f0dd2))) (q (q (w 0x30b61718c2c95ab 0x12cc0d38a6315a9 0x2b5635885a90be6 0x2022652c2df0ee1) (w 0xb8c2ac8cff95b6 0x19440a88321059e 0x12dc29f86df194a 0x14fc39c81a703e6)) (q (w 0x346625b87709a17 0x346268dc7791919 0x1ce4685831f059e 0x17cc56a853f0e82) (w 0x2b5625986b1034e 0x14fc0d38a630fa5 0x54432a4d0b8e76 0xb3c16f83211a33))))) (q (q (q (q (w 0x7cc685880915b6 0x1ac437187430e9e 0x19cc55b8d1a9a17 0x1b8c32a81550c6a) (w 0xc7c16781511a37 0x17cc56a8d0b064a 0x24c256ac4b30d62 0x2b5414886b10fa6)) (q (w 0x2dac57d85608fa7 0x1cb434985c90916 0xb7425b8523037a 0x12dc29f85a50ee2) (w 0x1b7c39c85591012 0xc6c3e9853f0e82 0x69c2f9825903e6 0xa4413c84b30d62))) (q (q (w 0x2dac2ad42dd95aa 0x69c2f9848704f2 0x1b7a245cad50966 0x122e358848b17ba) (w 0x14fc65281510ca1 0x156665286508a47 0x12dc29f85230dbd 0x2ed417385588a47)) (q (w 0x1ce425b85230646 0x122c29f87410dbe 0x1ac40d385f305ba 0x2b5414b82910966) (w 0x122e29f8bdc85bb 0x1ac416e873b0dc6 0x17cc652865885bb 0x1d1c25b86e70d62)))) (q (q (q (w 0x33fa291c7550e9a 0xc9464582cf03e6 0x156637381510642 0x2e5c2adc0670ced) (w 0x7cc46a88090ac3 0x47430a81510646 0xa4414b857105ce 0x1b9c3a385230ab2)) (q (w 0x69c35884b305ba 0x203453c8ce485bb 0x12ce30286651012 0xb74098815709be) (w 0x92426f895c8a47 0x321c0eb81a305e6 0xb742918321064a 0x33ba291cca11276))) (q (q (w 0x55c2594559988a 0x232c17944b38262 0x137c190804b11c2 0x208c4b787128097) (w 0x1726098853f15fe 0x2a8c32a82df1a35 0x12c259857b0b92 0x137c26e8809101a)) (q (w 0x315a259c2dd0a46 0x19e2291c6e9009e 0x202438e81311326 0x148c26f84dd0096) (w 0x12cc374865b009e 0x147c5fc404b85ba 0x2f7465082790dca 0x12ce0258ca10aee)))))))) (q (q (q (q (q (q (q (w 0x1d0437481cd0ea5 0x157a259c4b30a47 0x9a445740818102 0x17261e68c9b12f2) (w 0xf344bc88ab12ad 0x12a3b8ca090d27 0xb7425985f30b92 0x4c40ab8c548097)) (q (w 0x1f4e0ba88748967 0x21d6173820b063d 0xb8c677820f11bd 0x3284190832505ce) (w 0x1dba457c04b02a2 0x1b7c56387c9101a 0x5442bb8ca117ba 0x22bc14b82910096))) (q (q (w 0x22bc5ee86e2915f 0x148e29185771942 0x22be05b81390259 0x68c10d82750c0a) (w 0x18945638665188e 0x235629f8aa29197 0x86c13a88af0c19 0x2ed433780750346)) (q (w 0x232c46a86310e26 0xc84171880d1012 0x4e454d48cb864a 0x19cc63e86350c22) (w 0x2384171881f1196 0x20240a88321064a 0x232c2e485f29197 0x137c2f984dd0096)))) (q (q (q (w 0x185a2e4c2dd0a46 0x86c31d8275115e 0x1d4352881f0346 0xc94470867905c6) (w 0x19e240fc1510642 0x7cc1d3806b0102 0xb9c08e83230c2e 0xa6414b8b4d0c76)) (q (w 0x13c0a8881f04f2 0x154374871d0a7e 0x20242e4874f0e82 0x12c29184df09ba) (w 0x19da025c2dd0be6 0x13c0988157187e 0x15ec0278caa80ab 0x20602587550dce))) (q (q (w 0x19643b880550e35 0x2042f984dd0dce 0x1dc2025c04b05ba 0x20426e804b02a2) (w 0x2482025c5f305ba 0x3404372405581fe 0x335429e8ca70e8a 0x136c040c4e1154e)) (q (w 0x12c404880d02ae 0x148e14b899485bb 0xb7602584e305b9 0x2adc3398bf50c21) (w 0x13c098880902ae 0x12c16e84e30dc6 0x17261e6843285bb 0x2a9c3388b790f09))))) (q (q (q (q (w 0xf3465f84808ee3 0x55c26d84e10ee2 0x12c16e88090262 0x80c3b044818be6) (w 0x144c23d84088f0b 0xf3464e8c9f04d2 0x22be26d84e1103f 0x17cc02582dd0902)) (q (w 0x2b0216ec04b09c6 0x4cc4c844819216 0x232e3238625188e 0x235656d8bdf03d1) (w 0x237e31b81330cad 0x138444a88d51195 0x92407e84db1012 0x203464382f302f6))) (q (q (w 0xb3c0f981d70aee 0x12c2f98321064a 0x20465140fd85ba 0x22562bb8ccc8103) (w 0x2b1c465c075172d 0x85c46acb911726 0xedc641493b83e6 0x20c40ee801d12df)) (q (w 0xa64148893b0646 0x22542708809052e 0x203416e804b0102 0x136c40485f301fa) (w 0x24d417940818096 0x3f6190832503ae 0x3f240fc4db103d 0x17cc04080fd915e)))) (q (q (q (w 0x12c27182dd0096 0xb7629e89808103 0x202418c57b1215 0xb74370489582a2) (w 0x20c43a242dd8dca 0x2a9c40582dd172e 0x1ad4101861285bb 0x185a16ec80905ba)) (q (w 0xb743a486e90f06 0x202c2708aa71946 0x12c26d804b1012 0x95461d8ac885bb) (w 0xc84171831c84ab 0x120218ec11d0a46 0xb7408e831d0522 0x12c2bb85231016))) (q (q (w 0xb7644a88090102 0xffc20089171305 0x2ffc08c431d8906 0x103c45580b300b6) (w 0xc7423d85110806 0x22ec5538771016e 0x9d411b80d909c2 0x6344a781af1512)) (q (w 0xc944ed82e705c6 0x202440584db0642 0x16e02585f3115e 0xc9417181f311a9) (w 0x138440f811d0642 0x16c592811d04aa 0x202444a82dd09b6 0x138c040804b0be6)))))) (q (q (q (q (q (w 0x156c095405b8096 0x196433b86150202 0x13c098815102ae 0x20602d86bb0dce) (w 0x18546368b3f19d1 0x19dc38d80751a02 0x1aec3a6874709c2 0x4763aa86e70a46)) (q (w 0x47212ac29919b5 0x16c025808109b6 0x47610185608103 0x47430a815701f9) (w 0x1d3426d87470dce 0x12c040805b0d76 0x31b45928ce30be6 0x1b9c08e861502ae))) (q (q (w 0x12c35d84db0e8e 0x12c271805b0e9a 0x32cc5b08caa8097 0xa44519405b8096) (w 0x1b9459f87448103 0x135402d40fd8cae 0xa5c426405b8096 0xf3468b411d82ea)) (q (w 0x134c18ec1a705bb 0xffe02d804b0be6 0x1a8c530448182a2 0x1ea41ff87f70102) (w 0x16c26981a70902 0x12c26a804b0be6 0x16e14b87d28097 0x1ee21ffc7870ce1)))) (q (q (q (w 0x1206437853707b6 0x14de5e88ca11261 0x156618d81570ab1 0x2dc0a88c711591) (w 0xc7c5aa8297029a 0x137429a81310ab2 0x12c40481250a6e 0x2ed40e68ac08ab3)) (q (w 0x2edc1908297158e 0x12c29b85350ab2 0x55c5538c648ab3 0x203464380b702f6) (w 0x14d40988317029a 0x2024092853709ba 0x536025855905ca 0x2b022adccef0649))) (q (q (w 0x156c14b8ac713a2 0x1564172814d101a 0x12c65085370a6a 0x14d64d0895c829b) (w 0x202409281510639 0x143416e4537829a 0xc7c29a81510b1e 0x53440481250096)) (q (w 0x1f1c35185148ab3 0x330416e4561946e 0x14dc2ac829702a2 0x12c0a68809024a) (w 0x15661138a808a6f 0xc76404831d0249 0x17ce1e6898f05b9 0x49429b82eb063a))))) (q (q (q (q (w 0xc76025814d1012 0x112229bc2eb05b9 0x139c4ec86b5883a 0x5344048125034e) (w 0x17f23c1c04b063a 0x2ca4492863d027e 0xc8417585f28f0f 0x4943c1804b063a)) (q (w 0x76a2f9c14d1012 0x14ac2c884491606 0x1e0c5db83230ac2 0x53418e85f3052e) (w 0x1d4596414d8096 0x2b1c5c68b391592 0x53417582e91726 0x17cc14c8297101a))) (q (q (w 0xc745db878309ba 0x163a0a6c04b1012 0x163a18ec1ed1666 0x1f4c56382e51236) (w 0x284c37184870f1e 0x1b7c24381551122 0x12c02786e70dc6 0x2f442d4877b029a)) (q (w 0x2ad433545618ef6 0x1e0e62986648be7 0x1ee6563857f1581 0x207e39e857f0dbd) (w 0x15862b084df0299 0x1d2c418c57f0dc5 0x1d442bf86e6909b 0xce428e89c690df)))) (q (q (q (w 0x24344d185f3130a 0xe9c4a648958ef6 0x1b7c36c86050672 0x225644a804f16e2) (w 0x182c605804f1241 0x225433686db0e1e 0x5440d381311642 0x137c272815702aa)) (q (w 0x18622b0c14d0ac2 0x225630d85f9183a 0x13c486840d0be6 0x16043e648af9122) (w 0x24823e6c891180a 0x19b4387860b1816 0x1584448804f115e 0x13940a8815502ae))) (q (q (w 0x31da2b0c14d0262 0x2b1c027877b09be 0x2edc0a687cb164e 0x1c6a2b0c04b0ac2) (w 0x122c2b8489189ca 0x2c9c5638bbd176a 0x2d4a245cbb70f96 0x1e3c56382e5063a)) (q (w 0x12c02d879104f2 0xc7626f8bd117ba 0x13c49084e50e25 0x1b7c33788230c1a) (w 0x55c0a88131063a 0x224218ec14d1942 0x185402781011242 0xc7437386770cb2))))))) (q (q (q (q (q (q (w 0x55c0a88131029a 0x158426f81a705ba 0x331a18ec151029a 0x2d4c267879185d2) (w 0x2cc443f845f12ce 0x102c27284df088a 0x55c025814d063a 0x137c0d3815105ba)) (q (w 0x137c245814d0ac2 0x1c5a18ec04b029a 0x544259848b89ca 0x2d1a2b0c6e3009e) (w 0x16c2b08bb70f96 0x13c0a884b28ac3 0x2c9c5a344b38dc6 0x139438b84b30f96))) (q (q (w 0x69c18e85610616 0x536025814d09be 0x2b2185cc790cc9 0x1184290822b05b2) (w 0x6f44dd84a906fe 0x17f440e81f703f6 0x19d432e86710c36 0x2a9c63883ff0c7a)) (q (w 0x2024274858509ae 0x55c0aa81510262 0x1942056c4d317a2 0x19620fbc66f1246) (w 0x7dc05686771246 0x49412280b70616 0x55c0a881311012 0x69c0a882dd16c2)))) (q (q (q (w 0x534025812509a6 0x12d44a440ad9012 0x2ed456084511376 0xc8a0fdc4d31722) (w 0x1d45cb81f30a6e 0x2b240fd84d71726 0x2edc3fc8b91158e 0x134c0d380ad0f52)) (q (w 0x5340258809024a 0x2e5a056c14d09b2 0x1e44563414d80d6 0x4ac63381e683f7) (w 0x2a9c40681bd1996 0x3074307422b9012 0x91638a86710ca6 0x148c27081fb0456))) (q (q (w 0x54409880ad09b6 0x2034025815719f6 0x14c5b2840885b3 0xb7421b843308f6) (w 0x49416c82dd879a 0xb6605681511012 0x31ea115c7870455 0xba45f7430b85d6)) (q (w 0x1e1c1158244863b 0xc2c12a8cd7063a 0x148c270880d03f6 0x20240928bb717a2) (w 0x12c05684db05b2 0xc8c22f859083f7 0xb74115c2eb0892 0xb64404812503f6))))) (q (q (q (q (w 0x138c02580ad09b6 0x2b605684d5015a 0x1aec35c851f11d5 0x35c3ef41258d6e) (w 0x9161478aca83f7 0x95613b80a913a5 0x303a067c0d5019d 0x29dc36c42d989ba)) (q (w 0xdfe1e3851685bb 0x11860d3882717a1 0x2e52254c78b0695 0x201c28d452190a2) (w 0x201c53a4537846e 0x197612689c28ac3 0x341a35dcad10dd9 0xbc23c8cb5d0af6))) (q (q (w 0x29c28d47df849e 0x15ec38e4891814a 0x203c6238075115f 0x2dbc47387ba91ab) (w 0x242e27087bc91d7 0x4c447382070cf1 0x2a4c0a785fd03fe 0x7fc4758c5f0332)) (q (w 0x17f40988c5f0332 0x2a4a103ca93029e 0x2d4440182070222 0x166442042078cca) (w 0x28b412548418b4e 0x317c21f80408497 0x1ef42728b51040e 0x21061008840840f)))) (q (q (q (w 0x1c92475c63d0ce6 0x23ac21f864d1082 0xb400489d29083 0x36420b8b69080e) (w 0x10fc391402d840e 0xdb442242078ce2 0x2436597843891d7 0x302c36d85f50c99)) (q (w 0x1074486491b887e 0x14e2486c7bd11ea 0x10e229cc29b18ba 0x28fc422869b8d36) (w 0x24363de802d121a 0x19943398a430bf9 0x104420843f029e 0x1eec40185390332))) (q (q (w 0x1ef442284470262 0xcd451284388a73 0x101420383c50682 0xb448680d9082e) (w 0x52c54c861a805b 0x1072420c43f0262 0x24362238449134e 0x24963de82011082)) (q (w 0x88a498c20114dd 0x2334047808903b2 0x5042fe861b0062 0x107449881310286) (w 0x2d4431e82d511ea 0x19cc33281991006 0x10421f87bd09ae 0x13740d389248113)))))) (q (q (q (q (q (w 0x19cc016881b0112 0x10421f87bd09ae 0x1eea044c1991006 0x1384044408f97d2) (w 0x58430d40898f7a 0x24c433c81310282 0x19d4016881b1702 0x186a111c2d5087e)) (q (w 0x21040b084471406 0x88c5f4863d0cf2 0x135c3398201090e 0x168c2cc866f08a2) (w 0x19d4016881b0f7a 0x13742708207087e 0x10421f86650112 0x22640187bd0332))) (q (q (w 0x1eec16f8bfb0f25 0x19bc339881b0b3e 0x2a1a0b0cb79037a 0x6dc66442238b4e) (w 0x21ec18c831705d2 0xcd41af83610446 0x10340b087b70d36 0x5540ab861b16f2)) (q (w 0x135c339802d1036 0x200c0de843f0cde 0x137427088f5040e 0x2d4431e890d0f7a) (w 0x22426e84e1034e 0x58621f86650f7a 0x340a111c1511219 0x1eea1b0c66d00ce)))) (q (q (q (w 0x182c0ab809b1236 0x58436d866d06c2 0x135c27081a70446 0x22426e82071006) (w 0xf641ea41618f7a 0x2d443de869b086e 0xc2c04743618012 0x11441b081510102)) (q (w 0x1994339866f0cea 0x1ef426e8207005a 0x156c20588dc811f 0xd840a88081088e) (w 0x23c21f87210e4a 0x200c016881b09ae 0x13840b087bd0112 0x2d4421c40898f7a))) (q (q (w 0x13841d081a70446 0x9401189d309ba 0x963de80090112 0x199426e87bf040d) (w 0x940208759087e 0x224031807909ae 0x1ef427287bd1006 0x1e60a8822a804b)) (q (w 0x20f44c283e908cd 0x2d42044c675103a 0x25842c887c10222 0x103c455853b086e) (w 0xf345b48a631576 0xe8a047c025005a 0xcd40b0c36d1506 0xd1453684e5083a))))) (q (q (q (q (w 0x9406c8009114a 0xd0458183be8447 0x24442038445078a 0x2b9c273422b9156) (w 0x10e45a8811116da 0x25841c383830892 0x88c115833310fe 0x23c01280d9005a)) (q (w 0xea40b04223834e 0x69c04780091156 0x9406c8345080e 0xf144fc416189ca) (w 0x8ae455894b080e 0xc2e33982450c35 0xd1622088890e2d 0x1104389430b8616))) (q (q (w 0x4f461e43618cde 0x25bc3b88893154e 0x169c18581310892 0x1dc2185c4190816) (w 0xc2c0cc8909068a 0x32c44a5430b8816 0xb440c80d90616 0x18aa185c7ff06c2)) (q (w 0x2d3c18543458276 0x2411181610456 0x69c047802501b2 0x49609286bc82c3) (w 0x88e33984410e2d 0x10e41c1883f09f9 0x24240a88aa716a2 0xccc4ff83b50b4e)))) (q (q (q (w 0x5ec0b084d70456 0x274c016818b14fe 0x2406c81a7011e 0x212427e430b804a) (w 0xed42d385990706 0x183c41d86048743 0x2d440a78aa71056 0x27fc09883a10872)) (q (w 0xc2c0cc828f0666 0x2c3420c8b8b1032 0x58426b822b0666 0x274c0c58a7f02f6) (w 0x36400481a7011e 0x135c3ff8025005a 0xb60b084d902c2 0x120c26a849f04e9))) (q (q (w 0x27dc1a383cd08b2 0x36401681930c86 0x25e4115402d804a 0xb9c571408f879a) (w 0x5440408cbb0166 0x1d640f441618666 0x62c4008aa702c2 0x32bc4d887ff02f6)) (q (w 0x25e45a884dd13a6 0x242d3822b11e6 0x9406c802d011e 0xb4269802d09be) (w 0x2432012c02d09b6 0x23dc31e402d81de 0x1d6421f85fd0cca 0x5540a981990082))))))))) (q (q (q (q (q (q (q (q (w 0x111a047c5990296 0x9406e808f005a 0x69c27288030a6e 0xe8c54b8444805b) (w 0x10e41e4804d083a 0x230c0b38377100a 0x69c27280250a6e 0x1ef426e87bd005a)) (q (w 0x944028166805b 0x23e1e6851b104e 0x5862ec84410d19 0x23c0b088a9177d) (w 0x23e1e68025104e 0x8ae33c84410e39 0x5a4185c3790865 0x25e4455802513e6))) (q (q (w 0xb41e6808f034e 0xdfe295837e805b 0x22721d0c52712b1 0xfa61d4841d078e) (w 0x119e11b83d10a35 0x2bd224fc9c10e4d 0x247c06e8537813e 0x176229dc7bd147e)) (q (w 0x19ba2adc7a3087e 0x19ca346c721087e 0x156a34dc725087e 0x10da29bc0250a6e) (w 0x230c40386bd814a 0x121c04447a3804a 0x1e8a044c81b087e 0x24723d1c7bd09ca)))) (q (q (q (w 0x14dc3d147bf88a2 0x269229bc0250ab6 0x1ef451f88051102 0x2dfc06e455b801a) (w 0x1042728a750a76 0x14dc3de800d004a 0x139453a453b805a 0x14ec29c80888f47)) (q (w 0x1a6c3468a3f0ab6 0x1ef429b802d09ca 0x1eda29bc7bd09ba 0x163c26782eb021a) (w 0x5bc0b884810b16 0x22ea240c02502c2 0x5b40b880d5056a 0xb424087e1004a))) (q (q (w 0x256a0b6c0250a6e 0x5b420b8a07083a 0x5b629b802502c2 0x273c52e836d1139) (w 0x5b40b8c0d7079e 0x312a0b6c537004a 0x10cc15ac3c507fa 0x12041b387be8903)) (q (w 0x17c42f287ad0fc2 0x178c2ee8161004a 0x5b429b802d004a 0x5b629b802502e2) (w 0x32a20b8c4dd02c1 0x940b880d7079e 0x1e8a0b6c16d0a6e 0x941bb81718902))))) (q (q (q (q (w 0x25844724481801a 0x331a29cc3fd1156 0x21fc267817703be 0x282c29dc911078a) (w 0x16229cc539088a 0x2cc007810b05de 0x2c8c13589cb02b2 0x2c6c0ac4059801a)) (q (w 0x14c421c810b047a 0x28f44ac897b06e6 0x111c581805906b6 0x14e45558a0712b6) (w 0x5b4240800d01aa 0x56211ec02d0a6e 0x7c007808b16a6 0x158412a818903da))) (q (q (w 0x1340858449004a 0x259c1c384390832 0xcbc1b984cd0716 0x29741e2853b10fe) (w 0x5b42408025047a 0x101a00fc537005a 0x2aac045c95b0952 0x94240823d003e)) (q (w 0x7e0b68537005a 0x14dc016802502e1 0x5c60b68377001a 0x22ac11ec3730865) (w 0x110438c425587fa 0x247440e845104d7 0x19c422087148717 0x9ae13586748903)))) (q (q (q (w 0xd9c21983c11529 0x120428f838b0953 0x271445b438b84d6 0x11141c5881906b2) (w 0xe2e115822306c2 0x7c0b6853704aa 0x2a5229cc171005a 0xe2c20b88190a3e)) (q (w 0x9429c8a5d0782 0x9ac00f822b0a6e 0x5c41b08481005a 0x5ec0938c6a803f) (w 0x3c6868297190e 0x1640ac8aa719f6 0x111c581835b0262 0xcd405b80d5088a))) (q (q (w 0x130c3ff85611156 0x14451084df098a 0x10e41e280ff0216 0xb401285a70866) (w 0x5b400f84dd06f2 0x9e41b740598a6e 0x5641ac81c31032 0x259c58184d1066a)) (q (w 0x35412a8445088e 0x14451084df0ac2 0x10cc21c83c50216 0x116c01285a30b32) (w 0x9ac111836106f2 0x137402c822b005a 0x7e29b816d003e 0x2dea016c59f0945)))))) (q (q (q (q (q (w 0x166472817703be 0x239402c89cd099d 0xe0c4fd4059947e 0x135c00f416d8666) (w 0x297a0e1c7bd02e3 0x95453a436f81ae 0x941b78161088a 0x7c577808f09b2)) (q (w 0x9ca047c1c302e2 0x22ac4e240b5816a 0xee40e1817111a6 0x7e00f808f076a) (w 0x5c63de808f89c2 0x11046278b970db1 0x70e55384810ee2 0x138c3ff84db02ae))) (q (q (w 0x294c0478449003e 0x112420c81311716 0x5c42d38599088a 0x138c3ff88190446) (w 0x199212ac08f003e 0x24421c5c6d90882 0x256c12a423d847a 0x135400f417182e2)) (q (w 0x1b620b8c17104ab 0x1346335864b168a 0x14de30484410bf9 0xe2a185c30b1221) (w 0x14dc5538203172e 0x120411e83c51606 0x138c0b084db0ffe 0x5c400f844303f6)))) (q (q (q (w 0x95411180250f7a 0x103c58181c2804b 0x138c22384db0ffe 0x1ef412a8171003e) (w 0xe1c472401f804a 0x182a012c4171156 0x1a6c1018b79087e 0x1b6c21f866482e3)) (q (w 0x7ee1e289728387 0x1b1200fc08f003d 0x23e00f86630882 0x27a412ac8250455) (w 0x102c13585a30b32 0x10645c582831156 0x1ef44ad8819088a 0x166412a4441811e))) (q (q (w 0x2e2c141840b0b46 0x23c40c87bd0832 0xe2c42c808e8a73 0x10e407f84e30ffe) (w 0x120429c887f0706 0x1114455840f04d6 0x95229cc7bd12b6 0x168c2cc85391472)) (q (w 0x1054207840b04d6 0x111420c8b8b0506 0x23c3de895b1032 0x110441b82228a73) (w 0x10645c582830816 0x1ef44ad8819088a 0x110629c8361011e 0x95229cc8b106c1))))) (q (q (q (q (w 0x2e2c1c3828311ca 0x105c20c88ab1032 0x1ef42d185990816 0x244212ac08f04d6) (w 0x2a9c680453b902a 0x9e45d647a38a6e 0x138c56e83608f5b 0x169c11787a31552)) (q (w 0x23c135859f0b46 0x88c58183c10902 0x1ef429d83c511a6 0x11021c5c38b0882) (w 0x27c0b0425584aa 0x10140b0c4370616 0xed446983c51296 0x25e40b047a38f7a))) (q (q (w 0x5863de894b080a 0x9fc5c581550331 0x14e23dfc08f0506 0x206428f87bf09b6) (w 0x111c13585a30b32 0xe2c12a87a30446 0x136c45b426b8882 0x5841e2826b06b2)) (q (w 0x11043de82550f46 0x217a12ac5850716 0x136c3ff8361154e 0xf14581853709be) (w 0x943d181610446 0x11041c582550456 0x23e04787bd0b4e 0x95633785f70c61)))) (q (q (q (w 0x1a1a093c0bd024d 0x1b9c312826b817a 0x7c35f86650dbe 0x1d2c576869e86b3) (w 0x167c2d1873b0e86 0x2cd44c286c886c3 0x19bc09386308717 0x14de4e084418b4e)) (q (w 0x14dc31b826b0ce9 0x7c1b0838b0882 0x18e21b0c06309c2 0x169c3688677024e) (w 0x9ac31d4127803e 0xd8433c86d30e82 0x11240988125024e 0x3fc1d184e500c6))) (q (q (w 0x10cc21c83c107f6 0x1064205801f1136 0x23c26b895b09c2 0x1d2c5cc86b6824b) (w 0x952135c73b0e86 0x21ec364873d045e 0x434088826b003e 0x9541ac86a884ab)) (q (w 0x1394031804d024e 0x10e41fd80ff0746 0x12d409889cf0866 0x49447284491136) (w 0x1064205895b09c2 0x23c26e808f09ae 0x10fc3634125888a 0x19d2093c01f0cc6))))))) (q (q (q (q (q (q (w 0x22424f4255887e 0x135c34d84e10d1a 0x28fc422881b0816 0x9ae04781250f76) (w 0xd660478c110cf5 0xd6413584d700b1 0x23c0928a3f108a 0x11440164125888a)) (q (w 0x26f4092402d896e 0xf1420e426b811e 0xd66047812504d6 0x1eec4ee851f04a9) (w 0xd86270808e84ab 0x22439384a90059 0x23c09283b10d36 0x81c40d82550f76))) (q (q (w 0xd84346402d86b2 0x23c26e8359005a 0x182c21f85fc805b 0xf2c440882e8113) (w 0xec41d6836104d6 0x23c092892f083a 0x186a016c02d06b2 0x52c0cc888514ae)) (q (w 0x662103c43f02a2 0xa0c13f861b1282 0x2641f2851d07d6 0x19d41178207021a) (w 0x7c00d81c3087e 0x111c40d841d024e 0xb409283b100b2 0x16621b808f06b2)))) (q (q (q (w 0x16204cc0671591 0xec401683590ab6 0x26941ed808f024a 0x4941d8841d0752) (w 0x19d202cc08f005a 0x6c0e1843f0b26 0xb3c07f8127003e 0x304451d84390b1e)) (q (w 0x4941ac841d00b2 0x28f202cc02d011e 0xea4016805909ba 0x23c09283b1075a) (w 0x247426a8222805b 0xb41e6843306ce 0xccc4c1844f034e 0xf34240822b1222))) (q (q (w 0x226c2224059805a 0xb41e6843300b2 0x14ec44d839e80b3 0xb41e6843300b2) (w 0x6640aa8b8880b3 0x23e093828304fe 0x1a6a092c0591215 0x49434684d70f26)) (q (w 0x206c3de8449011e 0x49620580590f76 0x70e20e83c91379 0x1643de802d024a) (w 0xb40e18444824b 0x16602c87bd024a 0x162c20587bf1189 0x14ec4b084450892))))) (q (q (q (q (w 0x168c2cc88191222 0x215c01683cd00b2 0x49601683cd0866 0x251434641c3925a) (w 0x23c3de859909c2 0x22142db408f8d36 0x102c0e1808e840f 0x49440d8449088a)) (q (w 0xea45f2841c811f 0x1ef404783b10387 0x1660168059024a 0x105c4ad839f0a75) (w 0xfd2092c3cd011f 0x7a4033866d110a 0xf0409385a30b4e 0x88e09388030306))) (q (q (w 0x88c19b8a8d0745 0x6640ab808902e2 0x60c3de85a704fa 0x9945c481271006) (w 0x200c0c185a30b4e 0x1a3400f8127040e 0x10cc26b84e109ca 0x111420588eb0856)) (q (w 0xb409287bd1526 0x1384417401f80b2 0xeb420e892f0a4e 0x4943de801f0762) (w 0x58200fc02d00b2 0xf343b989791156 0x7c62c801f005a 0xb60358d00803f)))) (q (q (q (w 0x28e445583cd12f1 0xf244884059881e 0x29cc3ab40898666 0x19142fa86be824b) (w 0x106422341278d96 0x5c61a8840282c3 0x305a0ccc38106f5 0x7445104223876a)) (q (w 0x504323422b93d6 0x7c2d442558c4a 0xd6642586c084d7 0xd862d885ab0e9d) (w 0x9e0138023080d 0xdee2d585ad0e99 0xe2e09e81370bf5 0x24aa1e5c0690c2d))) (q (q (w 0x1b543128605017a 0x4c40a8814b029e 0x14fc38943eb803e 0xb8c62843f58e36) (w 0x189c099866687f7 0x4ec30c443f8c92 0x113e00f8aa28883 0x272a240c21d15ed)) (q (w 0x14fc378449f892a 0x7c5ee44a98df2 0x147e0508696896f 0x14de2d685af0de9) (w 0x11c62b584710a25 0x112229ccaf90ce5 0x228457b453b82a2 0xd843aa455b8556)))))) (q (q (q (q (q (w 0x110609b844086c3 0x308a2ccc53f0e75 0x16cc38d459f8776 0x2f9c37a45a38dda) (w 0x28428d45a78fe6 0x4a22d4c40514b6 0x16643a64129803e 0x1c6c2d887168b33)) (q (w 0x1d1c2d887428b6f 0x19dc2d886728beb 0x19ee10c84fc8bef 0x1a1e39f85b10e75) (w 0x1a362d883a70c29 0x69a34bc7770de9 0x16cc37d469b84c2 0x18f234fc7e90eaa))) (q (q (w 0x10fc220861b0282 0x110617c8986887f 0x180a1b0c37b06c1 0x4aa1bdc60d0306) (w 0x1aa607f812b803e 0x14de29b8ab90df5 0x1b1e39d81830d99 0x4aa3bbc01f12e9)) (q (w 0x7c495479380ea 0x1e5600f87948f47 0x17f23ddc0bd119d 0x233a0a1c63d0286) (w 0x180a3dec407016e 0x6ac16347bf9242 0x1f1e3e38c8e8fc3 0x1d420a1c38b0285)))) (q (q (q (w 0x1b423f4c5430a92 0x1fce3f486cf0a7a 0xfc2096c01f0259 0x7c09743f1803e) (w 0xfde00f83f6825f 0xfca1fcc01f07f1 0x7c1c943f3803e 0xe5600f83948727)) (q (w 0xe5a1c8c01f0721 0x7c3b64397803e 0x1ffe00f89228edb 0x2320e6c01f0399) (w 0x7c4c0408d803e 0x201e00f899c9007 0x202215cc01f0571 0x7c5e34809803e))) (q (q (w 0x206600f8c0c902b 0x24a240dc01f17b1 0x7c48c481d803e 0x1dbe00f876e904b) (w 0x2c82232c01f08c9 0x7c4d1482b803e 0x20de00f8c8c905f 0x17aa41dc01f18e1)) (q (w 0x7c05645eb803e 0x12e00f804a815b 0x19d200fc01f03ed 0x93c56041f793ce) (w 0x14bc47e856f0b1e 0x20f626384c9066a 0x2b0241fc95b0e4d 0xfee24087f707f6))))) (q (q (q (q (w 0x1fde297883d0b15 0x4aa41ec49512bd 0x15d441e48418202 0xc040ba84950556) (w 0x20f621584468aeb 0xfec07e484982aa 0x1d4c26c86b909a6 0x54407e43fb8602)) (q (w 0x136435c84d307f6 0xfee33a83010ea6 0x17fe22485ff088d 0x2b0410f886703ed) (w 0x10ac39381d70c6e 0x11144ad8b170b22 0x135c2cd84f509de 0x17fc09884d90d72))) (q (q (w 0xfec37b85af0ea6 0x2c3458a84fc83ef 0x10843fb44ef91a6 0x2c4c27744f58662) (w 0x1d4c0fb84f5161a 0x7de1fd86f70b5e 0xfee47684c70669 0x211426a8979034d)) (q (w 0x81c33144f58a26 0x16bc37742079762 0x16bc31d45ff8e56 0x292418f47f78c4e) (w 0x215e2cb83f09097 0x215c5ae85af0d75 0x13cc42586bb8bfe 0x105c205845d0ada)))) (q (q (q (w 0xce4268484b89ae 0x13462ca8857105e 0x134436d8a810e45 0x5444cd8c01059e) (w 0x27fc27989090262 0x1aec14d856d108a 0x134c26c84c11096 0x89c05484d509ae)) (q (w 0x13d41e08aef0a2a 0x10ac20b840b0b36 0x1afa27ac42707f6 0x3041fb46bb9772) (w 0x215e0c18aae9097 0xfda42cc3c107e5 0x132c179485f840e 0x279c1cc84fd063e))) (q (q (w 0x19ea1cccaa70b36 0xe6430d44cb8996 0xe0c35484388cf7 0x2e3243dc59b09fa) (w 0x19ec43d821d0732 0x132c26b8aa70a52 0x19ee103812c8733 0x132c1cc884f0d21)) (q (w 0x1304294890902a2 0x19e21ccc13109b2 0x14a62cd871d18ea 0x16bc3338abd13cd) (w 0xe642ff87f70a52 0x234c42289ff0262 0x166c26b84d90982 0x109c1fd842b082e)))))))) (q (q (q (q (q (q (w 0x2c3427a85670ac6 0xfee19c83968733 0x130638e85af0dd9 0x13d633c85af0ccd) (w 0x1a461cc84210889 0x149c34884f10ad5 0xe660fb83990842 0xe42348c52711f9)) (q (w 0xce41fc484f86ce 0x221605b812c90f7 0x1b22444c59b0259 0x1c86390866f0eea) (w 0x18b430d87750c45 0x111419989708eeb 0x224e26984d7161a 0x93466284b90d75))) (q (q (w 0xc6c18c856d0926 0x2a9c18084fd03e6 0x134218dc59b011a 0x81c1f6895d044e) (w 0x13fc2ba8b7d025a 0x165c1fb43ed8b36 0x25741248b5a8927 0x81c1f684928973)) (q (w 0x6c27f85750972 0x15a4279831f0972 0x5446008aa70636 0xed44848c810262) (w 0x105c4fd8a110706 0x234449840b0842 0x135426c85751092 0x13fc2cd84d709a6)))) (q (q (q (w 0xe4a18dc3010732 0x124e21983ed86ce 0x194433786410dbd 0xce41fb44b98c62) (w 0x4b2279c59709a3 0x2fdc305456980ce 0x227642d866e8aeb 0x1a92450c59b03cd)) (q (w 0xa94452cb470b5a 0x138c24d48c38556 0x2ea246ec56d084e 0x111a475c25909c2) (w 0x23d63f48be1083e 0x1bda485cc190cad 0x107c50f85731806 0x13543a587e917c2))) (q (q (w 0x138c35c88f50262 0x1ef2486c2591752 0x4c45ce890d08ea 0x169427186b911ea) (w 0x23ac38c82591752 0x11d63f48be1083e 0x1e7a3deccd30729 0x138c5d4479f8412)) (q (w 0x1d43b648f584b2 0x23ac38c88f50d72 0x11d431b813b017a 0xac247ac259173a) (w 0x4e409642b184a6 0x55c223490d80d2 0x23d647a86f71233 0x184a48dc4e30119))))) (q (q (q (q (w 0x2f843f4841711ea 0x23ac38c85a5121a 0x18dc12c8b9d017a 0x256c410447588ea) (w 0x2b0426489b309aa 0x105c24f87ed052a 0x11d436784d51042 0x234c1e289888fd3)) (q (w 0x105c3f48a190762 0x152c41f84d51042 0xe7a1d8c4d50e7a 0xeb420e895907b6) (w 0x256c27084170762 0xeb607f8128873f 0x1ae23f4c2031235 0x266c2718c87149a))) (q (q (w 0x11d4367829b0b4a 0x20fe220891a8fdb 0xe521cfc39f1929 0x1d2c56183ef87de) (w 0xe7c38c80750762 0x288c31b48eb8cea 0x1c6409888eb02a6 0x23d63938675073e)) (q (w 0x3e41f18b030899 0x10ac60388cf016e 0x169451186370542 0xe7c38c84750d9e) (w 0x3e647a87270cea 0x4ec09b890b0c6d 0x23aa07cc67501f2 0x1c9c07c8613027a)))) (q (q (q (w 0x4c422340f98cea 0x23ae20b844687c7 0x11c0f348f581f2 0x101c2df83371786) (w 0x1db405b80bb0172 0x3ea023c0750b4a 0xe45988479016a 0xa840a9879b080e)) (q (w 0x11c31b842d01aa 0xe7c38c869d0e12 0x15441d8874b0402 0x27dc231855307ce) (w 0xf8c23a86cf141a 0x256c47a8675082e 0x72c188403981f2 0xa1414585c1002e))) (q (q (w 0x18dc2e982010626 0xf8c47a80390296 0x3e41f384170aa2 0x16942cb869d0e66) (w 0xec43a5855308ea 0x2dc40e401788c6 0xa54599856e8073 0x169400b891a808f)) (q (w 0x1fa462287ec802f 0x1fe3a585a500fe 0x17a40f9817b17ad 0x184c0ab8a45064a) (w 0x1ae403a829b00fe 0x11d436786f709c6 0xe7c38c83b1002e 0x75c560407f8cea)))))) (q (q (q (q (q (w 0x55c5928a45064a 0xe413a40b58536 0xe603a81e902f6 0x2d430987e90272) (w 0xa6c27186b900fe 0xec43a5839f0e32 0x1bdc3fa86370b4a 0x19d423a86cf002e)) (q (w 0x2dcc02d849a802f 0xec4591829b088a 0x11d43678821082e 0x7cc01c861280b7) (w 0x29144cd813102ae 0xa6c38c86750b4a 0x11d4367805b0d72 0x184a03fc017073e))) (q (q (w 0x111405a83a508ca 0x1ae403a807f04ae 0x16942cb897700b6 0x1d2c23a86cf0b3a) (w 0xe7c38c86750762 0x5c41084170e7a 0x1194581861280b7 0x11141aa83a507b6)) (q (w 0x16942cb856f0ae6 0x1cf41d8874b0b3a 0x1d400b8821082e 0x1fe33a839f0e32) (w 0x80403f82790619 0x1bdc1d8874b0b2e 0x18da03fc2cf00b6 0x11d436782a1179e)))) (q (q (q (w 0x1bdc2d285970cea 0x2d613c82cf00b6 0x11141ad87d30935 0x1fc04680b50ae6) (w 0xec423a86cf0b4a 0x1fe00b8821082e 0x22dc19a83870b21 0xd541ed895b16e6)) (q (w 0xe7c1d8856f0ae6 0x1fc00b8821082e 0x184c05b87a280ff 0x184a05ac3bb0f16) (w 0x25641ed8b030ece 0x4ec4ad80b51312 0x1fc13c82a10c6e 0x5c410805b0dee))) (q (q (w 0x165c33a839f0e32 0x1d2c23a86cf0b4a 0x259c1df40178762 0xd0c26a84450b22) (w 0x10644008753067e 0x195c0ac82e101aa 0xadc05686f71942 0x11d43678597002e)) (q (w 0x4f43b1405b859e 0x169431b828f1236 0x2b437b8ca10ea2 0x11d43678597002e) (w 0x138c650407f8cea 0x2a3c35c40b5802e 0x1fc0a5805b016a 0x1bdc653813d0b4a))))) (q (q (q (q (w 0x1b3c2cb8017015a 0x1ae202dc67508ea 0x4f465084e3178a 0x1bdc31b828f0cea) (w 0x11d43678597015a 0x58400b8ca70ea2 0x16e00b82b700b6 0x5c15b815302c1)) (q (w 0x1354650405b80b6 0x2b2c48d407f802e 0x19d409d8ca10b4a 0x165c05686f7051e) (w 0x5c3a884750d9e 0x1fc3a5805b0c6e 0x16e06c86b2802f 0x37203fc4d90119))) (q (q (w 0x299205ac007001a 0x24c0218019033e 0x4b409581e903ce 0x2e618983110486) (w 0x5c13540bb80ea 0x4544418ac081f3 0x2b0208ac2e705c6 0x4ba0cfc2a90546)) (q (w 0x16c413541cb80c6 0xc1c03a812e8487 0x179c38c8beb0d72 0x6c456042858262) (w 0x3fc14282e3022a 0xbc2f141158262 0x8ec0d280ab0cbe 0x15c04282e31582)))) (q (q (w 0xf841ec81190236 0x1c9c20584491606 0x16c405686cf1156 0x4c422388450ea2) (w 0x37c41481151362 0x1c9c05f85b1015a 0x1d4431b86751156 0x26c40988447108a)) (w 0x5f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,16241320050),(13,14362787926),(14,62870636630567371377090700),(15,8486204891527316242454),(18,1139543761196081361),(19,118761685377159),(22,4169446089253156413457),(23,40213061835632480410205859727411126305),(28,3732416477004858357039596285714449),(29,1040449725315375251),(32,14362869846),(35,1121515066753458342),(37,1135043458492719232),(39,516155),(42,5718846481307531468817),(44,9335169523211801649352),(45,972895730905047175),(48,117657945194519),(54,122406174417886809864421391),(56,117660629778465),(60,139103925969053),(63,16173744174),(64,869295345544462493),(68,133606367994062),(69,75264118746180303356870790),(70,11677450286),(71,136904902893778),(76,6641602578033477296143),(77,1139528364207513686),(86,136352395354240),(90,117657945956491),(92,174241188552267789527897747155278956322830),(93,174241188815941591162658911482925356941343),(103,6752197464743073595478),(111,117659959230615),(112,391843406298734606),(115,16308740243),(124,1089941486756053054),(126,73148645865541830137208863),(129,1139547611231772854),(142,9298244486774964691100),(146,8966158070098450612428),(147,70728875764928901967896602),(148,279240771163602966),(149,279240771163602958),(150,279240771163570190),(151,279240221072211982),(161,85771571175457),(164,106115490029721),(166,3947959048583220944913),(175,2028404386284037923462673126735878),(176,14429716633),(177,9187347844052834156712),(178,98967590625448),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,133056813514957),(183,95117554827398),(184,972895731106586825),(188,355820107844632593),(191,117658281451606),(194,10846928735012546469894),(195,10847144912192706764806),(200,1040432681274720431),(202,574474002033400409435051335854),(203,69520355895311878990446726),(204,1053957225595887754),(207,8929093428119875035250),(211,15705358563),(218,596758433233548811791408177292),(223,10994736881380184383498),(224,106113676853264),(225,9335147007963584667855),(226,95669055742090),(227,128654404575370),(229,644048833655029782),(230,70376462540859),(231,98967926169768),(237,8855504605810728960144),(240,116010692018355),(247,1253521),(250,1139547061408506009),(251,1121529364296507506),(252,16174547089),(253,1040450275608535247),(254,9003105606936741445811),(258,75264524470952838343073969),(259,117659959230487),(273,132505178210457),(276,1089998668676251814),(277,5132048864038181086215699833528475),(280,11289668611578937106450),(281,11289920813158069854226),(284,100067639189650),(285,133053122248883),(286,128656954998923),(287,16712081568),(289,549505682912452670),(290,4464621008332886638617),(293,1139544859029700764),(296,4612194960923368480800),(298,702645109116059681),(301,38690090632502035968614432),(303,851243555451494426),(304,75264635322574957832405161),(305,623997044361407791257462661287),(309,70376932425790),(317,139104530112700),(320,9150404801458388541468),(324,106115490054289),(339,599218596354145338991917260814),(342,136902151209113),(344,9039769388963176186008),(346,118211661652119),(348,70376663900219),(354,270248416591036442),(355,76473745663680668939780273),(356,129200602669086),(357,1090001417723887828),(358,626472924366146514227314466984),(360,9335174030660927668412),(364,13892542494),(365,562982392705753130),(366,133054732394574),(374,1139514620849135674),(378,4722659249284574347289),(379,139104932503731),(382,118761484574880),(383,133055269232670),(384,139104932995265),(389,115462547013771),(390,4722659249834531618863),(397,136905372475521),(398,1139516820207960209),(413,1139547609419407541),(418,7600743148397011410975),(426,8597218685024632193230),(427,515043206896254624415253381260),(428,9150449851754151936057),(430,959370085461631116),(432,138555110064257),(437,1486246156249423882),(439,8486470661088258187398),(445,8486322008206566809616),(447,1139544310817661106),(453,702640711069343775),(456,43985767317574),(457,43985767317518),(458,43985767284750),(459,43435675926542),(460,136905371951218),(462,1116998273120706712),(464,75264598469620857803808968),(469,116562259992721),(470,698092029250625558),(471,3800308532600855978026),(481,1522279351851835410),(485,9297807599670978142223),(497,1769505),(500,1094492920978464918),(501,5940558700310574850079),(502,111605799575566),(503,35968753227335446456164366),(504,531473140380483654),(505,531473140380483606),(506,1117019165250478158),(507,531473140380385302),(508,531472590289027094),(509,463918595677175822),(511,1053937973537783822),(520,136903762043084),(521,119311441690777),(526,14228791503),(530,136903761952921),(541,75264635363083714307678358),(542,3800421135787424604191),(543,105563586494497),(544,4722875425365692899360),(551,68727396507707),(553,136355885244595),(554,12416393279),(556,16242262243),(557,16242229475),(558,101717040849042),(559,130307833077937),(560,1053968768924016763),(562,21270122666335881140438523609698410510),(563,1094498968694874259),(564,9335147005214604058805),(565,16174522513),(568,75264635376620353927921863),(575,8523418197380820164758),(576,1121528811319795872),(580,1139516820946133137),(581,131953140301902),(582,9298028311793626349729),(585,115454090272782),(591,1121528812863414441),(596,1117019164310954048),(597,15906685155),(601,1080970024246444111),(603,70376932425787),(604,1035913686403563607),(606,3210089283434741751825),(608,1135020368680984654),(613,8892375593004522021037),(616,4353895520541424082966),(631,9335174030110970511536),(633,4759723890163034218518),(634,138551351058462),(635,4243215040154167599151),(636,391843406298734618),(642,1094503367748239538),(643,7785075503138941591602),(655,12416606359),(656,614088988066012514936873771034),(657,1089998116370178217),(660,623984044239360277154424422425),(666,8486331036855090684078),(667,138554572800129),(668,1080992561818869790),(669,13960224925),(684,806203161198420015),(685,1121515067424448672),(688,73148498539319109830754438),(692,2287607951916737413137),(696,1116991675178483832),(698,963849490866233359),(699,16913416315),(702,138554707361915),(705,14610379820359375208506),(710,1139547611231781052),(713,517946946456313882),(716,1117024664419229808),(719,118760745934993),(721,1117005970171502670),(723,136355549544577),(724,8966135552100313743542),(731,1117024662808698958),(732,14647012050793696149510),(733,14315123789751604543522),(734,14942159955973048975366),(738,14499591230488700059682),(739,3187043),(740,16309215434),(741,13892796555),(742,3219763),(747,950307905725718559),(748,80273610948638),(750,1035908187906162790),(752,12507189738243388162054),(753,1089951383434608754),(754,1080944184179867760),(755,13893116049),(756,103916131229862),(757,117655663566870),(758,702641815480746012),(759,1116972981198831736),(760,1053922586415644778),(761,62265435778899377228595232),(762,1117024664687747178),(763,136355549028382),(767,1135024766727495766),(768,1121523863249158325),(783,684627416971264024),(800,391845605254864921),(801,1040449725516931207),(814,16980025523),(816,13960315033),(829,64684246648806721492082702),(831,819735405792378934),(833,80273610948666),(835,1117024664419311718),(838,9150233649832362909775),(839,4722659249833927499793),(840,1121529912375287977),(841,8966176092193541439688),(842,950316152130297935),(843,8855301932278463569979),(845,75264635336085756714516649),(847,138555109671041),(849,98968060395688),(850,1135006073687965820),(852,698092029250625550),(855,116009685147786),(856,16913350779),(858,14228775072),(861,8486322008207305080879),(862,14094327955),(867,8855473083357954695207),(911,34760565381070958293868591),(912,8486466144289054720050),(939,133605160050886),(940,1080969473349263407),(941,64878166204483),(942,119311240405195),(943,544997684231815238),(944,2287612463763440263185),(946,4353895526037841174575),(947,38689795484596856347164689),(948,139104932602037),(949,38690090632502035163119641),(950,292751570045681678),(951,576527830633734206),(952,8855491110952751194142),(953,15772303567),(954,7896026202246511738904),(955,247715023881977881),(956,55617339760076063580045335),(957,136354878636151),(958,1121529914053157077),(959,136353804632183),(960,136354878374007),(961,16241352734),(962,4169243409676597714961),(963,85772108693537),(964,1135043461982617785),(965,118211527385238),(966,216198623187427342),(967,1139516820946280621),(968,9298194954321861992519),(969,2914864812663677116442),(970,2287643980713756401678),(971,1080959577744744497),(972,1310874),(973,1121523864993988761),(974,1139547611231568050),(975,38689795484595755224915985),(976,851266649557827642),(977,2914878315216154837009),(978,55314591967526261657600136),(979,4722659249834732945440),(980,1085473625350676640),(981,132505177284623),(982,833229156942012438),(983,864771402066083904),(984,9298028309044847181980),(985,13892845721),(986,139101174341792),(987,13893214362),(988,1089970077414260859),(989,23878572581377886361215001),(990,7969961757748177854478),(991,450653698544249363225538453530),(992,119311240413344),(993,1135043459901522039),(994,1135043456009175090),(995,9335174031206992150696),(996,869290946961080477),(997,1139516820342284448),(998,9150639020530688024665),(999,1040432131183337622),(1000,8523265060698026549423),(1002,136353804116026),(1003,136353804115998),(1004,119309226680439),(1005,136347428249630),(1006,1139547611231617208),(1007,864795044720509084),(1008,76473745663680668939722921),(1009,1117025761380720704),(1010,1139547611231699122),(1011,138547123134494),(1012,1040393640490704913),(1013,136352327802910),(1015,1117010363989803073),(1016,1135022013384884302),(1017,136355683680375),(1018,136902151168153),(1019,1135012669415235608),(1020,1139543209829310624),(1021,1135039057694302232),(1022,136904768676024),(1023,265729972281516054),(1025,563014832191529022),(1026,14094557323),(1027,576523981403512894),(1028,1425454),(1029,516143),(1030,1425471),(1031,16912441374),(1032,1134992872366907451),(1033,614090802930859809133275840656),(1034,265742616665235481),(1035,1116992773347090489),(1036,70377133752379),(1037,292759816382890001),(1038,2914864804417272725521),(1039,133056343007334),(1040,133056343752823),(1041,126454307012635),(1042,549504033309073470),(1043,133605830877331),(1045,8855401011472950493216),(1046,126458199982199),(1047,8486466129998759378976),(1048,131949650665584),(1049,797171222059499534),(1050,58337607492787600865181710),(1051,265729422391451670),(1052,3947882487389488463886),(1053,7600761145750876053526),(1054,16711418009),(1055,69820188958170200666505248),(1056,2287661995112265916430),(1057,9039481125597648617532),(1058,16711885004),(1059,4538191809097368862745),(1060,16711688345),(1061,4353827965996116664345),(1062,133057014095984),(1063,111605799575622),(1064,1117021362126258219),(1065,35667111987164711735386134),(1066,4722911482202070376473),(1067,4353895502396998934550),(1068,950324398467506198),(1069,3800308532600788828174),(1070,3800308532600855977998),(1071,64684246648837511576215622),(1072,927841582420713487),(1073,9039454100151123853362),(1074,38688024583653332080656413),(1075,8929151952371149299727),(1076,100063947743286),(1077,864757652734271518),(1078,4169243409676597600270),(1079,136355683197048),(1080,4353683833214512390169),(1081,4464643520833666670617),(1082,869295894897729693),(1083,98967590600871),(1084,5571448169104933314598),(1085,4353895519991332724758),(1086,16980476085),(1087,1139547061408858324),(1088,1103514963975757970),(1090,680077630741143566),(1091,864786796167815192),(1092,580981946197393422),(1093,16175005903),(1094,14228750496),(1095,1859759),(1096,133605830647955),(1097,16712081624),(1098,386283236751202113364898873368),(1099,4169175850733646520334),(1100,134704738697416),(1101,119311441715403),(1102,69515522271830138377453582),(1103,7084252354570109820987),(1104,580990743364321294),(1105,864749956622573611),(1106,9298239976027773534337),(1107,7121168354119737008158),(1108,14094131339),(1109,14564384972),(1110,968390482010407111),(1111,1135020364050055227),(1112,38690090871222506590363704),(1113,936862535503896711),(1114,864795044385005724),(1115,623997044361407791259610415304),(1116,968389382498336903),(1117,828762946549137542),(1118,972895731240755350),(1119,12013748371),(1120,8966153565948462940294),(1121,76171514195240371220742273),(1122,9039481123398356762680),(1123,601702334265841999153923293240),(1124,106115020226720),(1125,3947959048583220944927),(1126,100616656593031),(1127,2914864812663677116438),(1128,74960522106096258303393944),(1129,16174973137),(1130,1135020364049801231),(1131,1117010369090683032),(1132,76473413581742299393097900),(1133,14228742304),(1134,75264635363101856316645544),(1135,8928926776787827171359),(1136,106115221528736),(1137,1646752),(1138,1139547061408858329),(1139,562985691509030944),(1140,136905506873549),(1141,16711868576),(1142,139104933011692),(1143,9297843626821280489496),(1144,133605160050838),(1145,15772262554),(1147,4722659249284238778385),(1148,553978492321464352),(1149,1121530462063894697),(1150,136905573990569),(1151,118211594494102),(1152,6715398548333900587023),(1153,553960348433203222),(1154,98416760938634),(1155,3210012709596625584153),(1156,13758898321),(1157,1089955232194904092),(1158,2914864803867114258449),(1159,136903627784342),(1160,128656954998988),(1161,7600923328665922953231),(1162,4464404833902378024992),(1163,1080982672120594589),(1164,14497095825),(1165,15502655534),(1166,563012083009732682),(1167,14564294809),(1168,2914864804417272758289),(1171,1892415),(1175,136903761993935),(1177,1035925232752582790),(1179,1139544311555858642),(1180,4353697344013394558998),(1182,12215238719),(1183,16711778464),(1184,13893116057),(1185,9187577559523492823249),(1187,1654811),(1188,1139547061408858272),(1189,118761685926023),(1192,15906726098),(1193,1085473625686220960),(1194,1139516821214765232),(1195,8486475169637500305608),(1197,16711868624),(1198,8486331036855090659496),(1200,15906521293),(1201,614427),(1202,679963),(1203,15906570445),(1204,1121529913046130869),(1205,139104529907893),(1206,16174932128),(1211,1121530462130938039),(1212,15772303565),(1213,1080992019110232231),(1214,15771869323),(1215,1085473625417711761),(1217,9298276039463033012434),(1218,544999334170386520),(1221,544983389170819097),(1222,1121530461929537689),(1227,819754099772031030),(1228,139103992914077),(1229,1121502422705299632),(1231,38690090632502035968426009),(1234,1139544862251368652),(1235,133605831155925),(1236,136354877857850),(1237,139102516641946),(1238,282281160218219458583758716934),(1239,13959930001),(1240,13758603409),(1241,1139547611097563345),(1242,118761685827607),(1243,3210026236888182112281),(1244,8597223194669492920498),(1245,486447590205251631),(1247,139104597450957),(1250,8486475169637701632200),(1252,810742502202146832),(1253,1121523865061089449),(1255,1654931),(1258,3210012709046534217745),(1259,132505245696204),(1260,1139544311555875029),(1261,72542670448848202592682128),(1263,128657222754390),(1264,134702188298408),(1265,13892845713),(1266,1139547610761756872),(1267,3210012709596625575950),(1268,1139547061408899277),(1269,76473229078266168074403995),(1270,9335174029561348923596),(1271,1720347),(1272,106115020071065),(1273,1094493471136735379),(1274,103915527168138),(1277,133055269994698),(1278,133056679297229),(1279,16174973088),(1280,139104597057717),(1282,16174997664),(1283,9335174029561080512725),(1287,73148646126795141430788234),(1288,8929278091650200617164),(1290,945803754194862111),(1291,1121502421899804825),(1293,4501275802401184669725),(1294,1139539912569716924),(1296,1090000867967975594),(1297,3210089279036695240729),(1299,1089972277175812262),(1300,113809990819985),(1301,138554572234864),(1302,16980541613),(1303,1139547611231625431),(1304,810742502202335366),(1306,1769553),(1308,9335169527061300281544),(1309,134705946730703),(1310,9335174029561348849864),(1311,133055269953741),(1312,16979992749),(1313,4612194960923368357905),(1314,1121502422705299616),(1315,1121529913046376658),(1316,103916064104594),(1317,106994436554917855330123818),(1318,752135225852944398),(1319,1139547609419653304),(1320,136905439781066),(1322,4501487493026295537711),(1324,98416425255046),(1325,1094498968359321746),(1326,8486470663288824971398),(1328,133605831139506),(1329,133605831139509),(1331,1094498968694866066),(1332,508942495175229454),(1333,1040432681274695830),(1336,76473561182725833286451372),(1338,73148498413213370851410054),(1340,1080943079298834479),(1341,3800421136337515962385),(1342,1117025762320244814),(1346,14094532783),(1349,133604354621594),(1352,136903761977504),(1353,16711803040),(1355,1035947225669755014),(1358,139104597401805),(1359,9335174031210683580598),(1360,7600707110803429654554),(1362,79170139185167),(1363,113259361722383),(1366,8855491110951476633678),(1368,396364601467789343),(1369,1703969),(1371,131951865233435),(1374,927847080649941007),(1375,8929021365024385925136),(1376,1089970077414260850),(1378,7121253958802984001682),(1379,98967590600762),(1380,98967590600734),(1381,508942495779250208),(1382,12214329375),(1383,1491007),(1385,864790096045736000),(1387,9298276039463032791218),(1388,833262149740863630),(1391,75264598406562216347639958),(1392,139104932790453),(1393,923341288442667156),(1394,73450730012249808406995078),(1395,968374537145409671),(1396,1121502422503882887),(1397,130306692276427),(1400,8486321992267675230262),(1401,133055269265494),(1403,1121502421899878560),(1405,1310809),(1406,7969961829223346929810),(1408,15503015966),(1409,14228791441),(1410,1080992019110371495),(1411,9187577558973266985127),(1412,1085399948943777822),(1413,111610900471954),(1414,16175005908),(1415,16174071838),(1416,15704481907),(1420,139104596959389),(1421,1121502422369714342),(1422,128106997809320),(1423,8892199938323725557814),(1425,1121523865061171383),(1426,869295344739156113),(1427,869295345141883040),(1429,16443400371),(1432,1080981022584717456),(1435,9187451444437322227862),(1436,810742502202245148),(1437,119311441715360),(1438,118211460300960),(1440,26297051441422601822609425),(1441,136354877857822),(1442,4612235490020875821085),(1443,1080962878159519856),(1444,1121529913448792245),(1445,4353895520541424107599),(1447,8929048386624566739079),(1448,10470252679),(1449,1139516820879220912),(1450,869298094457921712),(1451,1121530461325631671),(1452,4759777943804996894770),(1453,73148498417721920294600872),(1455,101167351849095),(1456,1974335),(1457,75264635363083714307678375),(1458,1022435325195247754),(1459,1121502422705234089),(1460,133605160050823),(1463,139104933011644),(1464,516126),(1465,136903225057464),(1466,136904768585912),(1467,1121515614361501830),(1468,1080943078694838302),(1470,1035941169831927838),(1471,14497095833),(1473,106114684625049),(1474,797180567908302879),(1475,1121521114201645228),(1478,810742502202212376),(1479,105561371598912),(1480,1053941280395296874),(1481,927840490828922958),(1482,549472143847800858),(1483,481917598943272974),(1485,139104395690161),(1487,216198623187427345),(1488,1139547611231748280),(1489,1089990421198307537),(1490,486447588594638895),(1491,481918149437243418),(1493,963853886832238615),(1495,1053942371987087403),(1496,963870386016215063),(1497,126456051982451),(1498,1035926881885814886),(1499,1139516820879220896),(1501,8633724777281158995983),(1502,1053941280395296891),(1503,16309215386),(1504,133605092892873),(1505,355825057190371342),(1508,549472143847866394),(1509,57126467852216594332057647),(1510,4464621008332886630425),(1512,16242262139),(1513,7600707110802758688806),(1514,1121523315305357481),(1517,532543),(1521,4501275802401721540637),(1522,9335147007963584700620),(1526,9150688561780017922200),(1528,463918595744325646),(1529,128656685883470),(1534,1139535513248047272),(1536,623986464931924225894860177440),(1538,136355146326136),(1539,136905573728409),(1540,4611978786491987329056),(1543,15704481822),(1545,1121510117407432849),(1546,15704498299),(1548,10537345169),(1549,4612194960923368349713),(1550,23878572599384038466363409),(1551,128658296496230),(1552,70729760857329034072547342),(1554,12953297050),(1555,128655075270710),(1556,1080992560945946667),(1557,792729753094307879),(1558,106115221594269),(1559,247607957310063223079140941863),(1560,1121529912375124149),(1561,4612235490020875804698),(1562,549472143847866410),(1563,1310747),(1564,119311039062169),(1568,4501523500931586908202),(1569,720643014615588906),(1570,1080963428250927248),(1571,113253590360079),(1572,4169256928722756698144),(1573,14497251535),(1574,13892821145),(1575,8855364976073895190575),(1581,136903761567889),(1583,136903090774173),(1584,1117010369157455950),(1585,9335174031210683621558),(1587,8855139796090580492315),(1588,16912867451),(1591,11744690234),(1593,1080949682677350433),(1599,9150233644879191466009),(1600,1089990421198307488),(1602,1117024663345487984),(1603,1089975026022015142),(1604,26296424184570101287297041),(1608,1139547611231428776),(1609,9335174031208804188328),(1611,131957099815024),(1612,69521167673662056447795350),(1616,136355684073591),(1622,1135035757279698987),(1626,1117024656970113136),(1627,1080990362393010288),(1628,1089997567486255182),(1630,4501487472134567878682),(1633,76473745663680668939780263),(1634,69520355917831526730317998),(1639,8855473062466562695215),(1640,119310837670039),(1644,72544182901655031775617067),(1646,129202817450008),(1647,623997044029154702909412548764),(1648,1035937327380496551),(1651,1053968771004162154),(1653,1080990368768385136),(1654,4169428079254035619857),(1656,9150512881256066572303),(1657,463901001410535438),(1658,355810211233259542),(1659,16174547097),(1660,69520835334980020468138031),(1661,76473413397076021429518480),(1662,1094475326778867880),(1666,9150269686874108518416),(1668,76171514204247570341306537),(1671,133050571644944),(1672,83571139043352),(1673,133051108515864),(1674,128653062004760),(1676,1080970024246444060),(1678,74962256217145970110169232),(1682,4169428079254035374094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c401781f90e95 0x15e07f812e805f 0x2c0c04183e10232 0x2fc01780631566) (w 0x2b456686370e4e 0x22ac0fc874b0b62 0x26c422388450ea2 0x3e2017c6750262)) (q (w 0x15dc3a8874b0b62 0x1d2c2d880ad159a 0x111c42284890ea2 0x7e401789b10262) (w 0x19d2017c1310cea 0x18dc01786130272 0x20e59180ac805f 0x19d200ec1dd0039))) (q (q (w 0x7a2017c02f11be 0x219c5e48b95185e 0x2aca042c7090e66 0x2ae01781310446) (w 0x11241ea875d0869 0x4d432b8113015e 0x184c20c842301ee 0xbc10d8b7f035a)) (q (w 0x4c419083250cea 0x4d40f78612815f 0x2b0417180f78cae 0xc9419081d7015e) (w 0x2be33a802f0262 0x2b8c30981350cad 0x67c0988315042e 0x45601780f3123e)))) (q (q (q (w 0x45419182e701ed 0x2bc0cf86750262 0x2be0988447005e 0x19c32b8057022d) (w 0x76435c8613026a 0x19d418a820b042e 0x3a40cf8455016e 0x15e0178131015e)) (q (w 0x4d430981cb010d 0xb9c37286570202 0x3c402b832303ba 0xbc0988455033e) (w 0x15e05780b70cea 0x3f403a84dd0e31 0x1b943a98101025e 0x1ae4560830705ca))) (q (q (w 0x4d43098abf0436 0x2dc33a83090cae 0xc9419081d7015e 0x212074c13100ae) (w 0xea41c4811901fe 0x1ae405686cf0892 0x16b4215891f01d6 0x1d4c0278b7f041e)) (q (w 0xbac37285771582 0x75c0748c1913e2 0xc9419081f3059e 0xbc09880af00ae) (w 0x242a017c0ab0e96 0xbc37b8675026e 0x184c09e867480af 0x15e01786f700ae))))) (q (q (q (q (w 0x15c31b813b0ce9 0x1c9a017c02f0dee 0x108c2078637120e 0x10dc07f86750b42) (w 0xfca02bc3d9005e 0x18dc05f89d512ca 0x11240a7814b0c26 0x168420580170e4e)) (q (w 0x21602b875d0cea 0x22ac20b838311c9 0x2be122874a8157 0x22aa055c0ab0109) (w 0x214055857d06e2 0x134c0578636810b 0x1eec38c40ab8826 0x18dc05684dd0d9e))) (q (q (w 0x1ae426184130822 0xbc17584df0b22 0x15dc33a85a10b2a 0x15c04289fb17a2) (w 0x10440558750815f 0x2ac2618a208157 0x137c5e886b9038a 0x27ec05786f71332)) (q (w 0x15c042857717a2 0x25f45e84057805e 0xbe4412405780ae 0x130c1158590810b) (w 0x10cc21c83c5066a 0x2be03a8bc28157 0x1684100802f0175 0x1ccc384869d0b2a)))) (q (q (q (w 0x3ae3fa804a81d3 0xe42078c80b0f09 0x4e431340f7874a 0x4561d3839481fb) (w 0x111208bc04f0da9 0x46e1ec858b09da 0x2420cfca2f0fb9 0x4a2048c1d703ba)) (q (w 0x166c60041a58262 0x135c2158417035b 0xed422489b10262 0x6c629b869f108a) (w 0x2320e5c4d70a6d 0x5042cd84d90a52 0x10ac3fb81b10cb6 0x105c2ff85370df6))) (q (q (w 0x1aaa0a0c1cb0d3e 0x16bc4f3807509b2 0x4c426b84c10282 0x10ac3fb83b50892) (w 0x1a7c42284170bfe 0x50627a859b0a6e 0x224a0d8c84f0865 0x50634f85370282)) (q (w 0x281a0e5c59b1039 0x135c2d3814109c2 0x88e20b81d99896 0x88c115c4d70b4d) (w 0x1b9c2d986d48447 0x1bdc2d98750850b 0x2d1c2da8ad28517 0x109c2d342a3849e)))))) (q (q (q (q (q (w 0x1d1c2d986f28553 0x15c42d98ad2856f 0xb9e088815885c7 0xdb426b88450b4d) (w 0xb9c5b742f983b2 0x10e420e89fb0892 0x88c2d3842b0842 0x135c17c814103b2)) (q (w 0x19cc2da866683b3 0x18d42da86268447 0xbe607f87b685cf 0xcfe37785b50e49) (w 0xb9c19f82f9120d 0x108426b83350446 0x54c1158417084e 0x166c22284490262))) (q (q (w 0xecc0ec422b83b2 0xbe63f786ee83b3 0x217a0ecc1d90455 0xf644eb422b8b2e) (w 0x7de0fb828a872b 0xf641da81d913ad 0xccc1ca428b91a6 0x205c1ac439f83b2)) (q (w 0x7644558a1086b3 0x1b442d986c08763 0x27a426983b087c3 0x28421d8c39f0282) (w 0xec420b839f03b2 0x1a8c0d18c86885b 0x8ac21ac1d70a6a 0x159c2b184ef0856)))) (q (q (q (w 0x21f42c884d9137e 0x10b40a084d5098e 0x102c1cf83b1082e 0x13dc36c422b8672) (w 0x1bb431586c504fa 0x8ac2cd808d03b2 0x13542b38041086a 0x26fc2b184ef03ee)) (q (w 0x131c43e859109b2 0x105c2158141085a 0x1c82115c39f0762 0x1b7c364822f04fa) (w 0x1bc431881a3144e 0x13bc0eb822b176a 0x21f42c885630ace 0x10b426a84c7137e))) (q (q (w 0x105c0fb839f0282 0x7de26983b10856 0x2efc115c11105e1 0xa2c224839f085e) (w 0x5cc0a0859110fa 0x13fc1cc8463093a 0x13ca13ec35f03ee 0x1fac13a83e10196)) (q (w 0x9f420c80ef05f2 0x118c24e81b30352 0xe640ec85a30816 0xa2c22481f709fe) (w 0x16cc37841b386be 0x6cc26a827d8e7e 0x6ce0fb84ff0732 0x244c13e885d07c1))))) (q (q (q (q (w 0x75c171821f03b2 0x2340a0887d0b22 0x13f40f9859b09b2 0xe6414581b309aa) (w 0x1faa13ec1f709fe 0x9f413a80b7025a 0x6ac0d184490262 0xb8c10f81d91226)) (q (w 0x13fc1cc859103ae 0x13f40a081f710fa 0xa2c0d984d9011a 0x279c3f5427d8b36) (w 0x7cc5cb8284873f 0x16cc678859b011a 0x234171821f04fa 0x6cc27e84d903ae))) (q (q (w 0x7642cd887d0b22 0xe6415b828b0282 0x1faa0d9c1f709fe 0x87e0ec85a300ea) (w 0x1124098859b073d 0x18e445582f90516 0x13fc1cc821f123e 0x5040d984c703ee)) (q (w 0xe7a10fc59b011a 0x87c2d98627157a 0x4c40ec859b011a 0xbe448f828b0892) (w 0x5040d984c71156 0x13640fb84ff0732 0x4ec51141b389a6 0x87e42c896083ef)))) (q (q (q (w 0x10ac17380bf10b1 0x102c20b833f0446 0x88a13ec5a70b2e 0x166c21b80ff120e) (w 0x4c421582e7067e 0x169c20b84211902 0x9f60d9827d0366 0x87a142c46f034d)) (q (w 0x9f44768223017e 0x105c19f840b0b2e 0x108419a842b05ce 0x5040d982a90b4e) (w 0x1bb42da87168367 0x53c223421f83b2 0x181c034839284fb 0x11141b383a51606))) (q (q (w 0x23f4151428b8366 0x14bc4d58a2d0ade 0x10e42d381b30516 0x166c09442a38282) (w 0x3fc0d984470262 0xa2c4fd42a98546 0x7bc1508b310fba 0x2fc06586270d82)) (q (w 0x169c0ec833f0552 0xa2e0d98141088a 0xf1458189210c0d 0x4c4222859b0866) (w 0xa8c07f81b3088e 0x27c3d742a98516 0x14c21884051296 0x6cc151828b0552))))))) (q (q (q (q (q (q (w 0x137c046428b8446 0x15602a84388547 0x88c02a806907d9 0x111c09883a50b36) (w 0x16d42228b030c22 0x15ba02ac1b30516 0x14bc2c78a2d0fbe 0x7640a08055122e)) (q (w 0x15aa02ac5a70366 0x16cc303422386aa 0x4c4354428b8c2a 0x6cc223859b0fd6) (w 0xaa41f684388553 0xaa60d98445074a 0x1a414583bd0889 0x1540d987eb0552))) (q (q (w 0x14bc4a189e48517 0x111458683b50772 0xa2c02a81b30282 0x5044d9844480ab) (w 0x87c0ec85a30366 0x87c22284ed00aa 0x4aa02ac1b300aa 0x154135414180ce)) (q (w 0x7661d684368367 0x9aa10fcbdb022d 0x2572145c04f0afe 0x4ec42342a98aca) (w 0xb8e2d6871c856f 0x1862040c1510101 0x55c0aa85fb1682 0x16ac02542e78262)))) (q (q (q (w 0x1cac192829b0e52 0x10400d809b0442 0x3ac316404b8262 0x16b4326801b0266) (w 0x26c33687250e56 0x1c4025813102fe 0x16c4056801a8097 0x108c39489ff0e4a)) (q (w 0x1bbc22381310856 0x182c098866d027a 0x4e433640718096 0x12c30580710c5a) (w 0xcc06887a48097 0x1c612786008067 0x15ca04dc2a51691 0x1a42075c56b0562))) (q (q (w 0x16b4135417f934e 0xbe6214859e8563 0x11142c7852f0839 0x2424044888c867f) (w 0x33da1cfc5e702ae 0x1f9c33b43ad8296 0x180c60e86448763 0x55c0a8866307c3)) (q (w 0x13c35f43ed8262 0x7ac66c8a78885b 0xd64187443583d2 0x11be18481b288ab) (w 0x19c034848b0d6d 0x11d60ab86730c22 0x11e61d280550892 0x12262cd80bf1219))))) (q (q (q (q (w 0x1122245c8e100a9 0x2adc09544c1874a 0x16620a805889db 0x11e4098812b0ce5) (w 0x13040a88ab70b36 0x2c2c21b447980aa 0x4dc43244ef8866 0xa6c05644f397b6)) (q (w 0x13de09d812c89eb 0x14a606b80d90bc9 0x2de229bc549096d 0x212a2a8c1e7025a) (w 0x128c3824563881a 0x11ba251c329065a 0xe643a8446f802e 0x15f62d685ab0e96))) (q (q (w 0x1e9a2cfc1010251 0x165403a81e7057a 0xc161828b708b47 0x169602782010b45) (w 0xd044da802f1205 0x15c1ed8881066a 0x3fc33a8433139e 0x2f4451084c30872)) (q (w 0x1ae4074871880af 0x12fc3a584df09ba 0x163c17586f71442 0x178c33a8bd100ae) (w 0x137c0e24057939e 0x15c5e8899901d3 0x164417586f680af 0x137c35c84ad0b4a)))) (q (q (q (w 0xdd438c86e5005e 0x19d45e884d30e96 0xce40d8405780ae 0xf7c25f89168363) (w 0x2f442c785911476 0x10e20e2cbd1143a 0x344a2d3cbd1095a 0x22ac48f8af3136e)) (q (w 0xccc2d0843107ca 0xf962d3878301fe 0xf9421983d9088d 0x16242d381130222) (w 0x162a1f2c5850f42 0x4444a445a787b6 0x16be19983e513ca 0xf942d785a7086d))) (q (q (w 0xf9602b857f038a 0x130c1b880e91441 0x71417783e5066a 0x44447140e997a2) (w 0x27407d41c581d2 0xabc3cd83d50146 0xcc41978037084a 0x109c4e54037892e)) (q (w 0xdc68982b70d7e 0xcc42bf887f092e 0x16143d082cf01d2 0x15fc0e2843705da) (w 0xde2c8878300ae 0x276074814b11c5 0x343c36a82090ed5 0x238c0a7813102a2)))))) (q (q (q (q (q (w 0x1654437809d1a26 0x12fc37180e90b42 0xdc02b857f17a2 0x1e0c1f586be81f7) (w 0x211419f89cb0db2 0x1ee424b832f11c6 0x26642c480fb0a62 0x15fc5e8803701d2)) (q (w 0x267c43740fb80ae 0x4ec2d0859511f6 0x1e8417682cb1a26 0x3a41988585059e) (w 0x15c2bf8bd1006e 0x3ec2c7809d01f6 0x165405d40378f06 0x34406740578b42))) (q (q (w 0x16542808854813b 0x16d409e879e8177 0x105c60380dc819f 0x3ee183812c81d3) (w 0x15ba0e2c82104d5 0x53c49f40e981d2 0xbfc13542b79362 0x10744978a068597)) (q (w 0x76605b81d885db 0x183217fc421149d 0x154378866f0d1e 0x196c4208678867f) (w 0x328413543e58dd2 0x1b7c2bd874087d7 0x68c3f08a26884b 0x169e553878c8a03)))) (q (q (q (w 0xc922d7c14f1825 0x2032109c1570426 0xac22dfc04f18de 0x297438e870f0a96) (w 0x31a427287170e26 0x93459586a30f1e 0x10ec5358189031e 0xa6c2df827504e2)) (q (w 0x2d1433542b1815a 0x210c5b1443b844e 0x137c556843b1636 0x31a438e864b059e) (w 0x82c3c78875063e 0x10ee36c80ad0536 0x2e4c12b81ed16a9 0x2b414d818916c6))) (q (q (w 0x93446e41ed8876 0xa6c1078ac5008e 0x11e0568b1b0142 0x102c289854b10b1) (w 0x67c3ee85250e1e 0x321c26f81a7091a 0x138c18f87130bd2 0x10ec0f68047064a)) (q (w 0xac405b80ad0536 0x11840e2404789ca 0x105c1798b771986 0x5cc0d4808302a2) (w 0x3314499895d064a 0xa6c26e84e1032e 0x20e1368029015a 0x2c9419281d71461))))) (q (q (q (q (w 0x321c0eb8cfc832f 0xa6c5928a45064a 0x2b40ab819f9636 0x7b65a887b6838b) (w 0x13bc59580e916ae 0x54405080ad0536 0x93604180ad1636 0x9344ed8a910ab5)) (q (w 0x2b414d8083038a 0x29e466c8c348107 0x7945dd8434838b 0x18145cf866483cb) (w 0x714136c1e5049b 0x75c35141c582ae 0x71419281a30563 0x1ac4113817b059e))) (q (q (w 0x2b420b8b36838b 0x1864644864c886b 0x9b221dc63d0bf6 0x266c52281f302ae) (w 0x9b412481c484db 0x9c413a817b011a 0x71604180ad0536 0x79466c8c670589)) (q (w 0x5441758a4484db 0x266c0f981e4858b 0x5ec046826d059e 0x20c13a8271044e) (w 0x2b40e282c50536 0xc745db86a28b83 0x276a2e9c157164a 0x9322f1c3250346)))) (q (q (q (w 0x174c2e0824d94f2 0x5ec138808d038a 0x20c056829b04ea 0x924158408389ba) (w 0xa6c5228325164a 0x19ac5538840838b 0x4c4124c1510c96 0x23404186d90563)) (q (w 0x4622e0c5bf008e 0x14ec1c48bc901fe 0x2cc38e82f30af6 0x8dc5d08421108a) (w 0x321c0eb81af0ab6 0x29144ed85e3059e 0x1fd436c829b0b82 0x2b42df80470106))) (q (q (w 0xac419240b3844e 0xac636c829b0b7e 0x2b41588c450165 0x16fc023808d0106) (w 0xe262d3866a8167 0x313c0598b1b02f6 0x11c0468083015a 0x24245ab40b38b7e)) (q (w 0x2c940eb8b9304ae 0x2cc0ab8a45064a 0x2b414d80470106 0x65c52240478b7e) (w 0x1c740ab8083976e 0x2ce14d87170b5a 0x55c19284e10a69 0x20a0cbc29b0426)))))))) (q (q (q (q (q (q (q (w 0x65c05940838536 0xa6c58d82710052 0x16c42b840b3808e 0x2edc18e8197968e) (w 0x14d61b08157164a 0x14ee17482171335 0x14d405981570389 0x9b412640b3808e)) (q (w 0x9c4113817b011a 0x137415841c584ea 0xc7c16782eb038a 0x9d40c481a3011a) (w 0x71614b80b30b7e 0x183a136cc4f0711 0x79410184eb174a 0x17c422838d06ce))) (q (q (w 0x105c22180b5049a 0x9b426e80ef02e6 0x2c1c4e582eb0b12 0x6a404685e3063e) (w 0x5ec0c481a3031a 0x11c14b80b30b7e 0x7b45bb405f838a 0x13740d3817f066a)) (q (w 0xbac3ee835f0922 0x5fe5d081af063e 0x1b6432587ff0cd5 0xc7c09882eb02fe) (w 0x2845d081af064a 0x2dc02f8b1b144e 0x17e14b8175038a 0x2c6c51380a102fd)))) (q (q (q (w 0x5fe14b817504ea 0x35c39286410ce5 0x1b8c077863516ee 0x156413841c58caa) (w 0x272c16782eb038a 0x6a404685e3063e 0x5fc0c4818b0346 0x1c5c37184dd0e86)) (q (w 0xa5c05985bf00be 0x178c246831e80bf 0x5cc0ba81890346 0x2cac277417f852e) (w 0xbcc4cd81af0ada 0x2840ba817302a2 0x17c0bf82751636 0x1c5a0bfc2970166))) (q (q (w 0x108435a81c585c6 0x17c0bf855b03cb 0x2144078405f808e 0x137427280f1811a) (w 0x5fe2d886150cee 0x19520f6c8330649 0x7b4126c1511082 0x6f42fb813900ce)) (q (w 0x137427285f5011a 0x1b8c30889410c6a 0xa5c02f85b702fe 0x17e05980470b7e) (w 0x4e4033824d0dc5 0x19c41a89410c6a 0x2d1c3088c2905d2 0xd8467d808d09ba))))) (q (q (q (q (w 0x16c4078861482ff 0x17dc27284dd02fe 0x2cc02385bf0b6e 0x13b433940f180be) (w 0x276c098815108ea 0x2cc2df871709ca 0x5fe078829b00be 0x33ec2708c9316b5)) (q (w 0x136c5ad41ed8536 0x76c0de858d0e2a 0xba4553899b03ce 0x7b436c8b93189e) (w 0x2cc2df808d19f6 0x7b6078829b00be 0xa6c3c787691725 0x2c5188a26849b))) (q (q (w 0x7b4272824c84db 0x2c6a0f6c0f100be 0x8d4618809b160a 0x19e403383e48137) (w 0x2344ed813102a2 0x7b40e2861709ca 0x3c414d817f0b5a 0x16fc02380b300be)) (q (w 0xa442f48320808f 0x15c42d586a480bf 0x3c6420843a8167 0x5fe0338d050ae9) (w 0x1820f6c57d0ea5 0x11a078c12d01e2 0x55c124424d89ae 0x16fc04682498262)))) (q (q (q (w 0x2e4a158c24d0db2 0xac43d487f9176e 0x1c6a158c24d008e 0x2e4a171c0ad0b56) (w 0x291419282050432 0xb8c124829b0f52 0x23402382b10e3a 0x92612686d90b7e)) (q (w 0x922126c7790251 0x9aa023c04709b2 0x35c20442498b7e 0x19aa158c34307a2) (w 0xe0c2c842e3868a 0xaa624b82a885e7 0x27a448883db1421 0xe264558b0c868b))) (q (q (w 0x163a1c6c4e50119 0xd1408d44218a5e 0xd161e283888237 0x96e2d0859504b5) (w 0x11241ef80251901 0xf144884389888e 0x123603486148877 0x125e36a85810de5)) (q (w 0x29841e6847f034d 0x13ae2ce83f288ff 0x157460244ed817e 0x156628b851d0a4a) (w 0x16742ca84ed0782 0x15d660786b117a2 0x15d402083cd0ab1 0x1ac45e8859d0b2a)))))) (q (q (q (q (q (w 0x8f22acc2791a2a 0x1d5c0d381690686 0x29841e689f316d2 0x28b45c3434397a2) (w 0xd0c3e687e50a4a 0x165427a85590816 0x69a27ac6b117a2 0x15665d087e51372)) (q (w 0x13d627a86b117a2 0x2b22bac28f0ae9 0x1f342ba457d8b2a 0x125c6028d1513be) (w 0x23122bac4f50afa 0xf341a185170816 0x15f424b828f0aea 0x16742ca84f5180a))) (q (q (w 0x15621a1cd1517a2 0xd0c3588bd10542 0x14ac1e4851689eb 0x69c23e826e8ab3) (w 0x18142c0860e88fb 0x15f620e89108aeb 0x10a44d284450a16 0x24522c4cbd1065e)) (q (w 0x164416782ef0716 0x16221c5c335099a 0x7bc1c58429161a 0xa741498bbd0b42) (w 0x11f413c8299092e 0x13d46028bd10ab2 0xa4e3588c0f0686 0x325c60f82791161)))) (q (q (q (w 0x165426c87cf04e2 0x147427a8c050b3a 0xa4e5e882930a2a 0x1b5c36e868100ad) (w 0x7bc2ba81ff0b46 0x2b424b8343181e 0xa4c046859509ea 0xa662d080b70527)) (q (w 0x1ecc22280f504e1 0xa6414ecbf3083a 0x1ac41a18559016e 0x1684149429997a2) (w 0x1ac42ac8343053a 0x3bc224429397a2 0x20742ba40ef888a 0x3bc20e8b0317e6))) (q (q (w 0x303c2d082990526 0x2f4435885590686 0x15d409e849681df 0x11242ca8b03015a) (w 0x13d42ac80ef0262 0x3be5e886b1181e 0x17241e08ab10035 0x309c5e8875d0f82)) (q (w 0x2f42149c4470816 0x303a14cc6b10ab2 0xa4e07782990526 0xa6632385810ca5) (w 0x4c422481310525 0x199c09a8606853b 0x7bc0a1c1430c92 0x14942894343887e))))) (q (q (q (q (w 0xc6e18d80548717 0x2f92214c53500a9 0x241b743338666 0x11062da844086df) (w 0xeba23ec8c300a9 0xbec4db43af8606 0x144e027884089eb 0x8f228ac04f1071)) (q (w 0x2014185423d900a 0x14d61b889ea8617 0x79a2acc5bf1841 0x31cc4154589860e) (w 0xe8619883a08b4f 0x215a183c3070ad1 0x152c26845c18a9a 0x168e02785a28bd3))) (q (q (w 0x157a154c48f0551 0x16c43b7448f8b62 0x16d62da883e8abf 0x1542232c3a708c9) (w 0xbec05c45519016 0xbee2d9826a8173 0xc4618480550621 0x9d42418cd11395)) (q (w 0x12440c684e1053e 0x11f623e83608907 0x1e8a2d9c30310b5 0x20c0cf45ff827a) (w 0xa5614a82cc8107 0x17ca02cc41700b1 0x1ac23242cd8b7e 0x13ae06584ea88cb)))) (q (q (q (w 0x1b722f9c491034d 0x1b5a300c72f0b02 0x982316c7050b02 0x149464881a7145a) (w 0x9863588bd10fca 0x2802149c2930891 0xa7450a465f8a5a 0x21640778c27181e)) (q (w 0x32c13081550f9a 0x16741498c27181e 0x13b2130c3e701de 0x17fc5f9429d881a) (w 0xfcc2058445083a 0xa7468a81530aea 0x16741e083c90526 0x309c60780cb17a2))) (q (q (w 0x54e130849701de 0x10cc22283810af9 0x54c28b852b0816 0x14742ae8bd10d62) (w 0x165413f81530a2e 0x98424b8bd10b3a 0x2ef20a9c0ef184e 0x163c476824f03be)) (q (w 0x13ac20587dd11fa 0x301429285170782 0x2f446138c0f02a6 0x24420a9c6b101de) (w 0x21ac331426189c2 0x222c0e184448527 0x13ae1048c48881b 0x231a206c40d0d61))))))) (q (q (q (q (q (q (w 0x6c2ce8595079a 0x13b65e880ef02a6 0x10cc1b9809f02d1 0x10140d38125086e) (w 0xdfc1e68a6116d2 0x3bc0a9801b0d62 0xdfe276840b17a2 0xdfc077827f184d)) (q (w 0xdfe033858884ff 0x47c10880b1039d 0x432043c147010e 0xbac11e8437013e) (w 0x172417982608163 0x11ec20480b1079a 0xf3453081a7092e 0x54c00d86b104fe))) (q (q (w 0x3012058cbd101de 0x6c35883cd0f3a 0x2c45e880ef02a6 0x3be07f8bbe8163) (w 0x47e4728aeb0871 0x28420a3c151088d 0x154c4f489110236 0x24441a28047071e)) (q (w 0x154c4f48047071e 0x3de1b380f68237 0x6b20a9c0750a25 0x122439441ad8b56) (w 0x5540ab81ac839f 0xf045ac41ad8262 0x257427781ed044e 0x5442b8829114c6)))) (q (q (q (w 0x13641c7872906de 0x122426981a70e8e 0xec40ab86150e7e 0x135402381550c72) (w 0x127426580ad06c2 0x11144558415023a 0x1854244872902a2 0x55431c83b102ae)) (q (w 0x11c056836109aa 0xee422189c4823b 0x1224394811d11a6 0xd84023838f09aa) (w 0x2b41d881550c72 0x19da08ec1570c2a 0x281439480470912 0x18e422483bd0c2a))) (q (q (w 0x4744ff84470846 0xd8208ec0ad06c2 0x144a108c0ad09aa 0x27140d6426180d2) (w 0xe3c58684470662 0x122431d41ad808e 0x28144ff872b0846 0x4c40a883e484ff)) (q (w 0x9fc1de86168523 0x210432d427f8892 0x1a409886e902a2 0x6b413f81570c2e) (w 0x4742d583610422 0x19e4056859b008e 0x476056811d0b56 0x6b6046807501e1))))) (q (q (q (q (w 0x1b9a108c68d08f1 0x2adc2d886590202 0x18542d8861084ff 0x11c13f892105e7) (w 0x54409880ad0b36 0x209c4f4427f82ae 0x73a1f2c4ef1222 0x27a431c8615068a)) (q (w 0xf940aa80ad0236 0x9fc26984d5034e 0xe3c08e815102ae 0x13640d641cf808e) (w 0x69c1f281cf079a 0x55c13f84d509a6 0xe3c098815502a2 0x474056859b008e))) (q (q (w 0x27fc1da8394835b 0x114c13741cf8892 0xa5c593858b0bc6 0x2cc40cb83870f82) (w 0x238c0e78429077e 0x11243da8447176e 0x4740568047071e 0x102c5be83f084ff)) (q (w 0xf341e08b0d0cda 0x69c08d83e50112 0x19dc2fb84d509a6 0x47413f8151035a) (w 0x11c1c780ad0b2e 0x46e173864c815b 0x185208ec0bf060d 0x2b220d6c6170b56)))) (q (q (q (w 0x6d213fc9c900d2 0x1ba20dac1dd03be 0x113a0eec6e70b56 0x16c432a42978a82) (w 0x16c437342e78cb2 0xb1c5ad43458dc6 0xa6c174878f063e 0xe560b98177015a)) (q (w 0x18ec33c84890c2d 0x2b402387f502ae 0x122c1ca83b58b5a 0xe5623180ad0536) (w 0xe9c45389e70bf1 0x1fd4098859b008e 0x14021f2c157015a 0x108e0ba80ad0536))) (q (q (w 0xf9602383e517e1 0x2edc163842304d9 0x2b414d83e5064a 0x2c1c02f426d88c6) (w 0xed452287b104ae 0xa6c231839504da 0x2321cac10f015a 0x7cc3e8805f149a)) (q (w 0xa6c52283250f62 0xed6087859b015a 0x4c41f2c9e70cf1 0x1d043fa863b076a) (w 0xe542d6859b015a 0x10a60c4808c876b 0x148a23cc1311111 0x19bc244c4911742)))))) (q (q (q (q (q (w 0x132e056829b1592 0x1226056829b0911 0x122431880bf08f1 0x58c05644798996) (w 0x2b43fa847882c7 0x138c67d447982c6 0x11e40ba829502ae 0x12242114479815a)) (q (w 0x132e5db81630847 0xed423c84ed864a 0xe561ca80ad0536 0x76c0f9858d054d) (w 0xba43c7831f011a 0x5cc0bb859b0a76 0xa9e056829b072a 0xa9c3fa83e50c75))) (q (q (w 0xa6c1ca848b0262 0xa9e2d6859b015a 0x58c3c7847716b5 0xcec3ee81af144e) (w 0x2b414d84170ae6 0x1b6c289866c8677 0xcee15381310676 0x2a740e381f109cd)) (q (w 0x3a45ab800716be 0x9d451380a10a4a 0xa6c023838f1636 0xba45a981630912) (w 0x19b2050c0ad1336 0x272c20b860b112e 0x5ec0c481a9011a 0x2d4c17481630142)))) (q (q (q (w 0xa9c2cd833b1336 0x166c1488157015a 0x95c4bb42918b5a 0xa6c39587b1082e) (w 0x122c26580ad148a 0xa6c1538291064a 0xa462d6810f015a 0x1e3c29d8aa50119)) (q (w 0xa9e056829b008e 0x55c0508aa70851 0xcee2118047071e 0xe560ab83cb0cf1) (w 0x23414a865d0321 0x55c19d8aa704fe 0x2b414d8047071e 0x166c0238395054e))) (q (q (w 0x2b414d84ec8323 0x23403a867884ff 0x1ec402f825716c6 0x644522848b04fe) (w 0x166c056829b008e 0x64608782910b5a 0x11d409885130ce5 0x11a148c1910dc6)) (q (w 0x166c0f442a78966 0xcec03a86728677 0x95c0bd8b63011a 0x7cc13f87b100be) (w 0xa4452283250916 0xa6c023810f0322 0x1952087c59b015a 0x2040c8c65b0b5a))))) (q (q (q (q (w 0x122c0d1827f02c6 0x43c056829b064a 0x14c45b18cfa8523 0x193219dc0ad0536) (w 0x19444e5826d082e 0x2b40b1818d0352 0x18f402385fb00d2 0x43c0a8865b0676)) (q (w 0x63614881570b5a 0x1e3c18f8b850119 0x18f432d818d05d2 0x2b414d804702a2) (w 0xa440bd810f0b36 0x43c1488d190b5a 0xc7c0ed858c831b 0xba43c7853b144e))) (q (q (w 0x2b414d817702e6 0x5d4271829483b7 0x72c31e426d815a 0x174c2fd827f0262) (w 0x43c02382c503b6 0x63413a80b71636 0x1d020e5c0ad0536 0x16b430b872b19da)) (q (w 0x1c9453d873a84ff 0x120c13f86110982 0x15b404684170a1a 0x11c0d78b270ab6) (w 0x67c1928b1b0b36 0x6440408a2702a2 0xa6c0c6810f0396 0x122c0b1418d815a)))) (q (q (q (w 0x6440a88081031a 0x2b414d810f0396 0x20403a82ca8103 0x2d8c4048417008e) (w 0x17c583847312d2 0x58c12b897700e2 0x291414d832503ae 0x25a42bb81e9015a)) (q (w 0x2d8c4048b0708e6 0x17c0bd807104ae 0x7cc52281d702c6 0x2034056829b064a) (w 0x58c02f825716c6 0x291414d832503ae 0x17a439d405f815a 0x25e439c410f8e4a))) (q (q (w 0x17a4306802d108a 0x63602380ad0816 0xb442289790e45 0x2024592818d0c16) (w 0x120c0878b2b164e 0x2c6c0d7856d0a1a 0x68c13a80b71a12 0x102c20b829b064a)) (q (w 0x11c056805f0ab6 0x1b7c67686da831b 0x120c087818d0c0a 0x9d42b680b70a1a) (w 0x202420584171636 0x156c0d18d09035e 0xc9402f8b25164e 0x17e056829b008e))))))))) (q (q (q (q (q (q (q (q (w 0x17a432687ff0cd9 0x544098801f803e 0x2b420b840b008e 0x143c277410f80be) (w 0x9d41318b07046e 0xa6c08780b704e2 0x43e02f8151015a 0x22dc24d809b19bd)) (q (w 0x11c1c78b3106b6 0x26e056829b0ae6 0x11120c6c54b105d 0x17c0ab81510136) (w 0x221421a410f821e 0x40416f824c833f 0x4c4040819e8347 0x18440e419f80be))) (q (q (w 0x18143328069033e 0x2b43fa8047021e 0x18602f81570262 0x18140348d250dbd) (w 0x2dc40238157009e 0x256a087c05f00c2 0x43c36d84170136 0x55c0568061009e)) (q (w 0x932030c05f02a2 0x2adc16f804f0af6 0x1954371874f0ce6 0x4c4056829b00c2) (w 0x17a030c05f02a2 0x136c29c409b854e 0x18f433c82df0b0e 0x25dc05b851d103a)))) (q (q (q (w 0x2b40238417086a 0x17c0a881310102 0xb448d408180c2 0x26c03084db0ce2) (w 0x984023410f808e 0x11c0a881310236 0x67e4428a6a8237 0x17c040811b021d)) (q (w 0x4c401c88088103 0x2b414d809b0fd2 0x11c02f866500c2 0x2043328069033e) (w 0x17c09880ad0536 0x1ac201cc04700c2 0x68c0e0408189b6 0xe42fd86050c2e))) (q (q (w 0xa6c03089270102 0x5440ab8131015a 0x27c21b403980be 0x2d45bb86af00bf) (w 0x272c20b87f50316 0x266c17481630352 0x2b401c80a116a6 0x29d42b086bc80c3)) (q (w 0x6240c5806104e2 0xba405081631986 0xe414d899b16a6 0x1e3c5ad4061815a) (w 0xb1c211829502c6 0xe403080ad0536 0x55c4938bd280c3 0x20240f98061071e))))) (q (q (q (q (w 0x20c4ed4081808e 0xa6c0bd81930102 0xe42118061015a 0x76c2e982248103) (w 0x108c05680811636 0x9b40b140818072 0xa6c21180810f1e 0x58a040c039015a)) (q (w 0x266c5a982e90912 0x2b401c80610102 0x25fa030c4d90073 0x8140b1408182ae) (w 0x2914240832503ae 0x20e01c80ad0536 0x3c40f58b090cc9 0x26e1c78aa716c2))) (q (q (w 0x286337854b0cd9 0x11c030809b0119 0x4c414d80810fea 0xe40418b6102a2) (w 0x233c3324081815a 0x111405b840b003e 0x256c040817b04ea 0x11c5b0808d0262)) (q (w 0x20c0a8829b00c2 0x15ca00fc0ad0072 0xa6c00f844309e2 0x135401c8083015a) (w 0x152c19f401f8072 0x11e29384708073 0x18610f801f159d 0x1622040c54304d5)))) (q (q (q (w 0x3ea041c759154e 0x3403d409b817a 0x2f467a40ad8012 0x46e1498676821f) (w 0x23b20b1c8710c69 0x17f20c4cb6f03be 0x199c0c5c6730412 0x19cc03a87168327)) (q (w 0x191c17086e8833f 0x14b458c41a39022 0x1ee415582f08353 0x15fc36741cb849e) (w 0xdc405541d78d7e 0x136c208841b08b6 0x21144fe8bd08157 0x2ae2bb8bd10156))) (q (q (w 0x15dc5e8897d006d 0x16444fa8a20806f 0x14426f83710986 0x15dc2618a2111e6) (w 0x2b82028cbd106e2 0x15ba0edc5770156 0x14bc21084c50396 0x11141ad833513ca)) (q (w 0x144055857717a2 0x7442c84205806e 0x2f440ed87b9098a 0x136c5e8424d8aee) (w 0xf5401b84ee84c3 0x28841ba834f0012 0x27941988261049a 0x2f440ed87b9098a)))))) (q (q (q (q (q (w 0x1012131c0510aee 0xd040b783cf10f2 0x2794055859d04c6 0x934510837900a2) (w 0x137c0468183098a 0x76c3dc857717a2 0x98440f81d70b42 0xba406980ea84c7)) (q (w 0x100c1e7859102de 0x28d41c840d3880e 0xb7419c836701d7 0x34c5798bd106ea) (w 0x2ac130881f04c6 0x9345108379040a 0x15dc0ed87b9098a 0x1bda069c27917a2))) (q (q (w 0x16420b7c6d50afe 0x15dc2d085951796 0x7c26f808d02de 0x131442685a101a6) (w 0x2f442bb81db0f72 0x814055857304f2 0xeec3b38d0e81a7 0x76e2d08595088a)) (q (w 0xdc017857f04a9 0x2ac0ed884c849b 0x72c210833504f2 0x1442bb803702e6) (w 0xabc155816f049a 0x2ac102857301a6 0x1b4a028cbd109a6 0x1ac15140ab90d2)))) (q (q (q (w 0x6a069c6b10b42 0x318a020c041003e 0x5d4038849b08d2 0x2c40d381fc82df) (w 0xd7c3ee41cb80a2 0x18ec2bd862483b7 0x10420d875683fb 0x14419b84db0f22)) (q (w 0x22bc36c42058d62 0x1e443ab8040849b 0x2d2c2124255866e 0x21144bc83c10b3a) (w 0x1ac426e824d0816 0x185a130c6b109b6 0x1042131c6050af6 0x98402085c906e2))) (q (q (w 0x146a130c6b100a2 0x10dc52c809f02d2 0xf344a58379080a 0x12c4358426d8b92) (w 0xd9c13080ea84ff 0x8143588375049a 0x9fc52380eb866a 0x1ac41ba837100a2)) (q (w 0x8141e480ea840b 0x1ac41ba837100a2 0x191c2bd865a81d7 0x9340698114840b) (w 0x2c0c20e8a2b04c6 0x111421983c9161a 0x34e075805104c2 0x34c26d84dd04a9))))) (q (q (q (q (w 0x34e02886b104c2 0x7c21c822b0891 0x28f40e58383070e 0x2e841af84950922) (w 0x1a8c47e8b6f11da 0x14940c480b10cba 0xbc2075c05101a6 0xaac14f845d01ce)) (q (w 0x2c432e86a301d6 0x34c0288b6f0312 0x149442288fc81d7 0x34c47680eb0986) (w 0x76c0b741cb80a2 0x72c3e3824f00e2 0x23b45b780eb097e 0x14602880d30312))) (q (q (w 0x34e30d828f0ced 0x245a075cbd104d5 0x22620b7cb03077a 0x5ba0e5c27d11c6) (w 0x26c459e88ab0766 0xf44158850482df 0xb940a441db846e 0xd6c27d849a8293)) (q (w 0xc743fc82f28457 0x98629288fc84ab 0x32c13fc7bf0d89 0x1e1c07842918252) (w 0x1b0409e860281e3 0x184409e80b88527 0x1cc438380550eb2 0x89214ac6f50d32)))) (q (q (q (w 0x288c313429b82ae 0x4dc32a429f8dda 0xb8c37642a78ce6 0xac60048ae4855f) (w 0x1f74130824f0f8d 0x1d405c424f96de 0xb1622b889084c3 0x6fa165caf10d95)) (q (w 0x144c32441bf8baa 0x6260c4824e85bb 0x93e5e48c2f1729 0x3f2149c2930cc5) (w 0x17e207ec607075a 0x3f409d813d075a 0x152c27086f081fb 0xb7e00f86ef003e))) (q (q (w 0x16fc26e849704d5 0xb7c00f8055071e 0x1541c7824885bf 0x7fc03380b88493) (w 0xb8e459827485c3 0xb8a18ec3a30056 0x1d02171c31d0046 0x2d3a18ec6df04a2)) (q (w 0x105c02d40098012 0x7bc2d784b88677 0x6f4100837f0c1a 0x339c36f84e5011a) (w 0x16fc2a580a119d6 0x92219fc041071e 0xb7c19f801f00a2 0x135c19d84e109ba))))))) (q (q (q (q (q (q (w 0xcee26e8bd08493 0x2a2c19a8431126d 0x8d44668bbc867f 0x1f321a0cbd10162) (w 0x34521a7c40b00b6 0x125c6078341179a 0x325c1248c05003e 0x9241a7434189ae)) (q (w 0x167468a828f091e 0x3014243801f092e 0xd3e26b8c970492 0x16fc27283410119) (w 0x138460f4341871e 0xd41b2434f869e 0x10345e84035867a 0xcf407a87b2867b))) (q (q (w 0x70c5e840f5869e 0xdb419f433d8d62 0x69c19e803505c6 0x92427081730932) (w 0xd041a780f509ae 0x247a01acbd10d62 0xd3c07a82e306da 0x2f4435881c3006a)) (q (w 0x36445c403589ae 0xd626e803481eb 0x70e11b84dd0161 0x1a0c2c084dd0be1) (w 0xd619d80350386 0x1ac411a84530495 0x10e408584dd0162 0xddc028801f0866)))) (q (q (q (w 0x101a01ac0350676 0x4dc2f641c399c2 0x92e0f7843e846b 0x1eba171c01f0685) (w 0xe944ad4235846a 0xcf620b844a8677 0x234c1dc83c712ad 0x5c60b88956867f)) (q (w 0x69a1a0c4dd034d 0xf3420b85a904da 0x152400b854f0036 0x100a1a7c2590f02) (w 0x11e2088335008e 0x31220b7c14f02dd 0x1a8c1068615027a 0x1be40f88ad903e6))) (q (q (w 0x9e4123821f0cee 0x1be409e84ea841b 0x1f121adc21f0cee 0x18540188591010e) (w 0x7540e9839d06b6 0x1d3410681c703a2 0x9d4113827909b2 0x1c0c780d915ce)) (q (w 0x2344608031803e 0x87c33b871b00ea 0x8ca043c063003e 0x170c2ed80cd05ea) (w 0x1c2c3508095000a 0x1be402a825907ce 0x17bc5e4803d003e 0x1600a84ff0b02))))) (q (q (q (q (w 0x76c00280310a41 0x4a403180b7010e 0x7c10f86770256 0x1541f587470b02) (w 0x1d1c2c0801f043e 0x1c6c0b7848c800b 0x1be416a865909ca 0x87c33b812b003e)) (q (w 0x160778005003e 0x72c1ae805d14e1 0x5622489b11606 0x87c00f83050d9d) (w 0xc1a01ec0f90063 0x2424422405d817a 0x2a4c3a84087888e 0x19c3ca40958b62))) (q (q (w 0x9e41278264819b 0x3be1918325059e 0x2e8a07cc5130cad 0x7bc2238b310832) (w 0xe3c0aa8cf70892 0x162c1ec8950831f 0xe244718a39088e 0x7465e8857700a2)) (q (w 0xefc060821b01dd 0xb940b687271582 0x162c07f81cf004a 0x1ed43cc84470b1e) (w 0x1c241c4844911c6 0x1b3c01880170e66 0x7b413540ef803e 0x74437280ef03a7)))) (q (q (q (w 0x18dc00b8031071e 0x19d2077c6b9031e 0x55c0a8886701f2 0x1ae41c7802f01de) (w 0x55c04a40ef8dca 0xc400b874b04d6 0x1c6426e84d717a2 0x19c33a409581de)) (q (w 0x13743a281bd0b66 0x7c36786b90e7a 0x184c07787190dca 0x3bc38c84e1012a) (w 0xf602a803c812b 0x1d2c38c820104c1 0x1c2434e84d309ba 0xbc02a86b90e66))) (q (q (w 0x3be33a80950dee 0x2540778bd10079 0x1cf204ac4df007b 0x3be231803d09c6) (w 0x164207cc03108dd 0x2b04401875305ca 0x854107820b0e96 0x5c22f80f90dee)) (q (w 0x1d145e8803d0062 0x2074272871881f3 0x2f4017803d0062 0x55c33a86370c26) (w 0x157c3a5402f82aa 0x2b0457b84d90ea2 0x3bc39e80310f96 0xbc0e9803d1192)))))) (q (q (q (q (q (w 0x3e45e88031002e 0xc45e880170366 0x3bc017844881df 0x2f4401880170366) (w 0x137c075402f812a 0x1b3c00f8055007a 0x5e0188017005e 0xbe00f84e30d55)) (q (w 0x45c30381390ad1 0x28e447789848063 0x18ac44d85c8807b 0x14fc2df8242812b) (w 0x135c31a84170c72 0x18ac318809517a2 0x25666e862b09c2 0x2541c784150d25))) (q (q (w 0x18e401e801681d7 0x103c20a840b01d6 0x18d201ec4170c62 0xf626d803d09a6) (w 0x221c181801f0c45 0x9aa075c4e30c42 0x3be01e80eb1a2a 0x188407f82d71979)) (q (w 0x7c27184370c4e 0x150c00b8623079a 0x105c31c80ef0a7a 0xf468a86250c66) (w 0x5640b9835681df 0xbc445a840900fa 0x21f430f809f0222 0x190c21b87c10b22)))) (q (q (q (w 0xdcc1c083850706 0x188c2e483cd09c6 0x22ac29e8543002e 0xe3c20b8639081e) (w 0x2efc08f407d812a 0x1f413540f9882e 0xf468a80eb0612 0x172203ec0ef0c76)) (q (w 0xb3c00b85910706 0x188c3108cbd0a6e 0x1f4313801f09c6 0x3bc31d80f901fe) (w 0x345431286331156 0x135431a407d807a 0x105c31c807d0b62 0x3ae10088ca80fb))) (q (q (w 0x14fc135803d1a29 0x105c31c86350b62 0x87a077c07d0c62 0x3e61828623003e) (w 0x60c28a40ef81de 0x24243118aa70223 0x188425b8055003e 0x22ac3128d1509b2)) (q (w 0xf404a8633071e 0x18e403e86310a7e 0x17e201ec0ef082e 0xcfc222407d83fe) (w 0xf426a80959116 0x45e01e8b0c81df 0x186c03483c50925 0x17e4445862b074a))))) (q (q (q (q (w 0xf408b8445077a 0x47e01e83e2822f 0x56600b80550515 0x5bc2fc82e11235) (w 0x15431786290c3a 0x3e408f861b0c4e 0x186416a85b4831f 0x1514318811f031e)) (q (w 0x3e408b863502b2 0x56631280170c4e 0x23c20c7c05508a9 0x3e401e83cd03b2) (w 0x47e08f81590c36 0x20720acc9210c55 0x5c20d9c0690f7a 0x55c44a41d1879a))) (q (q (w 0xf422381470262 0x18ac312811f01f2 0x7665a880da83a7 0x30ca0edc03d0889) (w 0xe8431d8017045e 0x14400f862305da 0x186430d8101083a 0x45c0e981db028e)) (q (w 0x7ec312811f007a 0xf40e981db083a 0xf40fd841c83a7 0xf448c8b3083b7) (w 0x186a0f6c11f022e 0x17e422381310366 0x3e401e81ed1606 0x76e0ed862b074a)))) (q (q (q (w 0x1ffc0e880b707d1 0x4c40a886190c36 0x47c0ed8625007a 0x5a0e8c03d088e) (w 0x76c31881d1039a 0x45c31a85b10c4a 0xe3208bc1d30c72 0x17e409880f90282)) (q (w 0x186430d810102ae 0x189408f844b02a2 0x4040ac803d022e 0x55c30c85f90c36) (w 0x45c225813102a2 0xf407c811f0c4a 0x3e65308016807b 0x45e30180690d89))) (q (q (w 0x47e31a80c10d99 0x8e40acc0a5117d 0x1e620e8c0b10cba 0x4b407f81d38262) (w 0x179c30741db825e 0x7b603a80670e2a 0x111a0fdc31b0e85 0x19c20e7c96d039e)) (q (w 0x1b2c0a88653102a 0x1ce20ffc055003e 0x6c06084d510a6 0x165c14181ff140a) (w 0x15400f86cb0b36 0x18cc0aa8cf683ff 0x1b840fd885103fe 0x7ee3a181e300aa)))))))) (q (q (q (q (q (q (w 0x194c33881ed0a25 0x154370813102a2 0x7b405e81da83ff 0x15400f86cb0b36) (w 0x7fc41e86330ce2 0x76e0fd84e90bea 0x76c0de81cf0689 0xe1c47689fa83db)) (q (w 0x2cc41df84170eba 0x112404388e3088e 0x1540f683011526 0x33c45f8873e83db) (w 0x29ec3a041fb8e36 0x6b40fd85ab0fe2 0x135c22483a5077a 0x6c1b084e909aa))) (q (q (w 0x2ed20fdc055003e 0x7c15289970e3e 0x16b430841ff80aa 0x16b4366420d8c2e) (w 0x8ce02a801f0da6 0x7742d6823f0dc5 0x76c0de81ed195a 0x1cc42d6873683db)) (q (w 0x19e42d686728473 0x1b342d886d08487 0x1992127c055003e 0x55c3128605019a) (w 0x7c2cd8baf02aa 0x4c40ed81bd00aa 0x16ac31c41db83da 0x7b602a81550c76)))) (q (q (q (w 0x98602a801f0d7d 0x163a17ac1f31141 0x15410e821913c2 0x13541d78bb48607) (w 0x76c00f8247163e 0x15410c821d03e6 0x1b4c2d586d08433 0x6b418380bd060b)) (q (w 0x4c418d81ed0762 0xc840d6c055003e 0x15411083030432 0xc0e3b0820c8433) (w 0xf2184c5ad0c75 0x166c3b0433f817a 0x85c106824306af 0x7cc02a832108fa))) (q (q (w 0x90a1adc21903b6 0x166c1ad81570606 0x8640f981db00aa 0xa941448c448607) (w 0x15400f8b6f0476 0x55c3b082f28513 0x952152c0550b36 0x91c0d581970ec2)) (q (w 0xa242fb82a50642 0x76c0f180550b36 0x6ae181821903e6 0x91c02a801f0475) (w 0xd5c10181628433 0x17dc12782f302c7 0x9e40ed859716de 0x8ee02a815702aa))))) (q (q (q (q (w 0x2272077c0ef0ee9 0x91e2cd859710e2 0x7c2cd83ed0d7d 0x91c362825580aa) (w 0x135426b8aa701de 0x5540ab82190476 0x7c191831f04f2 0x6ac11381db00aa)) (q (w 0x7b4438830481df 0x15400f85970762 0x90c0b1820c83db 0x55c0f6831b0466) (w 0x58e02a859702aa 0x6ac191831f04f2 0x76c11380ef00aa 0x6ae2cd81ea81df))) (q (q (w 0x1cea0f6cb030891 0xd2210cc7410b5a 0x1812010c1b70042 0x3ec03389011272) (w 0x78c02a801f0b2e 0x2e842f9838a836f 0x4d45d880fa8477 0x91e02a801f00ce)) (q (w 0xa2602a801f0609 0x2922152c5c10971 0x3bc02a801f02b2 0x566620801681df) (w 0x5a181c5951881 0x76c144830315ae 0x8fc23181a701de 0xc0e02a8317059e)))) (q (q (q (w 0xc5c181823f03b9 0x6b402a832500aa 0x1d042d5873e83bb 0x77418d84d50607) (w 0x19c09a851283bb 0x7ee50281fa860b 0x2e4c0ff833d0035 0xe6426b84d5064a)) (q (w 0x55c00f80b31722 0x2322059c3bd00aa 0x12720ffc05502ae 0x13f41b184d5142e) (w 0x2cc0ef81b50122 0x7fc1de805502ae 0x12040fd409183ba 0x2440ee805502ae))) (q (q (w 0xc8c0ab81ac8123 0x6aa048c09100aa 0x6b411f40b383b6 0x6ae02a80910442) (w 0x6a0d6c3af0605 0x146c00b41b597e2 0x76c0f981ac83bb 0x13540d580910512)) (q (w 0x2a9c04d866a8123 0x4c40aa81570c56 0x15400f86c50892 0x55402e862a8137) (w 0x15400f86c50262 0xef430481cf0cd6 0x15202ec4d70136 0x76c17a409b92aa)))))) (q (q (q (q (w 0xc7c0aa82b28357 0x6b602a801f0646 0x2b1a0efc0550602 0x5365c889c9029a) (w 0x2420fdcb9b0121 0xc040fd81ad12d6 0x2420fdc09100aa 0x26c04841df83be)) (q (w 0x14cc508409b83be 0x5342c784451156 0x26c0f9822108be 0x24402a84c9098e) (w 0x26e0fd805d071e 0x26e04d85910121 0x16540a6ca1b1591 0xba41728b39158e))) (q (q (w 0x76c04d82cf05d6 0x112204dc0550122 0x1d403587ab0382 0x60c58741df80aa) (w 0x7c2cd866303d6 0x17402a81df03b6 0x43c01e80f083f7 0x1912087c59b01e3)) (q (w 0x43c1308603060a 0x5540ab81df03f6 0x7c17581cf0262 0x246048805d00aa) (w 0x87402e82550645 0x43e04880550136 0x3c20efc95300a9 0x5440ab815500ea)))) (q (q (w 0x43c0ef813100aa 0x166c02e809b0122 0x226044801681e3 0x55c0c18aa703d5) (w 0x198c26a83230cde 0x26c10e809101e2 0x7c2cd805d071e 0xbca02ec1db00aa)) (w 0xb9c048c5f7060a 0xaac1a2807902ae 0x154191831f00ba 0x137))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,41210997074291538969041054523325898784),(4,1089971726882881671),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,76473413581726353521352849),(11,1982578),(13,14362787926),(14,515040184581728114637553205393),(15,1581239),(16,4706048928651060985213798170566822),(18,1139543761196081361),(19,118761685377159),(22,4169446089253156413457),(23,127005874454574),(24,58033752292051645492305942),(25,6752269527285920596103),(26,13893034107),(27,16241631355),(28,69520318826149255135592495),(29,1040449725315375251),(30,14429650968),(32,1753174),(35,75264598429080214484648136),(37,14362001441),(39,516155),(40,2039931),(42,1572993),(43,20438908871767922594345081297543888927),(44,139103993274583),(45,972895730905047175),(46,132506855677999),(47,14094098579),(48,63),(54,122406174417886809864421391),(56,136904768463029),(60,139103925969053),(62,5608458752491461664792),(63,16173744174),(64,576527830633398327),(65,72543150100206415264432159),(66,549504033309073455),(67,136902150979729),(68,128657156325490),(69,75264118746180303356870790),(70,11677450286),(71,136904902893778),(72,74962255901851658217709597),(74,1094507216038985943),(76,6641602578033477296143),(77,76473192013625289681674287),(78,824242854582894678),(80,126458199466014),(85,138550679920694),(86,113259563843727),(87,355825057190502431),(88,15704932475),(89,1053913234459115534),(90,117657945956491),(92,21269676336946751134841360652836265998),(93,37178933583177474428526617),(102,18740379557561637011660817),(103,508942496047554577),(105,1116976274834137118),(111,117659959230615),(112,391843406298734606),(115,16308740243),(116,9187577528181639495814),(117,34156102363165156679475231),(119,128654873993263),(122,968389382498607239),(123,114912588849222),(124,124259243802738),(125,211686776753012750),(126,8892195420977785741343),(129,1139547611231772854),(136,3948067134974747598862),(138,508950193299922958),(139,7600878292668978028559),(141,1116998272918429726),(142,3209945155602215018513),(143,8855256894083166822423),(146,8966158070098450612428),(147,70728875764928901967896602),(148,279240771163602966),(149,279240771163602958),(150,279240771163570190),(151,279240221072211982),(160,2287607951916737445905),(161,105563586428961),(163,14497095837),(164,139101174407321),(166,445710404151635808928454230045),(169,2914851301864795004957),(172,8928773603819270889514),(175,2028404386284037923462673126735878),(176,14429716633),(177,76168267068308514094309418),(178,98967590625448),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,133056813514957),(183,14429692049),(184,8486475169637500330190),(188,355820107844632593),(191,614082942625356764696279244815),(194,10846928735012546469894),(195,10847144912192706764806),(196,139104933011672),(197,1080943079768596510),(198,69521130536949837973872672),(199,614076294640189544262277759008),(200,1135039057962737692),(201,1080969473349263390),(202,574474002033400409435051335854),(203,9150666023438097121409),(204,1053957225595887754),(207,1080977167783157775),(209,138548934615101),(210,725113626947698710),(211,15705358563),(212,139104529850525),(213,1053939628241182734),(214,9150431836257742291073),(216,945812552435761231),(217,534855079685923435325660848145),(218,7896026175310087708686),(219,356565721016758188408142290966),(223,14905446625006609326090),(224,106113676853264),(225,69521204589650608743833750),(226,1135039061318180942),(227,128654404575370),(229,1103494069630509201),(230,70376462540859),(231,1974432),(232,139103925878907),(233,1261601),(235,133053121781814),(236,6715317489594499522706),(237,128651517878315),(238,124258908258418),(240,116010692018355),(242,76171514195253563682201678),(246,14228390033),(247,1253521),(250,1139547061408506009),(251,3210089288933306523673),(252,16174547089),(254,138548666654744),(258,138548935090204),(259,117659959230487),(262,1135039057157431312),(264,9150666003644001427535),(265,106115221545105),(268,1135039062928793702),(271,1572927),(273,75264635318065312367788238),(276,1089998668676251814),(277,1049465171041722536),(280,11289668611578937106450),(281,138554572283958),(282,58034195383254618657267743),(284,138554572284005),(285,76473745663677369062719657),(286,15705194635),(287,16712081568),(289,138554572283934),(290,4464621008332886638617),(291,64683139740571261085130769),(292,136903090692231),(293,105563586437153),(294,138552290533454),(295,136355549028406),(296,4612194960923368480800),(301,4538444013425616412704),(303,851243555451494426),(305,138548129783824),(309,70376932425790),(310,133606435127511),(317,139104530112700),(318,14496800913),(319,510086307623310684980097835034),(320,9150404801458388541468),(322,15705383139),(325,70376663965755),(328,510086307623423279368828608538),(329,864791193677381665),(330,72542633375181977097068558),(331,563016481458806843),(332,128653330440220),(333,72542670417323005469589665),(334,4538444025521720516633),(335,510089330233120222221636468767),(337,15771090990),(338,569499571786441938806621200406),(339,1080949679992610849),(340,75264672225056010184048814),(342,136902151209113),(343,927847086555775009),(344,8966153565948462940307),(346,118211661652119),(347,16711393425),(348,70376663900219),(354,1094503917570711699),(355,76473745663680668939780273),(356,129200602669086),(357,8634112154473641828406),(358,7600761203478927884320),(360,9335174030660927668412),(364,13892542494),(365,562982392705753130),(366,58034195013916011658469390),(367,117661637206080),(368,2596396037224945202379067945639953),(369,12282200097),(371,1117024659453255708),(374,9335174029561080455375),(377,1117024658647949328),(379,139104932503731),(380,13490135185),(381,549505682912059454),(382,118761484574880),(383,139104932765880),(384,139104932995265),(387,211686776753012753),(388,1134990677639045144),(389,14094532747),(390,4722659249834531618863),(392,292768064666468384),(397,16712081537),(398,76170812646958381748576288),(409,1139544312495554773),(413,16711868497),(415,968357486459609111),(416,15436898511),(417,12886179873),(418,136355549028410),(423,15436013623),(426,8597218685024632193230),(428,1116998272919207993),(432,138555110064257),(437,1486246156249423882),(439,1035946125621125267),(445,8486322008206566809616),(452,139104664567968),(453,1139547611231699154),(454,13892042798),(457,43985767317518),(459,43435675926542),(462,1116998273120706712),(463,133606367830161),(469,116562259992721),(470,16174522521),(471,463901001410535466),(481,1522279351851835410),(496,3691784828681105426750080773521439),(497,1769505),(502,58337386136371662833541174),(503,35968753227335446456164366),(504,531473140380483654),(505,531473140380483606),(506,1117019165250478158),(507,531473140380385302),(508,531472590289027094),(509,463918595677175822),(511,1053937973537783822),(520,136903762043084),(521,119311441690777),(526,14228791503),(528,139104932765884),(534,12214329398),(541,1053960524600557772),(542,3800421135787424604191),(543,105563586494497),(544,508942496047685664),(551,68727396507707),(556,16242262243),(557,16242229475),(558,101717040849042),(559,130307833077937),(560,1053968768924016763),(562,316949526463983671418852597777),(563,1094498968694874259),(565,16174522513),(570,1080970024246444047),(574,1135039059909247105),(575,8966171580345093513366),(587,128655746359360),(591,1121528812863414441),(593,128651048616003),(596,1117019164310954048),(597,15906685155),(603,70376932425787),(606,3210089283434741751825),(616,4353895520541424082966),(631,14094139538),(633,4722659249284775665693),(634,391848903789723673),(635,2398355969803246813198),(636,391843406298734618),(643,7785075503138941591602),(649,265729972281516046),(650,481917598876090382),(655,12416606359),(660,8855405529915917942896),(666,9335110971468037849243),(667,576527830230720567),(680,72540862050863253211496462),(684,8634004010903483572238),(687,549505682576826430),(689,4464643538427195088921),(698,128652525133840),(699,16913416315),(705,14610379820359375208506),(713,517946946456313882),(716,1117024664419229808),(719,2287661995112265916438),(721,304557128347483404903075020831),(722,304567404733485990960005644319),(723,1080981568783319152),(729,463901001343385614),(730,8522904704549994856480),(731,1117024662808698958),(732,14647012050793696149510),(733,14315123789751604543522),(734,14942159955973048975366),(735,639039),(736,463901001544753174),(738,14499591230488700059682),(739,3187043),(740,16309215434),(741,13892796555),(742,3219763),(747,950307905725718559),(748,80273610948638),(750,1035908187906162790),(752,12507189738243388162054),(754,1080944184179867760),(755,13893116049),(756,463919145969901590),(757,117655663566870),(763,136355549028382),(768,15704481893),(783,684627416971264024),(790,15704481859),(800,391845605254864921),(801,1040449725516931207),(815,139104529948853),(816,13960315033),(829,64684246648806721492082702),(831,819735405792378934),(835,1117024664419311718),(841,8966176092193541439688),(842,950316152130297935),(843,8855301932278463569979),(845,75264635336085756714516649),(852,698092029250625550),(856,16913350779),(861,8486322008207305080879),(867,8855473083357954695207),(940,1080969473349263407),(941,64878166204483),(942,119311240405195),(943,544997684231815238),(946,4353895526037841174575),(948,139104932602037),(950,292751570045681678),(951,576527830633734206),(952,8855491110952751194142),(953,15772303567),(955,247715023881977881),(957,136354878636151),(958,1121529914053157077),(959,136353804632183),(960,136354878374007),(961,16241352734),(963,85772108693537),(964,1135043461982617785),(965,118211527385238),(967,1139516820946280621),(968,9298194954321861992519),(969,2914864812663677116442),(970,2287643980713756401678),(971,1080959577744744497),(972,1310874),(982,833229156942012438),(983,864771402066083904),(985,13892845721),(986,139101174341792),(992,119311240413344),(993,1135043459901522039),(995,9335174031206992150696),(996,869290946961080477),(999,1040432131183337622),(1002,136353804116026),(1003,136353804115998),(1004,119309226680439),(1005,136347428249630),(1009,1117025761380720704),(1010,1139547611231699122),(1017,136355683680375),(1021,1135039057694302232),(1022,136904768676024),(1023,265729972281516054),(1027,576523981403512894),(1028,1425454),(1031,16912441374),(1033,614090802930859809133275840656),(1034,265742616665235481),(1036,70377133752379),(1037,292759816382890001),(1038,2914864804417272725521),(1040,133056343752823),(1041,126454307012635),(1043,133605830877331),(1046,126458199982199),(1047,8486466129998759378976),(1048,131949650665584),(1051,265729422391451670),(1053,7600761145750876053526),(1054,16711418009),(1060,16711688345),(1064,1117021362126258219),(1072,927841582420713487),(1073,9039454100151123853362),(1078,4169243409676597600270),(1081,4464643520833666670617),(1083,98967590600871),(1085,4353895519991332724758),(1086,16980476085),(1093,16175005903),(1095,1859759),(1096,133605830647955),(1103,7084252354570109820987),(1105,864749956622573611),(1106,9298239976027773534337),(1108,14094131339),(1109,14564384972),(1110,968390482010407111),(1117,828762946549137542),(1118,972895731240755350),(1128,74960522106096258303393944),(1130,1135020364049801231),(1131,1117010369090683032),(1132,76473413581742299393097900),(1133,14228742304),(1137,1646752),(1139,562985691509030944),(1140,136905506873549),(1141,16711868576),(1142,139104933011692),(1144,133605160050838),(1145,15772262554),(1147,4722659249284238778385),(1148,553978492321464352),(1150,136905573990569),(1151,118211594494102),(1152,6715398548333900587023),(1154,98416760938634),(1156,13758898321),(1158,2914864803867114258449),(1159,136903627784342),(1160,128656954998988),(1165,15502655534),(1166,563012083009732682),(1167,14564294809),(1168,2914864804417272758289),(1180,4353697344013394558998),(1182,12215238719),(1184,13893116057),(1187,1654811),(1197,16711868624),(1200,15906521293),(1201,614427),(1203,15906570445),(1212,15772303565),(1213,1080992019110232231),(1217,9298276039463033012434),(1221,544983389170819097),(1222,1121530461929537689),(1227,819754099772031030),(1228,139103992914077),(1234,1139544862251368652),(1236,136354877857850),(1238,282281160218219458583758716934),(1239,13959930001),(1240,13758603409),(1245,486447590205251631),(1252,810742502202146832),(1260,1139544311555875029),(1265,13892845713),(1267,3210012709596625575950),(1270,9335174029561348923596),(1271,1720347),(1277,133055269994698),(1282,16174997664),(1283,9335174029561080512725),(1287,73148646126795141430788234),(1288,8929278091650200617164),(1291,1121502421899804825),(1297,3210089279036695240729),(1300,113809990819985),(1303,1139547611231625431),(1306,1769553),(1310,9335174029561348849864),(1311,133055269953741),(1312,16979992749),(1313,4612194960923368357905),(1316,103916064104594),(1317,106994436554917855330123818),(1320,136905439781066),(1322,4501487493026295537711),(1325,1094498968359321746),(1326,8486470663288824971398),(1328,133605831139506),(1331,1094498968694866066),(1332,508942495175229454),(1338,73148498413213370851410054),(1340,1080943079298834479),(1342,1117025762320244814),(1346,14094532783),(1349,133604354621594),(1353,16711803040),(1355,1035947225669755014),(1358,139104597401805),(1359,9335174031210683580598),(1360,7600707110803429654554),(1363,113259361722383),(1368,396364601467789343),(1371,131951865233435),(1374,927847080649941007),(1379,98967590600762),(1380,98967590600734),(1381,508942495779250208),(1391,75264598406562216347639958),(1393,923341288442667156),(1395,968374537145409671),(1396,1121502422503882887),(1403,1121502421899878560),(1405,1310809),(1406,7969961829223346929810),(1408,15503015966),(1409,14228791441),(1414,16175005908),(1416,15704481907),(1422,128106997809320),(1429,16443400371),(1432,1080981022584717456),(1436,810742502202245148),(1437,119311441715360),(1441,136354877857822),(1448,10470252679),(1458,1022435325195247754),(1459,1121502422705234089),(1460,133605160050823),(1463,139104933011644),(1465,136903225057464),(1466,136904768585912),(1470,1035941169831927838),(1473,106114684625049),(1478,810742502202212376),(1479,105561371598912),(1480,1053941280395296874),(1481,927840490828922958),(1482,549472143847800858),(1483,481917598943272974),(1487,216198623187427345),(1488,1139547611231748280),(1491,481918149437243418),(1493,963853886832238615),(1495,1053942371987087403),(1496,963870386016215063),(1497,126456051982451),(1498,1035926881885814886),(1503,16309215386),(1504,133605092892873),(1508,549472143847866394),(1514,1121523315305357481),(1521,4501275802401721540637),(1526,9150688561780017922200),(1528,463918595744325646),(1529,128656685883470),(1534,1139535513248047272),(1538,136355146326136),(1540,4611978786491987329056),(1543,15704481822),(1546,15704498299),(1548,10537345169),(1549,4612194960923368349713),(1554,12953297050),(1555,128655075270710),(1556,1080992560945946667),(1557,792729753094307879),(1558,106115221594269),(1562,549472143847866410),(1563,1310747),(1564,119311039062169),(1569,720643014615588906),(1571,113253590360079),(1572,4169256928722756698144),(1573,14497251535),(1574,13892821145),(1581,136903761567889),(1583,136903090774173),(1584,1117010369157455950),(1591,11744690234),(1593,1080949682677350433),(1599,9150233644879191466009),(1602,1117024663345487984),(1611,131957099815024),(1612,69521167673662056447795350),(1616,136355684073591),(1626,1117024656970113136),(1627,1080990362393010288),(1628,1089997567486255182),(1630,4501487472134567878682),(1639,8855473062466562695215),(1653,1080990368768385136),(1654,4169428079254035619857),(1657,463901001410535438),(1658,355810211233259542),(1660,69520835334980020468138031),(1672,83571139043352),(1674,128653062004760),(1678,74962256217145970110169232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284451e83510329 0x1114625896709ce 0x10842b3856508b2 0x164412981ad16de) (w 0x3c602a831f0b1e 0x6ac0f1805d0136 0x6bc3fe82468137 0x89410682430322)) (q (w 0x11f4190815702a2 0x1541b082ad03c6 0x16b43a1410f80ba 0x9742a841958e92) (w 0x4c40ab81630166 0x6ac18f832304f2 0x76c02a809b0466 0x8b44d6409b80ba))) (q (q (w 0x6040ad86e3045e 0xda438382330306 0x2cc61a86e28167 0x76c2ca84a7094a) (w 0x1740e28195059e 0x171c0228a4a8167 0x30d42dd815f045e 0x12ec37182db172a)) (q (w 0x1654383874f0166 0x8e404d82cf03b6 0x6040be815b032a 0x8cc0c1821909c2) (w 0x76c2cd886d00ba 0x21a059c05d041a 0x154059816382ae 0xc22059c05d06c2)))) (q (q (q (w 0x15400f811f0182 0x2cc0f540c18466 0x2e82059c1db0b36 0x8a208fc7e5050a) (w 0x79c0bd81f30042 0x105c213859b03d6 0x76c1558bd5023e 0x138402a80b301de)) (q (w 0x265c3f281588043 0x16540108ac717fa 0xb3c07781db003e 0x26c05982e505d2) (w 0x4445da402180aa 0x44656389971722 0x79c1bd82030d8d 0x15400f859b03d6))) (q (q (w 0x179c0acc05d03b6 0x1740f1802109ce 0x55c0ac402180aa 0x44415581af064a) (w 0x2cc17282e9003e 0x44601080550136 0x1244563814d1671 0x76c2ca80210222)) (q (w 0xb9417482eb059e 0x8602a809b0166 0x17402a81570121 0xd141738c430123) (w 0xb3c05982eb0042 0x76c02a85950136 0x1ac2db402180ba 0x15448483a905e6))))) (q (q (q (q (w 0x1ed4223844911b2 0xd84010805511c6 0xb9c1a2809100ba 0x17402a836100f2) (w 0xc8414d831e8123 0x26e02a819704a6 0x105c2c88a3f099d 0x6bc553811f0ae6)) (q (w 0xc8418f8157021e 0xaac010805d01de 0x2a9a059c09100aa 0x8418c821b1526) (w 0x90a087c09100aa 0x198a088c20d00ce 0x80c033866f075e 0x6da033c055003e))) (q (q (w 0x180c30280bd045e 0x19c2fe837b0bf2 0x1384088811f002e 0x4c423a8157154e) (w 0x2cc08783251706 0x76c02a801f0556 0x244010805d01de 0x1da404c89c880cf)) (q (w 0x17402a81570222 0x26603380910042 0x2b2403a8a931725 0x24401080550ed2) (w 0x2c72059c09900ce 0x1c40e2856f084e 0x2294190807504ae 0x154059847d0486)))) (q (q (q (w 0x19c048802100ba 0xecc00e40678132 0x85c0e28323142e 0x90c088807502ae) (w 0x3c200ec17300aa 0x154174817303c6 0x840488067003a 0x19c00e8a4100ba)) (q (w 0x76048802100ba 0x1f94292869b0f8d 0xba417281968043 0x16b4374405d80aa) (w 0x7c08140678dc6 0x1d74528407180aa 0x58c54984471662 0x1c602a80710892))) (q (q (w 0x111c0f2840b09a1 0x23ac00d80c10b2e 0x7c26d80710432 0x1c618d801d00aa) (w 0x17e430d8207060d 0x55c098801f007a 0x72048c07100aa 0x1e54121409989b6)) (q (w 0x1aea059c59b0222 0x30602a801f14f2 0x7c487805f15f9 0x1e2a02fc41700aa) (w 0x12b419a843903b2 0xf3c4ad85910986 0x7c20b8a0700be 0x264059801d02a2)))))) (q (q (q (q (q (w 0x4c40ab831b0122 0x2dbc168805500e2 0x4c418d80910166 0x1540388157003a) (w 0x5c11782a480bf 0x4c406080b311da 0x15400f82070036 0x12b454f89fa8183)) (q (w 0x54400f80c10956 0x2cc18b82ff003a 0x55c18d80910132 0x306038813100aa) (w 0xefc22d853511e5 0x256c20b8b730312 0x17c17483170182 0x264059801d09ba))) (q (q (w 0x1540ab831b0122 0x1afa02fc0710262 0x191433189010a26 0x4c40f1801f00be) (w 0x1c402a815102ae 0x1c62d8863480bf 0x163a048c4d30039 0x1740bb81e30136)) (q (w 0x26e02f809106c2 0x60c1798b9f0bed 0xc7c34381f3042e 0x93c02e819709b6) (w 0x7c02f809b0566 0x74269801d00aa 0x26c04883608137 0x1c431c409180be)))) (q (q (q (w 0x1543d6832480e3 0x3342fb409b849e 0xbcc03281e88167 0x1cd40f9821b02be) (w 0x9e414183250e16 0x1542cd859704ca 0x6ec12781830336 0x165449c8b950372)) (q (w 0x26434381830b2e 0xd1461b82cf049e 0x5d402a801f11a2 0x17da032c05f0122) (w 0x17c1278065017a 0x55c05982f280cb 0x166c12780650262 0x134c038805f00aa))) (q (q (w 0x6d202fc01d00be 0x55400f84470832 0x16dc10882f300d6 0x17c0f780551282) (w 0x134c00e84db0d0e 0x15402f8849003a 0xb9c05e87fe803b 0x93c03883450bee)) (q (w 0x5440aa813109b2 0x166c00e808d0646 0x20542fb405f80aa 0x94c190815105ce) (w 0x65c0a48071049e 0x8541a2820b041e 0x166c00e808d00be 0x2eaa02fc58f00aa))))) (q (q (q (q (w 0x2dbc02f4065867e 0x166c00e838c80d7 0x9c01481f08123 0x2a143c583cf01b6) (w 0x75422283351422 0x10842c88567099a 0x7c105806b0b1e 0x234048805f055a)) (q (w 0x9e02a859b003a 0x36c50788bd0871 0x1f1c2978567021a 0x2ba42c7800f0022) (w 0x2d9c00f8091004e 0x1e402f8769055a 0x1542cd801d011a 0x2ce440a8ac68023))) (q (q (w 0x443c78b8d132e 0x2d9c00f876900f2 0x74046805f055a 0x163a008c0550b36) (w 0x138c337845110c6 0x8bc33885970b2a 0x198c03580170cca 0x442cd801d011a)) (q (w 0x23426f8055003e 0xa8a008c59b003a 0x162a013c59b003a 0xb1c224845f0712) (w 0xc6418a805d09c6 0x740468215041e 0x9c02a80110b36 0x58c03d81f08053)))) (q (q (q (w 0x59443b800f0016 0x166c00e808d09ca 0x4417282e90052 0x97c008400f80aa) (w 0x2b4615826680bf 0x71c02f80ff141e 0x81c4fd8a1106e6 0x9c174801f0b2e)) (q (w 0x4442484e502ae 0x74046802915ee 0x3c15582ff0b36 0x17e00b822f00aa) (w 0x165402f8507011d 0x8bc28e80270b2e 0x269202fc525002e 0x162c180802702da))) (q (q (w 0x3c02f88fd082e 0x2a4524405f80aa 0xaac02f823b0042 0xb94174801f001e) (w 0x3e01380550022 0xbcc2fb84bd0b6d 0x74046802189b2 0x244010405f8b36)) (q (w 0x84c007801f0036 0x7404683250262 0x298402a80290b36 0x4400f83d31492) (w 0x23401384e3034e 0x8602a859b003a 0x7404684d900b9 0x204a02ec0110b36))))))) (q (q (q (q (q (q (w 0x7c22e88e314c2 0x9c18b84e3034e 0x166c00e808d09ca 0x6a035c0550022) (w 0x4fc03583d100be 0x1c427281ed05e6 0xc5c26c82e70666 0x44175801f0042)) (q (w 0x3c02e8b83004e 0x166c00e808d0052 0xac468e402180aa 0x146c52d81ed0a3e) (w 0xc5c26c833309ca 0x138c0d38011003e 0x1542cd801d011a 0x1942cf4027804e))) (q (q (w 0xbac02fc2e70bee 0x9c19281310022 0x3c02e8b830042 0x136402a80290b36) (w 0x862cd801d011a 0x9e2cd801d00fd 0x44175813100be 0x166c007805d1706)) (q (w 0x17da02fc02900aa 0x17c26c809b00ca 0x234007805d1706 0xa402a859b003a) (w 0x9fa007c021002e 0x6c20b82ff1896 0x40409881630556 0x9c1278af70cc6)))) (q (q (q (w 0x166c00e808d041e 0x191417282e9132e 0x44175801f001e 0x1904311402180aa) (w 0x83c5c186630042 0x7c00789970c8a 0xba42cd801d011a 0x15400882e505d6)) (q (w 0x166c00e891a801f 0x4c440e8c6e8043 0x199403281570c0a 0x2341078af702aa) (w 0xba4563859b003a 0x7c00786bf05ca 0xd12008c0550022 0x234007801109b2))) (q (q (w 0xd82007c59b003a 0x74046800f09b2 0x3c12140118b36 0x19a014c0110636) (w 0x1f240c8805d902a 0xc9450b847d0ff6 0x1542cd801d011a 0x9c11980290022)) (q (w 0x24340e2405f801e 0x166c00e808d09ca 0xa40aa80650ff6 0x17c0ab820d0466) (w 0x17e007802700aa 0x82c452847d1859 0x17c1078027001e 0x166c00e808d00aa))))) (q (q (q (q (w 0x10ac02e87fa80d7 0x1ac0c882330022 0x176014800f004e 0x82c23e85730021) (w 0x74046805500be 0x17400780270b36 0x1ac41b819080e3 0x8cc01480650ff6)) (q (w 0xab4033800f004e 0x9c02a800f0022 0x3c18c844c801f 0x8402e80710456) (w 0x74046805f041e 0x9ac007c0550b36 0x7615880168023 0x862fe813b0bf1))) (q (q (w 0x840a2813d0c35 0xddc1e284328043 0xa61d983a2804f 0x1c1988027069a) (w 0x312a013c37700ee 0xeac1d18007152e 0x1c4c03b8377004e 0x1560078536804f)) (q (w 0x20202ec00f0515 0xf3400b405f801e 0x1ae28b801680cf 0x5a038c519002d) (w 0x144400b407b88ae 0x206285801680ff 0x5a047c00f0625 0x14ac00b40918a4a)))) (q (q (q (w 0x26e1e480168133 0x5a054c3d3002d 0x143c00b40ad87a2 0x30629380168167) (w 0xc3a066c237002d 0x13fc3f140db801e 0x3c64c1801681df 0x5a081c8ed002d)) (q (w 0x23a400b410d8666 0x4463be8016821f 0x12da08fc9d9002d 0x28bc00b413f801e) (w 0x52627f89fa828b 0x5a0a6c00f0399 0x299c00b40e781ce 0x56627f8a7482af))) (q (q (w 0x23da0afca8b002d 0x2b7c00b4163801e 0x5b6007880682cb 0xc320b9c7e5002d) (w 0x3c15c4175801e 0x5f65b4801682ef 0x5a0c0ca5b002d 0x2efc00b41839782)) (q (w 0x6465b780168313 0x20820cac00f1031 0x3c3b7419789fe 0x6ae27f8ca08337) (w 0x29f20d6c4ff1971 0x3c23241af89fe 0x6de27f8576836b 0x5a0dcc693002d)))))) (q (q (q (q (q (w 0x209c00b41bb88ce 0x71e27f8782838b 0x5a012c4ff0049 0x13fc3f941cd9122) (w 0x7662e4801683ab 0x2e2092c125002d 0xe2c00b40b9801e 0x77e00784f283b7)) (q (w 0x5a0f2c39f002d 0x13fc0fa41e988fe 0x7ce136801683e3 0x5a0fac65f002d) (w 0x13fc0eb41a98352 0xde27f803683af 0xb820fdc27b002d 0xb1400b400f801e))) (q (q (w 0x11e023801683ff 0x22002c005002d 0x23c400b400989fe 0x5e04a80168407) (w 0x4204ac6970dc5 0x1514008420b8a96 0x83e2a48010841b 0x192108c5bf0021)) (q (w 0x137c588421382aa 0x105c0ea805c842b 0xf640a442178d7e 0x18400841498866) (w 0x1840eb80108433 0x85c00d85470437 0x8762168010842f 0x244419a840f03e5)))) (q (q (q (w 0x7640c180670702 0x191409986628307 0x163a110c1ef0c46 0x1b044d882eb0396) (w 0x188c11086630276 0x2b8a0e5c13103de 0x111c190891f01e6 0xa4c09c82eb0c46)) (q (w 0x72c30181310cc6 0x191409a866281e7 0x3ce0e5860301e6 0x4d431181ef0c05) (w 0x72e32286630266 0x42110c0a500d5 0x1f6400842258156 0x4c421680ab088e))) (q (q (w 0x1dfc10e422981e6 0x2ac0e5816f056e 0x4e433140ab81e6 0x2ac11486230c06) (w 0x3ce41680108157 0x1afc366844f0da5 0xbac0c786c08397 0x2c0c0e581fb059e)) (q (w 0x306421680ab077a 0x85c0b782b70efe 0x63e0a7844904fa 0x163c22388e317d9) (w 0x198a0e5c15105d6 0x7443b983c1053a 0x1b440e586c105f6 0x6c311838f0b7e))))) (q (q (q (q (w 0x72e1c785bf044a 0x1afc0558c090da5 0xe3c2df82fa83f7 0x74402c81f2843b) (w 0xd640fd821d03ae 0xe3c2df86d10d82 0x54459d814680b3 0x1e0202cc1cb00b2)) (q (w 0x279a02cc05909c2 0x6c055866300c2 0x22ac1b881d88397 0x10da0ebc2170396) (w 0x85c05580670d52 0xcbc1e0891083f7 0x7ec00d842f1316 0x1b4431181d70112))) (q (q (w 0x1642168663042e 0x75c034866283af 0x164362818f0c06 0x7ee5d9821a83af) (w 0xe4a10dc2170889 0x180c08b892112c6 0x1b1421686630156 0x85c10d83a504fa)) (q (w 0x86c27081fa8437 0x876103881c8437 0x180c112cc1b0cc5 0x3ca114c6cd031e) (w 0x8a436982ed12b6 0x10b42708c5f0d82 0x33a079c0510d7e 0x8943698191059e)))) (q (q (q (w 0x63c301821b0cc6 0x10ac20b821c819f 0x180c21680ab088e 0x63c06786c102a2) (w 0x1b3407986c50cc6 0xeb433d40cf8d7e 0x45c067842d0156 0x5a079c663031e)) (q (w 0x3cc20b8b0d0222 0x33c26b80cf0436 0x33c6268058819f 0x3ce61b892080b3) (w 0x23442c884c3123d 0x544175814700f2 0x10b405580f280f3 0x1640c786030d8a))) (q (q (w 0x72c31140f38cc6 0x45c1f380f30296 0x3ce3318059031e 0x1640eb81830889) (w 0x3cc00d80cf0436 0x1640a5816080b3 0x4202cc0f30036 0x7340c440cf80a2)) (q (w 0x2ac094411182ae 0x45c271893c822f 0x69c1a38409016e 0x3fc0ec811106e2) (w 0x22ac0338663086e 0x11ec1a5411782fa 0xd4c1ef833506da 0x294204820300d6)))))))) (q (q (q (q (q (q (q (w 0x14c08b867f013e 0x44403381d9086e 0x45e0558cf480a7 0x2ac02c81ef07c1) (w 0x1a9c08b8207009e 0x1afc26e84df0d8a 0x227c37d404f80a6 0x36400441178346)) (q (w 0xd41c782108013 0x2d0a0a3c4e10142 0xe3c2df801112b6 0x51c20e84e1006a) (w 0x9e407480d282a3 0xecc01081931892 0xf6c4458673088a 0x199c1c785bf02a2))) (q (q (w 0xff402d80d5003e 0x187a074c0a3028e 0x18c03b87af09ee 0x2dc1c785bf0052) (w 0xff402d801f0146 0x4c417e402981aa 0x16fc272808d01f6 0x3a41fe80b7071e)) (q (w 0x4640a1407780c6 0x134024812d0262 0x7c05b838f0b7e 0xf7403180e90052) (w 0x843b6404980ee 0x2dc03180490f5e 0xff402d801f0146 0x126074802901aa)))) (q (q (q (w 0x15cc4bd8b2b04dd 0xa3c30a856f16e6 0x138413c881b0bf2 0xe3c2df8021011e) (w 0x3541fe80e9016e 0x189a026c01f0eb2 0x1394046804d0062 0xa402484d70746)) (q (w 0x7c05b838f0b7e 0x14a2014c0d501d2 0x139426b808d1596 0x16fc3d7861f0276) (w 0x3a400f80a3071e 0x9e406a83fd00b6 0xaa2018c02906ee 0x1262b785730166))) (q (q (w 0xc445d83770051 0xa605183fd00b6 0x34404e820b0bb9 0xecc22240318146) (w 0x4b41f9840b02fe 0x374124877b0082 0x16fc272808d0062 0xd41e080b7071e)) (q (w 0x138401480a301d2 0x841d989ae8063 0x28a4009404d887e 0x4f402680d1046a) (w 0x7c05182df0062 0x1eca018c02901d2 0x251c094404d8262 0x13405b838f0b7e))))) (q (q (q (q (w 0xc41bb80e9016a 0xa8402440298052 0xc43bd83f88063 0x1394270834d152e) (w 0xc602083370782 0x104018854707f1 0x37419b83c1016e 0xa420080a30056)) (q (w 0x111c07f81a48053 0x16fc1cd8c390872 0xdb43304031871e 0x2dc01880498746) (w 0x38c011802b01be 0x26a018c0290146 0x12420e855f1622 0xe3c2df84d70ce6))) (q (q (w 0xc433b866f09ba 0x38c011802b01be 0xc627080290146 0x111c1ed80ed0add) (w 0xc42158049083a 0x38c011802b01be 0x1b52011c0290146 0x8a014c1170346)) (q (w 0x17841e14023856a 0x17a41fc83d7012e 0x4a401f80730672 0x2954404402b825a) (w 0x1284316832d0652 0x2bc33440318dae 0x1261948327007f 0x1d92026c7650d59)))) (q (q (q (w 0x1c0c2a6832d064e 0x153426c804c80b7 0xcb419384d50e06 0x18e3af870a809b) (w 0x1c1c19683270ebd 0x23e02486fc80ef 0x16a01fc03f0df9 0x1ab402486fd09c2)) (q (w 0x16e04786ac8093 0x18a04bc4e1069d 0xc9c36b813f00a2 0x1343838703065a) (w 0x1422026c04909c6 0x1c0a031c32b065a 0x124026854d09c6 0x136c01887048093))) (q (q (w 0x1da04ec4e3009b 0x18b4251407789b2 0x24743868103096a 0x1c2c382832d0652) (w 0x1c0c26c870700ee 0xfa03bc4df013a 0xc9c356832909ba 0x1dc018403f80ee)) (q (w 0x36a018c03f0e0a 0x18c018403f8262 0x1de16a8be280c7 0x1d7c38584170ad5) (w 0x1d6c24284d70e0e 0xc9c01a85030a3a 0xc42a2832b065a 0x124361804d0e06)))))) (q (q (q (q (q (w 0x15ac385405b80b6 0x1d6c2058555090a 0xc9c281851d07e2 0xc42a2832b065a) (w 0x16c37f804d0e06 0x13401a808e809b 0x13635680490d86 0x8c4169803f1409)) (q (w 0xfc42e685c50dfe 0x155c2aa87070b9e 0x1d6c3af81a1030a 0x18c281824108da) (w 0x1a24380832d064e 0x1bac19580030002 0x78c02486c3003e 0x87c018853d009a))) (q (q (w 0x124361801f0e06 0x17aa000c09d0e16 0x9dc2b580b7082e 0x11b43ad817b090a) (w 0x18c28182270a3a 0xc9c04e87030a8a 0x4018832b065a 0x13410a80490d86)) (q (w 0x311c09540018062 0x85404680350afe 0xc61e784368007 0x189c30381390ccd) (w 0x25e445540218042 0x18d201fc06703e6 0x1841054049883e 0x3e40dd8166809b)))) (q (q (q (w 0x15142a6804100a6 0x23fc0dc405b8a96 0x1b343e7808c80c7 0x144c3bb803b033e) (w 0x39437186550b4e 0x3fc05280610ce6 0x13e4392408f8212 0x1d0c0588cbc813b)) (q (w 0x29407f859303fe 0x28e08480950dc6 0x7fc3a18c29174d 0x42404a86e301fe) (w 0x101205ac061011a 0x32d4392808f0092 0x864053809f0a8e 0xa9c33980ff0006))) (q (q (w 0x28c36681090dea 0x18404680b500c2 0x9c413c81de8007 0x29404f801f0dea) (w 0x42432a86e30ce6 0x1b8c41880548093 0x72047c0490d9a 0x29404f80f90682)) (q (w 0x1b3433980ff013a 0x184200ec08f0092 0x19cc639813503de 0x42400e80498caa) (w 0xec0cf891a803b 0x4a406585130e4a 0x1954371867301fe 0x7c36681090092))))) (q (q (q (q (w 0xa01dc061003a 0xe00e803b09c6 0x2e542718c290119 0x1ec048874f05ae) (w 0x6240e2806b190a 0x167400180a9019a 0x18400f86f50dc6 0x151c0188724803b)) (q (w 0xc366801d0063 0x15240548436803b 0x62200ec003003a 0xee0018ceb196e) (w 0x7455b803101cd 0x10da00ec03b0006 0x42001c0a90006 0x1840018831003a))) (q (q (w 0x46030816c8007 0x4a200ec5130ca9 0x1840f3403180c2 0x1ae03081ea8077) (w 0x4b2046c0610621 0x184095408f80c2 0x27e030812e813b 0x16e2051c06101b5)) (q (w 0x42de40a58002 0x2a60308aa0814f 0x2072036c00100d9 0x1840cd40b580c2) (w 0x36e030855e81a3 0x312206ec0610369 0x18417d40df80c2 0x2e600080b881c7)))) (q (q (q (w 0x502072c0610b69 0x1841f640e980c2 0x15e000805681db 0x17a07dc0610521) (w 0x4007405f80c2 0x40e0308792801f 0x832084c0610365 0x184015411780c2)) (q (w 0x18410740018002 0x18603080ce8057 0x1792067ccf51011 0xfc0d340038006) (w 0x4a62a085628233 0x862076c01f01d9 0x58c306412b99d6 0x1bc43288027199e))) (q (q (w 0x42c00f838f0dbe 0x152c27084e51012 0xd410c80670082 0xb7436a402789ae) (w 0x18fc007412d8cce 0x3a097c5fb0c9e 0x144c30286dd0d02 0x28410c412f825e)) (q (w 0xd0c096812f026b 0x23415d803a825b 0x9c454412f813a 0x3f40a140278b96) (w 0x10cc011815881fb 0xddc006800709c2 0x6ac10c4007804e 0x1e27280068047))))))) (q (q (q (q (q (q (w 0x862013cb110431 0x44441641398d62 0x5dc35f41419766 0x6c01880cb0d96) (w 0x69c0a080ff0222 0x50e00385cb09ba 0x1b4c25a82cf0b21 0x49c35f89bb172a)) (q (w 0x3fc16586cb175e 0x1c2e58b110216 0x49e272880909ba 0x2c4402a80110dbd) (w 0x4402a86e08023 0x50c58881270023 0x303c09f405589ba 0x69c0a081278cca))) (q (q (w 0xf0457d8ab0827f 0x34088801b0302 0x1540558131034e 0x3600384dd027e) (w 0x2ac0068b110021 0x1c26e813f00aa 0x1fc321400789c2 0x3443aa400d834e)) (q (w 0x137c40440118e82 0x1fe3bd821880ab 0x1892075c0eb1011 0x4fe36c866503ee) (w 0x1bca0a1c1970431 0x138c40441479146 0x55e10080b882a3 0x58e404815980ea)))) (q (q (q (w 0x22aa0b6c7db0431 0x5de09884471212 0x7d20bdcc7f0ced 0x105c00f8079004a) (w 0x940db81d8804b 0x22ac1c0817b00be 0x1e1c2238449082e 0x2ac098803d02ee)) (q (w 0x10641f14025803e 0x13644044025804a 0x5de2728808807b 0x5a40bdc16701f1) (w 0x2b6056822082fb 0x820bfc34f0431 0x584012843f02de 0x4dc33240258262))) (q (q (w 0x4f43d741378c8e 0x862009c5d90026 0x3bc10c41819686 0x15fc09b8b8e81df) (w 0x177c1b54137806e 0xcc40924185814a 0xaa023c411008e 0xb5c072402b9622)) (q (w 0x49605385d081cb 0x19ca0c7c4bd0c09 0x56c03540db81b6 0x20b410c406b82ba) (w 0x236167808c82b7 0x542027c0cb009d 0x311c0ab415d8206 0x64e34086dd02af))))) (q (q (q (q (w 0x3a608180e90c11 0x3f205dc0bb10e5 0x61a07ec13103f2 0x660ce8019024a) (w 0x29a2092c53d004d 0x1d340cdc85100ea 0x138c09288090e36 0x1452092c4d509b6)) (q (w 0x41c0828b970032 0xbc0ae8abd19ea 0x1bb4342846304b2 0x2c4409280ee8033) (w 0x17440c340ef89b6 0x3be27080ee824b 0x39c11e816901e1 0x8f40be41698112))) (q (q (w 0x8620bec06701ce 0x138c0b14187892e 0x1cd435084d50e9a 0x1d320b1c53d035e) (w 0x1cd4350871b02b2 0x1a040ab86e282b3 0x5bc55341578dba 0x2a9a0d0c08f1076)) (q (w 0x23e047883b04fa 0x136c58881630431 0x1b5400c86f282c7 0x9ca00cc4db02c6) (w 0xbc406b81e9073a 0x164420c84ef120a 0x2584222817d10fa 0x6244888643047a)))) (q (q (q (w 0x66a06bc0670306 0x1046308c850a82 0x136c271880901ae 0x9ca0b1c4d50032) (w 0x33405681e90f12 0x5a407884ef16ca 0x190c0448189047a 0x3943e140ad80ce)) (q (w 0x58c05687d5190a 0x33600c84db09aa 0x8043cb81ef0c69 0x38c0ac40e59012) (w 0x1a0402b40e39012 0x180464b85a50402 0x202426a80e317e6 0x15e06684db09c6))) (q (q (w 0x492056c0d70159 0x145401d80a7033a 0x33d408381050192 0x2af4056804102ba) (w 0x1bcc01786ed037a 0x6402b86850daa 0x6612c84db08c6 0x1e640a4810b0331)) (q (w 0x136c1a18449088e 0xbe00c80250262 0xbbc08980330015 0x42c1c380130b22) (w 0x1e645818335085e 0x112447184470352 0xd0c07380250262 0x1d1c27180ea8017)))))) (q (q (q (q (q (w 0x150463087d5190a 0x2c012804b0272 0x6401780fd0112 0xa5c37d401389b6) (w 0x4c36a86f90dea 0xbc07e80890016 0x136c00c80250096 0x1f64101400b89c2)) (q (w 0x3fc01880b700ca 0x2c3bf80530312 0x74410c401381de 0x4e400984db0016) (w 0x1f02009c4db0026 0x111c086840b0bae 0x1dfc07780fd0272 0x4c4012804b0156))) (q (q (w 0x2e26d800b0026 0x4c462689e30041 0x134c58880228027 0x64c40440198016) (w 0x6ac10c86e3042a 0x17426e800b0032 0x6ac013800b0356 0x13e402040198016)) (q (w 0x18340a780148047 0x645c78218802b 0x86200cc00b0356 0x7b2013c00b1352) (w 0x62403f402f829e 0x48c000403381fe 0x2c019403b87f6 0x10f440440338032)))) (q (q (q (w 0x15e01a84df0db2 0x622044c5a500a9 0xd9c05740ad81fe 0x3fc26c88090872) (w 0x10401a86d90672 0x1b7c00c8033015a 0xe0c4d240af8016 0x15c05880b30b16)) (q (w 0x2bc21b843906ce 0x10436f86e901fe 0x2c00c8033015a 0x189417c818e80af) (w 0xdd414e815f0db2 0x7441e0843911e6 0x10402b86bf086e 0x6437386e9015a))) (q (q (w 0x15d202bc03301fe 0x194c38a846b02f2 0x160426c880909a6 0x2b601a82c30202) (w 0x301438d80890e99 0x22432a40af806a 0xa3c68a40b18532 0x137c46d80a30296)) (q (w 0x33d405f80e48167 0x2c405988090b46 0x9140a5862a8163 0x192c26f87991012) (w 0x1040588bf30e2e 0x10dc033809b0872 0xafc08080ff015e 0xcc00c80ad006a))))) (q (q (q (q (w 0xa0447c40ad80ae 0x32c43d871a815f 0x1cfc60286d106ea 0x96c02c40b18b3a) (w 0x6241e080410162 0x2b405784370872 0xcc02b8101057e 0x15e00c800b01fe)) (q (w 0x1832056c7810431 0x152057c63103de 0x2ce1fa80b180ea 0x202410c810307e9) (w 0x3d40bd40cd89b2 0x35e0e2800700ce 0x272066c4d70199 0x66c40440b38166))) (q (q (w 0xb3c00a4005800a 0x89c03b8bc90ca2 0x27403481a701f2 0xfd405980050a7e) (w 0x163bd80cd0b32 0x1406b8773034d 0x59a002c77b00ce 0x86200ac1dd047a)) (q (w 0x2c0138011000a 0x2c05680570032 0x19c06c8014800b 0x5bc2774011834e) (w 0x29740178b50802b 0x69c008811f0312 0x1a4404860509be 0x19c1b7809d188e)))) (q (q (q (w 0xc2008c0350db2 0x12842c180a5018a 0x345203bc0410d02 0x1cc03b81ef09ea) (w 0x104054809d00de 0x4601a86d90022 0x27403a84d317e5 0x1401a84d91012)) (q (w 0xb4c220406f80ae 0xc4062806d02d6 0x20245658287051a 0x1c5c388868b09be) (w 0x10404e80b10e36 0x1b60088035007e 0x5623080670029 0xc405f81ef1a29))) (q (q (w 0x1a430780150082 0x1bc0368bf3013a 0x15c00580110b02 0x4600c8005006a) (w 0xd404e88d50079 0x54044874e802b 0x4437486b1049a 0x460028057006a)) (q (w 0x27200ac9790825 0x13c01840698162 0x1be02b806880db 0x2f410180150c55) (w 0x14c26e8031016e 0x64036401580ce 0x15c03780150082 0x8a00ac0190022))))))))) (q (q (q (q (q (q (q (w 0x540d38c270222 0x2c02b80050022 0x137c60a40058032 0x4601a86d9019e) (w 0xe5c1be80450309 0x24c09180c917e2 0x62402087910022 0x1b7c340858501fe)) (q (w 0x4601a86d90af2 0x4404e88d500a9 0x2c0138c15006a 0x4600c80050b0a) (w 0x14008857b0065 0x89c08c80f8802b 0x1fc16b857b1792 0x2c008857b002a))) (q (q (w 0x622008c0050032 0xfe200ac0ff0032 0x10e41e083750f22 0x86460a80cb086e) (w 0x161407f80150082 0x1afc0058781000a 0x9e01880158022 0x2f410184190c49)) (q (w 0x1afc00c8027016e 0x1afc00a80230022 0x443c081950022 0xea002c00b000a) (w 0xfc21c804106ce 0x18a008c68501fe 0x44034401580ce 0x1bc425480190dda)))) (q (q (q (w 0x61c26e80050016 0x1600580050952 0x2c002802500fd 0x113407b84328023) (w 0xfdc1fc840b0782 0x10cc20586948033 0xfec1d28367089a 0xce400c812117e2)) (q (w 0x66012804b0262 0x8e54e80810a69 0x266459883350f82 0x112447181d3088e) (w 0xd0c098857504c6 0x26c0d84027826e 0x7bc01783a5055e 0x9402581310892))) (q (q (w 0x3f401380338686 0x4ec00880af026e 0x4c0058005027a 0x1bc2008c0050686) (w 0x8c4bc40198032 0x1dec00c86ec8047 0x14008800b004a 0x1600283430026)) (q (w 0x804005c06b0171 0x134020401180ea 0x2440a282228033 0x84c223402780ce) (w 0x1160d081508077 0x194022403b8076 0x1b9a01dc03b0832 0x2ec312404580be))))) (q (q (q (q (w 0x1b9c02281b703e2 0x75401d804100ba 0x3b42234045803e 0x13610b86c50d7e) (w 0x1ac2022c01f008a 0x3fc074405783a2 0x44421b807b03ca 0x138c404801f00ce)) (q (w 0x3fc6124045808a 0x32c02fc0311076 0x2024022804100c7 0x54c322404589c6) (w 0x11436286bf00b2 0x11600f84e31012 0x11e033810f008d 0x1afc32288610a25))) (q (q (w 0x10403180f300cb 0x7c2718809008e 0x316c5534063808a 0x3840a8808f1076) (w 0x11401d80410196 0x138400f8063009a 0x116060898c8077 0x191c0f881331a21)) (q (w 0x86201bc037036e 0x12c2a7804d80ae 0x7c01d80ab004a 0x2ecc02e403b89b6) (w 0x235404f4063803e 0x72405381be80d3 0x48c2d98cf30086 0x202408180c3018e)))) (q (q (q (w 0x1b7c34084a109be 0x10e00f86bf0076 0x1b640218cf500a9 0x10e01d806309ba) (w 0x2dc02780150081 0xec26e801f0086 0x5402f8054802b 0x12bc038401589ba)) (q (w 0x26c1858433120a 0x238c5f6842f0b16 0x10e46b8799088e 0x13e00f81a900f1) (w 0x7c00a802502b5 0x15fc01b405f8076 0xde02f8051002a 0x309402780ff00d1))) (q (q (w 0x7c055804b0196 0x9426e805f00a2 0x7f2031c037002a 0x18c02182050266) (w 0x14400a80250262 0x208a01bc03700be 0x33e404f82c10b82 0x7bc55380630092)) (q (w 0x12c065803b006e 0x7c00a80ab004a 0x137c40484dd00be 0x5409881ce806f) (w 0x5040264015806e 0xec00f8015034e 0x86201bc2d9002b 0x5b201bc037012e)))))) (q (q (q (q (q (w 0x1f6c093403b802a 0x5cc0f081da8093 0xb6016815080bf 0x172031c05102fd) (w 0x5402ec665069e 0x104676805480d3 0x19bc0f785fd02c2 0xfc021406b802a)) (q (w 0x19ac034804f00d6 0x10e00a867309ba 0xfc0208b7d0251 0x55430d805d09ba) (w 0x13400a86770086 0x19e201fc34f003e 0x543328673089e 0x223c4044043869e))) (q (q (w 0x13e5738808809b 0x70a02ec1e307fd 0x24404406983c6 0x12e012804a8013) (w 0xfe26d84d3007d 0xfc26d84d30085 0xfc1648060807f 0x15c01d403f802a)) (q (w 0x17f201dc01f007e 0x19cc3388087005a 0x10c01681c08087 0x1994338866b0ce6) (w 0x18c01f8037002a 0x1354031402d8076 0x54331803b005a 0x5343324015803e)))) (q (q (q (w 0x54002801f8cde 0x19bc26980da805b 0x37a01bc015000a 0x18f404c802f0316) (w 0x28c16782d50b1e 0x71c269802f8ce6 0x199c3328037101e 0x96400a80050236)) (q (w 0xcc01183be806f 0x13743cc899911c6 0x203c1a181cf0892 0xdc0988219026e) (w 0x54002834f0cde 0x18c00a80050cee 0xde1d381088047 0xee33982510cf1))) (q (q (w 0x8a01bc0370c0d 0x22b4201402389b6 0x10ca01fc41113da 0xaa01fc03f06da) (w 0xbdc02f402b8046 0x11c00d404382e6 0x1401180488037 0x6c1a74023802a)) (q (w 0x184011401b8a9e 0xac12c80230036 0x19dc01a80d08037 0x1400d86630cde) (w 0x6c0fd4023802a 0xd602881168057 0x1862024c0050301 0x5402440578a26))))) (q (q (q (q (w 0x17e00a81468093 0x212011c4e10045 0x1440d380431766 0x1b3400a86c10046) (w 0x138400d86d302ee 0x1afc36084dd04a2 0x6c36680150156 0x1bc2021c4d702ee)) (q (w 0x8c0288015022e 0x144042817680c7 0x2340c8406b8046 0xfc1e785dc80db) (w 0x1c12481970a8a 0x5dc26e8051010a 0x10c01182490006 0xc7201fc063000e))) (q (q (w 0x18c01f806b0a8a 0x8c124800302ee 0x8a001c0070086 0x16c2ee403f80c2) (w 0x10c1248007038a 0xc26e81a70046 0x1102001c4e1007e 0x4c17140078052)) (q (w 0x135c0018043002a 0x154006804e8007 0x19c64c8a5d02ca 0x4e20b808a801b) (w 0x1832011c0350059 0xc405a882302de 0x8c00187130cde 0xac0048013016e)))) (q (q (q (w 0x20ba004c003005a 0x50a009c2b703de 0x2601680510012 0x407d81ef1761) (w 0x1914020882d0202 0x198c02c86c500a6 0xc00d86bf0cfa 0xd541348b748003)) (q (w 0x34033810f01f2 0x64006c04d082e 0xc00480010092 0x1402a8c0e8003) (w 0x600a800100a2 0x5433780130009 0x290c03687408027 0x34009860d0412))) (q (q (w 0x19bc37886df000a 0x6c00a80010d92 0x4aa000c0090006 0x19cc0028051001a) (w 0x6c00a80010d9a 0xb2000c0090006 0x1cb4008400980c2 0x32dc0d6866f0de2)) (q (w 0xc00a80090a8a 0xaf422040098002 0x2a9c2fe8a6901ba 0xec01780d303de) (w 0x1994333866b0ce6 0xc00a80050cde 0x3603080090002 0x4600a80051685))))))) (q (q (q (q (q (w 0x10403389ef0139 0x199c55e86f10a96 0x1992009c003002a 0x66000800302ae) (w 0x64402082cf0071 0xadc0018015004e 0x5c44ad40238022 0xbe20b80670057)) (q (w 0x152c47380230e81 0x1d6400c802f0082 0x4c0088015056e 0xc0008009001a) (w 0x3400c80128047 0x1a00cc0010012 0x1e0018015004e 0x44003818d0081))) (q (q (w 0xc0cf801c804f 0x6600c80230002 0x9c0f78aa70259 0x167400a8019000e) (w 0x2400680130022 0x601180030002 0x44000802f0141 0x60018009001a)) (q (w 0x136c607400782a2 0x540028667010a 0x3626d80008013 0x260008009000d) (w 0x2410c800d192d 0xb540ba400980c2 0x7bc0b780d30c7a 0x445538b968023)))) (q (q (q (w 0x199433382011602 0x400187d70ce6 0x1c00a80050012 0x4e08a85fc8023) (w 0x256c58183b70875 0x426d80110006 0x6600485470082 0x5433380370dd9)) (q (w 0x199200ec0410006 0x1d6434086dd0172 0x8e0018aa7002a 0x19c430781090e29) (w 0x8c19d8b97001a 0x643ac8aa7003a 0x542a38041082e 0x1c00880090006))) (q (q (w 0x4402380008033 0x1904324401d8032 0x5436a86670c4e 0x288c03a80568047) (w 0x8e2208022804f 0x5416781910051 0x10415b81ef0046 0x640088007003a)) (q (w 0x199c02f80828033 0x1562011c003002a 0x74020877107de 0xc55380150eb2) (w 0x1c00084db0032 0x1822014ca350012 0xbe001862b023a 0xbc511862f0015))))) (q (q (q (q (w 0x10ac02e8003154e 0x1d6455380230052 0x10400180150032 0x4400384db003a) (w 0x2545ca40018002 0x167400a82b7156e 0x30a400486e30022 0xa540038001001a)) (q (w 0x1c0cf8673002a 0x49a000c0030002 0x401287d700aa 0x2003c015000a) (w 0x1433780030066 0x4a004c02d002a 0x1c004866b154e 0xc000804b16fa))) (q (q (w 0x49a003c015000a 0x401287d709b6 0x19cc0038015000a 0x92a003c015000a) (w 0x20f40104009856e 0x40038131002a 0x400380150012 0x1242698c0e8003)) (q (w 0x135400a80050002 0xf400040058002 0x2626a8000800f 0x2e06a806904e9) (w 0xeb4001801b00c9 0x184002400d8002 0x2e150800a8023 0x2c0cb80451619)))) (q (q (w 0x34150849f0022 0x400280070856 0x41e28b0c8017 0x105c001802b082e) (w 0x5414f400d800a 0xadc03e40118006 0x1d40138a23025e 0x3c15b86088027)) (q (w 0x4c3458711059a 0x140018011027e 0x34020800b000e 0x105c00f80168007) (w 0x4d400280030002 0x2400280510006 0xc098823e8007 0x1000a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h79 h93 h95 h97 h109 h110 h111 h112 h114 h123 h125 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1191,Z2211,Z3900⟩,⟨(R Z378 u136 136),Z1403,(R u119 Z2639 119),(R Z3985 u93 93)⟩,⟨Z621,(R u63 Z1569 63),Z2919,Z4087⟩,⟨Z934,(R u98 Z1932 98),(R u63 Z3139 63),Z934⟩⟩,⟨⟨(R u65 Z118 65),Z1228,(R u112 Z2261 112),Z3922⟩,⟨(R u65 Z446 65),Z1430,Z2700,Z4013⟩,⟨Z729,(R (R Z1655 u95 95) u128 128),Z2969,Z4118⟩,⟨(R u18 Z974 18),(R u119 Z2000 119),(R u63 Z3240 63),(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1297 18),(R u63 Z2402 63),Z3942⟩,⟨Z522,Z1466,Z2782,Z4035⟩,⟨Z789,Z1781,(R u63 Z3024 63),Z4157⟩,⟨Z1052,Z2064,Z3328,Z1052⟩⟩,⟨⟨(R Z296 u66 66),(R Z1363 u155 155),(R u34 (R u18 Z2560 18) 34),(R Z3963 u79 79)⟩,⟨(R Z563 u79 79),Z1516,(R u127 (R u119 Z2849 119) 127),(R Z4060 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),(R Z3097 u188 188),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1121 82),(R u98 Z2158 98),Z3706,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1202,(R (R Z2222 u111 111) u123 123),Z3906⟩,⟨Z401,Z1410,Z2656,Z3989⟩,⟨(R u109 Z651 109),Z1606,(R Z2938 u185 185),Z4097⟩,⟨Z948,(R u98 Z1944 98),Z3221,Z948⟩⟩,⟨⟨(R u65 Z128 65),Z1236,(R u112 Z2267 112),Z3926⟩,⟨(R u65 Z452 65),Z1437,(R (R Z2726 u55 55) u181 181),(R Z4018 u93 93)⟩,⟨(R Z747 u143 143),(R u34 (R u1 Z1666 1) 34),Z2995,Z4122⟩,⟨(R u82 Z1000 82),(R u112 Z2039 112),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1319 82),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),Z3946⟩,⟨Z530,(R Z1470 u157 157),Z2794,Z4044⟩,⟨Z815,(R Z1794 u97 97),(R u63 Z3031 63),Z4161⟩,⟨(R u18 Z1077 18),(R u109 Z2096 109),Z3495,(R u18 Z1077 18)⟩⟩,⟨⟨Z309,Z1370,(R (R Z2616 u55 55) u179 179),(R Z3967 u79 79)⟩,⟨Z594,Z1541,Z2859,(R Z4064 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1868,Z3117,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2175,Z3774,(R (R Z1154 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1214,Z2252,Z3914⟩,⟨Z405,Z1421,Z2682,Z3996⟩,⟨Z700,(R Z1630 u160 160),Z2958,Z4106⟩,⟨Z961,(R (R Z1979 u55 55) u167 167),(R (R (R Z3227 u110 110) u125 125) u128 128),Z961⟩⟩,⟨⟨Z172,Z1256,(R u109 Z2320 109),Z3934⟩,⟨Z497,Z1441,(R u119 Z2738 119),Z4023⟩,⟨Z777,(R u98 Z1736 98),Z3004,Z4145⟩,⟨(R u82 Z1010 82),(R u112 Z2045 112),(R u63 Z3269 63),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1328 82),Z2499,Z3955⟩,⟨Z546,Z1501,(R Z2805 u114 114),Z4048⟩,⟨(R u112 Z819 112),(R u98 Z1826 98),Z3042,Z4165⟩,⟨(R u82 Z1107 82),Z2106,Z3505,(R u82 Z1107 82)⟩⟩,⟨⟨Z317,(R (R Z1390 u95 95) u123 123),Z2623,(R Z3976 u79 79)⟩,⟨Z599,(R Z1547 u93 93),(R u119 Z2891 119),Z4073⟩,⟨(R u82 Z903 82),(R u109 Z1886 109),(R Z3121 u123 123),(R u82 Z903 82)⟩,⟨(R Z1176 u95 95),(R Z2191 u171 171),Z3857,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1223,(R u112 Z2256 112),Z3918⟩,⟨(R u65 Z437 65),Z1426,(R Z2695 u114 114),Z4009⟩,⟨(R Z719 u110 110),Z1646,(R Z2963 u125 125),Z4111⟩,⟨Z969,Z1985,(R u63 Z3235 63),Z969⟩⟩,⟨⟨(R Z190 u66 66),(R Z1282 u93 93),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3938⟩,⟨Z513,Z1454,Z2757,Z4031⟩,⟨Z782,Z1763,(R Z3016 u114 114),Z4153⟩,⟨Z1025,(R u112 Z2054 112),Z3321,Z1025⟩⟩,⟨⟨Z281,Z1341,(R (R Z2537 u97 97) u114 114),Z3959⟩,⟨Z558,Z1506,(R u127 (R u119 Z2841 119) 127),(R Z4053 u93 93)⟩,⟨(R Z824 u79 79),(R u98 Z1836 98),(R Z3092 u188 188),(R Z824 u79 79)⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),Z3555,(R u82 Z1114 82)⟩⟩,⟨⟨Z333,Z1394,Z2630,(R Z3980 u79 79)⟩,⟨Z614,(R u63 Z1562 63),Z2901,Z4077⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u109 Z1898 109),(R u63 Z3126 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1187,(R Z2196 u171 171),Z3895,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1192,(R (R Z2217 u111 111) u123 123),Z3901⟩,⟨Z383,Z1404,(R Z2644 u123 123),(R Z3986 u93 93)⟩,⟨Z626,(R u63 Z1571 63),(R Z2933 u185 185),Z4091⟩,⟨Z935,(R u98 Z1937 98),(R Z3149 u45 45),Z935⟩⟩,⟨⟨(R u65 Z125 65),Z1230,(R u112 Z2262 112),Z3923⟩,⟨(R u65 Z447 65),Z1432,(R (R Z2721 u55 55) u181 181),Z4014⟩,⟨Z735,(R (R Z1656 u95 95) u128 128),Z2978,Z4119⟩,⟨(R u82 Z997 82),(R Z2006 u111 111),(R u63 Z3242 63),(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),(R u112 Z2479 112),Z3943⟩,⟨Z524,Z1467,Z2787,Z4036⟩,⟨Z791,Z1789,(R u63 Z3025 63),Z4158⟩,⟨Z1059,(R Z2089 u45 45),Z3427,Z1059⟩⟩,⟨⟨Z300,(R Z1364 u155 155),Z2594,(R Z3964 u79 79)⟩,⟨(R Z564 u79 79),Z1538,(R u127 (R u119 Z2850 119) 127),(R Z4061 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),Z3111,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1129,(R u98 Z2163 98),Z3756,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1210,Z2223,Z3907⟩,⟨Z402,Z1411,Z2665,Z3993⟩,⟨(R u109 Z653 109),Z1619,Z2946,Z4099⟩,⟨Z951,(R u98 Z1950 98),(R (R (R Z3224 u110 110) u125 125) u128 128),Z951⟩⟩,⟨⟨(R u65 Z129 65),Z1242,(R u112 Z2268 112),Z3928⟩,⟨Z455,Z1438,(R u119 Z2727 119),Z4019⟩,⟨(R Z748 u143 143),(R u34 (R u1 Z1668 1) 34),Z2997,Z4123⟩,⟨(R u82 Z1007 82),Z2041,(R u63 Z3265 63),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1322 82),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3949⟩,⟨Z531,(R Z1471 u157 157),Z2795,Z4045⟩,⟨(R u112 Z816 112),(R Z1795 u97 97),(R u63 Z3035 63),Z4162⟩,⟨(R u18 Z1081 18),(R u109 Z2097 109),Z3496,(R u18 Z1081 18)⟩⟩,⟨⟨Z310,Z1375,(R (R Z2619 u55 55) u179 179),(R Z3969 u79 79)⟩,⟨Z595,Z1542,Z2874,Z4065⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1877 u45 45),(R (R Z3118 u123 123) u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2183,Z3817,(R (R Z1155 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1216,Z2253,Z3915⟩,⟨(R u1 Z417 1),Z1423,Z2690,Z4005⟩,⟨Z703,(R Z1631 u160 160),(R (R Z2959 u123 123) u125 125),Z4108⟩,⟨Z963,(R (R Z1982 u55 55) u167 167),(R (R Z3229 u110 110) u128 128),Z963⟩⟩,⟨⟨Z175,Z1259,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3935⟩,⟨(R Z509 u66 66),Z1444,(R Z2751 u125 125),Z4028⟩,⟨Z778,(R u98 Z1739 98),Z3010,Z4147⟩,⟨(R u82 Z1011 82),(R u112 Z2046 112),(R u63 Z3271 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1329 82),Z2512,Z3956⟩,⟨Z547,Z1502,(R u127 (R u119 Z2834 119) 127),Z4049⟩,⟨(R u112 Z821 112),(R u98 Z1827 98),Z3071,Z4166⟩,⟨(R u82 Z1108 82),(R u109 Z2109 109),Z3506,(R u82 Z1108 82)⟩⟩,⟨⟨Z318,(R Z1391 u123 123),Z2624,(R Z3977 u79 79)⟩,⟨Z607,(R Z1551 u93 93),(R u119 Z2892 119),Z4074⟩,⟨(R u82 Z906 82),(R u109 Z1887 109),(R (R Z3122 u123 123) u128 128),(R u82 Z906 82)⟩,⟨Z1182,(R Z2193 u171 171),Z3866,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1225,Z2257,(R Z3919 u79 79)⟩,⟨(R u65 Z440 65),Z1427,(R Z2696 u114 114),Z4010⟩,⟨(R Z720 u110 110),Z1649,(R (R Z2964 u123 123) u125 125),Z4112⟩,⟨Z970,(R u119 Z1987 119),(R u63 Z3236 63),Z970⟩⟩,⟨⟨(R Z191 u66 66),(R Z1283 u93 93),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3939⟩,⟨Z517,Z1455,Z2762,Z4032⟩,⟨Z783,Z1777,(R Z3017 u114 114),Z4154⟩,⟨Z1037,(R u112 Z2055 112),Z3323,Z1037⟩⟩,⟨⟨Z282,Z1343,(R (R Z2538 u97 97) u114 114),Z3960⟩,⟨(R Z559 u79 79),Z1507,(R u127 (R u119 Z2843 119) 127),(R Z4054 u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R Z3093 u188 188),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3559,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z348 u79 79),Z1398,(R u119 Z2632 119),Z3982⟩,⟨Z615,(R u63 Z1563 63),Z2904,Z4078⟩,⟨Z917,(R Z1901 u97 97),(R u63 Z3128 63),Z917⟩,⟨Z1188,Z2198,Z3896,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1197,(R (R Z2219 u111 111) u123 123),(R Z3902 u93 93)⟩,⟨Z392,Z1406,Z2647,Z3987⟩,⟨Z630,(R u63 Z1572 63),(R Z2934 u185 185),Z4093⟩,⟨Z938,(R u98 Z1938 98),Z3177,Z938⟩⟩,⟨⟨(R u65 Z126 65),Z1231,Z2265,(R Z3924 u93 93)⟩,⟨(R u65 Z449 65),Z1433,(R (R Z2722 u55 55) u181 181),Z4016⟩,⟨Z737,(R (R Z1657 u95 95) u128 128),Z2992,Z4120⟩,⟨(R u82 Z998 82),Z2011,(R u63 Z3243 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1311 u154 154),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z3944⟩,⟨Z525,(R Z1468 u157 157),Z2788,Z4038⟩,⟨Z794,Z1790,(R u63 Z3029 63),Z4159⟩,⟨(R Z1070 u93 93),(R u109 Z2091 109),Z3488,(R Z1070 u93 93)⟩⟩,⟨⟨Z306,(R Z1366 u155 155),Z2614,(R (R Z3965 u79 79) u93 93)⟩,⟨Z565,Z1539,(R u127 (R u119 Z2852 119) 127),(R Z4062 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1850,Z3112,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1151 u55 55) u151 151),(R Z2166 u110 110),Z3765,(R (R Z1151 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1211,Z2233,Z3912⟩,⟨Z403,Z1412,Z2678,Z3994⟩,⟨(R (R Z665 u79 79) u93 93),(R Z1628 u160 160),Z2947,Z4101⟩,⟨Z952,(R Z1955 u110 110),(R (R Z3225 u125 125) u128 128),Z952⟩⟩,⟨⟨(R u65 Z130 65),Z1247,Z2269,Z3929⟩,⟨Z471,Z1439,(R u119 Z2729 119),Z4020⟩,⟨(R Z749 u143 143),(R u34 (R u1 Z1669 1) 34),Z2998,Z4141⟩,⟨(R u82 Z1008 82),(R u112 Z2042 112),(R u63 Z3266 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3950⟩,⟨Z536,(R Z1473 u157 157),Z2799,Z4046⟩,⟨Z817,(R Z1796 u97 97),(R u63 Z3036 63),Z4163⟩,⟨(R u18 Z1087 18),(R u109 Z2102 109),Z3498,(R u18 Z1087 18)⟩⟩,⟨⟨Z314,Z1381,(R (R Z2620 u55 55) u179 179),(R Z3970 u79 79)⟩,⟨Z597,Z1545,(R u119 Z2888 119),Z4067⟩,⟨(R u82 Z901 82),(R u109 Z1880 109),(R (R Z3119 u123 123) u128 128),(R u82 Z901 82)⟩,⟨(R u119 Z1162 119),Z2185,Z3823,(R u119 Z1162 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1217,(R u112 Z2254 112),Z3916⟩,⟨(R u1 Z420 1),Z1424,Z2691,Z4006⟩,⟨Z705,Z1643,(R (R Z2960 u123 123) u125 125),Z4109⟩,⟨Z964,(R (R Z1983 u55 55) u167 167),(R u63 Z3232 63),Z964⟩⟩,⟨⟨Z176,Z1265,(R (R (R u109 Z2324 109) u110 110) u111 111),Z3936⟩,⟨(R Z510 u66 66),Z1446,Z2753,Z4029⟩,⟨Z779,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3013 u114 114),Z4149⟩,⟨(R u82 Z1012 82),(R u112 Z2051 112),(R u63 Z3273 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1331 82),Z2513,Z3957⟩,⟨Z548,Z1503,(R u127 (R u119 Z2837 119) 127),(R Z4050 u93 93)⟩,⟨(R u112 Z822 112),(R u98 Z1828 98),Z3085,Z4167⟩,⟨(R u82 Z1109 82),(R Z2114 u97 97),Z3524,(R u82 Z1109 82)⟩⟩,⟨⟨Z320,(R (R Z1392 u95 95) u123 123),(R u119 Z2626 119),(R Z3978 u79 79)⟩,⟨Z610,(R u63 Z1557 63),(R u119 Z2895 119),Z4075⟩,⟨(R u82 Z907 82),(R u109 Z1892 109),(R Z3123 u128 128),(R u82 Z907 82)⟩,⟨Z1184,(R Z2194 u171 171),Z3868,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1226,Z2258,Z3920⟩,⟨(R u65 Z441 65),Z1428,(R Z2697 u114 114),Z4011⟩,⟨(R Z722 u110 110),(R Z1653 u95 95),Z2965,Z4113⟩,⟨(R u18 Z971 18),Z1988,(R u63 Z3237 63),(R u18 Z971 18)⟩⟩,⟨⟨Z194,(R Z1286 u93 93),(R u63 Z2399 63),(R Z3940 u79 79)⟩,⟨Z518,Z1456,Z2779,Z4033⟩,⟨Z785,Z1779,(R u63 Z3019 63),Z4155⟩,⟨Z1038,(R u112 Z2057 112),Z3325,Z1038⟩⟩,⟨⟨Z287,Z1355,(R (R Z2539 u97 97) u114 114),(R Z3961 u79 79)⟩,⟨(R Z560 u79 79),Z1509,(R u127 (R u119 Z2846 119) 127),(R Z4057 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),(R Z3094 u188 188),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),Z3613,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z352 u79 79),Z1400,(R u119 Z2633 119),Z3983⟩,⟨Z617,(R u63 Z1566 63),(R Z2911 u128 128),Z4079⟩,⟨Z922,(R u34 Z1906 34),(R u63 Z3135 63),Z922⟩,⟨Z1189,Z2200,(R Z3897 u79 79),Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1200,(R (R Z2221 u111 111) u123 123),Z3903⟩,⟨Z400,Z1407,Z2652,Z3988⟩,⟨Z632,(R u63 Z1573 63),(R Z2935 u185 185),Z4095⟩,⟨Z941,(R u98 Z1943 98),(R Z3199 u190 190),Z941⟩⟩,⟨⟨(R u65 Z127 65),Z1235,(R u112 Z2266 112),Z3925⟩,⟨(R u65 Z450 65),Z1436,(R (R Z2724 u55 55) u181 181),Z4017⟩,⟨(R Z745 u143 143),(R u34 (R u1 Z1663 1) 34),Z2994,Z4121⟩,⟨(R u82 Z999 82),Z2021,(R u63 Z3246 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1316 82),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R Z3945 u93 93)⟩,⟨Z529,(R Z1469 u157 157),Z2793,Z4039⟩,⟨Z814,Z1792,(R u63 Z3030 63),Z4160⟩,⟨(R Z1074 u93 93),Z2093,Z3489,(R Z1074 u93 93)⟩⟩,⟨⟨Z308,(R Z1367 u155 155),(R (R Z2615 u55 55) u179 179),(R Z3966 u79 79)⟩,⟨Z574,Z1540,(R u119 Z2855 119),(R Z4063 u93 93)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z3113,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1153 u55 55) u151 151),Z2170,Z3773,(R (R Z1153 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1213,(R u112 Z2250 112),Z3913⟩,⟨Z404,Z1413,Z2681,Z3995⟩,⟨Z671,(R Z1629 u160 160),Z2948,Z4103⟩,⟨Z960,Z1958,(R (R (R Z3226 u110 110) u125 125) u128 128),Z960⟩⟩,⟨⟨Z139,Z1248,Z2273,Z3932⟩,⟨Z486,Z1440,Z2732,Z4022⟩,⟨(R Z750 u143 143),(R u98 Z1735 98),Z3003,Z4143⟩,⟨(R u82 Z1009 82),Z2044,(R u63 Z3268 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1325 82),Z2488,Z3953⟩,⟨Z541,Z1500,(R Z2802 u114 114),Z4047⟩,⟨(R u112 Z818 112),(R Z1798 u97 97),(R u63 Z3037 63),Z4164⟩,⟨(R u82 Z1103 82),(R u109 Z2103 109),Z3500,(R u82 Z1103 82)⟩⟩,⟨⟨Z315,(R (R Z1389 u95 95) u123 123),(R u119 Z2621 119),(R Z3975 u79 79)⟩,⟨Z598,Z1546,(R u119 Z2889 119),Z4068⟩,⟨(R u82 Z902 82),Z1882,(R (R Z3120 u123 123) u128 128),(R u82 Z902 82)⟩,⟨(R u119 Z1174 119),Z2190,Z3854,(R u119 Z1174 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1222,(R u112 Z2255 112),Z3917⟩,⟨(R u1 Z424 1),Z1425,Z2693,Z4008⟩,⟨Z718,Z1644,(R (R Z2961 u123 123) u125 125),Z4110⟩,⟨Z966,(R (R Z1984 u55 55) u167 167),(R u63 Z3233 63),Z966⟩⟩,⟨⟨Z187,Z1277,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3937⟩,⟨Z512,Z1452,Z2755,Z4030⟩,⟨Z780,Z1746,(R Z3015 u114 114),Z4151⟩,⟨Z1021,(R u112 Z2052 112),Z3317,Z1021⟩⟩,⟨⟨Z275,(R u82 Z1332 82),Z2525,Z3958⟩,⟨Z554,Z1504,(R u127 (R u119 Z2840 119) 127),(R Z4051 u93 93)⟩,⟨(R u112 Z823 112),(R u98 Z1829 98),Z3086,(R u112 Z823 112)⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),Z3553,(R u82 Z1113 82)⟩⟩,⟨⟨Z330,(R (R Z1393 u95 95) u123 123),(R u119 Z2627 119),(R Z3979 u79 79)⟩,⟨Z612,(R u63 Z1560 63),Z2897,Z4076⟩,⟨(R u82 Z910 82),(R u109 Z1893 109),(R u63 Z3125 63),(R u82 Z910 82)⟩,⟨Z1185,(R Z2195 u171 171),Z3869,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1227,Z2259,Z3921⟩,⟨(R u65 Z443 65),Z1429,(R Z2699 u114 114),Z4012⟩,⟨(R Z723 u110 110),(R (R Z1654 u95 95) u128 128),Z2966,Z4116⟩,⟨(R u18 Z972 18),(R u119 Z1990 119),(R u63 Z3239 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1287 u93 93),(R u63 Z2401 63),Z3941⟩,⟨Z519,Z1457,Z2781,(R Z4034 u93 93)⟩,⟨Z788,Z1780,(R u63 Z3023 63),Z4156⟩,⟨Z1048,Z2060,Z3327,Z1048⟩⟩,⟨⟨(R Z294 u66 66),Z1356,(R u34 (R u18 Z2551 18) 34),(R Z3962 u79 79)⟩,⟨(R Z561 u79 79),Z1510,(R u127 (R u119 Z2847 119) 127),(R Z4059 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R Z3096 u188 188),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3665,(R u82 Z1120 82)⟩⟩,⟨⟨Z353,Z1401,Z2636,Z3984⟩,⟨Z618,(R u63 Z1568 63),Z2912,Z4081⟩,⟨Z926,(R u34 Z1911 34),(R u63 Z3137 63),Z926⟩,⟨Z1190,Z2205,Z3899,Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
