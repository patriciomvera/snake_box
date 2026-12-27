import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2395449 : Store4 := (node (node (node (node (node (lf 90119) (lf 16443187381) (lf 108807456308923179341512744) (lf 1875996)) (node (lf 10035389090457605734408) (lf 1876169) (lf 13872528070710125068344) (lf 16643981370)) (node (lf 1859747) (lf 114363102478534) (lf 3359035) (lf 1859747)) (node (lf 90673421238059478307651596) (lf 1777753) (lf 3457393) (lf 90673421238059478307651596))) (node (node (lf 4765048839) (lf 1515577) (lf 58830516477995) (lf 14362632278)) (node (lf 29139004497941) (lf 127008023060679) (lf 16443482301) (lf 131955220676686)) (node (lf 56628540137479) (lf 16174948553) (lf 3260741) (lf 56628540137479)) (node (lf 97318524510351) (lf 12765570287955624935450) (lf 3219847) (lf 97318524510351))) (node (node (lf 2885902347) (lf 136351858475176) (lf 62129722695729) (lf 113261375242286)) (node (lf 14429905047) (lf 15638012103) (lf 3547567) (lf 933978)) (node (lf 3825541159) (lf 7852433491) (lf 3473751) (lf 3825541159)) (node (lf 7583703081) (lf 106993846205060452603936802) (lf 13825064976) (lf 7583703081))) (node (node (lf 1171471) (lf 11658617006051033448476) (lf 1666395641519816754) (lf 15369420854)) (node (lf 50031738707979) (lf 5436448843) (lf 3391789) (lf 16107044970)) (node (lf 58827831877675) (lf 52232775720983) (lf 3539303) (lf 58827831877675)) (node (lf 92484965266054652776169490) (lf 1612345848116068390) (lf 13825064984) (lf 92484965266054652776169490)))) (node (node (node (lf 1138823) (lf 31339772698647) (lf 132506789404873) (lf 933916)) (node (lf 3422740499) (lf 125358554317000) (lf 136904835801273) (lf 827459)) (node (lf 1482921) (lf 113813011087502) (lf 3522875) (lf 1482921)) (node (lf 12685025453) (lf 66526426865689) (lf 3424627) (lf 12685025453))) (node (node (lf 13355835527) (lf 8120639543) (lf 1630361895557480490) (lf 15435874339)) (node (lf 1237015) (lf 963883583378350214) (lf 8658034801) (lf 14362124374)) (node (lf 100617059377319) (lf 63227757764691) (lf 3211591) (lf 100617059377319)) (node (lf 96768768688270) (lf 51133398229021) (lf 3408255) (lf 96768768688270))) (node (node (lf 10403045515) (lf 32439015923739) (lf 13577380161131920359472) (lf 15369355310)) (node (lf 48932092846103) (lf 8560262142083443769480) (lf 3424537) (lf 868453)) (node (lf 7046897705) (lf 14564368595) (lf 3440987) (lf 7046897705)) (node (lf 97318457409704) (lf 860261) (lf 15435874320) (lf 97318457409704))) (node (node (lf 11745222795) (lf 1441222253529727024) (lf 66528306159701) (lf 12214747190)) (node (lf 10478164998020038606860) (lf 14027432139) (lf 3506479) (lf 136355548954736)) (node (lf 58827831861259) (lf 52232641372183) (lf 3342697) (lf 58827831861259)) (node (lf 1482805) (lf 127558852821158) (lf 1875992) (lf 1482805)))) (node (node (node (lf 1335435) (lf 1396146674501730326) (lf 136905372803273) (lf 12214255651)) (node (lf 12013723795) (lf 56630687948871) (lf 136904768684216) (lf 933955)) (node (lf 1876149) (lf 62127843418129) (lf 3408193) (lf 1876149)) (node (lf 8707709976289488486540) (lf 16711885015) (lf 3277173) (lf 8707709976289488486540))) (node (node (lf 13745036271623) (lf 3825541145) (lf 62129722466349) (lf 16107044899)) (node (lf 47830433718279) (lf 1646665) (lf 3187075) (lf 131955757547606)) (node (lf 127005875364007) (lf 50033618214931) (lf 3457359) (lf 127005875364007)) (node (lf 3288719405) (lf 6376087631) (lf 3539327) (lf 3288719405))) (node (node (lf 13624369291) (lf 1414162721943142426) (lf 132506990739664) (lf 11677876270)) (node (lf 10330573028832560988168) (lf 58829979639883) (lf 3178789) (lf 933989)) (node (lf 15637749927) (lf 16443449557) (lf 3318163) (lf 15637749927)) (node (lf 1466419) (lf 1908965) (lf 16643981328) (lf 1466419))) (node (node (lf 13892706439) (lf 581699) (lf 16712114389) (lf 14362001466)) (node (lf 10335993998) (lf 15906513101) (lf 3326259) (lf 10335993998)) (node (lf 1417261) (lf 12617996332616565440534) (lf 3457387) (lf 1417261)) (node (lf 7852204085) (lf 1908841) (lf 933912) (lf 7852204085)))) (node (node (node (lf 2617368583) (lf 101167352135846) (lf 9150634525732254580904) (lf 548899)) (node (lf 14161436819) (lf 98530627489893313900199942) (lf 2007229) (lf 13825253454)) (node (lf 56628003282983) (lf 14027448521) (lf 3547567) (lf 56628003282983)) (node (lf 1360113478899417126) (lf 1117012018962530504) (lf 3375481) (lf 1360113478899417126))) (node (node (lf 1138699) (lf 136901614297269) (lf 132507057627309) (lf 16644333688)) (node (lf 14429642899) (lf 7047094345) (lf 3350935) (lf 1876058)) (node (lf 8486285992611741450374) (lf 14363033811) (lf 3342675) (lf 8486285992611741450374)) (node (lf 62125695688721) (lf 1810641) (lf 11677319184) (lf 62125695688721))) (node (node (lf 24740957921293) (lf 4094124061) (lf 1085497268139327664) (lf 113261912113206)) (node (lf 32437539397643) (lf 113813212455051) (lf 3326245) (lf 15435907174)) (node (lf 15637881001) (lf 52232775721043) (lf 3408231) (lf 15637881001)) (node (lf 63225475784723) (lf 57731273252903) (lf 11677319192) (lf 63225475784723))) (node (node (lf 44531361898509) (lf 630857) (lf 66528306077753) (lf 15435874362)) (node (lf 811043) (lf 12322848423588720623630) (lf 3424567) (lf 811043)) (node (lf 7315234859) (lf 118761685926086) (lf 3244397) (lf 7315234859)) (node (lf 12685058227) (lf 66527500754985) (lf 13825064988) (lf 12685058227))))) (node (node (node (node (lf 548871) (lf 12685058197) (lf 108807751456828358694338600) (lf 15435874332)) (node (lf 1204243) (lf 1745101) (lf 13872528070709319761976) (lf 13825065027)) (node (lf 10773348927599370633250) (lf 936862535504150670) (lf 3391803) (lf 10773348927599370633250)) (node (lf 11879686315) (lf 48934106603545) (lf 3482023) (lf 11879686315))) (node (node (lf 11208302727) (lf 3825655861) (lf 1630362445917470794) (lf 737315)) (node (lf 46731190542357) (lf 127008023109831) (lf 134156258083004) (lf 13825359950)) (node (lf 88858040197222780681601030) (lf 1080978823360118984) (lf 3293509) (lf 88858040197222780681601030)) (node (lf 97318524477583) (lf 12765570287405265141786) (lf 3416479) (lf 97318524477583))) (node (node (lf 5033517067) (lf 136351858458792) (lf 13577380161132188991568) (lf 117659421818926)) (node (lf 118209782145159) (lf 14564335817) (lf 3383707) (lf 16643981402)) (node (lf 7046766631) (lf 7852466261) (lf 3490135) (lf 7046766631)) (node (lf 7583703057) (lf 15302680738) (lf 14362001424) (lf 7583703057))) (node (node (lf 25839664226315) (lf 12685050028) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 10403070090) (lf 7315497035) (lf 3359023) (lf 933994)) (node (lf 32438747488267) (lf 48934106488855) (lf 3211625) (lf 32438747488267)) (node (lf 92487031301390908245950482) (lf 1612345298024710182) (lf 14362001432) (lf 92487031301390908245950482)))) (node (node (node (lf 1204359) (lf 30239992635415) (lf 132506789404841) (lf 16643981340)) (node (lf 5570224147) (lf 1630279) (lf 136905574121688) (lf 15435874371)) (node (lf 1876137) (lf 1712209) (lf 3277117) (lf 1876137)) (node (lf 11879686285) (lf 14564384981) (lf 3473779) (lf 11879686285))) (node (node (lf 11208417415) (lf 66524279136281) (lf 1941613) (lf 15436374118)) (node (lf 30238247673875) (lf 1035941177416278150) (lf 1056889) (lf 15369683030)) (node (lf 127005338443943) (lf 63228026200147) (lf 3359055) (lf 127005338443943)) (node (lf 96768768655502) (lf 1810645) (lf 3441023) (lf 96768768655502))) (node (node (lf 11476787339) (lf 1414163272303001642) (lf 132507057856721) (lf 126455514972206)) (node (lf 48929945329673) (lf 1663051) (lf 3375389) (lf 1876074)) (node (lf 7046766601) (lf 14832804051) (lf 3473755) (lf 7046766601)) (node (lf 131953275027628) (lf 893029) (lf 868368) (lf 131953275027628))) (node (node (lf 13892706443) (lf 175930450870328) (lf 66528306159669) (lf 136351656640566)) (node (lf 10478164998020038557708) (lf 14832738507) (lf 3522863) (lf 16643981426)) (node (lf 90067113590792198824411146) (lf 12617996333166656897094) (lf 3359083) (lf 90067113590792198824411146)) (node (lf 3557187605) (lf 1044962122311188646) (lf 15435874328) (lf 3557187605)))) (node (node (node (lf 1335443) (lf 1396146124410372118) (lf 136905372803241) (lf 12215148598)) (node (lf 14161207443) (lf 47834057990151) (lf 1121530463204868280) (lf 16643981379)) (node (lf 1026919682631073954) (lf 62127843385361) (lf 3440961) (lf 1026919682631073954)) (node (lf 1433647) (lf 136903762043081) (lf 3309941) (lf 1433647))) (node (node (lf 22541666230281) (lf 8120639529) (lf 13429734148748914294828) (lf 16107462768)) (node (lf 47832447000599) (lf 5436416071) (lf 3195139) (lf 14362230870)) (node (lf 127005338427527) (lf 63228026183699) (lf 3490127) (lf 127005338427527)) (node (lf 3288719401) (lf 6376054863) (lf 196624) (lf 3288719401))) (node (node (lf 13624500363) (lf 1548349) (lf 132506990739632) (lf 136351119769646)) (node (lf 10330573028832560971784) (lf 50033081278475) (lf 3195173) (lf 1876082)) (node (lf 12416589993) (lf 16443482325) (lf 3514795) (lf 12416589993)) (node (lf 63225610018867) (lf 1941733) (lf 229400) (lf 63225610018867))) (node (node (lf 113811198697607) (lf 614467) (lf 16712114357) (lf 737338)) (node (lf 319523) (lf 8707854109071898132620) (lf 3391797) (lf 319523)) (node (lf 3288703019) (lf 119311441748167) (lf 3506539) (lf 3288703019)) (node (lf 7852236853) (lf 66528037642343) (lf 16643981336) (lf 7852236853)))) (node (node (node (lf 4764852231) (lf 101167352135830) (lf 9150666052578913616040) (lf 13825064995)) (node (lf 7748434236364146507923) (lf 118211393167559) (lf 1941725) (lf 15369617486)) (node (lf 30239724199943) (lf 132505178595529) (lf 3178821) (lf 30239724199943)) (node (lf 1360113478899417102) (lf 50033349713947) (lf 3424633) (lf 1360113478899417102))) (node (node (lf 1812062219) (lf 136901614297257) (lf 1080994217999302828) (lf 100067235512366)) (node (lf 118209782145171) (lf 7047028745) (lf 3449251) (lf 15435874394)) (node (lf 8486322021408760414342) (lf 14228807826) (lf 3391829) (lf 8486322021408760414342)) (node (lf 3288702993) (lf 1777873) (lf 12214255632) (lf 3288702993))) (node (node (lf 42333143965709) (lf 33539064504349) (lf 64329148555347) (lf 117659958689846)) (node (lf 50029725442059) (lf 13691871370) (lf 3162407) (lf 131956831289446)) (node (lf 1400875) (lf 48934106587207) (lf 3424615) (lf 1400875)) (node (lf 63225878470707) (lf 56631493189671) (lf 12214255640) (lf 63225878470707))) (node (node (lf 44533509398543) (lf 11953940565911115726914) (lf 66527500640313) (lf 868410)) (node (lf 1368227) (lf 12322848423588720590862) (lf 3473719) (lf 1368227)) (node (lf 4094042157) (lf 118761685926038) (lf 3342701) (lf 4094042157)) (node (lf 16443154611) (lf 66528037642313) (lf 14362001436) (lf 16443154611))))) (node (node (node (node (lf 548883) (lf 1499191) (lf 108807751488355205353373736) (lf 868380)) (node (lf 3422724115) (lf 1876173) (lf 136905641238745) (lf 14362001475)) (node (lf 1417379) (lf 114363102478478) (lf 3473723) (lf 1417379)) (node (lf 12684992683) (lf 48934106505241) (lf 3359091) (lf 12684992683))) (node (node (lf 10134610055) (lf 3825655849) (lf 1630362445917470762) (lf 1335386)) (node (lf 12080816274) (lf 118211393151111) (lf 1056863) (lf 136353267253326)) (node (lf 88859811084653856798556166) (lf 1728595) (lf 3342661) (lf 88859811084653856798556166)) (node (lf 96218744414351) (lf 1810525) (lf 3359103) (lf 96218744414351))) (node (node (lf 10403029131) (lf 33539064487979) (lf 13577380161132188991536) (lf 11677679662)) (node (lf 963870385950048390) (lf 15638077641) (lf 3457297) (lf 15435874405)) (node (lf 3825606697) (lf 7852499029) (lf 3539287) (lf 3825606697)) (node (lf 132503030849709) (lf 1876069) (lf 737296) (lf 132503030849709))) (node (node (lf 25839664226311) (lf 4094107697) (lf 1666395090623021106) (lf 12214681654)) (node (lf 10478020865789331144716) (lf 7315529805) (lf 3408175) (lf 16643981418)) (node (lf 58827831894059) (lf 52232641470487) (lf 3228009) (lf 58827831894059)) (node (lf 100617462112403) (lf 128108608413863) (lf 737304) (lf 100617462112403)))) (node (node (node (lf 1335431) (lf 1396146674501828646) (lf 136904835915977) (lf 11677319203)) (node (lf 3422773267) (lf 47834058006599) (lf 136905574121656) (lf 868419)) (node (lf 1482925) (lf 44535523123217) (lf 3350935) (lf 1482925)) (node (lf 15906250925) (lf 136903762043093) (lf 3506547) (lf 15906250925))) (node (node (lf 13355901063) (lf 3825639449) (lf 62129722712141) (lf 868387)) (node (lf 47830433718291) (lf 1035945575462789254) (lf 1056881) (lf 126458199326806)) (node (lf 127005875314855) (lf 63227623530515) (lf 3408207) (lf 127005875314855)) (node (lf 96218677297294) (lf 1810637) (lf 3473791) (lf 96218677297294))) (node (node (lf 13624270987) (lf 1414163272303001626) (lf 132507057856689) (lf 11677810734)) (node (lf 10330428896601853558792) (lf 50033081294923) (lf 3391773) (lf 16107044965)) (node (lf 11879653543) (lf 16443416787) (lf 3490139) (lf 11879653543)) (node (lf 131953275027624) (lf 958565) (lf 16107044880) (lf 131953275027624))) (node (node (lf 113811198697611) (lf 175930450870320) (lf 66528305913909) (lf 548922)) (node (lf 1269903) (lf 15906480331) (lf 3162419) (lf 1269903)) (node (lf 96218878664843) (lf 12617996333166656897046) (lf 3391851) (lf 96218878664843)) (node (lf 7852171315) (lf 127558852591782) (lf 868376) (lf 7852171315)))) (node (node (node (lf 89070240874630) (lf 101717107859607) (lf 136904835670185) (lf 475171)) (node (lf 12013756563) (lf 56630151012359) (lf 2007277) (lf 117661569302606)) (node (lf 1368103) (lf 14027448525) (lf 3473729) (lf 1368103)) (node (lf 26941189349415) (lf 16711885013) (lf 3342709) (lf 26941189349415))) (node (node (lf 40133852274697) (lf 8120639513) (lf 16175177933) (lf 1335410)) (node (lf 47832446984211) (lf 5973286983) (lf 3293443) (lf 136353804124246)) (node (lf 127005875298439) (lf 102157552558725185994768402) (lf 3539279) (lf 127005875298439)) (node (lf 3288719377) (lf 14832836817) (lf 229392) (lf 3288719377))) (node (node (lf 7453250302387237781643) (lf 4094124085) (lf 132506990543024) (lf 12214288438)) (node (lf 1269787) (lf 58829174300683) (lf 3260709) (lf 16643981413)) (node (lf 15637815465) (lf 9003002018649834406036) (lf 3162467) (lf 15637815465)) (node (lf 32439150206995) (lf 2007269) (lf 286744) (lf 32439150206995))) (node (node (lf 13892968591) (lf 680003) (lf 1117027413064843444) (lf 827450)) (node (lf 352291) (lf 1695823) (lf 3359031) (lf 352291)) (node (lf 4094009387) (lf 119311441649815) (lf 3539307) (lf 4094009387)) (node (lf 93091568025198314593337364) (lf 62129454243913) (lf 11677319196) (lf 93091568025198314593337364)))) (node (node (node (lf 2617434119) (lf 101167352037526) (lf 59930565173291) (lf 13825761358)) (node (lf 15944596496403) (lf 127007486189767) (lf 1941693) (lf 126457662455886)) (node (lf 56628540203047) (lf 16174948559) (lf 3195205) (lf 56628540203047)) (node (lf 1360113478899384334) (lf 12765570287955625001034) (lf 3449251) (lf 1360113478899384334))) (node (node (lf 2885804043) (lf 101717040857256) (lf 1974385) (lf 11677417518)) (node (lf 12282159239) (lf 14027399367) (lf 3482023) (lf 868442)) (node (lf 1384489) (lf 14363025554) (lf 3408215) (lf 1384489)) (node (lf 7583703085) (lf 14765719760) (lf 475152) (lf 7583703085))) (node (node (lf 11543879818) (lf 4094074909) (lf 64329148555315) (lf 12214550582)) (node (lf 50031738724379) (lf 13826089098) (lf 3211559) (lf 15435972710)) (node (lf 32438747504683) (lf 48934106587159) (lf 3457383) (lf 32438747504683)) (node (lf 63225610002451) (lf 1612345848116297798) (lf 475160) (lf 63225610002451))) (node (node (lf 44531361882121) (lf 1679561) (lf 13872528070710125199448) (lf 16107044922)) (node (lf 1400995) (lf 12322848423038629232654) (lf 3506487) (lf 1400995)) (node (lf 7315267629) (lf 118761685827734) (lf 3285391) (lf 7315267629)) (node (lf 12685090997) (lf 66528037642281) (lf 737308) (lf 12685090997))))) (node (node (node (node (lf 9518817198302440800262) (lf 31339772796967) (lf 136905372803303) (lf 16107044892)) (node (lf 1812127763) (lf 1876181) (lf 136905641238713) (lf 737347)) (node (lf 1417385) (lf 114363102445710) (lf 3506491) (lf 1417385)) (node (lf 15906218155) (lf 66526426882073) (lf 3391859) (lf 15906218155))) (node (node (lf 11208351879) (lf 3825655833) (lf 1630362445917274154) (lf 1876131)) (node (lf 14228553877) (lf 127008023044231) (lf 25636634718) (lf 14362034262)) (node (lf 88859811120682653817520134) (lf 50033618231379) (lf 3162439) (lf 88859811120682653817520134)) (node (lf 96768768688294) (lf 51133398294557) (lf 3383707) (lf 96768768688294))) (node (node (lf 13624254603) (lf 33539064422427) (lf 13577380161132188794928) (lf 11677769774)) (node (lf 31337759301653) (lf 15638143177) (lf 3522833) (lf 15436914790)) (node (lf 7046832169) (lf 102762974726248130400632852) (lf 3391835) (lf 7046832169)) (node (lf 132503030849705) (lf 827491) (lf 1875984) (lf 132503030849705))) (node (node (lf 43433863553039) (lf 175925887434800) (lf 2007157) (lf 131953610063926)) (node (lf 10478164998020038606868) (lf 7315628109) (lf 3457327) (lf 16107061360)) (node (lf 58827026554891) (lf 47834326425623) (lf 3309929) (lf 58827026554891)) (node (lf 98968060313746) (lf 127558852821190) (lf 827416) (lf 98968060313746)))) (node (node (node (lf 1204363) (lf 1396146674501828630) (lf 136904835915945) (lf 11678277678)) (node (lf 5570256915) (lf 56630151028807) (lf 136905573990584) (lf 16107044931)) (node (lf 1876141) (lf 62127843434513) (lf 3375425) (lf 1876141)) (node (lf 15906349229) (lf 14564384969) (lf 3178869) (lf 15906349229))) (node (node (lf 13356032135) (lf 8120639541) (lf 62129722712109) (lf 1335402)) (node (lf 30238247673863) (lf 1035945575865442438) (lf 3162371) (lf 14362165334)) (node (lf 100617059360903) (lf 63228026216531) (lf 3440975) (lf 100617059360903)) (node (lf 1450033) (lf 6376087639) (lf 3506559) (lf 1450033))) (node (node (lf 11476885643) (lf 1414163272302936090) (lf 132506789224625) (lf 131953073193006)) (node (lf 10330573028832560988180) (lf 58829979623499) (lf 3522845) (lf 16108003440)) (node (lf 12416524455) (lf 14832836821) (lf 3539291) (lf 12416524455)) (node (lf 131953275011240) (lf 1876195) (lf 933904) (lf 131953275011240))) (node (node (lf 11745222791) (lf 175930450837552) (lf 13724918087123332661300) (lf 13825065018)) (node (lf 1237135) (lf 14832771277) (lf 3195187) (lf 1237135)) (node (lf 94569476931722) (lf 12617996333166656798742) (lf 3441003) (lf 94569476931722)) (node (lf 4094107701) (lf 127008761233574) (lf 16107044888) (lf 4094107701)))) (node (node (node (lf 1543626759) (lf 828762948696850582) (lf 8855486620552901755048) (lf 1335354)) (node (lf 14161240211) (lf 56630687883271) (lf 2007261) (lf 13825163342)) (node (lf 30239724216359) (lf 132505178595533) (lf 3522881) (lf 30239724216359)) (node (lf 26941189316623) (lf 16711885001) (lf 3252619) (lf 26941189316623))) (node (node (lf 11275411590) (lf 66524279021593) (lf 16175177901) (lf 16643981347)) (node (lf 12282159251) (lf 7047028807) (lf 3326211) (lf 827482)) (node (lf 6715398561535624495238) (lf 118211795902611) (lf 3277139) (lf 6715398561535624495238)) (node (lf 7583703087) (lf 1810649) (lf 1335312) (lf 7583703087))) (node (node (lf 15944059559947) (lf 4094124077) (lf 132506722107568) (lf 12214362166)) (node (lf 50029725442067) (lf 58829979607051) (lf 3309861) (lf 16644874360)) (node (lf 12416524425) (lf 1761367) (lf 3359079) (lf 12416524425)) (node (lf 63225878454323) (lf 1892455) (lf 1335320) (lf 63225878454323))) (node (node (lf 927837190347636870) (lf 811075) (lf 2039929) (lf 1876026)) (node (lf 417827) (lf 12322848423588720623686) (lf 3408183) (lf 417827)) (node (lf 3020251149) (lf 118211661586583) (lf 3178861) (lf 3020251149)) (node (lf 12416622771) (lf 62129454243881) (lf 12214255644) (lf 12416622771)))) (node (node (node (lf 4764917767) (lf 100617260679318) (lf 59930564976683) (lf 14362001443)) (node (lf 46732801122323) (lf 113812943986823) (lf 16443613405) (lf 13825294414)) (node (lf 56628003266567) (lf 16174948557) (lf 3227973) (lf 56628003266567)) (node (lf 1360112928808026126) (lf 12765570287955625000986) (lf 3187075) (lf 1360112928808026126))) (node (node (lf 5033287691) (lf 136351858475188) (lf 62129722695761) (lf 11677491246)) (node (lf 14429642887) (lf 14564270279) (lf 3514795) (lf 16107044954)) (node (lf 3288670247) (lf 1744981) (lf 3424599) (lf 3288670247)) (node (lf 3288670225) (lf 63229100089443) (lf 548880) (lf 3288670225))) (node (node (lf 13691363466) (lf 4094009373) (lf 1666395641519816786) (lf 12214640694)) (node (lf 50031738707987) (lf 1679437) (lf 3162411) (lf 136354877866086)) (node (lf 58827026571307) (lf 52232775721031) (lf 3506535) (lf 58827026571307)) (node (lf 63225878437907) (lf 1612345848116297766) (lf 548888) (lf 63225878437907))) (node (node (lf 10035389090457605750796) (lf 1745097) (lf 13872528070710125199416) (lf 933946)) (node (lf 1466531) (lf 113813078204559) (lf 3522871) (lf 1466531)) (node (lf 7315365933) (lf 118211594469526) (lf 3375473) (lf 7315365933)) (node (lf 12416622741) (lf 62129453998121) (lf 827420) (lf 12416622741))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e60e181b70b71 0x1bb6138827707b9 0x1bbe07980f907bd 0xc12378c2c30511) (w 0x1742379c309057a 0x16e422446f58386 0x155e2d385568def 0x145a37cc5a70a1d)) (q (w 0x16742cd45178982 0x9ba37dc5130b37 0x169c27146fd8386 0x1c061f9847c8dff) (w 0x129a381c5af094d 0x1664382c4c30b4a 0x1c262ab85988e0f 0x135a385c5a70a01))) (q (q (w 0x9ec08185230aa2 0x157625e855c8e1b 0x53c10d470f87c6 0x1c0638387008e23) (w 0x86a271c6f909c5 0x54420d47138442 0x1c5e01283068e2b 0xc1c38cc2e90de1)) (q (w 0x1c762d3857e8e37 0x129c224871f8b4a 0x9f416d472187e6 0x1c9608e81988e47) (w 0x16c2393c1b704dd 0x181a394c4a70982 0xa2c183472b84b2 0x1cbe054821a8e5b)))) (q (q (q (w 0xc22398c0750355 0xfcc37b471b8e36 0x1cd60b2819a8e67 0x13b223dc47b0891) (w 0x40c0f184d10b3e 0x13b606080f083c7 0x114a39bc2290419 0xa2239cc45705e2)) (q (w 0x1cee15e82ab062e 0x1c6239ec70b0a1d 0x4c41f447198692 0x1d0631080148e7f) (w 0x18ee31d80750cb1 0x14ca3a1c5830a61 0x13a627485338aa6 0x141a25dc4bb09f1))) (q (q (w 0x168c28144f9897e 0x13e627c854c8a0f 0x52312c6250029 0xa8c18046178c2e) (w 0x16ae2d584a68e8b 0xa22394c72909fd 0x1d261d687478756 0x1d2e32280750d2d)) (q (w 0x1d361d883b30d4d 0x6743a7c4bd09cd 0xc5414447518a2a 0x196c1d7865c8ea7) (w 0x1aac1d786b88eab 0xa2431380148eaf 0x13d62d384f48c4f 0x143a3acc6fb0901))))) (q (q (q (q (w 0x1d76108875b89ea 0x14fa25fc4bf09f9 0x184c00a453f8b3a 0x139c2c185ac8c27) (w 0x13aa273c19d094e 0x14fc29744eb8982 0x1d86098821e8ebf 0x44a3b1c0750351)) (q (w 0x1362310c6ab0c42 0x87a25cc1030972 0x3c226cc0fb01fe 0x1d4078476580d2) (w 0x1da63a8826c8ecf 0x14f42a3c5a30a8d 0xa2418f83bc8ed7 0x124423884110e92))) (q (q (w 0x12ac35a476d891e 0x1dc621a84548edf 0xf843b9c55d0a81 0x1dde2ce852e8eeb) (w 0x6b23bcc13107d9 0xab4029877b8262 0x1df60368307060a 0x1b743bfc32f0d75)) (q (w 0x9b437c85a48f03 0x96430145a5894e 0x96433f46f98cf2 0x183c00a47838c12) (w 0x136626c80148c1f 0x115a30ec61d0029 0xcdc1bd473b8e76 0x4e607d81388f0b)))) (q (q (q (w 0x115422982c50831 0x16be2a985ae8f0f 0x1e261e883d50919 0x15aa3c5c4bd0b01) (w 0x1404127456b8b4e 0x42411f478d8986 0x6d4137423f8482 0x6d43a8826e8483)) (q (w 0x16742c44751894a 0x1e3e17482da8b13 0x16123c8c3070612 0x54c0e445858b4e) (w 0x197408e86ba8b4f 0x1e562cc84828f27 0x9aa3cbc30b060d 0x1cf412647998a1e))) (q (q (w 0x167c257479b84d6 0x40c00384d10f3b 0x1e860af81670f3f 0x161a3d1c4690901) (w 0x6bc22a45878b46 0x1e9e11486e48f4b 0x1ea60cd84e304d9 0x12be25884af000d)) (q (w 0xc1a258c2bd0559 0x12c418247ab805a 0x60c0b744b18612 0x140c2d184e48f5b) (w 0x89c11485f28f5f 0x1a040b286528f63 0x1ed608e82108f67 0x14223dbc31b0511)))))) (q (q (q (q (q (w 0x2a407844c18982 0x14040ad824e8a13 0x9ba261c4c3035a 0xfcc3ca45018452) (w 0x1ee61f984828f2b 0x1452295c71d0a55 0x56c0d644bd897a 0x9643cd471d822a)) (q (w 0x12f42c0479b894a 0x1e6a2c0c26f097b 0x76c23247bb83b6 0xd461a884748f7b) (w 0x1efe135875b041d 0x14143e0c5830ae1 0x6140c481a88f87 0x1f1e0a681a88f8b))) (q (q (w 0x109a3e4c1db0499 0x168c2b647cb82ca 0x10923e6c4f70adb 0xc1a3e1c24f0f86) (w 0x130412547cf8636 0x1f4e20484508fa3 0xef23eac42b08a1 0x129437e47d7863a)) (q (w 0x193c0da85cc8dfb 0x1f6e1c384828fb3 0x1f760c981b70fb1 0x1ee23ecc5b90fb1) (w 0xac07847b9894a 0xe2c14447df80e2 0x1f861bf837b0536 0xdec3f1c2bf0555)))) (q (q (q (w 0xa6c1be47e586fe 0x16742ad47e7871e 0x1c4638881388fd3 0xc123f5c2a30611) (w 0xd3c14447ed8092 0x1fc603a83048fdf 0xdf23f9c10d039d 0x55420c47198e32)) (q (w 0xa223fac45108aa 0xa223fbc38b071e 0x10ac3d247f9872e 0x1fee0e8821e8f4b) (w 0xdf23fec1070485 0x41c0e547ff8fee 0x54c11e41cb839a 0x8841f88490839b))) (q (q (w 0x123c0ac84169003 0x55424848038916 0x6b40b681cf02a6 0xc643a948058356) (w 0x201e03a83088ea7 0x1d02404c31d0601 0x87a405c625075e 0x175c00a47118e22)) (q (w 0x1a6c1d886b88baf 0x1c3ce851a901b 0xd4018851b84f6 0x33c06880a3013a) (w 0x1a941d886c2806b 0x18941d8861c8f3b 0x20461908288901f 0x204e32e83b10cb1))))) (q (q (q (q (w 0x20562f083b10bc9 0x1d3434b83af0d29 0x19c41d78672902f 0x1a9c06e85fa9033) (w 0x1ab41d786ba9037 0x190c1d78644903b 0x178c1d785e4903f 0x1ac41d786be9043)) (q (w 0x209615f82a89047 0x209e2458159091d 0x1d6e107875b04dd 0x16a2414c1e50435) (w 0x129c1ce882b8a8e 0xcc11b80d0905b 0xb34169851a8067 0xb361c8837a846f))) (q (q (w 0xb4e255875904d5 0x1d66214824908c9 0x146a417c40708ad 0x115a193c331064e) (w 0x9bc24181af07e2 0xe543fc4831846a 0x204618f88108ff3 0xe742b885830a95)) (q (w 0xa8c1bf45718852 0x1f1e3e381ac9067 0x129a3f6c0510fd9 0x1ca410745a98b52) (w 0x83c25f85428e53 0x16b62d684a6897f 0xfa2298c5310b06 0x4e241ac12d0816)))) (q (q (q (w 0x16bc2a14837829a 0x168c2d445af894e 0x1496292827a9073 0x122a41dc06b01e1) (w 0x154c2a1483d8896 0x20fe18582f68a87 0x129c12884c10b61 0x13fe28c84fe9083)) (q (w 0x210e1bc802d06f5 0x211618280290601 0x210e42182ab06f1 0x211e18088450559) (w 0x4e2424c3910779 0x212e10c821b0056 0x129a426c83d0779 0xfcc1ee471f8e3e))) (q (q (w 0x2146049821a909f 0x103c1f4814f0921 0x215609683e890a7 0x147c13d4857881e) (w 0xfa401782a88a3f 0x1c541f7485987ce 0x20e4281471587ce 0x122a41cc24f0a07)) (q (w 0x54420b485b880e 0x148e291827a90bb 0xf741f181430809 0x21861c8884290bf) (w 0xc8a2a6c5530a99 0x140c12645538506 0x156e3bb855a8a07 0xe7a3bbc30b0891))))))) (q (q (q (q (q (q (w 0xbda415c4a71056 0xa8c1bc48638522 0x219e203845090cb 0x9ba434c02f043d) (w 0xc2c399486b844e 0x79e07f81e68e67 0x11d209bc0fb026d 0x4041e1447587aa)) (q (w 0x5be07e816e8787 0x10ea09dc0fb0275 0xf4420b443b87a6 0x106e1e8841a882f) (w 0xd4220cc3d10831 0x3f43d6435187aa 0x10061e484008f5b 0x1012201c3c90805))) (q (q (w 0xf3423744058792 0x78607b81e088df 0x10ca091c0f30245 0x9d419a44338796) (w 0x5ae07a816a866b 0x492093c0f3024d 0x9c414c412581e6 0xf0607c83c08533)) (q (w 0x1e820f1c0f703c5 0x9cc11b47a181ea 0xc9e13a8326846f 0x20123b6c7890ed9) (w 0x12d4003480580d2 0x12de25b8006896b 0x40a003c4b3000d 0x134c08144b389a2)))) (q (q (q (w 0x134e26a810289a3 0x602081c4d70205 0x13cc0fa418189c2 0x135628e827a83eb) (w 0xd1a13dc52104f5 0x16c425343478a76 0x13362d184cc894f 0x7d20c0c5a30301)) (q (w 0x168c1a341f58b46 0x13262ce84c8868f 0x131a262c5830989 0x146426744c78a32) (w 0x135e2cf8554899f 0x136a270c59f0a4d 0x167c26f44db8b3e 0x13be2d084ee89bf))) (q (q (w 0x1342003c5a1000d 0x168426a44d18b42 0x13ce2cb856489ab 0x134a28cc5970a3d) (w 0x15f413d44d38afa 0x12d62a884b484f7 0x13c228ec5510a45 0x143425b44f18a1a)) (q (w 0x3ee07d8014896f 0x52080c1010029 0x3fc00a40fd81fa 0x416082801481ff) (w 0x52286c62b0029 0x18cc00a451f8c6a 0x148e31c80148a43 0x52293c62f0029))))) (q (q (q (q (w 0x3408940158b6e 0x460088112801b 0xf02009c0130225 0xf0a089c3c704ee) (w 0x243be43c1879e 0x14ee3b983dc8787 0x194a2a8c28b0601 0xb4443145558956)) (q (w 0x15f62a3852c8acb 0x160e11a80dd0f35 0x1c422cbc25904d5 0x143a2cec00b0126) (w 0x1d7c17e459f8e0a 0x168e21a87f48b43 0x111a2d8c76b0745 0x13416d45b78386))) (q (q (w 0x18be18383010c57 0x18ce18585b9088d 0x9ba31ac1af04d9 0x6342d346398b3e) (w 0x14c629882f88b4f 0x78a3bec57d0745 0x1bec2414863828a 0x6bc1f8886d84de)) (q (w 0x78a437c45508a2 0x3430741e382c2 0xdf2307c0110026 0x2c07148718182) (w 0x1c4e0e8871290e7 0x157a43ac7d90b49 0xa441ee839d0a9a 0x167c135487785a2)))) (q (q (q (w 0x21e615683068b3f 0xb6c43dc04d0012 0x1d1a43fc84710fb 0x94c2d247478c92) (w 0x220e01380fa9103 0x15a22b3c51d0acd 0x10062008885896e 0xdac21187c10a81)) (q (w 0xcbc1688291077e 0x18f412c859e910f 0x16e411a85809113 0x193c1de85d90e66) (w 0x1cce1d886410fae 0x18f2445c8890be9 0x222243ac87504b2 0x194c2fa85d9046a))) (q (q (w 0xa8c1e087149113 0x190439987d70c96 0x191440f83b10716 0x194c3a386490512) (w 0x169c22847339112 0x223619183bc8b4f 0x11c424782211115 0x1ccc3248289072a)) (q (w 0x12f625e84489117 0xec4322488f84de 0x12f413648918c82 0x18f4245825907e2) (w 0xc2c2fa85b908e2 0xe543eb864f077a 0x1d1c399888b1122 0x167225ec6490512)))))) (q (q (q (q (q (w 0xa41bf459d8132 0x1cce1f884508b73 0x183a3a3c2d11059 0x12e42bd460f8c92) (w 0xde4049833a905b 0xf041f3488b86fa 0xb0415e84509127 0x11541628452912b)) (q (w 0xdbc00b82fc912f 0xa2c1f340178526 0x226e145837c9133 0x15a2279c4f30af1) (w 0xb041f4489d8972 0x1ccc1ee489f87de 0x2286287826e8e67 0xdaa451c0950435))) (q (q (w 0xaf444548a58522 0xa8444548a784fe 0xc9423148a984fe 0x22b625c85949157) (w 0x1232457c22104d5 0x2fc1be48b188ce 0xf9c01781369167 0x7dc0f348b587d2)) (q (w 0x4d445bc21f043a 0x104414448b9817a 0xe4c1c682889177 0x22fe20683e6917b) (w 0x23061f382bf10b1 0xbbe1a782ef0de1 0xac0a78215026d 0x12321a7c37d07d6)))) (q (q (q (w 0x5aa1f5c4730472 0x117a0b5c4b309be 0x124226fc5ab0b12 0x230e20786f18476) (w 0x231613f82830979 0x231e17482eb1091 0xa2c148888b0c85 0x232e18583bc9193)) (q (w 0x15fc32487490dee 0x101c206864f0e0a 0xbda37bc88907e2 0x1d1c1d288cb1132) (w 0x19443818533065e 0x193432282d10dee 0x20fc42448998782 0x22a41a787490516))) (q (q (w 0x1c0c29988990c86 0x193416883c10c92 0x222437b84910c8a 0x217c2798432869f) (w 0xae4172843f02f2 0xbdc1ee84230852 0x16a429987e90ada 0xefc46487030b56)) (q (w 0xb44462834f0c96 0x222423b86470c9a 0x229215cc6510c8a 0x10fe2d7834f865e) (w 0x13ce06d83a70a35 0xe8c056828d0bea 0x153400b836d06d6 0x1d1c38185330a86))))) (q (q (q (q (w 0x1764197864d05a2 0x1fe41c882df0c86 0x194432282b90702 0x183431f86470c92) (w 0x22bc10d40179112 0x16be16585508573 0x211a306c2a307cd 0xf7237bc301057e)) (q (w 0x1c5c1be483f877e 0x11c44014717854a 0x7b4237488984fe 0xa2244cc45f08ca) (w 0x70425c48a588e2 0x232601d879e915f 0x233613f829b1115 0x14a2467c04b0609))) (q (q (w 0x6f4457452989aa 0x1fbe17587ee915f 0x1eda468c0bb06f5 0x18ac18347b7862e) (w 0x120a315c2a30e8a 0x5a421447078e0e 0x23561a4833a91a7 0xa8c1be809310c9)) (q (w 0xf9c163871491af 0x22fe14e88be91b3 0xdb20a6c14d026d 0xcbc1b548db865e) (w 0x1e56382879491bb 0x237e1ce876b06e1 0x17d227cc4f9049d 0x74410c487590ea)))) (q (q (q (w 0x121444084a291c3 0x10d422a8451035e 0x1d4c1cb87f90e92 0x5c3208649118a) (w 0x176411a886e9103 0x192446287530702 0x5c32084bd086a 0x18ba25ec8810ca6)) (q (w 0x12f4440c27d057e 0x1904462875310ea 0x149225ec649002e 0x82c0f681e109e2) (w 0x117c23283e30686 0x21c1df80dd059e 0xdc4325839f073a 0x15343f4858911ba))) (q (q (w 0x16ac145829d0a86 0xcbc326862f0e06 0x18fc32388cd0c86 0xac41d683a50c8a) (w 0xef42fa86510e92 0x19244628753097a 0x122a00bc0170c82 0x1044228820b893e)) (q (w 0xd0e1de8749059f 0x193a25ec473091d 0x18fe00b84f1895a 0xa441a783bf0a75) (w 0xfc4203864b0c9a 0x10d4321865108a2 0x19241c087f90722 0x190432286490686)))))))) (q (q (q (q (q (q (q (w 0xd0e31f80170aaa 0xc7c00b87f90aa9 0x21a4155453b8c92 0x30419b837d03ce) (w 0x1df42b246479086 0x8f43238643065e 0x18f40fe82d101ba 0x128c2fa876d0c9a)) (q (w 0xc2c320844b0826 0x192c1d583210ca2 0x1924408847110b6 0x192440884710916) (w 0x18fc1a1853b0aaa 0x7221a1c0170c8a 0x55424284a30312 0x10d422a853b88a2))) (q (q (w 0x1d2418a84ad0c9e 0x5c32483970ff2 0x18fe00b85550686 0x1d2425682cf0c9d) (w 0x5c31f83bd0c92 0x13c2167c0170aaa 0xd0c00b82cf063a 0xb3e25a8592802f)) (q (w 0xd0e16381550835 0x13c6015809301f5 0x19aa2aac2590b49 0x8b4135463f846a) (w 0x44309464184aa 0x532309c6610026 0x184a0a6c0270346 0x7140d44613801a)))) (q (q (q (w 0x191e03683088c8b 0x19263e3813b0359 0x1df60d587ad0359 0xc1a434c12b07d1) (w 0x16841a7487580ea 0x16c41a745a18522 0x1dac1b545b1865e 0x1984309476b8746)) (q (w 0x6dc1f9886c8c27 0x120c38483e090db 0x4ea384c23507e6 0x4ac0d348e382a2) (w 0x239e0c4845491cb 0xdf2399c55d0e65 0x1e1a278c37909e2 0x6a2474c107038a))) (q (q (w 0x89c3df48eb889e 0x1d6a3dfc259094a 0x1d74137475b844e 0x23be46a837c91db) (w 0x5ba07fc09101fd 0x1df4324813b020e 0xc1a478c649009e 0x1df23c7c8070f1e)) (q (w 0xc1a479c1ad009e 0x1d7413547198e32 0x1d762528259044e 0x8723adc4a50eb5) (w 0x3ec0d648f58262 0xa8c40348f781fa 0x6a40a780530276 0x192247cc0750356))))) (q (q (q (q (w 0xc1c18282a300a6 0x23b611388ec91f7 0xf9c1f78151026d 0x1ebe3d7824e826f) (w 0xfba3aec0b30eb9 0xa8c09b48fd8546 0x53c0f3821a91ff 0x240645b81390212)) (q (w 0x240e08f81190f3d 0x16f2482c3bf08bd 0x76c23149078372 0x9c429482989213) (w 0x242e2c384628a53 0x832486c4eb0331 0x1834363490f83b6 0x21aa488c3cf07a2))) (q (q (w 0x1c64419486b836e 0x1c6a38cc2a30fd6 0x662419c34906e6 0xb6418244e389c6) (w 0x9dc1e3879e9227 0xf4c22886ce922b 0xb1c1be491787a2 0xdf248cc451112a)) (q (w 0x8f248dc2c70582 0x2476247882703fa 0xdfc1bd80290fc5 0x247e1c0889a8fc7) (w 0x2486013802907dd 0x1d0605e80b70e81 0x248e004800f0189 0x2382492c74101e1)))) (q (q (q (w 0x13040cc824b022a 0x2f407f48e189d6 0x34a493c21d0432 0xf041f749298142) (w 0xa7e14f87ce9257 0x6623e7c40707d1 0x2cc476492d822a 0x76c40c492f894a)) (q (w 0x2cc3ad83af0d82 0xebc2e281b51042 0x9640da87688eb7 0x3c403085c50bfa) (w 0x2dc10d80951032 0x38c3ef4769894a 0x249c08a87690c4a 0xebc40b875b0cba))) (q (q (w 0x2f405b880a8eb7 0x1f7e14e87488ed3 0x1efa498c1651031 0x24ce36087bf83b6) (w 0xfc449ac4710915 0x1e2c18e88230892 0x1d6c110826f0a2a 0x12942e281b50616)) (q (w 0x1d5c40b83af0ea6 0x24e617582da926f 0x24c40cd8061060a 0x24dc1de86ff0d7a) (w 0x6d4137850f102e 0x1d6c11084a50b8a 0x24c435e4937875e 0x24ee08a81991263)))))) (q (q (q (q (q (w 0x66a49ec3c107d1 0x9bc28786ff1262 0x88425285c5036a 0x1af2498c3af0eb6) (w 0x24ec10f493f82ca 0x2cc32e80f1012a 0x18403180350152 0x1a1c31186b71262)) (q (w 0x143c37f88210bfa 0x6d413785130992 0x1d6c11084a50b8a 0x24dc3fc82df0702) (w 0x3c2498c3af0eae 0x1adc01a80a901c6 0xebc2fe86870c46 0x18c0b3819a9277))) (q (q (w 0x189403886bd1276 0xe043fc82df1262 0x208440b8757126e 0x144c264850f0dfe) (w 0xebc2e281b504de 0x24c63ad8221094a 0x169e18e85a708ad 0x12bc259815d1031)) (q (w 0x20c031806503d2 0x202c0ce81990486 0xff409a8115029e 0x208c436881d127a) (w 0xe1c24183f10b4e 0x166c49886c3047e 0x9bc28785130dfe 0x8842e28821036a)))) (q (q (q (w 0x1adc40b84a50eb6 0x64c1d786870c46 0x35449f824e847f 0x12bc21884b28eb7) (w 0xc4050809d088e 0xd406880cf0622 0x9643ad480b894a 0x202c05480f11032)) (q (w 0x1adc361838707fa 0x1ac01c86870c46 0x1c2c41085fd047e 0x1e2c28984c90a1e) (w 0x1294110826f0a2a 0x205c1d785c5036a 0xaec49481028eb7 0x15a4008840302e2))) (q (q (w 0x12dc25a82390476 0x2cc05680b10cba 0x1a1c31186b71016 0x11dc1108039075e) (w 0x16c18880808577 0x2c4494c4b70a4a 0x34c06880a3013a 0x1adc15d814b07fe)) (q (w 0xe41d786870c46 0x19449440d38442 0x50c066819d013a 0x974075414b8296) (w 0xb9c21880cb09a2 0x16c18884470102 0x52c201856309aa 0x34c1c1838506c2))))) (q (q (q (q (w 0x1d5c1eb875b08ee 0xe434386230d6e 0x1bfc41085fd047e 0x132428884cd0a1e) (w 0x1454262878b0a26 0x6d4252822104de 0x602040c3af0b8a 0x97c0af8059085e)) (q (w 0xc0a069c1b50197 0x1fe41cb82d9055a 0x205c03580090eae 0x67400e80cc8297) (w 0x23403c807d096e 0x9740fa80eb01ce 0x143c37f84b90142 0x144c2648511099a))) (q (q (w 0x1e60da84a504de 0xe0c1a383651015 0xe9403c85250146 0x52c24583bd08ce) (w 0x1adc22386330622 0xe40c986870c46 0x1e2c28984c91042 0x8fc35e80d30a2a)) (q (w 0x6d4252826f0a22 0x1e61d785fd0b8a 0x1f61b283590069 0x119c24583bb0295) (w 0x10b403e86c1120a 0xfd436186bd00f2 0x20440e83f307ee 0xe434386230d6e)))) (q (q (q (w 0x161441085fd047e 0x9bc28984c90a1e 0x17140da84a50442 0x64c2d38823075e) (w 0xd7c01a4079902e 0xefc35e407d86d2 0x120c361408187ba 0x1d241de83810ff2)) (q (w 0xc1c182829d05b2 0x205c0358757094a 0x20604086c0811b 0xc4403e808d103a) (w 0x208c03c84490616 0x1a1c31186b70b4e 0x205c11f80390326 0x143c2ab88210bfa))) (q (q (w 0x1e2c28984c90b36 0x1294110826f0a2a 0x1e61d785c5036a 0x1114216807d0101) (w 0x1a1c31186b700fb 0x155c41085fd0072 0x1e2c28984c90a1e 0x1294110826f0a2a)) (q (w 0x1e41f885c5036a 0x20611f83af0d7a 0x12c418382c110f5 0xf5c0408823063a) (w 0x205c11f806b0012 0x12943ed408180f2 0x208c3bb808c8147 0x28c361808d880e))))))) (q (q (q (q (q (q (w 0x1e41f88081103a 0x144c28a859b0f16 0x8fc252822104de 0xebc2e281b51042) (w 0xfc4252808c80f3 0x1adc252807c8103 0xe41d786870c46 0xc74208887880fb)) (q (w 0x1af403e8823011b 0x28c3618081103a 0x155c2cd84c90f16 0x9bc28785130a2a) (w 0x8fc0358009094a 0x6d441085fd102e 0x1f61f883af0b8a 0x42040c2c10559))) (q (q (w 0x127c25084730322 0x14c0238289082a 0x123c1a9830305b2 0x1ac3ab814b077a) (w 0x11e0048081102e 0x3363a983bb1111 0x1d5c04681cb008e 0x11e40b806b0012)) (q (w 0xeec046c471091d 0xd4c1de40d38ea6 0xb6414487f9091e 0x11c20680d3060a) (w 0x1d5c03e82350d86 0x205c11f806b0326 0x11e03c83af1042 0x12441dd89130ff1)))) (q (q (q (w 0x205c11f806b0eae 0x100203ec04700f2 0x202c13c809d0062 0xcc01a80cf01a2) (w 0x1adc1eb87ed0a12 0xe41d786870c46 0x2452019c38700d6 0x1f54213842302be)) (q (w 0x344050809d0062 0x1fb41658509019e 0xfe435e88230962 0x188c019881d07e6) (w 0x8fc03580390012 0xe1c02385fd102e 0x1e2c264850f0ad6 0x144c2cd80a30a2a))) (q (q (w 0x17140da84a504de 0xebc03e86c3046a 0x7e40f340319042 0x2cc32e84a30436) (w 0x18cc405842b0152 0xc741dc882307fa 0x28c24084670062 0x14542cd84c90f16)) (q (w 0xe1c11a826f0a26 0x6d403c807d0d86 0x12942fe85c51042 0xebc34386230d6e) (w 0x8fc01c800f0326 0xafc1564031902e 0x17f449988188067 0x1da43aa8821075e))))) (q (q (q (q (w 0x130c28740478152 0x9643ae826b022a 0x17f440c8227094a 0x11c07880d51042) (w 0x207c3a683af0e96 0x129415c40798062 0x2542fe881904b2 0x3c403c865d01c6)) (q (w 0x1d341d7874b008e 0x1c8c156407d8062 0x93c0ad81ad0262 0x2c03e850f0e16) (w 0x197440c80e304b2 0x11c07880d500f2 0x207c18383050bfa 0xebc018874b102e))) (q (q (w 0x1c2441140478e9a 0x126c3618895070e 0x20415f83bd0922 0x85409883c3103a) (w 0x3c40d68923022a 0x11c004805100a6 0x129418283070516 0xc440f874d0e96)) (q (w 0x11e41083af102e 0xe1c13786fb0f71 0x1b0a03cc4a5046a 0x4c440e80791112) (w 0x207c08a892f0cba 0x1d4c1dd88210062 0xc7441181c30eae 0xebc2e28817008e)))) (q (q (q (w 0x54c1dd849080f3 0x6b40c181cf02aa 0x1e40d58047063a 0xc43a58817103e) (w 0x128a03ec74d075e 0x111c233842b04c6 0x14542cd878b0902 0x8d41c3826f0a26)) (q (w 0x73c084807d0d86 0x1e40d681ab0306 0xc741dc88230386 0x171441080470616) (w 0xebc018881f0e96 0xc640b874d094a 0x11e02b80590f3d 0x114202cc3bf08c1))) (q (q (w 0xa4417d40798822 0x276187844880fb 0x147a050c7d1094d 0x28e3698011001a) (w 0x3407e80fb034d 0x12444140cf8022 0x33a068c1a9034e 0xd2c19d40cf8026)) (q (w 0x3ae44f82a881a7 0x52e0a9814f034d 0x23a20c0c28b07dd 0x4c403b423f886e) (w 0x106215cc7e304f3 0x204422b42bb9236 0x1bc0a7813a857f 0xd2181c1a9034e)))))) (q (q (q (q (q (w 0xb4417b4035815e 0x1bc0348014868f 0xd4e413823c802b 0x3c21acc3370511) (w 0x1dc078435f8052 0xd7e05f835e86c3 0x6aa1b2c3bf0cc5 0x6aa099c9210266)) (q (w 0x2172015c0250056 0xda6246848f058e 0x52c0d5804b02dd 0x52e0a9814f020e) (w 0x6dc1ffc3f30889 0xdac3af82f68803 0x109e2038452882b 0x10c61d882d10a61))) (q (q (w 0x1232261c8110779 0x131623984a303fa 0xaaa266c2d10741 0x14c619d888b0016) (w 0x5642b1c2c70835 0x594212456b8912 0x18ce274819c8b4f 0x18ba37dc40d0511)) (q (w 0x1c2642382ad05d6 0x16b2391c7490fad 0x237a387c3bf0e1e 0xb1420d474d865e) (w 0x1d5e04c81e68eab 0x1d6e16288eb082d 0x8622a9c27f0aa5 0xb04421475d83f6)))) (q (q (q (w 0x12c0d3476986f2 0x86404881e68097 0x10ec2514091843a 0x23ea3bbc2830756) (w 0x12c0d5479f80da 0x5540a881aa8097 0x2043ad83068fa3 0x9f416d86f28eb7)) (q (w 0xc61ab80308de7 0x1d02069c09701a5 0xc6c03c47418182 0x1f561d788da8637) (w 0x159211fc10f047d 0xb0c45345658762 0xd3e1d8834e8fb7 0x2492161c2c31101))) (q (q (w 0x12a420047e389da 0x202e14388888803 0x10fa40cc00b1171 0x2447c443f8762) (w 0x1e7e004879e903b 0x1c021b4c78906d1 0xec42d847018952 0x1dae1d7876a8b63)) (q (w 0x105240fc0f31205 0x9c15c44158766 0x20861d988768573 0x20c2411c4ab10dd) (w 0xebc46e48318956 0xe4e1c988cc90bb 0x1d1a435c4ad10d5 0xecc2d047478762))))) (q (q (q (q (w 0x1e3e03a878e8b43 0x221a3a6c3af0e99 0x12b4436486f8766 0x1d6e3e3875a90db) (w 0x16e221dc1870875 0x4bc45b45b9804a 0x1426030850890ef 0x21ca43cc3bf07bd)) (q (w 0x10b438648738012 0xbc1f288e29103 0x12c0c3816e87cb 0xa441f04187834e) (w 0x20a605b88289107 0x221e03081150355 0x4e2444c09503cd 0x114a09cc1e70016))) (q (q (w 0x10520f3c3d107a6 0xaac1be48a78522 0x4c409487869173 0x86c0fd888891b7) (w 0x1bcc156488981e2 0x106a46ec78f0de7 0x223246fc3e9113e 0x223613f82830696)) (q (w 0x100a474c4dd0245 0x1c414f4403913a 0x23ae07d8926853f 0x23e6493812f01f5) (w 0x23ee05b80bd11ed 0x1baa481c0ff0431 0x23da489c6dd07e6 0x4c29149158026)))) (q (q (q (w 0x248e36b800d0022 0x228a075c0eb07dd 0x23ec3b388a3816e 0x3c247dc07511f2) (w 0x113c3f84925816e 0x10a2494c3e901d6 0xd341bd492f85a2 0x24ce197845e9263)) (q (w 0x4021c4c3890a51 0xf3c00680110026 0x24ee00980fa926f 0x24f62e7830f0d45) (w 0x11fa285c4d30a15 0x10e422a493f87e6 0x25063fc83951022 0x237a474c4d111d1))) (q (q (w 0xcbc410494382aa 0x251e05d821a928b 0x23d24a4c1310431 0x14c494494b8182) (w 0x1d43bd81ab0efa 0xf0440c813101d6 0x25360ed820e9253 0xe3c18380ef06f9)) (q (w 0x25463a4894f8536 0x4c008800d0a4d 0x3407e49538d96 0x3430e49558026) (w 0x187634d80130022 0x22d24a2c3bf1289 0x11c44084957880e 0x169c3e6820c92b3))))))))) (q (q (q (q (q (q (q (q (w 0x1f360ed83bf023a 0x101417183410acd 0x119423082b7028e 0x6641ef83e30852) (w 0x1d3c1df81650f9a 0x161c27d87c10aba 0x4740ed820d09ee 0x159e03386a289ef)) (q (w 0x1f3632a81650cc9 0x9c4adc16f0351 0x34286495d8012 0x143636380110026) (w 0xbe2051c0130145 0x129a274c19b09d2 0x47436f490d921a 0x23c232495f8cd6))) (q (q (w 0x6dc2c08400811f 0x16060db826c8803 0x178a484c32f1211 0xf442454961844e) (w 0xb4436c496387aa 0x259617d82f90522 0x1cd4332811d0db1 0x12ac3744967833a)) (q (w 0x8a431c4969895a 0x249e02589268c73 0xe823fec10d0ff9 0xfec29244f989f2) (w 0x1cfc098894292d7 0x66c00c81269287 0x7409241278332 0x12cc26d812692db)))) (q (q (q (w 0x25be0308306824f 0x25c612284410849 0x6a24b9c7c10849 0xc7c22a406d80da) (w 0x1fe41cb841712eb 0x18824bbc48d091e 0xc1a4bcc1c7038a 0x11924bdc7f5112a)) (q (w 0x3543b3497d866a 0x24017878e92ff 0x3c24c0c1ad0c92 0x70c04e498381aa) (w 0x238e01388e2930b 0x12ca4c3c34108dd 0x10dc31044db89b6 0x22ae23388aa9313))) (q (q (w 0x1f224c5c411057d 0x143c38586b31036 0x196c1138267131b 0x19c42fd82590bc6) (w 0x2634135498f835e 0x96432d85e3044e 0x98a4c6c6710bf6 0x25dc0fe8303030a)) (q (w 0x126422984270826 0x256422a4303893a 0x1fe442644998946 0xc0c24c8495086a) (w 0x12ac25686b50d62 0xc0e4c6898f0d56 0x1f2224ec1db0a05 0x1142426c50f0e16))))) (q (q (q (q (w 0x204420889598936 0x1ac44bbc7490756 0x263425584ad0d6a 0x2622181c3030d56) (w 0x13043e449898296 0x24fe254893e931b 0xf7c1f182b70809 0x26460da85c2931f)) (q (w 0x1192050c1650141 0x44c4c3c461130e 0x12cc25c84d70b2a 0x135e12c85fa8227) (w 0x1c2c12581650d5d 0x190c4c882670a1e 0x258426b865b03b6 0xc0c32d86710d66))) (q (q (w 0x8e411d86208607 0x115c21c88ba8cb7 0x594125443988aa 0x12c01580fe9177) (w 0x3fe09888f50432 0x69a4b0c3bf08c9 0x128a4c9c04b02de 0xb1c247499584a6)) (q (w 0x265e1f58473082e 0x10ca42ac15910a9 0xb8c219482d905a 0x266e4c885a49333) (w 0x10a24cec595130d 0x267e1df85a90ada 0x268625c8569131d 0x268e0fc81fd0431)))) (q (q (q (w 0x19c24d2c2350bc5 0xc744bd49a79036 0x12ac2aa85fa92f7 0x1a5414a870e8aab) (w 0x69c2578075022a 0x5840ef84b30352 0x8cc117815b02d2 0x135c135824f049a)) (q (w 0x16a42838555035e 0x12ac30f86a90d0a 0x1d44a181aa8aab 0x4c440c80eb1252) (w 0x1c1428785550d5a 0x1acc35a84ab134e 0xc0c1e086af0ce2 0x250e25587048aab))) (q (q (w 0x264425589a504dd 0x190c35a89430a1e 0x1d43bd45558aaa 0x188421b84529287) (w 0xf7c1f883eb12f2 0x4c409486ad077e 0x1a43a04621822a 0x56c0e881ad043e)) (q (w 0x135c4d3824f049a 0x1c2c18186b30c42 0x1d0635786710aae 0x59426b881b049d) (w 0x12b435887410c86 0x155433886af0e0a 0x70c00a47418e16 0x56c35880b70352)))))) (q (q (q (q (q (w 0x74412786210436 0x16ac28184c10fd2 0x6bc1108927094e 0x135c4d3826d04d6) (w 0x143c35786b30ce2 0x5618185550e82 0x10a421181611059 0x1a542ac82d10ada)) (q (w 0x23e44d183c30c42 0x25e424288290946 0x10d418f845508a2 0x1db43fc839705be) (w 0x1aa4110822d0462 0x178c35986710c3e 0x8b635586b10606 0xb44310855b05f1))) (q (q (w 0x61434a8061034e 0x12643eb830b0f8a 0x196c4c4894108aa 0x126618186ab0472) (w 0x1db43fc843512e9 0x8b413381af0932 0xefc33884d70d56 0x1abc35889290d5a)) (q (w 0x1acc2aa87410a1e 0x12b435889770606 0x1a9c2aa86ab002a 0x190c26b899a802b) (w 0x242116c671002a 0x45420981c9021a 0xc7c0cc845508a2 0x1db428287f90e9e)))) (q (q (q (w 0x99c40d8221049e 0x190c0b286ab1322 0x12b435886af0ce2 0x196c3b644998606) (w 0x1aac21a84370ff2 0x12b435884990a0b 0x5411684d70606 0x15543a0850f0ce2)) (q (w 0x8b616887ca802b 0x25ea24cc1290121 0x1aac40b892900ea 0x1c741ef45558606) (w 0x143c3858557049e 0x1ab41f983bf04d6 0x1c2c127815b0ef6 0x8d426b826b0a1e))) (q (q (w 0x205c4d380750bc6 0x1ad425286710d5e 0x155435883030d66 0x206c3c64555802a) (w 0x594252826d0a1e 0x6bc310c6af0c3f 0x1554321831d08aa 0x19c400a84d7102e)) (q (w 0x1ac40db86208cb7 0x5433884d70cb6 0x21f22aac5550c86 0xc743eb87f10586) (w 0x188624d8929086a 0x1dec0d783ff0d59 0x1e2c127815b0352 0x9ac28785150e16))))) (q (q (q (q (w 0x1ac426b83030ce2 0x10ac25286710c42 0x178c11a83030aaa 0x205c03a89a70d6a) (w 0x11743e14621802a 0xe0412c879b05a6 0x205c3eb85fb1036 0x1cec0d7861e85a7)) (q (w 0xa7c14e82c104b2 0xb4c3a483ab0bf6 0xc74357862f02ca 0x205c21586ab086a) (w 0xfa2169c5e3046a 0xf041f88165125a 0x1bfc3c584450d5e 0x1c9c356850f0a2a))) (q (q (w 0xb4c35881b70802 0x1acc11a86210c86 0x5425286710bc6 0xb4e2aa842b0d6a) (w 0xb6430f88fb0c85 0x1fe424486f7035e 0x1c8c433845508a2 0x1aac282831b063a)) (q (w 0xb4c357867109ae 0x100600a88170606 0x21d43fc880b0ea5 0x2374258828b05b2) (w 0x45409783bf07c6 0x56c3bd81ad0d5a 0x1d43858557049e 0x187c13686430a1e)))) (q (q (q (w 0x170c20086b10386 0x135c40d86b30d5e 0x129433886ab102e 0x5618182d3002a) (w 0xb4e0b287af0e69 0x1402200c0670335 0x104c333445d836a 0x9d41b844d78c26)) (q (w 0x6ac00b450584e2 0x6bc0308115032e 0x15560df826e832f 0x109a130c50b04c1) (w 0xfb20c7c18f0312 0x143c120450b881e 0x18fc2ed45c38e0a 0x6dc2d245e38f62))) (q (q (w 0x184e00889548bf7 0x2172273c11d09cd 0x1b4c051461f8516 0x6d403387a88147) (w 0x174411485ba8c43 0x190e25785768c7f 0x17e232dc1151105 0x242338c69701ba)) (q (w 0xf2423e412d825a 0x88410e46ab879a 0x1ab60ce826f022a 0x16ea38ec4070921) (w 0x1ecc3724723836a 0x1cee00482aa8e4f 0x18e23a0c2590b69 0x17ea3c6c4ab036e))))))) (q (q (q (q (q (q (w 0xa441f145fb895a 0x3400985208f37 0xcbc23247a98022 0x1a1c38647af83b6) (w 0x12d2386c6b70c46 0x60206fc0df01c2 0xe0430f40e1822a 0x187e21a88668303)) (q (w 0x21e23d9c1830c25 0x59437247c3823a 0x19c433747cb8d02 0x19f40b286e09037) (w 0x23e6483867c9107 0x4c008800d0c49 0x1ea636787a88c4b 0x1892483c2910db5))) (q (q (w 0x8e425e46258d72 0x1a5c03385c4897b 0x24b40dc819c925b 0x1f92496c6bf0b8a) (w 0x250610e837f005e 0x255610a837707dd 0x244446c88a90e29 0x136246cc3d70546)) (q (w 0x4b209ac8b7026a 0xd34445412d8212 0xdf24bbc2a310ca 0x3449d49798546) (w 0xa8c38d493b8022 0xd44498847492f7 0x1154176862e9263 0x20924c4c2a30e8a)))) (q (q (q (w 0x272412c02d06ea 0x24238fc1b90e3e 0x1c6209cc84b0272 0x25c1b0471980d6) (w 0xdec40c813511ae 0x19c35241358182 0x159c2e743618ba2 0x1f61d9807c8acf)) (q (w 0x26121a3c3b1068d 0x12a41ff43b3895a 0x1e1e0f3878687ff 0x2232201c3c90805) (w 0x3d40b548198692 0x223613f898a82d7 0x2592416c3cb1059 0x43c21c43af875e))) (q (q (w 0x13361d884cc8873 0x18e222ec4ab08b9 0x217434246398956 0x23ba348c2710d22) (w 0x1afa2dcc5b90052 0x1d5c4a048ef87fe 0x37430247578436 0x25961d288ca9283)) (q (w 0x59444181b90b95 0x1f5414886ba8373 0xc3c03e498586de 0x141628286849317) (w 0x1a1635783870bd9 0x1abe30180dd0d75 0x17ba4c8c13111bd 0x5444c9499b870e))))) (q (q (q (q (w 0xf7c0108528934b 0x10e021816a8a53 0x1b0a0b5c1090931 0x6a224cc6bb11de) (w 0x4a402548ef80a6 0x21b611a886c934f 0x22da4d4c1b70331 0x9b24d5c21f0132)) (q (w 0x2dc3b344e389c6 0x26be14886a2935b 0xcec13f83491171 0x3dc07c84649173) (w 0x233e02988ce81ef 0x1b724b0c32f12c1 0x26be3ea836f135e 0x155245cc8b90fc9))) (q (q (w 0x6d439a45558466 0x168e2d182889363 0x16ca4d3c1c7134d 0x1fd24d8c5ed1362) (w 0xc0413e828505da 0xc5c2d149b38c5e 0x26442849b58506 0x43c0e481e690a3)) (q (w 0x12425849b78216 0xefc497404980a2 0x6d4393819a9373 0x74445d49bb8ca6) (w 0x454287821f0e16 0x59425284e304da 0x1df24dec25909c7 0x120a039c12f00e6)))) (q (q (q (w 0x155c2cd83dd0712 0xc44189850f0a26 0xfcc0e1888f0dfa 0x1f8a188c235094a) (w 0x205c038803110e6 0x21cc27643898012 0xec434e48738712 0x2c2dc49bf8d76)) (q (w 0x1afc1d886a08b73 0x270e1d885c49383 0xe2406185b910e5 0x21ce03a88f68713) (w 0x12941f98235111d 0x271e3a483bc938b 0x1a0437289bd0c15 0x1bf43a085bc9393))) (q (q (w 0xd643f0474184d6 0xdc16443598fce 0x241619289048fc3 0x271a4e5c38f1199) (w 0x524e6c80b0ea6 0x26f42ee49cf8062 0x18f24e8c86d0bda 0x27443a585d90b06)) (q (w 0x174c43685f48b07 0x272432945838b06 0x1be4271864a8bb3 0x193a271c6d90cf2) (w 0x1b8433e8607137a 0xbd42ec84e30b06 0xe2438881d10fb2 0xdec1c089cf0182)))))) (q (q (q (q (q (w 0x30427689ad0b3a 0x73c4ad44e3939e 0x87c03a81290ffa 0x138c04a88a30e22) (w 0x273c060838909b2 0xe444b189cc89c7 0x138e4e789cb09c6 0xcec0c6834d0945)) (q (w 0x3441bd81cf0312 0x1fc43e383bb0772 0x13b4028804f1202 0x304271800f00d6) (w 0x1d02027c389139e 0x247c3dc40d1894a 0x143c2ab83f307c2 0x122a271c5130b36))) (q (q (w 0xb041de8583892e 0xe441be82ab057a 0x205c06884e30f3a 0x87c1108115137e) (w 0x1f9445c809910a2 0x13c40b89c10182 0xe3c2d1404f8712 0xc741c880d18716)) (q (w 0xf441e9845089c7 0x176427189c68bb3 0x3043f384e3863a 0x205c2fac04f139e) (w 0x19bc1d886728c7b 0x212406883bc8c9f 0x17d4406863d009e 0x1d2424d89188e83)))) (q (q (q (w 0x30440687410f8f 0x1d0631e85f5009e 0xaac06083bb06f9 0x17d431e87410642) (w 0x23f2027c389009e 0xa8c46b84f10202 0x7243fe88508203 0x262407d80b706fe)) (q (w 0x1c5447e88350262 0x4041c8838f0782 0x1d141518307009a 0x13c1eb83891222) (w 0x57c08144f1939e 0x17d6341869f0a3a 0x18f61d8830f0b89 0xec43d1846b0be9))) (q (q (w 0x664496856701ea 0xff43558481033a 0x2704252848307f6 0x1f6408a88910acf) (w 0x120c1f8873f07d2 0x143c28986ff0b36 0x17d61e0804f094a 0x1bf23a0c9c30b81)) (q (w 0xb7c11a87410bea 0xef41c087f7102a 0x21243ce880d1382 0x87a2fac4f1139e) (w 0x13b4007809904f2 0xdec069834b0676 0x3040278389076e 0x34e2fa89cf09e2))))) (q (q (q (q (w 0x9e62fc83b10bf9 0x8d41a5c4351045 0x2124278879d102a 0x273c1de87f70702) (w 0x3043e380d30bb2 0x34e06985d9139e 0x219446c8955091d 0x13c61dd80d28713)) (q (w 0x19c33789bd0d3d 0x6d44e482350ea2 0x20641a688c510b6 0x4c409a800f0676) (w 0x9e425289ab022a 0x13c41bd8741102a 0x1ffa09ac0c1009e 0x4d418a89110546))) (q (q (w 0x34c02783d70182 0x34e42a812c809f 0x1152027c04f139d 0x25ec31582ed029a) (w 0xf0446c874511fa 0x4d614d8748825b 0x19f214dc25905a5 0xb4e37386070f76)) (q (w 0x1b7430187bb0cf1 0x18f43dd866e8677 0x13c60278813127a 0xb72022c04500b9) (w 0x1f1402282f300a2 0x13c4223842b0946 0x9e425280d501da 0x1bf428a878b0386)))) (q (q (q (w 0x243c33740458e82 0x10ac223893d0c7a 0x26c05382030946 0x22440228765101e) (w 0x454106856703a2 0xfa41ba8373054e 0x70c1e082df0e2a 0x1e2c28784f50dfe)) (q (w 0xfc43dc89bf0a2a 0x166c24084670906 0xd2c4e086fd0a26 0x1d041c5880d0fee) (w 0x1ec43ce84a50702 0xd2022c04f1026 0xec435e40018002 0x1144068748806b))) (q (q (w 0xd601a869e808b 0x271a02ec04f0bc5 0x11640b880d008a 0x1afc33e80dd05a5) (w 0x80e02786670c0e 0x11ac28e80cb0205 0x192c1fd83fd0f46 0x1a2c31485c90dba)) (q (w 0x1ee435584830c06 0x1444289859b0902 0x32e25287d904de 0xa941ba88f10ecd) (w 0xa9e027807510ea 0x17b436c886d0c99 0xfdc3d040cb8196 0x8341ef80ab03a6)))))))) (q (q (q (q (q (q (q (w 0x41df88ed0332 0x182c2e886df12be 0x1b5437286eb0be6 0x132433586370d26) (w 0x194c37f84f50aae 0x9bc28785130196 0x178c10182a70fb2 0x1fdc09682df09c6)) (q (w 0x12944e383810716 0x23b2000c045009e 0x70c1888121015e 0xf1425285e90b8e) (w 0x1b3c1df804f0cc2 0x1b4c31584e30d8e 0x414286d70d96 0x6022835705ea))) (q (q (w 0x273a022c0b906b1 0x20fc49e40018002 0xfcc28789c50aae 0x22544e086fd0386) (w 0x222c01a89bf0516 0xe3c13f849b1152 0x1b02065c741102e 0x2052096c6a30762)) (q (w 0x1e7402e83bd0196 0x1760008817071e 0x5943108671049d 0x253c02e40cb84b2) (w 0x19f2000c9cf0002 0x271202ec6e70f7e 0xa9445942038386 0x42c11e8788850b)))) (q (q (q (w 0xb042c142a58222 0xeac3a482a79116 0xb4e1db880d102e 0x216ec3b30b95) (w 0x101c46042d385a6 0xb4c42488168623 0xe4c4e342d38002 0x415283b705a6)) (q (w 0x13c0188303009e 0xa9442489ce854b 0xa961dc80018002 0x80e000830b0405) (w 0x1d941af8337101d 0x2a406a837b06fa 0x204c32787bf0f76 0xc7c3fb8811009e))) (q (q (w 0xb4e40b880d0002 0x143c38580cb0c9d 0x4b4169889108ba 0x1d0413c88150f62) (w 0x1e740278813094a 0x454487864e8197 0x26fc1f884f507d2 0x1bf4101888f0a1e)) (q (w 0xc2c25287410386 0x204c11589c10002 0xf04096879d009e 0x32e40a80350196) (w 0x143c29c858512f9 0x9ac3438623096e 0x2ac05780dd01b2 0x76c3df87bb04b2))))) (q (q (q (q (w 0x128a055c031094a 0x11c448e80d9907a 0x8ae000804f1022 0x8f413cc3c110a5) (w 0x124419182f1098a 0x1d040e1888f07e2 0x205411380010616 0x203411589c11026)) (q (w 0x32c40b8391094a 0x2182169c04f054a 0x119c16989bf120a 0x143c1f885850916) (w 0x27040e186fd111e 0x1d04113812d0456 0x12940658391102a 0xd440b80010616))) (q (q (w 0xa940278813101a 0xd43ed8816806b 0xefc05540358002 0x1b6c303867d0157) (w 0x13c37386670dc2 0x32e0008035063a 0x180c33c80dd0675 0x2ac340412d8d76)) (q (w 0x244c1f986e50c16 0x16f2115c12d0196 0x172c2e785b50156 0x4b4115888f0386) (w 0x32c000830b094a 0x198c10185ba8157 0x13c06580ab0cd6 0x174c06e87ba8157)))) (q (q (q (w 0x17742f285db0be2 0xf0446c833f0156 0x13c2f18035063a 0x80c2f440ab8002) (w 0x1b5c48886cf0b8e 0x418e80ab0ea6 0x172055c9cf006a 0x181c4e687190152)) (q (w 0x13c33385210bde 0x258c18a8045050a 0xd4000831d0632 0x223a022c0ab0722) (w 0x20741f88221035e 0x25dc47f83e7091e 0x129415181010782 0x4142830b009e))) (q (q (w 0x1140558391006a 0xe444b187531016 0x2ac0008035063a 0x602780310606) (w 0x3c2018c6cf0511 0x4382403580e2 0xa4012837c808b 0x304276837d0556)) (q (w 0x13e20986f08053 0xeca02ec9631005 0x12ac352407187e6 0x32e25586c28157) (w 0x304071873b06f9 0x9643cc40298052 0x80e0db8268825b 0x1692115c5e304dd)))))) (q (q (q (q (q (w 0x42cf42858002 0x42f1859e854b 0x4ae095850a8557 0x18e2169c0010b55) (w 0x441542f18002 0xcee000836a8647 0xe7a1a5c0010741 0x41ce43598002)) (q (w 0xdae000836e86bf 0xdb21b7c00106e1 0x41d1436d8002 0xbe600082f886e3) (w 0xbda17dc00105f5 0x417e42f78002 0xdce000872885fb 0x16a21cec001094d))) (q (q (w 0x4381439f8002 0xe8e00085ac8743 0x5a1d8c0011081 0x42b840178002) (w 0xfee000870e878b 0x1c021fec00109bd 0x4274445d8002 0x129600085028903)) (q (w 0x282253c00109f1 0x44cf40a18002 0x1326000890c896f 0x65a26fc00109cd) (w 0x441c41978002 0x139e000878c89c7 0x1272274c0010bf5 0x43ca449d8002)))) (q (q (q (w 0x13d6000871e89e3 0x1c1a27cc0011309 0x428245038002 0x142e00085c28a0b) (w 0x1c82288c001135d 0x1b4c3a440018002 0x23ec1f281ac8a27 0x7243c7807507cb)) (q (w 0x21ec25181890f5a 0x104c24284890dee 0x10d4228845510ce 0x144c3eb88490ff2) (w 0x1f5a289c31d0da6 0xe5c03c84110416 0x28a289c31d0a26 0x122c248847302a6))) (q (q (w 0x223403c8411031a 0x271a03cc6d3072e 0x5040f145158da6 0x93412783e1044e) (w 0x145c260855d04ce 0x19a20f1c5450a82 0x144405480b30436 0x3743b5833103c6)) (q (w 0x28c0f481f90c12 0x128c14882530312 0x12240d786dd05a2 0x19fc1f88413090a) (w 0x115443386c10dc6 0x1fe421a85f108a2 0x212435985150702 0x1b4436980790e92))))) (q (q (q (q (w 0x5a03cc5130d46 0x18403381e38352 0x69c32d86b28663 0x6d419280170ed2) (w 0x151c3f4826706e2 0x14d4296852f0a2e 0x3740c2833105f2 0x7f4168867f0146)) (q (w 0x88425186c104a6 0x123c41e83f1089e 0x1b74371848b104e 0x1a8c3a4847110b6) (w 0x173c190830b0a26 0x18243698811072a 0x150c1b5407980f2 0x12fe25f836c87c3))) (q (q (w 0x2042289c7750675 0x59439243cf879e 0x7360e684588a2b 0x1c2442380091271) (w 0x2f415787e088b3 0x2cc25f42af8182 0x9e013813a8a73 0x155e0d388e30351)) (q (w 0x1124223817f0805 0x159e01285b88807 0x187a2b8c2010479 0x3fc00b4585863e) (w 0x9ac2cfc221035e 0x123a2d2c26d0b02 0xaa22d4c2390eba 0x4ac1cb88f5005a)))) (q (q (q (w 0x251a095c8c30476 0x2ec3c241e583ca 0x16ae48d84168553 0x6622d6c15302d5) (w 0x10dc47345b98282 0x17d6238885a8b87 0x17ee433818d105d 0x187e005859d0fc9)) (q (w 0x1ab2093c5b9024d 0x9a22dcc51709d6 0x12d4081822304aa 0x45c08d815d02c6) (w 0x145c275819d0336 0x58e0b283b0822f 0x9a6296854706e1 0x12d603e875f069d))) (q (q (w 0xc8a310c31d0bf5 0xcbc1b84323865e 0x18e61df88208c57 0xdc431ec2d10dc1) (w 0x19361e088c08c97 0x2452321c6430865 0x2542327c011001a 0x194e18e87d70bb2)) (q (w 0x258c3eb89cb0e91 0x13425685208cb7 0x24c38b83070602 0x258c3a9837906fa) (w 0x1d4c1de813512d2 0x4d6329896912c6 0x8f448e810d0eed 0x209c1e083890cc3))))))) (q (q (q (q (q (q (w 0x202c4bc8471091e 0x4d609a865312d2 0x68c49543898722 0x170c1a884a28ca7) (w 0x194c1a8c1c9021a 0x10d422a84510816 0x1d2414482a312f6 0xe2c1c785d90b46)) (q (w 0x4d41c48969063a 0xe262558680826b 0x1d2444a87d31365 0x25a43eb831d0bb2) (w 0x1aae25586ea8ca7 0x25a43eb849b0ca5 0x1ab625680308ca7 0x1b1e0c188cf02dd))) (q (q (w 0x54c24984710d59 0xc6418a81a10fa2 0x1b1c18e81cb039e 0x184a0c1c6530306) (w 0x123c0fe8827030a 0x11c41d5843b0946 0xc6418a86ad050e 0x128a0d0c653063a)) (q (w 0x211a21dc437030a 0x233c21a841105b6 0x124e417845508ae 0x194a309c4ad0dcd) (w 0xcbc35f46c78916 0x2212365c4ad0d62 0xf8c42f836f003a 0x163416b855d0a86)))) (q (q (q (w 0xefc22f83c50b16 0x1b3435f86e10db6 0x12b435886310d1e 0x184c36384670d96) (w 0x20407e82b10106 0xb6c1458845108e 0x56c23b88cf0c5e 0x124c1de83ad074a)) (q (w 0x4d432981830342 0x60e3ef862e81fb 0xef41d680fd12c6 0x129a07ec6530342) (w 0x1afc303867d04b2 0x37433e41a1895a 0x12b40d086bf0c0e 0x124e18e85d88343))) (q (q (w 0x21fa253c1a7002d 0x20bc22b84350822 0x116425146c788aa 0x1044203844d090e) (w 0x104410546f18d8e 0x124c3eb87490636 0x125c247431b8ca6 0x1ea237bc653077a)) (q (w 0x25bc0ce46fd895a 0x47410884fb0e9e 0x1b6c43a80170fb2 0x2cc245840d0582) (w 0x11cc11c85ef0cce 0x1ac437b82210ca6 0xeac1d68031026a 0x1bfe18d83bd095a))))) (q (q (q (q (w 0x151400b84ff0f69 0x1b2c165836f0fe2 0xa74309874d0db6 0x17bc16480b30516) (w 0x8ec0ab81590cce 0x1afc01886ff0f52 0x194c09a84ad0d62 0xef41d683ab074a)) (q (w 0xc637b82210636 0xeb424582c10c5d 0x43c3a48497077a 0xc632983bd0062) (w 0xa760d787630fb1 0x93c4418943002d 0xa74133850f0e16 0x88433e80dd04b2))) (q (q (w 0x11c407e880b091e 0xc6418a86ad0ca6 0x12b430386bf0062 0x198424740fd8636) (w 0x1ab43298471104e 0xc6c0188319062a 0xcbc309403181fa 0x93e1cb896881fb)) (q (w 0x248a14ec4ab0dc9 0xb0c018431b8956 0x1d427589ba872f 0x1744375885d0a8a) (w 0x32c01883810956 0xc1403088090516 0x194e09a8015063a 0xe5442385850511)))) (q (q (q (w 0xc41cb8493063a 0x1ab2249c653026a 0x37414d4653862a 0x5c3ec86e10cfa) (w 0xc1403087f10c0e 0xe5432984ad0d7e 0xe5c018849312d2 0x19405684ae8537)) (q (w 0x66c3ea858f00c6 0xd14275853f1132 0x10a41e285750ade 0x190a031c32f08be) (w 0x57c0b380ad003e 0x1f5442e835f05ce 0x150c2a684230852 0xcbc2c5858d0f82))) (q (q (w 0x10d429d86c680cb 0x59e0188135062e 0xcc3b5802d12fd 0xb9e1c088750516) (w 0x1b5c18e89b510f9 0xa6c1cb813512d2 0xcbc17343458956 0xc414d80150596)) (q (w 0xf9443a43c5826a 0x12243d683c50e96 0x1b1c0b384510326 0x4d443d82f500f2) (w 0x1fe417683970fde 0x59e14d83450062 0x1f64032888300c5 0x17343478631002e)))))) (q (q (q (q (w 0xcbc1df82e70dc2 0x1b6c2f786e10c26 0x4d40b386b10d7e 0x12ac14d82cb0702) (w 0x12b448b8031095a 0x19618e865280c7 0xe5c018839500c6 0x12ac3054063868a)) (q (w 0xcbc3b5816781ba 0xa2c35580150712 0x32c026831d060e 0xa0c1ca82db12d2) (w 0xb2c0188381026a 0xd4422a42e78536 0xd164b484510816 0xe5c01881350731))) (q (q (w 0x20a409b435185ce 0x4340b781cf0ec6 0x22ec4a041378782 0xf96256867c878b) (w 0x22ec12683c50d79 0x7440ce84e50a0e 0x3bc00b809b0fba 0x624053876301da)) (q (w 0x94c09b8013030a 0x103c08a80fb0946 0xf9c1f784850ad6 0xf0403082ff1242) (w 0xbb409a82e70672 0x1fe42c283e505b2 0xd44031829b0062 0x29e25686068137)))) (q (q (q (w 0x3b619780dd0ed5 0x29a07dc4ad0d7d 0x1c6c14580fb01da 0x161430983e50136) (w 0xb2c01883810ff2 0xd4417380630536 0x1bf2031c135002a 0x444085810f0bb2)) (q (w 0xe5c032406380c6 0x1764356406585ce 0x19403187ef075a 0xc41cb829b05ce) (w 0x18e25685ee8063 0x1502032c4ad0d61 0x21bc1a7842b0e66 0xf7a04dc3bf0522))) (q (q (w 0x18408a82f90ab6 0xbe2076c1a9034e 0x1fa429983df110e 0xefc497856f0ae6) (w 0x4de3fc829c826b 0x2aa09ac2d10269 0x3b214dc0310ff2 0xb441df813502b6)) (q (w 0x4d603c86aa81db 0xb9e25587f90dbd 0x4d407687f90195 0x79c14d830b026e) (w 0xed863e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4722911480553876881456),(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1753174),(11,1425454),(19,1035927981128999055),(20,69521204589668203077492882),(21,96768768532615),(24,1695873),(25,1035947225669755014),(26,113809789468807),(33,247610677356250354299502420008),(34,3383424),(35,16616688715103144019930474951534026758),(36,8486466158036507517062),(37,96768768655499),(39,1121528812863414441),(44,13651113095330943262770),(46,9187577558973267247304),(49,16107184152),(50,131955757686870),(54,932341891634380939),(56,13577348635934461648913),(57,932345739924816007),(60,16712081522),(62,12322888959833724805134),(64,1049465171377447046),(70,136903694917816),(71,13651108582381641228307),(72,101167352152230),(77,4888575732296960671438803516973135),(78,111225898279992691517685777),(80,4722848401019082522671),(81,98967590600818),(83,16107184156),(85,136353267327054),(101,16644055130),(102,9187559539077065351375),(103,8412526042313250930856),(104,74962293182703810020827344),(105,127008761110697),(108,75264635367607107359219900),(111,122407096840672632358789126),(112,127008760193063),(117,8523413693231168536710),(118,596752690872799138695040794727),(123,203417369329699),(125,16107184218),(126,1080934835176530003),(127,1040432681274704047),(128,8523368657784717525126),(129,14905419600110310195234),(130,95117554827398),(137,503637843795665278203456558679590902759458),(139,589390329183402363656569190938310137233422),(145,10846928735012546469894),(146,10847144907794660253702),(147,411078048925822023393198867443441444667426),(149,75264155630656302175609001),(150,1855553419180703773),(153,1040455770549117063),(154,16174293106),(155,1026940025743351914),(156,8486331036855224877224),(157,1035927981128999046),(165,12416573609),(166,100067437764751),(177,4722848400468722704410),(179,1116963632195264539),(181,101167352111273),(183,11544125578),(192,12618550336945597931607),(193,8523422704278848528588),(195,130303940485286),(199,1121528813870096557),(203,3288653839),(208,1080934835243532330),(220,1080896349450657835),(229,16107577518),(230,72846488539933673860284596),(240,11289668611578937106450),(241,96768432914478),(242,968375087236817043),(243,16175112368),(250,126034796609696959604080660),(257,11806492730052850417711),(261,1121526614914212056),(277,1441288232415264816),(278,109411771653779054783848495),(283,2028466290842674116885172300431366),(287,1117025214175502509),(288,1441222253261217809),(295,131955959603329),(304,247606446115881701997610811420),(308,1508755908451713050),(316,136904701575337),(317,14794739153262386675778),(322,8590426160),(332,12027664488512367419398),(333,1026940025743351886),(334,16644055146),(335,132505044328583),(338,8590426168),(339,9187473962986691526857),(340,972895731307700371),(341,136351656706108),(343,4706088545754927845858890942316695),(348,532377693099126095157727977610),(349,9150634525731381903510),(351,1085495068847669424),(353,14564319433),(358,136903627784342),(359,13761568335255637671942),(361,3440768),(366,1657386792393703503),(371,8486529213932137095270),(375,125359158403281),(376,8120623152),(379,1504246261309063238),(380,1504246261309063182),(381,1504246261309030414),(382,1504245711217672206),(385,14362787926),(392,75264524642109967430238414),(397,1116991675178483841),(401,4722884447410435317786),(403,2028466291749516060052333485178886),(408,792726998207307791),(410,12470404365078758055954),(413,1540279456911474758),(417,1117024664621359281),(418,614089594632292552754079318145),(419,12322906976431257542726),(421,1558296054712582170),(423,103367400792108542938767439),(425,9187577545776107536564),(428,1558296054712647706),(431,1558296054712647754),(432,1117005965338992655),(434,8486321992267675230262),(436,9187577558973266985127),(437,1540279456911376406),(438,1540279456911474710),(439,1540278906820018198),(440,1558295504352788506),(441,576491542320398358),(452,16644055098),(457,136903627759817),(462,3539072),(463,3408000),(464,3506304),(465,3473536),(471,100953791849970842697588750),(472,576493191252230170),(473,1657386792259280913),(480,227),(481,64685206127272410331078795),(487,132506386596049),(496,1932092624492609558),(498,16107184186),(501,136904768413877),(509,4722884455657577693222),(510,576524531696156754),(511,13577348635934797389872),(512,11142189231282564972561),(513,4103511361042210280158765329497078970909524002),(514,13282196226605859799080),(522,26599578134329822517215302),(523,1080992019110232232),(524,1117020816129196200),(525,1117024664621220008),(531,1121528814205984944),(536,4722848418062922276878),(537,1639371844329504812),(540,9187564032779745624237),(541,1099010814994915499),(543,38689869442725882091987023),(556,8486497687085747134664),(558,544999334170386520),(567,1675405039931916340),(570,136355885252788),(573,911162559004888571988586995760),(576,24181431311148993462222862),(588,111230326070596805665177648),(590,4722884429816101527578),(594,576493741612089370),(595,96768433111086),(599,14351864145614343323654),(600,8486466158039661658246),(601,14315123789751604543522),(602,284757342233196325944519417870),(603,4722884455657577725994),(604,15089887040847405711394),(605,3449143),(606,136903694672053),(607,26599578134316626766872598),(608,3547451),(609,1085492869287575764),(610,1121526065158389941),(611,3547409),(612,576487143736950822),(614,12765628834750780792858),(615,3547421),(616,14499591230488700059682),(617,14794739135668052885538),(618,14499591248083033849922),(619,75264229273503114548084790),(620,824241204979908742),(621,10884029392041627942946),(623,4722830383871055749134),(624,3187015),(625,576493741612023834),(627,66528037232687),(628,7583793199),(629,3547439),(630,118209782169742),(631,3219763),(632,4722911480553876947000),(633,136128400889713847613745612530154444308486),(634,4722875446807444709393),(635,163354646046384696539016463816118745096239),(636,103371643597287042329468950),(639,3547447),(640,1441222257623359536),(641,576527279736946744),(642,188030850195478),(644,10334953487),(645,70372502659089),(646,1035926881885814886),(648,103371644007116257754800150),(649,31435871735624144177905702),(650,91277847448039477437923375),(651,3547457),(652,14647165200672710262850),(653,2028448957264014187361744988487686),(654,14942313105852063088706),(655,80273610948722),(656,1080944184179867760),(657,1116972981198831736),(658,15052993570294320398402),(659,80273610948714),(660,487301631484064890391735115939970007236679),(661,3023183),(664,69521204589671502350762184),(665,3514703),(668,26599578134316626766872601),(671,3449175),(673,3514711),(675,3416411),(678,3514715),(680,114363102478407),(681,131955691233486),(682,1441222257623244817),(683,8597218666330316988586),(685,2941263),(686,3481959),(689,1117024664621359272),(690,100949254004974105169363023),(691,14429577351),(693,131957033476281),(694,3416427),(696,134702591033512),(702,2842959),(704,1441222257086529583),(705,136904768725208),(706,136905372786893),(707,3416435),(708,3449203),(715,1441222253462618141),(717,3449209),(718,1035943925054292115),(719,1040432123062132782),(720,284757342233196325944452268046),(721,74962293182703809685225672),(722,11806956639301940420668),(723,13355929156955920621615),(724,1121515066753458342),(725,8855486620552029077654),(726,100617193644201),(727,114363101438023),(728,284757342233196325944452268058),(731,13577380161132188794897),(732,130872972157224901929197582),(737,132505111339181),(747,80273610948632),(748,16175112400),(753,16644489273),(762,1121528813870317781),(765,1121528813870252205),(774,1044962122311327951),(775,810743601982406702),(777,16107184242),(779,80273610948666),(782,927840490828922958),(783,69521167655635012883234963),(784,1121528813870244013),(786,98967590600794),(787,7822338331537795268742),(789,12765664862997775466522),(791,114363102494918),(793,1508732266602610702),(794,175933739761724),(796,2332742055024220923773504356761679),(797,819733752497750062),(798,1080925489327628363),(799,136351656124432),(800,1441222253462593561),(802,1085463729074946190),(803,932356186829086859),(804,8486322025257252274310),(805,104580938338273995744993306),(806,1044962121707339982),(807,8412526041763293757582),(813,1121528812863676623),(824,113254932635675),(834,117655865213017),(840,1540348726412509251),(854,1080980472493310081),(855,126450682781723),(867,9187564033879257505968),(869,1080981566971076691),(886,196819561537603),(887,196819561537571),(888,616566985941897781339550613689),(889,69521130766659259036942470),(890,136347495833649),(892,15435874365),(893,9187528014429429596364),(902,27203930336646697224339496),(904,8486326530506415587462),(905,100615380738099),(906,74962256293719262832951494),(907,972895730972352647),(908,8523422700980246069387),(909,8412692695292820635790),(910,1121528813870317752),(913,100059182407727),(914,11142297321521979711530),(915,136351119769643),(917,131948912025659),(918,114363101986887),(919,101167352135703),(920,113811266068646),(922,11142315338119512449038),(923,1396182408629731366),(924,132506722082992),(926,2629947),(927,1044962122311065775),(929,3481935),(930,1040449725382910154),(931,4722848418613416312911),(932,15302631624),(933,78621121822766),(934,34760011924705551143452694),(935,3481903),(937,125358554357967),(938,1117024664621293736),(939,69521167655635563243274390),(940,7505387856700126030729720984199195),(941,576949579437753854169768378502),(942,1103483076057931942),(944,1040432131183337622),(945,113811266068650),(947,113811198787734),(948,8597218685024632193230),(950,136905372663992),(951,136353804197974),(952,132505111470256),(953,2941271),(956,1044962120432017583),(957,1040432130981970062),(958,96218408665226),(959,1035891143059628115),(960,126450683011155),(961,933949),(963,9150670557827942449320),(965,3481969),(967,113812742463626),(968,113812742193290),(969,1035927975893524519),(971,113812742193233),(973,13208332681419566997542),(975,7933036814229268979851),(976,2170465435547780508135207559380998),(978,132505110683697),(979,136346555850807),(981,936862532081139847),(983,111829881506892948957519927),(984,16643465271),(985,1026919682966642856),(987,1085492868750647503),(990,13651108582383788974135),(992,3481963),(993,108203104088588605979025455),(996,11585073225236054728730),(997,136347495292971),(998,100059182391339),(999,1121528813870399654),(1001,1085497268072218825),(1002,12618090910408166268950),(1003,132505916866767),(1004,16107552817),(1005,14430118089),(1006,16106528815),(1009,824243403734728790),(1010,8486470663288824971398),(1012,3449191),(1013,1040449725315760270),(1014,114363102093451),(1017,131953543487656),(1018,74962293209726508034818248),(1019,125358889951436),(1020,136904500256972),(1021,100616455241779),(1022,16644513965),(1024,136903694032953),(1026,9187559531376926834827),(1027,113813011087535),(1028,132505044336838),(1032,132506453704913),(1036,131955691249870),(1037,13825064987),(1039,2089335797133173826439968242941962),(1041,8892393607397393498168),(1042,119310837670039),(1043,136905573990569),(1046,33853944681719847509622818),(1047,1121528813870252208),(1048,113650834045464184061886489),(1049,8412692696942356586638),(1051,1035925232752582790),(1053,113809789468811),(1054,9187577559523492823249),(1057,8486475169637500305608),(1058,114363102478471),(1060,136903963369680),(1061,8486331036855090659496),(1062,11843327642267988451354),(1063,13208413754460270772294),(1064,116010826260627),(1067,1121523315976364201),(1068,8560329705974331457736),(1069,1121530463808970968),(1070,12618090910408166268998),(1073,2312442300053332916468614301057042),(1074,1040450275608510671),(1075,1121528814205984976),(1076,1044962122311000233),(1077,1441214006856900633),(1079,284758853980834210783664201807),(1080,118761685827767),(1081,932341339932147846),(1082,114363102445743),(1083,824254949143756935),(1084,13208386729564038815782),(1085,69521130771167260804972683),(1088,153825742750172195952898288667683769876514),(1089,131948911910955),(1092,1103483076057677966),(1093,118761685942470),(1095,4722875446807511892016),(1097,15571148998),(1098,132506990485703),(1099,132506990485680),(1100,112443752355270242096283730),(1101,118761685434439),(1102,13318999609771288756258),(1103,127008761258150),(1104,226507985715248),(1105,101167351947411),(1106,1121531012692148424),(1107,31133086873891927057096778),(1108,127008090284233),(1109,1666466566462398514),(1110,13761721467540317995042),(1111,15089945614031377539106),(1112,136904768422005),(1114,8560329705972183711912),(1115,100616455241874),(1116,8486470661086043586694),(1117,11585037196439035723823),(1118,1121521666105204940),(1119,1121523315976560841),(1120,8560329705974532849870),(1123,136903627743435),(1124,16616688715104353167133541411229655046),(1125,14765719633),(1126,118761685901513),(1127,114363102224523),(1128,972895731106373779),(1129,13355924648406880313355),(1130,14564352146),(1132,9150666051479267893455),(1133,614091105974070521880817033383),(1134,69521130766646064897409158),(1135,9150666051479267508390),(1136,1072111691360620170398830813226),(1138,1040428282691272873),(1140,2028374673607142817089751238328326),(1141,828762946549137542),(1143,914327493124669579),(1145,96218408771726),(1146,1040432681274695830),(1147,788210208669253766),(1148,131945288048687),(1150,1040455773166624934),(1151,69823804979453883109982342),(1152,8486326528305781686406),(1153,6789226069126523469958),(1155,8855473044873370263623),(1156,111829918476942290041921591),(1157,1878064824006098994),(1159,11437499272096421175334),(1160,125908511481958),(1161,1117019159076413545),(1168,127008760782983),(1170,100615649910926),(1171,828762948562706598),(1172,1085494518152093871),(1175,13355924648408021327914),(1176,1117027412192166038),(1177,13651113095330339184727),(1178,136904768684245),(1179,124806650757288),(1180,14832722058),(1181,1026919682631073959),(1182,113257348997201),(1183,13872496542763753201720),(1186,284758551638698843234070356047),(1188,1040432681274720431),(1189,1040449723772100783),(1190,11437499272096421175318),(1193,98967590600810),(1195,75264524642109965081100456),(1196,132506722214096),(1198,792729753228730503),(1200,111829881547431942942285874),(1201,16711983320),(1202,14496276561),(1203,91282385702865980080119822),(1204,16644964481),(1205,1010195646232350740450671951938),(1206,10847144907794660253719),(1208,7342512083313423121744144143638577),(1209,1914089222441812010),(1210,132506990518448),(1212,1040450275608486038),(1213,69823878775441777262977166),(1216,8486434619096563007630),(1217,10067492891),(1219,112443752355270242096021554),(1220,8892371093253386789040),(1221,100949475365900790123339790),(1222,15975398314778928013338),(1223,891425031574052344718489354278),(1224,74962256293718160435437736),(1225,96768768704678),(1226,134156258082877),(1227,75264487744095128357609640),(1228,1639371844329496620),(1229,1080930438539321431),(1230,123324084731801904668377138),(1232,487304290122605574901487157182466651111458),(1233,103916131229862),(1234,1049435481946030249),(1235,1085468127255666827),(1236,1360149213027319846),(1237,116010759012502),(1240,1360119526213222414),(1241,9150670554527931424966),(1242,74962293182703809349656776),(1243,16175112366),(1244,109412029908202684592807978),(1251,125358822785224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395449,get4 s2395449 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395449 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ac2f981db0a71 0xfbc46d84ab0bc6 0x5419784150516 0x32c1c482d10fee) (w 0x4dc09a82e7080e 0xfc414d80ed0782 0xc2c1c081e708a6 0xa4417340ed863e)) (q (w 0xcbc16888c1082a 0x5406581350782 0xc6c08887f7026e 0xc2c1c080310156) (w 0xcbc4534351863e 0x254c312850d05a2 0x541e7861d0622 0x1e41c88395098a))) (q (q (w 0x113c0e281c706a2 0xc2c1c0803101da 0xf4c3fc40ed876a 0x19320e3c31f01da) (w 0xf4c3fb844b0062 0x1dba1a8c31f01da 0xd44173813510de 0x4dc0e387f70196)) (q (w 0x3b41e9842b0536 0xbe2076c31f0702 0x17441b081b50c66 0xfbc08a81c78956) (w 0x1054145829105ce 0x32c168876f065e 0xe5414d81370782 0xe0401882870716)))) (q (q (q (w 0x3b400b831f0616 0x3b44db8811026a 0x17cc059866a81db 0x59c1c443518956) (w 0x14f42a3837106c3 0xcbc09b829b05a2 0x32c1c5876f026a 0xe5e1ca8283050e)) (q (w 0x1f040cc87a50459 0xdc42a7854b09d6 0x5c1c4816702ca 0xa2c1f781150262) (w 0x1f5442e82e706a2 0xf041978397069e 0x4dc06582d1026a 0xe2c1ca829b0ede))) (q (q (w 0x3b41c082870506 0x3b40c98344826f 0x128c100875c8333 0x99a100c1311346) (w 0x19ac12c87c90e7a 0xe242f184ab0c16 0x8040768455035e 0x66400b81c50636)) (q (w 0x3b422a845102aa 0x1fdc16388c08333 0x59c0cc42018512 0xc410083ad086a) (w 0xe2407685d9026e 0x26c3b741998196 0x168c13e838f05ce 0xa741e080cb0332))))) (q (q (q (q (w 0x4dc07683810bb2 0x4de01880ab026a 0x444085810f0635 0x446255866a8217) (w 0x99a0ccc7f9026d 0x8062f58663044e 0x14fc100872f0a21 0xdc42a785490a2e)) (q (w 0x1e0416881f90d5e 0x143435d86d90cf2 0x80612980310d3a 0x13044d187c90cc9) (w 0x144c2a280dd022a 0xcbc1a7867b0c0a 0x8b614882530136 0x89c054821b0cb9))) (q (q (w 0x145c2a1826706d6 0xefc1ee85610abe 0xa4411686bd0bca 0x1442116c1f904a6) (w 0x45405483df0ee6 0x7e60fc89a30436 0x2cc11381db097d 0xcbc1df81f90cb2)) (q (w 0x1a5c34f85e10cde 0x18920fcc031045a 0x7e430e89530136 0x122425185c30402) (w 0x6bc1f88155090a 0xeb421a845508a2 0x541e081990622 0x4d409b83910bb2)))) (q (q (q (w 0x26e07683810062 0x682076c4ab0dbd 0x26c16883e502ca 0x23d4244873e826f) (w 0x66625686db0cce 0x1f541a780a90166 0xcbc1af85490a7e 0x1941c086130782)) (q (w 0x26c4b480630722 0x4de1688137002e 0x29c0d0c0dd07c9 0x12b436d41f98136) (w 0x151c0fc83708403 0xcbc1c0836d0a7a 0xe4403282d10c26 0x260a0fcc09b12d2))) (q (q (w 0x6642d085b100c2 0xf040fc80a90166 0xe4403283810c26 0xb4404d896900c6) (w 0x29c27983708333 0x66c18684e50a8e 0x1ab43ee82df0902 0x26c4b48395049e)) (q (w 0x1b342e6888300ce 0x2c425686310d1e 0x4dc1688063015a 0x1941978199002e) (w 0x4de04d89690722 0x66400b816507c9 0x10042e641f98136 0x13ac0fc84ad0fba)))))) (q (q (q (q (q (w 0xcbc09b836d0a8a 0x25a41c880650702 0x184c0cc80170136 0x4de04d80fb0136) (w 0x66601884ad0d41 0x66409b84ad0dc1 0x1254245409b8136 0xbdc2be835e826f)) (q (w 0x18f20fcc291065e 0x199a116c0fb095a 0xdc4098854f131a 0xf0412c832f07de) (w 0x93e25683e50c26 0xdc402d8057064d 0x14b4263854700fe 0x1f6403382f90a6a))) (q (q (w 0x18c4116824f002e 0x3ec1de830b0d9a 0x80414682930516 0x29c25685cd0522) (w 0x3ec05381a10136 0x16e1a386e080af 0x146a03fc0fd01f5 0xdc41af80db0752)) (q (w 0x2c41c28383046e 0x1fc1b7833b015a 0x14b429785470a7e 0x18c402b80a700b6) (w 0xc2c25686cd0d1e 0x18c07d809b077a 0xf9406e864a80af 0x16c053852d0a8e)))) (q (q (q (w 0x3ec04d83bd0616 0x1ac41bd8325095a 0x1fe04d84ad00ae 0x89c309894d07c9) (w 0x30429a866709fe 0xc2c03f80a900b6 0x18c07d809b077a 0x1fe25680570d62)) (q (w 0x154c03f828b1115 0x12b401880570d62 0x224a02bc09b077a 0xa2c1488201081a) (w 0x12b4367874912d2 0x8da03fc06500ae 0xe0c04480b18162 0x18c231835f06de))) (q (q (w 0x184c23386cb10ba 0x1b34318809b0916 0x1b3c3a482b1074a 0x19402b80fb095a) (w 0x35c058408992d2 0x7e41ac836f0706 0x1b3431886cb10ba 0x1b3c3a482b1074a)) (q (w 0x15c05380fb095a 0x804031861300ca 0x161c29f8089081a 0x16c296852f0a8e) (w 0x3ec3a4896900fe 0x16e25686cf00ae 0x12b41f886390dc1 0x184c02b80fb074a))))) (q (q (q (q (w 0x184c36585830402 0x15c04d896900ca 0xbf4033801680ff 0x152c33387430e7e) (w 0xb443a6835f0166 0x1fc20686e10782 0xe944b486130d96 0x18c2e6806501f6)) (q (w 0x12b436780570e92 0x55c011803680c7 0x103424882c907da 0x18c14582910402) (w 0x25a404d805b0616 0x12b436780570e92 0x1d241d582a700ca 0x25a425686cf00ae))) (q (q (w 0x127c0e640238136 0x15e3b4848a806f 0x125c261405b90b6 0xc44b1805b08e2) (w 0x259426640638136 0x13f43a1854d068e 0xa742f1894d09f6 0x30403181110712)) (q (w 0xde41bd828b0152 0xc94011809b002a 0x121c01b4065865e 0x258c3b688110986) (w 0xd4c23884730136 0x5201bc09b0eda 0xcbc032836100c6 0x8c09a83250046)))) (q (q (q (w 0xf742ad807c80c7 0x18940c283bf0662 0x113c35386bd0522 0x1aec0ff84a307e2) (w 0x20f4245882700b6 0x11c42fa83550616 0x1db44b184c3077a 0x1d24208858280cb)) (q (w 0x258c2e2806500ff 0x32c03c809b0062 0x18e011832500c6 0x271a032c5310671) (w 0x2261e984110896 0xf4c044820b0985 0x22449a809b0046 0x130a044c09b0046))) (q (q (w 0x125c49a848b07aa 0x26c245809b0046 0x219c1ea8810814f 0x3ee243876c81af) (w 0xa4052833d06a9 0x1f419885c48053 0xf742af85330aca 0xeba052c3bf0522)) (q (w 0x37419882d104d2 0x180c2e486790d76 0x2c41b740a5814a 0xe142a3853f06e2) (w 0x1f425a852d0a5e 0x19ec06e82910662 0x1af436c85cb0bda 0x294364862d0c0a))))))) (q (q (q (q (q (q (w 0xa404182a9002a 0x7f401b82630876 0x128c185844f067e 0x123c3a483bd0986) (w 0x10441e883f10062 0x22405380fb080e 0x26c011806300f2 0xfc431c876e806f)) (q (w 0x225422880ed1116 0x126c3a483b90fa6 0x42c03183a50756 0xdc065829d0136) (w 0x84203ec023026a 0x20e08885e306a2 0x20c49481c7002d 0xa4407683ef022a))) (q (q (w 0x13fc1e080310ede 0xc2c1a3828b0a9e 0x152c3a1807d077a 0xe240b382d106e2) (w 0x18c04d80230196 0x2532041c037053a 0x2a406081110bc6 0xd1c145808306fa)) (q (w 0x1d0c03e83bd0616 0xdc42a7854b09fe 0x32c09a816705a2 0x18c01b8389053a) (w 0x1db2011c0230136 0x17d406b403783fa 0xdc06c406390b6 0x5a01bc473077a)))) (q (q (q (w 0x1a6432c855709ee 0x3c203ec69d0d06 0x2c03b8711012a 0x22b203bc0b7001e) (w 0x93444c81bf03ae 0x145c260858704ce 0x4541ef85610ab2 0x541978077034e)) (q (w 0x19c403e80290552 0x19bc0b8843b0442 0x113c34b861d0eda 0x1a6449a83f10826) (w 0xdc25684ab0c36 0x94c2e0833f0642 0x1a7c1df83bd01b2 0x130c2fa869d08e2))) (q (q (w 0x2ac03c809b0d36 0x1fc01181990062 0xc4055869b0136 0x18a011c0230332) (w 0x11cc13c861d086e 0x22fc313402990b6 0x4c008800d086a 0x1edc2fd8867126e)) (q (w 0x9e41ea84730052 0x2282014c85b0bea 0x4dc2284031808a 0xf742d78422806f) (w 0xb4c1cf87e90ada 0x254c28680a3077e 0xfc4011842b086e 0x9ba03bc0370826))))) (q (q (q (q (w 0x47426b88eb0442 0xb4c28787e907be 0xfc4011860f008a 0xefc00680110026) (w 0xa2c43a40798146 0x8c16987e907ba 0x1e405183bf07e2 0x44009800d0a4e)) (q (w 0x3621e85d90826 0x1432008c2210061 0x6bc01b8413001a 0x123a006c07708aa) (w 0x13b41448471047a 0x1fb4182887b05b2 0x104c006810500d6 0x1e62ec80370822))) (q (q (w 0x2442ce88d10de1 0x8f203ec455106e 0x25c078407f8826 0x20e445837b05fe) (w 0x259c33c84df0ca9 0x20405c80828113 0x125c14482f3060e 0x176403f848f08e2)) (q (w 0x22403084110316 0x1f400b83a30e9e 0x170c01b81c500f2 0x1dc22a81af001a) (w 0x11643eb400d8046 0x3438b80370822 0x1de3f6883a801b 0x1bc203cc0230061)))) (q (q (q (w 0x11cc24781fd0cb6 0xdba006c037001a 0xa40064037865e 0x1f60118044801b) (w 0x9aa03fc0230549 0xc7400640838046 0x1a54060837a801b 0x4b204dc325065e)) (q (w 0x8842fc866f008a 0x26c1fe40a5891e 0x1a8c34f8697077e 0x1a7401180a508ce) (w 0x1a5204dc029001a 0x1ebc233832500b6 0xb4c2c4846108ca 0x1a5c35181db077e))) (q (q (w 0x196434e866f0d3e 0x8c014800d0136 0x1124022857e8053 0x26e11a85e080b7) (w 0xe8c018878b08f5 0x29e011839e814b 0x2c623280ab8b0e 0xdca05cc0230741)) (q (w 0x13fc1ce40cb8046 0x3b601183fc81af 0xc207dc5430171 0x242c1cf40fd836e) (w 0x42e0118284820b 0x1242088c7430745 0xe8a096c48b0ae2 0x9c0d341358f82)))))) (q (q (q (q (q (w 0x12b407e40278352 0x4de1f883b281fb 0x1d241d58409057d 0x59e103898e82af) (w 0xe7206bc0d70419 0xb441b841998046 0x71e17583008343 0x6740cf81b911f1)) (q (w 0x143c2cc88308373 0x37412c84e2839b 0x8c0e1828483f3 0x7fe12c810a83fb) (w 0xb4a100c3e10741 0x6bc01842078046 0x4d609a84288417 0x23ba116c2290d01))) (q (q (w 0x1e7c30687eb089e 0x4d211bc0690182 0x98e0b2824f8046 0x1e1a050c0230141) (w 0xec2133c107086e 0x8c264426983b6 0x1a744b08694850f 0xa4e34b86a30d3e)) (q (w 0x1af201bc291006d 0xcbc360805980b2 0x13e434b429b88c6 0x2361ca808c853b) (w 0x1df2153c30f05f5 0x4c407580091242 0xafe3fc84908563 0xca024c0090091)))) (q (q (q (w 0x4a44c942c986ea 0xba418340cf819e 0x22f400641298612 0x12b42c0400d85ea) (w 0xba61ca893485cf 0x1fd2175c4ab0aa9 0x1d446e42f38bb2 0xbfe256888e85ef)) (q (w 0x1692000c4a90001 0xb41644301895a 0xc4625484f08593 0x187a18dc239132d) (w 0xe9c28e43278176 0x19c2e643398752 0xd3e088898a868b 0x4142c3829b0f01))) (q (q (w 0x177411a86808537 0x21a40aa88e486a3 0x8b6116865486a7 0xd5633382290dd1) (w 0x17ac2ed811d01ad 0xcee148833a81af 0x9a21acc31d119d 0x241c35042698046)) (q (w 0x198c05985ea86c3 0xa121b8c33b06da 0x30410d43738fb2 0x95c470437b8442) (w 0x1f520aec1b102ba 0x3241b7438381f6 0x105a1c2c32f10ba 0x73a1c4c2c5089e))))) (q (q (q (q (w 0x19f21cbc40702aa 0x11241d3c60703fe 0xfc401183a30f16 0x252c15843af825a) (w 0xec60838389090e 0xebc1d880110921 0x41c0d780230396 0xa0c23a830b0782)) (q (w 0xef418a810d0946 0x1d5218ac189031a 0x43c08382c5114a 0x145c011822a858b) (w 0x6bc1d7c023073a 0xc5416282e90763 0x6240c683bd0946 0x199428086e4876b))) (q (q (w 0x11d411e82be8773 0x43c083810d076a 0x128c1de8315058a 0xafa11ec189031a) (w 0x43c08684750022 0x220437240118046 0xfdc1fa86370d26 0x112422383c907e6)) (q (w 0x12e4216896a876b 0x1a2c31486d90dbe 0x111c1da83c90292 0xa140f783a70892) (w 0xba41d1878b00f2 0x72c39f8011067e 0xc54162823d0046 0xf042518171035e)))) (q (q (q (w 0x6240c683bd0616 0x90c09c822a8023 0x41c086839d0a2e 0x30449841cb8046) (w 0xba40e58859116a 0x113c0e28321063a 0x4340d780110986 0xf04251810f020e)) (q (w 0x460c4818d077a 0xeb41d5810f0df5 0x18bc40d41898022 0xeb41d280230646) (w 0x2742e4418d8022 0x1e2c36d8023035e 0xb444a2835f0a96 0x10441c483f1031a))) (q (q (w 0xe940c487490582 0xcbc0878011020e 0x72e06e867a831b 0x18140e580230645) (w 0x63600883a5031a 0xf74148862f0d2d 0xfc401183a30aba 0x1d241608389075a)) (q (w 0x1aec1df810f020e 0x440c686bd0312 0x72e01183a2831b 0x72c3a1893d0ac9) (w 0x7be36086e705ea 0xeb40f7862f0d45 0x63436e86e30022 0x1d2416084110712)))))))) (q (q (q (q (q (q (q (w 0x43c00881070312 0x62444580148313 0xeac08787490582 0x62600885830022) (w 0xabc3ab418d8ffa 0xb041ce85170456 0x222c3ed88a9119a 0x1d240c68107035e)) (q (w 0xeac0c48023021e 0xbe2008c10d0022 0xefc427410d85a2 0x18043a4418d8522) (w 0x8ae12c85f883df 0x7fa11ec1650d3d 0xe1c0e642af836a 0x9ee16f827a858b))) (q (q (w 0xd52174c2270bc9 0xc56011826b05ce 0x1b6a190c30f0b6d 0x1b9c35f86e112c2) (w 0x63435d43238d62 0xd5636186bd0d4e 0x1d14183804d0201 0x14a41ee404d8e2e)) (q (w 0x2140f5886286bf 0x39c135826d02ee 0x216267851701d2 0x454375829107f5) (w 0x8841bd82170d6a 0x174a073c0b70046 0xb9421140e9846a 0x5041ef417785c2)))) (q (q (q (w 0xefc33c41418292 0xd9433241eb8cf6 0x9ae03a8980842f 0x842170c0230221) (w 0xa5428d42e58bc6 0xccc195892f0082 0x133417e81770566 0xb440868747077e)) (q (w 0x15341d187c10e86 0xc743ee40418742 0xd605e80348657 0x1aa2199c2350621) (w 0xf1c35b86d11266 0x1f740184365879a 0xa6c1cf437b8046 0xe2600588768537))) (q (q (w 0x2c00480e30069 0xd60e181fe8017 0x26ca012c0250f55 0x2403940e38f6e) (w 0xe9e08487f280e7 0x5661f4815911bd 0x18aa1e2c5b90739 0x17741e7c2d101ba)) (q (w 0x1f3a1e8c5e50be2 0x2721f0c93b126e 0x63c2ab43e58a56 0xa4400a4185830a) (w 0x26437582b907f6 0x148c05b82a501ce 0x4c409780690dbe 0x8c0d381a9022a))))) (q (q (q (q (w 0x1a9434082470dca 0x1c9c0ad81af0ec6 0x4542f1820c8133 0x13fc33581af034e) (w 0x7fc30540e7873a 0x63c04c80e6831f 0x924393815b0046 0x1a428f40998d02)) (q (w 0x8c28540e780de 0x9263c18284848f 0x194401185cf036a 0xae618e8304850b) (w 0x26921f6c78309c5 0x8c1f643fd820e 0x70c489844887db 0x102618580cd0b9e))) (q (q (w 0x1d82206c1c30b9d 0x14c3c841f783ee 0x8d42f843098612 0x1bac1c8871c881f) (w 0x8c0188221081e 0xe5a018c1af0d66 0x183446c83910312 0xe5c20d440f8782)) (q (w 0xd0a1cbc0111152 0x1baa1a1c3970722 0x28a1cbc39105e2 0x19a41cb8011074e) (w 0x56c1a983430e7e 0x1b0430480dd07da 0x6bc01883c10cfe 0xd1a018c6b3050a)))) (q (q (q (w 0xb8646580a385c2 0xe8c3a1893d068d 0xb841c886eb0952 0x1a8c14582a10e92) (w 0xf04369860d07ce 0x1b8c37386b30d82 0xd0e1c885628543 0xa2c1bc88191115)) (q (w 0x1b0437186a305c2 0xd0c36988a90e92 0xa84142803107fa 0x14c32342e18d66) (w 0xb84151810100da 0x1acc15083fd0686 0xc414283c10266 0xfb406e86088203))) (q (q (w 0x39c0d4413382b6 0xdf41bc80930266 0xa1435986c10cfe 0xa2c05140e78062) (w 0xef4351830b01ce 0x55c36086e30fae 0x39e08086d30062 0x39c3fb83bb0ee1)) (q (w 0xc435986d30202 0x39e11385f08063 0x13fc10880b30be1 0x8c0188115073a) (w 0x1d407540e781ce 0xa1407381ab00de 0x39e1e0803106ae 0x19a409887310561)))))) (q (q (q (q (q (w 0xc41ab828501ce 0x6bc12440318782 0xa92018c0230062 0x8c2f882270f06) (w 0x11543c1863481cf 0x8c18e80450a1e 0x1f5c3fb803281d7 0xc7424d862f00e6)) (q (w 0x7342f84101886a 0x40407541338702 0x19a414280310da6 0xccc2f840eb81ce) (w 0x1b4c3fc81018dd6 0x55e1c080310dba 0xe0401881010db9 0x40607586e7077a))) (q (q (w 0x212400583c305ed 0xef40ab827d0202 0x1b9c0738669050a 0x160a080c03101d6) (w 0x2c1c9862f0102 0x7e4210834a8103 0xa2c33f884f01ba 0xe842a686e30c5e)) (q (w 0x8c36e82d30fd2 0x1bac3608609074a 0x3ac37381570102 0x4043698749075a) (w 0x20601880e70cd2 0x3740fc80850499 0x1304368867f0f06 0x18240738023073a)))) (q (q (q (w 0x15fc2048080810b 0x1b4c07586e7008a 0x922040c0230062 0x21c2075c40d0046) (w 0xd1c359828b0fee 0x1b9c18f86c10aca 0x1b8c1d0853301d6 0x39c33480230da6)) (q (w 0xc436e80810d46 0xe9404240318616 0xbca040c3bd0d82 0x202042c27d086a) (w 0x12144ca40818062 0x10d422a84510c6a 0x143c01886d30ff2 0x1b9c0408023008a))) (q (q (w 0x4cc37540e781d6 0x20401180450062 0x39a018c0eb0dce 0xc60408031076e) (w 0xa9a040c7fd02dd 0xcb423240e787ca 0x15e4257851903b2 0x3ae219882d0aee)) (q (w 0x6c0be81470882 0x67c26482b7007e 0x15741ce84eb10f2 0xb8c1cf85870746) (w 0x213a01fc3bf026a 0x12a41d1855d0aa2 0xe2c2f485e10ea6 0x26d2080c3910be6))))) (q (q (q (q (w 0x65425341338bd2 0x45415983b5035e 0x213c211815b02f2 0x1f041af813507be) (w 0x11a4165857f0aba 0x40402283a308d6 0x17bc25483f308ba 0x17ac01883bf0266)) (q (w 0xe3c1c083570bce 0x1fdc16f83910be6 0x4062f685e90bc2 0x6bc00b80230789) (w 0x26240a681a30176 0x159c46c88fd0bae 0x18416c83910782 0x1d4c080874512f6))) (q (q (w 0x17a43fb85e10716 0xa2c3a183468177 0x12a418787150746 0x119c2514101887a) (w 0xfc4136847d04a6 0x10d422a8451035e 0x4042d941339022 0x145c2cc81330bde)) (q (w 0xe041e0839d008a 0xe442f9838b0fee 0x1d242f680bb0bca 0x116011838f0bd2) (w 0x12e421781610849 0x1f04427828f0a4a 0x1fa40f8814108d2 0xb4c281845d0746)))) (q (q (q (w 0xfcc01883bf0bba 0x177c2ea85ef0952 0x1fdc16f83810bce 0x17ac05d85ed0bd2) (w 0x2ee1c885f3008a 0x20441c8804501a1 0x2ee2f4838b0176 0x13618e82a30099)) (q (w 0x2562068c111068d 0x20443a4888b0582 0x4062f480bb0986 0xeac3eb827f1085) (w 0x3aa088c0bb0202 0xf4175842302f2 0x1f0414782950752 0x1d1c21885170b12))) (q (q (w 0xe7416983a301a2 0xf616883bf026a 0xa3c19c85931131 0x3443a3803d0b12) (w 0xefc088832505a6 0x174c01185e50bda 0xef42f0830b0b66 0x40419f83ab0fae)) (q (w 0x179c2ef85d50bd6 0xf601880bb087a 0x30408a82e50bb5 0x13fc1be83ef0152) (w 0x3441e0839d0516 0x130c2fa85ed0046 0x17842f488a90e92 0x179405d803d009a))))))) (q (q (q (q (q (q (w 0x22a43a483bd0616 0xf601e80bb0bd2 0x174a026c22100f1 0xf42f785b3006a) (w 0x8c155403d8bba 0x17941c386c28177 0x3461b5836f065e 0x106413f82c101c5)) (q (w 0x96c0eb824c81c7 0x146028864681d7 0x8c37284310d85 0x44637a86e88203) (w 0x80a099c3ad0305 0x8c02d41358046 0x5061a286a080b7 0x120a0a6c02304dd))) (q (q (w 0x8c23f41578046 0x60e011844282f3 0x11220cfc0230889 0x8c21f41a98046) (w 0x7660118640839b 0x2720f8c02307f5 0x8c252409d8046 0x92601184b68407)) (q (w 0x1272120c0230481 0x8c27a424d8046 0x9b6011840284b7 0x45a137c0230b71) (w 0x8c04441178046 0x9fe01185968113 0x802052c0230149 0x8c08242018046)))) (q (q (q (w 0xa16011834e820b 0x7e2147c02306e5 0x8c06b41f98046 0xa56011832081af) (w 0xee20b1c02302c5 0x8c10542a18046 0x10601180408417 0x39a14dc0230535)) (q (w 0x8c01f40e78046 0xfe395867c8047 0x1afc35e81651351 0x96403f42a58ce6) (w 0xac60d7810a8557 0x1fac43980530ec5 0x8dc20742c180ea 0xf5c48887190582))) (q (q (w 0x25ca11bc00f0012 0x662160c1cb077e 0x11341f442d389d6 0x8a44874187830e) (w 0x1b0c32e84ff05c3 0xdf400a42e38332 0x18140f8860285cb 0x19ec0f8867885e7)) (q (w 0x22ec0f98104863f 0x4160cc84c103ae 0x19740ed82290195 0x32e33980310d86) (w 0xe041ad83790029 0xc94386823302ae 0x74402c846508d2 0xefc048821903d2))))) (q (q (q (q (w 0x13414586bd0062 0x21e40d482b3022a 0xfcc217842d109e 0x264435d8499077e) (w 0x1af41e081af0b5a 0x72c2ae878b0d7e 0x81c2cd80a70b0e 0x69a026c0310d86)) (q (w 0x20610a804b0102 0x21e408a804b1205 0x20407f86bb07e6 0x1afc35e804d0056) (w 0xc436181cb0aba 0x207a015c0a90196 0x1aec01d83bf011e 0x4240e888df02c6))) (q (q (w 0x2384048821904aa 0x1adc34383c102ba 0xa9408a80a70b0e 0x2a406581b70336) (w 0xac00b81650d7e 0xc40cc84eb0d7a 0x11a4386403b8ce6 0x24fc216884f0566)) (q (w 0x9541df80010232 0x4d435d849904ae 0x45401d822102b2 0xac00b82a5036e) (w 0x145c35f86bd0782 0x15743c5819909d6 0x1b0c103859b0396 0x32a000c6730062)))) (q (q (q (w 0xd6c1b184650ff6 0xe04145837d002a 0x1aec1df8311109e 0x1afc35e83c102b2) (w 0x29c2c381cb0aba 0x88400080310d86 0xee1f988788057 0xa9400b89910d76)) (q (w 0x4540a7890f0cba 0x1af41e082210056 0x66427f84eb0d7e 0xc436181cb0aba) (w 0xa9400b402b8ce6 0x1972026c1150262 0xec35d804d05c2 0x13ac35f86bd022a))) (q (q (w 0x72c2ae819909fe 0x20633980310d86 0x4040821d05c5 0x23e33980310056) (w 0xe041ae828b05c9 0xefc188884f08ca 0x232408b40ff8062 0x22ec0438257036e)) (q (w 0x5e400b846b02c6 0x4f41f8815507fa 0x3fc35d88df07d2 0x76c047801d0412) (w 0x20410e865d0196 0x161c2cd80010056 0x29c10384c10aba 0xf0436181990396)))))) (q (q (q (q (q (w 0x1adc31186870062 0x633986bf0d7a 0x1342015c0d50a11 0x56c26e824b04aa) (w 0x264c0d3812502e2 0x1adc31181af027e 0xc40cc84c103b6 0x19cc00b811507ae)) (q (w 0x1d2c07385c48103 0x2a406a802b01e2 0x11ba015c6bf0516 0xd040f9808b059e) (w 0x10740b4846108ca 0x67c0158269049a 0xfbc1f880fd0102 0x83c08a801d07d2))) (q (q (w 0x188c34383c1121e 0x423b86bf0d7a 0x1e2c0cc84ff03b6 0xc405385870396) (w 0xff200ec2e90ce6 0x105c00b802b82aa 0x123c1f882c70f86 0x157400086bd091a)) (q (w 0x1aec02c84670396 0x29c2c381db003a 0x52040c0310ce6 0xfc42d583dd06ce) (w 0xdfc00a40878152 0x2a4192828b06ce 0x22f413d8536811f 0x1792065c015066a)))) (q (q (q (w 0xf741fa80cb0166 0x52c043848b011e 0x83c3c9808b002e 0xd040408221121e) (w 0xefc02c846508ce 0x15742c3801d0d76 0x6640e580a709fe 0x1ae4018820503b6)) (q (w 0x1afc35e86b70d0e 0x267200ec0010ce6 0x17940a681d9115e 0x164233848d0442) (w 0x11dc33986b70c46 0x16635e8031077e 0x1f040a6897100fd 0xca428e40818396))) (q (q (w 0xafc1c882df002a 0x5ac31281710206 0x45407682a5002e 0x1244246809108ce) (w 0x1640eb80810442 0xfc41fb83f507d6 0x1adc31186870d72 0x7432e80010d7e)) (q (w 0x1f428786bd077e 0x29c2c3819909d6 0xc6a02cc6730062 0x4fc47440818212) (w 0x5c40ec814d01fa 0x88411d86250bca 0x45401080810122 0x157402c887907ba))))) (q (q (q (q (w 0x1f41df81cb0a1e 0x1adc311803107ae 0x433986bf0d7a 0x17f2010c01d0cba) (w 0x884339807f04b2 0x1974169804c80b3 0x21e01086bb003a 0xe041ba82010029)) (q (w 0x24414580a90b52 0x16404383ef043a 0x7432e80210d76 0x128a000c3c10002) (w 0x3ec42e401d85de 0xe041e083ef0516 0x8600080150062 0xae163802b082d))) (q (q (w 0x16619781eb01d9 0x3b414d81db042d 0x119c23980590122 0xdc202cc031065e) (w 0xe0405c8543065e 0x16c0308796810f 0x21c14981b70112 0x162410b81db0646)) (q (w 0xa2c0cc84eb040e 0x405c854310ba 0x21e00a83810062 0x10bc044c2d7103d) (w 0x75c43c85a70492 0x199c33187cd03be 0x21c3d784650cca 0x72c3e087e9065e)))) (q (q (q (w 0x405c85430d22 0x81c2c483650702 0x1952043c031002a 0x23e33d86790f86) (w 0x24410387e9010e 0xac20b80170212 0x16424683f1058e 0xc400a80010042)) (q (w 0x76c05980d68043 0x2e42a1836d0442 0xae00b83810062 0x92421781df0111) (w 0x41443c85a712c2 0x199c33182170f9a 0xcbc047802b0cca 0x1a440e587c10fd2))) (q (q (w 0xe0400080b90a86 0x54103858906ca 0x8a02cc0170062 0x85c3e685a707b2) (w 0xac33286110cc6 0x5c01881cb0f82 0x1e8401182c08057 0x4741fb80b503a6)) (q (w 0x19f433c865512c2 0x164015867b0c2a 0x16241b28691002e 0xdb442e801f040e) (w 0x419780b90a86 0x8e00a83810062 0x19bc3b380510f1d 0x21741458679039a))))))))) (q (q (q (q (q (q (q (q (w 0xae197836d0152 0x2cc48783db0bd5 0x162425d82210f5e 0x150c1b6885d040e) (w 0xe04018832f0172 0xc241354051802a 0x73432c81930c76 0x150c42e828b0cc6)) (q (w 0xac02880310172 0x405c85430046 0x8e01880150702 0xae2e481c30299) (w 0xefc0e687670d3d 0x119445b80950056 0xdb4054821f03a2 0x5a015c031065e))) (q (q (w 0x744191802b01fa 0xdb40548023043e 0x6642a185890a2e 0xcbc1c080b9040e) (w 0xfa41108001002a 0xc41e080210ad6 0x8e2c889868043 0x58a010c3910041)) (q (w 0xe4405d402b83b6 0x14632a85f704b2 0x8c4063804701c9 0x96406e827f03b2) (w 0x195c308865f0caa 0x7c03e84cb0a1e 0x176c05685f710ba 0x197405c85430faa)))) (q (q (q (w 0x16ec02883030702 0x11e04c824a803f 0x255a028c1ef0945 0x1660838427038a) (w 0x21e2fc82ab0cdd 0x174a044c2050761 0x384108409987a2 0x21c04c80b301a2)) (q (w 0x2241338455063a 0x29c27f853f0a8e 0x10dc1818199040e 0x8142f180310782) (w 0x1e40cb810c8133 0x13fc4a682110ce6 0x2b60e587430332 0xa2c17d8197075d))) (q (q (w 0x72c3a1811507de 0x28c1dd889a816b 0x2a405a890f0ce6 0x8142f183c1015a) (w 0x2b6185819909fe 0x1154056831d010d 0xc421b808904ce 0x22604c82050bc6)) (q (w 0x37413f82591099 0x26635e86050cf6 0xc410285e30112 0x1b60b6806c8113) (w 0x19ec06e82590499 0x2b601886bd0c0a 0x17f205ac43712e9 0x92c1df8259125e))))) (q (q (q (q (w 0x9a426087c10d5e 0x2ee0ed81990396 0x2ec01484850039 0x41c013818502b6) (w 0xf040448059021e 0x115405682050062 0x1f0a00ec43708a6 0xac10386af0fd2)) (q (w 0x114c1f8801d002e 0xc41e0808900b2 0x760568205086e 0x594357811d050d) (w 0x6bc0e280170056 0xf040448059003a 0x2b410284370062 0x15a40b38986803b))) (q (q (w 0x89426984b90b22 0x1fe406c40278446 0x2d414484710756 0x1fc44b845504a6) (w 0x1fa42c480270416 0x185433c81eb040e 0x11dc02c801d0cea 0x10f401883c10112)) (q (w 0x10dc0b8810f040a 0x1660d989a0803b 0x22630580dd0d85 0x2b6107896d0419) (w 0x4b205ac2570225 0x8a404140bb84f2 0x94c12c8050818f 0x1461e983d50502)))) (q (q (q (w 0x32e02881fd0b8d 0x32c36782b103cd 0xe22028c67700a2 0x3f433e40c38186) (w 0x35e18481ac8197 0x14c1e082370c91 0x2fc1bb88f7100e 0x24c19e80750126)) (q (w 0x23fc02e83ae81b3 0x1761e08093018a 0x17405f80930679 0xcac1a6831d0632) (w 0x36400b87530692 0x24c062405d80a2 0xddc0778306817f 0x9405f40c580ba))) (q (q (w 0x73a012c05d018a 0x30419e405d8b5a 0xa22012c093004a 0x1443a4409380a2) (w 0x3160288752817f 0x204206cc0510e29 0x14438d40e180a2 0x39e02887f881cb)) (q (w 0x20ca009c0510025 0x14446d40f180a2 0x3fe02889b481f7 0x1eca084c0510c9d) (w 0x144067410d80a2 0x43e028893a819f 0x32066c0510199 0x14415f400d80a2)))))) (q (q (q (q (q (w 0x45e02883e08227 0x4ca071c05101c5 0x98c00b405180a2 0x25e2092c27704e6) (w 0x1ef2012c865004a 0x19b4055827504ee 0x961c88024825b 0xef2096c12d0061)) (q (w 0x494346405180a2 0x9dc05841258cda 0x1fa058c03104ea 0x13bc26881e104ae) (w 0x50c091847909ba 0x7b43f483e30dda 0x9c405880ed040e 0xc30c868904ee))) (q (q (w 0x64c0968275000a 0x1a4c3458031024a 0x25244d182428007 0x119423381d10946) (w 0x26440c380ab08be 0xf0444f80d3017e 0x9d413b80030262 0x4b432b81250062)) (q (w 0xbfc0e185be8007 0x16a418580910442 0x2fc3478021077a 0x1cfc44f87cf07e2) (w 0x4b432b81310782 0x1412002c003024a 0x87c24580a90722 0xf8c376811507e2)))) (q (q (q (w 0x150c0e884670fd2 0x2e405880ed040e 0x9dc13880050d16 0x195c001803104ea) (w 0x127c1de4003825a 0x1f42878314800b 0xbf403d814c8043 0x72c3a182d10146)) (q (w 0x18a203dc1990a2e 0x2ae07980f90f36 0x1cd2058c03f00fd 0x1b8207cc6e105a6) (w 0x9fc3034125877e 0x1c4c101412d844e 0xfc06ec0dd04fe 0x4ce03e850f0c0e))) (q (q (w 0x1f4287812d0bdd 0x1afc05b8132825b 0x4cc09686668267 0xc3d0412d8cfa) (w 0x4d600184d48267 0x1a0a1c003095d 0xc40f40078006 0x37e00180de829f)) (q (w 0x1020aac0030671 0x25744c940038006 0x33618e80cc8083 0x66a0abc1df02c5) (w 0x41c09d4159836a 0x20c0e1863e820f 0x20e0cc85170216 0x1560b6818b00a9))))) (q (q (q (q (w 0x72a0aec1b50801 0x9b20b1c8790aba 0x42c2bf814904aa 0x16e03e805b00f2) (w 0x7d20a4c2d511a5 0x8bc236809f03aa 0x1c09a84d104aa 0x9a003c12309ba)) (q (w 0xefc12b855d0b12 0x42c0e5820700f2 0x18c436686e105e2 0x48e0a184b2813f) (w 0x41e0b781070ef9 0x23d209ac8f5002d 0x1de400b416783ee 0xdf446a837e82d3))) (q (q (w 0x5e63be801682e3 0x6ac0d681530219 0xdf4078837e821b 0x6400d81f081e3) (w 0x6e0e280168033 0xa72093c257024d 0x191400b41538706 0x61e0698990830b)) (q (w 0x2b20c5c10d11e9 0x59c0c540ad89b6 0x8d413f418b8262 0x66e0e3862e832f) (w 0x1f5c17683811045 0xc740cd88090c5e 0x62e0c580168337 0x67e1e483cb033d)))) (q (q (q (w 0x2b20c3c187002d 0x69e12b82550382 0x17dc33382590105 0x1dec029877c8107) (w 0x69e0d380c6836b 0x18c20e2c1610495 0x5a0e3c0f31352 0x139c0d340d781ae)) (q (w 0x198c0ed82f10452 0x143c36d86c50c52 0x69e10384bb00fa 0x9142128999049d) (w 0x12e42bd8595130e 0x81c2c4825504ae 0x5840be842483ab 0x51c09f816282c3))) (q (q (w 0xefc03f807903aa 0xb040218422828f 0x3ec43c842b07f2 0x19ec33a8993022a) (w 0x10e06781e90326 0x3ee0bb842d0305 0x5a0b1c1ad002d 0xf0439f407380e6)) (q (w 0x8940e0814c82ef 0x5f611c81e4829b 0x2ea0b5c23b02d5 0x9a0c1c407003e) (w 0x27c1df814702c2 0x5860b28604813f 0x19e433980370cdd 0x4141cd8250835b))))))) (q (q (q (q (q (q (w 0x4160cc84c103ae 0x40c0a780df02ad 0x10a421782d7020a 0x184432f82170582) (w 0x47c08c80a70ada 0x4bc00b41058cc6 0x1be03780168233 0x72208fc1ab002d)) (q (w 0x4c400b412f8326 0x1a603480168263 0x5a0a7c1a5002d 0x1d400b41578346) (w 0x5b60b6801680eb 0x24020d1c805002d 0x64c38841a58326 0x70611f80168357))) (q (q (w 0x5a0a5c14b002d 0x1d9c00b404b8096 0x75e43a80168393 0x5a0ecc2f7002d) (w 0x24a400b41df8eb6 0x7964a5801683c3 0x5a0f3c927002d 0x64c42540418082)) (q (w 0x4e60c9813883d3 0x5a0f6c9a7002d 0x155c00b412b8256 0x7ce0c9832683df) (w 0x5a084c109002d 0x33c00b41f58ec6 0x64e0c9828e819f 0x5a0fbc26b002d)))) (q (q (q (w 0x23cc00b406d80da 0x8264c980168407 0x5a02ec05d002d 0x43400b405580aa) (w 0x41e0838016821b 0x5a0b3c167002d 0x5ac00b417782ee 0x10e021801682d7)) (q (w 0x5a0dac1b5002d 0x22ac3b440178186 0x16f2061c491091e 0x1182105c0790386) (w 0x1772107c3cd078e 0x19f41058217844e 0x8660e180788417 0x95409f80f30159))) (q (q (w 0x1fc03c890f04ae 0x1624107819909fe 0x3b2056c1db040e 0x3f419782211162) (w 0xef2076c67d0ce6 0x88c05a40bf817e 0x2d607e84e9029a 0x41c08a81a30bc5)) (q (w 0xb24016894d0426 0x9a406a81c90152 0x1d40fb815b0612 0x76c0cc84ff040a) (w 0x3560d386de805b 0x22c0de82550245 0x1e403f80f30242 0x66427f890f129a))))) (q (q (q (q (w 0x81c2c481db041e 0x22e03e850f029a 0x1fa4318809f0db5 0x76c10780a70ada) (w 0x1b6a04fc2070b12 0x89c2f54107824a 0xb6016820a8247 0x26202bc39100ad)) (q (w 0x88404c41258f4e 0x17b204cc3910186 0x26418180370166 0x1a7c36c86bd024a) (w 0x76c05c8543040a 0xa6204cc2070b12 0x22c09082b50292 0x8a401d884f0622))) (q (q (w 0x134c2708591130e 0x29c2b687e90966 0x1f4287814d041e 0x81c2c483bf08ca) (w 0x2ce12b825503b6 0x3d431189b90c35 0x31c023824c8187 0x664260807d0a1e)) (q (w 0xd54149404783b6 0x11c059835712c2 0x1fa410280d50186 0x29c2b682070b12) (w 0xba404540b383b6 0xc0c14989610292 0x1184192846700ae 0x162410283bf08ca)))) (q (q (q (w 0x76c053856d040e 0x15c09180ac80af 0x82c01680990166 0x27c01f80c6805b) (w 0x1f4287802d0dc2 0x774011402d8416 0x5d400c813309a6 0xb9c11181b91352)) (q (w 0x32c08e83f307ee 0x7ac047867b0cfa 0x81430a86750cf2 0x664275807d0a1e) (w 0xb410385890fd2 0x1b8443585ec8033 0x8e016807d0a1e 0x47428a8265121d))) (q (q (w 0x201fc1db0142 0x26a4081811b01be 0xfc36d8057829a 0x2840e3825504ae) (w 0x83c01181650056 0x1f4287801903b6 0x16240cc84ff09d6 0x2b200cc02d040e)) (q (w 0x142011c3d70f62 0x24c18181290302 0x22fc0128075018a 0xecc2d9402d8782) (w 0x12341f885ef0bc2 0xf4181890908ce 0x8c0468001005a 0x82c0568221044e)))))) (q (q (q (q (q (w 0x81c2bf85430b12 0xf5c102807d0172 0x3d40e3402d8032 0x19f443585dc8117) (w 0x23e016807d0a1e 0x24e37081b70541 0x1f428780b50dc1 0x81c2c481db041e)) (q (w 0x2660cc84eb0116 0x83c03e850f00ad 0x13ac04582070b12 0x95401581650332) (w 0x181c0ed80a104ae 0x84049802b84b2 0x8603e850f040a 0x11dc04c802b0141))) (q (q (w 0xb400c83d70042 0x66018808f03b6 0x19c187841f05f1 0x722010c15d052a) (w 0x1332015c0750406 0xbe406d830d02aa 0x18433782d50ce6 0xe40b781e303ea)) (q (w 0x40c2ee80af0286 0x16f40df82610966 0x83410881dd03a6 0x6bc0bd8209022a) (w 0x1fc27f85330a9a 0x740cc80b905e2 0x19ec33a86150032 0xb6102822d0d02)))) (q (q (q (w 0xe608a81af0411 0x51a02bc73705e2 0x18dc36f83bf004e 0x11c12b80570dca) (w 0x66427f801d087a 0x83c053856d0fd2 0xb40ed82070b12 0xc401680230032)) (q (w 0x9a406f85fc8047 0x3cc08d81950206 0x13fc0ed890f041e 0xc410385890332) (w 0x6cc2de827f04aa 0x91c03f850f0362 0x8a4011807d05e2 0x11c12c860a8047))) (q (q (w 0x8e01880230d02 0x4f4016c1d304c1 0x10408a813b041a 0x1e40d7817b0412) (w 0x185400e820500fe 0x66427f80190cea 0xadc44e8404808f 0x4ec18f8879027a)) (q (w 0x6bc1048041022a 0x1fc03c825f04ba 0x185423b801d087a 0x1fa433c867b0cea) (w 0x640118031040e 0x6cc0164041840a 0x1fc03c820d02f6 0x1c92016c19909fe))))) (q (q (q (q (w 0x16202bc15f0362 0x1fc03c802d04ba 0x6421e81eb004e 0x47433a861508ee) (w 0x15c10385890fd2 0x19e4011819909d6 0x714013402d8cf6 0x243c01c8078804f)) (q (w 0x640cc84ff003a 0xefc0ea8026803b 0x15b43f481990982 0x16240ed820f014e) (w 0x10f42f58225040e 0x89c00c802308ee 0xfc2f64027803a 0x89c0cc84ff09d6))) (q (q (w 0xb402080468073 0x7600e802d842e 0x74120811d0b91 0x13fc03e850f121e) (w 0x1db200ec02d0332 0x89c2f6403f8722 0x7c41b382128083 0x9c07980f70c52)) (q (w 0x81401f83030082 0x16240cc84ff0032 0x76c00e8221040e 0x282013c023005a) (w 0xe436c860304b2 0xb40ed801d004e 0x39c05d401d8062 0x81400e84070b0a)))) (q (q (q (w 0x10e200cc0230032 0x1d64315401b8036 0x81c2c480b90a9a 0x7619780a70ada) (w 0x862011c06d019d 0x9e33e85bd06a2 0x17dc0ff81c30b75 0x6432a8667005b)) (q (w 0xb6c0c480228073 0x231c156402381ce 0xc1c182802304fa 0x1cc04080cd0212) (w 0x33405f402382d6 0x42a01fc3910726 0xbcc12c81970222 0x3c401381150516))) (q (q (w 0x145c060803d0056 0xe403a80230332 0x224052872a8057 0x18ac1c1830b0216) (w 0x344145800103ae 0x7d401380a9035e 0xb2c02480530392 0xac00a84b103b2)) (q (w 0x2e42a6854300e6 0x8e01c80750046 0xc2015c6f30f21 0x20c32a40238046) (w 0xf040c3403d8032 0x47c0b6805c8083 0x4c403a816302f2 0x17da011c0230072)))))))) (q (q (q (q (q (q (w 0x1f428785e304fe 0xa4023c0190caa 0x6401182f5003e 0xfac08740498062) (w 0x14c06b818503be 0x1cc258802b0066 0x5f426c402b8046 0xc14164810905b2)) (q (w 0xe3418b81290036 0x1cc011802b001a 0x114424d87d6801b 0x7b403b80e30592) (w 0xae40eb808505b6 0x1d40248023063a 0x5ac00680288057 0x8c17a80750056))) (q (q (w 0xd640bc400d8092 0x34098807502c6 0x692006c0490046 0x30427681ab012a) (w 0xdec0ff80e88047 0x32a015c0270fba 0xac006404986a2 0x1ba40db818e8057)) (q (w 0xae006802b0d02 0x342de8351048d 0x344054807680a7 0x5401987d71272) (w 0xc1c018828b0046 0x150c015831d0572 0x15e00680470172 0x8d40cb82470b69)))) (q (q (q (w 0x174202cc07d0a1e 0x26c202ec7cb02b2 0x15c030805d00b2 0x340cc84eb00a6) (w 0x15e18e802a80a7 0x3fc02b82db1089 0x14c004802b053e 0x13ac12a81268057)) (q (w 0x6dc0cc84e901fa 0xe1c0b285ef00a7 0xc6418340578d0a 0x15c42e405981b2) (w 0x6e403080590516 0xd9419780f70092 0x150c2758589009a 0x6641038015022a))) (q (q (w 0x6446c88df0172 0xf0406983d7001a 0x66a024c0470056 0x1161518045046a) (w 0x150c162885d0bc9 0x18bc14580b900fa 0x11400a83990506 0xc7402883810586)) (q (w 0xae018802b0092 0x1f2c30581f90d85 0xae006802b0d02 0x1162fb825909d1) (w 0x1972024c01f0051 0x19940db8287020a 0x3400c86670f9a 0xa6c0118014809b))))) (q (q (q (q (w 0x6e4233824500c2 0x24408a83691352 0x2c07e84e90442 0x664275804d0102) (w 0x2492011c02b001a 0x9bc11080611146 0x6dc05b819901fa 0x64026865480a3)) (q (w 0x3040768014809b 0x24409c81a502a2 0x32c0f5822100a2 0x134005800d0cfa) (w 0x7e430340578056 0x8c02cc6bf1106 0x1340408057001a 0x11433340238056))) (q (q (w 0x11600680190caa 0x42a011c0230061 0x19542fb82590e46 0x15e006804d8032) (w 0x18407781af04dd 0xe5401980e50d8e 0x340cc8029007e 0x15c17a800b063a)) (q (w 0x1cb2011c0230056 0x2340358385018a 0x411086170bba 0x2c33e80fd00a2) (w 0x3405c8543008a 0xac0118025002a 0x9640b080528003 0x640c9872b0017)))) (q (q (q (w 0x664275808b07ae 0x81c2c483650002 0xac0118025001a 0x215c09740018062) (w 0x3400c83c10092 0xc7441782f50c42 0xc4000802b0046 0x22dc09888b88003)) (q (w 0x3600080170182 0x8e000823d0cdd 0x62c037806909b1 0x640118052804b) (w 0x434c861b0cde 0x9fc0e185b48047 0x2144110802700f2 0x5c06087e51172))) (q (q (w 0x40cc8517007a 0x19e403885bc802f 0x9e00086810cde 0xc4c16b8297000d) (w 0x7442780fb02fe 0xec1ff810b0352 0x1a5c0e182eb077e 0x400c85c10d3e)) (q (w 0x145c3e0878b014e 0x15741f986ef0332 0x63416e40078396 0x15743c583f3000e) (w 0x70c0c740078396 0x42a003c0070ba2 0x172400ec1c30df2 0x72c3c58027000e)))))) (q (q (q (w 0x162400b801506ca 0x1bc2904007840e 0x5e096804b023e 0x732013c12d116d) (w 0x1afc00680151336 0x4b435086db0dd2 0x1e000803d000e 0xa600c802d0ca9)) (q (w 0x53c02f84a10321 0x13b413e8849000a 0x19424582bd0022 0x16ac1be89ab012e) (w 0x5f400982a9059a 0xe4400680c1001e 0x1e2002c16b0002 0x70c1d983811002))) (w 0x19bc33985bd039a 0x4603e857f0002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207),(1,2332742054721878788405404268511246),(2,9187559539076192722990),(3,1117024664419196974),(5,279805280176519681929554288674),(6,118209782104110),(8,9186996524793824206906),(9,98967590600851),(10,1753174),(11,1080960678733152302),(12,55),(13,9187564032779745599534),(14,126451421331473),(15,119309226369078),(16,911224825362320089969479507985),(17,62129252712495),(18,1040432129304051758),(19,1080964527024160880),(20,1491057),(24,114),(26,62126366629905),(27,103367400792108542871592982),(28,1966262),(30,16644964534),(32,1117024664486862894),(33,270913263334214616653508156870447595856054926784708652),(35,2031798),(38,1490991),(39,1121528812863414441),(42,61057284817148273964965934),(44,131948912009263),(45,297139765346391497843291848738),(49,1121528814205984984),(52,9597706286),(55,9597673518),(60,458800),(61,3948013102775342137361),(62,413),(63,491576),(67,13825065016),(68,136347495391259),(69,166042362306595),(77,113257818472505),(78,13577312602188029493265),(81,481935193277063238),(85,1612415116274950179),(88,16107044920),(92,428),(110,96720817753091287584038941),(112,16174973137),(115,16711885004),(116,8120639516),(117,11585073224685896048666),(124,8854941590977664901134),(128,1116958683654905870),(129,14905419600110310195234),(131,1080990362124550243),(133,491568),(134,833264898251276334),(137,136904768585912),(139,9187564043223227007144),(140,100616522227758),(149,75264155630656302175559726),(150,16107331696),(152,127005875298350),(154,1040432681274490926),(155,1657452763560927249),(156,8486331036855224827951),(160,1080977167783157775),(163,60150000983179944356001973506534735906),(165,12416524334),(169,103371644007129451894333462),(170,14942313110800872046621),(171,97317987409966),(174,1360130521329647633),(177,93469629595694),(179,1040432131384459310),(180,1044962120432017454),(181,136901479964718),(183,11544125578),(184,118210788769938),(187,127558852468782),(190,1121514516997644435),(193,9187564043223360757814),(201,16106618927),(203,1441218405171699737),(204,432),(207,202317723639856),(208,12765628834200420999194),(214,103371644007129451826987030),(218,8523310093394624233518),(224,1117025214175485998),(229,424),(230,4243215057748501389391),(240,1085494518152093742),(242,1040449723772100654),(243,828762948562632750),(244,8486331036855090610223),(245,126451555524666),(247,8597218666330316947502),(248,517972787932479526),(249,8486470661088258187311),(252,50031738830877),(254,7583793169),(255,3959816221),(256,48384350666774),(257,91269868142638),(259,420),(277,113254932652091),(288,175925618925585),(301,508963937799495697),(319,175925820325917),(322,4169428079254035374094),(333,1035891693687857202),(339,12322933991431280402446),(340,972895731307700371),(343,32438747373585),(349,9150634525731381903510),(384,1441278886633414716),(408,792726998207307791),(413,12618036865563303231567),(424,16643473465),(432,8855473096552094556231),(434,24832032869),(473,1657386792259280913),(487,856689267750810177992959418397),(501,136904768413877),(606,136903694672053),(608,3547451),(628,7583793199),(629,3547439),(636,103371643597287042329468950),(651,3547457),(656,1080944184179867760),(665,3514703),(673,3514711),(678,3514715),(686,3481959),(706,136905372786893),(708,3449203),(719,1040432123062132782),(855,126450682781723),(892,15435874365),(905,100615380738099),(924,132506722082992),(929,3481935),(935,3481903),(950,136905372663992),(959,1035891143059628115),(965,3481969),(992,3481963),(1006,16106528815),(1009,824243403734728790),(1010,8486470663288824971398),(1042,119310837670039),(1064,116010826260627),(1084,13208386729564038815782),(1092,1103483076057677966),(1115,100616455241874),(1116,8486470661086043586694),(1237,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2395449 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x42e0822b03f9 0x16d412c80dc8057 0x2224246402d8b8a 0x1e403083f10442) (w 0xb40e182850766 0xac03e857f0a1e 0xd42e240338022 0xcc05480370bfa)) (q (w 0x1400a80110056 0x1c05c85430052 0x30400e802c800b 0x145c33c80190cc6) (w 0xa3405140118332 0x70c187805b0db2 0x11dc00880150b92 0x434e86290cf2))) (q (q (w 0x1600380050d76 0xe0424882210161 0xfc401380a90402 0x41c0f883dd022a) (w 0x542ae83610dc2 0x4b436d800d0396 0x6400380050cce 0x22da002c0310002)) (q (w 0x7cc0b888b9005e 0x3e2003c0010182 0x96a008c67d0282 0xf640ce401d87b2) (w 0x16f41d98067054e 0x9e000866f0cf2 0xa9c0ce801d0df1 0x9642da802b00ce)))) (q (q (q (w 0x64c3ee878b004e 0x140e5874f0e86 0x1400087dd0022 0x4601e8041000b) (w 0x5a424888250269 0x27403c83f10442 0x433785bd0386 0x5da00ec1cb0f16)) (q (w 0x1e2c01585b5026e 0x143c18082590396 0xe4008801d00fa 0x1540e7401d800a) (w 0x4ac0348203036a 0x9405e80c10a42 0x4c400e812d002e 0x1400080110072))) (q (q (w 0x5e02c867c8023 0x6dc0cf800b09d1 0x19ea005c1cb0f16 0x8c00585bd0042) (w 0x141eb80190116 0x1d3c3c580b90a66 0x4400b80110396 0x1fc2cf810a800b)) (q (w 0x1ce4089400b84b2 0x640bb81828023 0x45a00bc005080e 0x39c0278063086e) (w 0x7620383eb0b0a 0x464037816f02c5 0x65c2f640098012 0x1812010c67b0c0a))))) (q (q (q (q (w 0x17e2011c5cb055e 0x92a012c5c1055e 0x16d412c827f0e26 0x8c0b2802502ba) (w 0x1304275807d0a1e 0x92013c0010332 0x6ec02140298002 0x19e40f58079035e)) (q (w 0x157400285bd06a2 0x115a015c1cb0f82 0x52c07081570576 0xcdc4d580970fc6) (w 0x343f2800f10a2 0x1400083570182 0x404d8086801f 0x17f41c381cc805b))) (q (q (w 0x1fc13f86f90ba6 0xbe016807d0a1e 0x8d407483cf0bc9 0xac0078015005e) (w 0x143c01081c10012 0x1f405c854d005a 0x90a004c047000a 0x102c06081e502ce)) (q (w 0x14004817703c2 0xc340aa4009808e 0x40c37281010006 0x5cc0d781450662) (w 0x7e40ff827f02b6 0x182c28784c101d6 0x1b7c03e81990112 0x1a9431b86d50d02)))) (q (q (q (w 0x242e886c30002 0xc005860a8007 0xe02380090d02 0x262de83510481) (w 0x5742e281f90b69 0x8a005c19909d6 0x24012800b02ca 0xc000807d0a1e)) (q (w 0x2e42a181528007 0x56c0fc865c8013 0x6bc110849103de 0x5c12c810b00fe) (w 0x6432a801f0bee 0x4c070801a8017 0x341c8817d0552 0xc005816b000a))) (q (q (w 0xfc443c869e801b 0x6bc0f38011022a 0x8ac043810b0442 0x2c000866f0d3a) (w 0xc0e5855d000a 0xa44064807a801f 0x6b42ee867b039a 0x42de86730cf2)) (q (w 0x1812008c0b90a86 0x143c13f8013828e 0x6e0e587c100fa 0xf8c14d845b0675) (w 0x1db408a81d10702 0x6c110821d0436 0x150c23b843d0522 0x72c2ae80ab0172)))))) (q (q (q (w 0x1dfc0d086d88037 0x4400d86bb0d5e 0x153400a800b000a 0x16241b2800f0172) (w 0x6e0068003040e 0x1db410a80ef0219 0x2a427c8381097a 0x2e42a1800f0036)) (q (w 0x5400180050016 0x2e0018017001a 0x7ec09c400d809a 0x14027848f03d2) (w 0x17fc0098602801f 0x1f0403e850f04fe 0xa433740138396 0x9c00840178002))) (q (q (w 0x541c080090152 0x400b800d000e 0x4c00840018016 0x2ac000800f0442) (w 0x11dc002843d002e 0x1c00a81cb0aba 0x6001800b001a 0x1e00280190305)) (w 0x4003801d0009 0x310006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h59 h61 h79 h80 h95 h96 h97 h112 h117 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2395449 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1329 82),Z2670,(R Z3954 u78 78)⟩,⟨(R Z379 u16 16),(R u98 Z1737 98),(R Z3094 u59 59),(R Z4063 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2005 u111 111) u119 119),Z3589,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1100,Z2223,Z3829,Z1100⟩⟩,⟨⟨(R u1 Z104 1),Z1394,Z2719,Z3996⟩,⟨Z471,Z1780,(R u126 Z3222 126),Z4110⟩,⟨Z937,(R u112 Z2054 112),Z3637,Z937⟩,⟨Z1158,(R Z2300 u61 61),Z3868,Z1158⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1445 u76 76) u96 96),Z2872,Z4022⟩,⟨(R u79 Z557 79),(R u98 Z1828 98),Z3339,(R (R Z4130 u109 109) u121 121)⟩,⟨(R u18 Z972 18),(R u34 Z2125 34),Z3721,(R u18 Z972 18)⟩,⟨(R u32 Z1200 32),Z2511,(R Z3906 u72 72),(R u32 Z1200 32)⟩⟩,⟨⟨Z300,(R Z1525 u62 62),(R (R Z2934 u59 59) u61 61),Z4043⟩,⟨Z638,(R u34 Z1906 34),Z3528,(R Z4158 u117 117)⟩,⟨Z1032,Z2177,Z3792,Z1032⟩,⟨Z1256,(R (R Z2619 u55 55) u59 59),(R Z3928 u76 76),Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1349,Z2679,(R (R Z3958 u78 78) u121 121)⟩,⟨(R u1 Z420 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3117,Z4087⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3596,(R u82 Z907 82)⟩,⟨(R u82 Z1113 82),Z2239,Z3837,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1401 32),(R (R Z2726 u55 55) u61 61),Z4005⟩,⟨Z512,(R Z1794 u97 97),(R u63 Z3269 63),Z4116⟩,⟨Z948,Z2067,Z3644,Z948⟩,⟨(R (R Z1179 u95 95) u119 119),Z2338,Z3882,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1464,(R Z2884 u55 55),Z4027⟩,⟨Z575,Z1850,Z3434,(R Z4143 u117 117)⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3737,(R u18 Z985 18)⟩,⟨(R (R Z1229 u72 72) u96 96),(R u34 (R u18 Z2557 18) 34),(R Z3912 u72 72),(R (R Z1229 u72 72) u96 96)⟩⟩,⟨⟨(R u79 Z340 79),(R u32 (R Z1628 u31 31) 32),Z2968,(R Z4047 u121 121)⟩,⟨(R Z695 u16 16),(R u98 Z1932 98),Z3542,Z4163⟩,⟨Z1043,Z2188,Z3800,Z1043⟩,⟨Z1288,(R (R Z2642 u119 119) u123 123),(R Z3933 u76 76),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1366 u31 31) u59 59),Z2690,Z3983⟩,⟨(R u65 Z446 65),Z1763,(R (R Z3122 u123 123) u128 128),(R Z4097 u121 121)⟩,⟨(R u82 Z914 82),Z2027,Z3615,(R u82 Z914 82)⟩,⟨Z1126,(R u112 Z2255 112),Z3847,Z1126⟩⟩,⟨⟨Z146,(R u32 Z1411 32),Z2769,Z4009⟩,⟨Z521,Z1799,Z3318,Z4120⟩,⟨Z961,Z2077,Z3684,Z961⟩,⟨(R u32 Z1184 32),(R u63 Z2396 63),Z3886,(R u32 Z1184 32)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1473 u31 31) u61 61),(R (R Z2906 u119 119) u128 128),(R Z4031 u121 121)⟩,⟨(R Z590 u16 16),Z1866,Z3488,(R Z4147 u121 121)⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3756,(R u82 Z1000 82)⟩,⟨Z1235,(R u98 (R u82 Z2583 82) 98),(R Z3916 u72 72),Z1235⟩⟩,⟨⟨(R u79 Z344 79),(R u34 (R u1 Z1663 1) 34),(R u126 Z3003 126),(R Z4054 u93 93)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1943 98),Z3561,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1076,(R Z2196 u59 59),Z3806,Z1076⟩,⟨(R u18 Z1303 18),Z2647,(R (R Z3937 u76 76) u121 121),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1389 u95 95) u123 123),Z2697,Z3989⟩,⟨(R u65 Z452 65),Z1768,(R u126 (R u125 Z3210 125) 126),Z4106⟩,⟨Z924,(R u112 Z2042 112),Z3620,Z924⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2273 u76 76),Z3858,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z194,Z1424,Z2795,Z4014⟩,⟨(R u79 Z551 79),(R u34 Z1811 34),Z3328,(R Z4126 u109 109)⟩,⟨Z966,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3706,Z966⟩,⟨Z1192,(R u112 (R u80 Z2476 80) 112),(R Z3900 u72 72),Z1192⟩⟩,⟨⟨Z261,(R u32 Z1503 32),(R Z2911 u128 128),Z4038⟩,⟨Z626,Z1882,Z3496,(R Z4153 u117 117)⟩,⟨(R u82 Z1011 82),Z2171,Z3786,(R u82 Z1011 82)⟩,⟨Z1245,Z2604,(R Z3922 u76 76),Z1245⟩⟩,⟨⟨Z357,(R u34 Z1719 34),Z3086,(R Z4059 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1982 u55 55),Z3575,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1083 18),(R (R Z2217 u111 111) u123 123),Z3813,(R u18 Z1083 18)⟩,⟨(R u82 Z1319 82),Z2656,(R Z3949 u78 78),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1331 82),Z2671,(R Z3955 u78 78)⟩,⟨Z406,(R u98 Z1739 98),(R Z3096 u59 59),Z4079⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2006 u111 111),Z3591,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1103 82),Z2227,Z3830,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1395 32),(R (R Z2721 u55 55) u61 61),(R Z3997 u109 109)⟩,⟨Z472,Z1789,(R (R u126 Z3229 126) u128 128),(R Z4111 u121 121)⟩,⟨Z938,(R Z2060 u72 72),Z3639,Z938⟩,⟨Z1161,(R Z2302 u61 61),Z3875,Z1161⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1446 u76 76) u96 96),(R Z2880 u55 55),Z4023⟩,⟨Z558,(R u98 Z1836 98),Z3341,(R Z4131 u109 109)⟩,⟨(R u18 Z974 18),(R u34 Z2131 34),Z3722,(R u18 Z974 18)⟩,⟨(R u32 Z1202 32),(R (R (R Z2539 u97 97) u117 117) u121 121),(R Z3907 u72 72),(R u32 Z1202 32)⟩⟩,⟨⟨Z303,(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨(R (R (R Z669 u78 78) u93 93) u109 109),(R u34 Z1911 34),Z3536,(R (R Z4159 u117 117) u121 121)⟩,⟨Z1037,Z2179,Z3794,Z1037⟩,⟨Z1259,(R (R Z2620 u55 55) u59 59),(R Z3929 u76 76),Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1355,Z2680,(R Z3959 u78 78)⟩,⟨(R u1 Z421 1),Z1746,(R (R Z3118 u123 123) u128 128),Z4091⟩,⟨(R u82 Z909 82),Z2011,Z3602,(R u82 Z909 82)⟩,⟨(R u82 Z1114 82),(R u112 Z2250 112),Z3839,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1404,Z2753,Z4006⟩,⟨Z515,(R Z1795 u97 97),(R u63 (R u32 Z3271 32) 63),Z4117⟩,⟨Z950,Z2070,Z3680,Z950⟩,⟨(R (R Z1180 u95 95) u119 119),(R u126 (R u112 Z2367 112) 126),Z3883,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1469 u31 31) u61 61),Z2897,Z4028⟩,⟨Z580,Z1852,Z3451,(R Z4144 u117 117)⟩,⟨(R u18 Z986 18),(R u98 Z2148 98),Z3738,(R u18 Z986 18)⟩,⟨(R (R Z1232 u72 72) u96 96),(R u34 (R u18 Z2560 18) 34),(R (R Z3913 u72 72) u117 117),(R (R Z1232 u72 72) u96 96)⟩⟩,⟨⟨(R u79 Z341 79),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2969,Z4048⟩,⟨(R Z697 u16 16),(R u98 Z1936 98),Z3543,(R Z4165 u121 121)⟩,⟨Z1044,(R Z2191 u59 59),Z3801,Z1044⟩,⟨(R u18 Z1296 18),(R Z2644 u123 123),(R Z3934 u76 76),(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1367 u31 31) u59 59),Z2691,Z3984⟩,⟨(R u65 Z447 65),Z1764,(R Z3123 u128 128),Z4099⟩,⟨(R u82 (R Z916 u66 66) 82),Z2030,Z3616,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1129,Z2257,Z3848,Z1129⟩⟩,⟨⟨Z158,(R u32 Z1412 32),(R Z2779 u62 62),Z4010⟩,⟨Z522,(R u34 Z1800 34),Z3319,(R Z4121 u121 121)⟩,⟨Z962,Z2083,Z3686,Z962⟩,⟨(R u32 Z1187 32),(R u63 Z2399 63),(R (R Z3895 u72 72) u76 76),(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z239 65),Z1500,(R (R Z2907 u119 119) u128 128),Z4032⟩,⟨(R Z591 u16 16),Z1867,Z3489,(R Z4148 u121 121)⟩,⟨(R u82 Z1007 82),(R u98 Z2160 98),Z3763,(R u82 Z1007 82)⟩,⟨Z1239,(R u98 (R u82 Z2586 82) 98),(R (R Z3918 u76 76) u78 78),Z1239⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1666 1) 34),(R u126 Z3004 126),(R (R Z4055 u93 93) u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,Z3564,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1077 18),Z2198,Z3808,(R u18 Z1077 18)⟩,⟨(R u18 Z1306 18),Z2652,(R Z3938 u76 76),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1390 u95 95) u123 123),Z2699,Z3993⟩,⟨Z455,Z1777,(R u126 (R u125 Z3211 125) 126),Z4107⟩,⟨Z934,Z2043,Z3632,Z934⟩,⟨(R (R Z1153 u31 31) u55 55),Z2294,Z3860,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1429,(R Z2802 u117 117),Z4017⟩,⟨Z554,(R u34 Z1815 34),Z3333,(R Z4127 u109 109)⟩,⟨Z967,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3708,Z967⟩,⟨(R u32 Z1196 32),(R u112 (R u80 Z2479 80) 112),(R Z3901 u72 72),(R u32 Z1196 32)⟩⟩,⟨⟨Z262,Z1506,Z2920,Z4039⟩,⟨Z627,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3498,Z4154⟩,⟨Z1023,Z2172,Z3787,Z1023⟩,⟨Z1248,Z2610,(R Z3923 u76 76),Z1248⟩⟩,⟨⟨Z363,(R u34 (R Z1729 u2 2) 34),Z3091,(R (R Z4060 u93 93) u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1983 u55 55),Z3577,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1087 18),(R (R Z2219 u111 111) u123 123),Z3817,(R u18 Z1087 18)⟩,⟨(R u82 Z1323 82),Z2664,(R Z3950 u78 78),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1341,Z2673,(R (R Z3956 u78 78) u117 117)⟩,⟨(R u1 Z414 1),(R u98 Z1740 98),Z3111,Z4081⟩,⟨(R u82 Z902 82),(R (R Z2008 u111 111) u119 119),Z3594,(R u82 Z902 82)⟩,⟨(R u82 Z1107 82),Z2232,Z3833,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1399 32),(R (R Z2722 u55 55) u61 61),(R Z3998 u109 109)⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z1790,(R u63 Z3235 63),Z4112⟩,⟨Z940,Z2064,Z3641,Z940⟩,⟨Z1167,Z2329,Z3880,Z1167⟩⟩,⟨⟨(R u65 Z225 65),Z1452,(R Z2881 u55 55),(R Z4024 u109 109)⟩,⟨(R Z562 u76 76),(R u98 Z1837 98),Z3395,Z4141⟩,⟨(R u18 Z981 18),(R u34 Z2134 34),Z3724,(R u18 Z981 18)⟩,⟨Z1212,Z2541,(R (R Z3908 u72 72) u109 109),Z1212⟩⟩,⟨⟨Z306,(R u32 Z1617 32),(R (R Z2938 u59 59) u61 61),(R Z4045 u117 117)⟩,⟨(R Z692 u16 16),(R u34 Z1917 34),Z3538,(R Z4160 u117 117)⟩,⟨Z1038,Z2183,Z3795,Z1038⟩,⟨Z1264,Z2630,(R (R Z3930 u76 76) u109 109),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1363 u31 31) u59 59),Z2681,Z3981⟩,⟨(R u1 Z423 1),Z1751,(R (R Z3119 u123 123) u128 128),(R Z4093 u117 117)⟩,⟨(R u82 Z910 82),Z2018,Z3613,(R u82 Z910 82)⟩,⟨(R u82 Z1115 82),Z2252,Z3840,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1406 32),Z2756,(R Z4007 u117 117)⟩,⟨Z516,(R Z1796 u97 97),(R u63 (R u32 Z3273 32) 63),Z4118⟩,⟨Z952,Z2074,Z3682,Z952⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 (R u112 Z2369 112) 126),Z3884,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1470 u31 31) u61 61),Z2898,(R Z4029 u117 117)⟩,⟨(R Z586 u16 16),Z1854,Z3452,Z4145⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3739,(R u82 Z997 82)⟩,⟨(R (R Z1233 u72 72) u96 96),(R u34 (R u18 Z2561 18) 34),(R Z3914 u72 72),(R (R Z1233 u72 72) u96 96)⟩⟩,⟨⟨Z342,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2981,(R Z4051 u93 93)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1937 98),Z3553,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1052,(R Z2193 u59 59),Z3803,Z1052⟩,⟨(R u18 Z1297 18),(R (R Z2645 u119 119) u123 123),(R (R Z3935 u76 76) u117 117),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1375,Z2693,(R Z3985 u93 93)⟩,⟨(R u65 Z449 65),Z1765,(R u126 (R u125 Z3208 125) 126),Z4103⟩,⟨Z917,(R u112 Z2039 112),Z3617,Z917⟩,⟨Z1130,(R u112 Z2261 112),Z3849,Z1130⟩⟩,⟨⟨Z159,(R u32 Z1413 32),(R u126 Z2793 126),(R Z4012 u121 121)⟩,⟨Z528,(R u34 Z1801 34),Z3325,Z4122⟩,⟨Z963,Z2086,Z3688,Z963⟩,⟨(R u32 Z1190 32),(R u112 Z2472 112),(R (R Z3896 u72 72) u78 78),(R u32 Z1190 32)⟩⟩,⟨⟨Z244,(R u32 Z1501 32),(R (R Z2909 u119 119) u128 128),(R Z4034 u93 93)⟩,⟨Z618,Z1868,Z3493,Z4149⟩,⟨(R u82 Z1009 82),Z2166,Z3765,(R u82 Z1009 82)⟩,⟨Z1241,(R u98 (R u82 Z2587 82) 98),(R Z3920 u76 76),Z1241⟩⟩,⟨⟨(R u79 Z346 79),(R u34 (R u1 Z1668 1) 34),(R Z3015 u121 121),(R Z4057 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,Z3572,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1081 18),Z2205,Z3809,(R u18 Z1081 18)⟩,⟨Z1311,Z2653,(R Z3943 u78 78),Z1311⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1392 u95 95) u123 123),Z2707,Z3994⟩,⟨Z460,Z1778,(R u126 (R u125 Z3212 125) 126),Z4108⟩,⟨Z935,(R u112 Z2045 112),Z3633,Z935⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2297 u61 61),Z3861,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1441 u76 76) u96 96),Z2859,(R Z4018 u93 93)⟩,⟨(R u79 Z555 79),(R u98 Z1826 98),Z3335,(R (R Z4128 u109 109) u117 117)⟩,⟨Z970,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3718,Z970⟩,⟨(R u32 Z1197 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R Z3902 u72 72) u93 93),(R u32 Z1197 32)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u32 Z1512 32),Z2921,(R Z4040 u109 109)⟩,⟨Z628,(R (R (R Z1904 u97 97) u109 109) u117 117),Z3500,(R Z4155 u121 121)⟩,⟨Z1025,Z2174,Z3789,Z1025⟩,⟨Z1251,(R (R Z2615 u55 55) u59 59),(R (R Z3924 u76 76) u93 93),Z1251⟩⟩,⟨⟨Z366,(R u98 Z1735 98),(R Z3092 u59 59),(R Z4061 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1984 u55 55),Z3578,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1089 18),(R (R Z2221 u111 111) u123 123),Z3823,(R u18 Z1089 18)⟩,⟨(R u82 Z1325 82),Z2665,(R (R Z3951 u78 78) u109 109),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1343,Z2678,(R Z3957 u78 78)⟩,⟨(R u1 Z417 1),(R u98 Z1742 98),Z3112,(R Z4083 u109 109)⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),Z3595,(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),Z2233,Z3835,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1400 32),(R (R Z2724 u55 55) u61 61),Z4004⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1792,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4114 u109 109)⟩,⟨Z941,Z2065,Z3642,Z941⟩,⟨(R (R Z1177 u95 95) u119 119),Z2336,Z3881,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z1455,(R Z2883 u55 55),Z4026⟩,⟨Z568,(R u98 Z1839 98),Z3399,Z4142⟩,⟨(R u18 Z983 18),Z2140,Z3735,(R u18 Z983 18)⟩,⟨Z1215,(R u34 (R u18 Z2551 18) 34),(R Z3911 u72 72),Z1215⟩⟩,⟨⟨Z310,(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2965,Z4046⟩,⟨(R Z694 u16 16),(R u34 Z1922 34),Z3540,(R Z4162 u121 121)⟩,⟨Z1039,Z2185,Z3799,Z1039⟩,⟨(R (R Z1286 u93 93) u121 121),(R (R Z2641 u119 119) u123 123),(R Z3932 u76 76),(R (R Z1286 u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1364 u31 31) u59 59),Z2682,Z3982⟩,⟨(R u1 Z424 1),Z1752,(R (R Z3120 u123 123) u128 128),Z4095⟩,⟨(R u82 Z912 82),Z2021,Z3614,(R u82 Z912 82)⟩,⟨(R u82 Z1120 82),(R u112 Z2254 112),Z3842,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1407 32),Z2757,(R Z4008 u117 117)⟩,⟨Z520,(R Z1798 u97 97),Z3317,(R Z4119 u117 117)⟩,⟨Z960,Z2076,Z3683,Z960⟩,⟨Z1182,(R u63 Z2394 63),Z3885,Z1182⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1471 u31 31) u61 61),Z2904,Z4030⟩,⟨(R Z588 u16 16),Z1860,Z3458,Z4146⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3741,(R u82 Z998 82)⟩,⟨(R (R Z1234 u72 72) u96 96),(R u98 (R u82 Z2577 82) 98),(R (R Z3915 u72 72) u121 121),(R (R Z1234 u72 72) u96 96)⟩⟩,⟨⟨(R u79 Z343 79),(R u32 (R (R Z1631 u16 16) u31 31) 32),(R Z2991 u62 62),(R Z4053 u93 93)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1942 98),Z3555,(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z2195 u59 59),Z3805,(R (R Z1074 u93 93) u117 117)⟩,⟨(R u18 Z1299 18),(R (R Z2646 u119 119) u123 123),(R Z3936 u76 76),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1388 u95 95),Z2696,(R Z3986 u93 93)⟩,⟨(R u65 Z450 65),Z1766,(R u126 (R u125 Z3209 125) 126),(R Z4104 u109 109)⟩,⟨Z922,Z2040,Z3619,Z922⟩,⟨Z1135,(R u112 Z2266 112),Z3854,Z1135⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1414,(R u126 Z2794 126),Z4013⟩,⟨(R u79 Z550 79),(R u34 Z1802 34),Z3327,(R Z4125 u109 109)⟩,⟨Z964,Z2094,Z3703,Z964⟩,⟨(R u32 Z1191 32),(R u112 (R u80 Z2474 80) 112),(R Z3899 u72 72),(R u32 Z1191 32)⟩⟩,⟨⟨Z249,(R u32 Z1502 32),(R (R Z2910 u119 119) u128 128),Z4036⟩,⟨Z625,Z1872,Z3495,Z4150⟩,⟨(R u82 Z1010 82),Z2170,Z3784,(R u82 Z1010 82)⟩,⟨Z1242,Z2594,(R Z3921 u76 76),Z1242⟩⟩,⟨⟨(R Z349 u72 72),(R u34 (R u1 Z1669 1) 34),Z3071,(R Z4058 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1979 u55 55),Z3574,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1082 18),Z2211,Z3810,(R u18 Z1082 18)⟩,⟨(R u82 Z1316 82),Z2654,(R Z3944 u78 78),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1393 u95 95) u123 123),Z2710,Z3995⟩,⟨Z469,Z1779,(R u126 Z3220 126),(R Z4109 u117 117)⟩,⟨Z936,(R u112 Z2051 112),Z3635,Z936⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2299 u61 61),Z3866,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1443 u76 76) u96 96),Z2871,Z4020⟩,⟨(R u79 Z556 79),(R u98 Z1827 98),Z3337,(R Z4129 u109 109)⟩,⟨(R u18 Z971 18),Z2117,Z3719,(R u18 Z971 18)⟩,⟨(R u32 Z1199 32),Z2499,(R Z3904 u72 72),(R u32 Z1199 32)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R u32 Z1514 32),(R (R Z2933 u59 59) u61 61),Z4042⟩,⟨Z637,Z1905,Z3517,Z4156⟩,⟨Z1027,Z2175,Z3791,Z1027⟩,⟨Z1254,(R (R Z2616 u55 55) u59 59),(R Z3926 u76 76),Z1254⟩⟩,⟨⟨(R Z377 u16 16),(R u98 Z1736 98),(R Z3093 u59 59),(R (R Z4062 u93 93) u121 121)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1997,Z3579,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1094 18),(R (R Z2222 u111 111) u123 123),Z3826,(R u18 Z1094 18)⟩,⟨(R u82 Z1328 82),Z2666,(R Z3953 u78 78),(R u82 Z1328 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
