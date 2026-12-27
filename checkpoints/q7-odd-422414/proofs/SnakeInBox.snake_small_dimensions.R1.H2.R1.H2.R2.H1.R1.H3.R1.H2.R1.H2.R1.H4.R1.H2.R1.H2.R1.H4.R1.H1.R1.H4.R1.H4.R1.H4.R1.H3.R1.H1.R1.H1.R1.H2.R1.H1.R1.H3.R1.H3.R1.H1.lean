import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 132503030800529) (lf 53332555767837) (lf 3342691)) (node (lf 113810124955783) (lf 33539064487963) (lf 136904835915945) (lf 102265185058846)) (node (lf 102814874558611) (lf 12175328513094859710474) (lf 133605831098546) (lf 102814874558611)) (node (lf 2751782921) (lf 132506252353741) (lf 3522847) (lf 2751782921))) (node (node (lf 11208417415) (lf 133602810945683) (lf 995415378645057692) (lf 3359091)) (node (lf 3422773267) (lf 103916399599773) (lf 129758144315562) (lf 126456051843126)) (node (lf 14832607389) (lf 1679437) (lf 13872528070710125199448) (lf 14832607389)) (node (lf 58827831877675) (lf 16309248211) (lf 3408183) (lf 58827831877675))) (node (node (lf 13624254603) (lf 16443220149) (lf 194620672491619) (lf 3408255)) (node (lf 10671562903) (lf 56630151012359) (lf 130307833036972) (lf 1917034)) (node (lf 10537345169) (lf 44535523106831) (lf 25636634718) (lf 10537345169)) (node (lf 1053937981860438154) (lf 16443416725) (lf 3260741) (lf 1053937981860438154))) (node (node (lf 25840603766799) (lf 828762948696850582) (lf 127558852821158) (lf 85772107743256)) (node (lf 828746454143238280) (lf 7047028807) (lf 1085497268139327664) (lf 128658296356966)) (node (lf 30239724199943) (lf 62128917192783) (lf 3482023) (lf 30239724199943)) (node (lf 1360113478899417126) (lf 12765570287955625001034) (lf 3342675) (lf 1360113478899417126)))) (node (node (node (lf 1204363) (lf 32439284441139) (lf 6241820701) (lf 3309929)) (node (lf 7600842271574581174410) (lf 1414163272303001626) (lf 1117020816129196200) (lf 123155906297886)) (node (lf 120407194820755) (lf 113813212455051) (lf 7852679221) (lf 120407194820755)) (node (lf 11879653543) (lf 132505178546321) (lf 3309861) (lf 11879653543))) (node (node (lf 756688309946753158) (lf 837769598330101906) (lf 6510338079) (lf 3309941)) (node (lf 12013723795) (lf 1532063) (lf 7584194667) (lf 1523770)) (node (lf 10551960965571011592206) (lf 7315529805) (lf 16712106216) (lf 10551960965571011592206)) (node (lf 58827831861259) (lf 1089990970819895442) (lf 3522871) (lf 58827831861259))) (node (node (lf 11476885643) (lf 30239992635415) (lf 15705358563) (lf 3539327)) (node (lf 12282159251) (lf 127007486189767) (lf 62129722695729) (lf 119860592590926)) (node (lf 86871888822416) (lf 12322848423588720590862) (lf 8658034801) (lf 86871888822416)) (node (lf 7315234859) (lf 14094483606) (lf 3342663) (lf 7315234859))) (node (node (lf 43432789794827) (lf 66524279136281) (lf 66528037642343) (lf 119856968712216)) (node (lf 32437539397651) (lf 7047159881) (lf 63228563054643) (lf 136355548954736)) (node (lf 10847144907794660253702) (lf 62127843418129) (lf 3211529) (lf 10847144907794660253702)) (node (lf 11879702699) (lf 121510733439179) (lf 3490139) (lf 11879702699)))) (node (node (node (lf 1543626759) (lf 63225878470707) (lf 123709890977949) (lf 3506539)) (node (lf 10035389090457605750792) (lf 846779546229620890) (lf 1630362445917470794) (lf 136350046027806)) (node (lf 6862900449933387776138) (lf 129207314800843) (lf 136905641320661) (lf 6862900449933387776138)) (node (lf 11879653513) (lf 1728595) (lf 3326247) (lf 11879653513))) (node (node (lf 1006739467) (lf 3825639475) (lf 1843297) (lf 3539321)) (node (lf 14161436819) (lf 102266796621982) (lf 7315742765) (lf 126456320278586)) (node (lf 1302683) (lf 14832738507) (lf 7852630109) (lf 1302683)) (node (lf 129204361732267) (lf 6241853525) (lf 3391803) (lf 129204361732267))) (node (node (lf 9887797121271134789642) (lf 1396146124410372118) (lf 57731273482279) (lf 1179664)) (node (lf 6715326495144419672198) (lf 15503843527) (lf 13577380161132188794928) (lf 131955220676686)) (node (lf 1417385) (lf 114363102478534) (lf 3187075) (lf 1417385)) (node (lf 15906218155) (lf 53332287332377) (lf 3408207) (lf 15906218155))) (node (node (lf 43433863536647) (lf 11511308765289616048152) (lf 66527500754985) (lf 102265050841116)) (node (lf 50029859659795) (lf 13490512009) (lf 1666395090623021106) (lf 50029859659795)) (node (lf 127005338427527) (lf 132505178595533) (lf 3522841) (lf 127005338427527)) (node (lf 1450033) (lf 120960977551514) (lf 3375457) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 11289920813158069854226) (lf 123709890863261) (lf 3457393)) (node (lf 1812111379) (lf 33539064438813) (lf 130307900334251) (lf 102266795671606)) (node (lf 10478164998020038606868) (lf 1053962173398221003) (lf 134706416484532) (lf 10478164998020038606868)) (node (lf 15637749897) (lf 16309199059) (lf 3522863) (lf 15637749897))) (node (node (lf 2885902347) (lf 7852236853) (lf 15101305041) (lf 3391869)) (node (lf 30238650343447) (lf 1745101) (lf 132507057873101) (lf 1687630)) (node (lf 10671595665) (lf 15906611405) (lf 1711438234930479164) (lf 10671595665)) (node (lf 129205167055019) (lf 14832804051) (lf 3350935) (lf 129205167055019))) (node (node (lf 918828892453707914) (lf 12416639127) (lf 1612345848116068390) (lf 126453501706256)) (node (lf 10330573028832560988180) (lf 1035941177416278150) (lf 132506990739664) (lf 126458870415456)) (node (lf 1368103) (lf 113813011087502) (lf 3293443) (lf 1368103)) (node (lf 15906218125) (lf 66526963769369) (lf 3539279) (lf 15906218125))) (node (node (lf 113810124972175) (lf 136901614280857) (lf 136905372803303) (lf 123155772080156)) (node (lf 50031738707987) (lf 1663051) (lf 133605898215603) (lf 50031738707987)) (node (lf 1035927981128999046) (lf 114912858284177) (lf 3408159) (lf 1035927981128999046)) (node (lf 132503030849709) (lf 53332555817037) (lf 3539297) (lf 132503030849709))))) (node (node (node (node (lf 141838208024582) (lf 797232803100295312) (lf 6510321741) (lf 3424615)) (node (lf 113811198697607) (lf 33539064422427) (lf 136905372803273) (lf 1294366)) (node (lf 120407060603027) (lf 12175328519691929477130) (lf 2007157) (lf 120407060603027)) (node (lf 7046766631) (lf 123709085556881) (lf 3178789) (lf 7046766631))) (node (node (lf 13355901063) (lf 133603213631667) (lf 1008927826794610844) (lf 3391859)) (node (lf 5570256915) (lf 103916332548268) (lf 1062978719843958954) (lf 128655075131446)) (node (lf 8117414155484147122316) (lf 5436448843) (lf 13872528070710125199416) (lf 8117414155484147122316)) (node (lf 32438747488267) (lf 14698569875) (lf 3424567) (lf 32438747488267))) (node (node (lf 10403045515) (lf 16443154581) (lf 194621209362531) (lf 3441023)) (node (lf 10268893319) (lf 1468216364308684806) (lf 131957301805228) (lf 1966192)) (node (lf 15100780697) (lf 43435743043599) (lf 1056889) (lf 15100780697)) (node (lf 1417261) (lf 14161600663) (lf 3293509) (lf 1417261))) (node (node (lf 43432789811215) (lf 1515577) (lf 127558852591782) (lf 86871619387416)) (node (lf 1269787) (lf 5973352521) (lf 1990771) (lf 131956831289446)) (node (lf 56628540203047) (lf 53331750412305) (lf 3514795) (lf 56628540203047)) (node (lf 1360113478899417102) (lf 12765570287955625000986) (lf 3359067) (lf 1360113478899417102)))) (node (node (node (lf 9799024774) (lf 63225610018867) (lf 105180088500219139439820828) (lf 3342697)) (node (lf 7600842271574581174406) (lf 1414163272302936090) (lf 1117024664621220008) (lf 126454441230366)) (node (lf 120407194820747) (lf 129207314784459) (lf 8121131093) (lf 120407194820747)) (node (lf 12416524455) (lf 132506252353681) (lf 3326245) (lf 12416524455))) (node (node (lf 900812294115631238) (lf 1089971177462849682) (lf 6376087631) (lf 3252619)) (node (lf 14161207443) (lf 1499311) (lf 62129722712141) (lf 113262180548666)) (node (lf 1288081172555055126) (lf 5436448781) (lf 16712106168) (lf 1288081172555055126)) (node (lf 10994520702001000833034) (lf 5973385299) (lf 3211577) (lf 10994520702001000833034))) (node (node (lf 13624369291) (lf 1396146674501828646) (lf 16242229475) (lf 86871082516496)) (node (lf 10671546503) (lf 113812943986823) (lf 62129454063665) (lf 123159127523406)) (node (lf 123155906789520) (lf 12322848423038629232654) (lf 8658034785) (lf 123155906789520)) (node (lf 4094042157) (lf 1622166) (lf 3162443) (lf 4094042157))) (node (node (lf 43433863536651) (lf 66524279119897) (lf 62129454243913) (lf 126454038577176)) (node (lf 32437539397643) (lf 5973286921) (lf 1666395641519816786) (lf 32437539397643)) (node (lf 10847144912192706764806) (lf 62128917192777) (lf 3326221) (lf 10847144912192706764806)) (node (lf 97318524510351) (lf 120960977617098) (lf 3539291) (lf 97318524510351)))) (node (node (node (lf 2617368583) (lf 63225610002451) (lf 121510733455517) (lf 3309933)) (node (lf 11879456911) (lf 1548349) (lf 1630362445917470762) (lf 100067235512366)) (node (lf 8043618172539877081226) (lf 120410416439435) (lf 136905641320629) (lf 8043618172539877081226)) (node (lf 15637815465) (lf 1522266157712302098) (lf 3309867) (lf 15637815465))) (node (node (lf 1812062219) (lf 4094074931) (lf 12987084341976450695256) (lf 3187075)) (node (lf 1237015) (lf 178126521466952) (lf 7584194637) (lf 128655343566906)) (node (lf 1302679) (lf 15906480331) (lf 7852630077) (lf 1302679)) (node (lf 102815948431499) (lf 7852466261) (lf 3440955) (lf 102815948431499))) (node (node (lf 95117487743115) (lf 12416639155) (lf 57731273252903) (lf 113259361976336)) (node (lf 1253401) (lf 13893165191) (lf 13577380161131920359472) (lf 123159932829786)) (node (lf 1482921) (lf 936862535504150670) (lf 3195139) (lf 1482921)) (node (lf 12685025453) (lf 66526426865689) (lf 3440975) (lf 12685025453))) (node (node (lf 43433863667727) (lf 136901614297269) (lf 66528037642281) (lf 1277980)) (node (lf 32437673615371) (lf 15638077641) (lf 134706483716307) (lf 32437673615371)) (node (lf 127005875298439) (lf 114912858316945) (lf 3244315) (lf 127005875298439)) (node (lf 62125695688749) (lf 120410617757850) (lf 3473761) (lf 62125695688749)))) (node (node (node (lf 13355786375) (lf 11289920815357093109778) (lf 1008927827197329612) (lf 3482023)) (node (lf 1812127763) (lf 4094124077) (lf 129207851638955) (lf 1490998)) (node (lf 10478164998020038606860) (lf 981897982156300426) (lf 136355885252788) (lf 10478164998020038606860)) (node (lf 1400875) (lf 14295916691) (lf 3162419) (lf 1400875))) (node (node (lf 5033385995) (lf 12416622771) (lf 15101296848) (lf 3416479)) (node (lf 30238650327059) (lf 14228750536) (lf 132507057873069) (lf 1785946)) (node (lf 15100797085) (lf 14832738445) (lf 1711438234930348092) (lf 15100797085)) (node (lf 129204361715851) (lf 16443416787) (lf 3547567) (lf 129204361715851))) (node (node (lf 1171471) (lf 12282388631) (lf 1612345298024710182) (lf 128652524994576)) (node (lf 10330573028832560988168) (lf 1646665) (lf 132506990739632) (lf 128657893703776)) (node (lf 30239724216359) (lf 1712209) (lf 3326211) (lf 30239724216359)) (node (lf 1433647) (lf 66526426767385) (lf 3162451) (lf 1433647))) (node (node (lf 113811198713999) (lf 136901614182553) (lf 132506789404873) (lf 126454307012636)) (node (lf 85231410240267290920763402) (lf 58829979639883) (lf 134156727894226) (lf 85231410240267290920763402)) (node (lf 1384489) (lf 132506252353743) (lf 3440927) (lf 1384489)) (node (lf 132503030849705) (lf 6510321755) (lf 3162467) (lf 132503030849705))))) (node (node (node (node (lf 1138823) (lf 1080961228892078224) (lf 53332555702301) (lf 3457383)) (node (lf 113811198828687) (lf 32439015923739) (lf 136905372803241) (lf 113260301500446)) (node (lf 102814874558603) (lf 120410416455883) (lf 8121131123) (lf 102814874558603)) (node (lf 7046832169) (lf 132505178579089) (lf 3195173) (lf 7046832169))) (node (node (lf 13356032135) (lf 133602945163411) (lf 6510338139) (lf 3424627)) (node (lf 5570453523) (lf 1532087) (lf 129207784521898) (lf 131953610063926)) (node (lf 1302559) (lf 6241755211) (lf 13872528070710125068344) (lf 1302559)) (node (lf 58827831894059) (lf 16309182611) (lf 3473719) (lf 58827831894059))) (node (node (lf 11476787339) (lf 1499191) (lf 194621209395299) (lf 3473791)) (node (lf 12282175639) (lf 1468229558448218118) (lf 1974385) (lf 1982578)) (node (lf 15100780689) (lf 12322848423588720623686) (lf 1056881) (lf 15100780689)) (node (lf 3288703019) (lf 1720518) (lf 3342661) (lf 3288703019))) (node (node (lf 43433863553039) (lf 66524279136309) (lf 127008761233574) (lf 102264782405656)) (node (lf 32437673631771) (lf 7047094345) (lf 64329148555315) (lf 136354877866086)) (node (lf 56628003266567) (lf 62127843434513) (lf 3547567) (lf 56628003266567)) (node (lf 1360113478899384334) (lf 12765570287955624935450) (lf 3391835) (lf 1360113478899384334)))) (node (node (node (lf 1105927) (lf 63225878454323) (lf 123709890978005) (lf 3391851)) (node (lf 44533509398543) (lf 1414162721943142426) (lf 1925227) (lf 128653464518686)) (node (lf 120409073868947) (lf 120410282221707) (lf 8121131061) (lf 120409073868947)) (node (lf 15637749927) (lf 8265082710607389065360) (lf 3211559) (lf 15637749927))) (node (node (lf 900812294652502150) (lf 1089973376486105234) (lf 6376087583) (lf 3375481)) (node (lf 12013756563) (lf 1499295) (lf 62129722712109) (lf 119859250413626)) (node (lf 1288081172555055118) (lf 7315628109) (lf 136905574121656) (lf 1288081172555055118)) (node (lf 10994736874783114616842) (lf 6241820755) (lf 3277113) (lf 10994736874783114616842))) (node (node (lf 13624500363) (lf 1396146674501828630) (lf 16242262243) (lf 100065222246416)) (node (lf 12282224791) (lf 15503794375) (lf 13577380161132188991568) (lf 126457662455886)) (node (lf 123155906756752) (lf 114912858300615) (lf 8657969249) (lf 123155906756752)) (node (lf 7315365933) (lf 14094483606) (lf 3342667) (lf 7315365933))) (node (node (lf 25840603750407) (lf 66524279021593) (lf 62129454243881) (lf 86871887822876)) (node (lf 50031738724379) (lf 14027399367) (lf 1666395641519816754) (lf 50031738724379)) (node (lf 127005338443943) (lf 62128917192721) (lf 3490065) (lf 127005338443943)) (node (lf 11745452199) (lf 990912328639266970) (lf 3244381) (lf 11745452199)))) (node (node (node (lf 4764852231) (lf 63225878437907) (lf 121510733389981) (lf 3285391)) (node (lf 7674638247921714299016) (lf 33539064504349) (lf 1630362445917274154) (lf 1425454)) (node (lf 1286173) (lf 129206509461643) (lf 134706483601589) (lf 1286173)) (node (lf 12416524425) (lf 1522279351851835410) (lf 3359023) (lf 12416524425))) (node (node (lf 2885804043) (lf 7852171315) (lf 12987084341976450695248) (lf 3219847)) (node (lf 17044108140563) (lf 1679561) (lf 7584194605) (lf 131953878499386)) (node (lf 1302671) (lf 14832771277) (lf 7315628093) (lf 1302671)) (node (lf 129205167038635) (lf 6241820693) (lf 3506491) (lf 129205167038635))) (node (node (lf 95118293049483) (lf 101717107957911) (lf 1612345848116297798) (lf 119856431841296)) (node (lf 48929945346057) (lf 127007486173319) (lf 132507057856721) (lf 131956025983066)) (node (lf 1482925) (lf 114363102478478) (lf 3227907) (lf 1482925)) (node (lf 15906250925) (lf 66526963769417) (lf 3457359) (lf 15906250925))) (node (node (lf 113809185431691) (lf 136901614297257) (lf 13282160193960348811304) (lf 113260167282716)) (node (lf 50029859659787) (lf 15638012041) (lf 134706483716275) (lf 50029859659787)) (node (lf 819750800968704134) (lf 123709085573321) (lf 3490077) (lf 819750800968704134)) (node (lf 62125695688745) (lf 1810525) (lf 3490145) (lf 62125695688745)))) (node (node (node (lf 10134610055) (lf 133602945179827) (lf 1008927827197329564) (lf 3506545)) (node (lf 3422740499) (lf 4094124061) (lf 129758144512202) (lf 113261912113206)) (node (lf 14832345243) (lf 1053955576194228362) (lf 2039929) (lf 14832345243)) (node (lf 32438747504683) (lf 133605361361107) (lf 3277107) (lf 32438747504683))) (node (node (lf 5033517067) (lf 16443154611) (lf 1859683) (lf 3359103)) (node (lf 30238650327047) (lf 1630279) (lf 130307900154029) (lf 1835104)) (node (lf 15100797081) (lf 1695823) (lf 1711438234393477180) (lf 15100797081)) (node (lf 129205167022219) (lf 14295916693) (lf 3178821) (lf 129205167022219))) (node (node (lf 17043571204103) (lf 100617327796375) (lf 128108608643271) (lf 131951059927056)) (node (lf 10268893333) (lf 5436416071) (lf 132506990543024) (lf 131956428636256)) (node (lf 56628003282983) (lf 53331750412365) (lf 3350935) (lf 56628003282983)) (node (lf 26941189349391) (lf 1794139) (lf 3277139) (lf 26941189349391))) (node (node (lf 113810124955787) (lf 833265998702641304) (lf 132506789404841) (lf 136349911810076)) (node (lf 85232590957988797898440714) (lf 50033081278475) (lf 134156727894194) (lf 85232590957988797898440714)) (node (lf 3288670247) (lf 123709085573265) (lf 3473695) (lf 3288670247)) (node (lf 132503030849681) (lf 6241869853) (lf 3260771) (lf 132503030849681))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 6510321693) (lf 3178857)) (node (lf 6420178585566483398790) (lf 1414163272303001642) (lf 1080992019110232232) (lf 119857371365406)) (node (lf 120407060603019) (lf 129206509478091) (lf 7852679253) (lf 120407060603019)) (node (lf 7046897705) (lf 132506252353737) (lf 3260709) (lf 7046897705))) (node (node (lf 9740205152083657170950) (lf 133603213598867) (lf 6510338127) (lf 3277173)) (node (lf 10403111059) (lf 1532079) (lf 1941613) (lf 136351656640566)) (node (lf 17044242358287) (lf 6241787981) (lf 13872528070709319761976) (lf 17044242358287)) (node (lf 58827026554891) (lf 133605361344659) (lf 3506487) (lf 58827026554891))) (node (node (lf 13624270987) (lf 31339772698647) (lf 133606435250403) (lf 3506559)) (node (lf 10671546515) (lf 13893181639) (lf 62129722695761) (lf 2031736)) (node (lf 15100747921) (lf 12322848423588720623630) (lf 1056865) (lf 15100747921)) (node (lf 4094009387) (lf 1720470) (lf 3211591) (lf 4094009387))) (node (node (lf 25840603750411) (lf 66524279136297) (lf 1908841) (lf 1245208)) (node (lf 50029859676187) (lf 5436416009) (lf 64329148424243) (lf 131957099724906)) (node (lf 56628540137479) (lf 62128917192781) (lf 3383707) (lf 56628540137479)) (node (lf 1360112928808026126) (lf 12765570287405265141786) (lf 3473755) (lf 1360112928808026126)))) (node (node (node (lf 2617319431) (lf 32439284424723) (lf 123709890977997) (lf 3457387)) (node (lf 10035389090457605750796) (lf 12550824107) (lf 59930564976683) (lf 131951999451166)) (node (lf 120409073868939) (lf 129206375243915) (lf 13724918087124272185396) (lf 120409073868939)) (node (lf 12416589993) (lf 8855446076609772716176) (lf 3309863) (lf 12416589993))) (node (node (lf 1138699) (lf 1482805) (lf 6375989279) (lf 3449251)) (node (lf 14161240211) (lf 1433759) (lf 7315742797) (lf 123157785346106)) (node (lf 1288081172555022350) (lf 14027432139) (lf 16712007864) (lf 1288081172555022350)) (node (lf 10994736881380184383498) (lf 7852433491) (lf 3359035) (lf 10994736881380184383498))) (node (node (lf 7453250302387237781643) (lf 1396146674501730326) (lf 1892455) (lf 102264245534736)) (node (lf 12282159239) (lf 13490512007) (lf 13577380161132188991536) (lf 128656685744206)) (node (lf 160532187676712) (lf 114912858267791) (lf 3162371) (lf 160532187676712)) (node (lf 11879686315) (lf 66526963769429) (lf 3359055) (lf 11879686315))) (node (node (lf 43432789794823) (lf 11511025036863824265240) (lf 66527500755017) (lf 100066027552796)) (node (lf 32437673615379) (lf 15638012103) (lf 1666395641519685682) (lf 32437673615379)) (node (lf 127005875314855) (lf 123709085573325) (lf 3522833) (lf 127005875314855)) (node (lf 792729753094504590) (lf 120960977617050) (lf 3318163) (lf 792729753094504590)))) (node (node (node (lf 2617434119) (lf 11289668611578937106450) (lf 123709890928797) (lf 3375473)) (node (lf 1543675923) (lf 4094124085) (lf 1630361895557480490) (lf 123156980039726)) (node (lf 51129237069837) (lf 129207314768011) (lf 136905641074869) (lf 51129237069837)) (node (lf 15637881001) (lf 14698586323) (lf 3457327) (lf 15637881001))) (node (node (lf 5033287691) (lf 4094107701) (lf 12987084341976450662480) (lf 3375485)) (node (lf 17044108140551) (lf 1745097) (lf 13429734148749316948012) (lf 136351925076026)) (node (lf 10671595673) (lf 15906513101) (lf 1711438234930479196) (lf 10671595673)) (node (lf 129204227498123) (lf 7852433429) (lf 3522875) (lf 129204227498123))) (node (node (lf 918828891648401546) (lf 12416639143) (lf 1612345848116297766) (lf 123154966773776)) (node (lf 48932092846103) (lf 15503777927) (lf 132507057660081) (lf 136354072559706)) (node (lf 12081004712) (lf 114363102445710) (lf 3260675) (lf 12081004712)) (node (lf 15906349229) (lf 53332287234073) (lf 3490127) (lf 15906349229))) (node (node (lf 113809185431687) (lf 136901614297241) (lf 13282196226605859799080) (lf 119857237147676)) (node (lf 50031738740763) (lf 1044949476249747592) (lf 134706483585203) (lf 50031738740763)) (node (lf 1035923583082487942) (lf 132505178595529) (lf 3359007) (lf 1035923583082487942)) (node (lf 62125695688721) (lf 53332555817045) (lf 3514795) (lf 62125695688721)))) (node (node (node (lf 13355835527) (lf 133603213615283) (lf 1008927827197264028) (lf 3539313)) (node (lf 5570224147) (lf 103916399665309) (lf 129758144512170) (lf 123157516910646)) (node (lf 14832345229) (lf 1053962173263995018) (lf 66527500640313) (lf 14832345229)) (node (lf 58827026571307) (lf 133604958691475) (lf 3309875) (lf 58827026571307))) (node (node (lf 11476770955) (lf 16443187381) (lf 63229100089443) (lf 3383707)) (node (lf 10268893331) (lf 56630151028807) (lf 132507057627309) (lf 1884262)) (node (lf 15100797073) (lf 44535523139599) (lf 1056863) (lf 15100797073)) (node (lf 837765199746654346) (lf 16443482325) (lf 3227973) (lf 837765199746654346))) (node (node (lf 25839664226311) (lf 12282290327) (lf 127558852821190) (lf 136349106503696)) (node (lf 12416393367) (lf 5973286983) (lf 132506722107568) (lf 136354475212896)) (node (lf 56628540153895) (lf 53331750412361) (lf 3449251) (lf 56628540153895)) (node (lf 25841409253391) (lf 51133398278171) (lf 3293523) (lf 25841409253391))) (node (node (lf 113811198697611) (lf 1531963) (lf 136904835915977) (lf 100066161770526)) (node (lf 120407194837147) (lf 58829174300683) (lf 134156727763122) (lf 120407194837147)) (node (lf 3825541159) (lf 132505178595473) (lf 3490079) (lf 3825541159)) (node (lf 132503030833297) (lf 6510321749) (lf 3309923) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a5a375c3a10789 0x1a5234bc65703ee 0xd12376c65103ee 0xd52377c361084e) (w 0x1152378c35905da 0x1bb426946f3857a 0x15de31f85768deb 0xd5237bc0f70255)) (q (w 0x111c22f46f986e6 0x1bf631f85948df7 0x17c237fc4690a41 0x191c2a047018aee) (w 0x15fc381c5630c8f 0x1502383c12f0e0b 0x18b4384c5670c7a 0x17c431f863c8e17))) (q (q (w 0x1c3e21b870d8a82 0x192a2d7c63f0b5d 0x1622388c68f06da 0xacc0a785c30bde) (w 0x1c5638585248e27 0x116c38bc5610c09 0x1c6e38586fe8e33 0xfaa38ec31107d5)) (q (w 0x741ab471f8742 0xaec184800a8e43 0xaea184c2c705a6 0x16021b9c37306f2) (w 0x3dc09683798aca 0x15b22c0c5410c92 0x187630e856d8bee 0x1272391c16303c1)))) (q (q (q (w 0x1bf430b472589e6 0x165c30d857c8dfb 0x1ca615e83568e4f 0xf2a395c36d086d) (w 0x3dc096472d8186 0x1bd623486f48e5f 0x2a398c1a503c5 0x18cc2cd4733844e)) (q (w 0x166e0a782190b06 0x150c28682970a71 0x7d423984ce8e6b 0x1cde17683ca88e7) (w 0x4b239cc3710575 0x2e4097473b8e4e 0x1cfe11d82288e7b 0x7923a0c1430d79))) (q (q (w 0x4bc2be85610b2e 0x17b431585be8e87 0x18da205c40b0566 0x17dc2fa45bf8ace) (w 0x17d630d85d48bdb 0x168a2ebc5f70bad 0x1c0421a455f8abe 0x17c431f85e28b47)) (q (w 0x1c062b185b48bc7 0x15e43a2c63b0b61 0x1c0638085e88e8f 0xd423a4c3750575) (w 0x103c3a4474b85a2 0x190e32185408e93 0x165a3a6c3130d71 0x98c127474f8ac2))))) (q (q (q (q (w 0x1d4e02583ea8ea3 0x1ae43aac36f0575 0x424085800a8eaf 0x1d6610382888213) (w 0x15ea3adc5630b4d 0x1d6c128475d8abe 0x186c322475b8afe 0x7942cbc5410b2e)) (q (w 0x16662b285988ebf 0x15fa3b0c63b0c71 0x18d42c245638ac6 0xaca2bfc14f0b56) (w 0x15742c547638b7a 0xc4c1f8455d829e 0x1d9605583ee8b17 0x1a243b3c70d0869))) (q (q (w 0x1dae1d183c68ed3 0x1db635c807d0015 0x16820dcc1b90941 0x111c24f476f8e8a) (w 0x173e31f85ce8ee3 0x18ec2f247738be2 0x1dde2a186c68eeb 0xd243bcc5f50af9)) (q (w 0x151c2a186de8ef7 0x38605f80e08efb 0xd5c1a88047010d 0x1e0618983ea8eff) (w 0x1a323c1c46908b1 0xe6c1e34785887e 0x1a2c072867a8737 0x158430c467b8d62)))) (q (q (q (w 0x19e41fe86d28f0f 0x1e2e19b84c28f13 0xa2a3c6c2d506ad 0x18923c7c29d034a) (w 0x16ce2d986258c5e 0x16823c8c18f0405 0x18823c9c6230c76 0x31c00545bf8b7e)) (q (w 0x18cc2a747958196 0x53c00185830f2f 0x1e6e0cf81a70f33 0x1a423cec3d90a49) (w 0x18ec311479f8a0a 0x1e860d281e68c47 0x153e2a8854f0005 0x13ba2a8c02306ad))) (q (q (w 0xddc15d47a38a0a 0x15962b285b68f4b 0x1e722dbc5050a75 0x58c22d479d84d2) (w 0x1ea61fa85368f4f 0x12922b0c5610b49 0xd623d5c0490096 0x11c25247ad8622)) (q (w 0x7dc26947af808a 0x1dbc14347b186da 0x183e30d860e8edf 0x18322b0c5610c09) (w 0xddc1ab46058c76 0x1ece2b282868c1b 0x176a37ec6fd03c5 0x1ed62de85db8c66)))))) (q (q (q (q (q (w 0x1d222e5c6330b95 0xdec21d4749881a 0x1ee618883f28f6f 0x134c36384670a51) (w 0x9a436346f58dea 0x1ef625484d08f77 0xf2a3dfc2ad0d05 0xd341e547c1858e)) (q (w 0xf1c15d83b90876 0xe841f947c38f82 0x180e31786028f8b 0x1d5a317c2d106b1) (w 0xaea3abc6b906ea 0x103c1f547c7881e 0x1f2e06483c68f93 0x1ae23e6c29d0ce5))) (q (q (w 0xb1c1a847cf8f82 0x1f4e35c87570fa3 0x1db635c80810ed9 0x140c28285290d8d) (w 0x1f5e19883ee8fab 0x1f6635c875706ad 0x1aea3edc2f30875 0x1d3621284270e9a)) (q (w 0x1222102c1550409 0x1f7626c84dd0326 0xaea3efc2d30799 0x10ec1e5832f05da) (w 0xf1c1cb83e90fc3 0x109c21586bd0d76 0xe8c18483ca8fc7 0x1f8c35c83c7072e)))) (q (q (q (w 0xae419887e08613 0x1aec21286bd0f86 0xc263f186b90612 0x1aec34183a30ed9) (w 0x1b023f0c4250852 0x4c41f847e3894a 0x1f9e0d286a88fcb 0x14623f4c3b90575)) (q (w 0x1fae294852f047e 0x1f3e341842f0f9d 0x2c3f6c0af078d 0xc241aa801f0086) (w 0x10343e347ef8796 0xb3c3f8c43b0f8f 0x1ae421786830212 0x1fbe35d83cb0fde))) (q (q (w 0x8443f9c2ad0d35 0x18dc2b3862109de 0x188629f829d0a76 0x18843fac2a90d51) (w 0xf1c36283910faa 0x19cc1fa83090f8a 0x1f3c1e582ef0822 0x1886206840f0576)) (q (w 0x1aea09ac13506a9 0x1fbc1f887ef0c42 0x4d2310c3090d76 0x1a0c21586b90612) (w 0x1bd209ac621085a 0x1f8a29fc6ed0a7e 0x16540f0819b034a 0x1a6c30b81630ace))))) (q (q (q (q (w 0x14fc35486950dda 0x112c15482af055a 0xf1c35f83990776 0x1d5c1ad830905a2) (w 0xdec361837d0796 0x1aea29fc1350d72 0xc2429f842b0fca 0x1d5c1cb83c68a7f)) (q (w 0x1a0c216842f0d76 0x4d421c81350a7e 0xcd43f483c6826b 0xfca29fc2c707e2) (w 0x42429f83550fc2 0xc24214868305a6 0x109c35c84250d76 0x4d609a83cb0d7a))) (q (q (w 0x1d3403e83c306b1 0x1ae421486830f2a 0xfcc09a86bd084e 0x1a0c3ca874d0216) (w 0xc2609a86bd0852 0xb1c1e283e90fa5 0x103c20682bb067a 0x10fc36043e98612)) (q (w 0x4cc341453f8d7e 0x165635c842f0acf 0xf121f4c13507d2 0x1886053800b0046) (w 0x1bd61f4813507de 0x1bd43a983e907dd 0x1d5c1a946f587d2 0x10c341842f0d72)))) (q (q (q (w 0x16523a6c04b0216 0xc243a683f10626 0xe5c09a83c307d2 0x10bc3ec43e98dea) (w 0x1e540058683003a 0xf0c055839707d2 0xc2609a83090dea 0x4d609a842d0acd)) (q (w 0xfa622c8561049d 0x4d618481350d75 0x121a184c4670a5d 0x121e294852b032e) (w 0x1d522b0c2af0d29 0x1bf4268459586ea 0x1bf61bd83508deb 0xacc00187970b79))) (q (q (w 0x82410787988b7b 0x1d4e1c382ba8e9b 0x107620e82b9083d 0x13ea20fc3a1078d) (w 0xc441a84755877e 0x14a40cb852a8f2f 0x1a4c030864c832f 0x1f3e3eb83f28d27)) (q (w 0x15e2111c2230a01 0x141438a47d38c76 0x1c3638684328e2b 0xf843eac7750c81) (w 0xbb423147d78a82 0x111c27d47d985e6 0x1d1e3a3828a8fc3 0xfbc1f5804b0639))))))) (q (q (q (q (q (q (w 0x9343ae812e8fc7 0x1f9619c84c08ebb 0xa1624b828509e1 0xb23f7c4a90921) (w 0x6e0ca801b05e2 0x17920cac47909bd 0x19142a042f18fa6 0x1d4a30dc61b0bcb)) (q (w 0x39c1f246458702 0x7543f2475385f6 0x17a23e9c4df09b2 0x39409547038e06) (w 0xaec1cb831a8fcb 0x1fe616883cc8fef 0x13323fdc3fb07c9 0x4aa3fec46b06d6))) (q (q (w 0x18c38347058e0a 0x200625d81568fff 0x1182401c3610999 0x10da402c16f08fa) (w 0xfec386480786be 0x202e07b87049013 0x1902406c6410a81 0x18e62a086390c76)) (q (w 0x171415946418a6e 0x203e06f827c8b8b 0x186226ac4d50a51 0x10d230cc4cd0c36) (w 0x18f631e863f0be2 0x6fa31fc2d90789 0x1922408c2290012 0x204e2a0828d0aca)))) (q (q (q (w 0x16a231dc63b1019 0x51c04345a98b76 0xf1401183c6902b 0xd5400f8350902f) (w 0x206e00e83589033 0x18fa40ec29d0511 0xd8421a463f902e 0x208615e83c4903f)) (q (w 0x208e19b83390875 0xbe425248258576 0x11840c5852e904f 0x94c27e418b8902) (w 0xb5616a846484a7 0xa2c2d8c63b0b61 0x20a623c85288c77 0xa32404c4251011))) (q (q (w 0xaf41e4482b81ee 0x1f2618587c88793 0xaca416c0f707c9 0x10b42a045c38b86) (w 0x20c621e84fa905f 0x13ec280823d0a35 0x149e38585269067 0x115422d818308ed)) (q (w 0xd1c3b984348e17 0xaca41ac36300c6 0x17dc2f447b58f6a 0x20de08783f28bd3) (w 0xa222eac61b0ba9 0x13418d45b18b62 0x20ba30dc49f093a 0xf8a31ec3fb0c7a))))) (q (q (q (q (w 0x1c723eac5410faa 0x205c005440d881a 0x20e6197843a905f 0xb441e2483b8662) (w 0x20fe23c84d8907b 0x4b2420c0630259 0x1bfa3bdc0630ef6 0x10a439e46ff8a92)) (q (w 0x210e05f839a8e7b 0x1bda3cec54b0f39 0x10943fd46f7885a 0x1cae2a6872a8ff7) (w 0x1dea239c54908e5 0x10a431e477b885e 0x15662ac80028c7b 0xa2adc55b0005))) (q (q (w 0x155400145538aa6 0xe2ab80028aab 0x53a2abc583029d 0x161c0a745838b0a) (w 0x53e2c4814e8b0b 0x1502159c5c10565 0x17dc2ba45418c92 0x15be2dd856e8aeb)) (q (w 0x17ea2b8c5bb0ae1 0x18d42a945878c66 0x160e31a85828aa7 0x17f22aac62b0aa9) (w 0x185400145898c2a 0x161630a85848007 0x177a159c6150565 0x17bc2ac45bb8bde)))) (q (q (q (w 0x17062f785c28ab3 0x16422b5c5b90ad5 0x16e42ad45918b72 0x16e62a388088ab7) (w 0x13322e1c5470c79 0x122426f45df8952 0x122626081d502a2 0x3b440e45ef8fba)) (q (w 0x95612a873e8bef 0x13722fdc2fb0fad 0x11c438945fd8672 0x2cc1e3461588de) (w 0x18ce2ac859e8c57 0x18d6207883907d5 0xa2231ec30d07e1 0xe8431a464981ca))) (q (q (w 0x1d561dc87548c6b 0x1f5e27e83bb0a01 0x136426f81d50981 0x207628888289013) (w 0x20c241cc3fd0ea5 0x1c0c3a948318722 0x211e1c884fe908b 0xfba424c4790fa5)) (q (w 0xb5c1e6484b8722 0x213e2fa834a909b 0x14ec2fb84e707c5 0x21460e884c289cf) (w 0xf2a429c49d094a 0x170430948558166 0xf1a0e6c1cd096e 0xaf43d644b78c42)))))) (q (q (q (q (q (w 0x188618888528c27 0x139a42bc391078d 0xf8a273c3fd01da 0xf3242cc0e707fa) (w 0x1ed41ca401f803e 0x1ed606083c6879b 0xf2c1e280ab0751 0xb3423d845e90b7)) (q (w 0x217e09983c690bb 0xe52430c2cd08bd 0x111c42e43958bba 0xbbc17684d88bbb) (w 0x219616b872c90c7 0x1272433c4471065 0x3141e54869888e 0x21b61b0870e90d7))) (q (q (w 0x12de1f78317096d 0x21be25c830b0939 0xd241a280370605 0x21ce1b0843690e3) (w 0x2a426c0cf1099 0x157430548758746 0x21e616683c490ef 0x11ec1e3825f08c5)) (q (w 0x1d54419487b859a 0x21fe18b83f090fb 0x220623282ef08c1 0x10ca120c2410a35) (w 0xcc430d4883880e 0xf2a442c44710d2 0x168c095488785ae 0x222605f800a8b47)))) (q (q (q (w 0x38c3ac488b8186 0x13323acc3ef09fe 0x11ec404488d8966 0x2cc42b488f856a) (w 0x224e1c884ee9123 0x225620a84130575 0x1274252833910a1 0x32e065888690a3)) (q (w 0x118422f802502e9 0x226616683ca912f 0x11e441483bb0fd5 0x14bc12b88969137) (w 0x127212bc4610316 0x120c15d489d8972 0x12f402481be913f 0x2182450c49d094a))) (q (q (w 0x33c443486188fe 0x22961df87ea9147 0x1faa453c4791052 0x18fa454c2b70906) (w 0x12e426c48ab8fd2 0x22be28c852a915b 0x35604880d5025d 0x982458c10307dd)) (q (w 0x13aa459c263040e 0x116245ac6430c4a 0x22e629488b788ce 0x80a13ac2750a5d) (w 0x10f424f48bb839e 0x22b632288ac917b 0x4aa45fc3a70a01 0xccc1f548c18172))))) (q (q (q (q (w 0xcd415d48c38672 0x177e1b085de918b 0x231e289821f09fd 0x2182251c43d0945) (w 0x111c12b48c9888e 0x139e14e84e684af 0xf2a465c1d1037d 0x2a390c2d30e42)) (q (w 0xc0203bc07700ea 0x1c72180c7630b96 0xfc22e5c3bf0776 0x82c27648cd912a) (w 0xb1c42d48cf8a12 0x1141aa48d1856e 0x235618a84a511a7 0x115a44ec3071139))) (q (q (w 0xd520afc47102be 0x18a428748d785f2 0x18a611c83b30b82 0x1f2a46cc31506a9) (w 0x144427d47cb874a 0x18a429b48db8732 0xc1c37c46298a7a 0x237619984d88df3)) (q (w 0x20223d2c3710f49 0xaec1bb88df8906 0x238e1bb87d091c3 0x95a472c3a5078d) (w 0x63c26f425788f2 0x1226199848891cf 0x1f7246ec8dd1011 0xcc43f444898912)))) (q (q (q (w 0x85e2ce82168fd3 0xc1422a84671011 0x16761ab8355057a 0xb52474c1a9092d) (w 0xe9c458417382e6 0xf2c055883c85ab 0x62423148b185a2 0x120413d852e91d7)) (q (w 0x23b619b82ba8903 0xa2a477c46909a5 0xb1c1e247018e02 0x23ce055800a91e3) (w 0xb4c1e548f58042 0x23e61ec85b891ef 0x14f247dc4470949 0xf6438648fd853a))) (q (q (w 0x3bc079855a91ff 0x3c407a85589203 0x106420b82ba9207 0xd62483c43b120b) (w 0x2bc1f5490980fe 0x5b4230490b87e2 0x243e197831e921b 0x87e10f851309f9)) (q (w 0x1e3a418c8310fdd 0x10b4096491181da 0x29c1e3491381ce 0x324067800a922b) (w 0x22964528528922f 0x2a48ac91507dd 0x2a041c07f0106 0x140c29649198e42)))))))) (q (q (q (q (q (q (q (w 0x13ac3c9824e9237 0x14a4297850304c6 0xd4447187388f27 0x24760e884c08e73) (w 0x2a48fc32f0719 0xee446249218152 0xbb4462c3f307e2 0x249611e82289247)) (q (w 0xd5a493c50109f6 0x12c429c490f921e 0x24ae1d085009253 0xe8427d823d0a01) (w 0x24b41148500925b 0xc741f6492f8742 0x11940c681749263 0xce4261418d88be))) (q (q (w 0x1294465849c9267 0x24d616884649197 0x248e1ac892306a9 0x63249bc2cd0575) (w 0xc44252493985a2 0x5940ae87989277 0x16ce2d984ee927b 0x24fe17c84a70941)) (q (w 0x13ba1c7c335071d 0x16640f049418c46 0x2516108824a9287 0x98c134852f0dc9) (w 0x1b9616883ca84d3 0x235a4a3c2ef0795 0x58c36c48d786b6 0xb2e165860c8db3)))) (q (q (q (w 0xddc40482ef06ad 0x183623c846086ef 0xa5e1048297050d 0x1362040c0810f19) (w 0xccc252478d8906 0x1cc3254949893e 0x184329494b80ca 0x134a4a5c94b0d0a)) (q (w 0x165c0f3494d86ca 0x253e03987068b2f 0x1aea3afc1630ebd 0x1b6434f49518b72) (w 0x21ce2a688728db3 0x1aac34280e50ce9 0x19e607286788ceb 0x13324a9c4bb093d))) (q (q (w 0x236c15d49558a8a 0x55c39f81b51292 0x2c40cb852b0476 0x251a39fc4fd09f6) (w 0x14ac11d873f101e 0x8ee27e8529032e 0x1cfe21d811d0841 0x1ae24abc361068d)) (q (w 0x1336266895986c2 0x1502401c54d1005 0x1cc34147b38f66 0x15642c9495b8d72) (w 0x13020d5c1ab12bb 0x130626d84df066e 0x11824afc44708c9 0xdb43684961888e))))) (q (q (q (q (w 0xf64330496386c6 0xf6433446618cfa 0x191426f46698dae 0x173e2e783468daf) (w 0x25962ae86010885 0xc761f987cf0639 0xf8415e884f0bcd 0xfec20386768bcf)) (q (w 0x259e21f86a0909f 0x211a4b4c0470f89 0xadc21048478a06 0x213c3c4496b856a) (w 0x25b6254868c8f13 0x25be1e3881701a1 0x25c618b810707e1 0x3e175800f004d))) (q (q (w 0x10ea013c2b90719 0x11a4267438d8eaa 0x7fc100815692e7 0xadc322888e92eb) (w 0x136e23c84da911f 0x4424bbc45d0789 0x121447349798096 0x25ee322843a91cf)) (q (w 0xaea4bec2fb07c9 0x1c16c43898712 0x186216cc3a910b6 0x8ea30cc5450952) (w 0x124a129c44704a6 0xfec343497f834a 0x260e05483c69303 0x8ea4c2c3a50015)))) (q (q (q (w 0x24da4c3c4fd043a 0x11fc15d49899292 0x262e12f83ca88ff 0xd524c6c31106a9) (w 0x1af24c7c37d00f6 0x1c642f249918a8e 0xbcc2454719887e 0x13dc058822c9327)) (q (w 0x16fc29c40b1847a 0xf14177863e845b 0xdec1c5894a8b7f 0x2a412d8924932b) (w 0x1f5c1cc83c709f6 0xdde15a8376924b 0x14ba260c4850981 0x1a724cbc3c505de))) (q (q (w 0x604007499980e6 0x606216882c801f 0x16da3dec5450f79 0x10ac3a945b78a86) (w 0x20b621688588ea7 0x20e2420c42f1081 0x10b439748398856 0x1cbe2a6881e885b)) (q (w 0x13022efc54d0bbd 0x152438d44c182a2 0x1c562a187148e37 0x21ca266c54d0999) (w 0x14045481f884e 0x15343fe40898112 0x1ff621389568117 0x17ea397c4270e5d)))))) (q (q (q (q (q (w 0x146c27e45fb8856 0x7400f48598fae 0x140038110803f 0x21ce21f84568223) (w 0x19ca4abc3111245 0x2204245499b8276 0x16ac137499d88c2 0x1340df45ab8b06)) (q (w 0x1b2a4cfc49f093a 0x130a4d0c65706ca 0xf9a4d1c49f1292 0xbec24b49a585f6) (w 0xb617a802c934f 0x1c4a17ac07b0129 0x11a44a6426d84da 0x187630e80908e27))) (q (q (w 0x1a9a4a6c3bb0a31 0x11a429149a98a0a 0x26b61d084fa9357 0x20da4d7c3a1102d) (w 0xd943de4837862e 0x268c0ea849e9363 0x26d60fb864a9367 0x18e62a186390b6d)) (q (w 0x18dc1f188470a75 0x211e32387090bd2 0x13b24dbc2110499 0x16cc146422d845a) (w 0xfc41f580e30722 0x16060318580851b 0x10b42d9c0e50ced 0x11e444b49b9825a)))) (q (q (q (w 0x16ce07b85b29377 0x1d9a1f4c16307d1 0x152c47f49bd8a96 0x23fe09a86af0cca) (w 0x19b24dfc54b0e1d 0x19c24e0c0ed01ee 0x58c4a249c381ce 0x250e4a18540938b)) (q (w 0x137a4e3c0610859 0xbbc37549c986fe 0x2c18985be9397 0x1bac27f845d0152) (w 0xaec1df8755135e 0x1f3c20f87c51396 0x17924e5c3a107de 0x39446049cd8a8a))) (q (q (w 0x273e49083c69183 0x3424e8c19b03c1 0x24002827904e6 0x2756039812e93a7) (w 0x1b824ebc6ed0d85 0x79439886a302c6 0x2766254897e8dc3 0x1702380c70107c9)) (q (w 0xd9c44645c187fe 0x70e0e189a2911b 0x276e20183ff0b89 0x201a4eec3170949) (w 0x100c2e0480787aa 0x277e2ff84428b83 0x15720b4c01702d1 0x9942ae49e1833a))))) (q (q (q (q (w 0x279625a89e384ce 0xd5a4f3c0a30799 0x183c24949e980b6 0x27b61fd843493d7) (w 0x20624f7c3111215 0xc4c1aa48198622 0x3cc2a749f180ea 0x12a44f589cc93e7)) (q (w 0x12e418384a093eb 0x12e418584a093ef 0x14f424783e493f3 0x27ee40e8644891f) (w 0x27b62a2836d13d9 0x16f24fec0bd0a9d 0xedc04b801105c6 0x10d429d832b0062))) (q (q (w 0x464096812b0866 0x158c2f686370236 0xa242da85af0aea 0x10a414e80e5080e) (w 0xbc43a940318a8e 0x4662ca843a812f 0x1b5a08dc5031125 0x8442d842e38906)) (q (w 0xede14c85568657 0xe3e378838f06a9 0x20fa2bac5491355 0xaf445b45af86b6) (w 0x116c17084768daf 0xce415d475388ae 0x99c0ad824a9127 0x79c09382509357)))) (q (q (q (w 0x27ce07789f293ff 0xa6c0b0815b0aae 0x204c143829713fe 0x15042b285a90b32) (w 0x2806133879893ff 0x1eca4fec0bb13f9 0x129c26d47b3834a 0x1b403385589407)) (q (w 0x281e1bd84de940b 0x12943d780491245 0x73c0ea84a09413 0x137c25f889e9417) (w 0xe141c444bf89ba 0xa1a44fc4bf0713 0xd7c1a24a0d834a 0x17342e28303057e))) (q (q (w 0xc0e3058752857f 0x22fa1a2c0730859 0x18cc10d460b844a 0x15542b980fc8437) (w 0x86e050821a81fb 0x48a319c2bd06a5 0x12f42504753807e 0x13dc27c823a897b)) (q (w 0x75c0e984da89ef 0x12f60da84bc917f 0x1a0c34a895b0e0d 0x194c1b0865c941f) (w 0x80426f465392c6 0x19fa4b1c37f090a 0x1eec33349999332 0x28460da89528f77))))))) (q (q (q (q (q (q (w 0x284e35c80650ca1 0x244a50ac3fb0ca9 0x10042e24097812e 0xde44894401880a) (w 0x253c33a8704880b 0x16c610385b08ceb 0x18ea50bc1930405 0x11e42974a19834a)) (q (w 0x28762b189129437 0x14dc29d83290399 0x1dd419183e4839b 0xc8e1fc880d0ece) (w 0x3ea11ec23d02ad 0x1b4207dc5550ae6 0x20fa194c6cf0952 0x15fc138453b923e))) (q (q (w 0x15560d2882a84e3 0x15ce0c981cf02ad 0x17aa2bfc16310e5 0x5d44ce4405880a) (w 0x20ae4da868e8da3 0x1bd2202c4051071 0x1ada37ac19b094e 0x15bc06a483987b2)) (q (w 0x4e432840d586f2 0x199641c8664923f 0x20e609682f112f9 0x1982465c3111195) (w 0x48a330c6650fca 0xcd420d49b581c6 0x14e0298094943f 0x18432a80f70c9d)))) (q (q (q (w 0xfb2510c12f0256 0xc433e4a23820e 0xd8c2e7467d8d6e 0x6f425245cf8be2) (w 0x19c407386ac944b 0x1ec623487b0944f 0x22a0bbc02502ed 0x16b42c282b3096a)) (q (w 0x149c285850d04de 0x11a4446862d0dfe 0x2862137c7090c2e 0x1bdc33b42b3853a) (w 0x12a4320450d8fca 0x5bc0c984608a4f 0x19de39d81e28b5b 0x1ada37fc5050e35))) (q (q (w 0x66401646b791fe 0x1cee0ed89d6805b 0x22323f2c4290fc9 0x109c403488d8a8a) (w 0x23fe2a48972900f 0x1ec2212c42513d9 0xadc17145498a92 0x10a621485a285c7)) (q (w 0x1672217c42f129d 0x152c403459d931a 0x1ec6215897c8b47 0x1602403c1ff113d) (w 0x109c15f442b8856 0x9e15b8026857f 0x25e20e8c1d102ad 0x14041f783eb044a))))) (q (q (q (q (w 0x11cc39a8964884f 0x1a422c0c4a913b2 0x85a33ec6df0cfa 0xaf442a42178006) (w 0x21562e482c28dbf 0x227e25081eb06a9 0xaea324c29d0c91 0x21f4213487990f2)) (q (w 0x40b544278742 0x5f42c1859b0b1a 0xa2c0f381cb0466 0x1d3c0d287310aaa) (w 0x3dc2bc857d0e8a 0x72e064876a8003 0x1afc36186ff0d89 0x160e1ad86328aab))) (q (q (w 0x15542c6c3d90ccd 0xfac025800a8aab 0xfd41d087cb07de 0x15562aa870d12a2) (w 0x15522cdc3bf09fd 0x56445945558b1a 0x1e0c28284ef0a46 0x18b435f86c508d2)) (q (w 0x180c40686230e12 0xaf41c886c30c86 0x155406283cb078e 0x1b040cd88bc89df) (w 0x129c25481e108ae 0x1c5c239815d03ea 0x273413787870e9e 0x91406986bf08d2)))) (q (q (q (w 0x34e15585550d2a 0x1b0a0aec1071199 0x3e42a740d381a6 0x1e0c1f1876302ca) (w 0x1e1c38b85e9111a 0x273401783fb0c8e 0x1aa400586bb08d2 0xf541e786950d7e)) (q (w 0xf2c15e83910f96 0x34c06283c70742 0xaac2aa82a509de 0x202c36440d38d86) (w 0x1d446c40f98d56 0x199c062876a84df 0x1984331447387b2 0x19a2277c0b3018a))) (q (q (w 0x31433186650dee 0x269435c45558166 0xc022c6c6c10d76 0x34c3634301806e) (w 0x18ce04f83cc81a7 0x191c2f4885707c5 0x198e02688d28cc3 0x1afc36287190d81)) (q (w 0x1aa440586828ccb 0x155606685548dff 0x17bc1ad83fb1379 0x1efa2f7c2b70572) (w 0x1aa41fd866101ee 0x158c2dc83d90aaa 0x1a52330c2a50c8e 0x198435d47458556)))))) (q (q (q (q (q (w 0x1b0418b88748cc3 0xfc41c888b5087e 0x141438683f507de 0xfc425387a88f7f) (w 0x10fc3608317093a 0x3141e38391116a 0xf6423986670016 0x18dc282844b0f7e)) (q (w 0x11ce35f86c50e12 0x72c1f983170015 0x11ce23986608f53 0x198423983a107dd) (w 0x112420988328f7f 0xf1c3d480cd09de 0x191c1ec85630742 0x198423982a50e1a))) (q (q (w 0xf1a239c7bf07ea 0x1aea277c3d90aaa 0x13bc05783a90bde 0xa94323856312a2) (w 0x2a277c47301a6 0x19ca086c10d021e 0x1d1435486c10566 0x72c005810701c6)) (q (w 0x43623984ef021a 0x19843d581cb0015 0x4362258473021a 0x2be05680af0a01) (w 0x109a0e5c3f507d5 0xab4111800b020e 0x112433080af0742 0x13fa057c473021a)))) (q (q (q (w 0x108c1e383bf04b6 0x128425c83a107d6 0x2c0258049020e 0x2bc06984730862) (w 0x1fb2025c661021a 0x12e239804b014e 0x260434687b10d09 0xdfc13740af8d0e)) (q (w 0x4363aa841a81a7 0x1b1a111c0b313a9 0xdfc4f8426f8096 0x109e02383568567) (w 0x1654239c399078d 0x8941d2850089df 0xc3618683ea8aab 0x14a2f7c3970c7d))) (q (q (w 0x14e03a815703fe 0x2a31ec10b0c79 0xc343f146619162 0x1f8c18b83ea861b) (w 0x1efe1cb85948f53 0x1fb600480a71261 0x221c16b802108c9 0x22c60cd84a090fb)) (q (w 0x2142459c0b30499 0x22f63aa88330fd2 0x1f8a469c14312d5 0x23923f1c2b9073a) (w 0x42c43f48d9818e 0xbdc0c8802890ff 0x24dc375402989be 0x19bc3c786988323))))) (q (q (q (q (w 0x62426042f78d46 0x6264dd847908c2 0x2074230c3990c7d 0x145c13e852e8983) (w 0x145e414818b08f2 0x1f8a337c2ed0789 0x111c49346eb8f8e 0x212c3d1478f8c7e)) (q (w 0x212e19b849c8fc7 0xc623ddc7bb0d35 0x1c0c3d843198662 0x1b0435c854301da) (w 0x1b1c35486bb0ce6 0x15143744703826a 0x18c32a46e98a86 0x239609a880b0e0e))) (q (q (w 0x1a1c34285fb0d19 0x4d447280f89263 0x4d407b83e281f3 0x253e37b82f111cb) (w 0x1ddc1c880f91261 0x251c24183c50166 0x5143e9890505de 0x1af207cc3f50872)) (q (w 0xbbe363866711f2 0x10d247cc027143d 0x191a4b2c1351322 0x25f62f68973826a) (w 0x210434a81fd0ca1 0x270433986831222 0x3b414e8700934b 0x1c32380c2fb026a)))) (q (q (q (w 0x16c442349bb826a 0x1d5421045b1826a 0x211e44284470672 0x1c022d8c0ed0b61) (w 0x1aec3608673034a 0xabc34a86b907ea 0x121445d49d58276 0x22b43ee84a109ba)) (q (w 0x10e409f88230662 0x211c31f83b90842 0x4ec4ebc2af12d6 0x269426e49d593aa) (w 0x130432284211046 0x17ac1bc85650e06 0x9fc4e086c10f62 0xfd44ea896b0d72))) (q (q (w 0x9cc15847038d76 0x73c0f4852b02ae 0x128426e848509e6 0xcc445687dd093a) (w 0xee421084391046 0x25ac38188470c7e 0x3e2381c9d504fe 0x144c13e40f984fe)) (q (w 0x265c1718529031e 0x1c1c1c887770b7e 0x1a6c05c8063129e 0xfd434186670ca2) (w 0x24140a281430bba 0x208e35d81350556 0x2c2808499009d 0xf1440b825b10c6))))))))) (q (q (q (q (q (q (q (q (w 0x239417c8391078e 0xd142bc87750302 0x22435d87cb0d06 0xfd441186950562) (w 0x241408f814504fe 0x105c322873f0d72 0x1c0c20c89d501f2 0xad415b841a81f3)) (q (w 0x1942e7843484b7 0x20a2032c13506c6 0x19448f44998a26 0x1a544c8841d07ea) (w 0x1b0417d86bd055e 0x173e35c80f90d76 0x285a381c1370ccd 0x128426e84d9039e))) (q (q (w 0xee43f4841b0672 0x23643c741cf84b6 0xcd409c81ce8f1f 0xab43c783b90836) (w 0x96c20e827f055e 0x165a0e7c5cf01f2 0x4322cbc13502c6 0x43644284470672)) (q (w 0x1dd4216833f0301 0x150440685c306f2 0x1ae44c883f5026a 0x73c34180f90d7a) (w 0x60619a85fc81f3 0x287a07cc0f90d75 0x1f720e7c849103a 0x9d22e1c3350672)))) (q (q (q (w 0xa742d84275890a 0x106423f85288b63 0x2cc37f45cf882e 0x1a0c4728391078e) (w 0xfd42d886730276 0x4d413f880d0eea 0x1af41b089648bfb 0x17b41fa86b90d86)) (q (w 0x4d407c85fd0c8e 0x95605482548bfb 0x1b0a323c5ed0e5d 0x3e42fe86ff8a8a) (w 0x14a422e84fa81f3 0x1e3e4b6868e8bfb 0x1aea411c5fd0789 0x4d43b340f981f2))) (q (q (w 0x22b62a389ba90c7 0x1cb2472c2fb0fdd 0x4d438442cf859e 0x1b4c334870c929f) (w 0x2a42804669826a 0x6324b2c3c7124e 0xb3444083cb0042 0x4d42194881888e)) (q (w 0x1a6c05c8a0e8867 0x25b633381350d06 0x1ddc15482a5054e 0x1a0a4cbc0f90d52) (w 0x1ae43608673108a 0x4f43bb83f5026a 0x20c2422c41d132e 0x149c2fd86050a06))))) (q (q (q (q (w 0x22aa418c2fb101a 0x3e435448ab8b86 0x26961dc863e932f 0x1b0c32887130d7d) (w 0x1c2430b86b90d8e 0x1c4e09f873b026a 0x78a4b6c77712d9 0x51c4a5873b1162)) (q (w 0x1ddc2a0859912da 0x4d419c83310372 0x1a543bb8713054a 0x108419c83310372) (w 0x26944cb88ab083a 0x1aec4b58845108e 0x20c609a88308e27 0x1aa2422c3910c7d))) (q (q (w 0x256c20248ab854e 0x1ae433986c10d06 0x3e445586950fea 0x39c33b44058d76) (w 0x4d4339868312b6 0x7c40f486950d76 0x275c25081810336 0x108419c863f0fd2)) (q (w 0x25ac2028847134a 0x58c326441d883a 0x165c34d47f58cb2 0x121a458c95b0d7e) (w 0x108419c841d0e4a 0x211c31f89a50fd2 0x10164b58713080a 0x105c20c888f0575)))) (q (q (q (w 0x1abc17d8064883b 0x1aac35986950c9e 0xabe15782a900cb 0x23e415788490cd1) (w 0x3e41fa81370272 0x4de202841d1322 0x193c35782fb1069 0xa9c35586b30d02)) (q (w 0x25ba157c13507ea 0xa9c35b46699306 0x26441fa82af0282 0x4dc20280f9083a) (w 0xabc15386ac855f 0x101420e81cf01f2 0x60448e84dc855f 0x219439946b79176))) (q (q (w 0x11f435b8291009e 0x53404480650fa6 0xc6407c83f511f2 0x264408f811d0242) (w 0x19609b8405083a 0x1da2044c3b90b35 0x1074177411f826a 0x10740e780650282)) (q (w 0x19635d82af080a 0x279a09bc1351069 0x1a4449880af079e 0x53609a8838815f) (w 0x2034057c775015d 0x47c1ae835f0e1a 0xe441e4411f826a 0xbec2fd834b039f)))))) (q (q (q (q (q (w 0xe442f342af826a 0xbbe09a83c70796 0x20341ea835d015d 0x4d4348870d0ece) (w 0x1ae42fd86c0815f 0x20cc1c887770793 0x11243aa83f50892 0xa9c4cb441d80ca)) (q (w 0x241432288de8b37 0xaa44cb45e78832 0xbbc1bc82228d6f 0xbec05982ee8447) (w 0x1ae4360895b141e 0xfd409a86951322 0x1d54202841d0bce 0x166c35b80650892))) (q (q (w 0x106443c40658d76 0xfd41e442ef882e 0xbbe17783910eee 0x1a221e4c1010015) (w 0x47e271842f023e 0x107636d88310db9 0x1ddc36088310d85 0xd8415786e68bcf)) (q (w 0x1d9c05980730bea 0x107408f80af0bca 0x138c1fa82a90d72 0xbbc45586950eee) (w 0x3e420280650d52 0xd8437340af826a 0x13cc4308904823f 0x105c20c85cf10f2)))) (q (q (q (w 0xbbe3238610855f 0x107628088170e65 0x5c616b817108c9 0x1ad435782ef11c9) (w 0xa42177c6ab0d66 0x25bc00481010382 0x203a080c1570902 0x14bc27a810102a2)) (q (w 0xa9422e82a91046 0xbbc46383c7078a 0x1014157859b087a 0x2bc1fa80f900ca) (w 0xf2608283c88203 0xd2c1a482fb023d 0x274c1e5411f826a 0x65c295845d02ae))) (q (q (w 0xa4415481b30a52 0x9f2240c3c90016 0x7040cb852b02aa 0x221c061811d0522) (w 0x13cc24082a5000a 0xbbc08083a509f2 0x2bc157859b087a 0xfd407c8065080a)) (q (w 0x1072080c4050242 0x175408f4197930a 0x55c0d9804f00b6 0x62c15e83c9032e) (w 0xcec4c886bd031a 0xabc35486b9043e 0x1aa4152887d026a 0x166c08087550836))))) (q (q (q (q (w 0x101407c80af055e 0x13e35d80650632 0x1941fa85e70d71 0x151441840af8d76) (w 0x1ad435586b307ea 0x98c45989468203 0x13f42958529040e 0x190432185030abe)) (q (w 0x1bfc15281350d3a 0x17aa08fc4490652 0x24c41f080730446 0x50c3344197826a) (w 0xbec0cb83910a02 0xa9c34a82a90d82 0x404482811f0892 0x19402780af01f2))) (q (q (w 0xa9437f83f5080a 0x2be03280f90202 0x1bfc36088450bf5 0x2bc12d83f50d72) (w 0x13e35d8065009e 0x19619c83310371 0xe4427c882707c1 0x2be09a82910cd2)) (q (w 0x2bc080c19b1161 0x50c09a880d0eea 0x1cfc34a87770242 0x241432282a91102) (w 0x265c02783f5054a 0x101420c84170b36 0x111c44088bc815f 0x240c05080fa823f)))) (q (q (q (w 0xf841f1825105fa 0xf2c2ff83910166 0xaf41608445078a 0x11a40b1878308ae) (w 0x1b0c35f86c70d36 0x1dd42af86030d72 0x138c1fa880d0c86 0x4d4374848d022a)) (q (w 0x2bc08f80f90d2a 0xa94202804f0b36 0x170c20d40af932e 0x2bc086825b134a) (w 0x128c22b40fb809e 0x22c423481630336 0x1b0c35f86c70d36 0x1a543be86430c06))) (q (q (w 0xce419881350552 0x96c4cb89a50836 0x2bc07d804f021a 0x2be4cb82a50b36) (w 0x14bc0a284bb0f21 0x1914241878d05c6 0x474080829081f7 0x1a5415786ff0242)) (q (w 0x105c48280fb0276 0x10140278997054e 0x13dc469866881f7 0x2bc482813b01f6) (w 0x265a057c405009e 0x2be05780fb854a 0x604080c72f0d69 0xce41fa84a103d2))))))) (q (q (q (q (q (q (w 0x7c44e841158662 0xcc419c81810942 0x45434a81630202 0x1ac435786ab07ea) (w 0x150438485990be2 0x269420d80f90d32 0x264412d804f021a 0x22c207cc135015e)) (q (w 0x1284154819b1322 0x19419883390d2a 0x4344d2841b01f2 0x3ec02780af04b6) (w 0x26f2032c6bb009f 0x4d432140af826a 0x19cc04b86c081f3 0x3ee3da8666812f))) (q (q (w 0x4da080c1350fa9 0x269416c410d85f6 0x4aa08ac0650c7e 0x4d4097411d826a) (w 0x48609a8436823f 0x4a2095c1350259 0x4d43954129826a 0x4be09a83e4825b)) (q (w 0xf8209bc13507c5 0x4d421a4197826a 0x6e609a83e68367 0xd220e0c135068d) (w 0x4d41a541e9826a 0x96e09a87068447 0x1d72157c1350e85 0x4d438a42d9826a)))) (q (q (q (w 0xbf609a854085df 0x179218cc1351019 0x4d44384329826a 0xcee09a88128663) (w 0x139a1a3c1350e09 0x4d43874349826a 0xf2609a86188697 0x22d21f0c1350e31)) (q (w 0x4d438d43e3826a 0xf9e09a864087cb 0x18e2202c1351371 0x4d44604417826a) (w 0x106e09a89be8833 0x27d220ec1351399 0x4d42474435826a 0x111609a87b2886f))) (q (q (w 0x250a240c13513fd 0x4d43af448f826a 0x139e09a8a0e8947 0x18ea191c1350645) (w 0x4d43ff44f5826a 0x35609a80d489ef 0x19da195c1350655 0x4d429344f9826a)) (q (w 0x143609a850c8a4f 0x220a2a0c1351441 0x4d433a459b826a 0x12e09a804a8b87) (w 0x16322e7c1350cc9 0x4d4436458d826a 0x179609a880a8bab 0x25ca09ac13504dd))))) (q (q (q (q (w 0xde408e426f943a 0x1f0c09780b30bd6 0x4522f3c2f91076 0x282c26e41158f8e) (w 0x1edc26045eb8976 0x1306362897b056e 0x14a426c85111125 0x1aa414e8a0c8c23)) (q (w 0xa230cc6c10ce6 0x5140a18483058e 0x1fa41e24029920a 0x39c2f346398dfa) (w 0x22240a445e78d06 0x52231dc98f00fe 0x1f2c062800b00ea 0x18ec34a81630d36))) (q (q (w 0x4dc22c8391078e 0x15e42bd87750c06 0x19cc34180e71226 0x23643b640c580b6) (w 0x1c8419e8355018a 0x1f0c09985e6818b 0x1afc33980c51076 0x119c23c8639057a)) (q (w 0x1c84014896b0c22 0x13041fa86c5009e 0xa626084390d76 0x1e340c781d502ad) (w 0x14bc289838705c6 0xa43e384830a52 0x270a014c4c10d8a 0x1082027c11d0dee)))) (q (q (q (w 0x47a062c97b0302 0x1b7c0f4413780c6 0xf441eb85c4870f 0x8fe11f827c87a3) (w 0xe6a1ebc07506ad 0x33c47b439b8192 0x10e603981e88843 0x14ac13082a50161)) (q (w 0xd741fc81b28163 0x13063bc81e884c3 0x156a2bcc0e50255 0x28c2de457b816a) (w 0x2642de45e7875a 0xe8c3fc43b5876a 0x18ee3b981b28c23 0x75641f81d50329))) (q (q (w 0x47225dc4bb09b5 0x26408e46418ac6 0xbf204cc0b501b2 0x1d8418c464386f2) (w 0x19960a9848a8c8f 0xd62334c1a50675 0xdec2ce4675921e 0x1aae0a286508cef)) (q (w 0x6e235bc7410ccd 0x1aac33942f185e2 0x1c1650985608dd3 0x129404981eb1175) (w 0x1a520f5c311131a 0xde4095470783ca 0xe2c38245d98bb2 0x1c1637f899106f6)))))) (q (q (q (q (q (w 0x8d4160893d0355 0xa1401c81c90142 0x13ac278845508ae 0x180c0dc89a70922) (w 0x174c3ba86050c46 0x174617d843f0ba2 0x70403187050d05 0x19441ad82fb0ba2)) (q (w 0xe4435f86b90716 0x14a423383970d76 0x138c454863f0776 0x1bfc322837b0052) (w 0x1b022e8c7771322 0xeec26a85d10c36 0x22a4225863f072e 0xe043bb802909c6))) (q (q (w 0x264437f864506f6 0x18c26081368703 0xf1405982bd0ace 0x138c1c0889b078e) (w 0x19441ad87770052 0x1bfc1bd86b90716 0xee442f43819322 0x13064c883810876)) (q (w 0x10ec45389190229 0x1bfc01484e31152 0x159e1c087771322 0x12141cd827300a6) (w 0x45431c801b114a 0x37c2608149114e 0xefc29583b9078e 0x22a41c089070876)))) (q (q (q (w 0x1bfc3bb802909c6 0x7f417a40539322 0x5544e9869500b2 0x14c34d827d07d2) (w 0x98c00d84c10292 0xf1c29580b301be 0x241c15c83b9077e 0x229424284670d7e)) (q (w 0x229c08a8639057a 0x1ddc01484e31152 0x26441c0843b0dfe 0x1e4404281488037) (w 0x14e049815504f2 0x55c09e81f9010d 0x14e049805304fa 0x80c04280e10291))) (q (q (w 0x14ac28c824302aa 0xab40a440598126 0x159c02c805304ee 0x20ec1aa80930056) (w 0x1f1c00d80c50576 0x229c08a8721120e 0xe0421d88a5090a 0x264401484e31152)) (q (w 0x22ba015c6ff0eee 0x80c1e3815501be 0x1f403f83a90292 0xd54049802b0012) (w 0x6c15d80c51076 0x1f1c4528115090a 0xe0421d8907114e 0x1ddc01484e31152))))) (q (q (q (q (w 0x14ba00dc9910dfe 0x51c333402991ce 0x14e0a386508057 0x70202cc5d90381) (w 0x17d4042c43b06b6 0x4ac0a6857d07ea 0x184095408785f6 0x1ac425186988127)) (q (w 0x6c12d40e18dc2 0x1a520fcc05b029b 0x13c35642f580c2 0xcbc30d404f8a1a) (w 0x189407c4381893a 0xfd40d943e989da 0x14363c383288983 0x169a28cc3fd0b61))) (q (q (w 0x191c29c45678c82 0x25cc2b1812a8b4f 0x250418c45b180e6 0x174e2fa83288ba3) (w 0x14a22ecc2a70d29 0x8fc297463988ba 0x183c194423f8a52 0x12a42a285a68c83)) (q (w 0x191e1b681b28b4f 0xd5a274c4e90371 0xe84115407980f2 0x101c43146e18746) (w 0x14141f346ff8a8e 0xfac4bc83ee87cf 0x1c2608a843a8e0b 0x125a18cc01b0631)))) (q (q (q (w 0x3dc35a46418c82 0x84419d46d58daa 0x1c3e2a289728e1b 0x1b92216c6430859) (w 0xc4450447138166 0x29e05387648e2b 0x88a38cc0b90bc9 0x10fc1f4422380e6)) (q (w 0x143628684d287d3 0xea238dc01b12e5 0x12821d4c52b0776 0x26043444725861e) (w 0x194c4d086dc8e57 0x1cae39588628ca7 0x24d431783150899 0x1cfe1a386888e67))) (q (q (w 0x43212dc0b304b5 0x4095410d87f6 0xd940f4400181ee 0x1d0e17c87ee83d3) (w 0xd5a3aec2770a5d 0x1a22197c359065e 0xabe36e8697055e 0x1b0435f83e90d89)) (q (w 0x121426f43e98036 0x1b761eb877e8d2f 0x18f22a3c5470b35 0x1534323440f881e) (w 0x12e2a5804a8b37 0x1ea2186c7810619 0xff4380454b8f02 0x191e05587ec8c7b)))))))) (q (q (q (q (q (q (q (w 0x1b7209ac01b0269 0x151429346dd800a 0x12e28e804a8a4f 0xf9a2a2c01b0b9d) (w 0x15342ea43e78a86 0x139e00d84e68a87 0xd522a6c01b1161 0xf122e7c6f111da)) (q (w 0xa6c49444f389e6 0x15e407287468bab 0x10c02388c48e03 0x95612a84fe8e8f) (w 0x25a2fec5110bf9 0x1aec35e86b9109e 0x13742b984d8812f 0x13664a484b90702))) (q (q (w 0x10162028a270255 0x89e1d282270a01 0x94412782310435 0x252c39d84f88437) (w 0x15ce395868889f3 0x1ae4328842b0d51 0x10ae341801b0d76 0x1b22395c01b12f9)) (q (w 0x1d0433946c987f6 0x12740e884a48ebf 0xf6c135826c8ecb 0xc4c0ae426b87a6) (w 0xd4c15e845882bb 0x1c8c0b1805b0996 0x1b0a136c35b0b2e 0x62c3b243d392b2)))) (q (q (q (w 0x7ec34b43db888e 0x132e289898683f7 0x12de38f83a1096d 0x10cc090835f13b5) (w 0x1e9421388e28a27 0xcb42054427858e 0x1afc47786c68817 0x19c234bc01b0d86)) (q (w 0x16cc35680e71382 0x19c60d284f48b67 0x1d2c1ab80470cc1 0x1cec4d840478e42) (w 0x192330c6c30ca2 0x138c45447218f8a 0x68c03585968e97 0x61c0bf845680d7))) (q (q (w 0x136c19b8194830f 0xbac30e84d2832b 0x273c3eb41a385d2 0x21bc26c42eb8732) (w 0x1acc21f86b089a7 0x18764b386a289b3 0x22aa3b3c1a50e45 0x6c17e83790dee)) (q (w 0x1da6333869b0172 0x26dc009803301f9 0x1cf408e8099049e 0x18c41bc85710b52) (w 0x6c28285470a4a 0x22aa04cc0b907b2 0x149605c85a9136e 0x1da429285f90131))))) (q (q (q (q (w 0x199c3dd869b0d8e 0x149600d82fc8133 0x4c03382e70769 0x47406d80d9049e) (w 0xde42b885a90e7a 0x48421983270a4a 0x1cac05c83d90036 0x1b1c33380990d2a)) (q (w 0x174a04cc7bb0d36 0x1e5420f40d98036 0xe8400f810912d2 0x36e4a886bc803f) (w 0x107a090c593035d 0x1a0c00d805b04b6 0x7e4341401f803e 0xdf41bd873a84b7))) (q (q (w 0xc9e234857e85cf 0xed624e86f50949 0x1af2219c3151211 0x225438e402b8056) (w 0xadc4ab839d0222 0x151e28286c68223 0x1ef22b8c4670de5 0x1a3a2e9c6c30e76)) (q (w 0x1542318c65d00c2 0x33c3ef4551803a 0xc5433184a0819f 0x5de0bb83ca8cbb) (w 0x277a102c1530409 0x6943988723140a 0x28142cb84428cc7 0x7d42ab814f0b0e)))) (q (q (q (w 0x6944ec866303e6 0x6341e189268b0f 0xbb4279885c8cc7 0xaec46488090576) (w 0x11e40ca881d1052 0x24e401088f689e7 0xcbc15d46f3926a 0xf1c12a852a8deb)) (q (w 0x6fa12ac3990a22 0x12e42f584dd113e 0x6fe1b889f7060e 0x1182014c4850051) (w 0x19bc31f4461856e 0x18fe05c86f68bd7 0x65a168c2d10de9 0xe6416845e38bc6))) (q (q (w 0x18e41e242d1907a 0xaec2fe83c48c73 0xf1422e89648bfb 0x19bc22e82268cdf) (w 0x1744f9445d878a 0x15a202ec11f023a 0x1c5446545698aa6 0xd1c04f81b88cdf)) (q (w 0x6e64b985e901e2 0xbe41fa863b0381 0xfaa31dc3f307de 0x15dc17c85f10982) (w 0x18ec071812b00b2 0x13061b086fe80b3 0x23aa1e8c57b07a1 0x22fc15141938326)))))) (q (q (q (q (q (w 0x15de07686728547 0x15ee36283a10eb1 0x17aa31dc5050b4d 0x1edc21d897b0732) (w 0x109e15b84268bd7 0x4da37ac43f11c9 0x174209bc063070e 0x84420b832b07be)) (q (w 0x257c36243878a0a 0xfdc1fc876287bf 0xfe612a82ba87ef 0x161a240c1a50901) (w 0x183c1088209041e 0xbf419484810b32 0x161e49586c485fb 0x106e348841b0d11))) (q (q (w 0xd5238ec0b90ccd 0x1404362473d86f6 0x1bae37586c48a03 0xa223a6c74d050d) (w 0x1b12106c295041a 0x76c4cf4759910a 0x190e00d86428ed3 0x18ee360863b0d85)) (q (w 0x12660ea849902ad 0x14322d8c01b0b61 0x14543f0450d8036 0x2254511451590ce) (w 0x1dc4362476d8626 0x1dce22384ca8ee3 0x1b121d0c3a10d89 0x884362421d843a)))) (q (q (q (w 0x13f627e86c48443 0x1b1227dc4fb0d89 0x111c36244ff89fe 0x1136271844c888f) (w 0x1482115c4e30455 0x6c29145218036 0xe661cc86c48a47 0x1b121cec39d0d89)) (q (w 0xe9c362439f873e 0xe961d286c4874f 0x14da268c01b09a1 0x6c29e45378036) (w 0x133e00d84ce8a7b 0x6ca29cc01b0a71 0x144436241b38036 0x89611286c48a23))) (q (q (w 0x112a3bbc7c50d89 0x138c3f5444b89c6 0x18d631a86c48ef3 0x216a3bec8670d89) (w 0x2074362477f89c6 0x17762ee86c48f03 0x253a37dc6fb0d89 0x6c07c478d8036)) (q (w 0xca600d832881f3 0xcea2fdc01b0bf5 0x1d54362433b8036 0x1e463eb86c48eab) (w 0xd221a3c01b068d 0x236c36243498036 0x1ea627188a68f2b 0x1b1212bc2570d89))))) (q (q (q (q (w 0x6c31447b390d2 0x1ed63e586c48c53 0x1b123dec4e311a1 0x24bc36242d585aa) (w 0x1f2e49686c48f8b 0xd2a11dc23b0d89 0x87c362434b8036 0x1f5627188a4843f)) (q (w 0x1b121f0c01b07c1 0x6c1f1425384a6 0xe361c686c487c7 0x1b123ebc8590d89) (w 0x26b436247df935e 0x1fb600d88628fd7 0x1b12214c01b0851 0x6c11647ff924a))) (q (q (w 0x202649386c4845b 0x1b12405c9cb0d89 0x6c21b441f883e 0x111600d8444886f) (w 0x123a406c8fb0d89 0x6c251448f8036 0x73600d81cc8947 0xc8a217c01b085d)) (q (w 0x6c27a43238036 0x13de00d84f689eb 0x1b12195c01b0655 0x6c47e47e18fc2) (w 0x170e00d85c2901f 0x1b122a2c4e30a89 0x182c36245558aaa 0x179600d85e48c17)))) (q (q (q (w 0x1b12277c4ef0d89 0x6c2cb406580ca 0x1c7e38f86c48b2f 0x4020c8c1910d89) (w 0x6c28c41018036 0x138c44d45198d8a 0x98600d82609027 0x2532070c01b01c1)) (q (w 0x6c386481d89c6 0x1c6600d87188e1b 0x9ba411c9610d89 0x6c320426f8036) (w 0x1cfe00d873e8c83 0xfa21d4c4e30751 0x6c2e843e989c6 0x138e27187328ba3))) (q (q (w 0x4322eac01b0ba9 0x12dc362410d8036 0x9b600d826c896f 0x1b12390c7210d89) (w 0x132c36243db87b6 0x19a600d86688997 0x144a216c01b0859 0x6c2b945138036)) (q (w 0x89e11386c48ae7 0x1aa0d1c01b0345 0x6c338406b8036 0x7e00f86c48ce3) (w 0x1b122fec5fd0d89 0x27ec36246638cc6 0xb4616886c48e67 0x1b1212ac2550d89))))))) (q (q (q (q (q (q (w 0x11cc36242eb85d6 0xed600d83b488e7 0x1b12279c4f30d89 0x444362446188c2) (w 0x117622e86c48223 0x6e202cc01b00b1 0x17ac36241b98036 0x22604486c48bd7)) (q (w 0x1b121c3c01b070d 0x6c24043f987f2 0x6e00d82fc8903 0x1b1217ec4990d89) (w 0x1dcc36244998a2a 0x1b1637687068a2b 0xa2a18ec3a10639 0x3b41fe829d086e))) (q (q (w 0xa2e024875281db 0xa76194843f13d5 0x19ca21bc4e50a71 0x139636086b90c7a) (w 0x1a3c344871109a1 0x4a63ad81288c7b 0x1a62376c46910e5 0x1a6635986b10afe)) (q (w 0x1c1e34d821107d1 0x1afc360857f0d35 0x1d6e10886688ea7 0x1eea3b9c4a70a71) (w 0x102c29c4827827a 0xd1a205c5050b6e 0x2b427f483181c6 0x20ce1538896815b)))) (q (q (q (w 0x1fb241ac3fb0fd9 0x18425145318a62 0x15de2bb86ba9073 0x5a612681690495) (w 0x7a422984630d7d 0x16642eb84670d8a 0x1cec292871b0a1a 0x19441b28695098a)) (q (w 0x161c054841e88a7 0x7f40ca40a98f8a 0x7a615e81e8832b 0xa7231dc63b0d8d) (w 0xd6c41a46c58952 0x20e60fb88388f8b 0xf5a2f1c5e30365 0xdcc1a943d786e6))) (q (q (w 0x7e41ac435380ea 0x1a0c059814c9077 0x1840a6484580b6 0x21164228358908f) (w 0x1504178c0f705e1 0xc4c15286550c9e 0xe4442382f90016 0x138c3ec82d08cab)) (q (w 0x108432a884485a3 0x138e05980ab0d06 0x1d12178c2f10ded 0xbc435444e389c6) (w 0x4d435e46558d76 0xe6412f83a905a2 0x2ac1ab837d06e6 0x138c03a82590842))))) (q (q (q (q (w 0x53212cc8450626 0x964005425f93d2 0x1aba12cc0ab0842 0x962178c6d305e2) (w 0xb9c34b42598786 0x1e3430b837b06b6 0x19642bf865a89c7 0x1f3435446978c9a)) (q (w 0x195c50a81b28da7 0xd6c17c85e28def 0x74011855106b2 0xfd43f6402387f6) (w 0x1ab402e87628aa3 0x28542b183fb0806 0x1fb438d834b0762 0x1aec01186bc80bb))) (q (q (w 0x2ac12c839101a2 0x2c18a883a8047 0xc543e283508bc7 0x178c34486870016) (w 0x2ac05980230186 0x26434140238786 0x47c415863c8133 0x17e42f983790f0e)) (q (w 0x129c0ac82af0366 0xfc425087d907ea 0x1143a3844b0d2a 0xc4438a84330086) (w 0x1e5c1ad87ad00b6 0x7439c83730016 0xe5c3d683110f2e 0x2ac05980230742)))) (q (q (q (w 0x7400540238786 0xf0c1ac82af8156 0x1a4423387928867 0x1524286843f02c6) (w 0x1a3c388882b0d16 0x19fc346864b0d12 0xf8c48d865e8bc7 0x1a5c21f86ed08ce)) (q (w 0x3e430188390cb6 0x18c408f45f382c6 0x58c3a885f28bf3 0x19622f9c5250b52) (w 0x1a4c0a64631908e 0x17ce2fc86310be6 0x1c6c30b85630bc6 0x242434a89390f1a))) (q (q (w 0x1ce4219800506a6 0xf0c12c83910166 0x8c1d0844d072e 0x2cc2f9869486a7) (w 0x10ce38d85630722 0xcc11a80a1042d 0xd1c1f184f1050a 0x1a8c30e800d029a)) (q (w 0x181407c86250016 0x7240d542358632 0x6ae0ed84970922 0x3f42ad84010b35) (w 0x6ac32d86e70db6 0x17c427882130422 0x181407c86250f1a 0x9a44db40fd8632)))))) (q (q (q (q (q (w 0x10fc33582a709b2 0xd1c01980fd0d82 0x2cc00680c3029a 0x113449a85250b52) (w 0xd5c17982350016 0xe4405982af0866 0xbe41ee83c30156 0xe5c18282bb05b6)) (q (w 0xd4c18988f5126a 0xe8412c8023089a 0x3f43d2825e81fb 0x3f61cb83c30166) (w 0x3f41b982af06ad 0xd4c18983970786 0xb2c3c7849081fb 0xc6400e87850c0a))) (q (q (w 0x3f4346800b0d16 0xc4c15d88f5126a 0x11341a982f9060a 0x8c05583a1072e) (w 0x2c00e867481fb 0x8c07e83c30156 0x242417c86548357 0x15040a0804e8393)) (q (w 0x72434a871b0ac6 0xe44059800501a2 0x3f41e180ab0d06 0x206c005404f84b2) (w 0xae4055804f063e 0x8c07e83c30efe 0xae418f8844809f 0x8c07e83c30efe)))) (q (q (q (w 0x1e240cb86ba8047 0xd6417c871b0bd2 0x19420cbc14d00b6 0x53403081970282) (w 0x1415380d10d2a 0xe44059804f0046 0x3f41e182590156 0x1fd410d40238d06)) (q (w 0x1a54349806100da 0x13e13f802f054e 0x55c37b816d05e9 0x104091829f0542) (w 0x11c317835b05a2 0x17c42d4805b009e 0x1e342928347029a 0x3f40598141020a))) (q (q (w 0x1406883c30d06 0x10601180ab04b2 0xe6402083d70295 0x34406e83c30046) (w 0x1060558259000a 0x7e41cc8a1f06ad 0x1a0c07e80b30082 0x97a020c3c30046)) (q (w 0xb6c02e40478166 0xcbc17c82bb05e2 0x16c2a086951212 0xe4438d814d0ac6) (w 0x11c1cc835b06e6 0x1a0c07e80b30082 0x8e0d583c30046 0xd5a020c0ab0105))))) (q (q (q (q (w 0x13e33a80478f7e 0x10601183c30082 0x13c00e881501a1 0xf0c12c80ab0082) (w 0x26cc0f7401d8046 0x1dbc4db40418896 0x48c14986a90422 0x15c0a487bb0d36)) (q (w 0x121c020819b0362 0xdd43f4837b06fa 0x16541cc83bb077a 0x14ac4c94041854e) (w 0x7bc102819304fa 0x10423189350936 0xd643d682a70226 0xeec1bd837d065e))) (q (q (w 0x1b0a020c3570b2a 0xdec1ad82e70a1a 0x138a027c46308ce 0x10434a804f090e) (w 0xdec1dd88f30186 0xabc1ab83750b2a 0x2ac05988f5003a 0x7601183c304b2)) (q (w 0x1a54226893909c5 0xc5412d83588083 0x142ca83990082 0x741e180b30dba) (w 0x1b72020c02304b2 0xea2027c01d0786 0x16541cb839901be 0x3440118041009e)))) (q (q (q (w 0x2ac12c801d000a 0x1a0c15386548083 0x1fc484804705f2 0xf0c011801d0082) (w 0x7609983910166 0x134a011c4850a5d 0xcd43e94041913a 0x153c14a83b6808f)) (q (w 0x84407580e9088a 0x13e0ad81610eb6 0x13d202bc43d0869 0x45c028405d8336) (w 0x15b42b1808f0256 0x12ac2e2856b0e36 0x68c1d884d1095a 0x15a4007405183ee))) (q (q (w 0x4ac04880170136 0x15bc06a81e5023e 0x14430f859906f2 0x1cac0fb812d0366) (w 0x20f400e86e4801f 0xaec1df84b680a3 0x111c2ee886f0fd6 0xf1c05984288107)) (q (w 0x221a047c3f506b6 0x1f6a048c3df0042 0x252402882bb00ca 0xf7c15381ed0ffe) (w 0x244223818d0df6 0x2444c583de8123 0x24422389888123 0x1444129852a8157)))))))))) (q (q (q (q (q (q (w 0xe6405540c38156 0x17d411186b881ab 0x1a0c4ca811f0afa 0xf1c154843b0166) (w 0x11f448688090d2a 0x254c3db823d100a 0x24440682f9057a 0x13ec05587910eaa)) (q (w 0x202206ec0d5088e 0x2674245825d1066 0x3742618151078e 0x1e4415b89490ee2) (w 0x35406184470156 0xc6c1a6838c8187 0x252440680c30012 0x2ae22380ab0122))) (q (q (w 0xaea061c5950701 0x10ea06ac2c9060e 0x111c06180d50eb2 0x10ea061c7b30122) (w 0xae43aa861b069a 0x24422387b30186 0x1e4414787fe8187 0x225a055c0ab088e)) (q (w 0x3562238153043a 0x3543b2816f0451 0x30a06ac4471046 0x242055c0ab104a) (w 0x4aa048c0ab059a 0x1392055c06901ea 0x30e19e848d034a 0x13c206ec5b10d71)))) (q (q (q (w 0x118a06fc455039e 0x221c47a87f708f6 0x2062074c81705ae 0x3f631083111096) (w 0x1842082c2cf0575 0x226415d40c98192 0xe94175877c8227 0x35208bc4470012)) (q (w 0x1b42091c2290cca 0x6ec09187d702a6 0x44c15a89490666 0x2c22388090732) (w 0x44a091c887022e 0x2894091411388e6 0x111c25c800b0666 0x48e44381170226))) (q (q (w 0x13e44a583b50da9 0x66404a86530e76 0x1f5c0ab80d50b5a 0x1a5422387af0122) (w 0x1c9c20240d58d06 0xa2c35c807303ce 0x13f40ac82410486 0x3540a9821d133a)) (q (w 0x12e409182ad0d06 0x235401f87210d2a 0x6dc0de87b3066e 0x2c024804d0376) (w 0x66c15c8887022e 0xfe22381131292 0x44c18784cb07b5 0x204201fc03f088e))))) (q (q (q (q (w 0x8840f6817502a2 0x155422e85011046 0xfc00583a5044e 0x111c0898949110e) (w 0xb7c290403f883e 0x13fa026c46f08aa 0x27f41fb40d58a22 0x22b42b1835f0156)) (q (w 0x932089c71b0696 0xb5c1ef41178ace 0x10e2010c8870042 0x10fc37340d981b2) (w 0x4b6063803e8247 0x16ca05fc0bf078d 0x4942e14133824a 0x1af4030800e8297))) (q (q (w 0x3e32886c10d06 0x1aa433986430af1 0x5b6189877682a3 0x1bc20b7c3131245) (w 0x5d60b680430626 0x16d42f681b30d79 0xfd407186a90512 0x81c1ad86d30f8e)) (q (w 0xcd415d83bf09fe 0x5d4189804306aa 0xa9400481070e0a 0x5b60b683a1055a) (w 0x1f4c233853f08a9 0x4ac0ae83f10cf6 0x3e42b186030d06 0x10c03e834f0e36)))) (q (q (q (w 0x144471816d00b6 0x1aba0bac2bd0626 0x64e344873f0cf2 0x64a0cbc1cb0fd9) (w 0xf1c0598197019a 0x3361cb876d072e 0x1cf41aa835b0f4a 0x3320c9c31311c6)) (q (w 0x1bf41a8873906b6 0xc4c471819302ea 0x14422540cd854a 0x3360b680cd0e2a) (w 0x129c1ad81dd09a1 0x158c250898d0af2 0x19c438d87870d82 0x1a0c339841d09ea))) (q (q (w 0xaac34a86c30d52 0x38c36980cd0626 0x33608580430092 0x16c03e81510d05) (w 0x1db2066c0cd02de 0x1cdc1a8416d91e2 0x5b400e815d058e 0x1af2066c0cd0626)) (q (w 0x3e328800f06da 0x1a6a066c2a50199 0x1b4c07186a90656 0x57608380cd054e) (w 0x5e426184d703dd 0x224114815302aa 0xcd422484230942 0x57438f80a90f8e)))))) (q (q (w 0x240028049020e 0x18bc15383550de2 0x248c066807f0626 0x1a52002c07f0626) (w 0x1f42007c6c3001e 0xc4c2c587c70e92 0xd4439b874680ff 0x54e0b78313003a)) (w 0x1f403a802f001d 0x112c38a807f02de 0x3e1898777000a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663473045342135771150),(1,220453289410566),(2,120410416210059),(7,8855473103705296027787),(13,4169446078257771700255),(14,14161666199),(15,14698012786),(16,129208119517298),(17,136905372401833),(19,1008923428546789520),(20,136905372598441),(21,9731571736),(22,128103306305670),(24,436881602803654685),(31,129208119640178),(32,1085496717980836020),(35,1085496168627806413),(37,1035928528602734689),(38,113652235457531251960594505),(39,34760565182894980355907613),(40,1892559),(41,15100747792),(43,124802153930794),(44,66196436693305054948745230),(46,94012271190042),(50,121510666289266),(53,3800385095994014294027),(59,113809252556943),(60,936862535235395729),(64,1040445877024710791),(65,1085496718316494962),(66,12323438472105720102926),(67,68006025366425663801868302),(68,121510330515570),(69,13577312604388663763017),(71,8154406751406844534810),(72,1058472921126355058),(73,1288055334031802385),(75,70730425570698807533101070),(76,9150404802563739115617),(83,120960977133715),(84,1017933924792713330),(85,1288079526508879883),(86,1098993768202395762),(87,66526963794000),(88,9187428909396083916950),(95,14094114963),(97,5755866086190589894703),(98,8892344073305158189212),(100,1040451924338860179),(101,15503450247),(102,120410416275595),(103,115462613950599),(105,1085496716705276043),(106,1121513419297931378),(108,360331405596942367),(109,15034171480),(110,113252852031514),(111,916183833466578105988018880562),(112,747786514375157185341655736334),(116,72846303955397148637479047),(118,114860719424477891580616733),(124,420),(125,14094163992),(126,8855495625552529318023),(128,50583642456090),(130,116561924006023),(132,120407194820742),(134,3948040130970779901969),(136,4766908538978287230469930816168050),(137,29319808829436374234161175),(138,1035951624186085576),(139,2066283061724846440470),(140,123709823811791),(141,1666466566462398514),(142,157232243359766),(143,157232243326990),(144,14905446625006609326090),(145,8855491060922825105507),(148,16624574865262352122691598),(149,157232243359758),(150,1058472916696588402),(151,1558296054712582170),(153,981886983817388059),(154,1117019163707097185),(155,12323713114717175406609),(165,7600896313664087515158),(166,2080555022),(167,222104838832168),(168,102265050619918),(169,8080624277618901074059),(175,13208413748962376736809),(180,767611684168065468537604784168),(183,986402128183541899),(184,127008761045127),(185,1040455772629557383),(187,1035923583082487958),(192,132505983885488),(195,1612345298024603689),(196,75264524655623515695136942),(197,136904701657257),(198,8523413684433464967302),(200,1040451924674576498),(202,9187564043224904753297),(217,193520556802128),(220,50032745373715),(223,8892389103253648261258),(224,1504246261309063182),(225,1080993118353178669),(230,940869492838205937824014409800),(232,130304208887976),(234,1121528813870252205),(244,12323321319691535917070),(245,71032730817083462227730600),(253,1121528812326477993),(262,11585073224685896048666),(267,17531416866987303042629638),(269,6287829244992428595538186706436102),(271,1121520564580032626),(273,12322780866295170981919),(274,100617327632498),(275,124257364500594),(277,819754100241612915),(278,4280162598437968642098),(285,9187577556224219463794),(287,1121523862779265176),(298,136903493369970),(299,9187564045425672831090),(304,1585320401255915597),(309,4464512927989814886425),(310,59489078611643519304379446552884011050),(311,50029859676174),(312,4427475311459307946008),(314,136905372393641),(326,544759813427198308464242081834),(331,1414162722278776874),(334,517973337956999210),(337,9187564043223831101620),(345,1085487920612253835),(351,67797402372312750923445173886997069834),(362,990912325082046578),(364,2066283061724846407694),(369,1121528813467541680),(375,66528171720760),(379,777497073694674804761036185626),(382,9187564043225106022514),(384,32039633624114613744893967),(385,1010267275345448851108805279782),(388,16711614569),(390,1053963273782313099),(396,416),(398,8634062628074497851506),(401,53332421484570),(403,886401642377635721902182293551),(404,424),(405,517946946456313882),(408,827043686533867342118183862342),(413,32438948806682),(418,10551947481162623344671),(419,2080587798),(420,114860719424482289627127837),(421,6510280784),(441,116562259992721),(443,1085496166949920910),(444,3547423),(451,4464630029826665177143),(452,132505379938449),(455,72543814313632103021019278),(458,1801502528748806162),(461,14295687315),(462,120410819158130),(463,117112149532786),(464,14698569842),(466,14161174642),(467,120410684416114),(484,62129588469840),(486,4206235996809310306322),(488,240187269024894923367306575878),(489,131955220553809),(496,517972787932479526),(497,63779392733266),(498,544999334170386520),(499,66528171884636),(500,1053968764427460658),(508,1121508470824583282),(517,7707615265637301317279372867502108),(518,8670983144970466771151),(519,1013430326440222859),(523,66528171753532),(524,10551803352778528759833),(525,9150593953743793422366),(526,3473521),(527,14698070130),(528,13893034119),(530,1585329197751689233),(531,132505044328587),(533,981897980947972240),(534,50031738740750),(535,43433863667734),(538,62129588420650),(539,14020043469356679004211),(546,481918149437308975),(547,129208120270962),(549,15436898419),(550,15705333875),(553,59848248285538505636569102),(560,126458133069938),(569,14295416946),(575,1121524415823773900),(576,3947868974391784497183),(579,1121530463741853896),(580,74962293200719307437859016),(583,26391433527334),(588,9150643533480057020530),(593,463901001410535438),(603,129207382007922),(605,9187564045425672847533),(606,1058458625931436205),(607,9187564032779745624237),(608,62128917176349),(614,13577731441903123890273),(615,1657386792527921200),(616,1657386792527724592),(618,1121530463809020113),(620,8634112156672665083962),(621,1121528814205984944),(627,113261375897622),(628,104576326593708772664172570),(631,1013424829016227954),(633,1121528813869990002),(635,43432789852177),(638,134155586650226),(639,134154512908402),(640,124258908258418),(648,136905641074802),(649,1837662168523931727),(650,1121525515335147634),(651,75264524642109967161540760),(652,62678270173213),(656,1693419988130267224),(657,1693419988130267192),(658,432),(659,63779258589276),(664,64328745885776),(667,208914994790492),(668,208914994790460),(669,5050916749743348250800121921994896),(670,208914457788476),(671,128658296430691),(673,62128917250127),(674,1053968764359983142),(675,16643956851),(676,111225640025575111036100625),(677,990912328639283339),(678,8486430115495793778730),(680,14831853648),(681,216055242899462),(683,213308745809960),(684,222652312666118),(685,224851335921670),(686,224853617901608),(687,3449143),(688,1302574),(689,3514655),(690,3547451),(696,1612416773058781282),(697,1008926173902274590),(698,13872496542763753201720),(699,119857236893723),(700,1288061931101593614),(701,94909679841768682671276091),(703,108203104088588605979025455),(704,517290349550164463064450039035320150122540),(705,932356183070220359),(706,220455571390504),(707,124259512238194),(708,3285347),(710,12766200861180406939674),(712,3350823),(715,463901001343385614),(716,3547439),(718,886437913989574825051809439842),(721,1585333595798102089),(723,63779258589244),(724,3547447),(725,2103172047373022330904),(727,1121528814205984849),(728,43433863667738),(731,1711434386572542012),(732,6510305368),(733,3318099),(734,3099395317538511470598),(735,128108541395150),(736,222657614946376),(738,224306009833544),(741,1103511116020621519),(743,1067469673812541582),(744,63779392602162),(745,13577884581332817412143),(746,1711431637256331309),(747,3514703),(748,1531950),(749,3187027),(751,13577312603838975057999),(754,50031738740758),(755,28110587807869520008265734),(756,3514715),(757,1085493969134780530),(758,3514721),(759,1035948325114331336),(762,3481935),(763,1414180314733232157),(765,481935743771099215),(766,9187518995683692052594),(769,3449191),(770,3416427),(773,1017933924591100018),(774,1121528813870399654),(775,3481963),(777,1058466322848006215),(778,36573880323514957748928556),(780,11585609222867453886511),(781,8707921672962785788108),(782,8634112154473641828406),(784,8855495625552529318092),(785,3416435),(786,3449203),(788,940870701837821535947617566792),(789,1720343),(791,127007486197902),(793,4206235996809310306327),(794,123709756645490),(796,1121530463137849554),(797,1117024664687632444),(799,10551947470167238500377),(800,58830449360938),(802,132506252378321),(803,70730278001249820706267283),(804,1414162721943052317),(814,1062978718636040331),(816,13577884581332817403951),(817,4685796223563058870448514441199730),(820,481917599077490714),(823,8670987648569691291822),(824,481918149437284378),(827,886437914210985293532225134690),(830,74961665795208433290379314),(844,7261682063565781206096727329161263),(853,15100780560),(859,10536878104),(866,517976086736068650),(868,981897974974750798),(873,12483526717),(875,1612416773058781222),(876,8486511180284925698087),(879,581655),(880,986404329086156979),(884,15099723792),(885,70730462468694406227099762),(887,12322934001327489499206),(889,1040455772629549230),(890,109412029935226482185691215),(891,12987516754064487088144),(892,1058459725644046478),(893,1058473471284658290),(895,6510215197),(896,2213875024314985848846),(897,10671595544),(899,8634112154473709068347),(900,1035951623313670344),(901,891425031574052344718489616454),(902,517946396431958042),(903,3506289),(905,15503843351),(906,1058470171944542347),(907,3481959),(908,409860005374976025),(909,428),(910,83566574952471),(911,120960977551474),(913,11142297321521979711530),(914,1062978718434410635),(916,114363101986887),(918,13288808583),(919,1585329197751697487),(920,11142315338119512449038),(921,9187564043226247209074),(922,1711434386102509621),(925,131951059410991),(926,1085491219147604110),(928,10537345120),(929,1630414673122517090),(930,1499182),(933,136905372541043),(934,6368825186185023938097789209231366),(935,3481903),(937,108207494967663784778072111),(938,124259646742642),(939,123709286916174),(941,4243233054552609906714),(942,136904768413849),(943,10268442652),(944,3416445),(945,213310893555784),(947,91277847448039477437923375),(948,8707921672960638025775),(949,14698070163),(952,1062978720179241074),(953,208923115028540),(954,3416411),(955,120410080493682),(956,136904768651379),(957,2951834874649078087697),(960,1121528813870293106),(961,13208413754460270542886),(962,8633787858466026315806),(963,3481969),(965,131957301846188),(966,413),(970,136904366006386),(971,1058466322915647686),(972,1918659564040838266886),(973,32340684347767820887670790),(974,13872496542762679066649),(975,1116979576859156510),(976,11142315338119445266446),(977,1666398390298755122),(978,132505379938511),(979,13208332681418425950255),(980,1121528813870358643),(981,129207784136843),(982,1058466322848465038),(984,12765628834750780792858),(986,12282126450),(987,132506252443855),(988,1058466323049865370),(989,136351656902713),(990,119860660609139),(992,13893181590),(993,1013423729303707798),(994,14026547291),(995,123709890977992),(996,1058469622188753101),(997,124259512262770),(999,120410617782426),(1001,1085496168627806416),(1002,136904768725107),(1006,9150670557827942711496),(1007,14697947250),(1008,1099007517198532722),(1009,111833755868118619773624370),(1010,10551974491763392094230),(1011,102261762416683),(1013,134155586986098),(1014,6510313552),(1015,1630365194696540234),(1016,123709756670152),(1017,1302582),(1018,8486322008206566809616),(1020,127007687565462),(1021,1558298803491651610),(1022,12322934001327489499150),(1024,1085497818096238760),(1025,13577312604388730871887),(1027,1121528812594897041),(1029,128107802738802),(1031,1711427238203187229),(1033,1121528813870276723),(1035,1720455),(1038,134704335847539),(1039,1585329197751664719),(1040,1720391),(1041,1058473471284396146),(1043,1117016414861123641),(1044,136905574195431),(1046,1558295504352436253),(1047,14094057610),(1048,10402127894),(1050,6510305360),(1051,1058466323049701515),(1052,4169428061659701960721),(1055,1121528814205984976),(1056,1288072926217846801),(1057,14295441555),(1060,9187564044875917402320),(1062,127007687368839),(1064,1080993118353596618),(1065,1080993118353457354),(1066,1837511533753065478),(1067,1228883),(1074,15503401095),(1077,13289054361),(1079,1085496717980950733),(1082,120410684342406),(1083,198465338834984),(1085,1085494517883805879),(1087,1058466873409265803),(1091,15503376519),(1093,10268893322),(1094,1657386792259428429),(1095,1085496168560730313),(1096,679959),(1098,121510733349021),(1100,15503794326),(1102,1085496717980852429),(1103,71335294263840300300902575),(1104,71032730754029767500349595),(1105,15503646855),(1110,6510313560),(1115,1612416766616059942),(1116,13208990287230585585702),(1121,130306826453197),(1126,986399382491603098),(1127,1666395090622799925),(1131,113808983597131),(1134,1085496168627699915),(1136,9187564044874642219212),(1140,13355924648406880313355),(1147,13892763783),(1151,13577348635934797389872),(1152,1842004685268148230),(1153,1824007878944710662),(1155,123709018407069),(1157,120960977551507),(1160,11585037213481465929757),(1162,120960977617043),(1163,12282159242),(1165,136904768422005),(1167,10671595536),(1168,98416425255046),(1177,131957301944492),(1179,127007821758663),(1181,1058470171944542378),(1183,129204025663563),(1186,11437499272096421175334),(1189,927828394320977935),(1192,14630527064),(1194,1657386792527921232),(1195,1058466322848104590),(1197,113260301246479),(1198,164378196393990),(1201,1121528812259319953),(1208,1058466873409249419),(1210,132503232192657),(1211,128108608643282),(1213,132506252443860),(1215,13355929156955920621615),(1222,1058466322915647630),(1226,8892344068353730928655),(1228,7600878300365559554063),(1229,15100796956),(1233,1080993118353195178),(1236,1116992770998689846),(1237,11437526291494759424041),(1242,8117414155483744403483),(1243,11437499272096421175318),(1250,93695994235173915207327791),(1251,10551947470166701629457),(1252,1085495067438088337),(1261,224306882388040),(1262,1058470171944239243),(1264,15089702393262884872232),(1265,1842038771873669164),(1266,15089981649979047354423),(1271,1058466873409659027),(1273,1751932692720738310),(1276,1085496717511073962),(1278,1751930493697449994),(1280,299598718729367594470465421318),(1281,1121528813869989997),(1282,1823983689688825871),(1283,1085495068646301872),(1288,1085496717980688557),(1293,136905372786872),(1298,1058470170803527819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166407081f10301 0x1b84148407d8a4a 0xa4101815503a6 0x3c03e87dd0302) (w 0xd3c16382bb0672 0x144225871502a6 0x1434a80cd07e2 0x5bc022807500b6)) (q (w 0xfcc1cb83130eee 0x184094400f8626 0x11604786570db2 0x19f402280af0d11) (w 0x5543c582b309aa 0xf1c10382290166 0x172c206808907ea 0xd6c34d871f0742))) (q (q (w 0x12844c6844b0b9e 0x33418980090e2a 0x12407180050d2a 0x42c0878043020e) (w 0x1bfc3364045801e 0xf8432c40498d12 0x124049865b0fea 0xd6c054871b0ac6)) (q (w 0xd6439e8355057a 0x38c06683130566 0x42c0878043020e 0x1a540228449001e) (w 0x11240544075800a 0x334007810f008a 0x41c07182f680fb 0x3c08785250aca)))) (q (q (q (w 0x1434a8045019a 0x11ac42a83e080ff 0x1ac434c81630ab6 0x2ec360875b0d6a) (w 0x180c095801100fe 0x1c6c07c83470ac6 0x38c017833d00fa 0x11403a80050d2a)) (q (w 0xbe066800f021e 0x1a34340875b0151 0x11401784490cfe 0x38c0028695019a) (w 0x18bc007810b021e 0x16189800f0086 0x3e00289ef0015 0x6fa017c2270151))) (q (q (w 0x10e1b884b90cba 0x123c30b8451099d 0x5144a540458f1a 0x1f617f88e880eb) (w 0x1daa03fc7e70d81 0x11442764089818e 0x70419287ec811f 0x31e38d85d706ba)) (q (w 0x1aa205ac0b50ab1 0x1d8a066c6bb01ee 0x2ac4fe8113079e 0x1a52055c71b0ac6) (w 0x154c2e340e18b62 0x42e31589b6820f 0x2b2094c0b3049d 0x741e240ad874a))))) (q (q (q (q (w 0x1ee03d8694803b 0x54e23484cd0d79 0xa420aec1fd0d29 0x2244080416d8456) (w 0x26ac0d6416f868e 0x27f42ac85570b26 0xcac10680350532 0x39405e80bb0e1a)) (q (w 0x5d610887e50af2 0x2aa0bcc3910ba1 0x1e342f885e504c2 0x1be03789008303) (w 0x17f40c9c2b70321 0x3c60788346832f 0x4e009801507c1 0x66601c803b0c81))) (q (q (w 0x1a5204cc0990d79 0x15642c741a383f6 0x6b61b5834a8357 0x1b0c32881e908a5) (w 0x7940ac871b0bae 0x14942cc86950e76 0x6de27b86508363 0x6ee35d83450d71)) (q (w 0x6fe3f6833f025d 0x2aa070c2ab01c1 0xc1ca40ab8b46 0x50c3394003875a) (w 0x72e38985e48393 0x73e10c8a050b3d 0x155a0e9c3f5082d 0xf5408941e993fa)))) (q (q (q (w 0x1a6c31f802b0302 0x1794070842b06f2 0x1aec09286b90a4a 0x1aea015c6a9019a) (w 0xac35481138396 0x100c0d9402b8d8e 0xf44289418186ba 0xde42eb81368367)) (q (w 0x202a0e5c5250e36 0x97449088230f56 0x111c01f80210b0e 0xf3c28281cc83df) (w 0x168c1fa88ad015e 0x38c2f8863707e2 0x1b1c24685b10f1a 0x5e41e241f78d72))) (q (q (w 0xc43398895059a 0x1aa434d82110a0a 0x27e4082800a82f3 0xa34339819b12e2) (w 0xfac1cb85050062 0x1b1c01581791216 0x264354869b0422 0xac09281f70e8a)) (q (w 0xb12082c4c50d7a 0x5e600c89010b92 0x17c42eb85a30446 0x16c4217878d0e36) (w 0x21d41e341f78d72 0x1d1404c888b01d2 0xbe4185831703ee 0xac2278125020a)))))) (q (q (q (q (q (w 0x20c35e86c70d52 0xaf406c40838056 0x21d204cc74510d6 0x25c444583c7110e) (w 0x26434d81750ce6 0x158c2af85650cce 0x3e429283d907ea 0xac2a180af0e36)) (q (w 0xf4c36386a9091a 0x1ae404186c30d7a 0x2660f7802a8107 0x20c22380a90106) (w 0x5e2041c0510056 0xbe40e0822305ba 0x38c20885d707e2 0x10bc2d881510e36))) (q (q (w 0xac227812512b6 0x3a635c86a90106 0xfd420886d30b6d 0x5460298666820b) (w 0x152c08181710015 0x19cc21e87c907de 0x1e8c32484ed0722 0x18942b281050a0a)) (q (w 0x1e3407c85250c6e 0x844363802b0106 0x1a543a286a90d36 0x2a404c808381d2) (w 0x1440158083088e 0x26644a800e8107 0x5f400b81ab02d5 0x3a61b181ca802f)))) (q (q (q (w 0x3bc39880170f41 0x3844ad842f01e6 0x113c09282450e8a 0x5e29285990d72) (w 0x168c2e283cf0a25 0x60c0b4416b8302 0x16444f18523128a 0x14142ea848102d6)) (q (w 0x157c00b869b0422 0x17c4316863701f2 0x1b1c36086b90f1a 0x1af422780830d52) (w 0x14064800a82d3 0x1440b440c982e6 0xe8448b87f882d3 0xc340054173800a))) (q (q (w 0x10540c8417585aa 0xe8442681750826 0x124c21e84fc82eb 0x6842ea84b10a06) (w 0x1b4c380867282f3 0x694015816902ea 0x256c04186c10d52 0x5a40b98745024a)) (q (w 0x1bc1a341758056 0x2ec2ad406f829a 0x5ac0bec06f017a 0x2a421e807d0307) (w 0x181434d86c10d52 0x1e342f886b90632 0x20c363802b02d2 0x1f602881750d7a))))) (q (q (q (q (w 0x49408f80750295 0x1b0203ac71b0ac6 0x5e04186a9002e 0x20c22680c90055) (w 0x15c305414b802e 0x52c0b9801680af 0x21040a840178056 0x6da015c0e50832)) (q (w 0x19cc0a181450e3a 0x1ae4354807d0056 0x5c38d85630d36 0xae01581c8802f) (w 0x169c1fa85030af5 0x1aa433986d3101e 0x110c3a1407d8952 0x1bc071860107e2))) (q (q (w 0x14400b406f868e 0x52e0718956802f 0x16e41e783d50399 0x1e3431b83fb106a) (w 0x684258849282a3 0x5ce04589da82d3 0x16aa0bac3070f85 0xa0c0e3834703d2)) (q (w 0x61c248829d007a 0x64611b80f90c06 0xd1c0a780b70169 0x64401e8283038e) (w 0x180c0c38491053a 0xcea01ec23701f2 0x66c35d80cd09d2 0x127424f82f90622)))) (q (q (q (w 0x2d638d85e90d52 0x51c155871d0d35 0x74c1f741918ca2 0xf8c27683910502) (w 0x38c07c86250a0a 0xfd414087e28343 0x38c28283e70a72 0x3409a869a8357)) (q (w 0x1ae40b5855b02fa 0x6840d584a7016a 0x1aa422580f301de 0x1e3431b85f10d8e) (w 0x4d600b80f90c4a 0x2cc282885707c5 0x116415e886a8343 0x53c4f1817f0d36))) (q (q (w 0xf642e089db0cce 0x1854291852107aa 0x1cd420183ff0536 0x141435483e70a72) (w 0x180c3c686370c5a 0x8542ad417f81f2 0x1ae419d816b00d2 0x129c24f80b50336)) (q (w 0x4ac00881a102fe 0x54435d8135068e 0x141435f86a90896 0x158c3c685f10d8e) (w 0x131424680170e36 0x1ae40318084816b 0xfc432882f90622 0x3940828673028a))))))) (q (q (q (q (q (q (w 0x1b1c35480e3019a 0x1c6c2eb878d0c6e 0xdec3e08906810b 0xd2433981450856) (w 0x18dc35481250d76 0x14942b285e90f1a 0x4d638d83470166 0x51426e86d30ee5)) (q (w 0x1a54328838b03fa 0x49435c895b1082 0xdec4c641a18256 0x4ac02d81350342) (w 0x141405a86bd010a 0x158c3c686370d8e 0x27cc06e40858e36 0xaac00684210d2a))) (q (q (w 0x17144f1869b0096 0xf3c1ea84b50ec6 0x185c354817f111a 0x1e34316857508d2) (w 0x5c35f86c307ca 0x1ada05ac6c70a0a 0x6ac25984b504d6 0x1aa406680e50ce6)) (q (w 0x3e4312878d0c6e 0x1aec1a4875e81bb 0x17a43c686370d52 0x68638d85250aca) (w 0x14e35c884100a5 0x14c310836f1319 0x35c02d86670342 0x1af406e83470256)))) (q (q (q (w 0x1b0c1f28575016a 0x141435f844b010a 0x158c3c6862d0d8e 0x105a029c0170e36) (w 0x21607982810bce 0x34042862b068d 0x1afc0bf804b095e 0x102a042c3910d52)) (q (w 0x3941408417075a 0x271c34a40b581ee 0x19cc0a286510556 0x1b0435486bb01da) (w 0x4944ad874481bb 0x17a406e86770256 0x16c35e85250aca 0x1c1c04280b50256))) (q (q (w 0x180c316804d0d82 0x14fc1f186bf01f2 0x18dc282805307d2 0x158c35486c70f1a) (w 0xf2042c0170e36 0x1b0c31d85750952 0x14c29f86c1010a 0x1e3418c862d0c0a)) (q (w 0x141400b86bf0d52 0x1e941ab403d8d8e 0x216059841e80a7 0x141d080cf0015) (w 0xfd425b40b58c16 0x342ad40cf8e5e 0xd52006c04b02d6 0x376277804b82ea))))) (q (q (q (q (w 0x12e277805b0095 0xdec1bb84890e79 0x5be1fd816e81ef 0x255a0bac7c10575) (w 0x17a40df417f80b6 0x68635c842d0e36 0x40428583d50c65 0x17940a885b90646)) (q (w 0x33435d86a907f6 0x1c720d5c4c5091a 0x158c155869b0056 0x16c42f2871b0d2a) (w 0x33435d86a90d72 0x4bc1fa87b68057 0x16c2f4873d05f2 0x1aec354842d0e36))) (q (q (w 0x6ac35e802b019a 0xc020d5c03d0d8e 0x1fec39783d5079e 0x1af419183fb0b72) (w 0x1b0c24680cd0d8e 0x17c435486bb085a 0x6ac38d85e90f1a 0x3720dbc02b0357)) (q (w 0x16c0d581b70166 0x1aa401e85e5085a 0x18cc08040dd8d76 0x25441fd83d5079e) (w 0xf435d83230bca 0x40635480cd0d8e 0x1ec4034809f0005 0x1b0406686b90b1a)))) (q (q (q (w 0x1aec2f2842d0022 0xe38d85e90d52 0x19cc47f808d0d55 0x11a407684a90792) (w 0x1af400180f70d86 0x18dc2f485650202 0x1c6c292805b0c2e 0x374360842d0f1a)) (q (w 0x1b1c354803d0d76 0x1a6a06ec0170d7e 0x3bc0b5800d02fa 0x1e342f886a901e6) (w 0xaac0c1869a801b 0x16c4095869500d2 0x1c6c2f88563001a 0x5c36386a90f1a))) (q (q (w 0x40635c86bd001b 0x4442e580ad0015 0x2b600f8957000a 0x1e941b9838f0e3d) (w 0x494188898d015a 0xf40808111803e 0x104425b410181ba 0x49635480e50ce6)) (q (w 0x16c434a88410321 0x158c35c8125068e 0x2141a341838e36 0x37401e8125824a) (w 0x2b43ab41018202 0x2b600f833d131a 0x1ae40c8c0b50151 0x112401e80dd001a)))))) (q (q (q (q (q (w 0x19ca006c101002e 0x38c07283ef0822 0x1aa41d080a901c2 0x3435e81910d72) (w 0xf406e81010892 0x24fc29e400d802e 0x62c4004017825e 0x145422380410c36)) (q (w 0x37601482fc807b 0xfe2070c8350d59 0x137426f84b90906 0x2c605883c681cb) (w 0x392080c9010365 0xfba072c1fd0712 0xfc2097c7a91026 0x16bc02c418b90a2))) (q (q (w 0x1a541fc80731186 0x1661d082ab10f6 0x2a0c8c2b50325 0x205c1df80a70a96) (w 0x29e1cb8639078e 0x29e053847f0ef1 0x230c38f81950a75 0x11e42fe80470562)) (q (w 0x2a422381910742 0xe8431a8196808f 0xf2c1cb89368327 0x11b43cc4195878e) (w 0x13b406f809f0472 0x1894301828909e2 0x2cc292856501f2 0x13b41d7839281bf)))) (q (q (q (w 0xd9c314419789e2 0x71c0d480de8357 0xcac108870d087e 0x1e0a06fc347017a) (w 0x2f40b3814d002a 0x6b20b3c0f90c06 0x73c09541a987aa 0xd1c2b1809d0466)) (q (w 0x6b638d86690ce2 0x2f405d81070585 0x84c105879a820f 0x157c0a6825100da) (w 0x1b410d41b381f2 0x482019c03302c6 0x128c01c81c50ab2 0x2ec05e81270b2e))) (q (q (w 0x4ac01d87fc8243 0x740ba403b80d2 0x47a034c2bb058e 0xde42d4811d0066) (w 0xd6c2a889ee8067 0x1de3d6879700ee 0x6943b3808d0b2d 0x4762828150811b)) (q (w 0x1ab432784250d69 0x18044f1810a823f 0x13b414d83910882 0x113c28283870f46) (w 0x189429285a90422 0xe8c05f415181f2 0x5d61d18914817f 0xe8421e88210f4d))))) (q (q (q (q (w 0x3e430181b78152 0x12a4203880e837f 0x251404785228383 0x1f4a047c2110a0a) (w 0xdec3f8843b0906 0x7360ed82b08397 0x95a0e7c1ed0d29 0x76c45041d383b6)) (q (w 0x6360ed818c83d3 0x1a520f6c1db09cd 0x76c33741ef913e 0x6260ed818883ef) (w 0x1bca0b8c1710d29 0x76c33141f983b6 0x5de0ed817683f7 0x1a520d8c1db0361))) (q (q (w 0x81c22240e581ca 0x4620bcc29b02f2 0x343414119873a 0x1aea0fec56103b7) (w 0xaf403b80790f8a 0x58c2a484590ca2 0x11a43c387170ac2 0x1afc35e86c3083a)) (q (w 0x2794047407783b6 0x18944ed8955019e 0x1e1c2f8862d0b52 0x149407c81a9015e) (w 0x20d420e86bb0f1a 0x1b0c1e986b908d2 0x1dc35486bf0d7a 0x11cc03440778d8e)))) (q (q (q (w 0x93c02180b3015f 0x16a43c6862d011e 0x1aa407c86250a4a 0x7dc35d41a982c6) (w 0x476246844b023a 0x1eec0608043015d 0x158408e82450352 0x1afc03b84c503b6)) (q (w 0x11c44f040778d7a 0xb0400884590b2e 0x93c04e82090ab6 0x180c29285a90496) (w 0x306035816301f2 0xa1c038820f0ab5 0x278c0ce829b0b2e 0x5ac0fe806b0182))) (q (q (w 0x1e3429285f10aca 0x1afc35e80770d72 0x5a035c6c70d52 0x1aec2bb83fd00ba) (w 0x1c6c2f4878d0c6e 0x4ec369841f0ce6 0x18b4047824f0166 0x189429285a90f1a)) (q (w 0x209c35f86a901f2 0x1ac12286bf02c6 0x5e36381fd03b6 0x14bc295811b0b7d) (w 0x1ae12281cc80bb 0x71c0d7809d12b9 0x92c12780350022 0x58c2518723128a)))))))) (q (q (q (q (q (q (q (w 0xd61b281368023 0x11642e884671235 0xf2c1e382bd0722 0x14942d482510166) (w 0x121a038c0f90c06 0x174428183cb058e 0x26dc05983c70722 0x84400b85250b52)) (q (w 0xf4c298880280ef 0x13c422880770d72 0x2cc1e383910ba2 0x185c1088945136e) (w 0x189429285a90f1a 0x23e36186bf01f2 0xd1c02d814b0d75 0x1c2060c14d0bca))) (q (q (w 0x5c10880c1048e 0x46e13186830d7e 0x20d41ff817d057d 0xf4c0c0872f0076) (w 0x23c08d811d8d72 0x1afc35e86c30d06 0xde43c685f1091a 0x1aa438d85d70a4a)) (q (w 0x3f4428800e811f 0x247c33940fd8622 0x23e2b0808e826f 0x16a435f811b1389) (w 0x1c20a5c6a90a4a 0x58c4a2807184c6 0x14942d482110d7e 0x5c047819d8d52)))) (q (q (q (w 0x1aa408d8076811f 0x51401a865080ef 0x1dc08dc6b9006b 0x23c34186490ce6) (w 0x175c2b186a90422 0x14942b286c30e1e 0x266a0d4c56100ef 0x7dc101c6bb0bee)) (q (w 0x58c4a2826300ba 0x1aa410880770d7e 0x15942d4808f0896 0x6a407c86250a4a) (w 0x3340b7405d802e 0x1af408880778d76 0x175c08e808f8d06 0x149438d85f106f2))) (q (q (w 0x1af436186830f1a 0x1aa402e848d0d7e 0x44402e81248223 0x1d7c333411d8d06) (w 0x10c435d87190a32 0x1aa402e8111024b 0x1584088c683023a 0x7c30987a6823b)) (q (w 0x1740fb843d0d7e 0x6a608e80f90c06 0x17436180cf0d71 0x6a43c685f10d7a) (w 0xaf42638458819f 0xdac1b380790c52 0x20d41fd865106b6 0x254435d8163084a))))) (q (q (q (q (w 0x18dc2f886bf0d86 0x1e607c86030f1a 0x6a61e988350d75 0x47435e80cf00f2) (w 0x44402e80170a3a 0x9140db86be80f3 0x4442b080f90c06 0x14644cd40cf80ba)) (q (w 0x1e435480cf0d76 0x1da02ec05d0222 0x1d2c01886730132 0x1a0c06080b311ee) (w 0x1aa4108801700ba 0x35c381867280f3 0x1aec4a282510692 0x15840fb816312a2))) (q (q (w 0x1afc35e821100f2 0x16a43c686370d52 0x1c6c2f485250aca 0x95403440798896) (w 0x1e4060c0430133 0x1cb203cc01700ba 0x7bc26e40cf85a6 0x35e25c8371060e)) (q (w 0x68c3f881eb05c5 0x18ac08b411186f6 0x14ac13186a90422 0xaec09983bf0772) (w 0x1edc3a58683120e 0x112c088837b01ae 0x158400b805d00f2 0x17400b80d70132)))) (q (q (q (w 0xcaa06bc14b0133 0x4ec36986a90aee 0x26422581f701ae 0x5c02e80c100f2) (w 0x1d2c2f782ba80f3 0x5c225886f0133 0x682060c05d00f2 0x1a0c35d80cd07f6)) (q (w 0x30406bc6a90d7a 0x1942060c56100f2 0x1a0c23080e901ca 0x158403c86bd0d72) (w 0x30600b805d0182 0x304072c19d002d 0x44612281be81d3 0x20d428c8363026d))) (q (q (w 0x1af435c81110d76 0x73403c86a90d7e 0x30612280c101d2 0xe2c2f785610855) (w 0x1d2c08a870912f6 0x5c03c80c100ba 0x3a62b08682802f 0x19200bc0e5002d)) (q (w 0xaa032c5eb0222 0x30403c86830306 0x1afa015c0170ac2 0x17400b802b00ca) (w 0x3ea00bc0c100f2 0x14143d1879d0722 0x1aa43c6862d0422 0x1a0c36380f90c4a)))))) (q (q (q (q (q (w 0xae35e80170106 0x21fc02ec0cb0015 0x54435d81050112 0x1e3431b8017091a) (w 0x20c34186c70d52 0x2332015c02b002e 0x4b40fd406581fe 0x15842238021007e)) (q (w 0x91400b80830d06 0x1bbc35c402b8056 0xaf407e86c30d7a 0xbe4232871b0bae) (w 0x130c3b4849d039e 0x2a03cc0171346 0x1ea409781750f56 0x11e4306845f004a))) (q (q (w 0x9600b802b00f2 0x1eac0f481710015 0xc2c0c588511216 0x9600b802510de) (w 0x13c4071839107e5 0x3e431282110e1a 0xe444bb852c80f3 0x13b427882630a06)) (q (w 0x16a421e8211136e 0x20e07c86250a4a 0x10f40cd849b00f1 0xac053802480f3) (w 0x1e435440a7802e 0x29c18580250942 0x13c410886a880f3 0x230c1c880f90c4a)))) (q (q (q (w 0x29c012843d00f2 0x1e60d486bc804b 0x13c41c8862b0105 0x3e43128211087a) (w 0x29e02880168107 0xf1a060c02500f2 0x9e411f40e59026 0xd6c0148a1b02ae)) (q (w 0x11e435e86bb106a 0x940158017048a 0xb7c19840258182 0x5f2014c5cd0b8a) (w 0x175c29283790076 0x22402e40c18e36 0x25c401480c10d06 0xec42eb83f50806))) (q (q (w 0x150c38d87ed0ce6 0x1b0c35c83d30982 0x1aa41ee848d0d7a 0x29c03c80a7002e) (w 0x7fc01387788053 0xa423c81d50976 0x9400b802b014e 0x9e01a8672804b)) (q (w 0xde42b285d70c92 0x1a0c10885250e36 0x9435486c30d72 0x27740054035814e) (w 0x66c04480830196 0x5c09d86d3050e 0x15943548211004a 0x1594101802b0a4a))))) (q (q (q (q (w 0x9435482110a4a 0x18ac16c4035806a 0x280c116405d80c6 0x145c369818f087a) (w 0x1a0c09e813b047e 0x1ae4328821100ba 0x140c05382450d52 0x98c3bc88131052)) (q (w 0x1f5421d838b1436 0xd4015801708f2 0x64c0484025804a 0x9400b802b0052) (w 0xaec17680dc8053 0x8ec37d80410a22 0x111c01484790a2a 0x91400b802b004a))) (q (q (w 0x23dc169801c802f 0xbe408183f2803b 0x14fc01887ef0ce6 0x1b0c35e80e90d82) (w 0x1aa410888750016 0x5c18c8605003a 0x5cc397401d800a 0x1a0c36084a90182)) (q (w 0x1afc35e86c30d72 0x1aa43c686170be2 0x235a00ec017003a 0x47c07087ef00f6) (w 0x136435986b50d5e 0xc64302878d0be2 0x1b02012c01d002e 0x1afc36180cd01be)))) (q (q (q (w 0x1a0c012801d002e 0x762b0801d01ae 0x20c2012c1230dc5 0x50c20883ed0e3a) (w 0x13c417c86730722 0x1b0429f87ef0c92 0x14942b286c301d2 0xc6430280f90c4a)) (q (w 0x1aa4108801d002e 0x140c3de8486803b 0x14fc383854709da 0x7410880f90c4a) (w 0xa63548017048a 0x1ae435d86f50d81 0x7401486bf0d86 0x7600b83190c0a))) (q (q (w 0x1d4c3b384c912fd 0x1afc36186c10a7e 0x14942cc86a9048a 0xc6430280f90c06) (w 0x276a00ec01d002e 0x1cbc01d817d05d2 0x14435c8803103e 0x1e3430b85f10d7a)) (q (w 0x1c6c2eb852506f2 0x14408d40298d86 0x12a432486730052 0x7436186c10d06) (w 0x175c292856506f2 0x5c35482110e36 0x174a014c561003b 0x4e4361865106da))))))) (q (q (q (q (q (q (w 0x743c686170d7a 0x84429285650c32 0xa400b86a90d82 0x14942b286190276) (w 0x84400e80170052 0xecc287401d8d52 0x9b2014c527115a 0xf240a9849505f2)) (q (w 0x1afc36384690952 0x180c29285990c2e 0x1b0c18c860501f2 0x5c3c686c1034a) (w 0x1602015c1fd0d52 0xac22786c702f2 0x18dc30286c30d82 0x7f43c683190c2e))) (q (q (w 0xae00b86a9003a 0x914018c0a900ed 0x5c22486bd003a 0x171201ac05101d2) (w 0x60406083ff05d2 0x1ae42a1872f0bbe 0x1b0436186a9006a 0x1e3430b85f10d7a)) (q (w 0xa201ac0e9002e 0x53c2c285c10c4e 0x22c14b81f503e6 0x10d430b8565008a) (w 0x7435f878d0a4a 0x12a435e802b0a3a 0x1aa401a81a50d86 0x19201dc0170d82)))) (q (q (q (w 0xfec2e086bb05b6 0x19cc17c86270052 0xa5c24a85ff0b12 0x181434184430382) (w 0x6c21a86370aca 0x12a43c685250632 0x7401d844f034a 0x1b0c015851d0d52)) (q (w 0xd435e80170d82 0x1f407686ba8037 0x1b0c354801d0ce6 0x15943c686370d82) (w 0x5c38d85e90a4a 0x6c21887410053 0x1c6405486ba8057 0x1aa400e82450d06))) (q (q (w 0x158433380170892 0x46435c40358056 0x38c208806f07de 0x1c7438c83470d76) (w 0x1b0436186a90052 0xc64302801b003a 0xac0748667002e 0x1ac00ec035089e)) (q (w 0x17c07585bc8053 0x1cc426782e506d2 0x19c429e820f0812 0x19cc39d85d30ca2) (w 0x4ec09f86d30c32 0x18dc30b80290036 0x14942b285990f1a 0x1b0c36084a90d52))))) (q (q (q (q (w 0xfba00dc017003a 0x14084800b074e 0x13c339401d8102 0x14942d489450276) (w 0xae43b84768053 0x844363850507d1 0xe4a01ac0170d52 0x1c642dd834701de)) (q (w 0x61c138814f0172 0x5a427883910216 0x14fc34185070a12 0x16a436083e90d7e) (w 0xc6430286030a4a 0x3e431282110a3a 0xd400b86a90ac2 0x1114299897e806b))) (q (q (w 0x181436083e90a7e 0xd435482110632 0x22dc46e4035802e 0x1e940298355057a) (w 0x1af401886828077 0x5c01a8449048a 0x1aa40e581248063 0xd400680170036)) (q (w 0x10405480028083 0x5c22482450d06 0x1584001c031006a 0x112412280a88063) (w 0x4da01ac017006a 0x1aec41a8911011a 0x14942b28599006a 0x1b0400180310d52)))) (q (q (q (w 0x10635e86bf002e 0xd436985770ce1 0x5c36080410276 0xe00180310d52) (w 0x15740b580510d71 0x84428289ab0baa 0x1e3431b85f10006 0x15940d282970b52)) (q (w 0xa018c6a90a4a 0x56c094403580a2 0x5e42ae89e3083e 0xc6430285a90c6e) (w 0x14942b281a5052e 0x1063c685f102d6 0x17ec1e680a30f61 0x1aec4a883fb079e))) (q (q (w 0x1ae40c085a30082 0x1e342f88031006a 0xc6354871b0bd2 0x8443dd81430c31) (w 0x1aa400b82450052 0x72014c00d0d06 0x1b4c33885770f8e 0x223c354837b0276)) (q (w 0x7600d80170006 0xaec20781310639 0x4ec06140358dd6 0x7435c80350d76) (w 0xc435e888f0052 0xc35486830d8e 0x1b042928565001a 0x360fe80170036)))))) (q (q (q (q (q (w 0x5644a282631435 0x16a400ec44d0c1a 0x57421540298a4a 0x1442798561008e) (w 0x343548029048a 0xa600b801b0006 0x1e0432288490875 0xc0068029003a)) (q (w 0x6c35485250b52 0x14d43f6401d802e 0xdc0ad81610e9a 0x7c435e873103c2) (w 0x20fc26d835b0e66 0x5a44bf8641094e 0x6240d2843d089a 0x16642b28605003a))) (q (q (w 0x1aa436085250632 0xc00b801b048a 0x3634d8003801a 0x6aa00bc0770d79) (w 0x1d14006401b8116 0x1d2c1cd82ba803b 0xc61cf80d48053 0xd600682ad03b5)) (q (w 0x1a0a020c1cd0039 0x112c0fb8045802e 0x7c1aa4047803a 0x1ee40818423066a) (w 0x2c11283a70062 0x10840028311001e 0x1040238045006a 0x1aa40898682801f)))) (q (q (q (w 0x3e028800e803f 0x1843ba83490dd1 0x10b418c86370aca 0x1a0c35d878d0a4a) (w 0x112c0fb86a9003a 0x3a018c00f003a 0x1ba2022c031015a 0x74216851900c2)) (q (w 0x3c34186bb0d52 0x3e02880450062 0x1afc360807f0d89 0xc6361801d001e) (w 0x6b2022c4490169 0xc35486c1019a 0x1160228047803a 0x1a0c018800f0082))) (q (q (w 0x1134064801e8063 0x7e00780310082 0x11c00280570015 0x1b0c0208421003e) (w 0x74007807f0d82 0x7dc00b400f8d06 0xa200fc44b003a 0x7c40f1402986e2)) (q (w 0xa42ce84dd00b6 0x14fc005829d094e 0x166400284210d7e 0x69407c86030a4a) (w 0x3c02086a90d82 0x5c00e801f006a 0x109c005401780a2 0x10421083f90f6a))))) (q (q (q (q (w 0x23a00fc035001e 0x10400b8045002e 0x1e94461883e8053 0xe9c27f851111c2) (w 0x1084002800b044a 0xa40e98041008e 0x5c00e8035001e 0x5e46e8354800b)) (q (w 0x1fc2002c0050d05 0x4d2014c37b0e96 0xdec3a589070266 0xd400780050052) (w 0x3c021801e8053 0x7c0e58046803f 0xa40078005006a 0xc3f940058d06))) (q (q (w 0x362002c005001f 0x1a0c0f6801f8dbe 0x1af41e980050d72 0x1a6c1568005003a) (w 0x15e433940298006 0x14354868312b6 0x1aa40dd86828063 0x5140d84035800a)) (q (w 0xa435c895b0062 0x1400e871b0ac6 0x10ea014c00d055a 0x22640ca87c70706) (w 0x10ec1c186468063 0x51c01887c701a2 0x1aec00086c08063 0xc354868312b6)))) (q (q (q (w 0x5dc0584001800a 0x10bc05982770046 0xc35c869b0052 0x1060ed801d000a) (w 0x402021c4830fa9 0x31c2f680b701e6 0x1aa438d81ed0b62 0x144ad86bd0d72)) (q (w 0x10600e80410cce 0x19144bd80430e11 0x10e0148005072e 0x7438d85630069) (w 0xd402183a0806b 0x76c03a80b3078e 0x1a0c0208005003a 0x1dc071812e806b))) (q (q (w 0x1435c80290b62 0x76c01a801d0d7a 0x1401e80008083 0x1af402c844f0052) (w 0x10400e86b90d36 0x76c01480050006 0x26d43bd4001806a 0x2c15182bd00aa)) (q (w 0x55c1e286510292 0xe2c1cd83c104e6 0x20a413a881306b6 0x228c21d897b1436) (w 0x3423c875d0f52 0x1435c80290002 0x372001c1db006a 0x400187810c8a))))))))) (q (q (q (q (q (q (q (w 0x1a0c014803503b6 0xe13f8001801e 0x1636188ff0d8d 0x2006c1b50001) (w 0x43c000400f837a 0xa61488000803b 0x201ac003035d 0x1764000403d854a)) (q (w 0x10e15480008083 0x2022c21f0001 0x12f40004047906e 0x14e5128000809f) (w 0x202aca110001 0xc10b4057844e 0x60b6800080b3 0xca02ec0030241))) (q (q (w 0x187427840038006 0xce05d809d013e 0xbe1d0802f105d 0xbc28d87550619) (w 0xbe3e587eb0742 0x17e30e89a909d5 0x1c2a031c6c50d41 0x1964fe81070c0e)) (q (w 0x1ae00b857106ad 0x18c352406f887e 0x43435e40638d46 0x1b0432886bb0d72) (w 0x15340bf859680eb 0x1de02086bf0d36 0x99408380f10f31 0x7cc1f2857505be)))) (q (q (q (w 0x14140b380670f06 0x1aec2cb81630e46 0x18b435f86c70d36 0xca438b874f0f1a) (w 0x1a0c2a6833d0d86 0x5ec03bc07700f7 0x66c020800d02ae 0x1b0c36286be801b)) (q (w 0x360cd800d0d82 0x1a6c03ec05d0255 0x24ec0f6895b0d7e 0x1c6c2b18683091a) (w 0x1f40a6407f8082 0x127c253800480fb 0x1afc34d807d03ba 0x1c6c2b18683091a))) (q (q (w 0x1b02002c78d0c2e 0x1afc363869b064e 0x14133807a8103 0x204282857500fe) (w 0x112c35f86c70d36 0xca438b878d0c5a 0x16361800d0082 0x82c006c0710495)) (q (w 0x123c0fa81f3029e 0x1c60b180f90abe 0x1c40cd81c30069 0xbe40dc8a050b26) (w 0x3f437c86bb10a6 0x194402d895b00ce 0x112c35f883900fa 0x1c638d8563091a))))) (q (q (q (q (w 0x65a03dc6830d36 0x156c37a820b0bc2 0xcc05e81070f36 0x11ac23681a70366) (w 0x14fc0b186c507c2 0x1c5c35f86c10ea6 0x181434d807f8652 0x1ec34183190c46)) (q (w 0x1600280410d86 0x19ac011c27b0045 0x1c6c2b1807c80f7 0x1aec0b786bc80fb) (w 0xaf422c8467140e 0x1c5c05981270796 0x2a040c1630652 0x33c034884301a6))) (q (q (w 0x1942041c7bb0ca2 0x20c12780810402 0x18402d889d12ae 0x157c0b1848d00fa) (w 0x55c4ad804101f2 0x1f4225800500aa 0x1a0c35f8041091a 0x99412540818d36)) (q (w 0x57c0a740838416 0x69c0cf843f0ab2 0x165c03e8033017a 0x18941948717029a) (w 0x3e42af81630106 0x69c2ad83028113 0x165c01980bd030a 0x3e4312814d0946)))) (q (q (q (w 0xca438b816308ae 0x176c48183928067 0xba423a86070c12 0xbbc29185d10756) (w 0x18b40ad82470492 0x22e05e85050f1a 0x1e6c13381850a45 0x22c04181e503ce)) (q (w 0x23e1bf8728811b 0x1844ad86510a8a 0x1b1c0b1808900b6 0x27602086bf0113) (w 0x4c25880370f31 0x4e2cb829d0c82 0x147c26f835b0835 0x1a1412781f1140e))) (q (q (w 0x5416080190946 0x119c10980130f36 0x57c3d384ed0106 0x1a343c281630afe) (w 0x274345879f0d22 0x18942af83290e2e 0x179a00ac04101f2 0x8cc20b8539065a)) (q (w 0xf8201bc0a500b2 0x66401b81650032 0x1c6c2b1814d0256 0x3e431284ed0c6e) (w 0x18b41948717009a 0x276c20b40198f1a 0x1642ad869f0466 0x1b4033899901ee)))))) (q (q (q (q (q (w 0x134052801900b6 0x1a9c4d486a309da 0x1a8433f805f0c3a 0x18b438b8625002a) (w 0x2043c6832901f2 0x3200cc0050082 0x10407c855f02c6 0x115c17082c2801b)) (q (w 0x22e201bc1630f4e 0xf1c1e5881d057a 0x13602081630166 0xd6c4ca837f0ded) (w 0x1c5c184845880b3 0x1641ab405f8652 0x16602d804112ae 0x17b402f82bd12b6))) (q (q (w 0x123403e80610e36 0x1c5c026824f04c6 0x58c07c855f0652 0x2e403d40818082) (w 0x258c32c407b829a 0x20e03980610d9a 0x104040815700f6 0x112c002801900aa)) (q (w 0x10fc019407b8d06 0x23c02f403380fa 0x172401b843f0cb6 0x93c10982630ab6) (w 0xca438b804d001a 0x16c0b180f90abe 0x184033807300da 0x1e6c009404d8082)))) (q (q (q (w 0x9440508231030e 0xb840328347049e 0x1b3c21f857f07c2 0x1b40398067009a) (w 0x147426281630066 0x3e42af83290e2e 0x119c3a940138082 0x2cc1e3881d0a52)) (q (w 0x1041948717029a 0xb405f831e809b 0x404a80070012 0xae40eb81d103b2) (w 0x201c1aa801709ba 0x19640ab837f03fe 0x1cc03080830d9a 0x104009804d00b6))) (q (q (w 0x6140cf802a8003 0xf8a003c4a30b2e 0x104c29883ef0722 0x15cc34480490922) (w 0xd641ad899505f2 0x183c38b803b00de 0x1e1434680410652 0x15ca004c05b0d16)) (q (w 0x13841c289950132 0xd0c1a08491094e 0x244a5868512ea 0xaf417088cf000e) (w 0x58c2bf87a708ce 0x4345868d0f0a 0x3e438b860f0c4a 0x1314020807b0652))))) (q (q (q (q (w 0x600280190a3a 0x1a6a002c37f00dd 0x5544d140018002 0x123c0fa86c2800f) (w 0x1dc020400982b6 0x112c00080070336 0x4c03886c28027 0x112c003819b0012)) (q (w 0x1a6c34180410002 0x261708106800f 0x3e4312860f00fd 0x1a6c34186c30652) (w 0x123a003c041000e 0x257401a401382c6 0x10dc01b40178072 0xa42ad82930b92))) (q (q (w 0x129c00682070426 0x112c009819b093e 0xca438b878d0c6e 0x1f4033807300da) (w 0x162006c041091a 0x256c32889c90dae 0x340f880198082 0x1c6c2f68163000e)) (q (w 0x1f403083290e2e 0x36020848d0d7e 0x71c00881b91401 0x14144ab85390d76) (w 0x1e3431b86c712b6 0x3e42af83290e9e 0x1f4033806d00b6 0xbe40208013091a)))) (q (q (q (w 0x66c24f84a5094e 0x62008c0410026 0x1c5c38d85ed02c6 0x440f880610652) (w 0x41178007001a 0x123435f807d0896 0x634d86830082 0x256c36080050ca1)) (q (w 0x1314019806100b6 0x1a0c002c3290e2e 0x400380150a3a 0x634d80410d7e) (w 0x33c03488430015 0x1eac32886670df2 0x16c1a380b90126 0x38c38d85630256))) (q (q (w 0x112c095895b0082 0x1c6c2b1800101c6 0x1e34d86830082 0x943d3800908ad) (w 0x260b183290e2e 0x1afc044851d0009 0x22002c041000e 0x19c35f800500fe)) (q (w 0x38c2d883470256 0x183c38d85630002 0x1c07c86250652 0x116a002c6830082) (w 0x77426882f90b06 0x18c25487ef03be 0x180c3c686170d4a 0x187418c860501f2))))))) (q (q (q (q (q (q (w 0x2602d86a30d42 0x16c004837f00d5 0x16c4095864d0d3a 0x187433f86a10126) (w 0x3e41bc8603000a 0x400380e30a4a 0x1cc35c40018082 0x1e2178040800b)) (q (w 0xfc4499800f0e49 0x2fc185804f0016 0x199c0718865032a 0x1ae405980b90b62) (w 0x9a004c041029a 0x1b0c35d807904de 0x1c6c1bc85d70d72 0x1a0c00080090a4a))) (q (q (w 0x53405980e48013 0x79c0e28016801b 0x2f4045859903ca 0x16c40f685250136) (w 0x113c02086c70d72 0x2400684c5091a 0x10400286830002 0xc435d40098d06)) (q (w 0x88c1b082fb0d7a 0x21941e582bd01b2 0x1b0436186670cc2 0x1e3430b871b0bae) (w 0x2cc05c88990082 0x1ae40008009029a 0x232006c04112b6 0x16a436386c10a0a)))) (q (q (q (w 0x14942cc878d0c5a 0x131422780bd0176 0x534020812b0312 0x14226871b0ac6) (w 0x240208001001a 0x1a6c00080510d06 0xd8400f842e8003 0x10c01e8000800b)) (q (w 0xe00185248003 0x2e400340098172 0x199c35c869b0d06 0x1afa003c043007a) (w 0x1a0c333869b0012 0x26000803d0082 0x1a006c05d02dd 0x1e021800900a2))) (q (q (w 0x25441fd801b1069 0x1e3431b86170002 0x2636084a90d76 0x102008c0c70155) (w 0x17f2001c0010006 0x40c883a10f9e 0x2fc023800a8027 0x400387df0742)) (q (w 0x1ae40028040802b 0x1af436181f90d06 0x1600084470082 0x1afc35d800d0005) (w 0x36020869b0d7a 0x5424680050d06 0x256c03e4005807a 0x40e98040802f))))) (q (q (q (q (w 0x1a6c00b86be8033 0x1400c800c802f 0x66341848d002a 0x88c36586c90a6d) (w 0x16942d085f50ec2 0x11f4411815904a2 0x140c0ab8207094e 0x1264280877105f2)) (q (w 0xf0c00780530fc2 0x2cc0c6800b057a 0x10401f802100ae 0x54000844700aa) (w 0x7e434d8019000a 0x160008041088e 0x1400a848d0019 0x12a002c03d0d06))) (q (q (w 0x5c001807d0166 0x1234020869b0d7e 0x1400080150122 0x360a38006800b) (w 0x1601e80050d05 0x2fc009801d0015 0x2e00080070fbe 0x1afc00080850005)) (q (w 0x504003400b8016 0x2e005869a801f 0x2c028895b012d 0x1d2009c041000a) (w 0x2c009800f00a2 0x2435f400f800a 0x3c28e86bd0d86 0x12fa004c0050016)))) (q (q (q (w 0xd6c09384a303e2 0x55c41a816f0006 0x10435e86bb0d7e 0x243ca80070046) (w 0x142248001008a 0x1a0c34d800b001e 0x1ae400881ec8013 0x2e3c685f112b6)) (q (w 0x104000808503d9 0x2c35d400f80a2 0x104005c6bd0d8e 0x1a6c028800f0012) (w 0x1124000802e8023 0x240088013800a 0x3d44fe8762802b 0x2cc057816f0642))) (q (q (w 0x2c00183cf07aa 0x1b1c35f86bb01b6 0x4402080010d7a 0x1a0c34d80150012) (w 0x50c0034009807a 0x39c04386b88017 0x19cc35d806100a2 0x1402086c10ca2)) (q (w 0x240058007028e 0x3600680088017 0x312005c00f0015 0x1b0c0f8841f0286) (w 0x1843a781e50166 0x58c00188390f2a 0x1a6c35f86510652 0x14020800b0892)))))) (q (q (w 0x3400080070012 0x722000c00b0026 0x2cc1e38391105a 0x1a6c35f86bb0006) (w 0xc643ba8001000e 0xf434180090016 0x86 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h55 h59 h61 h62 h80 h95 h96 h97 h107 h108 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1227,Z2342,Z3774⟩,⟨Z344,Z1453,Z2682,Z3965⟩,⟨Z650,(R Z1875 u33 33),(R (R Z2964 u123 123) u125 125),Z650⟩,⟨(R u18 Z973 18),Z2051,Z3467,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1271,(R Z2380 u126 126),Z3833⟩,⟨(R u1 Z423 1),Z1534,(R (R Z2750 u119 119) u125 125),Z4044⟩,⟨(R u80 Z713 80),Z1905,(R Z3092 u59 59),(R u80 Z713 80)⟩,⟨Z1032,(R u107 Z2102 107),Z3574,Z1032⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1332 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3882⟩,⟨(R u107 Z545 107),Z1765,(R (R Z2804 u114 114) u126 126),(R (R Z4074 u32 32) u96 96)⟩,⟨(R u80 Z814 80),Z1965,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u80 Z814 80)⟩,⟨(R Z1072 u81 81),(R u98 Z2163 98),Z3637,(R Z1072 u81 81)⟩⟩,⟨⟨Z308,(R Z1391 u123 123),(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨(R Z615 u108 108),(R u34 Z1802 34),(R Z2911 u128 128),Z4153⟩,⟨Z934,Z2019,Z3335,Z934⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2297 u61 61),Z3706,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1236,(R u62 Z2348 62),Z3799⟩,⟨Z350,(R (R Z1470 u31 31) u61 61),(R Z2697 u114 114),Z3972⟩,⟨Z657,Z1882,(R u62 Z2972 62),Z657⟩,⟨(R u82 Z997 82),Z2056,Z3495,(R u82 Z997 82)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1282 u81 81),(R u63 Z2392 63),Z3848⟩,⟨(R u65 Z446 65),(R u127 (R u95 Z1595 95) 127),(R u62 Z2755 62),(R (R Z4050 u32 32) u96 96)⟩,⟨(R Z746 u16 16),(R u34 Z1917 34),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z746 u16 16)⟩,⟨Z1043,(R Z2115 u97 97),Z3579,Z1043⟩⟩,⟨⟨(R u65 Z237 65),Z1355,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3886⟩,⟨(R u107 Z554 107),Z1778,Z2872,Z4104⟩,⟨(R (R u80 Z824 80) u96 96),(R Z1983 u55 55),(R u63 Z3269 63),(R (R u80 Z824 80) u96 96)⟩,⟨(R u18 Z1083 18),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3651,(R u18 Z1083 18)⟩⟩,⟨⟨Z315,Z1404,Z2652,Z3930⟩,⟨Z624,(R u34 Z1813 34),Z2932,Z4163⟩,⟨(R Z940 u17 17),Z2027,Z3352,(R Z940 u17 17)⟩,⟨(R u95 Z1157 95),Z2307,Z3739,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1248,Z2359,Z3808⟩,⟨(R Z378 u16 16),(R Z1498 u125 125),(R (R Z2721 u55 55) u61 61),Z3979⟩,⟨Z665,Z1892,Z2994,Z665⟩,⟨(R u82 Z1008 82),Z2064,Z3506,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1290 18),Z2435,Z3864⟩,⟨(R u65 Z452 65),(R (R u95 Z1600 95) u96 96),(R u62 Z2762 62),Z4059⟩,⟨(R u95 (R u80 Z753 80) 95),(R u98 Z1936 98),(R u62 Z3194 62),(R u95 (R u80 Z753 80) 95)⟩,⟨Z1053,(R u34 Z2128 34),Z3591,Z1053⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1367 u31 31) u59 59),Z2598,(R (R Z3903 u32 32) u96 96)⟩,⟨Z559,(R u107 Z1789 107),(R Z2883 u55 55),Z4110⟩,⟨(R u82 Z906 82),(R (R Z2005 u111 111) u119 119),Z3318,(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),Z2236,Z3682,(R u82 Z1109 82)⟩⟩,⟨⟨Z319,(R Z1420 u32 32),Z2656,Z3945⟩,⟨Z631,(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),Z631⟩,⟨Z962,Z2040,Z3439,Z962⟩,⟨Z1182,(R (R Z2326 u111 111) u125 125),Z3758,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1259 u17 17),Z2370,Z3829⟩,⟨(R u1 Z411 1),Z1508,Z2733,Z4034⟩,⟨(R Z694 u16 16),(R Z1899 u97 97),(R (R Z3016 u114 114) u126 126),(R Z694 u16 16)⟩,⟨(R u82 Z1012 82),(R u107 Z2093 107),Z3543,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1306 18),(R u80 Z2476 80),Z3874⟩,⟨Z518,(R u98 Z1739 98),Z2782,(R (R Z4067 u32 32) u96 96)⟩,⟨(R u80 Z805 80),(R u98 Z1948 98),(R u62 (R Z3199 u61 61) 62),(R u80 Z805 80)⟩,⟨Z1064,(R u98 Z2148 98),Z3613,Z1064⟩⟩,⟨⟨(R Z298 u66 66),(R u95 Z1373 95),(R (R Z2619 u55 55) u59 59),Z3912⟩,⟨(R Z588 u16 16),(R Z1795 u97 97),(R (R Z2906 u119 119) u128 128),Z4135⟩,⟨Z917,(R (R Z2010 u111 111) u119 119),Z3325,Z917⟩,⟨(R u82 Z1121 82),Z2242,Z3688,(R u82 Z1121 82)⟩⟩,⟨⟨Z335,Z1436,Z2678,Z3952⟩,⟨Z637,Z1852,Z2958,Z637⟩,⟨(R Z967 u81 81),Z2044,Z3462,(R Z967 u81 81)⟩,⟨Z1212,Z2331,Z3764,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1229 u96 96),(R u62 Z2343 62),Z3787⟩,⟨Z345,Z1455,Z2690,(R (R Z3966 u32 32) u96 96)⟩,⟨Z651,(R Z1877 u33 33),Z2965,Z651⟩,⟨(R u18 Z974 18),Z2052,Z3488,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1274,(R Z2381 u126 126),Z3835⟩,⟨(R u1 Z424 1),(R (R Z1548 u96 96) u126 126),(R Z2751 u125 125),Z4045⟩,⟨Z722,(R u34 Z1906 34),(R Z3093 u59 59),Z722⟩,⟨Z1037,(R u107 Z2103 107),Z3575,Z1037⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1334 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3883⟩,⟨(R u107 Z547 107),(R (R Z1768 u33 33) u43 43),(R (R Z2805 u114 114) u126 126),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u80 Z816 80),Z1971,(R u63 (R u62 Z3265 62) 63),(R u80 Z816 80)⟩,⟨Z1076,(R u107 Z2211 107),Z3639,Z1076⟩⟩,⟨⟨Z309,Z1394,(R (R Z2645 u119 119) u123 123),Z3919⟩,⟨Z618,(R u34 Z1810 34),Z2912,Z4154⟩,⟨Z935,Z2020,Z3337,Z935⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2299 u61 61),Z3733,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1239,Z2351,Z3800⟩,⟨Z351,(R (R Z1471 u31 31) u61 61),(R Z2699 u114 114),Z3975⟩,⟨Z659,Z1886,(R u62 Z2977 62),Z659⟩,⟨(R u82 Z998 82),Z2057,Z3496,(R u82 Z998 82)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1285 u81 81),(R u63 Z2396 63),Z3854⟩,⟨(R u65 Z447 65),(R u127 (R u95 Z1597 95) 127),Z2756,Z4053⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1918 34),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R Z747 u16 16) u31 31)⟩,⟨(R Z1044 u17 17),(R u34 Z2119 34),Z3582,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1363 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3897⟩,⟨(R u107 Z556 107),Z1779,Z2878,Z4105⟩,⟨(R (R u80 Z827 80) u96 96),(R Z1984 u55 55),(R u63 Z3270 63),(R (R u80 Z827 80) u96 96)⟩,⟨(R u18 Z1087 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3661,(R u18 Z1087 18)⟩⟩,⟨⟨Z316,Z1410,Z2653,Z3934⟩,⟨Z626,(R u34 Z1814 34),(R (R Z2933 u59 59) u61 61),Z626⟩,⟨(R Z941 u17 17),Z2028,Z3380,(R Z941 u17 17)⟩,⟨Z1158,(R (R Z2323 u111 111) u125 125),Z3741,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1251,Z2362,Z3816⟩,⟨(R u80 Z387 80),Z1500,(R (R Z2722 u55 55) u61 61),Z4017⟩,⟨Z670,Z1893,Z2995,Z670⟩,⟨(R u82 Z1009 82),(R (R Z2086 u33 33) u43 43),Z3524,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1293 18),(R Z2458 u16 16),Z3866⟩,⟨Z512,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u62 Z2767 62),Z4060⟩,⟨(R u95 (R u80 Z756 80) 95),(R u98 Z1937 98),(R u62 Z3195 62),(R u95 (R u80 Z756 80) 95)⟩,⟨Z1057,(R u34 Z2131 34),Z3593,Z1057⟩⟩,⟨⟨Z276,(R u95 Z1368 95),Z2604,Z3906⟩,⟨Z565,(R u107 Z1790 107),(R Z2884 u55 55),Z4124⟩,⟨(R u82 Z907 82),(R Z2006 u111 111),Z3319,(R u82 Z907 82)⟩,⟨(R u82 Z1113 82),Z2239,Z3683,(R u82 Z1113 82)⟩⟩,⟨⟨Z320,Z1424,Z2665,(R (R Z3946 u32 32) u96 96)⟩,⟨Z632,(R u98 Z1837 98),Z2946,Z632⟩,⟨Z963,Z2041,Z3445,Z963⟩,⟨Z1186,(R (R Z2328 u111 111) u125 125),Z3761,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1260 u17 17),(R Z2376 u126 126),Z3830⟩,⟨(R u1 Z417 1),(R u62 Z1509 62),Z2745,(R (R Z4035 u32 32) u96 96)⟩,⟨(R Z695 u16 16),(R Z1900 u97 97),(R (R Z3017 u114 114) u126 126),(R Z695 u16 16)⟩,⟨Z1023,(R u107 Z2094 107),Z3553,Z1023⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1316 82),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3875⟩,⟨Z524,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2783,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u80 Z807 80),(R u98 Z1949 98),(R u62 (R Z3200 u61 61) 62),(R u80 Z807 80)⟩,⟨Z1065,(R u98 Z2151 98),Z3620,Z1065⟩⟩,⟨⟨Z300,(R u95 Z1379 95),(R (R Z2620 u55 55) u59 59),Z3913⟩,⟨(R Z590 u16 16),Z1799,(R (R Z2907 u119 119) u128 128),Z4136⟩,⟨Z922,Z2011,Z3327,Z922⟩,⟨Z1129,Z2243,Z3697,Z1129⟩⟩,⟨⟨Z336,Z1440,Z2679,Z3955⟩,⟨Z639,Z1866,(R (R Z2959 u123 123) u125 125),Z639⟩,⟨Z970,Z2045,Z3463,Z970⟩,⟨Z1215,(R u62 Z2332 62),Z3765,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1234 u96 96),Z2344,Z3789⟩,⟨Z346,Z1464,Z2691,Z3969⟩,⟨Z652,Z1880,(R u62 Z2966 62),Z652⟩,⟨(R u18 Z983 18),Z2053,Z3489,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1277,(R u63 Z2385 63),Z3837⟩,⟨(R u1 Z426 1),(R u127 (R u95 Z1592 95) 127),(R (R Z2752 u119 119) u125 125),Z4046⟩,⟨Z724,(R u34 Z1910 34),(R Z3094 u59 59),Z724⟩,⟨Z1038,(R u107 Z2106 107),Z3577,Z1038⟩⟩,⟨⟨(R u65 Z232 65),Z1341,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3884⟩,⟨(R u107 Z548 107),(R (R Z1770 u33 33) u43 43),Z2859,(R (R Z4076 u32 32) u96 96)⟩,⟨(R u80 Z818 80),(R Z1979 u55 55),(R u63 (R u62 Z3266 62) 63),(R u80 Z818 80)⟩,⟨(R u18 Z1077 18),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3641,(R u18 Z1077 18)⟩⟩,⟨⟨Z310,Z1398,(R (R Z2646 u119 119) u123 123),Z3924⟩,⟨Z621,(R u34 Z1811 34),Z2921,Z4156⟩,⟨Z936,Z2021,Z3339,Z936⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2300 u61 61),Z3735,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1242,Z2356,Z3803⟩,⟨Z363,(R (R Z1473 u31 31) u61 61),Z2700,Z3976⟩,⟨Z663,Z1887,(R u62 Z2978 62),Z663⟩,⟨(R u82 Z1000 82),Z2059,Z3500,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1286 u81 81),(R u63 Z2398 63),Z3858⟩,⟨(R u65 Z449 65),(R u127 (R u95 Z1598 95) 127),Z2757,Z4055⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1922 34),(R (R Z3121 u108 108) u123 123),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1046 u17 17),(R u34 Z2122 34),Z3585,(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1364 u31 31) u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3901⟩,⟨(R u107 Z557 107),(R u107 Z1780 107),(R Z2880 u55 55),Z4108⟩,⟨(R (R u80 Z828 80) u96 96),Z1985,(R u63 Z3272 63),(R (R u80 Z828 80) u96 96)⟩,⟨(R u18 Z1094 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3670,(R u18 Z1094 18)⟩⟩,⟨⟨Z317,Z1414,Z2654,Z3940⟩,⟨Z628,(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z628⟩,⟨Z950,Z2031,Z3397,Z950⟩,⟨(R u95 Z1166 95),(R Z2324 u111 111),Z3745,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1254,Z2364,Z3823⟩,⟨Z402,Z1506,(R (R Z2724 u55 55) u61 61),(R (R Z4019 u32 32) u96 96)⟩,⟨Z671,Z1894,Z3001,Z671⟩,⟨(R u82 Z1010 82),(R (R Z2088 u33 33) u43 43),Z3536,(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1297 18),(R Z2459 u16 16),Z3868⟩,⟨Z513,(R u98 Z1735 98),(R u62 Z2768 62),Z4061⟩,⟨(R u95 (R u80 Z758 80) 95),(R u98 Z1942 98),(R u62 Z3197 62),(R u95 (R u80 Z758 80) 95)⟩,⟨Z1058,(R u34 Z2135 34),Z3595,Z1058⟩⟩,⟨⟨Z281,Z1370,(R (R Z2615 u55 55) u59 59),Z3908⟩,⟨Z574,Z1791,Z2897,Z4129⟩,⟨(R u82 Z910 82),(R (R Z2008 u111 111) u119 119),Z3321,(R u82 Z910 82)⟩,⟨(R u82 Z1115 82),Z2240,Z3684,(R u82 Z1115 82)⟩⟩,⟨⟨Z330,Z1429,(R Z2670 u50 50),Z3949⟩,⟨Z633,(R u98 Z1841 98),Z2947,Z633⟩,⟨(R Z964 u81 81),Z2042,Z3456,(R Z964 u81 81)⟩,⟨Z1189,Z2329,Z3762,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1265,(R Z2378 u126 126),Z3831⟩,⟨(R u1 Z420 1),(R u62 Z1510 62),(R (R Z2747 u119 119) u125 125),Z4038⟩,⟨(R u80 Z701 80),(R Z1901 u97 97),Z3071,(R u80 Z701 80)⟩,⟨Z1025,Z2096,Z3559,Z1025⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),Z2488,Z3880⟩,⟨Z529,Z1746,Z2789,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u80 Z810 80),Z1958,(R u62 (R Z3201 u61 61) 62),(R u80 Z810 80)⟩,⟨Z1069,(R u98 Z2152 98),Z3632,Z1069⟩⟩,⟨⟨Z305,Z1381,Z2623,Z3914⟩,⟨(R u80 Z592 80),(R u34 Z1800 34),(R (R Z2909 u119 119) u128 128),Z4137⟩,⟨Z924,Z2013,Z3328,Z924⟩,⟨Z1132,Z2276,Z3703,Z1132⟩⟩,⟨⟨Z341,(R Z1441 u96 96),Z2680,Z3959⟩,⟨Z643,Z1867,(R (R Z2960 u123 123) u125 125),Z643⟩,⟨(R u18 Z971 18),Z2046,Z3464,(R u18 Z971 18)⟩,⟨Z1218,(R u62 Z2339 62),Z3771,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,(R u62 Z2345 62),Z3793⟩,⟨Z347,(R (R Z1469 u31 31) u61 61),(R Z2696 u114 114),Z3971⟩,⟨Z653,Z1881,(R u62 Z2971 62),Z653⟩,⟨(R u18 Z985 18),Z2054,Z3493,(R u18 Z985 18)⟩⟩,⟨⟨(R Z165 u2 2),Z1280,(R u63 Z2390 63),Z3847⟩,⟨(R u65 Z443 65),(R u127 (R u95 Z1594 95) 127),Z2753,Z4048⟩,⟨Z735,(R u34 Z1916 34),(R Z3096 u59 59),Z735⟩,⟨Z1039,Z2109,Z3578,Z1039⟩⟩,⟨⟨(R u65 Z233 65),Z1349,Z2525,Z3885⟩,⟨(R u107 Z551 107),(R u107 Z1777 107),Z2871,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u80 Z821 80),(R Z1982 u55 55),(R u63 (R u62 Z3267 62) 63),(R u80 Z821 80)⟩,⟨(R u18 Z1081 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3644,(R u18 Z1081 18)⟩⟩,⟨⟨Z314,Z1403,Z2647,(R (R Z3925 u32 32) u96 96)⟩,⟨Z622,(R u34 Z1812 34),Z2922,Z4158⟩,⟨Z937,Z2025,Z3341,Z937⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2302 u61 61),Z3738,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1247,Z2357,Z3806⟩,⟨(R Z377 u16 16),(R u95 Z1484 95),Z2710,Z3977⟩,⟨Z664,Z1888,(R Z2989 u50 50),Z664⟩,⟨(R u82 Z1007 82),Z2063,Z3505,(R u82 Z1007 82)⟩⟩,⟨⟨Z194,Z1288,(R u63 Z2402 63),Z3861⟩,⟨(R u65 Z450 65),(R u127 (R u95 Z1599 95) 127),(R u62 Z2761 62),Z4056⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1932 98),(R (R (R Z3122 u108 108) u123 123) u128 128),(R (R Z749 u16 16) u31 31)⟩,⟨(R Z1048 u17 17),(R u34 Z2125 34),Z3589,(R Z1048 u17 17)⟩⟩,⟨⟨Z244,(R (R Z1366 u31 31) u59 59),Z2594,Z3902⟩,⟨(R u107 Z558 107),(R u107 Z1781 107),(R Z2881 u55 55),Z4109⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1991,Z3317,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1103 82),Z2235,Z3680,(R u82 Z1103 82)⟩⟩,⟨⟨Z318,(R Z1415 u32 32),Z2655,Z3944⟩,⟨Z630,(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),Z630⟩,⟨Z952,Z2039,Z3399,Z952⟩,⟨(R Z1178 u119 119),(R (R Z2325 u111 111) u125 125),Z3756,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1256 u17 17),Z2368,Z3826⟩,⟨(R u1 Z408 1),(R u62 Z1507 62),(R (R Z2726 u55 55) u61 61),Z4025⟩,⟨Z680,Z1898,Z3007,Z680⟩,⟨(R u82 Z1011 82),(R u107 Z2091 107),Z3540,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1299 18),(R Z2460 u16 16),Z3873⟩,⟨Z517,(R u98 Z1736 98),(R Z2776 u50 50),Z4063⟩,⟨(R u80 Z804 80),(R u98 Z1943 98),(R u62 (R Z3198 u61 61) 62),(R u80 Z804 80)⟩,⟨Z1059,(R u34 Z2137 34),Z3596,Z1059⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1372 95),(R (R Z2616 u55 55) u59 59),Z3909⟩,⟨Z575,(R u107 Z1792 107),Z2901,Z4131⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2009 u111 111) u119 119),Z3323,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1120 82),Z2241,Z3686,(R u82 Z1120 82)⟩⟩,⟨⟨Z333,Z1430,(R Z2673 u50 50),Z3951⟩,⟨Z634,(R Z1850 u108 108),Z2948,Z634⟩,⟨(R Z966 u81 81),Z2043,Z3460,(R Z966 u81 81)⟩,⟨Z1192,Z2330,Z3763,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1268,(R Z2379 u126 126),Z3832⟩,⟨(R u1 Z421 1),Z1532,(R (R Z2748 u119 119) u125 125),Z4041⟩,⟨(R u80 Z712 80),(R Z1903 u97 97),Z3091,(R u80 Z712 80)⟩,⟨Z1027,Z2100,Z3560,Z1027⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1329 82),Z2499,Z3881⟩,⟨(R u107 Z542 107),Z1752,Z2795,(R (R Z4073 u32 32) u96 96)⟩,⟨(R u80 Z812 80),Z1962,(R u63 Z3235 63),(R u80 Z812 80)⟩,⟨(R Z1070 u81 81),(R u98 Z2160 98),Z3635,(R Z1070 u81 81)⟩⟩,⟨⟨Z306,(R u95 Z1384 95),(R (R Z2641 u119 119) u123 123),Z3916⟩,⟨(R u80 Z597 80),(R u34 Z1801 34),(R (R Z2910 u119 119) u128 128),Z4139⟩,⟨Z926,Z2016,Z3333,Z926⟩,⟨Z1141,Z2283,Z3704,Z1141⟩⟩,⟨⟨Z342,Z1447,Z2681,Z3964⟩,⟨Z648,Z1868,(R (R Z2961 u123 123) u125 125),Z648⟩,⟨(R u18 Z972 18),Z2047,Z3465,(R u18 Z972 18)⟩,⟨Z1224,(R u62 Z2341 62),Z3773,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
