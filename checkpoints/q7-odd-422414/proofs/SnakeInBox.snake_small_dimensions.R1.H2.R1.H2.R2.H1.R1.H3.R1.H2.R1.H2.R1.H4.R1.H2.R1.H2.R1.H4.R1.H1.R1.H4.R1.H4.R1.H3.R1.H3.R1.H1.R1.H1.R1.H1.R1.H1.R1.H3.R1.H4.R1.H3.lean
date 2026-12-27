import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2577935 : Store4 := (node (node (node (node (node (lf 155655) (lf 8633859947400709554314) (lf 6107586579) (lf 2056415)) (node (lf 96216999387275) (lf 102816485367955) (lf 68725987057693) (lf 15369109520)) (node (lf 7969714099905612644488) (lf 68723570860061) (lf 59930565173323) (lf 16643981347)) (node (lf 1368227) (lf 8560262142083443769480) (lf 1126033512673722546) (lf 15435874371))) (node (node (lf 4764852231) (lf 1433647) (lf 14564368533) (lf 3293443)) (node (lf 7674638247921714299016) (lf 12148170901) (lf 1013431976714764496) (lf 123155503644696)) (node (lf 102264984453258) (lf 4228309039) (lf 1126029664987136202) (lf 133052584837166)) (node (lf 30239724216359) (lf 13758980237) (lf 7986896999) (lf 15704342618))) (node (node (lf 900812294652502150) (lf 96768768688270) (lf 6510288921) (lf 3195205)) (node (lf 14161240211) (lf 100617260679318) (lf 958565) (lf 13087506460)) (node (lf 1812127759) (lf 11953940565911115726914) (lf 7584211047) (lf 12214829110)) (node (lf 8486285992611741450374) (lf 122059750981830) (lf 2056315) (lf 16107044965))) (node (node (lf 7453250302387237781643) (lf 132503030833297) (lf 51133398278171) (lf 3211631)) (node (lf 100615582834823) (lf 103916399648939) (lf 127008761233574) (lf 524323)) (node (lf 35736342732817) (lf 13490512007) (lf 1085497268139327664) (lf 737344)) (node (lf 58827026571307) (lf 16174948553) (lf 4722929499901061333084) (lf 15704490090)))) (node (node (node (lf 1335431) (lf 4094042157) (lf 116562394103954) (lf 8658067553)) (node (lf 11745239183) (lf 133603213631667) (lf 123160135106716) (lf 133050571571216)) (node (lf 50031738724379) (lf 103916399665309) (lf 4501501009324950700074) (lf 100067235512366)) (node (lf 10773348927599370633250) (lf 12175328511995280900106) (lf 68727329415253) (lf 16107044931))) (node (node (lf 13355786375) (lf 61026184060943) (lf 5973368855) (lf 3178789)) (node (lf 1204243) (lf 2007221) (lf 1013430876934635680) (lf 128653061865496)) (node (lf 121506840682651) (lf 576496490592567328) (lf 1126029114627145898) (lf 12214337590)) (node (lf 100617059377319) (lf 15906611405) (lf 7986798647) (lf 1015898))) (node (node (lf 2885804043) (lf 35737416622125) (lf 66526963769369) (lf 3162439)) (node (lf 99516339626131) (lf 16711606441) (lf 2007269) (lf 126454307012636)) (node (lf 34086605471758) (lf 1679561) (lf 7449927727) (lf 12482986042)) (node (lf 11879653543) (lf 122059348295822) (lf 8389615675) (lf 16643981413))) (node (node (lf 95118293082253) (lf 1080961229026328720) (lf 549489738181591066) (lf 3219847)) (node (lf 100065692762246) (lf 138001260109979) (lf 132506789404873) (lf 737315)) (node (lf 88521223381137) (lf 5973286983) (lf 1990771) (lf 15435874368)) (node (lf 90068884478223274941366282) (lf 16174948497) (lf 4612235521360850026556) (lf 136355683172466)))) (node (node (node (lf 1597579) (lf 15906218155) (lf 7852466261) (lf 8658034753)) (node (lf 1187857) (lf 8929043885775664726162) (lf 1843297) (lf 10939990040)) (node (lf 6107127819) (lf 103916332482716) (lf 130307900334251) (lf 13087653934)) (node (lf 1417385) (lf 1053954476615417994) (lf 134706483601589) (lf 16643981379))) (node (node (lf 11208417415) (lf 4058562945784431853582) (lf 64877092290582) (lf 3162407)) (node (lf 5570256915) (lf 531458844581576742) (lf 106994141352965631956762658) (lf 10201563160)) (node (lf 6936696433977169445004) (lf 581699) (lf 132507057873069) (lf 123157516910646)) (node (lf 127005875314855) (lf 14966989003) (lf 576527280676700264) (lf 128657893703776))) (node (node (lf 11476770955) (lf 62125695688721) (lf 136904298930377) (lf 3195211)) (node (lf 1237015) (lf 100067639099544) (lf 128108608643271) (lf 136349911810076)) (node (lf 4362346525) (lf 1876173) (lf 62129856946225) (lf 126456320278586)) (node (lf 1450153) (lf 62128917192777) (lf 8255266907) (lf 128658296356966))) (node (node (lf 918828892453707914) (lf 32439284441139) (lf 53332555817037) (lf 95667175669776)) (node (lf 10805780631) (lf 1126003273486450842) (lf 136905372803273) (lf 1876131)) (node (lf 88521156264080) (lf 14564270279) (lf 4501537042520552914994) (lf 16643981376)) (node (lf 102815948431499) (lf 132506252353737) (lf 1056831) (lf 102815948431499)))) (node (node (node (lf 1105927) (lf 12684992653) (lf 16443416787) (lf 3162371)) (node (lf 114910844559501) (lf 7852171315) (lf 576514084792107040) (lf 10201071640)) (node (lf 102814874558603) (lf 4362592303) (lf 138004481728715) (lf 15369355310)) (node (lf 1876141) (lf 6241787981) (lf 8121147507) (lf 15033172058))) (node (node (lf 84122371432583) (lf 97318524510351) (lf 6510288981) (lf 3309875)) (node (lf 10403111059) (lf 12282388647) (lf 8929278099347788546210) (lf 100066027552796)) (node (lf 8117414155484147122316) (lf 1630403) (lf 1080994218402152620) (lf 128655075131446)) (node (lf 127005338427527) (lf 14966939847) (lf 16712114409) (lf 15033401440))) (node (node (lf 13624270987) (lf 132503030849709) (lf 1117015867454554312) (lf 3244369)) (node (lf 188435) (lf 32439015923739) (lf 127558852821190) (lf 12214255651)) (node (lf 6509830169) (lf 6912811079) (lf 132507057660081) (lf 136351925076026)) (node (lf 1908905) (lf 15101206733) (lf 16846315707) (lf 15436054630))) (node (node (lf 3154255887) (lf 92487031301390908245950482) (lf 68725718605901) (lf 9664225296)) (node (lf 10268876937) (lf 35738222026805) (lf 9150634525732254580904) (lf 16107044899)) (node (lf 319523) (lf 15638077641) (lf 1126034063570518226) (lf 15033172035)) (node (lf 129205167055019) (lf 8855446076609772716176) (lf 974959) (lf 129205167055019))))) (node (node (node (node (lf 9518817198302440800262) (lf 8633913990596238000266) (lf 7718199315) (lf 2048222)) (node (lf 9731956875) (lf 133603213615283) (lf 123709890928797) (lf 126453501706256)) (node (lf 1269787) (lf 68723839311925) (lf 59930564976683) (lf 16644333688)) (node (lf 1400995) (lf 1663051) (lf 2007157) (lf 15436636262))) (node (node (lf 4764917767) (lf 26941189349391) (lf 16443482325) (lf 3326211)) (node (lf 7674638256168252850316) (lf 16443154611) (lf 1013431976714764448) (lf 10201374744)) (node (lf 1286173) (lf 516151) (lf 1126029664987136170) (lf 136351119769646)) (node (lf 30239724199943) (lf 14832771277) (lf 974963) (lf 16107044954))) (node (node (lf 900812294652559497) (lf 96768768655502) (lf 8120901705) (lf 3227973)) (node (lf 14161436819) (lf 12282405017) (lf 1876195) (lf 10469720092)) (node (lf 34087008157718) (lf 1646787) (lf 7584210991) (lf 12482773050)) (node (lf 8486322021408760414342) (lf 114362766901390) (lf 8389615731) (lf 16108003440))) (node (node (lf 86321394720907) (lf 132503030800529) (lf 50033349713947) (lf 3309941)) (node (lf 83573018345606) (lf 138001394393259) (lf 1908841) (lf 1335360)) (node (lf 53330676293661) (lf 15503777927) (lf 132506990543024) (lf 15033172032)) (node (lf 32438747488267) (lf 14027399313) (lf 4722929499901061333052) (lf 133057014022256)))) (node (node (node (lf 1597575) (lf 11879686315) (lf 133055068520594) (lf 8658067521)) (node (lf 11745222795) (lf 133602945163411) (lf 123160135041180) (lf 136349106503696)) (node (lf 3959644179) (lf 103916399599773) (lf 4501501009324950503466) (lf 102266258800686)) (node (lf 1384611) (lf 15772262603) (lf 112434528969722038816768052) (lf 16107724912))) (node (node (lf 10134610055) (lf 61026049810447) (lf 7986683927) (lf 3195173)) (node (lf 1812111379) (lf 12685058197) (lf 1859683) (lf 131951596797976)) (node (lf 103914386186381) (lf 4722659250934311682080) (lf 1941613) (lf 12214362166)) (node (lf 96218610196615) (lf 14832738445) (lf 974903) (lf 15033213024))) (node (node (lf 5033287691) (lf 35737416622121) (lf 136904298930389) (lf 3211591)) (node (lf 99516339658901) (lf 16711606425) (lf 1892455) (lf 128653330300956)) (node (lf 1318945) (lf 1745097) (lf 13503521126143666995246) (lf 123157785346106)) (node (lf 1384615) (lf 1712209) (lf 8255332459) (lf 16644874360))) (node (node (lf 112710479126669) (lf 1080961229026295952) (lf 549489187821797402) (lf 83572547584016)) (node (lf 48930482233367) (lf 138001260044443) (lf 132506789404841) (lf 1335386)) (node (lf 123705863938201) (lf 5973352521) (lf 64329148424243) (lf 15704342592)) (node (lf 102816082665643) (lf 132506252353741) (lf 1056891) (lf 16241361010)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 6241820693) (lf 8657969249)) (node (lf 88520417992841) (lf 8929061900174174208146) (lf 53332555800657) (lf 95667712540696)) (node (lf 6107389979) (lf 103915929829532) (lf 138004616011979) (lf 11677679662)) (node (lf 1482921) (lf 1679437) (lf 136905641074869) (lf 16644595832))) (node (node (lf 13355901063) (lf 4058562945784431820814) (lf 64877092192278) (lf 3211559)) (node (lf 10403094675) (lf 531458844581576726) (lf 133606435250403) (lf 10469269532)) (node (lf 8117288054694580748428) (lf 614467) (lf 130307900154029) (lf 12214640694)) (node (lf 127004935774343) (lf 14966988999) (lf 576527280676700248) (lf 131956428636256))) (node (node (lf 13624254603) (lf 35737416572945) (lf 123709622395033) (lf 3244363)) (node (lf 3691192343) (lf 136351657132200) (lf 128108608643239) (lf 10469998620)) (node (lf 6509830173) (lf 1876181) (lf 62129856716849) (lf 128655343566906)) (node (lf 11879653513) (lf 53331750363153) (lf 8255266875) (lf 131956831289446))) (node (node (lf 1171471) (lf 32439284424723) (lf 68725987057755) (lf 100065222246416)) (node (lf 119307817394327) (lf 1126003273486385306) (lf 136905372803241) (lf 15435874339)) (node (lf 123156108116120) (lf 15638012103) (lf 4501537041969656250418) (lf 1015872)) (node (lf 129205167038635) (lf 123709085524113) (lf 1007735) (lf 129205167038635)))) (node (node (node (lf 1006706695) (lf 15906349229) (lf 14295916693) (lf 3187075)) (node (lf 114910844690577) (lf 7852236853) (lf 576514084792041504) (lf 10201096216)) (node (lf 85772310036618) (lf 532543) (lf 138004481728683) (lf 126455514972206)) (node (lf 1876149) (lf 14027432139) (lf 8121147495) (lf 827482))) (node (node (lf 110511187435657) (lf 97318524477583) (lf 5973385241) (lf 3326259)) (node (lf 12013723795) (lf 12282388631) (lf 827491) (lf 102265050841116)) (node (lf 8117414157133615890572) (lf 1663171) (lf 1067481769849749676) (lf 131953610063926)) (node (lf 127005875298439) (lf 13624729743) (lf 16712114393) (lf 15436914790))) (node (node (lf 11476885643) (lf 97318524493969) (lf 1008925627771322520) (lf 3318163)) (node (lf 188423) (lf 4501284810151336230938) (lf 127558852821158) (lf 12215148598)) (node (lf 4362346513) (lf 6912794631) (lf 132506789224625) (lf 12483264570)) (node (lf 15637749897) (lf 16174948557) (lf 16846250171) (lf 131957099724906))) (node (node (lf 3154239499) (lf 102816619602099) (lf 68725718605853) (lf 13087408144)) (node (lf 10805780617) (lf 35738222026797) (lf 9150666052578913616040) (lf 16107462768)) (node (lf 352291) (lf 14027399305) (lf 1126034063570518194) (lf 15033983072)) (node (lf 129204361715851) (lf 1728595) (lf 974911) (lf 129204361715851))))) (node (node (node (node (lf 1138823) (lf 8633913991695749628042) (lf 133604958691475) (lf 8658067577)) (node (lf 96216999387271) (lf 133602810945683) (lf 123709890863261) (lf 128652524994576)) (node (lf 3959660571) (lf 68723839311917) (lf 61030076801099) (lf 1015843)) (node (lf 1466531) (lf 58829979623499) (lf 68727597867123) (lf 15704342595))) (node (node (lf 9597689991) (lf 61026184060971) (lf 16443416725) (lf 3244303)) (node (lf 7674638256168252850312) (lf 1548469) (lf 1013431976714698912) (lf 15369175064)) (node (lf 33537319477275) (lf 516143) (lf 1062978719843958954) (lf 11677958190)) (node (lf 56628540203047) (lf 15906513101) (lf 7986896951) (lf 16241279066))) (node (node (lf 1138699) (lf 96218677297294) (lf 5973286937) (lf 3293509)) (node (lf 7748434236364146507923) (lf 16711606453) (lf 1908965) (lf 123155772080156)) (node (lf 34087008157710) (lf 1679555) (lf 7449960551) (lf 12482797626)) (node (lf 1384489) (lf 122059750981774) (lf 8389615723) (lf 16241279077))) (node (node (lf 95117487743115) (lf 797232803100295312) (lf 549489738181656650) (lf 3252619)) (node (lf 100065759912082) (lf 102816351084699) (lf 66528037642343) (lf 1597475)) (node (lf 53330676293657) (lf 1035937878814244998) (lf 132506722107568) (lf 827456)) (node (lf 58827831894059) (lf 16175079633) (lf 4722929499901061201980) (lf 136355548954736)))) (node (node (node (lf 1204363) (lf 12684992683) (lf 1744981) (lf 8658034801)) (node (lf 11745222791) (lf 133603213598867) (lf 121510263619740) (lf 9664692240)) (node (lf 6107127827) (lf 103916332548268) (lf 4501501008774590709802) (lf 11677466670)) (node (lf 1417379) (lf 13758980235) (lf 136905641320661) (lf 16241279043))) (node (node (lf 11208351879) (lf 61026049777679) (lf 7986634775) (lf 3227941)) (node (lf 5570224147) (lf 16443220149) (lf 63229100089443) (lf 133051108442136)) (node (lf 121508719763613) (lf 576496490592469024) (lf 68727060930667) (lf 13087719478)) (node (lf 127005338443943) (lf 15906480269) (lf 2039929) (lf 15369764960))) (node (node (lf 5033385995) (lf 35737416622097) (lf 123709622493337) (lf 3342663)) (node (lf 117108525703317) (lf 16711590041) (lf 4353927054535982596134) (lf 131951865233436)) (node (lf 2214830105) (lf 1876169) (lf 1974385) (lf 12483076154)) (node (lf 11342766217) (lf 62128917192781) (lf 8255332443) (lf 1015909))) (node (node (lf 918820095555379338) (lf 1080961228892078224) (lf 1810525) (lf 85771570872336)) (node (lf 396334361072549908) (lf 846779546229620890) (lf 136904835915977) (lf 15033172003)) (node (lf 123705863938193) (lf 5436416009) (lf 4501537042520553046098) (lf 16107044928)) (node (lf 96218878664843) (lf 123709085556881) (lf 1056887) (lf 16644014200)))) (node (node (node (lf 1597587) (lf 11879686285) (lf 14564368595) (lf 8657969217)) (node (lf 97317584773263) (lf 1482805) (lf 53332555800609) (lf 100065759117336)) (node (lf 85232590957988797898440714) (lf 4362592315) (lf 138004616011947) (lf 123156980039726)) (node (lf 1876137) (lf 5436448843) (lf 1103514964915290292) (lf 1015875))) (node (node (lf 13356032135) (lf 4058562945234340462606) (lf 64876689539094) (lf 3244331)) (node (lf 12013707411) (lf 531458844581478422) (lf 8634112179769926238370) (lf 10940022812)) (node (lf 8117414157133615939732) (lf 680003) (lf 132507057627309) (lf 15369420854)) (node (lf 100617059360903) (lf 14027382927) (lf 576527280676601944) (lf 133055940280416))) (node (node (lf 10403045515) (lf 62126769446929) (lf 136904298930329) (lf 3342667)) (node (lf 204823) (lf 136351522816152) (lf 128108608413863) (lf 11677319203)) (node (lf 2214797329) (lf 1026937276964864194) (lf 132507057856721) (lf 131953878499386)) (node (lf 15637815465) (lf 62128917192721) (lf 8255135803) (lf 133056342933606))) (node (node (lf 1140973579) (lf 63225878470707) (lf 53332555816989) (lf 102264245534736)) (node (lf 14563877015) (lf 1126002723126591642) (lf 9150666052579048063144) (lf 15436374118)) (node (lf 123156108116112) (lf 13490512009) (lf 134706483716275) (lf 737347)) (node (lf 129204227498123) (lf 132505178546321) (lf 1007727) (lf 129204227498123)))) (node (node (node (lf 1543626759) (lf 15906218125) (lf 14832836821) (lf 3195139)) (node (lf 6493974569610265067656) (lf 1482931) (lf 576514084523606048) (lf 13087473688)) (node (lf 102265051635858) (lf 4228341815) (lf 129207851638955) (lf 128654538260526)) (node (lf 1026919682631073954) (lf 14832738507) (lf 991351) (lf 1876058))) (node (node (lf 756688309946753158) (lf 96218744414351) (lf 6510288969) (lf 3350935)) (node (lf 14161207443) (lf 12282290327) (lf 860261) (lf 10469507100)) (node (lf 2214813719) (lf 1728707) (lf 1080994217999302828) (lf 133053121708086)) (node (lf 6715398561535624495238) (lf 14966939791) (lf 16712016089) (lf 15704342629))) (node (node (lf 13624369291) (lf 132503030849705) (lf 1117012018828214424) (lf 3228003)) (node (lf 450583) (lf 4501284810151336165402) (lf 1044962122311188646) (lf 12482723875)) (node (lf 6509830161) (lf 12027736542807803314182) (lf 132506990739664) (lf 548928)) (node (lf 1400875) (lf 14027432081) (lf 138004951548090) (lf 133056611369066))) (node (node (lf 3154239495) (lf 100617462112403) (lf 68725987057749) (lf 9664413712)) (node (lf 14563942553) (lf 35738222026781) (lf 1925227) (lf 16241279011)) (node (lf 417827) (lf 15638143177) (lf 1126034063570387122) (lf 1597541)) (node (lf 129205167022219) (lf 6107603027) (lf 909375) (lf 129205167022219))))) (node (node (node (node (lf 1204359) (lf 3288703019) (lf 133055135768770) (lf 8658067569)) (node (lf 9731956871) (lf 102816619585683) (lf 123160135106764) (lf 131951059927056)) (node (lf 6107144219) (lf 68723839311901) (lf 4501501009324950700106) (lf 1335420)) (node (lf 1859747) (lf 58829979607051) (lf 66528306159669) (lf 15705071722))) (node (node (lf 11208302727) (lf 26941189316623) (lf 9003002018649834406036) (lf 3244315)) (node (lf 7674638256168252833928) (lf 1482901) (lf 1013431976446263456) (lf 126454038577176)) (node (lf 103914654638235) (lf 576496490592567344) (lf 1126029664986939562) (lf 102266795671606)) (node (lf 88859811120682653817520134) (lf 14027432077) (lf 974951) (lf 16643981402))) (node (node (lf 1812062219) (lf 1450033) (lf 8120901657) (lf 3342661)) (node (lf 86321931657363) (lf 12282306713) (lf 1941733) (lf 15369207836)) (node (lf 34087008124942) (lf 1745091) (lf 7449960495) (lf 13087752250)) (node (lf 3288670247) (lf 122059750949006) (lf 8389615707) (lf 16242221170))) (node (node (lf 112709673787531) (lf 1080961229026328744) (lf 549489738181656602) (lf 3187075)) (node (lf 100065759912070) (lf 138001260109995) (lf 136905372803303) (lf 1597603)) (node (lf 53330676293649) (lf 5436416071) (lf 1085497268139327664) (lf 1876032)) (node (lf 58827026554891) (lf 15101206673) (lf 4722929499900524331068) (lf 16107143280)))) (node (node (node (lf 1335435) (lf 11611234445) (lf 6241820755) (lf 8658034785)) (node (lf 783705509597364358) (lf 6863008549520194945170) (lf 1843423) (lf 85772107743256)) (node (lf 3959644171) (lf 103916332548252) (lf 130307900334283) (lf 11677491246)) (node (lf 1482915) (lf 15772246155) (lf 136905641320629) (lf 16241942642))) (node (node (lf 13355835527) (lf 4058562945784431853606) (lf 64877092290630) (lf 3309861)) (node (lf 3422773267) (lf 1499191) (lf 106993846205060452603936802) (lf 136349643374616)) (node (lf 121506572181645) (lf 1597507) (lf 132507057873101) (lf 12214550582)) (node (lf 100616656707719) (lf 14027415751) (lf 4722911483303528562776) (lf 126458870415456))) (node (node (lf 10403029131) (lf 62126769446959) (lf 136903762026649) (lf 3162443)) (node (lf 954862087519248530) (lf 16711491737) (lf 4353927053985891008550) (lf 133051376877596)) (node (lf 2214830097) (lf 1745101) (lf 62129856946257) (lf 15369453626)) (node (lf 15637749927) (lf 53331750395921) (lf 8255332411) (lf 1876092))) (node (node (lf 918828891648401546) (lf 1466419) (lf 53332555817045) (lf 10939924496)) (node (lf 396334361072549896) (lf 1126003273486450858) (lf 136904835915945) (lf 15033720928)) (node (lf 123705863905425) (lf 14027399367) (lf 4501537042520553046066) (lf 16241279040)) (node (lf 129204361732267) (lf 132505178579089) (lf 1056879) (lf 129204361732267)))) (node (node (node (lf 873787397950750854) (lf 15906250925) (lf 14832804051) (lf 8657838145)) (node (lf 114908697043081) (lf 4094074931) (lf 576514084792107088) (lf 102264782405656)) (node (lf 102814874558611) (lf 4362592311) (lf 130307900137643) (lf 11677769774)) (node (lf 1482925) (lf 7315497035) (lf 1117027413064843444) (lf 1597564))) (node (node (lf 7305658333200028598407) (lf 97318524510375) (lf 1777753) (lf 3162419)) (node (lf 14161191059) (lf 4353710854812276670486) (lf 8929260084949279064226) (lf 95667980976156)) (node (lf 8117414157133615939724) (lf 811075) (lf 1080994218402152652) (lf 126456051843126)) (node (lf 127005875364007) (lf 14966988943) (lf 136905641238745) (lf 136354475212896))) (node (node (lf 11476787339) (lf 97318524526737) (lf 136903761928345) (lf 3211601)) (node (lf 3691192343) (lf 1531963) (lf 127008828350631) (lf 11678277678)) (node (lf 4362346521) (lf 1630279) (lf 132507057856689) (lf 133053390143546)) (node (lf 1384585) (lf 12396716465226405969936) (lf 16846315755) (lf 136354877866086))) (node (node (lf 1140973575) (lf 92484965266054652776169490) (lf 68725718605909) (lf 9664200720)) (node (lf 10805780629) (lf 1548349) (lf 8855486620552901755048) (lf 15704809578)) (node (lf 123156108083344) (lf 14564335817) (lf 138005018599603) (lf 1597530)) (node (lf 102816082649227) (lf 132506252353681) (lf 1007679) (lf 102816082649227)))) (node (node (node (lf 2617368583) (lf 8707709976289488486540) (lf 16443449557) (lf 3227907)) (node (lf 7674566190327676371080) (lf 12685058227) (lf 123709890961617) (lf 10201284632)) (node (lf 102265051635850) (lf 516155) (lf 138004481532075) (lf 131953073193006)) (node (lf 1368103) (lf 15906480331) (lf 8121147447) (lf 15435874394))) (node (node (lf 900812294115631238) (lf 96768768688294) (lf 8120967257) (lf 3178821)) (node (lf 12013756563) (lf 100617327796375) (lf 893029) (lf 10469531676)) (node (lf 2214780943) (lf 1859779) (lf 7584211051) (lf 136351656640566)) (node (lf 8486322024707362447522) (lf 14966907023) (lf 136905574121688) (lf 15705350250))) (node (node (lf 13624500363) (lf 132503030849681) (lf 51133398278219) (lf 3309923)) (node (lf 100615582834835) (lf 4501284809600976371738) (lf 127558852591782) (lf 12483584058)) (node (lf 6510092321) (lf 15503794375) (lf 132506990739632) (lf 1597504)) (node (lf 32438747504683) (lf 15101206729) (lf 68727329366109) (lf 136355146301546))) (node (node (lf 9961448974183116652550) (lf 133602945179827) (lf 68725987057741) (lf 123154966773776)) (node (lf 14563877001) (lf 68723839311931) (lf 61030211084363) (lf 16241680498)) (node (lf 811043) (lf 15638012041) (lf 1099011914909499570) (lf 1876163)) (node (lf 6862972516324592599178) (lf 7718264915) (lf 576527830432464958) (lf 6862972516324592599178))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fbe12882550e19 0x1fbc338824f0ced 0x1c6c04486828fdf 0xd523f8c5410a86) (w 0xdbc1e247f386ee 0x150c38d47f58792 0x152438f47f78fa6 0x8c23fbc7f70a82)) (q (w 0x93419647f980f2 0x1ebc27287b68ff7 0x1ffe08981428ffb 0x1e9c3ac815f0636) (w 0x200e1ee83c49003 0x40c17848058112 0x202612a832c900f 0x1362405c1130e95))) (q (q (w 0x166c2d7480d8966 0xc5c384480f89ca 0x44c3a848118632 0x17542ff48138f3e) (w 0x205e18d8146902b 0x17fa40cc1cb0581 0xc5c158481b8a82 0x207e0e784fa903b)) (q (w 0x1fca410c59f0b61 0xd52411c3c70736 0x912412c3dd07c6 0xf2c24e482783f2) (w 0x20ae127832c9053 0x20b60af80dd0ffd 0x16ba417c19f0581 0xc8c394483189c6)))) (q (q (q (w 0x17442e987489067 0x14fc2a287d2906b 0x16742d387d6906f 0x20ee08981449073) (w 0x1674391483d82be 0x16742d5873e907f 0x208e41183c89083 0x210e2cd859f0e6d)) (q (w 0x210c39f85a90fad 0x21160f282309087 0x211e0af815b0cfd 0x21260c2828d002d) (w 0x18da425c3e7078d 0x62413c86290cce 0xdcc26a84f88c6f 0x213e17f8326909b))) (q (q (w 0x201a428c2a90b2d 0x34c0a3480785ee 0xa3a429c32302b2 0xbfc1944855853a) (w 0x5ac3b1485782be 0x216e1f2855c90b3 0x139c42ec1b709b5 0x1c34394876910bf)) (q (w 0xcaa430c7710eda 0xf9425348638636 0x219e18a832a90cb 0x129a434c2d9056d) (w 0x171c3ad486b87e2 0x18243b9486d8e92 0x182c3dc485990b2 0x5ac42c861710df))))) (q (q (q (q (w 0x1ddc375801690b3 0x1d2408b81190dd7 0x1c1c3cb801690e3 0x1d7c371801690e7) (w 0x1bbc3bd80168dc7 0x1d1c36f80168ddf 0x47c006811c8dbf 0x47e1ec8354823b)) (q (w 0xb6a378c6f1002d 0x16743f6487584de 0x21e62d5872890ef 0x1b6e39686db002d) (w 0xb0243dc5ab0e81 0x10fc39f487d836e 0x16743db487f8e62 0x220e2e185e49103))) (q (q (w 0x672442c63f0681 0x1d62383c7cf0e0e 0x115442048878b3a 0x7dc04582449113) (w 0x223602a82449117 0xbbc05f82b9002e 0x15ea447c1eb05e6 0x224e26188918992)) (q (w 0x2256178805b05dd 0x1c3244bc1f9047d 0x7e429348998642 0xc5c398489b8bb6) (w 0x16643b7489d8ec6 0x168c3b7489f8ee2 0x228e25985229143 0x1602452c48f0c05)))) (q (q (q (w 0x18143b848a78966 0x139c3f348a98c16 0xffc23348ab8fb2 0x1d8c3078770915b) (w 0x185c30887b6915f 0x13ac26f48af915e 0xce41b248b1835a 0x1d4c2ea87a09167)) (q (w 0x15043c54835906a 0xc7c38548b58f06 0x137a45cc325116f 0x6dc12248bb836e) (w 0xf141b2805f117b 0x1e7a45fc08b078e 0xbf436948c187fe 0x170c2ff48c385fe))) (q (q (w 0x1d841ff876e918b 0xc9438648c78bb2 0xcfc27048c98636 0x223417948cb8672) (w 0x5a446c60103ee 0x1ec2466c6d70e22 0x41c3cc48cf895a 0x13242bc48d18d8a)) (q (w 0x7dc12048d38986 0x8ca46bc08b11ab 0x14cc29248d9864a 0x157246dc38b03de) (w 0x6040e048dd8a6a 0x157c1bc84f88383 0x15043ed48df8ac6 0x9ec17748e18a8a)))))) (q (q (q (q (q (w 0xddc1be856491c7 0x1f6c2a3871e91cb 0x150c29f871c91cf 0x149c25c48e791ce) (w 0x1c8a474c01100ba 0x151c3d848eb887e 0x1e62477c71511db 0x23c636287b908f6)) (q (w 0x23ce106821b0a4d 0x23d626383a50a79 0x23de1a5834f07f1 0xad247cc5850b65) (w 0xd8c1e348fb81ae 0x23fe183832891fb 0x272480c27505b5 0x1422481c05100ae))) (q (q (w 0xe9429d49058a5a 0x6540ec85650abe 0x24260e88264920f 0x242e39781a50f3d) (w 0x14ea486c26f05dd 0xa94178490f898e 0x199c30c4911853a 0x62400186291227)) (q (w 0x7860f081e7122b 0xa0f3c2470465 0x22ca30dc61b0c32 0x14b42f3491786de) (w 0x246e01983c69233 0x245e1e489170789 0xcaa48ec20b0405 0x9bc159491f848e)))) (q (q (q (w 0x248e17b83289243 0xcb2492c19f0569 0x6040df4927848e 0x1d640f28722837f) (w 0x24ae1f083549253 0x12da496c1a50469 0x14a225bc1870986 0x14a2497c05b00ba)) (q (w 0x902498c05700b2 0x85c120493383f2 0x8341098240926b 0x24e60e48240926f) (w 0x157249dc3e1078d 0x199c327493d89d2 0x25061f284a0927f 0xbc24a1c4e30b69))) (q (q (w 0x93434349459246 0x111c2da49478e3e 0x88412789469293 0x251e3f789469297) (w 0x13624a6c3011231 0x72c0e0494f86be 0x254e18086bc92a3 0xd524aac4e50b61)) (q (w 0x65c1364957883a 0x158c0ea84f892b3 0xf942b1495b8aba 0x257e228835492bb) (w 0xb524b0c5850ad9 0x7943a149638322 0x259e20b835492cb 0x25a62df82a90b29))))) (q (q (q (q (w 0x9a6135819104d1 0xb42135c2750ae1 0x76427b496b853a 0x6f426d44f78b7e) (w 0x47e1ef811e92db 0x14824b7c3e50781 0x1a4400b49718bb6 0x244c31f46918d3a)) (q (w 0x2452489c3410006 0x5a139c27104e6 0xfc41aa418b8316 0x16fc264896887e3) (w 0x25ce255857a922b 0x128a4bac2890581 0xd3c22e84a70746 0xa2417a49778692))) (q (q (w 0x25ee2c185e492f3 0x12d24bec47b0bcd 0x185c3b944b58986 0xd3c245497f8c12) (w 0xf5424e44898912 0x260602e83c88917 0xa940f981cb0339 0xa2417882f50582)) (q (w 0x261621185789307 0x16fa4c3c2fd10cd 0x1e4339498983b2 0x17543d1498b8e12) (w 0x263e0818142931b 0x16024c8c0d50285 0xb6a4c9c5d90512 0x17fa4cac31f05fe)))) (q (q (q (w 0x18242ff49978b32 0x266e30588fe9333 0x14ea4cec6110651 0x18542ff453b8752) (w 0x143416c8572933f 0x14fc296850685b3 0x123c4b749a18b8a 0xa41ba804092df)) (q (w 0x268e273856486eb 0x2696089831f0285 0x269e2f6842b0931 0xf5a4d4c11308d1) (w 0xc1c480770a7e 0x19a430c864f0cae 0xd0431f86410cce 0x244a30cc3950096))) (q (q (w 0xd521fec40107fa 0x257a200c453089a 0xfac1f8463f8896 0x157410b853a87e3) (w 0xab417746418aca 0x4140a1464f8546 0x11242da4657863e 0x1764301495f89ca)) (q (w 0x171c23984689357 0x24e649c8244935b 0x26be02e80550789 0xe24311863d0ca9) (w 0x166c2ff46558006 0x26ce144857a9363 0x16340ce853109f5 0xa8c2cb49b58b22))))))) (q (q (q (q (q (q (w 0x17824dbc5790b02 0x14a24dcc4730b8e 0x26ee25985d7071e 0x16040fe8591051d) (w 0x1b5c25989bb0af2 0x10ca4dec00d0bae 0x34421949bf81ae 0x270e08381429383)) (q (w 0xa744e2c5310339 0x1c924e3c98909ee 0x37421949c98c0a 0x20c41483c29397) (w 0x273e2398724939b 0x274e0ac89d18932 0x271c21b844f0d26 0x1c6436b858d0afa))) (q (q (w 0x123c38a87130bae 0xf3c1fe843093ab 0x123c4e68714879f 0x19c41e7849c939b) (w 0x10cc1ac835b139a 0x11438b86d50e1e 0x1c54389871b0b52 0x1c321e7c0dd091e)) (q (w 0x23ac1e789cd82be 0xf3e247871513aa 0xf3c4eac6090e49 0x1c4424783650e2a) (w 0x26421e7c9bd0e12 0x113c4dec69302b2 0x1b5c2c6857d138e 0x50a4ebc5d70e32)))) (q (q (q (w 0x276e19189d981ba 0x27762eb81fd12f1 0x6c44efc4eb09b5 0x16440ce853d13c3) (w 0x12cc4dd857903ea 0xd3c2eb87190dae 0x123c4eb871483eb 0x275e23984989377)) (q (w 0x1c4c24789d10e29 0x44c4dd88eb139a 0x123c38988b90e2a 0x17fa4ddc9dd0e16) (w 0x7d44dd49d19172 0x22e44de49bb879e 0x15f44e38289089e 0x175c38c86d70b1a))) (q (q (w 0x127438a49bd8206 0x23ac4e683cb091e 0x123c1e18715137a 0x1c441b289bb00aa) (w 0x1c524ddc3cf03ea 0x271c31f89bd93aa 0x2724391858d0afa 0xf3c0fa89bb13ab)) (q (w 0x175c38887190dae 0x56434941f5869e 0x7d61c781f4879f 0x21242c0851105e9) (w 0x27344d249bb8bae 0x123c389871501ba 0x26ee38889bb0e16 0x1c524f1c4730bc1))))) (q (q (q (q (w 0x26e624787131372 0x120424c49e58a56 0x171c19185fe93cf 0x160c4f2872493d3) (w 0x175c4dd80bf0afa 0x1b5c38881f5002e 0x212410881fe9377 0x27962eb85810a52)) (q (w 0x1c4438c86d713a9 0x1c524eac34f0bae 0x26e439249eb891e 0x1c24145857d0b06) (w 0x279425989d51376 0x7d400b852b0bae 0x1c524dcc6d70e22 0x1724247871313c6))) (q (q (w 0x1c8c392870b1392 0x16042c1858d1092 0x7d44dc850f0af2 0x7d629585d70e22) (w 0x26424dcc9d30e25 0x26e434949bb8206 0x10dc31f844f0e2a 0x1b5c2c6857d138e)) (q (w 0xd3c2eb87110e32 0x271e4e684989373 0x1c4c38a88eb139e 0x191c1a049cf891e) (w 0x274e2e485fe8c8f 0x277a4dcc9b9139d 0x273e0ce853d0366 0x26d426c803509b5)))) (q (q (q (w 0x15e42c889cf0322 0x26d61a785d70966 0x7d44da89d51371 0x1c7a0fac7190dae) (w 0x175c301480f901e 0x13da0fac1f5136b 0x278a4dcc989138a 0x1c942e385830a56)) (q (w 0xbfc0b28328938b 0x27561e5849a939f 0x3744efc3230565 0x27b60ae849c93cb) (w 0x171c2ff49ef8ce2 0x27ce0fe884893e3 0x7fa4fac47b0d6d 0x17fa4fbc28f001a))) (q (q (w 0x203c38d49f98b4e 0x27ee0b28498901f 0xf024fec1131329 0x125a4ffc3c5005e) (w 0xcc1e44a018796 0x28161f289fe9407 0xd924fac9f51351 0xf0a503c3c113fe)) (q (w 0x22e44fc436586ca 0x282e47584969413 0x283602b89f303fd 0x27a4384828913a1) (w 0x35421949d18b8e 0x10dc22a8693141f 0xc8c14487089423 0x181c4e84a139172)))))) (q (q (q (q (q (w 0x1c6c2d387f70e3e 0x163c164819c93a3 0x15f44f4870910a2 0x175c36b85a713a2) (w 0x1c9438f86070a66 0xd5429787f70e36 0x1c4c38c871103ea 0x6c44f989f693a3)) (q (w 0x13bc26c84db006a 0x14a4151819d0b2e 0x274425985790b02 0x7d41aa839f0a66) (w 0x175c38887190dae 0x2746089846683eb 0x27a623986091401 0x27de1d483a50941))) (q (q (w 0x1c6a50ac38308c9 0x260c3844a178b4e 0x1c6436b88b90646 0x2f406085ff0bae) (w 0x1c4438984090b8e 0x184c50b87f703ea 0x260e392834f0e3e 0x1c7c3098473138d)) (q (w 0x1c4c27b88eb0e4a 0x260c1aa84150832 0x27ac0fa87110e32 0x181c3924983936a) (w 0x1c3422089fa942f 0x1b5c4dc82cd0d26 0x1c942398419082a 0x260c29783550e26)))) (q (q (q (w 0x260e0fa87190e22 0x260c4dcc8eb138d 0x27ac392871308e6 0x23ac24c4983936a) (w 0x27ee305870c938f 0x14a24c1c7251306 0x14f423282110706 0x136a50cc409069e)) (q (w 0x136a50dc4ef0396 0x287e2778a1d8362 0x28862c7827f0af5 0x2862321c6430681) (w 0x175c4e2857b0186 0x171c4c184b307f6 0x1c440fa872508e6 0x1c4c4da89eb0e32))) (q (q (w 0x28661b184e0938b 0x207c2704a238366 0x44c16e481f89b2 0x289e24789b4944b) (w 0xf12514c4e70b7d 0x5c1c78529141a 0xf1a506c4b30bae 0xd8c2708a2b805a)) (q (w 0x27a2506c4b3141a 0x2504506871511d6 0x1c9429887110dae 0x1c5423989b893d3) (w 0x15ec51489e9091e 0x105420c84170e26 0x14bc3928355080a 0x175c3888719138a))))) (q (q (q (q (w 0x27164c184b303ea 0x18fc1aa84190b7d 0x1c7c38a852f09ce 0x1c8c39286070c12) (w 0x1c644c189c51392 0x11920fac1f50e22 0x44c16f498388e6 0x27a61c58a06938b)) (q (w 0x17fa506c355023e 0x1c6c2d38a2d8fee 0x9fc2be4a2f8b8e 0x23245174a318b1e) (w 0x1c94389871f142e 0xd063228340942f 0x16ba322c4730e25 0x1396272859b0c1a))) (q (q (w 0x2152517c1590931 0x28c42be8283050a 0x13cc105819d0b1e 0xf6c293855d0ac6) (w 0xd5450b85d70716 0x1b5c38c81f50e22 0x28c6239849a850b 0x57439287230c1e)) (q (w 0xfc41f787150ce2 0x7d4142895b0796 0x285c38c871106aa 0xcb438642858e26) (w 0x26a62ea89a8942f 0x15f450985a713e1 0x1c6c2eb82850b1a 0x113c51786929467)))) (q (q (q (w 0x27542b14a2f886e 0x28d6293820b139a 0x158c12389cd142d 0xa740ce8a350762) (w 0x17f43fb8a2f1312 0x1c6436b84731466 0xa142c6857d03ea 0x26d44f589b50bae)) (q (w 0x27ec39242858e4a 0x27ac142871293d7 0x27ee0378138850b 0x203e4078a0112b5) (w 0x27c250bc15f0931 0x1c6c3fb87250b36 0xfa44f74a2f9392 0x23ac517895b0796))) (q (q (w 0x123c3898a130e2a 0x26d42eb87190afa 0x7d414287231392 0x1c4c239880e93df) (w 0x1c94247871511d6 0x26d438c89ef0b06 0x7d414287231392 0x203e236849a850b)) (q (w 0x2726252841d094d 0xa2c0c884fb12d9 0xd8c424801703fe 0x16042bc858d103e) (w 0x123c4a0496d80be 0x107c211896d1283 0x15e438887190dae 0x25b61c583548daf)))))))) (q (q (q (q (q (q (q (w 0x148438887190dae 0x175c14288a30966 0x23ac2d949ef83ea 0x1c8c2bc8583107e) (w 0x175c25985790b1a 0x25b44f78715050a 0x12cc29087190e22 0x27be14285d703ea)) (q (w 0x1c7c509c4e70ab9 0xe6c39289b70c0e 0x1c4438c86d706aa 0x228c29089ef137a) (w 0x7d42eb82850966 0x1b5e30385fe850b 0x119a4dec10305e9 0xcfc25b49ef820e))) (q (q (w 0x12d60c384b4896f 0x6f2149c1850525 0xcf420441bd8302 0x165626485948813) (w 0xa4225cc1870971 0x60c0ff4291830a 0x80e0c1820283ff 0x101a100c1830401)) (q (w 0xcf42054407867a 0x70e0c081c28817 0xa3a426c4c51099 0x1324428428f830a) (w 0x165e264859690a3 0xe42102c1830409 0x131427a43918676 0x13ee26284fa89eb)))) (q (q (q (w 0x14da29ec4c70a79 0x131c29c4537898e 0x13e626284f88a73 0x247242ac18510a9) (w 0x175c451491d8306 0x7a60bd81e89147 0x162a1c4c3330711 0x5f413c458b8982)) (q (w 0x9de0be827684f3 0xd720bcc179034d 0x5fc25841a78662 0x12be0bf84ae86bb) (w 0x213a258c48f1409 0x184c245484f862a 0x18de0be86368917 0x2662416c3231059))) (q (q (w 0xccc32a49998b8e 0x22fe00888be8cab 0xada474c18711d1 0x5ec0f0431d863a) (w 0x28162e3846483c3 0x2652517c6170931 0xcd41fe49958b92 0x28ce2d589ca87fb)) (q (w 0x2312447c18d111d 0x183c4af48c58c16 0x28d62d585fe92bf 0xa4e7c315139d) (w 0x188c00146218c42 0x187630e80028c47 0x622001c61f0005 0x18ac0c4461f8c52))))) (q (q (q (q (w 0x18ae31681888c53 0x152a0c4c62f0311 0x199c324454b8cc2 0x18be33386308c5b) (w 0x1872318c6690ca1 0x19a4314461d8cd2 0x1926332865c8c53 0x18aa001c6650005)) (q (w 0x1994321462b8cca 0x188632d86208c87 0x18ea1a0c65b0681 0x18f4311463b8c7a) (w 0x6060c080168c47 0x5a0c7c18f002d 0x60c00b4187830e 0x6160c280168307))) (q (q (w 0x5a0c6c18d002d 0x1bfc00b463d8dea 0x196e37d80168ca3 0x5a32ec6b5002d) (w 0x1bdc00b46618e06 0x5e33780168ccb 0x672004c0090339 0x4c0ce400f801e)) (q (w 0x676373819c8027 0x12ba1aec33706b9 0x12ec1ae44af866e 0x12be25d84ae86bb) (w 0x12d2333c77f0de1 0x130c25c4669867e 0x19be0e7884c8973 0x6720c3c33f030d)))) (q (q (q (w 0x1e0c31e419d8efe 0x19463c786508c7b 0x197232dc78b0cb5 0x1e4c330465d8d82) (w 0x19963c386648cc3 0x213a00bc67b002d 0x167c40e46b58c16 0x1bc618f883c8dcf)) (q (w 0x23a237ac005117d 0x18244eb46f780b6 0x1bfe2cd895e8df7 0x10d2381c3570781) (w 0x30c204481d81ba 0x21362a285fe907b 0x85c0c884f90ac9 0x26ac45c484f921e))) (q (q (w 0x23a62ec88b8917f 0x257e00780090309 0x5ac34981131321 0x17442ff4a378296) (w 0x119c08486b69473 0x282251dc46d090a 0x1c6c2a286030bb2 0x289c38e87130ba2)) (q (w 0x28f602d82009413 0x1fbc51fc2ff10cd 0x140c2f44a418e1a 0x140e2e882dd08d2) (w 0x10c22f4c9eb1411 0x41c4ed4a0981ae 0x261620b89849487 0x29162bd84190b01)))))) (q (q (q (q (q (w 0x17fa2f4c48f0bd1 0x1641c84a4791ce 0x17fa524c3c70782 0x16742ff4a4b907e) (w 0x159410b890e949b 0x3643114a4f8aba 0x25f2528c14701b6 0x1634514497d8602)) (q (w 0x295647485fe94a7 0x1c7418089190e3d 0x134443a857e94af 0xf944b78a4f117e) (w 0x108c236838314ae 0x4243928301082e 0x42423484830d6e 0x21d623684830d6e))) (q (q (w 0x52c38f83e71481 0x21d425084a31282 0x239c52a48758e4a 0x17fa45fc5c1144e) (w 0x250c5274a418b82 0x1c8c41f88bf07ca 0x289c43a84370c7e 0x1c4438c83550bd2)) (q (w 0x1c4c2ec870b0b82 0x129243ac48f0c06 0x22fe24283ed02da 0x295623d83070bcd) (w 0x18e4281829904f1 0x1c2c31082ff05b6 0x36406d846308be 0x28cc219842f1356)))) (q (q (q (w 0x17442b486d50e1e 0xe0c1e08357070e 0xa66493856284f3 0x233222fc2ff0655) (w 0x118e00780130012 0x512281c3d910e9 0x41c4c8463980e6 0x25ce1378972919b)) (q (w 0x229252bc1571321 0x13fc2f348e991d2 0xc0423685d11496 0x174423484850d6e) (w 0x121435b810908da 0x1c94513871d10ea 0x23a445285d90e16 0x20fc13c870c9497))) (q (q (w 0x23a43928a270e3a 0x180428184a1086e 0x27d213cca4b114a 0x1c742e8845d02d6) (w 0x128425282790e4a 0xd3c5138a4b0a06 0x1764385860110ea 0x139c3204279914a)) (q (w 0x23a62e8894c907f 0x20fc38f852d12f9 0x1c6425284850d6e 0x2536392871d0ba2) (w 0x27d6273891f0ac9 0x11ec4fa88e90e3d 0x28dc35b48e985fe 0x25340a5870d11d2))))) (q (q (q (q (w 0x1c2c13c88b90a06 0x229430085d90e4a 0x21d42f48a270e3a 0x140e06e814684f3) (w 0x26722f4c0dd102d 0x9e4389487585ee 0x23a62258a5284f3 0x15b213cc9eb04f1)) (q (w 0x1734456494d895a 0x11b41ff89ee946f 0x173424186b713df 0x1c641aa87210e26) (w 0x1782525c2790e22 0x1406232856d0a02 0x10c252cc5cd0bfd 0x29762238a5b81aa))) (q (q (w 0x128a52fc16b0d26 0xc1c2f24a61891e 0x1614531c5cd08f6 0x1c32533c72314cb) (w 0x1482531c58514c6 0x84429e4a698a56 0x166452d4a6b8a52 0x29b6016818094b7)) (q (w 0x15b2537c59911f1 0x111c5374a718b06 0x13962c284e494e7 0x17fa53ac5cb0bfd) (w 0x5544c84a778b9e 0x1adc531872494f3 0x128c2cc83ff14be 0x292c39188a50c02)))) (q (q (q (w 0x195252fc2790e42 0x297c3894a7b872e 0x1c8c1ff8a5a94bf 0x297c2268693086e) (w 0x1c84388871906aa 0x267252dc71304f2 0xffc2b64a5f85fe 0x29fe06a814694fb)) (q (w 0x1936311864d034d 0x157a540c10313b5 0x168c2ff4a838a62 0x1c343f7845e950b) (w 0x2a1222fc71f0296 0x117c38585db11ce 0x1c9446483e70b82 0x128c13c87211282))) (q (q (w 0x292c45286010942 0x1c4438c83550896 0x11ec233445f94b6 0x17342324a4b820e) (w 0x20c6418855c94b7 0x28ba231c71908c5 0x13a426c4a8582c6 0x2a2615182f0950f)) (q (w 0x15722b7c4ab0add 0x26da1b7c37306de 0x1482545c5d70966 0xe8404f4a8d8966) (w 0x2a460af8328951f 0x14f2549c5c10c05 0x14a40fa82110692 0x136a54ac4b3151a))))))) (q (q (q (q (q (q (w 0x29254bc4e106e6 0xa7c1484a99848e 0xbca54dc2f505e6 0x2a7e0fe8a9d8232) (w 0x180a550c3f10949 0x7cc29e4aa38bb6 0x293a552c52912e2 0xcb2553c34909d2)) (q (w 0x27544fa4aa9928e 0x18ac31a81e893eb 0x136401a81bc83d3 0xa74149462b89b6) (w 0x40c0a246358582 0x100c06c84349557 0x2ab629785208807 0x1362557c4f106a9))) (q (q (w 0x10e424b4ab189da 0x113c1aa4ab388fa 0x108c4b4445788ae 0x2ade2738a29156b) (w 0x1fce20e83a30fe5 0x2ae61a584f112d1 0xb7255dc52f0ab9 0x7442314abd820a)) (q (w 0xbcc05f8290957f 0xde44b44ac185de 0x29643904ac38696 0x2b1e14382c0958b) (w 0x2b26184827b05e1 0x2b2e1a5834f08bd 0xbba55dc3f11575 0xbfc385828903e6)))) (q (q (q (w 0x1c3423185e505ee 0x18aa566c5d70592 0x1c6c2598acf9436 0x163c56687090b52) (w 0x2b362f985bf0b06 0x2a9a568c2ff13e9 0x14d42314ad386ee 0x2b5e14482f095ab)) (q (w 0x2b662c782830af9 0xf3e23182cd079d 0x2afa56dc0690139 0x2afe2ae85650a62) (w 0x15ea56ec21305dd 0x1c0a41ec579107a 0x1c0e21784650706 0x139c38d4adf886e))) (q (q (w 0x2b8638e854511ce 0x281a571c3ff085d 0x2b7a572c3c106e2 0x17342d183ff1402) (w 0x1c4c21b87210e2a 0x2b7e2d187209403 0xf22573c21103fd 0x24fc1c44ae98106)) (q (w 0x4f421a493f910a 0x19c2575c3c106ae 0x1c34098816700d2 0x262435b83cf019a) (w 0xd542c182f7024a 0x1c9456185e10bce 0x52c08187190e22 0x119c1c18aea824b))))) (q (q (q (q (w 0xffc2e6849b08ca 0x190c2c4856c879f 0x19242a584af07a2 0x1341c486530c62) (w 0x1c5c2328467072a 0xffc1e785cd0e1e 0xe2639284cb09fa 0x24fc1c983970249)) (q (w 0x11942338693009a 0x126c24b843d0882 0x1c3c38b87251566 0x1c841ff85cd0e2a) (w 0x2b1439083890796 0x13f438a8a0115be 0x14c41308562824b 0x2ae450a8a068713))) (q (q (w 0xffc2e687190e22 0xe4e56287f70e42 0x19c424d81670e19 0xe4c1cbc3cb07d2) (w 0x2b7c56281250fee 0x10ba092c7151402 0xd5c16586930882 0x151438d84d9159e)) (q (w 0x49438e84b915c2 0x1c4456f83ff158a 0x2822092c7210e2a 0xb2c56743938882) (w 0x12be2e5884c879f 0xbc2092c1250e25 0xab4178454b8176 0x10bc01181a68b13)))) (q (q (q (w 0xffc38140238862 0x192608981488c63 0x166438a88eb0c61 0x1c842e681250e46) (w 0x194c1e58a0a8ca7 0x49638981250e2a 0x14a4329c0570789 0xe2c5564a01871e)) (q (w 0x220e2c288829417 0x1782426c84d0e35 0x153e2c284970a9e 0x1c3250ac9b50249) (w 0x179c2ec870b05fe 0xd04331858a955b 0x14b42e28aac8683 0x2854301871f0e3a))) (q (q (w 0x255a2c5c1250e4a 0xb2c3844663873a 0x110434985ff0b56 0xa6c208834092af) (w 0xd061c783c48537 0x1782208c58d0af1 0x200a14dc5e70536 0xe7c2ae48038716)) (q (w 0x2ab624c8714942b 0xf02559c715139a 0xf6c4954ac58716 0xf842788a4e9257) (w 0xf6c46e4adf86aa 0xb145668adf08c6 0x1c242738a530592 0x1c442d385ab0e36)))))) (q (q (q (q (q (w 0x27a2231c7250e32 0x163c55f48dd8692 0x74456a49e98b7e 0x15742b28a4f0b1e) (w 0x213455fc4e71452 0x1c944da871d0b8a 0xe5c391843708c6 0x162c09287151566)) (q (w 0xe5e0e88564824b 0x162e1a4834f08b1 0x213a426c0dd1349 0xa7c147484f873e) (w 0x26e62d689b89567 0x256a50aca15149d 0x13a44a7484f909e 0x2b3614682f4929f))) (q (q (w 0x49609289b90e29 0xe424b3c39d12cd 0x13423349b980a6 0x1c5c24d83cd127e) (w 0x281421c843d0b8e 0xffc38784fd0932 0x1c8439287150e26 0x239c4cc404d8e3e)) (q (w 0x1c9439085a3009a 0x1c544e687150e26 0x4441ca8654809b 0x51423280db01b2) (w 0x43430c4655828e 0x186632a846508ce 0x27c42e387170936 0x1b5424c843d0872)))) (q (q (q (w 0x168c1ff84fd0e1e 0x1c5438987250e42 0x1c7e27383ce8cab 0x1c7c38d85451331) (w 0x12e424c84410d26 0x1c5438886550e3a 0x1c4c39085a30e4a 0x23ac37d404d809a)) (q (w 0x1c4c3928715009a 0xa12026c715139a 0xe0c2768a0507f6 0x1c942598a95079e) (w 0x1fdc2d38998879f 0x110434983cf0e36 0x1c4c39286010932 0x239c4ab8498879f))) (q (q (w 0x1c4c39285c7079e 0x12cc38f43cf938e 0xfec30c85fe8cab 0xf2c4f484f1050a) (w 0x10f421c84630936 0x1c5c27e8499086e 0x1c942e386d50e1e 0x2afc1ed8ade850b)) (q (w 0x15142df871b0b1a 0x1c7438c871115c2 0x2ab421b84630bfe 0x1c4c39285c7050a) (w 0x1c54092804d079e 0x1c544e68715138e 0x4961378572809b 0x137a142c1bb1431))))) (q (q (q (q (w 0x1c921e7c1bb06c6 0x13602687150c8a 0x6f2231c35f1561 0xe7c1e046198392) (w 0x1b561b083c68c8b 0x1c3238bc3ff0861 0xf1c0398a7f02ae 0x117c20083710d26)) (q (w 0x47c24784a7117e 0x5b438887191596 0x20e42ff471b809a 0x1c7e42482f08e3b) (w 0x123c1e3837108b9 0x1c640268acb023e 0x168c508493f8e22 0xdc413c8721127e))) (q (q (w 0x47c24783c706ae 0x1c4438c804d1596 0x168c06a8716927f 0x271e0398a7e92af) (w 0x52c0b58693127e 0x47c24784a1094a 0x1c4438c804d1596 0x100453f8692927f)) (q (w 0x129c1b883c700e6 0x123c49f848508be 0x1c640268acb023e 0x100434981550e22) (w 0x2b2c08f848f094e 0x1c6c33887110e32 0x117e026893f090a 0x11941ff89ab0e41)))) (q (q (q (w 0xf141c189a90e16 0x1c64565811f091e 0x1c942e3804d0e22 0x52c0b58693138e) (w 0x24fc236871308be 0x168c381445f809a 0x47c247843707fe 0x1c4438c804d1596)) (q (w 0x1c94389847b0b86 0x1c2a338c45f0d6e 0x25a426889711476 0x15a45238a630e46) (w 0xd2450383c113ee 0x19c4250848d073a 0x1c4438c8acb023e 0x170c1ff85a3091e))) (q (q (w 0x13435b87250e26 0x2adc533470388be 0xe74503870d0e06 0x19c4250848d0692) (w 0x2b2c08f848f0e26 0x1adc3888719009a 0x19c6392856908be 0x52c34989c7078d)) (q (w 0x1284252845306e2 0x2b2c08f848f091a 0xd2422f87110e32 0x134338872104f2) (w 0x9e61b88a48809b 0x9de13b863b0c8d 0x296a22fc42306a9 0xea42ae463b87fe))))))))) (q (q (q (q (q (q (q (q (w 0x27ac026467186aa 0xc7613a831c809b 0x18fa349c4e709b1 0x55453f470387b2) (w 0x17ec2f888f88e17 0x1c661d0806e8e23 0x60238dc4b3103d 0x12d2391c031017a)) (q (w 0x12d60fc82430372 0x28ba392c4730e81 0x275c3a048f988e6 0x25a60fb82f2927f) (w 0xbd24d4c481145d 0x112437d49cd83f2 0x27ae259852893d3 0x1cba4fbc3070e81))) (q (q (w 0x110424e4a1188e6 0x24662e289189477 0x187a48fc91f0481 0x1882523c2490496) (w 0xd52531c10d0222 0x1284533c4850906 0x2a1623a8a8494ff 0xbd254ac5a114ed)) (q (w 0x1b6a556c2f3053e 0x2ac639a8013001e 0x1ca255fc9f70d71 0x28443a04a17942e) (w 0xb411d86189423 0x2b2e0af87288c33 0x28442f78437142d 0x3540ad881695ab)))) (q (q (q (w 0x1c2404486730e52 0x143c26e87370a92 0xf042b2855d0c32 0x1cf2570c073091e) (w 0x1cdc4068aeb92ae 0x1cbc570873b0a82 0x123c34a88231492 0xddc56a873108a6)) (q (w 0xd241a5837d06e2 0x208e21b87350e5a 0x1cec2b2861909bd 0x1ce42a287370a7e) (w 0x158c1cf8a4895c3 0x2922576c4e10c32 0x12e45764aef869e 0x1cdc29f873b0e5a))) (q (q (w 0x1ce41e383c10a8a 0x91c2f78a3e95db 0x1d04393815b0ac6 0xe7c39486030bb2) (w 0x19cc5768aef06aa 0x1cb41e083c70112 0x151c38488230e6a 0x2bb639c853f0e76)) (q (w 0x1574577c39f0785 0x1cec2c584e715c2 0x123c2a287370a7e 0x275a570c73915da) (w 0x574578c7410bde 0x2bc2579c0890ce6 0x90412f8729108e 0x2bcc1e1839100be))))) (q (q (q (q (w 0x123c398872f15c2 0x14fc384873b15da 0x2b8621b87390a8e 0x285a558c0091561) (w 0x10dc247873108e6 0x2bb63a0872f0bde 0x278a318c4730c61 0x278e2c285f50bde)) (q (w 0x1cc420089570d29 0x14ac297874113c6 0x2b8421b87350e5a 0x161441849e38e7a) (w 0x17d4318483193c6 0x2372318c7410bf2 0x112c31f8abb09ce 0x1cd439686310e62))) (q (q (w 0x2bb439e8ae1086e 0x18c4418873e8c63 0x17e42f784370e82 0x15e2318c72f0e7a) (w 0x18c220fc41f082a 0x24fa318cae1136a 0x2b2c418c5ef086e 0x1cbc318848f0e62)) (q (w 0x1cc45088a168c63 0x2bb4301493f891e 0x1cc40ae89d693c7 0xd5440f86730896) (w 0x1cbc1c585190112 0x18041e083c70e82 0x150c39b870913c6 0x1cb4318873b0a82)))) (q (q (q (w 0x208c2f784370e6a 0x1004398463195c2 0x214121481f8d2a 0x285e12f824093c7) (w 0x28fa565c1f905e5 0x284424b4ae1849a 0x2baa508c5ef086e 0x47c2268695136a)) (q (w 0x1cd43188437091e 0xf2c5084aeb8e5a 0x284657587310c62 0x7e444d85590481) (w 0x2bc6259841e95d7 0x902508ca110e5d 0x10dc4f64af384b2 0xf9439883cb0bde))) (q (q (w 0x1cec4f6c3e90ce6 0x1ce43188af58a7e 0x22c1e446319422 0x2bde20a84089423) (w 0x12cc57ccae30e79 0x18c41ab85f9086e 0x149449a88f495f7 0x1cdc39c81fb15f6)) (q (w 0x22c39d85410a7e 0x70c12248f58e5e 0x27b447a49359272 0x1d0247ac08b078a) (w 0x2b5439849ed947e 0x23d657688f495f7 0x1cdc12284d5149d 0x1ce429f85450e76)))))) (q (q (q (q (q (w 0xebc1c6838f00be 0x23d6318808b11ea 0xe3c2f7893f0789 0x2b8c397493f8e72) (w 0x2bf62598aed8e7a 0x1ce41ab85f91402 0x18c439b893f077e 0x23d438485470a92)) (q (w 0x175c576493f886e 0xd5c2fc8437127e 0x23d438485470e72 0x2bc457c493f8c62) (w 0x18c41ab85f9086e 0x175c57c4a018e6e 0xf6c1aa872f1402 0x150c39c873b127e))) (q (q (w 0x23d438485470a92 0x17e421b87350e5a 0x23d631883571046 0xd5c2fc843715c5) (w 0x175c39e893f8c62 0x211c4f64a018e5e 0x91c12f88a50e52 0x14bc44d85630e4e)) (q (w 0x152439d870907b6 0xe2c2f787370a82 0x14bc268855c9137 0x2bb24f6ca0b07b6) (w 0x2bf2576c357151a 0x6b40094af986ae 0x20f42db858f09b6 0x1cbc2c58ae30e7a)))) (q (q (q (w 0x17e421b8735091e 0xd8c36d834f06ae 0x2be430188f50c62 0xe2c2fc8aed0a66) (w 0x27b439d85430e12 0x18c450084371136 0x226e28b82448b6f 0x23d639e893f0e5d)) (q (w 0x1cb42008a0f0d29 0xd5c2fc84370e6a 0xd444d493f8c62 0x281c4ad88b30776) (w 0x18c4247863f07ca 0x152438485410e76 0x280447a8af10e6e 0x1cd441185b706aa))) (q (q (w 0x9121ddcafb0e5a 0x5122dbc243123a 0x1cc3398107029e 0x12141e288050d72) (w 0xe745098459091e 0x10743f983550752 0x208c2fe87350e5a 0x14fc39d85470e12)) (q (w 0xeec39c85450e6e 0x27dc19544598e5e 0x1d02318c563048e 0x1ae4318852b14aa) (w 0x2a840a5816b0e52 0xd3c2c5845d091e 0x17f42f787350e5a 0x14fc39d88230bea))))) (q (q (q (q (w 0x116439783bb0e72 0x162e101823e88b3 0x24fc39888310e5d 0x55c0af881e8c63) (w 0x1cb422c87290c62 0x2bd439c44598e6a 0x271c34a46318776 0x1cc42478455078a)) (q (w 0x293c1cf815b15aa 0x159412f87290ce6 0x18c422c84e71426 0x1514384873b0e6e) (w 0xeec39c85470a7e 0x2aec31f43bb8bfa 0x97c12144598896 0x20160d684da8c63))) (q (q (w 0x2ac240fc39b0721 0xf9c25248238e6a 0x226e14682f09063 0x4d247ac8bf0801) (w 0x74c1ba491d822e 0x24721bac09f0146 0x2cc09d491d8192 0x73c0e140b3826e)) (q (w 0x2a342598a6a927f 0xa0c2c7857a93db 0x28060d6823e93ef 0x295617980bf05dd) (w 0x1ba38bc5a30e2d 0x29ae09981350432 0x1ed2558c1070289 0x17242e1874b0512)))) (q (q (q (w 0x2bb60f2850895ab 0x16fa55acab50b7d 0x24942704a7194e2 0x64412c88de924b) (w 0x2be605d818495eb 0x16042bc82a3051d 0x207e40f83c695f7 0x28fa57ec1f71535)) (q (w 0x67c15b4aff84aa 0x60c0c082449603 0x2c16108855e9607 0x136427081cf0379) (w 0x1e8c1f4867c837b 0x261a583c24f049a 0xfa433f416182c2 0x14361c1850c930f))) (q (q (w 0x2b9e2948ae70a41 0xfe2267c357099d 0x86c29e4b098746 0x2c3602b82049617) (w 0x2c3e016802f09c1 0xf1a49dc3611275 0x2c461f08a4f06e6 0x47a589c4e709b5)) (q (w 0x8ca58ac4a70906 0xe741c8423380e6 0x2c661b988b2962f 0x157258dc3711165) (w 0xe7c2944b1d89e2 0x181c4e94b1f8a46 0x2c8e20f883c9643 0x204640888990e51))))))) (q (q (q (q (q (q (w 0x218a44cc6fb0ec1 0x16ac2184b25849e 0x57433b4b2781ba 0x16ac1c94b298ec6) (w 0x2cae29885228727 0x2662596c3251551 0x1db43b987610a86 0x216459688790ec6)) (q (w 0x21660a5832505a2 0x2162596c5ab0e5d 0x7d4013813b0142 0xd8c12084e10236) (w 0x61458788a50762 0x86c29482f300ba 0x13dc2918217043a 0xd5420d89851656))) (q (q (w 0xa744af81f3163e 0x15ec06188551312 0x2c8c2df84c5067a 0x2ca20fac6030af2) (w 0x18543f34859908e 0x7d41a5883c930b 0x148c58582f283eb 0x243284b0b963e)) (q (w 0x1b7a591c7c7001e 0x2ca63a7800f0012 0x2cbe00780090dd5 0x240c18181047d) (w 0x29b2598c19d001e 0x29b6120823f00aa 0x2ca2599c4731159 0x17641484b298026)))) (q (q (q (w 0x60a59ac2f305da 0x29545364b37833a 0x2cc60098b309673 0x7ac59ccb3905e5) (w 0x20ce18d88329677 0x2459ec0130dc5 0x2cfe3b381eb03ee 0x25562fd85f112a9)) (q (w 0x2cf22b7c56f161d 0x2cf63b38009001e 0x223a5a0c25914d9 0x25543b482450ade) (w 0x1dbc2c28b410eda 0xbcc13782890572 0x1d7c2fd85f705de 0x1d0c59f82cb0ee2))) (q (q (w 0xb1c59e88c9063e 0xc6c3b988330586 0x6d407082c08adf 0x1af423d85e09687) (w 0xba45a186e30232 0x16143b085f70be2 0x1dac29685d90ede 0x22c37142e98bb6)) (q (w 0xae4122808d168b 0xb2c3b882e905da 0xb0c16388c9167e 0x1d0c2b787731066) (w 0xbb2174c31b063e 0x2d0411f856f8572 0x1d7c174876d04b2 0x232418f8743167e))))) (q (q (q (q (w 0xb0c163831b167a 0xffc52542e99066 0x1dbc3b086bd0bee 0x295417685d9022e) (w 0x1d0c59f82e9050e 0xb0c16388c9063e 0xba618d87731066 0x1da446f89550ed9)) (q (w 0x8fc3b781b70b0a 0x2d063b887670bb2 0x16144aa8af50ed9 0xc6c3b487710ece) (w 0x15ec522885092ab 0x19a44aa876f15eb 0x255618d877309fa 0x1d842be847b12f5))) (q (q (w 0x148c53684b70182 0xae417a89550ed6 0x1d7c2fb85f1036e 0x2d0411f831b0ee6) (w 0x84c185821b0d7a 0x2cf43b982e905ee 0xb1c18d8743167e 0x232441982c30596)) (q (w 0xe9448742e9863e 0x25ee2af856512ab 0x2d0617a820d05e1 0x13825a3c363006d) (w 0x12cc26d4b498966 0x2d3615282ee9697 0x2d3e0e881cb047d 0x10225a8c35709c1)))) (q (q (q (w 0x7bc2db4b53882e 0x24dc1794b55848a 0xa745a64b5783d6 0x11cc23a86d2969b) (w 0x2d6e0c082c096b3 0x159237fc6ff0ed9 0x13542df4b5d87e2 0x226e2ec889a96bf)) (q (w 0x2d6436184810f51 0x28c25b0c49916b3 0xeac0374b6387aa 0x2d9e098813516cb) (w 0x19da5b4c1f90a51 0x23c25b5c673062e 0x7e45a748f196b2 0x1426255850896db))) (q (q (w 0x226c2ec80c10af9 0x8fc0fc897a96df 0x2dce0dc824296e3 0x6ac4f14b75961e) (w 0x176425c84da93c7 0xfcc1aa4b778bb6 0xc412143ed87da 0x175c25b4b798056)) (q (w 0x2caa5bdc5270a4a 0x85c11f4b7d83de 0x15c1014b7f8422 0x72c0c88b4f0486) (w 0xfc45534b8183a2 0x157a553c34b0686 0x185c2ff4b8389ce 0x2e1e1f884a0970b)))))) (q (q (q (q (q (w 0x15ca5c4c1e50a19 0xfd41aa4b8b87fe 0x7641be84fa971b 0xdc44064b8f8b7a) (w 0x13bc26d437d86fa 0x2e4e17b81389723 0x2e562bd827f03e9 0xf125cbc05d0241)) (q (w 0x2e6624783e70112 0xc3e18781970621 0x281c459839d1491 0x21bc3b143118c02) (w 0x23ac38a486f92fe 0x1cfc223869491d7 0x2e6e1bc84fa92ff 0x2e7621f84470d41))) (q (q (w 0x2e7435784410f6d 0x1ec422086a8973f 0x1ab422087b49743 0x90c02b823e9747) (w 0xd24200886a974b 0x2e9e2eb81f490d7 0x2ea60ea81cf0485 0x1fd2588c3491621)) (q (w 0x25ea5d5c3490722 0x116c2df4bad89e6 0xd342648353098a 0xbcc0fb8af8975f) (w 0x14c0384bb185e2 0x2ed61d285269767 0x116a422c5471089 0x12e25dbc349069e)))) (q (q (q (w 0xcf439144b9867e 0x1c6602987188e47 0x2a3229dc4c70a75 0x175c5784a8d8bae) (w 0x198e19d866295e3 0x2a7a4b3c33d12cd 0x182c51f4a9f8bb6 0x2b362ec8acc947f)) (q (w 0x257a48ec3091239 0x17644fb495f8026 0x2ee61f08b1c93ef 0x2462441c6051105) (w 0x7bc57949198c0e 0x1bde26186f69777 0x2b8a55cc34d1571 0x5344664ae38b46))) (q (q (w 0x2bb62e98aec919b 0x273a4dbc8d3136d 0x181453749cf8c12 0x25f62e4897c94df) (w 0x2bfa507c441141d 0x176c5524aff8c2a 0x27b62eb89ec954b 0x26a25dec3171055)) (q (w 0x6445d6416382c6 0x265e30289969353 0x1782506c48f1419 0x18145324bad8c0e) (w 0x2efe30585e494cb 0xcb25e0c3190461 0x14fc36b4bc3862e 0x2f1e307849c978b))))) (q (q (q (q (w 0xb625e4c3191055 0x18142ff42d98b9e 0xa6630882989797 0x2b42492c59f1249) (w 0x16945384315862a 0x39400380e694e3 0x39e0ce895e81cb 0x20ea4afc5c71495)) (q (w 0x168c2014a4b863e 0x140e19185028807 0x2bb2568c28d16dd 0x3457e4aed8a8e) (w 0x2dbe30a8bbc95fb 0x29724cbc5c3132d 0x2c25a4a5d8b3a 0x2ef62e28bc4896b))) (q (q (w 0x2f22257c5a1095d 0x17bc2a74bc58c2a 0xc5630b83148a9f 0x29d22f7c61713e9) (w 0x1d3c59449f58b46 0x29142cb857a94eb 0x2ca60da86348b2f 0x24fa5e6c307177d)) (q (w 0x80a5e7c03509aa 0x2f4611f8ba50422 0x2f4e00880150dc5 0x9025eacae30ec1) (w 0x131c2af4bd78a3e 0xed42704bd9898a 0x2f76060858097b7 0xa2c59e81ed0319)))) (q (q (q (w 0x11aa5e9cbd304fe 0x2f861e28bdf8706 0x12e25f1c05b14d9 0x2a5c27d4be58a36) (w 0x198c2524be789b6 0x2fae1ff846a97d3 0x2fb62918b1f0a79 0x19825f7c0131605)) (q (w 0x1f2c004800f0026 0x141c7891697e3 0x2fd650f826c97e7 0x2fde3da87170f31) (w 0x2fe62be85d70cd1 0x14825fdc4b917cd 0x2e408d45598ab2 0x2ffe0f7823e97fb))) (q (q (w 0xf0a1bfc37f0081 0x1c2600c3490722 0x14442af4c03875a 0x301e23d8882980b) (w 0x2bd2604c5d905dd 0x11ec51b4c0b8512 0x16143e74c0d820e 0x2c8a607c7cb0f8e)) (q (w 0x4c33088730b0a 0x303e6078009001e 0x1b629b806d043d 0x61a608c0070235) (w 0x130c004800f0026 0x30560db8be69827 0x60260bc27b01cd 0x12b42b94c198026)))))))) (q (q (q (q (q (q (q (w 0x1f9c2c287e29837 0x2b9419c83c0983b 0x176c0fc8b3895cb 0xcec1a28aa4983f) (w 0x11ec48c4c21867e 0x309623989189847 0xbd4179830b182d 0xc2413d82ec984f)) (q (w 0x30ae04282449853 0xbb2604c2891811 0x176c2914c2d822e 0x30c65a788c8985f) (w 0xf0a619c4470e2d 0xe0c5f54c3586c2 0xbd402a8936986f 0x30ee0da82449873))) (q (q (w 0xbba61ec1191851 0x84c5d24c399872 0x2fb410b8522987f 0x29be2238a6e9883) (w 0x304a621c43f0931 0x304a622cb4d169e 0x26ca623c2c50592 0x2b3a2c4c5d90b12)) (q (w 0x4c3484acf89ce 0x1a9400486a5001e 0x3c00486649893 0x2952625c7bf0026) (w 0x240c14c4d83d6 0x72c0ce8c4f8026 0xb72628c2c1054a 0x151c3e84c53863e)))) (q (q (q (w 0x22dc0264c558a92 0x41608286c2916f 0x8c2422c31f1089 0x139c3154c578a8e) (w 0x316e2e982dc98b3 0x412480c5cf1201 0x110438b41058226 0x173c2e5875298bb)) (q (w 0x9d42d282b298bf 0x4c00486ee98c3 0x13c0374c63801e 0x1aea632c13b026a) (w 0x35434b4c67820e 0x37406a869498d3 0x5540ac867e98d7 0x31be18f823098db))) (q (q (w 0x318a638c00f002d 0x2431e4c638f5a 0x31ce3dd800f0026 0x255a591c0131645) (w 0x1e46374c75888e 0x1592637c54703ca 0x540904c7787d2 0xc7c5904c798022)) (q (w 0x31ee06e82b49643 0x25ca16dc31f05b5 0x16c437384cd0b06 0x25ce0f98c08899b) (w 0xca263ec3e90ac1 0xeb429e4c7f82ae 0x320e2e387b89903 0x121a642c8d10285))))) (q (q (q (q (w 0x321e09a813100d6 0x1e62644c1510d89 0x1e440b4c839906 0x9aa646c67f1917) (w 0xc7c2ff426b87fe 0x132426285be991f 0x252c3f7876c9923 0x1f8435a876a8fdf)) (q (w 0x1ad44c283269297 0x32562968aec9927 0x28c04f81d304cd 0x325e0ab86a684cf) (w 0xcfc19e8347136d 0x326e144857c9933 0x11a24b1c19712c5 0x6dc5bf4c9d8baa))) (q (q (w 0x6ae0d5824296ff 0x44c64fc0790289 0x328e0398a4a9943 0x11f623f847d0c8d) (w 0x17fa50cc1b91431 0x7c0bc4ca58a8e 0xbc200fc22f0462 0x2ea45f3422f8502)) (q (w 0x7dc61c4ca789b6 0x32a608b82f09873 0x7e30f862f003d 0x23f230fc073078d) (w 0x7ec120462f810e 0x235604088d49957 0x18aa656c08b0481 0x2342db462b8392)))) (q (q (q (w 0x2340da8242995f 0x172418f8a249963 0x43c30d4a2585fe 0x32ce1238a3e821f) (w 0x12cc5c8c1ad1721 0x32de18f8328996b 0x4d265cc2ff0c16 0x8444bd4cbb8296)) (q (w 0x17e44824cbd9706 0x32fe2e48c8e920b 0x330624783e7094d 0x330e24788f591ea) (w 0x129c251848307d9 0x2bfe0ad8afe998b 0x1022663c60b0651 0x1282664c581148a))) (q (q (w 0x91c1204ccb88da 0x23a41f84ccd83ba 0x33460398242999f 0x10025b1c60716c5) (w 0x21042ff4cd387b2 0x90c1df84e099ab 0x336630b832a99af 0xcb249fc02d127d)) (q (w 0x47c2504cdb8c2a 0x337e2788b5c99bb 0x128a670c3ed0951 0x2402671caa10896) (w 0x11341f64901863e 0xf121f6c4a3094a 0x17fa584c7f51612 0x339e2d48ce58a92)))))) (q (q (q (q (q (w 0x331a674c24f147d 0x12cc5674cc785fe 0x23941d48354959f 0xc7c55e4ceb8ac6) (w 0x27ae2eb89ea957b 0x33b611a8141056d 0x18fa085c10b021d 0x123c087ccc1117e)) (q (w 0x68c0d0827299df 0x21920d0c1df03c6 0x18fc25341df891e 0x120c242811f03c7) (w 0x129c242863e90cb 0x1ec3104485894a 0x30c147462180fa 0x33ae20e8cea99e3))) (q (q (w 0x2a42679c3e50ac9 0x7bc2934cf58c2e 0x82c10b852699ef 0x159429a8aae99f3) (w 0xfbc5c64aaf8ac6 0x27525c6caaf07df 0x1a40514cfb8c2e 0x2a5618f8a9499fb)) (q (w 0x28722c5cba50b15 0xfd449e4a1d83b2 0x13a41fa8564927b 0xbfc18f899c87eb) (w 0x340631f84a299ff 0x29a1f6c16f07d9 0x16467c40a781fe 0x340e18f8ca081ff)))) (q (q (q (w 0x1f4641b88e10fa1 0x1e8241bc5c50f41 0x1e92470c5c50b8e 0x168c3f44d058b86) (w 0x31ec3974d078b3a 0x11845934d099066 0x11cc63d87409a17 0x1e9a684c8331a12)) (q (w 0x1262686c7ed08e6 0x90c0cf88411a12 0x343e30089449a13 0x126423985030e5d) (w 0x208a688c07310de 0x1d02689c3090616 0x34460398d110a06 0x140a68ac6fb0e5d))) (q (q (w 0x345668a8d1780f2 0x1d042f4c0790bd1 0x226268acd150ee6 0x22661238833065a) (w 0x2264419832d0ee5 0x275c3b04899848e 0x2a760fb8a9c9a33 0x23c424c4d1b8c02)) (q (w 0x21d643a82f09a3b 0xacc0818d1f84de 0x19cc5b580dd13b6 0x167433b86010296) (w 0x348637d867c96d7 0x3422691c9db0e79 0x34540268d099a22 0x3446174886f1132))))) (q (q (q (q (w 0x23ac121819f18f5 0x140c039892700f2 0xba44378d1110fe 0x342438648eb9082) (w 0x1ca421f8d171132 0x21bc0a588eb0ee2 0x22645b5868a9133 0x7ac0468b369133)) (q (w 0x235c563823f0486 0x21d615c887491d7 0x25d40f58c0f0b65 0x21d63008875047e) (w 0x6d40f5819d1605 0x51403988eb0482 0x21d40818119022e 0x13243ac14b124e))) (q (q (w 0x52c43a88eb8ff6 0x2d6a43ac17510de 0x6740098009001e 0x10fc43a4b03982e) (w 0x23412248758b3a 0x7ac44781b5166f 0x4e2447c30b0c02 0x2dae6138b5b841e)) (q (w 0x1e4c5f8888f11d5 0x5d4437814b10ea 0x223c00586e290eb 0xc2c3008c4d1a36) (w 0xc2c3008b6a91d7 0x23ac02680791556 0x5d443a8767167a 0x3dc07882e90296)))) (q (q (q (w 0x3c644c82c3058e 0x1a34345843f1a41 0x31da078c14b01e2 0x58c35c487589d6) (w 0xbd410683129133 0x2aae30088eb85e2 0x1cfc5b5ca430f4d 0x10fc44c4c0f8da2)) (q (w 0xc31381149133 0x1ec05786fb022b 0x50c35f86b30346 0x279c63d82b3028e) (w 0x2be21f889901ba 0x3740a181070f51 0xb5c05787410da6 0x2be0268c0f1066))) (q (q (w 0x189e21f886f1a39 0x1ace10d821105e5 0x1b4244cc54713e9 0x189c3b887ed1336) (w 0x52c078816905d2 0x248418d8d0e81e3 0x248644080dd0636 0x24824f3c08d0485)) (q (w 0x1d8c43787311502 0x303e1638c629243 0x180417883090616 0x15c41ff87989a13) (w 0x161456a826f1102 0x1edc68482890f6a 0x223c3fd87148ae3 0x248416382c318c6))))))) (q (q (q (q (q (q (w 0x1d8c437814b0636 0x5d4078867f0ef6 0x1d8c4cd86c495ab 0x5a4684c31b0f72) (w 0x52c078876315aa 0xcc419a843481e3 0x89c121804c95ab 0x343e1238073033e)) (q (w 0x1344c5824d1781 0x345603c867c9a23 0x218a68ec4f30ac9 0x2345b94d21849a) (w 0x315e1268c5696e7 0x91c1268a6d0099 0x40c0a589da9a4b 0x2c692832c9a4f))) (q (q (w 0xb944ed86730db6 0x276c3974d258206 0x1342a387389a53 0x34ae41181eb03e6) (w 0x349417785ff13b6 0x34a2692c1030c02 0x45c0938d250b8e 0x34960a581030232)) (q (w 0x144073835100dd 0x248c1798139041e 0x34944a28d298c02 0x251618d86010296) (w 0x25125adcb5b05e5 0x21bc16682cf01ee 0x50a4a2c16901e2 0x11cc215c4990856)))) (q (q (q (w 0x208a692c103165a 0x208a696c30b059e 0xb3c07b8d2d16b6 0x25142d58d25059a) (w 0x3c443786010296 0x349c3a049458636 0x349621b8b2696b7 0x34a4383830b05e1)) (q (w 0x2d6c16682cf01ee 0x21bc300814b128a 0x3de18d816901e2 0x251623985c70bc9) (w 0x3de07882cb01ed 0x2d6e2d585a30e79 0x1ae2682c5c71a09 0x276c3a04d2793b2))) (q (q (w 0x34b64cd86b89a53 0x52c694810313b6 0x34be18d80f70206 0x2792615c1f91855) (w 0x34ce1378d318b56 0xc6c1668aab1a5a 0x34bc07b80f10296 0x34d652187a89a5f)) (q (w 0x34de10d82131705 0x34d6369814b1a69 0x278a69cca430da5 0x34d43a04d3b84b6) (w 0x10aa07bc0f71a5e 0x17343d4442b820e 0xb2c07b4d2f8fd6 0x1e40a340f781e2))))) (q (q (q (q (w 0x21e44f287289a6b 0xb3c59e4d3d84de 0xbc4184830b1a7f 0x3744c786011a7a) (w 0x1d8269ec8330e52 0x52c69e4d418b8e 0x1d826a1c1751a7b 0x351635e814b1486)) (q (w 0x35126a3c0dd131d 0x3dc07887291a7a 0x34f616580f081ef 0x345c38a40f781ee) (w 0x1c5669a87149a8b 0x22c185893918c5 0x352638a8d1b03ee 0x2345ab82cf18c5))) (q (q (w 0xa346a486ef1a8a 0x374300814b0506 0x15141b187ae9a8b 0x1bc1d387b10786) (w 0xbcc09c81f90e32 0x65c18480cb011a 0x1c6630082910dde 0x318c28180731271)) (q (w 0x35263008a550616 0xeb43d98a130f5d 0x1bc1d3853f0a8a 0x7ac0fc81390f62) (w 0x31c1408d4905c2 0x28d457e87310e32 0x52c6a28d17009a 0x351c398867f0c02)))) (q (q (q (w 0x263a38cc7310296 0x9744bd4d178296 0x15143d987af09ce 0x7e42ff87b10a7e) (w 0xc2c6318d21009a 0xbd417882f70612 0x1c64300814b1a2e 0x3c4437817501ba)) (q (w 0x1cc42d5889d0ec6 0x1e62078c0f70cfe 0x3dc3dc80f10b8e 0x1b14521879881e3) (w 0x1cc407881690296 0x1e8a078cd3d01ee 0x345428140f78a7e 0x227643f84988e33))) (q (q (w 0x225268bcd051a5d 0x13bc26f48958c02 0x34be62187709a43 0xbc269ec43f0f4d) (w 0x1224300812d0252 0x34ac0f58d109a8b 0x77469986731046 0x350c096812905e6)) (q (w 0x3c4419860102ea 0x1ca2688c2cf059a 0x1d02695cd331a5a 0x34440b48d2b1a62) (w 0x3514419814b04de 0x279444e4d1181e2 0x3c4437846d0296 0x3514688826f1082)))))) (q (q (q (q (q (w 0x3446165889d81e2 0x1343ef807918ad 0x1a2c5f8888f03e6 0x310c0ee827b0f26) (w 0x5a4437846d0296 0x3c4094812d05e6 0x344416382e90c02 0x11b40a58d2f113a)) (q (w 0x122468880f110de 0x22760788d4501e2 0x3c238ac1eb0e29 0x1c546314c578912) (w 0xbcc33f8911059e 0x315c09681690252 0xc6c300814b01ba 0x1c56078889d0ec6))) (q (q (w 0x227438a82cb0e61 0x22740a589208e2b 0x122409485709243 0x22743dc87151242) (w 0x181c3d940f181e2 0x16ac2d387368ae3 0x13cc13185648e2b 0x95c120489d87d2)) (q (w 0x1e8a62bc1eb1243 0x2c408a4d118a86 0x96c0d48242822b 0x6a40e882429a57) (w 0x6740078c4e9a5b 0x1c6638c872e989f 0x119a697ca430d79 0x3c08d4d338852)))) (q (q (q (w 0x17443ee4d438026 0xcec4b64d458b9a 0x34bc3b0496d92e2 0x192c0d349718e52) (w 0x192e5b586d0834f 0x2dae130826301cd 0x51a697c38f0a4d 0x2c0a6a3c32d1a1e)) (q (w 0x34ba6a4c2c70586 0x50a697c60103fa 0x10c2699c4991a66 0x352e24c814308c2) (w 0x1ec26a6c8d30f8d 0xb0c6314d4f8ba2 0x22541004d51858e 0x157a6a9c60105de))) (q (q (w 0x2c8a6aac4f304c6 0x351c15a4b238f8e 0x1a34239867c9a8f 0x1ace30086b29aaf) (w 0x356636683070fcd 0x1e8a6adc0550235 0x2a226aec6cd020e 0xbd2544c6010612)) (q (w 0x313a6afc0e7189e 0x2ac435c4d6183e6 0x23fc3d44d638e5e 0xc1c44148ff8d86) (w 0x19d4512868c9acb 0x8ae03c8d150456 0x1d2433e8ae10f51 0x1c9c2f4867495c3))))) (q (q (q (q (w 0x22dc570822b1496 0x44c2ea8d328bd3 0x1d6c2d589f095c3 0x140c3934d678e4e) (w 0x1ffc33a4d699496 0x22dc4c5807901ba 0x22dc38c8d691ad7 0x35a6078814b1172)) (q (w 0x1aea6b6c9d30f51 0x35be39387491486 0x1b0c6b8c0dd0cad 0x11d46934d738e5e) (w 0x35bc6b98ae10226 0x21343a54d278c2e 0x349c6b7c7310f32 0x35a40b48d279172))) (q (q (w 0x1d826b4c0f10296 0x52c3948d73909a 0x35a60788d690e86 0x35a2528ca510c8d) (w 0x355c5704d698596 0x345603c8d151aeb 0x1ea26bacd750cf9 0x35de43382ff1496)) (q (w 0x345668a8d75049a 0x275a6baca4b0f49 0x52c4eb4d79887e 0xec42b14d7b887e) (w 0x1d246bd875a9afb 0x35a66b480f10eb2 0x8943468a250cf9 0x8961158d77049a)))) (q (q (q (w 0x23fa115c5c90f51 0x34540b48b5915c2 0x20d42ff4a258296 0x22dc5128d689a2b) (w 0x28fa512c0f11172 0x292a6b4ca4b0452 0xbfc51f82dd0446 0x1ee46bbc5d50226)) (q (w 0x52c512874b0f32 0x289607888b9116e 0x12f626084bd0b5d 0x19da512c86f1449) (w 0x32863b0814b1942 0x5a435e847515c1 0x22dc0a587611942 0x28943a187631172))) (q (q (w 0x1ea2078c86f01e2 0x292c3b048b9947e 0x32860af89da944b 0x32c0638acf0521) (w 0xbc417981f316ce 0x17ba148c601153e 0xa4614882f71aae 0x1a0c3428ca10206)) (q (w 0x57c4c580790d0e 0x1342a385490a86 0xc6c0a24acf8636 0x2b3e5678b6782be) (w 0x1fea6bdc15f0a05 0x1340af8d7f8c2e 0xa443424d818636 0x40c6c086870d06)))))))))) (q (q (q (q (q (w 0x15242a1815f159e 0xb2c18d804d0a8e 0x374397429181e2 0x360e2e38740959f) (w 0x3742d38d858bfe 0x35fa6c3c6170636 0x1a326bfc15f0636 0x362e33e8d898b8e)) (q (w 0x35fc33985ab1709 0x35fc6c5831b009a 0x218a5c2c31b009a 0xc6c3fd48638c2e) (w 0x363608689128ff7 0xa4614882cb1709 0x1a2c21f8d570931 0xa440af86171afe))) (q (q (w 0x34ca148c31b009a 0x19f423a81071b12 0x185c18d8d810cda 0x304a148c29102be) (w 0x185c1964b85859a 0xc6c026822902be 0x14445a687069aff 0x227462c855d0a62)) (q (w 0x22ac3ec87e107d2 0x1362455c6010fce 0x284a6c0c33f0672 0x208c6c4c3e90a62) (w 0x35ec39d87370e72 0x151c2a48543059a 0xc6c0268d7f059e 0x364618d85fe9b1f)))) (q (q (q (w 0xf3424d4d938c2e 0x57c30b8bc89b2b 0x45608a8b269793 0x365e18d81a518f5) (w 0xf74035853304cd 0x118c2c6835512da 0x14ce61084b3174e 0x15346c98d05106e)) (q (w 0x20de3cf87a90f3a 0x31644d182611709 0xb3c41b87a307d2 0x1340398d970f3e) (w 0x2cb46c7872f0636 0x20de397815f0a06 0x33f208ac1150285 0xb343834b8584c2))) (q (q (w 0x1f9c1f4889d170a 0x2f240398d930b8e 0x33f60af831b028e 0x33f2682c6fb0e81) (w 0x14cc3f04cfd9b0e 0x17443e787d91a2e 0x13467e8d930b8e 0x14ce2a680730636)) (q (w 0x22aa6c3cd8f1b25 0x33f46c385c70ba2 0x14cc18d804d1b1e 0x205a299cd8f106e) (w 0x14cc0a348ab82be 0x3612299c31b02be 0x185c18d853301ba 0x2212299c8371b1e))))) (q (q (q (w 0x275c21e84391b2a 0x11cc699810d0c36 0x1f439586d90e66 0xc6c3a0804d00f6) (w 0x17cc41b815f0c2e 0x354a67ec5330b56 0x304c25983090506 0xfa444e8c59170a)) (q (w 0x354c67e873a9aa7 0x16ac5ad871500e6 0x269c4554b5b8a66 0x14cc2d5872516b6) (w 0x132299c15f106e 0x1e8241bc31b1792 0x365c2e2879f0caa 0x20dc3d187a91a2e))) (q (w 0x35fc18d804d1b26 0x364c2e38d388cab 0x19566bf865502be 0x41c23a8d831a65) (w 0xc6c32a872f0d72 0x32ac15f0c2e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,1226679837741495606097674426274549346397913122),(17,12027808616895656640584),(38,11677450286),(54,39881586462531092713983585345520926858),(83,65591900352349801517555852),(87,337591182381801826315301929487906913108000),(89,8117414157133615882380),(114,12215058583),(115,1026919683100868776),(120,1008928923755749529),(123,131948845293658),(127,9224430480085597937803),(130,10469466139),(133,14351864159359312551942),(135,616563056637872149712663191697),(138,1003653324294422829946897326800225861487378438),(142,12483526811),(143,1026944424327389378),(146,6604483882421463040082),(176,4722659249284238778385),(177,563003285641371677),(188,10847144912192706764806),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,107214464712872),(208,2028404386284037923464322595741730),(211,1765467133854670854),(213,792729753027199111),(222,8523413684433464967302),(223,1035927981531660455),(224,1035923583082487942),(225,1035927981128999046),(239,132506252411040),(240,2170465435547780508135207559380998),(241,616563056637872157412197679264),(243,6530642832140206915598),(244,2150183021712667094620374800023562),(250,75567051303474946289451190),(255,837765199746654346),(256,1053937981860438154),(257,1053944578930204810),(258,1053944579064422538),(274,460557220666534007079134683168),(277,8255127611),(279,9224218816401206624403),(281,5276264235128024588326),(307,594274089419844137426158207116),(308,131953275027600),(309,36876591452328370083684407),(313,16616688732438838669006218255830958086),(315,16617053857906804222975521130776256530),(316,8634076144924318335177),(322,127008761110663),(327,837769598330101906),(328,554664542114159872756136288321),(329,1089973376486105234),(332,72846488431799445993537568),(333,1427417854162581457445396562946634865632149570),(364,2393609092689340831520927024373787),(365,549472143847866394),(372,1253439),(391,12685099164),(392,621516630368206037592755945606),(394,5050916748228279694518374927654944),(398,4353949547791886106646),(416,1058467972182556811),(430,194621209362531),(434,69520909383212929630978182),(439,132506990485703),(442,62871485144761566481203340),(446,1094503917571219657),(447,1049431082355728518),(452,1085496716772614289),(456,128656552321162),(457,53331817324569),(459,132506722107561),(477,119309226336310),(487,127558852468871),(502,68917073752787108832157841),(503,8892357580805304238225),(504,8892357587952331268290),(506,1085494517279621265),(510,247615513981974117185715519494),(512,8412728726838417309849),(513,7718092819),(515,16242082003),(516,14228807826),(517,16242073746),(520,9224493566767822184658),(527,1126033512673779925),(533,316948619179273617089434484765),(555,9187505488733100589209),(556,616566986015765833424005963970),(559,9039931538342447481026),(561,136904701657289),(574,123315045737123898500644930),(578,616563056637872157411526312093),(580,15034196124),(581,508960090112655377),(599,576523981403512894),(600,132506252296327),(602,68613440138143526198296711),(603,16242229475),(604,16242262243),(606,576527280676577368),(614,340322744817758476707305367621765192671270),(615,7342335626572483805222),(626,4612231017211802476632),(634,1117024664621465768),(635,75264635363109006095352008),(636,1117020816129196200),(637,1117024664621220008),(640,21270183535852147602737922894746837074),(641,3691249678),(644,8375371309099063795754),(646,7489927593560938135594),(665,338958293476898472790817368811265749426241),(667,131957302051020),(668,131957302050988),(669,130307833176236),(670,131957301805228),(677,9224218816399394660499),(679,2535603294400293739227754827317336),(684,75566756115028022696427697),(695,6936818045461833506970),(696,1080987064529297504),(708,73450582312183786861117594),(709,8633913992795529773222),(714,134706416484532),(715,9224489063168194543794),(731,8633913992245169733770),(756,460568707159069454263382450208),(759,5050916748227246654317405447618592),(780,100067437764751),(781,14351864145614343323654),(782,14499438098204019736582),(783,122059750948879),(784,14942159963120948363279),(785,15089733908562725388294),(787,1008892086558924832),(788,14499591230488700059682),(789,70126220951324129169359015),(790,3187015),(791,1040453573673099399),(792,1085463728604979342),(794,8929061901822569136274),(795,282280554095039643588122443794),(796,78619242397722),(797,63228093358154),(798,1035908187906162790),(799,9187505493132019597506),(800,8892384613399460028624),(801,14647165200672710262850),(802,1067475171437813958),(803,15052993570294320398402),(804,409861654910779406),(805,1116978477548363808),(806,252561531298705554139634548742),(807,1126034609567867050),(808,1089951383434608754),(809,999913480042930315),(810,5050770654077595040485916015075343),(811,32437740740630),(813,1080944184179867760),(814,702641815480746012),(816,1116972981198831736),(817,1026942225639629000),(818,1053922586415644778),(819,125903880405126),(820,15705358563),(823,136355079839911),(824,596757225045801650684908077250),(840,684627416971264024),(841,1121528813870399686),(857,1067475719784079514),(858,68723839295536),(874,999913479975583879),(875,4612235522460697346110),(877,819735405792378934),(879,837749804301860922),(881,80273610948672),(883,544971292731129894),(885,80273610948698),(887,1008886590141939808),(888,436899195996561422),(890,8191291227412979114123),(891,9224462037722206527627),(893,563003285842886688),(895,8854982147566855520281),(897,9187505493132019638466),(899,98967590600828),(901,34086538321934),(904,563016481593032767),(906,15436529783),(907,63228026224662),(908,819734303058812960),(909,614091710584585833374241325254),(910,9150620958851165175870),(911,619043469044415206315850285190),(913,116009685147786),(914,819708464737247286),(1000,131957100691567),(1015,1080959577744613423),(1016,1035906536960811024),(1017,1026942225639678146),(1018,122059348320398),(1019,131956831797359),(1020,4058562945784431853585),(1021,576496489585704977),(1022,9150621011627119288416),(1023,409861654910861334),(1024,9150422796067836272662),(1025,1058467971981254798),(1026,1044962122311000233),(1027,1126002723125698587),(1028,4722875425365826994193),(1029,1008908577555570715),(1030,1094503917638443206),(1031,995365892903272480),(1032,12215238719),(1033,126456320278555),(1034,4722897968104921874491),(1035,35736275566606),(1036,100617260703894),(1037,4722915986902954598462),(1038,64876689539127),(1039,8634076137227065344138),(1040,576527280542384183),(1041,819754099772031030),(1042,1026937277300359313),(1043,1058448728514674830),(1044,941322697374892064),(1045,4722875425365827117088),(1046,436899195996561463),(1047,100617260548135),(1048,1013431976714305681),(1049,1491007),(1050,15704998011),(1052,16644882551),(1053,409861654910861326),(1054,1126034063570518228),(1055,75264524655623515829674192),(1056,16644489335),(1057,136354878374007),(1058,481917598943272974),(1059,123154966519841),(1060,8965991420966902775942),(1061,1013431975237787790),(1062,50031738937376),(1063,614091105900292577526392905928),(1064,16645005524),(1065,53330005139470),(1066,102266796662930),(1067,4722929486153743056955),(1068,15033565217),(1069,132506990739681),(1070,1044962122311065775),(1071,9187564043226314105007),(1072,68308736531263476317208622),(1073,436884902009765920),(1074,616563056637872164558351892637),(1075,4722659249834732945440),(1076,292172589798517293947684085782),(1077,596756016009306069164849627289),(1078,12483256378),(1079,1835137),(1080,707150362641645626),(1081,80273610948732),(1082,1085494515601842321),(1083,16644014199),(1084,12214788160),(1085,12214829175),(1086,1040432131183337622),(1087,1117015865104736310),(1088,136354475204704),(1089,563016481593065532),(1090,14315123807345938333762),(1091,136351925067834),(1092,1013429225385042039),(1093,102816082608267),(1094,8228094636420488282251),(1095,67404772622489923173589149),(1096,1126033512875180210),(1097,137455262802098),(1098,1004406083547447435),(1099,1058448728581857446),(1100,576523981403177007),(1101,1094478076094660755),(1102,136905372278929),(1103,136355683164224),(1104,16241320000),(1105,1094504467595583658),(1106,2048225),(1107,9224466540772346970290),(1108,16644055165),(1109,53330676203534),(1110,549502382632558618),(1111,16644833409),(1112,1085494517078286505),(1113,126457260597382),(1114,131956831969391),(1115,12483674158),(1116,405359704551063584),(1117,1044962120432017583),(1118,1040432130981970062),(1119,1013431975707648145),(1120,126451555549267),(1121,85766269542459),(1122,4612217506412718727230),(1123,138001259323456),(1124,1425471),(1125,15503745190),(1126,50031940050969),(1127,8634085096041432768608),(1128,123155772080155),(1129,137455262802130),(1130,842269899086766219),(1131,102816149790859),(1132,495422350444249102),(1133,1058470171004756141),(1134,8671005664617535480002),(1135,74962293209726508034556072),(1136,15704498299),(1137,9224218816401341063338),(1138,132505715417264),(1139,131957100232815),(1140,9187573055923462873301),(1141,9224214308953087246490),(1142,1053965465556877359),(1143,1053965469784858720),(1144,15033663581),(1145,1126029113016426669),(1146,564568668182714883271296229521),(1147,1080987070167130256),(1148,4612122917624928018464),(1149,531458844581478425),(1150,1040453573673074823),(1151,5755960661232069361696),(1152,517946946456313882),(1153,6494024117452704669832),(1154,37783433404501632085671978),(1155,1085496164869308585),(1156,97318457409680),(1157,1035927975893524519),(1158,1126003273486385203),(1159,130307833036972),(1160,137451504312474),(1161,2028448957264014187361744988487686),(1162,1121529363693240532),(1163,1035949973643051142),(1164,563012083009683516),(1165,999913476620140679),(1166,8117409665079062012051),(1167,433330398336668531378723717152),(1168,788225053955334286),(1169,851250702679785504),(1170,69823804902845402390650902),(1171,797207507151339552),(1172,9150422825756194070571),(1173,1085492868750647490),(1174,33249260347934903093248014),(1175,1126029114626760843),(1176,1126029114626662539),(1177,1058448728581857422),(1178,8486322025257252274310),(1179,103915594293390),(1180,96218677321870),(1181,1085489569477017735),(1182,1085497268072161425),(1183,1049465169229701263),(1184,132506252443864),(1185,1049409090042642520),(1186,4722929496601251242044),(1187,1080959577744744497),(1188,576527280676601881),(1189,128649974472752),(1190,36876591452328371157786706),(1191,132506655146185),(1192,126455515504774),(1193,702630265642000443),(1194,130307833077932),(1195,63228026224665),(1196,1080963428250878096),(1197,74962293209726508034818248),(1198,132506990682288),(1199,68725584314397),(1200,37783433413511580656353362),(1201,16644415640),(1202,837728358858350635),(1203,1026942225236975816),(1204,9224218816400803971211),(1205,100067571990680),(1206,71335294353922738880053435),(1207,132506252296390),(1208,100066027634720),(1209,8966176069101918019757),(1210,1094477526070509718),(1211,9150598492535645274264),(1212,9224466514380846350490),(1213,1085496168627437740),(1214,4722929492202801815581),(1215,1116992773347287094),(1216,999907979330437259),(1217,4612235510914348630090),(1218,131950053392449),(1219,1085490669525139472),(1220,136905573990569),(1221,819750799357165583),(1222,131949650640955),(1223,85216312164374),(1224,34087008157721),(1225,1094498968359362743),(1226,562985691509047322),(1227,563016481593212990),(1228,4612217503663067455550),(1229,562985691710226461),(1230,544971293200973856),(1231,4501537040870949789758),(1232,563012083009732682),(1233,1121528813870252208),(1234,50031738748950),(1235,535981688145313815),(1236,1121528814071316649),(1237,16309272763),(1238,563003285842771994),(1239,122059750596747),(1240,4722915988552020713534),(1241,9224471048769685119159),(1242,16309379294),(1243,9224489063168194805970),(1244,128656552321165),(1245,85216312164377),(1246,1126002723126591515),(1247,531473139239411737),(1248,83021047464006),(1249,409861653098897430),(1250,4501415415640041603114),(1251,78619242397721),(1252,1013431976244936864),(1253,64877092192311),(1254,9224430485583491883162),(1255,563003284097818649),(1256,549489738181656635),(1257,4722929497701635047483),(1258,941322697374924832),(1259,4722929486155488100384),(1260,34088551710746),(1261,3691249690),(1262,8966176068551893532811),(1263,64874877435926),(1264,1085494518957400233),(1265,792729753027223687),(1266,7919296562),(1267,96768768655495),(1268,4612231007314720849945),(1269,1094503917571096746),(1270,8966198612941531087050),(1271,995362595576438813),(1272,4722929497701635285054),(1273,73450914385104509913620614),(1274,576523981604872254),(1275,1121529913046163637),(1276,576527829895536702),(1277,4462635249165255837419295248351370),(1278,4612235507614068727858),(1279,122059750981767),(1280,1040428282691272873),(1281,999910178085257351),(1282,563000537063768138),(1283,8486502187386436911298),(1284,531473140044718105),(1285,1126032413766205645),(1286,71032878431577794735046850),(1287,64877696172057),(1288,999910181239644299),(1289,1121528814205984976),(1290,1085496168627699915),(1291,1085463728873414798),(1292,127008761045127),(1293,136904701657257),(1294,127008761110697),(1295,1121523315976364201),(1296,9224493566767821938869),(1297,127008760995975),(1298,35188331773966),(1299,16309379297),(1300,1121530463808970968),(1301,999913479774462087),(1302,72544035462848368971006014),(1303,436899747295928352),(1304,4722929486155488034848),(1305,5906153527),(1306,576527829895200823),(1307,63228093358106),(1308,4722897968105995853886),(1309,576514083986341913),(1310,1053937981860438171),(1311,562985691509030944),(1312,1130473883133919294),(1313,50031470313501),(1314,1126033512673747122),(1315,117269494144196338226946082),(1316,1053964372555694278),(1317,50031738748942),(1318,576527830633791550),(1319,1085496168627699916),(1320,16617053857906804222993524532826980362),(1321,9187573055923462799573),(1322,1126003273486385299),(1323,35738288865305),(1324,4722897970854976249918),(1325,517964540790063178),(1326,8120844313),(1327,4612230989720588869664),(1328,123709823844512),(1329,14942272563556993163270),(1330,4612231017210325770269),(1331,8412728729037172129949),(1332,1126029114627145837),(1333,544755278406032920444406988938),(1334,7158129430352400441490),(1335,68727597850649),(1336,616564265231199967617458257975),(1337,576529479901274137),(1338,837768498281513018),(1339,4722897970854976012347),(1340,34086605496337),(1341,32947139632030936394186758),(1342,4501537042520553046107),(1343,564568668182813988854263464093),(1344,10402324512),(1345,1085496718383251629),(1346,436899197540114461),(1347,1085494518957547718),(1348,9039909001651069100186),(1349,74962366992199753001500882),(1350,1094504467595583690),(1351,62871706699349633019265160),(1352,576514082979954748),(1353,1818747),(1354,576523981604839483),(1355,127008761258150),(1356,7674566190327676338225),(1357,75566792792319196128297106),(1358,9224218816400803995787),(1359,1058449279075721355),(1360,596756016009306079611418329248),(1361,15772401851),(1362,8855495625551522644155),(1363,8892384612849704247497),(1364,72541969292404120854446112),(1365,8228090128972771459226),(1366,1126002723327918234),(1367,616566985757421333402327842989),(1368,409861653098897422),(1369,851282596369686674),(1370,9187568547375831818456),(1371,75264561580636860640370904),(1372,1121529364297220297),(1373,596758131887771846590951170242),(1374,549472143847800861),(1375,819740898450972726),(1376,75566792796825545340256426),(1377,9187568545176003158217),(1378,1058467972183072966),(1379,842273746773524627),(1380,9224214310602556022938),(1381,9224430486133851676826),(1382,1094477525197996179),(1383,12214550551),(1384,1099011912359174291),(1385,1085496168560664777),(1386,7919394838),(1387,9224466514930870706330),(1388,9224493566766748229813),(1389,53199119357155448965939336),(1390,9224214307853508649130),(1391,75264524655621865488351426),(1392,38689205310399630901993504),(1393,63228026224710),(1394,1035949974650224842),(1395,75566534713553545852207242),(1396,999910181239398539),(1397,72846451542859436610936974),(1398,486447590205251631),(1399,1067467474655035534),(1400,1094503917571219669),(1401,1085463729074946190),(1402,1126036262593773746),(1403,14564352146),(1404,873796744135131270),(1405,75566829861463123251609746),(1406,75566792792319196463841419),(1407,563012080190840849),(1408,6161743979463571816470),(1409,68915671624575129729958038),(1410,1085495065357689003),(1411,941301804506161199),(1412,72543814318143399229784206),(1413,75566719221539873800667290),(1414,1053944579064422543),(1415,127008760782983),(1416,1085496167956553870),(1417,1121528813870399654),(1418,564568668182836511250043895965),(1419,128657693171850),(1420,128108541304966),(1421,126458401448070),(1422,1121528814205796553),(1423,1126029114627170474),(1424,563014832191553595),(1425,1089970077414260850),(1426,4722875425365692899360),(1427,5906251831),(1428,73146875099735434166681735),(1429,9224457533572756381866),(1430,12214788186),(1431,8412526040113757700186),(1432,8412526042313250930856),(1433,4612235520810356006938),(1434,56826413423925238221193362),(1435,96218677297287),(1436,75565021909394468820607146),(1437,75565021909394468820607149),(1438,98967590600768),(1439,6899893027719043416128),(1440,1126002723126616218),(1441,824256600088977543),(1442,788210208736329792),(1443,8523143442064859005063),(1444,1094503917571063974),(1445,1094503917638443174),(1446,137451504312490),(1447,11745444009),(1448,127008760971335),(1449,14832787602),(1450,6862977020473640075402),(1451,9224214306203972616334),(1452,10469777501),(1454,72846340947976033335263408),(1455,9187577554024525258919),(1456,702631917124255776),(1457,4612194978517701885969),(1458,995390085313699978),(1459,53330676236302),(1460,9224430507025579335855),(1461,8892357563211104788625),(1462,129205167055017),(1463,508942495712141344),(1464,72846340763301508094984358),(1465,127005405601927),(1466,1040455770549117063),(1467,9261310487122358526118),(1468,96768768532615),(1469,1062978720112394410),(1470,9224457533572756398253),(1471,1067480117562171565),(1472,128655344132265),(1473,1121528814205984944),(1474,72845455256526777952116878),(1475,596756016009306079611686912194),(1476,61357486846451205206925359),(1477,4501537041969656324146),(1478,616566985757421325704538464401),(1479,16108036313),(1480,1121523315976298665),(1481,8117274542246028476477),(1482,75567051303474946289451189),(1483,111612913737874),(1484,123708615549073),(1485,1117024664621293736),(1486,123155503849561),(1487,136354475475033),(1488,1053965468308422745),(1489,1089994265327452249),(1490,96768768655499),(1491,9187577560622870315190),(1492,128104850071694),(1493,1053964372085424266),(1494,4612235521361185701980),(1495,136904567423128),(1496,619028659481759488027248484486),(1497,918845935957803149),(1498,9224430497679931949226),(1499,123159866613912),(1500,136905372827849),(1501,1085496714558021774),(1502,563014832191529022),(1503,4612235521359776063548),(1504,4058576456583313965070),(1505,576496490122706976),(1506,62126769430560),(1507,544988887132012576),(1509,4612235524110300332094),(1510,4612235521359776063517),(1511,128106460790951),(1512,8744810635517526139046),(1513,601694174053664785228046057536),(1514,63227824750656),(1515,9261323982526869790862),(1516,16175112368),(1517,1040455772763635855),(1518,9224466535820987424915),(1519,914297800673083418),(1520,67103057473724805773148186),(1521,7158129430351393734795),(1522,138004951490731),(1523,9150666051479267508390),(1524,564568668182818492454092210336),(1525,549502382565310490),(1526,9224453029973129003178),(1527,4624869764775942602002249773301894),(1528,1116991675178483832),(1529,1058472371168592011),(1530,616566683636709930837038432400),(1531,1089994261569142806),(1532,9003105609138784846002),(1533,74962330121231253187657894),(1534,85772310077578),(1535,1058442681200779430),(1536,8634013085732770529418),(1537,1067447680156934282),(1538,8892389116999019921579),(1539,4612231017210325729309),(1540,1094478076094898346),(1541,9224489063168194601143),(1542,68727195000861),(1543,8264965602721278402656),(1544,85772309971079),(1545,124806650757288),(1546,74962256293718160435437736),(1547,8412557571359201657000),(1548,564559297457987292910505246854),(1549,36876591447820373215297586),(1550,1090003059340124272),(1551,8670843516337842946223),(1552,131957167513787),(1553,4612194984015260254237),(1554,4612194984015663161404),(1555,619038935314314707081465405594),(1556,6899906541816393212058),(1557,8670811983992216232071),(1558,6936818042713054355603),(1559,1062978719843836074),(1560,11409891391),(1561,544998782937538582),(1562,936859786657513607),(1563,914297802283769882),(1564,9224214307853374431371),(1565,824254950485901447),(1566,6899906541816393212043),(1567,851276548451647627),(1568,9224453029973129044138),(1569,576527279267217440),(1570,9224394456786271568042),(1571,136904432869548),(1572,810742502202212376),(1573,1053941280395296874),(1574,9224218816400804126867),(1575,1026919682631098536),(1576,564557786411420262863350186122),(1577,549472143847800858),(1578,128658296397871),(1579,842269349196734606),(1580,75264524642109965081100456),(1581,3947882487940049616922),(1582,517967289568665622),(1583,128655343706227),(1584,517948045967941654),(1585,1008905284121591904),(1586,544755279439118145865691332752),(1587,837755298705260571),(1588,102264782405655),(1589,12215058455),(1590,123154966257689),(1591,481917598943272977),(1592,564555065922452710034360025104),(1593,1035926881885814886),(1594,66528171745305),(1595,132506721845393),(1596,13087752347),(1597,64875347238950),(1598,1085497268139065489),(1599,576496490592567321),(1600,131957301543053),(1601,15033393248),(1602,8264843959344468066326),(1603,554661217604986372478236524689),(1604,1008892084880941089),(1605,292759816449998865),(1606,67705158993093763644260374),(1607,576527830432464955),(1608,16711983320),(1609,8854729923445251334192),(1610,4612194984015730008111),(1611,1035911484024561697),(1612,137455598461123),(1613,9224471048768611377335),(1614,414381198463688730),(1615,279249017567920145),(1616,53330676473882),(1617,78621188775968),(1618,4722915986902551609391),(1619,74962256293718159898493070),(1620,9224218816401005322387),(1621,1058442681200525451),(1622,96768768688267),(1623,8633913992245169700999),(1624,100617126535303),(1625,797205857883873312),(1626,9187573052624927580329),(1627,576496490458341408),(1628,68723839295520),(1629,8117414155484147122209),(1630,75264524655624065786445995),(1631,576529479699906619),(1632,123709554950289),(1633,68917073626653331433922705),(1634,564568668182813981154997411985),(1635,562985691710447648),(1636,1126033512673460370),(1637,1013431976446263389),(1638,96216797290539),(1639,616567590700032066023480500418),(1640,96768768655375),(1641,8412728726838752854169),(1642,9150404786069051392062),(1643,8523413698176957669542),(1644,3578961118364319481888),(1645,508942496181911584),(1646,68917073752787110309036226),(1647,616566985757479882396976824496),(1648,564568668109027014758045581457),(1649,616566985757479887895810031776),(1650,4722915986902283173935),(1651,4722915978653194444847),(1652,4612194960923368480800),(1653,72846193342493847952310448),(1654,2393596698779919464766936428363803),(1655,75264044999724857205956753),(1656,950361788171845811),(1657,132506722246832),(1658,53330676531260),(1659,9224435015573008933037),(1660,1126029113016328365),(1661,941305654608928800),(1663,563016478237351968),(1664,616563056637872164009267445920),(1665,409860004838113297),(1666,6715051742027816812576),(1667,16644980855),(1668,1008892084880941088),(1669,418884799030550555),(1670,136347495702621),(1671,34088149114895),(1672,131948845154351),(1673,6973711533059362496566),(1674,8633913966403424993342),(1675,1982587),(1676,4722929486155286577184),(1677,8228094636420488208523),(1678,1121528812326486185),(1679,619026542606899267359222423584),(1680,1121523314097201318),(1681,1089971173032460314),(1682,14563295287),(1683,67706708906965453899309088),(1684,100063879888922),(1685,824254950418817166),(1686,100617059377294),(1687,1062978719642509451),(1688,450610),(1689,316949525873638328061315514394),(1690,279249017567887377),(1691,1121528813870096557),(1693,96218610016391),(1694,136345952141401),(1695,1121495274805731392),(1696,8389615680),(1697,8412526040113757782171),(1698,133056611442779),(1699,38689979952037593375571990),(1700,8412557571358731739286),(1701,316948316947814208183245996054),(1702,137454323122290),(1703,1053965466362183771),(1704,1008906933388910688),(1706,1121528814205477009),(1707,79171347521552),(1708,1080949679992610877),(1709,85772310036623),(1710,131951865233435),(1711,75566276283484032883556506),(1712,8670996638174947926184),(1713,6715317438460631187470),(1714,4612231017210392879133),(1715,56221765803444318450991162),(1716,37783027450004829408452640),(1717,460568707159069433919128731663),(1718,4722897968104854765627),(1719,1008908583326973984),(1720,32439284269085),(1721,35188331962400),(1722,1089933785946128398),(1723,37782289463146641447313440),(1724,4722929499350030311456),(1725,53330676473870),(1726,1085497267535306928),(1728,15571148995),(1729,100063813263414),(1732,9187564045425672822929),(1733,9664684048),(1734,16617195854582279560451134473835200518),(1736,576527830432464961),(1737,549504033108009025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577935,get4 s2577935 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577935 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cb435c87250855 0x1954281442b8b56 0xc6c30b815f0856 0x358c14880f10a66) (w 0x185c18d842b0caa 0x3c4148853302be 0x14ce18d8c7a8857 0x185c32ac31b0659)) (q (w 0x8b4299472582be 0x452299c31b009a 0x1ba43ba87a7087e 0x48c16b815f0636) (w 0x171c3f6411581ba 0x20de21f8d930247 0x3740a18d0b0931 0x1ec2998115106e))) (q (q (w 0x185c18d804d00fa 0x4560af850302be 0x21fc3a0815f11f1 0x10ac42081150e5e) (w 0x14ce18d8d46822b 0x11c424d839508d1 0x20de52186d0872b 0x57c30b831b015d)) (q (w 0x2be2158841022a 0x18c0fe838f00c1 0x34ca08ac8e70cb6 0x26643f3442b88e6) (w 0x2f2616580ae96b7 0x35143d085cb0f49 0x342e0f882f299fb 0xc2c0dd897318a9)))) (q (q (q (w 0xb0c07080090582 0x33242618187058e 0xa243008119022e 0x35161638c129a73) (w 0xbc4184830b0b2e 0x34e630082891a72 0x19826a3cc430fad 0x2e140044d539886)) (q (w 0x344443883e9010e 0x6ec5a34d638f3a 0x2d1e01c80e1010e 0x21ca6a3cd471aa6) (w 0x351c23987d9168e 0xb1c1618d631a8f 0x152416b8119022e 0x2b263008ac89aa7))) (q (q (w 0x3c62584c71a5d 0x1e846b08c269ac7 0x309e56486010f3a 0x4541f48b851ac5) (w 0x2b246a380050106 0x314208ac2c7184e 0xbd4203830b06a6 0x31c06f80c505e2)) (q (w 0x354c08a800d050e 0x151c2a485430c02 0xc2c4b941159a72 0x2d1c0048669184f) (w 0x130c0c382c70586 0x46430082891992 0x10ac4394c51822e 0x2c1a69cc10310e2))))) (q (q (q (q (w 0x91c05283e916b6 0x34e401c832d1056 0xc6c683814500e6 0x345c081815f0c2e) (w 0x314408b811905ae 0xbc41858d44960f 0x2b2430082890b2e 0x314621f86fa96b7)) (q (w 0x341c69ccd170bfd 0xc6c30b8b5b1a8b 0xc6c0268115160e 0x304208ac15f0c2e) (w 0xfa41c44b07800a 0x1f943ef8bf116b7 0x57c16382c30c4e 0xc6c02685470a86))) (q (q (w 0xa440578bc9022a 0x248c604462781e2 0x185c47f4c118c2e 0x185c18d8d171a66) (w 0x304247fcb5902be 0x20ac6ac4c1180b6 0x18e41e14d338652 0x21441a7839119f6)) (q (w 0x254464d84b309ae 0x46c06f8ac70182 0x2d6447f8c0b1822 0x40c0af831b0c02) (w 0x2bc5e48115160e 0x148a47fc0f10522 0x2d6630086b303e6 0xb0c55582891a89)))) (q (q (q (w 0x45430b831b0c4e 0x3c414880af1792 0xc2c68540af91fe 0x2a7c42441158c02) (w 0x31c2148c60105e2 0x39a313c0090026 0x185c2f448ff8546 0x1c09045e982be)) (q (w 0x12cc4734aab800a 0xfa45c24bc98fee 0x31c600781209823 0x33ee3aa8d690fcd) (w 0x3442638c01318e1 0x33ee2a1815f19f6 0x13438c8d6b0289 0x87a685c15f0636))) (q (q (w 0xc6c29b8a9105ee 0x203c09d45378c2e 0xf2c29b88f31523 0xc6c30089270146) (w 0x14de034815f0c2e 0x16ac596842b0e81 0x3e429b442b8be6 0x249c051809d07ba)) (q (w 0xc6c0908b9700b6 0x3044034815f0c2e 0x14dc1068a9081f3 0x249c05183cb0762) (w 0x1a40af86170636 0x249c05145379822 0x3e4063853707ba 0xb346858c7100d2)))))) (q (q (q (q (q (w 0x185c0af8103059e 0x35dc3ce40f98636 0x57c18d874f0f9e 0x14dc31c80f88a6f) (w 0x57c18d804d01e2 0x315207cc103015e 0x9842b189a30a62 0x3c62c863c9523)) (q (w 0xb3400480131826 0x14dc1f4889d1522 0xc6c0268cfb0a92 0x2a0e1308a829523) (w 0x17a60578a910bd1 0x1c6468581131acd 0x57c30b831b009a 0xe74030818c8e33))) (q (q (w 0x4dc0668487068a 0xe410582130262 0x2a46034809f0146 0x1bac36f8d7710e5) (w 0xc6c5488083010e 0x23cc68a4a9182be 0x4c410980a3077a 0xc6c3008a91018e)) (q (w 0x4ca548c0690c2e 0x2664439480f901e 0x2c00880c70dd6 0xf7440780cd06aa) (w 0xc6c54883cb07c6 0x1a40cc815f0c2e 0x203e089872687c7 0x10ae2d58b2d0856)))) (q (q (q (w 0x2624383885714e9 0x321c09a844f0846 0x1baa42bc6170636 0x29d4004800f1aee) (w 0x14dc0af831b0e0e 0xc6c02682cf1523 0x31c4063885698e3 0x3c438c83e3061a)) (q (w 0x2bc30b815f0856 0x17a4166831b009a 0x31ba07cc2cb01f2 0x57c69343e3849a) (w 0x3e616580af01f2 0x1d6c3a48d790eb1 0x1cba215c15f0c2e 0x57c18d87411aee))) (q (q (w 0x1c941148d7a8bd3 0xc6c026842b0bd2 0x1e6c37482728e33 0x88c0898ced15aa) (w 0x50c03e807b044e 0x3740af831b028e 0x8aa111c24b0492 0x88c19642278baa)) (q (w 0x13438c842b0bd2 0x21040af86170636 0x8ae0af88b88447 0x1f8416183890e0d) (w 0xc6c163822b1aee 0x8ae1f4854702be 0x291c14a80131521 0x1e842988b670216))))) (q (q (q (q (w 0x151c3cd86e90eea 0xb1c37882290a6e 0x8a42b188ab01b6 0x8941f4822b048e) (w 0xc6c0268cfb0856 0xf5a085c15f0c2e 0x88a112c6430cb2 0x42e05780f90216)) (q (w 0x1d6c3a48c510eb1 0x8ae2398ae08447 0x35b2124c7a70fda 0x20542ce86170636) (w 0xc6c11182490b3a 0x1f7a111c15f0c2e 0x42c11142499252 0x6f2057c0af01f2))) (q (q (w 0x3e619f800b0672 0x21b2085c2ff0f51 0xb346314223844e 0x89e273889d1506) (w 0x1ebc18d804d191a 0x150c2a488ef0f66 0xc6c2ff831b009a 0x16ac06e886f0f6e)) (q (w 0x1edc16580af0e62 0x89c3d7424b815e 0x150c2a488ef0f66 0x9ce21b8716844f) (w 0x1edc11385ab1b21 0x21bc423831b009a 0xb2c057824b0e62 0x20aa113c0af0f6e)))) (q (q (q (w 0x1844299424b8c22 0xf5e1318874852b 0x10ae185830918c5 0x2bc39880dd0529) (w 0x18443fd42958b3a 0x19fc18d804d0a67 0x32a229bc0af044e 0x180454f86ef050e)) (q (w 0x1ebc5a383d70856 0x150c2a488ef0f66 0x16743088d908857 0x17a618d804d0856) (w 0x3422215c42b0bfd 0x89c14a85370bd2 0x14744924295815e 0x63c04383630786))) (q (q (w 0x2a7c4888b4d022e 0x318c398877b0c02 0xf5c47783e90712 0xf5c1c48c630612) (w 0x23bc3d987af07d2 0x1342ff85430a92 0x211c2ce86110636 0x1cc406e81510d8a)) (q (w 0x14de0578295044e 0x17a608c81170ddd 0x544362842b108d 0x18440268537052a) (w 0xc6c05782270b3a 0x89c0578c82844f 0xa5618d8d76844f 0xb7416d81a10569))))))) (q (q (q (q (q (q (w 0xc6c02682ff0636 0x44c3bc86ed0f56 0x1ee405787310f32 0x1d2c39885ab01ba) (w 0x1e620d0c0af044e 0xc6c02687b9052a 0xb6e05782270e96 0x3542215c24f0d69)) (q (w 0x10ac3d983e90712 0xbfc16e81e50f62 0x1e64089831b009a 0x68416d88470f72) (w 0x68605782270e96 0x1d2c0d085d50f31 0x87a057c0af044e 0x68603481f30a62))) (q (q (w 0x87e33481bb030d 0x1f62113c52d1759 0x17143ed42db88e6 0x17443f042dd8fce) (w 0x1e8a215c8e10f52 0x1b4229bc7e70b8e 0x4c32e4643887e 0x1f5232cc00f0012)) (q (w 0x4ea38cc5a70b46 0x14bc5094815819a 0x24009865a9057 0x11bc3234847801e) (w 0x11cc3d0485788e2 0x864099486d8fc2 0x30c42a4875861a 0x15ea061c5790af6)))) (q (q (q (w 0x2156300857919e2 0x1d82455c5a31835 0x26643b948b99472 0x24962e3877291c3) (w 0x1da2494c5d10ec1 0x290a51cc72919ce 0x35043b94a4782a6 0x1c344088a391523)) (q (w 0x29251cc86f015e 0x2c3c013819f03ce 0x31620f3c1bd09c2 0x21e445c4b67913a) (w 0x2044386876b0a8e 0x18ac1fa48b9815e 0x2cf21fac4e9152e 0x2d42315ca450506))) (q (q (w 0x115c5384b51833e 0xfa42ae84ab0a5e 0x150c3b684e716ce 0x1c343b383ff146a) (w 0x1d8439488110ebe 0x17841c58a6896cf 0x160c2c6847306aa 0x12cc0fa877308c6)) (q (w 0x1d9c3008b670ede 0x1d820fac7610ebe 0xa7452245e18e2e 0xfd41c48355167a) (w 0x1db41eb83e91416 0x1dbc25985ff0a86 0x7d43b8843f0bc2 0x20443af87670c02))))) (q (q (q (q (w 0x19dc39480dd10f2 0x2cf20fac70d00f2 0x216444e8a83059a 0x150c3b684e70a06) (w 0x7d4394870d146a 0x28e445c88111522 0x1782534c0af0ec6 0x1dc421f872901ba)) (q (w 0x2a0e057876314d2 0x79c51183e91735 0x21641ab880d037a 0x37440881471466) (w 0x19243b041e78966 0xd525b3c0dd1447 0xfd41eb8b590c56 0x140c0a488590206))) (q (q (w 0x374408875f0ece 0x18042598a0b0e52 0x150c3b68b670e86 0x10fc541876f03ce) (w 0x2a440fa8a690ee2 0x1c343b180f11172 0x28e405787291022 0x15244d840f190de)) (q (w 0x169c672870c83cf 0x7d605788c90ed2 0x7d21fac1530d79 0x7d60578761124a) (w 0x2e2a315c1e51389 0x21bc0fa48b9895a 0x249623a86bc83eb 0x29324e2c2cb01e1)))) (q (q (q (w 0x151c4e28771115e 0x1dac3b985c50e1a 0x11aa51cc8c9015e 0xe1e2e88111070e) (w 0x23ca534c5cf0e85 0x4643714a839afa 0x150c5ad876c9523 0xb1c1618997167a)) (q (w 0x1dcc239849910b2 0x1d84457870d0ede 0x3c451c88c9087e 0x2bc3b189c50ee2) (w 0xee42988a8c915f 0x2cf415c84e117ce 0x12cc16382c315ea 0x7d44e28a39115e))) (q (q (w 0x2be30080af01e2 0x1cda078c20b189d 0x1f720fac5a50b42 0x22be62f87570ba6) (w 0x27162e185cb0fc1 0x28e607380131991 0x2bd60a9815d0cd9 0x15ea5acc0e71991)) (q (w 0x2d6e300829f055a 0x2d9e30986090fcd 0x2eb639385d30e71 0x306e2e785c90fd5) (w 0x306c3ad85c30ead 0x317e2e3879e9837 0x2a0a637c14f0d89 0x225408d4a838a62)))))) (q (q (q (q (q (w 0x56434c4c7185e2 0x3546a54c8382be 0x304c5ac4c8d8882 0x4c5974b598026) (w 0x211e3e18846965f 0x189a597c79d165d 0x84454646278d02 0xe4461a49eb93d6)) (q (w 0x339e22086b09953 0x19aa676c0d51349 0x1e7a67dc15d02b2 0x11043534d098b4e) (w 0x34562ce87a69a17 0x1f92693c59d0da1 0x34643b94d418b3a 0x124411080af1906))) (q (q (w 0x88405786990882 0x26943b04d198922 0x24c64988bf29a8b 0x1f626a3c02b12e9) (w 0x1f8a6a5c79f13ae 0x1ea26a8c7a30e2e 0x1d626a9c75b0226 0x19d26b0c7510b36)) (q (w 0x50c03c867d0226 0x359e1928d63828e 0x35a62cc859b0fa9 0x1fa26b5c5dd0c05) (w 0x265c3f14d6d8b42 0x35b43eb4d778fce 0x35dc3f24d699ad2 0x35de6b485fe9adb)))) (q (q (q (w 0x1f4a6bdccfd0bfd 0x35fe3f18d7d8b42 0x30626c2c1e518a5 0x3066007819d0012) (w 0x1d526c3cc550bfd 0x13ac4bd498d931a 0x364601a81c09b1f 0x195e32b89a50d85)) (q (w 0x136a6c9c1170d21 0x365e0d88d9583aa 0x1eea32cc6c70cb1 0x11043554d998b36) (w 0x36762d386c89b37 0x1a7a6cfc4410d2d 0x12044414da18882 0x28c1bd80408903))) (q (q (w 0x76c1bf409d813a 0xdee10e8c0283b7 0x326a1bfc21d1901 0x8843f74c038bb2) (w 0x45608c81148fdf 0x2a9a16fc31f05bd 0x17644d94aa7869a 0x316e18f8c5a9367)) (q (w 0x2aea56cc5d915b1 0xd1446e4abb86a2 0x21ae1a1886a91bb 0x162263dc5ab18f5) (w 0xc5c63f458984f6 0x68613081a0862f 0x2b0a46fcbd911bd 0x17646054ac3869a))))) (q (q (q (q (w 0x9ae2e6826a9817 0x330a63fc31f1925 0xd2c66f4c8182d2 0x23d60b488f49927) (w 0x92a64dc15b1915 0x1744315424b8642 0x2c2e2ed8b0a8c57 0xc9a661c60f0b65)) (q (w 0x123c4324cdf8632 0x2abe0cc8aae90cb 0x22aa5c6c1991719 0x17b419445cb8b96) (w 0x1b5e2e186d69157 0x368e25985d70af1 0x21aa55dc3451575 0xc8c63d486b869a))) (q (q (w 0x318618f8c6098f7 0x6824a2c6091289 0xddc56141a18616 0x9ae2d5826a86ef) (w 0x18aa561c3431925 0x17d42a7462b863e 0x324e3088bc28a9f 0x2e32675cbd919d5)) (q (w 0x54c4e14b8d84c2 0x22ae2fd88aa9387 0x1e361988ae30f19 0x32926d2c211189d) (w 0x16743454da7863e 0x36ae2ce8bf09b53 0x14026d6c20b0401 0x146427045018b86)))) (q (q (q (w 0x1a8406a8bf68a33 0x1e644d2874a9b5f 0x36ce19e85789b63 0x36d625389c908b9) (w 0x129a180c301180d 0x11345504db78802 0x9e46da444d8946 0x1aa213cc977094e)) (q (w 0x6a444b4977888e 0x36e61438184912f 0x2ce26ddc43f0e95 0x30862ed81f91842) (w 0x36f63ee85450fa9 0x36fe3f085450fb1 0x37061208517122d 0x2f9a6e1c4b9161d))) (q (q (w 0x31bc33f4dc583b2 0x22c5f94af595ea 0x31be4da87d097e7 0x34526e3c43f0f71) (w 0x1f626e4c887134a 0x15143a84dcb9362 0x15143654dcd8ea6 0x15143d04dcf8d92)) (q (w 0x26943d34dd18f3e 0x133e26783c89ba7 0xf126eac59b191d 0x153a6ebcb7b0472) (w 0x1fe26ecc79f08e6 0x340c33f425184a2 0x18cc00081788ff3 0x60be86290c6e)))))))) (q (q (q (q (q (q (q (w 0x425d84bf15d9 0x8d41048297038e 0x794422862b18b6 0xcec04783c88003) (w 0x5e600583390022 0x8263aa85410ea1 0xa5e3d985410f5d 0x12fe3f2843f0f65)) (q (w 0x1d62314c5cf0eb1 0xfec52e462b9b76 0x18de23a87a68c67 0x38c00a80b91761) (w 0x313a62dcb7915db 0x15043eb4d0383d6 0xffc4e84dbb8fca 0x13943ab4ddb88e6))) (q (q (w 0x37763ad87550ea2 0x32aa6efc1a91749 0x60c5f64cab8102 0x1dcc272876e9bc3) (w 0xbb2272c7690eda 0xc6c2724de38616 0x251617f89449bcb 0x379e3f38c1d0f46)) (q (w 0x277433485890b2d 0x25d22c4c2890bb2 0x1f446bd4de992a2 0x2d826f5caa31ad2) (w 0xc6c3a14b618232 0x18f26f7c31f1bdb 0x37926f8c65b0a82 0x25445634de5887e)))) (q (q (q (w 0x37aa6f9c0df12a3 0x46435e4de59bca 0x57c37181530b12 0x37964d58de49bd7) (w 0x15043ec8dd90fa9 0x37bc60d8d690bfe 0x37742728de71bca 0x1da2272c43f1bca)) (q (w 0x1bec3a44dd99362 0xbfc45585fe9bbb 0x37640af8dcb1bba 0x13946f78a9318de) (w 0x1daa272c43f1bca 0x45c54849299252 0x60a548c1530d7a 0x31be17982f1050e))) (q (q (w 0xd026ecc2891991 0x175437543418106 0x17543b04ddd8dbe 0x379e13782de9bcb) (w 0x37d60fc828705e9 0xcb25efcbdf122d 0x1d0a2a9c49d0aa6 0x24943b04de59bca)) (q (w 0x154e2a985fe924b 0x1da21fac15f07e9 0x57c5484df782be 0x37e60af86e29523) (w 0x1fa6fdc15f1bc9 0xc323862507a6 0xe00e80d90c46 0x25e200ecca317bd))))) (q (q (q (q (w 0xc6c38e407f8bb2 0x1f5c2a0877107a7 0x4e2312c4e50fca 0x5cc04e471d8542) (w 0x139409187a692f3 0xd6442b41238c4a 0x36457184990c46 0x1dbc21f871701b6)) (q (w 0x1d743b286e10ed2 0x5f40bf857289cb 0xd64323862302fb 0x1c5c57180db01b2) (w 0x11cc6df462587fe 0x13941e9843f0932 0x24c21e9c589008a 0x12dc1e984e58bb6))) (q (q (w 0x37444fa43d38b12 0x1e94272831b0f42 0x162425b83d30ec2 0x1da42a2876a87a7) (w 0x16260ba810089cb 0x285a329c05f0ca5 0x23c46b248578102 0x9da498c7a90d86)) (q (w 0x15b42b983670b0e 0x12b41ff842f0152 0x21b43f587d910e6 0x1e3425e846f08e2) (w 0x9de24c8bc70df6 0x352a2c3c8c91aed 0x1342c38549087e 0xcec0c245879192)))) (q (q (q (w 0x37d40fc82f50a52 0x10fc13b4bdf8bb6 0x151433242779ad2 0x2f7c13b4d4b8c7a) (w 0xabc16b83d3096e 0x1c4a2c3c9ab0b0e 0x1d843cf831b03ce 0x26c43cf41e78b0e)) (q (w 0x12dc0f38bdf1ba2 0x161c3b083d30636 0xd9c1fe41e79356 0x10cc21886fd06b6) (w 0xd6e38b87d50e2e 0x1d4445b82950fb1 0x22dc6bb85490ed2 0x292a1e9c1e71bde))) (q (q (w 0x1d5c37e80038006 0x1264238846f0c4a 0x1d421fec221008a 0xd6c1fe86f30006) (w 0x11bc238878d097a 0x8840228499178e 0xf4c0f38d69087e 0x11617f88aa8007)) (q (w 0x37343ad8ded1331 0x1bec6df8dca86b7 0xd6e1ad831f087e 0x166c3b480450fb1) (w 0x1160f3835b1ac2 0x1121adc25d1bbd 0x165a001c003136a 0x175c0c3818f030a)))))) (q (q (q (q (q (w 0x1d5c388875a808b 0xe7c4ad43d3863e 0x29241e0834906a2 0xff6089801c86a3) (w 0x10fc25ec9d70eb5 0xff61ff83fc8b0f 0x1faa312c1e70b0e 0x189621f862513ae)) (q (w 0x1faa379c6fb0eb5 0xbfc5df46fd91f2 0x21ca388c4730b0a 0xfec00e478d8df6) (w 0x1ac406f80c7018a 0x44c24c88f11322 0x1e34145849113ae 0x79c00184bd063e))) (q (q (w 0x8fa001c43f0c4a 0x1ea200ec25d0352 0x1d2418f876114be 0x3742001c1e70006) (w 0x1d243cf8dd5136a 0xe549800283cf 0xf0225ec96918dd 0x2d8400146259256)) (q (w 0x1e9443889309157 0x33f424882770ec2 0xc15788ab05ae 0x9de5518d6b087e) (w 0x22ae3b78b330ee5 0x22ac47c83fd0fd5 0xff660d81030b0e 0x1d843d48a5f0e91)))) (q (q (q (w 0xc13b83d307fa 0x5dc6324277887e 0x17402a891687a7 0x161e060840887fb) (w 0xa242ec8993148a 0x22ae33482770006 0x330a3c6c3fd0f19 0x2fc060857f0b06)) (q (w 0x20e40f3843f0f1a 0x20d433482770006 0x2fc5ee40039156 0x9dc4da800283cf) (w 0x9de0af8b3c8007 0x57c3c6c8e10ec1 0x23240268df70a92 0x37aa455cd690006))) (q (q (w 0x17fa45bcc831be6 0x1524470c59b1bf6 0xfa41a048f99bee 0x22dc47c80029263) (w 0x22ac00188c9009a 0xec27c897a9157 0x215c655890303da 0x97c641814b06b6)) (q (w 0x258242bc49110b2 0x1dac3b988b7895a 0x57c67e859b0ede 0x2f7c14380c507f6) (w 0x37e406380df1bee 0x23e625b83f51906 0x1582470cdef11c1 0xfa41e38dc11632))))) (q (q (q (q (w 0x97c47084e50112 0x215c47c849110b2 0x48c00188ab1bee 0x1582470c00302be) (w 0x121c1a483a309f2 0xc34034821b0266 0x10140d482c3190e 0x26ac14580c50582)) (q (w 0x37e406f80c711c2 0x21641fa825f10ae 0xc0a584911906 0x37e2243c1231156) (w 0xec459456197c6 0x7bc0448a1690af 0x57c59e89b109ca 0x2e416081a90586))) (q (q (w 0x31e46fd8561017e 0x37dc548825f1bde 0x12442438c8310b2 0xe09188ab0006) (w 0x1b2091c15f0ecd 0xbfc629406d861e 0x121e0da8cae861f 0x90c12281d11a05)) (q (w 0x22ae1008b4c8ac3 0xf02470ca7f02e1 0x285247cc3390676 0x1572427c84f098a) (w 0x3782481c4c5098e 0x1c24b4c187031a 0x1c604f80a5042a 0xb424ebc4371995)))) (q (q (q (w 0x26a252fc19b032a 0x139c26d8b618392 0x108c2bf4bdd98b2 0x7dc49a4be3882e) (w 0x1f0c3c58354926b 0x31e606b8c6098b3 0xcfc19e801515f5 0x246617f891895f7)) (q (w 0x33e08082a7019d 0x19b2661cbd10ac5 0x1a82665c15b02a2 0x1daa636ccfb18da) (w 0x340e3d88cfb82be 0x1e646b0c15f0ec1 0x1d8c0ab86a09acb 0x93c4224d6b9906))) (q (q (w 0x37060a886c29aef 0x372e35e814d0d31 0x1d7a6eac1570d1d 0x163c5144ddf82ae) (w 0x37ae2d4872e9bc3 0x37b63b8859b0ed1 0x1db227bcc9109ed 0x37526f7c6070c16)) (q (w 0x37ac3cf4dd582a2 0xfcc0b784a69bd7 0xfd464487629be7 0x37d606881429913) (w 0x1f2a6fec2fd196d 0x17544e84d999b32 0x37fe2d4873093a3 0x22a43f686110ee5))))))) (q (q (q (q (q (q (w 0x372e6ea8dca9153 0x380636981510ee5 0x380e3d4860b0ec1 0x1dcc3f38b6f0e81) (w 0xa0c0f580e69c0b 0x363e0c88d8e9c0f 0xbc238fca9d0e3d 0x20fa703c2f31c0e)) (q (w 0x60c5364e099206 0x29d2705c119022e 0x60a706c26104c6 0x302456b805b022e) (w 0x1d0c0af874a9c1f 0x37fe6ff87ae9c23 0x17a2709c117030d 0x6b46904e159522))) (q (q (w 0x45c0c182ee9a43 0x2a7438f8e179092 0x2a7608c8e128e3f 0x3a709c1191c2d) (w 0x26143b94115822a 0x7dc0c149859bde 0x91c17b8b389bdf 0x15c43dc4e178652)) (q (w 0x544363457196ce 0x385e70b832c96cf 0x1cc270cc15f0f6d 0x16c6044e1b82be) (w 0xfdc6654e1d95ae 0x1fa270fc14b094e 0x1cfa710c59f0b4a 0x3886710873d0b32)))) (q (q (q (w 0x388e3008b4d1605 0xac61d4e25969e 0x223661f888c9877 0x1faa61fc10308d5) (w 0x271c1e24e278c12 0x1fac305876e938f 0x36ce19f8db29c53 0x159462381d112d5)) (q (w 0x14d4297866909ce 0x38ae2de855c92d7 0x15e41f8863f12d6 0x36cc22a88d30afa) (w 0x1144506866891a7 0x2824394496b8986 0x1d02716c5ed0d32 0x38b430586b11412))) (q (q (w 0x284c29a8c470bda 0x130c1f8863f12d6 0xfec6d98455086e 0x182c35848d391a6) (w 0x234c41e496b8d32 0x1f3c305876691a7 0x1e5c305875e9413 0x38be1fd842e9c5b)) (q (w 0x2852718c3fb0861 0xfc45728e338b7a 0x271a71aca091c5a 0x139c50a814b0be2) (w 0x182c34c89c79c6a 0xfc42eb860108aa 0x1ac2305ca091c5a 0xfc4550860b138e))))) (q (q (q (q (w 0x18042eb8a091c5a 0xfc62dd845511a6 0x28e2305cc6b0865 0x2502469c83d0b1e) (w 0x7445ac43f187e2 0x13c410b85bf0b1e 0x271e6488ac3163a 0x250258ec1550ced)) (q (w 0xfc671483f10896 0xc445038005162d 0x22942eb883f1c6b 0x282471683f11c52) (w 0x175c320483f891e 0x38a441f84f1138e 0x38aa41fca0907e2 0xfc441f863f0752))) (q (q (w 0xfc61f28a091c5a 0xbe01780250701 0x90241fc02d0385 0x319a49fc23f127e) (w 0x357a4e3c143134a 0x290c39d4c679a86 0x357e47a86ce9a87 0xb42714c0630265)) (q (w 0x2d845bb4e2b8552 0x25025b0c4e70bb6 0x8ca71bc7c7156e 0x1c8424783c5033e) (w 0x285442e84db048e 0x112c1f584b916ba 0x1f1c71b863f08b2 0x1cf42fc85fb0f1e)))) (q (q (q (w 0x8ce38c84e70b56 0x1b3c0a788090edd 0x47c25186890906 0x1e3c3e3870307ce) (w 0x8cc3f185fb0bda 0x23343d243eb891e 0x121422a86cf0d5a 0x1e3c3e383eb094e)) (q (w 0x51a1f5c48f0bf6 0xc1c3f54b5d80e6 0x1dbc19486cf1c6f 0xfac0a585fb0bda) (w 0x82c5f28bf48bdb 0x38e6039881697eb 0x38ee2d5873d117a 0x299c5c783b50941))) (q (q (w 0x118c42e84e10486 0x6dc71d8be517ea 0x123c3c787c7114a 0x16ac39e82330ede) (w 0x8cc64d87208467 0x1dbc356868901aa 0x52c2f6816b02da 0x1faa119c71907d6)) (q (w 0x13821f5c757147e 0x6ec1b18aa30972 0x8ce1198d068bdb 0x2fd6050806902e5) (w 0x281271dc4730fd5 0xb2c5d14a058706 0x8cc2d5873d1a0e 0x38fe06888169c7b)))))) (q (q (q (q (q (w 0x57c71e86fd0f49 0x8ce11987b50ede 0x38a37ec2871859 0x244a616c005001a) (w 0x244a207c40f0162 0x292055c4130156 0x85c4d1441397ea 0x14c45c149139426)) (q (w 0x38f62a185fe97eb 0x125a720c2330bfd 0x1dba24bc60f087e 0x26409d4e4382be) (w 0x391e67584a49c8b 0x34e2724c1130f49 0x56c3b74e4b8a86 0x5446af4e4d8d12))) (q (q (w 0x1f1c726878f0ede 0x1ab26afce430f6a 0x357e3b78d5f02ae 0x267a726c2c31645) (w 0x1bec3d2499f8632 0x59405786ac9c9f 0x394e20084a89ca3 0x9424cfc543133d)) (q (w 0x402128c3250a86 0x39443da4e5582d2 0x1a6422084989ca3 0x11d623a85f105d2) (w 0x158272bc1b5104d 0x255c3b04e598552 0xaa44d98e5b8ede 0x232441386691066)))) (q (q (q (w 0xba434c831f0e86 0xc7c3a187670ac2 0xb142b04e5d9192 0x1d9c72e84470ee2) (w 0x20cc464831f0e86 0x1daa72ec2e90d32 0x176c3b783fb116e 0x24443b88ad1018a)) (q (w 0xb1415482a7054a 0x20cc14385fb0bee 0x158245bc31f0e86 0x60c13d8e5f811a) (w 0x39860fb8ac70582 0x8dc59e8e0b1591 0x389473081b50352 0x1d0c3af8767111e))) (q (q (w 0x398e41988c9063e 0xbd2732c08118ad 0x7ac4478c3917fa 0xaf4419488f8c02) (w 0x1af464484749ccf 0x1d8c3b08e671cc6 0x2cdc045818488eb 0x398413d85611cc7)) (q (w 0x20ca730c2c1158e 0x250c3b84e678576 0x158472e82c51176 0x17ec2f8802b0066) (w 0x1d0c46488331cc2 0x250e3b3875f063e 0x1dc42b286ff0ed1 0x7441df83b71176))))) (q (q (q (q (w 0x4c2b081d90592 0x250c3718aed054a 0x223c17486990882 0x20cc73086011cce) (w 0x1d7c18f87431192 0x1d0c23a888b0ece 0x11d63b188c9063e 0x1bfe14380b905e9)) (q (w 0x19dc445c1550d31 0x250e1ff8c3e911f 0xf2223ac48f08e9 0x378c59e481f903e) (w 0xc7c3a18c3d0232 0x8fc07f824495db 0x176c0fb82bf182e 0x30f623a860281ff))) (q (q (w 0x1af261fc00507f9 0x1dca603c761180e 0x2cfc61e82eb116e 0x1da40d4831f0e86) (w 0x22de41988c9036e 0x1dbc3b08c0d0d79 0x2d3415285d90dfa 0xc7c3a185ad05aa)) (q (w 0x257a61ec2e91066 0x1d0c3b08de3918e 0xc2c37e4e61863e 0x160455186688dfb) (w 0x1d844af83ff0ede 0x1af473082f50182 0x1dc41628b3d0dfa 0x60445b8773187a)))) (q (q (q (w 0xb040da81b70352 0x232418f87430ebe 0x397245bc4751066 0x61415c88c9011a) (w 0x1d0c41982870ebe 0x176c6e14c3d863e 0x61461e86030ac2 0x9ec15c82870ebe)) (q (w 0x20cc23a88b70512 0x1d9c18f87431192 0x30f6464808b116f 0x1dbc02e84ad099d) (w 0x17ec49b8c0905da 0x22f43b484750bfa 0x20cc12282b9033e 0x1d0c45b81f7187a))) (q (q (w 0x2d32267c8c9063e 0x1d84267800f1bc6 0x1dcc57686bd0ece 0x24e441982450572) (w 0x1d0c45b81f7187a 0x2cf2267c8c9063e 0x209c5a682b91872 0x24e4267876b0bb6)) (q (w 0x1d0c45b81f7187a 0x133e41988c9063e 0x232245bc2131679 0xa9445b4aed8116) (w 0x2bb437180b905da 0x30ec6188245047e 0xaf4464831f0e86 0x22de41984cf0576))))))))) (q (q (q (q (q (q (q (q (w 0x226c3b88a730edd 0x2cfc15282c50ee6 0x20cc17486990be2 0x2e4464831f0e86) (w 0x231c21845f1899e 0x34418f87430bf6 0xba434c8447099e 0xb24174c7710c06)) (q (w 0x11d401586e30be2 0x22dc0fb8833099e 0x17c6464831f0e86 0x17c42b082c505d1) (w 0x232418f87430ece 0x20cc26782bd08ea 0x11d62ed89cc85d3 0x1192267cc5d0ec5))) (q (q (w 0x305c17a45f187fe 0x22de0db84e09137 0x244a463c035103d 0xf2c5e348c987ca) (w 0x29ce68c8762939b 0xa463008e130521 0x2bb615b8b510869 0x2d4627981d10abd)) (q (w 0x21ba1cbc4f3072d 0x25343b444f3891e 0x22b623d88ac929b 0x30c627384591451) (w 0x25ac21b895707e1 0x21bc4c288a908aa 0x2ad44a0496b9c06 0x22a41f885691412)))) (q (q (q (w 0x2ad6437898512d6 0x17c261ec3830c75 0x281c70185f18706 0x11b455b8ab509e2) (w 0x13cc2f583e51282 0xfc42b48a091c5a 0x25ac43788a9130a 0x3c0048bee89e7)) (q (w 0x2bca437cbbb0bd7 0xdea454c259160a 0x2861e280a100a6 0xdee16782cd189d) (w 0x23724b5c84d0e51 0x2ee449583551426 0x282613a8d30930b 0x13255ac4e71b01))) (q (q (w 0x5400b4b0590ba 0xc6c1744bbb8022 0x317627985fe97df 0x13268ccd870099) (w 0x126c6424d639ac6 0x195c4e38748990b 0x1cc418b86a08caf 0x32726e1c4f30ec6)) (q (w 0x15143d84c9d8706 0x2046408804c9bc7 0x2cea53bc31f14ed 0x55c5e14e0384b2) (w 0x317e62f87d89787 0x313a709c1f91c2d 0x45c6644e1783de 0x24860f789209c5b))))) (q (q (q (q (w 0x1804194880714ad 0x18045a0480782ae 0x10b621681429683 0x317272ec1e71991) (w 0xa7c2be4e6197de 0x17fa14fc601055a 0xfa42b142ad8e32 0x39a62ec8ad69ccf)) (q (w 0x39ae04280390149 0x11364358a670899 0x1ce2435c4f30931 0x3040c74e6d8b56) (w 0x263c5a04e6f95b2 0x38ae71585be9ce3 0xbc2739cd371c05 0x17641418b5b1cba))) (q (q (w 0x86c10b8c209cbb 0x6b46ca8a009843 0x90441f823e9b2b 0x37ce2298df2907f) (w 0x17fa73ac1031221 0x1cc4134e778a7e 0x6e459b4e79828a 0x384e2ed8e129cf7)) (q (w 0x90c2b283b509b9 0x19bc1d985649cfb 0x2ce611e8b388cdf 0xbba226c16b0899) (w 0x161a51ec2f1147a 0x17146524587882e 0x179c27f84688b8b 0xbbc0fc866889ff)))) (q (q (q (w 0xc2c1848b30994b 0x10e421e86469cff 0x3a0e38b872e9d03 0x333651f8ccd18a5) (w 0xf141e383710cc5 0x9407d803c9d0b 0x137c1e381cb0126 0x13b41af84a70702)) (q (w 0x1db2012c48f08a2 0x24e3d9803d82be 0x211a07dc4af0fb5 0x266a1c0c1a9054a) (w 0x1db43f38bef02a2 0xe061c0830b0d9a 0x15ba462c7d11189 0xb146b6456f83d6))) (q (q (w 0x1f445f7856f108e 0x1e2c25e8e690bb6 0xe040db81b50352 0x45c08c865a897b) (w 0x176c27980fa8adf 0x176c462876c81f7 0x35fc3f182b905de 0x1f9c0db81eb1812)) (q (w 0x3ec3f148c58702 0x1f4c02d8c0905de 0x1f9460e8bcc81f7 0xaa4162876d15a2) (w 0x14dc23d86cd0fce 0x211c07d865b0f46 0x6dc3e188c5182e 0x1b341c087e70352)))))) (q (q (q (q (q (w 0x2fbc0da84bd0ade 0x2d3c109884681f7 0xcb21c0c2a5047e 0x91c343876d02b6) (w 0x7dc122823f0102 0x2065f784f301f6 0x196c13d87c31cbd 0x20607d8081050e)) (q (w 0x211a25ecb0f1179 0xb02462c2c3058e 0x1582040c0fb0102 0x2fbc06887c316ba) (w 0xaf43b686ab02ae 0x1f4207dc8c50102 0x316c0fc85d917f6 0x55c2fe8927047e))) (q (q (w 0x231404082bd0d56 0x1db427982a50326 0x26ec488499b81f6 0x2fbc0ab8e610b82) (w 0x3ec3b6899b1a82 0x211a07dc8c50d56 0x3ee07d82c50592 0xbb42b7805517f9)) (q (w 0x1f0c2b083811876 0x65c04082bb057a 0x1d82040c0fb03d6 0x3a1466040fb9b82) (w 0x129424783e70112 0x10ca1c0c48f07ce 0x1292462cae3159e 0x41c365499b9d0a)))) (q (q (q (w 0x123c2298be89377 0x1f8a5e6ccc107ce 0x1b343d187e514ca 0x14925f4c7e70eda) (w 0x98455d81ff09a2 0x1b2c53287dc8a4b 0x1e843b587e10fbe 0x30762a38e6097f7)) (q (w 0x2fee2158d0717f6 0x316e3b881510da1 0x2fbc62d859d18b9 0x26ac1248bc09adb) (w 0x1154247859d0ee2 0x10ac5f7804d1cc2 0x1b2c0a882988493 0x151c473876b0fbe))) (q (q (w 0x13444b64d7f809a 0x2a345f48abb0a4a 0x123c1f383c10106 0x123c2a18ae51afe) (w 0x14965f7804d07ce 0x13422a824917f5 0x341c730424997de 0x92446e8a8d1a2e)) (q (w 0x14941d48455091e 0x2f341c0824700e6 0xf9c4e48df31902 0x330420083a908aa) (w 0x123c1e2848f07da 0x140a124cbcd07ce 0x1d521c0c73d1abe 0x1d8a292c7a30226))))) (q (q (q (q (w 0x169464748dd9906 0x24162f98904979b 0x26fa5f4c25d1401 0x141c3c249bf888e) (w 0x2612283c333066e 0x7ec29449858a5e 0xfc43f44bfb871e 0xfc630386050fc6)) (q (w 0x8cc3ee88af1ced 0x2a3a302c757063e 0x2e42a546078736 0x9040e488268a97) (w 0x2a3e04488af83f2 0x4c26adc0bf1ab5 0x122c3d14d7f822e 0xb1c1618b2e9b83))) (q (q (w 0x391604d8e449cbf 0x1272743c48f015d 0x145c1e14e89887e 0x3a360788b829d17) (w 0x39a675c7f319d5 0x2bc0714e8f84b2 0x180c17382449d23 0x233e46787ae9d27)) (q (w 0x8ca74ac4410cd5 0x5b46804e978b46 0x2eca45fca67117e 0x17843b74bb38742) (w 0x2ed61cd8bb48bc3 0xba2595c5db1655 0x339c3dc4d018632 0x13cc68085fe9d33)))) (q (q (q (w 0x3a766cd87b29d37 0xcaa74fc98f05e5 0x38a2750c76d1ab2 0x52c64488590232) (w 0x48e09187ac9c53 0x321424d80d50d41 0x23c40b9809f0796 0x39c08a80651912)) (q (w 0x2bc0ed857109de 0x76e5f78005091e 0x2fbc0ed87f70559 0x15c41448d1704f6) (w 0x123c0578baf091e 0x32163f7832c83b7 0x31b45f7804d14e6 0x3a8e24780af0ae2))) (q (q (w 0x76e751808303b5 0x1bdc47384db0559 0x84c10b82f31a5e 0x1bde0f88d170c02) (w 0x3212032c0650139 0x2762478c8917de 0x1bdc04e808300c9 0x454026817314e6)) (q (w 0xb2415c8bef01ce 0xa240578baf03b6 0x123c2b8800504f6 0x22c15c824480cb) (w 0x196032809d83ee 0x12dc38c8b2b1b0d 0x244a0b9c1f11a2e 0x5cc27384df0766))))))) (q (q (q (q (q (q (w 0x9ec14480e70572 0xb242798bef009a 0x19404e80af175e 0xb2c5d74065891e) (w 0x5ce0fc8c2e813b 0x24120edcdf512e9 0x166c40d41f183ba 0x15c62a087a28573)) (q (w 0x166e3a58ced0f31 0x257a2e5c3ff0b95 0x3a32216c107085a 0x2c1c73782c91b4a) (w 0x17647348c091c3a 0x1b1c17b82ff0d76 0x1bde6998329156a 0x24aa216cbef0859))) (q (q (w 0x1d0a40dc75f0ece 0x10542398c0315c2 0x23a42c68a530ec6 0x14b43b68a131036) (w 0x4e240dc52b09e6 0x106c2028417172e 0x12cc2eb8da3107a 0x4e4231896691d3)) (q (w 0x1d9c20480c1016e 0x24146f38580920b 0x1d0c08988e90b1a 0x24160f9820f041a) (w 0x77450f8a211472 0x175c4518a8d0966 0x2fbc295881b0ed6 0x16743b88e970be6)))) (q (q (q (w 0x16ac394842d0d7a 0x206e2d387690ece 0x27ac2f981dd1209 0x288450f87671472) (w 0x1ca42ce87710966 0x169c3b485d70b56 0x118c1aa49059d2e 0x86c4b988e90b1a)) (q (w 0x24142918b1f043a 0x287c5108a3913d6 0x1dc474b85d70966 0x1d9c2d587290b3a) (w 0x8762d387690ebe 0x142e2f985f90a15 0x1e43fa88bf0ced 0x123c1c1883b00e6))) (q (q (w 0x16743b881e50a16 0x9b2285c75f0ece 0x1fd437a83e50592 0x7b402f848f1732) (w 0x1dc445e85b70486 0x16ac39481b70b3a 0x1c3431c85a70ed2 0x44c11587630a16)) (q (w 0x142e3b584f305ae 0x2d6459f830b1811 0x17643b382c9058a 0x7742848cc88a47) (w 0x17e456b8c09022e 0x3a5c14485d90be6 0x28f41848b3c8a13 0x1fd418585088feb))))) (q (q (q (q (w 0x176414485230592 0x8743b5850b0e86 0x1dc435e87291036 0x167474b85ab17de) (w 0x6ec0ed421d885a 0x40c08b8cc9030e 0x17641858ad71c3a 0x2ff20edce970512)) (q (w 0x132284c87d1872 0x76c47585090dee 0x8742168bef09e6 0x3a5c14481970bb2) (w 0x2b5c3348e2c83b7 0x17646ce830b12e6 0x25d2284ce970512 0x383c0dd82d501c2))) (q (q (w 0x76c36887930616 0x1764216859d0a12 0x76e0c881971d2e 0x2d8c39d89d51225) (w 0x113c168450988e6 0x6440cb8b8d14a6 0x381c5e2804c8a17 0x142c39d81430206)) (q (w 0x3a5c2ec85090ce6 0x167439f81990322 0x1ae4185872d0e2a 0x13cc5f7821d085a) (w 0x269c2d581db0e62 0x16ac0ed873108e6 0x664667891283b7 0x176445281da8a13)))) (q (q (q (w 0x2e4451c41db9d2e 0x229237bc5d913ee 0x51a3face970bb2 0x1fd43988473134e) (w 0x22744c547f58b56 0x6b412e8b709037 0x1ce240dc4ef1036 0x22bc255824503e2)) (q (w 0x1cd474b86f7035a 0x1c5440d873b00e6 0x7c62d5859d0e7e 0x78453180d90285) (w 0xc0c182801f0312 0x2d2c39c801f8656 0x1cac2d38e970bf2 0x1cec12787330db2))) (q (q (w 0x7a0c4c7150b56 0x1b6439585a70bf2 0x7e12785ab0e66 0xd541bf83a91725) (w 0x25b41958117016e 0x7f40c18581148a 0x12cc5f689f308c6 0x6240d9801f1cda)) (q (w 0x7c4026807d049e 0x714277881b0e76 0x167439f8e970bb2 0x16ac39687350e2a) (w 0xa0c2ec8a3c803f 0x12d205bc9f70966 0x2dc38f82ef124e 0x208c689828313ee)))))) (q (q (q (q (q (w 0x1cb43fa8073003e 0x16ac39f86b90e2a 0x7e74b85d90b3a 0x19a40db89270485) (w 0x214416488d2816f 0x17644d98a450992 0x6d454e41898512 0x12cc41384751b3a)) (q (w 0x2de74b8289016e 0x3a5c2598c471071 0x6cc4918a3c8367 0xa242ec8073016e) (w 0x6ec54e40b79d2e 0x169c62387d70da2 0x6ce74b81890b3a 0x2dc0d98e3f12e9))) (q (q (w 0x313a05bce970312 0x39a20c4c1cb1222 0x76c00f80b71246 0x10b474b8bef09e6) (w 0x367c24c401f843a 0x19d20d9c473016f 0x123c45f81c59012 0x139c3aa81b30e96)) (q (w 0x76e3a7874709da 0x180a0f0c5750581 0x326c026887d0aee 0x1d3c3a388bf0cea) (w 0x7842df8451091e 0x31a40ed81b30e96 0x3a5c2d587270596 0x10b435d859d0eb2)))) (q (q (q (w 0x87400f85a70ea2 0x1d2a0d9c4f317de 0x244c28483cb1462 0x1cc5aa41db8e8e) (w 0x30b45e28147009a 0x31a40ed87550366 0x8745f784f30596 0x1d442ce8759188e)) (q (w 0x7c2d587270b4e 0x2f143aa41b39d2e 0x87427981db03c3 0x3a5c2ce8759188e) (w 0x1c9c0d981b7009a 0x169c00f87510b56 0x5b467741b397de 0x115c6cf882883b7))) (q (q (w 0x24ac1ed874b14a6 0xb1453a89130a12 0x7c63a7874713c2 0x16743ac82cb016d) (w 0x1d2c23985ab0e4e 0x2dc0ed81c4816f 0x7c43aa874f0e8e 0x1d442ce87591d2e)) (q (w 0x6cc2d587270b4e 0x2fbc279801f0d76 0x264200fc21d085a 0x1a9a05bc1130bf6) (w 0x1c5441c80b70596 0x2ad43c540b78b4e 0x71619181488367 0x7c608f86d51419))))) (q (q (q (q (w 0x87602d88bd07f9 0x6a659881a90b15 0xf2205bc0b71a11 0xf1a181c3390676) (w 0x28aa182c3c90736 0x1faa0e0c1c11b22 0x2c3c047437f87e2 0xe6e04483c6811f)) (q (w 0x25d21f8cbef0bfd 0x351a1fec0350066 0x8342a544b5805a 0xf9c33b45098dfe) (w 0x62460988908b17 0xa242ec807f041a 0x264a2fdc2a50396 0x1b560c18187067a))) (q (q (w 0x1bde2ec8c090a96 0xa2416085fb1cd1 0x1dbc45c87608bf7 0x345c38c876b0ed2) (w 0x20262638da48feb 0x206e3a185d30ed5 0x19da0d7c1af0381 0x70666586bd029e)) (q (w 0x2aea411cd4f0f31 0x176470e4829869e 0x21462ed8aca9077 0x2da2012c3df0049) (w 0x7cc59543df8bb6 0x22e61a68ac29123 0x295a474ce511abd 0x13cc53948eb8636)))) (q (q (q (w 0x1bde41d86f6920b 0x2542001c60f0005 0x176438f460f800e 0x248e2ec8e0e8e3f) (w 0x30c2493c5d91c0d 0x5bc1244951956a 0x259e61081728493 0x33aa4b6cab51ce5)) (q (w 0x123c748498b97b2 0x19064818640934f 0x281a4adc90312b5 0xc9411849d591f2) (w 0x184e309849c8463 0x24b22f2c6090bc9 0x168c52c492d8a92 0xc961928d3493e7))) (q (q (w 0x7a22f5c19d0bd5 0x168c219417b82f6 0x142e55a850a83d3 0x2b8210ec0550439) (w 0x5646464a13863e 0x185630a83289457 0x3a82207c335081d 0x185c2a94a3989e6)) (q (w 0x185e18d88068aa7 0x13320f8c00b03e1 0xc6419644cd8c22 0x618f80008c23) (w 0x2c6a18fc4f30655 0x16b400148078066 0x28f655a8b608007 0xae24b3c89112cd)))))))) (q (q (q (q (q (q (q (w 0xc8449642b98c1a 0x24b66238a1e8643 0x231210ec0050439 0x123c0f848c58b46) (w 0x13362d484cc83e3 0x2552000c1130001 0x142e5c189a30a16 0x1e1a0d5c08d0355)) (q (w 0x1cfa2e8c7770ba2 0x91c668495593b6 0x298e06a869e94b3 0x1d2a539cbe509c1) (w 0x1d42546c7b90b92 0x29aa55dc5a7016e 0x12745fb4ac382ee 0x2b5e22086fa9597))) (q (q (w 0x110467384730d3d 0x4ea570c49d0936 0x13e090811d009e 0xb5208ec8750269) (w 0x20fa43ac87d015e 0x7b41224b1b83de 0x322432b4b1f8b6e 0x2d8670c87709657)) (q (w 0x31c25b4cdd30eb1 0x2f143d94b938c02 0x2bc0428c56972f 0x2d045488c8310b2) (w 0x2fde51f87b8975f 0x225a610c2230bfd 0x2b445c9489783a2 0x2b4614182a9054a)))) (q (q (q (w 0x230c35d83070eb5 0x6946c1890a9187 0x13c09a4b9398be 0x4d612e8e8e809f) (w 0xc82617ce630489 0x2024294432180e6 0x133c34c45218a42 0x9422f84a0899f)) (q (w 0xf94414895108b2 0x113222cc4e7091e 0x15043b4445f9206 0x23dc20448298eda) (w 0x30c62a087d892a3 0x2e7c2184c398fce 0xbfc13a87ea98bf 0x156216fcc5305be))) (q (q (w 0x37439b4559875e 0x1d0c2e7876e98e3 0x10743f986708b9f 0x1e742ea874e8ce3) (w 0x321612e8d1c8fe7 0x30225cac58f1729 0x198a646c83b0402 0x2e6466083ed1be6)) (q (w 0x31c6bf4663891e 0x33462c18226999f 0x33ae042803915b5 0x19c62738671156d) (w 0x372c55bc4551981 0x34760a58ccb1a13 0x1d4a699c5410f75 0xbba69ac7550a7e))))) (q (q (q (q (w 0x1aea6a3c2f31ab6 0x1326a7c1070226 0x353c3a44d5b90a2 0x5443af4d4f820a) (w 0x2fbc32b4d7f8d82 0x1ca40ad86729b07 0x1d840ad867c9b23 0x36960ec84de9b3b)) (q (w 0x2932407c80f0e5d 0x2fbc27987930ba2 0x36960d88da48ba3 0x374e55885030d71) (w 0x1f4a6f9c1510d99 0x1f8c3d187db0b96 0x8641078c089beb 0x2ae62b48ab88433))) (q (q (w 0x381e0a584a510b1 0x383e5c183a51345 0x79a4c2c34f1309 0x1cc270cc4b30bae) (w 0x20fc0574e1d93b6 0x2ae1b680aa9c5b 0x1a621b6c43f0861 0x2340264e3f9456)) (q (w 0x39463b482e90a92 0x11d2731c2c31679 0x56c3434e6d9092 0x11344454e6f8eda) (w 0x222e3b3875f0cee 0x19ac33d86810899 0x222e445815702b6 0xd52739c3ff13a1)))) (q (q (q (w 0x17fa1becaf106fa 0x11cc24b4af189ca 0x13cc7448770892f 0x273621f89cc9d13) (w 0x1324f1c9e31091 0x23430188a5120a 0x2fbc16080370aee 0x15de1b181bb09c2)) (q (w 0x123c3b184410915 0x1a641e784e70eda 0x1da42ce87710596 0x15dc015881f0b4e) (w 0xb2c34c804302aa 0x13b41b181bb1692 0x169c3b483cf09de 0x122e33b859d0ee2))) (q (q (w 0x1d0c2db8b890099 0x12ac5f789ab0792 0x2d243b5808709c2 0x1af22bbc3630376) (w 0x1344e185b70a46 0x123c48287630ec2 0x2d1c34c80d50aee 0xd8c5a4848b010e)) (q (w 0x169c3b887690376 0x17e42f9859d1142 0x38fa245c6e317de 0x90c69580f10586) (w 0x1d8402681b5166e 0x2fbc24789050ec6 0x148e043876709e6 0x38434c8d6b1475)))))) (q (q (q (q (q (w 0x1e322bbc76309e6 0x18d23c6c76317de 0x1343b581bb1856 0x1e342a1853f1052) (w 0xfa41f3876d0aee 0x21c5f783c70796 0x1322bbc6e30a46 0x1da441485490c62)) (q (w 0x1af40668e548f1b 0x10dc06a81070d32 0xffc571843508d6 0x27fc1c187611a2e) (w 0x5045284a3b8ede 0x125421e811108e2 0x2b8c2358465086a 0xb2c3b8414187fe))) (q (q (w 0x1d84571843f092b 0xf9c3b18a0f0d32 0x1d9c40183551476 0xcc043876f0ebe) (w 0x35ec1ab83610052 0x15dc1b180350f1a 0x148c04384f317de 0x30821b0c6e30916)) (q (w 0x26ac2798bef0f1a 0x21c3b183e711fa 0x6d40d745778a46 0x1d8c1f388fd0aee) (w 0x39da0d7c523010e 0x1d0c2798bef0ba6 0xfa43b685231356 0x15dc4da876a8aef)))) (q (q (q (w 0x1dca2bbc6e30a46 0x1d0c3b08113135a 0x15dc4ff83831356 0x1b8c24581af0a46) (w 0x44c23541af86c2 0x148e21f8bc686c3 0x1a622bbc48f1209 0x1256220843f092a)) (q (w 0xf943b18859093a 0x1daa2e9c3cb09e6 0x1323c6c81b183a 0x1b8c5f7878d090e) (w 0x200e16180f08f1b 0x1d9c53c8699058e 0x19dc5f787610226 0x2cdc04682430e86))) (q (q (w 0x1db240dc6e3036a 0x37942798bef1c7a 0xe0c2e989fe941f 0x2fbc026857708d6) (w 0x1dbc1ff87430226 0x180c28c83c88ba7 0x174a28cc1bb06c6 0x1342bb8a0f136a)) (q (w 0x206c6f2876117de 0x17fa2e9c6e30f1a 0x1e365f784f31ca2 0x23c16084ab0249) (w 0x1b8c015802d0f1a 0x15dc4d5876f07fe 0xb62e98bef009a 0x1da2047c5770a31))))) (q (q (q (q (w 0x345c016808f19ca 0x2fbc02685771356 0x6bc2e986e309e6 0x395a016c7610916) (w 0x1b8c016808f811a 0xb624581af0ba6 0x151c2bb89ab1af5 0x174c2798bef009a)) (q (w 0xb43b5848b035e 0x12e41428af0824b 0x146649484f317de 0x2b44152834f07a5) (w 0x158420484170836 0x17646018b43114a 0x9bc28c89ab0f1b 0x2cdc0f5808d0ece))) (q (q (w 0x1e3228cc583036a 0x7ac04689ab0512 0x1fd23c6c1b5166e 0x14643c684b9050a) (w 0x253228cc7670b06 0x1dac3b784b9050a 0x23472c878c8feb 0x14643fa478d836a)) (q (w 0x24a43c6876f07fe 0xb409287670ec2 0x1b8c24581af0ba6 0x75c13d82d4805b) (w 0x49601b82c10072 0x1f943d984bf178d 0x9ee20a810083af 0x122e4d585ed0e31)))) (q (q (q (w 0x346228cc9ab0bd9 0x14d41c845d384b2 0x14d600289ff0ac6 0x32a22f6cbef1b0d) (w 0x1e36002834906f2 0x12ec3cd8a7d0f89 0x28b23e2cd170982 0x128a3fac4f317de)) (q (w 0x121624288650e06 0x172e34185cb0d09 0x14a417983831285 0x2a8c62a47038bb6) (w 0x206c68b8c5c9037 0x2fbc02689ab17de 0xb0228cc5190916 0x23c40f80331d26))) (q (q (w 0x1428c808d036a 0x1a242e5867c8a33 0x174c4f3804d0ff6 0x345c25c82850e32) (w 0xb044ba826f182e 0x1c01684f317de 0x2741648859000a 0x19fa2e5c519091e)) (q (w 0x174e33e866b1456 0x184612684f30c21 0x2bc27985d3009a 0x24a66ec87189037) (w 0x6d40dd821f1036 0x1c0168bef0b96 0x123c42c8601000a 0x291438c45cb8a32))))))) (q (q (q (q (q (w 0x2e0c49585ed0cd2 0xbbc6d682110ac6 0x2d040268bfd0616 0xaec16280090ac2) (w 0x2fbc2e5802b0062 0x1804002800b09e6 0x123c04e82c90856 0x10ac62e45cb8a32)) (q (w 0x9b240dc7d10bdb 0x6d459b824303d6 0x24a440d4943811a 0x24a630080070cd2) (w 0x106c5fe830b0275 0x25d45a084090b0e 0x311c60182890432 0xf3c14285b90972))) (q (q (w 0x2bc0bb89290376 0x2fbc16485cb1286 0x14642478005000e 0x258c45582d48b0f) (w 0x180400283631b4a 0x174a2e5c48f015e 0x172c41c88ab8ff6 0x13cc5f7804d015e)) (q (w 0x21640028007005a 0x161e2c38519091e 0x91c196c4f30659 0x2340da82431253) (w 0x1c0168bef0b0e 0x14642478859000a 0xb040ec8c168b0f 0x3445654943898a)))) (q (q (q (w 0x14741e183cb1286 0xf3c42c84f303e6 0x23c0578b9f050a 0xd8c5a48519091e) (w 0xfe24a6c5870376 0xde45da85270aaa 0xde624786010762 0x158c13282131d3d)) (q (w 0x15563008bef09d6 0x1f8a51dcdc10cf9 0x17fc2a186ab12ae 0x13427985551476) (w 0x2bc5cf8d1717de 0x258c4a145559a0e 0xf0c28785549477 0x344015894d06f2))) (q (q (w 0x21645cf8daf1476 0xf3c247808f015e 0x6ec1b18b490a32 0x2aa21bcc2850b0e) (w 0x13cc1e7837909ce 0x21640028007005a 0x123c2c3808f17de 0x1c6445543798a32)) (q (w 0xc2c5fe4555809a 0x15544b9897500fe 0x13cc162800903e6 0x3062455c2c9000a) (w 0x17ec162811b184e 0xc41648007000a 0x25342798554929b 0x155604e80af1156))))) (q (q (q (q (w 0x20e402683250ba5 0x13cc16a881901a2 0x174e05785550512 0x300c2af89510785) (w 0x2d3415485110a3a 0x258c66489090ba6 0x180425a828907fa 0x23c1bc8555015e)) (q (w 0x146424788590b0e 0x2fbc0028007005a 0x1f544ab86a68ba7 0x13cc68b8ce50f3e) (w 0x30d2455c839173e 0x13d446f83e10a1e 0x7644848cc909f2 0x12d414485d312c6))) (q (q (w 0x2bc1bc85551156 0x21642c3808f009a 0x2fbc28c8601091e 0x23e0028007005a) (w 0x2d341f0851d1869 0x76416a84f909ea 0x4ac13342d58cd2 0x30242ae811b024e)) (q (w 0xf0c28e850f00fe 0xff40438007000a 0xfa424e8b96824f 0x19a416a81270796) (w 0x258c6648d6b173e 0xa242ec848f015e 0x1c01684f31356 0x1340478087000a)))) (q (q (q (w 0x2f140eb412797de 0xf2c1f483e71ad6 0x23c0028007005a 0x1aba095cbef009a) (w 0x1aba0ebc7a712ae 0x13cc516426782ae 0x345c41c87f485ab 0x123c4cd4379824e)) (q (w 0xf860a58d6b03be 0x2fac0b681070d1d 0x12c449d83831b6a 0x1a7c0478087091e) (w 0xe64237822487fb 0x2b8c24e849906b2 0xf841fe8b9f0d42 0x1a9c34d86a50d5a))) (q (q (w 0x244279869f0d46 0x153468b808f010e 0x31d467287d48123 0x33943cf422597de) (w 0x2fbc11283599a2e 0x24468b883909e6 0x145c131889a844b 0x2c1c05085db1122)) (w 0xa41cf816d0722 0xf1c481895b1b6a 0x1424784b11276 0x50c08f010e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312467073967462432332836933853198),(1,8486502173637977514081),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,1085468127255675049),(15,563015380470546464),(17,12027808616895656640584),(18,136904701649097),(22,100615112966208),(23,8560262142083443318919),(30,131948912320545),(34,74962366992179406532853894),(38,11677450286),(39,66497856892333821558685842),(50,9187482954240879911051),(54,39881586462530488251073778030933573770),(56,515044717463179285298995609736),(63,1094477526070542490),(64,1080966727188471920),(71,102816619298951),(72,41210976809213095609129556191432728600),(73,131956428636193),(78,136904567423159),(80,41210956499567602794645027866629308551),(83,65591900352349801517555852),(85,136128400686889749762659555718424179056646),(87,123160269013145),(89,8117414157133615882380),(91,126451823632416),(97,9224471048769685110966),(103,534854175943384603354314457224),(114,12215058583),(115,1026919683100868776),(120,1026919682966642856),(123,131948845293658),(124,127006680727726),(125,10469720097),(127,4766930814040091064588401508540555),(130,10469466139),(133,49482385825851),(135,616563056637872149712663191697),(138,68916999808162835058630795),(142,66497783078335928956305556),(143,1026944424327389378),(145,15369764897),(146,5030527862485205598722681233064071),(147,74962366969657562588627079),(149,74961112397403566734770311),(154,8892357563211104788655),(160,1360506089497235615144838150627194450240585762),(176,4722659249284238778385),(177,563003285641371677),(185,1062978719843836079),(188,122058878337168),(189,262473513392659557448776220682),(190,549504033443430435),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,75566276283479634769928346),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,107214464712872),(208,8892389092256384262289),(211,1765467133854670854),(212,579424854020289055635369484460),(213,96768768680071),(215,824239005889544256),(217,136904701403248),(222,8523413684433464967302),(223,1035927981531660455),(224,10470162465),(225,1035927981128999046),(226,30238314774542),(235,1116976278525599832),(237,9187505493130475708561),(239,132506252411040),(240,8855274860649296289824),(241,616563056637872157412197679264),(243,1126033512673271955),(244,63227824750614),(248,71032878431577794734571655),(250,126456051982451),(255,837765199746654346),(256,1053937981860438154),(257,1053944578930204810),(258,1053944579064422538),(260,1080990366889271354),(268,1094477526070567053),(270,999899734335512715),(271,8634098644228005576842),(273,1523835),(274,337600322021073679229989324320216913485871),(275,4612235521361185693788),(277,38690238350585756773736480),(279,9224218816401206624403),(280,495422350444281870),(281,16241320050),(292,8412728714192221315217),(293,4464621008333423632416),(296,62125561430033),(307,1116976278525190177),(308,131953275027600),(309,522480784800964663),(313,119304729878550),(315,810742502201761825),(316,74962034905765480810938520),(317,64383085141138172070232200),(322,127008761110663),(327,837769598330101906),(328,601709891712718831633801912454),(329,1089973376486105234),(330,4612095881731566329888),(331,1080990369439408224),(332,72846488431799445993537568),(333,1427417854162581457445396562946634865632149570),(335,1094497319091937461),(342,8929260029966650556478),(348,549505682576826430),(362,8855473078960579854398),(364,2393609092689340831520927024373787),(365,1035883995898552411),(366,131957099815024),(367,73144513385005465263751194),(372,524351),(384,4612231017210325721117),(385,14899765390),(386,122059549622414),(391,4612235493320014774298),(392,621516630368206037592755945606),(394,5050916748228279694518374927654944),(395,576496490458308633),(398,4353949547791886106646),(399,292768064666468384),(400,644071375254183978),(402,25840670916625),(406,35738289045536),(416,1058467972182581387),(424,74962293200719308377424070),(428,73148498165484600993234991),(429,1085468127255666827),(430,194621209362531),(432,549489187821797435),(434,69520909383212929630978182),(438,545000432608100374),(439,132506990485703),(442,62871485144761566481203340),(443,136905439715529),(444,74962256289193120331317383),(445,1121521663084945561),(446,73450914551760238665105602),(447,133056007512178),(448,1089993167829090318),(451,58829979664395),(452,1085496716772614289),(456,128656552321162),(457,53331817324569),(458,38690127670121315522838554),(459,136905372598441),(461,999913479774527633),(477,119309226336310),(487,127558852468871),(489,4543804506497413293108400376414352),(491,132506654679185),(495,1058470170803527855),(497,481920898216353809),(501,8929061863882639147040),(502,68917073752787108832157841),(503,8892357580805304238225),(504,70376932425838),(506,10469777441),(512,8412728726838417309849),(513,7718092819),(515,16242082003),(516,14228807826),(517,16242073746),(519,2028471242300489109506482273075206),(520,9224493566767822184658),(521,554660008236503444125805297800),(527,1126033512673779925),(533,1917051),(534,563015380470333469),(550,72846193360510994301034649),(555,9187505488733100589209),(556,75264524660127115457077442),(559,72846082666528056580219033),(561,136904701657289),(570,1058448728716075162),(574,123315045737123898500644930),(576,4612231017210728382493),(578,75264044999740252650471581),(579,8633913996643820191879),(580,15034196124),(581,999901933895475319),(586,100611824230464),(587,563016480385097808),(599,576523981403512894),(600,132506252296327),(603,16242229475),(604,16242262243),(606,8523413676186657964167),(607,1117024664016519257),(614,5071204076346075096270152889983014),(615,8264825955393265467414),(626,128658296397888),(633,129),(635,9187577558973267247304),(636,1117020816129196200),(637,1117024664621220008),(639,2596457951153568316700270065582106),(640,2596457949944827000563421409927250),(641,3691249678),(643,1053909390396850243),(644,9224214310602019102867),(645,616567590700045578468744102033),(646,7489927593560938135594),(656,9224430507025579278504),(657,66526963695648),(658,131953878499355),(665,544971292194111505),(666,72846414707921382144319623),(667,16107135088),(668,131957302050988),(669,130307833176236),(670,131957301805228),(677,1126003273486229651),(679,309521584070648515997811310680),(681,302093037066712476841127952416),(684,75566756115028022696403121),(688,8412557569709665730702),(695,8855279414832968810608),(696,131948845260890),(699,14965801007),(708,554662425350182837343914950792),(709,123709084401680),(714,134706416484532),(715,9224489063168194543794),(717,1008908577555087385),(731,8633913992245169733770),(738,4722929497701433720879),(741,614088990169396239744021938311),(743,133053390217280),(744,136355146915950),(752,133046813065238),(754,4612235521360111829052),(756,8264983604474263158880),(757,8412526041763293757582),(758,128650780196926),(759,5050916748227246654317405447618592),(760,914297802283778139),(765,1094477526070411414),(770,8929278076251399929969),(771,7564079388915934544008),(773,819738702984708166),(775,8486344547653704138899),(776,35737282281489),(777,508960090113048608),(778,508942496182009888),(779,8228090127869903642649),(780,100067437764751),(781,14351864145614343323654),(782,14499438098204019736582),(783,122059750948879),(784,14942159963120948363279),(785,15089733908562725388294),(786,72846193346994698397991106),(787,810742502202146832),(788,1116994970424639603),(789,1117015865373171770),(790,3187015),(791,1040453573673099399),(792,1085463728604979342),(793,14160961561),(794,8929061901822569136274),(795,1116958684795871261),(796,78619242397722),(797,63228093358154),(798,1035908187906162790),(799,9187505493132019597506),(800,1085496168627806416),(801,1116978476005138460),(802,1067475171437813958),(803,15052993570294320398402),(804,409861654910779406),(805,1116978477548363808),(806,252561531298705554139634548742),(807,1126034609567867050),(808,1089951383434608754),(809,122059750727819),(810,70373106647072),(811,837755296758890518),(812,810742502202245148),(813,1080944184179867760),(814,702641815480746012),(816,1116972981198831736),(817,68917073626661577972457617),(818,1053922586415644778),(819,125903880405126),(820,15705358563),(823,9150670550679036493991),(824,616567288468577162365918314690),(840,684627416971264024),(841,1121528813870399686),(857,1067475719784079514),(858,68723839295536),(874,73449143448125039587704966),(875,4612217506412920422462),(877,819735405792378934),(879,837749804301860922),(881,80273610948672),(883,544971292731129894),(885,80273610948698),(887,1008886590141939808),(888,436899195996561422),(889,6862625694617493258272),(890,8191291227412979114123),(891,8965964399369407094918),(893,563003285842886688),(894,6899906537418346700947),(895,9224214310601817776275),(897,581900129709754994062745559131),(899,98967590600828),(901,34086538321934),(904,309521886523473348041890078779),(906,15436529783),(907,63228026224662),(908,16242229367),(909,614091710584585833374241325254),(910,66497856869826268782346380),(911,73449401725068867697614982),(913,116009685147786),(914,6510092336),(966,1053970419399377031),(994,16241311845),(1000,131957100691567),(1015,131951059410991),(1016,1035906536960811024),(1017,15369453691),(1019,131956831797359),(1020,67705158993108058100850720),(1021,576496489585704977),(1022,9150621011627119288416),(1023,409861654910861334),(1024,9150422796067836272662),(1025,8412539553661620387993),(1026,1044962122311000233),(1027,126458401448087),(1028,130304208887976),(1029,1008908577555570715),(1030,1094503917638443206),(1031,102266795638811),(1032,12215238702),(1033,126456320278555),(1034,66498779238544706291048588),(1035,35736275566606),(1036,100617260703894),(1037,1080992568865374270),(1038,64876689539127),(1039,1053964371884097674),(1040,576527280542384183),(1041,128657893843040),(1042,1026937277300359313),(1043,1058448728514674830),(1044,131956831281216),(1045,9187564045425673109709),(1046,436899195996561463),(1047,100617260548135),(1048,1013431976714305681),(1049,1491007),(1050,15704998011),(1051,9150287688078612422688),(1052,16644882551),(1053,1094478076094898315),(1054,1126034063570518228),(1055,8486322025807343861928),(1056,16644489335),(1057,136354878374007),(1058,481917598943272974),(1059,1080962878159519856),(1060,8965991420966902775942),(1061,1013431975237787790),(1062,50031738937376),(1063,74962293200719307437859016),(1064,1058449279075868826),(1065,53330005139470),(1066,73753441132048326315131060),(1067,8486398574354611904646),(1068,15033565217),(1069,132506990739681),(1070,1044962122311065775),(1071,9187564043226314105007),(1072,68308736531263476317208622),(1073,436884902009765920),(1074,75264044999739702894657693),(1075,4722659249834732945440),(1076,292172589798517293947684085782),(1077,53332488683552),(1078,128649974784093),(1079,596758131740044746872449204366),(1080,707150362641645626),(1081,80273610948732),(1082,5030609577711838081359729759944854),(1083,16644014199),(1084,12214788160),(1085,12214829175),(1086,1040432131183337622),(1087,1117015865104736310),(1088,136354475204704),(1089,563016481593065532),(1090,14315123807345938333762),(1091,136351925067834),(1092,1013429225385042039),(1093,8892344075500490194977),(1094,8228090126223656927371),(1095,83572547911713),(1096,1085496717980688557),(1097,137455262802098),(1098,1004406083547447435),(1099,1058448729051619497),(1100,576523981403177007),(1102,136905372278929),(1103,136355683164224),(1104,16241320000),(1105,1094504467595583658),(1106,2048225),(1107,9224466540772346970290),(1108,1085495065290580110),(1110,4612235520809952845850),(1111,1058448728514699406),(1112,1085494517078286505),(1113,126457260597382),(1114,131956831969391),(1115,1040455772025577647),(1116,1121528813467541680),(1117,1044962120432017583),(1118,1040432130981970062),(1119,616563056637872153013479776401),(1120,126451555549267),(1121,102265050898493),(1122,100063276367942),(1123,8634076117432097915015),(1124,1121528813870391469),(1125,15503745190),(1126,50031940050969),(1127,8634112177563386011744),(1128,123155772080155),(1129,619045284241105712912612556968),(1130,842269899086766219),(1131,102816149790859),(1132,495422350444249102),(1133,1058470171004756141),(1134,123155503382561),(1136,37887561971741591115318282632255701136),(1137,9224218816401341063338),(1138,132505715417264),(1139,131957100232815),(1140,8929233033657116532769),(1141,4362289177),(1142,1053965465556877359),(1143,1053965469784858720),(1144,15033663581),(1145,1126029113016426669),(1146,68917073752772812697968785),(1147,1080987070167130256),(1148,14899871939),(1149,531458844581478425),(1150,1040453573673074823),(1151,1103507265045233832),(1152,517946946456313882),(1154,123160268111919),(1155,1085496164869308585),(1157,1035927975893524519),(1158,1126003273486385203),(1159,130307833036972),(1160,137451504312474),(1161,1121528813870252205),(1162,1121529363693240532),(1163,1035949973643051142),(1164,4612194984015327404091),(1165,999913476620140679),(1166,8117409665079062012051),(1167,433330398336668531378723717152),(1168,1058442131310518414),(1169,73449401725068868234485894),(1170,85768417288256),(1171,73450656103665879947215002),(1172,97311141642272),(1173,1085492868750647490),(1174,1121523313090592937),(1175,1126029114626760843),(1176,1085496717711909003),(1177,1058448728581857422),(1178,69520134529876093897367686),(1179,103915594293390),(1180,96218677321870),(1182,1085497268072161425),(1183,8597218666330316988586),(1184,132506252443864),(1185,8597025012095827361942),(1186,4612208489316584267835),(1187,1080959577744744497),(1188,576527280676601881),(1189,128649974472752),(1191,132506655146185),(1193,702630265642000443),(1194,1116992771199336474),(1195,63228026224665),(1196,1080963428250878096),(1198,132506990682288),(1199,68725584314397),(1200,37783433413511580656353362),(1201,16644415640),(1202,837728358858350635),(1203,1058470169796796589),(1204,75566719221522278862897286),(1205,819705164255944736),(1206,75567051289957547115929773),(1207,132506252296390),(1208,100066027634720),(1209,8966176069101918019757),(1210,1094477526070509718),(1211,1053925883809448025),(1212,4543695556892443121413238981492870),(1213,1085496168627437740),(1214,4722929492202801815581),(1215,1116992773347287094),(1216,999907979330437259),(1217,4612235510914348630090),(1218,75264524660125465786818754),(1219,1085490669525139472),(1220,136905573990569),(1221,1085489020795371696),(1222,131953878589552),(1223,85216312164374),(1224,34087008157721),(1225,1094498968359362743),(1226,562985691509047322),(1227,563016481593212990),(1228,4612217503663067455550),(1230,544971293200973856),(1231,549504033309073455),(1232,563012083009732682),(1233,1121528813870252208),(1234,50031738748950),(1235,1004398384549871750),(1236,1121528814071316649),(1237,16309272763),(1238,563003285842771994),(1239,122059750596747),(1240,4722915988552020713534),(1241,1099011914909311159),(1242,16309379294),(1243,9224489063168194805970),(1244,128656552321165),(1245,1053928081825947675),(1246,1126002723126591515),(1247,545000430795939865),(1248,83021047464006),(1249,436899195794989078),(1250,15704481907),(1251,6862891406993763074070),(1252,1013431976244936864),(1253,64877092192311),(1254,114907086069792),(1255,563003284097818649),(1256,50583642456123),(1257,4722929497701635047483),(1258,1035949974046195912),(1259,1013431975908450393),(1260,34088551710746),(1261,3691249690),(1262,8966176068551893532811),(1263,64874877435926),(1264,1085494518957400233),(1265,4929105910946485434657897886916746),(1266,7919296562),(1267,96768768655495),(1268,4612231007314720849945),(1269,1094503917571096749),(1270,8966198612941531087050),(1271,995362595576438813),(1272,4722929497701635285054),(1273,576523981604741182),(1274,576523981604872254),(1275,1121529913046163637),(1276,576527829895536702),(1277,4462635249165255837419295248351370),(1278,4612235507614068727858),(1279,122059750981767),(1280,1040428282691272873),(1281,999910178085257351),(1282,914299450007707730),(1283,8486502187386436911298),(1284,7718002743),(1285,1126032413766205645),(1286,71032878431577794735046850),(1287,1080966173069672495),(1288,999910181239644299),(1289,4722803382617142419488),(1290,1085496168627699915),(1291,1085463728873414798),(1292,127008761045127),(1293,136904701657257),(1294,127008761110697),(1295,1121523315976364201),(1296,9224493566767821938869),(1297,288264464971776014),(1298,35188331773966),(1299,16309379297),(1300,1121530463808970968),(1301,4722897960958096293913),(1302,72544035462848368971006014),(1303,436899747295928352),(1304,4722929486155488034848),(1305,5906153527),(1306,576527829895200823),(1307,63228093358106),(1308,8855139778499266871328),(1310,9261387053816064991401),(1311,562985691509030944),(1312,1130473883133919294),(1313,50031470313501),(1314,1126033512673747122),(1315,53332421304349),(1316,1053964372555694278),(1317,50031738748942),(1318,576527830633791550),(1319,1085496168627699916),(1321,9187573055923462799573),(1322,1126003273486385299),(1323,35738288865305),(1324,96218407903247),(1325,517964540790063178),(1326,8120844313),(1327,15369420952),(1328,123709823844512),(1329,10201284631),(1330,4612231017210325770269),(1331,8412728729037172129949),(1332,102262836715584),(1333,544755278406032920444406988938),(1334,7158129430352400441490),(1335,68727597850649),(1336,616564265231199967617458257975),(1337,9261355523118900535462),(1338,837768498281513018),(1339,576525631207882811),(1340,34086605496337),(1341,32947139632030936394186758),(1343,564568668182813988854263464093),(1344,10402324512),(1345,75566756115026372086595757),(1346,436899197540114461),(1347,1085494518957547718),(1348,9039909001651069100186),(1349,74962366992199753001500882),(1350,123157785567328),(1351,1058448728514699409),(1352,842258351462817825),(1353,1818747),(1354,576523981604839483),(1355,127008761258150),(1356,7674566190327676338225),(1357,75566792792319196128297106),(1358,1022419930287661190),(1359,1058449279075721355),(1360,596756016009306079611418329248),(1361,15772401851),(1362,8855495625551522644155),(1363,1085496168560730313),(1365,12483518599),(1366,1126002723327918234),(1367,75264524556531677361733805),(1368,409861653098897422),(1369,851282596369686674),(1370,136905372786883),(1371,1121520013012050065),(1372,1121528812863561843),(1373,126456320417824),(1374,549472143847800861),(1375,819740898450972726),(1376,75566792796825545340256426),(1377,4543804506496269513908288044007562),(1378,1058467972183072966),(1379,842273746773524627),(1380,8228090130622240235674),(1381,73148276804539223132864534),(1382,1094477525197996179),(1383,12214550551),(1385,1085496168560664777),(1386,7919394838),(1387,563003285842427929),(1388,1121529911972421813),(1389,53199119357155448965939336),(1390,9224214307853508649130),(1391,75264524655621865488351426),(1392,684617518614708256),(1393,63228026224710),(1394,1035949974650224842),(1395,75566534713553545852207242),(1396,999910181239398539),(1397,72846451542859436610936974),(1398,571996606812454844205216710678),(1399,1067467474655035534),(1401,1085463729074946190),(1402,123155772473377),(1403,14564352146),(1404,873796744135131270),(1405,1126033510593151158),(1406,75566792792319196463841419),(1407,563012080190840849),(1408,6161743979463571816470),(1409,68915671624575129729958038),(1410,8560329705972249903150),(1412,72543814318143399229784206),(1413,8855495625550381531290),(1414,1053944579064422543),(1415,127008760782983),(1416,1085496167956553870),(1417,1121528813870399654),(1418,564568668182836511250043895965),(1419,128657693171850),(1420,128108541304966),(1421,71032878224385271357874344),(1422,79169132437529),(1423,8633913992245639692430),(1424,563014832191553595),(1425,1089970077414260850),(1426,4722875425365692899360),(1427,5906251831),(1428,73146875099735434166681735),(1429,1008908581581864982),(1430,12214788186),(1431,98967590600794),(1432,8412526042313250930856),(1433,4612235520810356006938),(1434,56826413423925238221193362),(1435,96218677297287),(1436,619028659481759488578413715599),(1437,75565021909394468820607149),(1438,98967590600768),(1439,6899893027719043416128),(1440,1004405533187612826),(1442,788210208736329792),(1443,1040432129505370247),(1444,1094503917571063974),(1445,1094503917638443174),(1446,137451504312490),(1447,11745444009),(1448,136905372827817),(1449,14832787602),(1450,6862977020473640075402),(1451,9224214306203972616334),(1452,9224466536920633409704),(1453,1094498969231794357),(1454,78619242397718),(1455,9187577554024525258919),(1456,136354475212833),(1457,4612194978517701885969),(1458,995390085313699978),(1459,125904550895649),(1460,1116994970222592022),(1461,8892357563211104788625),(1462,129205167055017),(1463,508942495712141344),(1464,72846340763301508094984358),(1465,127005405601927),(1466,1040455770549117063),(1467,9261310487122358526118),(1468,96768768532615),(1469,1062978720112394410),(1470,9224457533572756398253),(1471,1067480117562171565),(1472,128655344132265),(1474,72845455256526777952116878),(1475,596756016009306079611686912194),(1477,4501537041969656324146),(1478,9187564032778806075537),(1479,16108036313),(1480,1121523315976298665),(1481,1035927978108117031),(1482,9224493566768426270901),(1484,123708615549073),(1485,1117024664621293736),(1486,123155503849561),(1487,136354475475033),(1488,1053965468308422745),(1489,1089994265327452249),(1490,96768768655499),(1491,9187577560622870315190),(1492,128104850071694),(1493,1053964372085424266),(1494,1053944579600900150),(1495,67708073988547106707349537),(1496,619028659481759488027248484486),(1497,111611974221965),(1499,123159866613912),(1500,136905372827849),(1501,107212048482320),(1502,563014832191529022),(1503,4612235521359776063548),(1504,4058576456583313965070),(1505,576496490122706969),(1506,62126769430560),(1507,544988887132012576),(1508,1094506666081501295),(1509,4612235524110300332094),(1510,4722915985253485469751),(1511,128106460790951),(1512,8744810635517526139046),(1513,601694174053664785228046057536),(1514,63227824750656),(1515,9261323982526869790862),(1516,16175112368),(1517,1040455772763635855),(1518,75264524655623515695136942),(1519,581900129672843494267743715462),(1520,67103057473724805773148186),(1521,1094498969097773234),(1522,138004951490731),(1523,9150666051479267508390),(1524,1085494515534741673),(1525,549502382565310490),(1526,9224453029973129003178),(1527,63),(1528,1116991675178483832),(1529,1058472371168862347),(1530,9187564045425672847533),(1531,8264573726324194410528),(1532,9003105609138784846002),(1533,1126029114626924683),(1535,1058442681200779430),(1536,8634013085732770529418),(1537,1099011913835569335),(1538,8892389116999019921579),(1539,5755947167478972940348),(1540,1094478076094898346),(1541,1117026313418793143),(1542,68727195000861),(1543,8264965602721278402656),(1544,8892109854235006476430),(1545,124806650757288),(1546,74962256293718160435437736),(1547,8412557571359201657000),(1548,1026919682631073959),(1549,16241868923),(1551,8670843516337842946223),(1553,4612194984015260254237),(1554,4612194984015663161404),(1556,6899906541816393212058),(1557,8670811983992216232071),(1558,10201784459),(1559,7158142941151282643090),(1560,126452159619183),(1561,544998782937538582),(1563,914297802283769882),(1564,131956831387759),(1565,824254950485975175),(1566,111608148492379),(1567,126458736631947),(1568,9224453029973129044138),(1569,576527279267217440),(1570,9224394456786271568042),(1571,136904432869548),(1572,810742502202212376),(1573,1053941280395296874),(1574,9224218816400804126867),(1575,1026919682631098536),(1576,563016480385097760),(1577,549472143847800858),(1578,128658296397871),(1579,842269349196734606),(1580,1080980472493310064),(1581,136349911810081),(1582,67078129041470),(1583,9150593950447271821334),(1584,63225878470678),(1585,1008905284121591904),(1586,544755279439118145865691332752),(1587,75566276283484032883556508),(1588,102264782405655),(1589,12215058455),(1590,123155504037921),(1591,619028659481759492425294889094),(1592,126456051843095),(1593,1035926881885814886),(1595,132506721845393),(1596,63225878470681),(1597,450598),(1598,1085497268139065489),(1599,1080899648723836976),(1600,8412728714190879137937),(1601,10201341985),(1602,1121528812326477993),(1603,554661217604986372478236524689),(1604,15033663521),(1605,292759816449998865),(1606,73450877464594764998754476),(1607,576527830432464955),(1608,16711983320),(1609,544971292731113504),(1610,4612194984015730008111),(1611,1035911484024561697),(1612,137455598461123),(1613,35737282199569),(1614,914281307998478362),(1615,279249017567920145),(1616,53330676473882),(1617,78621188775968),(1618,75566350250608711869808815),(1619,74962256293718159898493070),(1621,1058442681200550027),(1622,96768768688267),(1623,8633913992245169700999),(1624,100617126535303),(1625,797205857883873312),(1626,9187573052624927580329),(1627,576496490458341408),(1628,68723839295520),(1629,8117414155484147122209),(1630,75264524655624065786445995),(1631,576529479699906619),(1632,123709554950289),(1633,72846414644858892733243558),(1634,564568668182813981154997411985),(1635,562985691710447648),(1636,1126033512673460370),(1637,85771571175457),(1638,3549773293393632533466952254095386),(1639,56826413324833400894414988),(1640,9039467613148895076444),(1641,8412728726838752854169),(1642,9150404786069051392062),(1643,8523413698176957669542),(1644,3578961118364319481888),(1645,508942496181911584),(1646,68917073752787110309036226),(1647,576496490458251311),(1648,564568668109027014758045581457),(1649,616566985757479887895810031776),(1651,83571206004825),(1652,4612194960923368480800),(1653,435807790716356108556700885127),(1654,50031738748953),(1655,75264044999724857205956753),(1656,950361788171845811),(1657,132506722246832),(1658,53330676531260),(1659,9224435015573008933037),(1660,1126029113016328365),(1661,128649974784033),(1662,16242262139),(1663,563016478237351968),(1664,516143),(1665,128657893703713),(1666,6715051742027816812576),(1667,16644980855),(1668,9187491946594915459105),(1669,1035911484024823897),(1670,136347495702621),(1671,34088149114895),(1672,131948845154351),(1673,6973711533059362496566),(1674,16643973210),(1675,1982587),(1677,8228094636420488208523),(1678,1121520012742893601),(1679,619026542606899267359222423584),(1680,1121523314097250473),(1681,1089971173032460314),(1682,14563295287),(1683,136349911801884),(1684,100063879888922),(1685,824254950418817166),(1686,100617059377294),(1687,1062978719642509451),(1688,450610),(1689,126459206049903),(1690,1080992565912526906),(1691,1121528813870096557),(1692,1089941486487584830),(1693,96218610016391),(1694,136345952141401),(1695,1121495274805731392),(1696,136355548946544),(1697,8855256872091524530205),(1698,35188331773974),(1699,9224218816400468443279),(1700,8412557571358731739286),(1701,8634112134683976319087),(1702,137454323122290),(1703,12483526683),(1704,1090003058735906838),(1705,12483264539),(1706,1121528814205477009),(1707,79171347521552),(1708,1080949679992610877),(1709,8670816494188107382830),(1710,131951865233435),(1711,133055806062625),(1712,6510297121),(1713,6862972500924113879062),(1714,15033122849),(1715,837748698682490902),(1716,136355684073591),(1717,15033630753),(1718,1116978477683032097),(1719,1008908583326973984),(1720,32439284269085),(1721,35188331962400),(1722,1089933785946128398),(1723,4169446081556575019022),(1724,4722929499350030311456),(1725,8929278044364891603006),(1726,1080990362393010288),(1727,13087506465),(1728,15571148995),(1729,102265050628118),(1730,4501487472134567878682),(1732,9187564045425672822929),(1733,9664684048),(1734,16617195854582279560451134473835200518),(1735,1085496168560328873),(1736,100065222246433),(1737,56523075042764573104979992),(1738,1040455770481967273),(1739,1040455771018895529),(1740,136354878759031),(1741,1080947480969617497),(1742,9664413729),(1743,837753100084912186),(1744,83569394008153),(1745,1099011915513651410),(1746,127006882062505),(1747,4722915986902551584815),(1748,136349106495504),(1749,1116991675178483831),(1752,1008908577555087382),(1753,137455330025667),(1754,74961702850853658038632600),(1755,564568668182777957857818312857),(1756,7158178974346951868550),(1757,1117024664419237999),(1758,1089999768120082543),(1759,128658296504431),(1761,1008906382290452540),(1762,9150666052579115155622),(1763,123153624801369),(1764,1116994970155483158),(1765,10470228001),(1766,1053968769125048378),(1767,1053968767111782428),(1768,128658296397914),(1769,6715317454404086661134),(1770,85772108046369),(1771,584378731421104036602837344431),(1773,4612235520810356006971),(1774,837749804301860987),(1775,13086498841),(1776,9187573055923462799541),(1777,1053965465556934752),(1778,12483256384),(1779,806211407468380186),(1780,73450729886136376067539078),(1781,126456051982426),(1782,136354877857856),(1783,7158178969948368552070),(1784,8855473063568490938479),(1785,1080949679992610849),(1786,8929305124244288307250),(1787,126450683093025),(1788,657601420891791393),(1789,102262836568097),(1790,576496490391011357),(1791,1035951071812313184),(1792,10469998625),(1793,75566755930359545776693421),(1794,1080963974448930848),(1795,999920077515128865),(1796,9187564044875917402320),(1797,58639802126322834567553158),(1798,8892168412026620747834),(1799,1121528813870227632),(1800,123157785034785),(1801,581890458266250522592830537760),(1802,8264983604474263158817),(1803,8670996634326321684648),(1804,1094503917570711699),(1805,1008906376451637281),(1806,1008906378531831834),(1807,72846082666532452075839521),(1808,136355683680375),(1809,564568062428483457799081492630),(1810,564568062428483459448483168406),(1811,133049564938337),(1812,8265132239754171080737),(1813,9187523502580377649304),(1814,569520126145240954462455267481),(1815,116006396297286),(1816,116006396297238),(1817,9187564044874977771723),(1818,621516630368210548339745816770),(1819,1089933786349019165),(1820,78619443724310),(1821,1089933788496765019),(1822,4722915986902954262575),(1824,8928800659505587011646),(1825,133048558166049),(1826,66498631664601462463430801),(1827,596755109204238379600865263776),(1828,133048557854747),(1829,8928800657306496253999),(1830,8929048384976507314290),(1831,8928787144307517358112),(1833,564568668108990981562980106393),(1837,133046813065241),(1838,1094498969231777973),(1839,100616857919578),(1840,8188248174),(1841,824253301084332096),(1842,842269349196734603),(1843,132506990280849),(1844,1094478076094898330),(1845,62870636662092568835793031),(1846,601709890642776143012215996550),(1847,131951059927073),(1848,67404514327534989450936342),(1849,63228093358139),(1850,137451504312347),(1851,4722915986902954631230),(1852,71031291772864229802246170),(1853,127005338452103),(1854,72846340961487379557114022),(1855,68915745429563624255717533),(1856,15052993577442018426946),(1857,819718360006049814),(1858,8412715218239430983822),(1859,14966702233),(1860,1116946039271063584),(1861,8744815151213257777294),(1866,684626314707804176),(1867,1982583),(1868,123155503874137),(1869,67078129041455),(1870,1080987066072694873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577935 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8943d38a2b0f6d 0x4ac1bc80910142 0x20e45f7804d09e6 0x502048c127096e) (w 0x1c043db8ae30872 0x1f243c887e90f4e 0x2a62050cd171072 0x234409e865502d2)) (q (w 0x1ed41ff8beb086a 0x1bec3f5412b9a2e 0x4ac21f8ae31abe 0xe0c050883909e6) (w 0x2fbc1f483c706ae 0x21c1f489ff0072 0x14003802d011e 0x2fbc41c84f306b2))) (q (q (w 0x49c5f7804d015e 0x181c03840a18122 0x123c0b784b108be 0x2c00283e90142) (w 0x23c0488039010e 0x20e40938d17145a 0x2e6a038cbef09e6 0xd8c1e783e91b4a)) (q (w 0x22048c08f00e2 0x35441eb8389169a 0x2d2468b8d07133e 0x123c2e5851d173e) (w 0x24447e83c30c02 0xa1409284c501a2 0x6ec1b183cf168e 0xb45f7804d00e2)))) (q (q (q (w 0x23c0438005000e 0x2463c684fa80e3 0x2441e788391035 0x6d46158d2b0c62) (w 0x2fbc047808700e2 0x104a048c2cb00e3 0x7cc38140a1891e 0x37d43f187a305ee)) (q (w 0x12dc1378bc50652 0xa2468b84f317de 0x35ac6778dca824b 0x132093c00b0296) (w 0xf0a092cbef024a 0x14d41c880a10052 0x2e344488b6b069e 0xa2425b812507d2))) (q (q (w 0x14003802d0016 0x23c0488127010e 0x1c416482c50012 0xbbc30085348053) (w 0x399c108821b0a62 0xab2050c3e904c2 0x7cc21586691992 0x2d0408d830b05de)) (q (w 0x1c2798bef0c02 0x122c69c4125800a 0x2843fb81251356 0x13cc16280090052) (w 0x23c0388bef0592 0x26ac55184b88053 0xb040688e708143 0x1ecc74b8a2a824b))))) (q (q (q (q (w 0x2fbc5e286ab0f46 0x28424781250512 0xf3c14284e7188e 0x13cc09380290376) (w 0x23c0028007005a 0x2fbc026809100e2 0x28621b89568053 0x1a944d98b231922)) (q (w 0x130c26481990f3a 0x1c416480290336 0x1f444fc40298122 0x311c162828518e6) (w 0x30ac62b86310856 0x1c41648029036a 0x13cc5f7808f010e 0x2d5404e80088053))) (q (q (w 0x2340da80050052 0x2340da824303a2 0x26c04c813080e3 0x1c61628070811f) (w 0x1d2a048c39d13fd 0xe2c573409b97ee 0x2461d18090813b 0x1ee2092cce90fb1)) (q (w 0x49e3a587b319d2 0x4ae29288eb0d55 0x2fbc014822318b9 0x50627383ce827b) (w 0x1d42112c2231cc1 0x150c2a487550282 0x251c422804c84c7 0xc143178073011a)))) (q (q (q (w 0x123c1b18bef07b2 0x1cc7378a4a855b 0xe4452483c907ce 0xd8c002848f055a) (w 0x8aa156c7a30fb6 0xab416587b31ad6 0xb42798bef0fce 0xd8c5a48005000e)) (q (w 0xa43aa8e970376 0x1aaa156c1410f46 0x2e3c1e743599322 0x14941ac43798282) (w 0x1c5e2802c86b3 0x1c45f7804d000a 0x28aa1c4c2cb1ad6 0x1ecc35587a3055a))) (q (q (w 0x13cc5f782cb0712 0x24452443898282 0x17fa1d1c48f0942 0x128c0a58cdb055a) (w 0x9a44a3806d0906 0xf240468b0d1792 0xf9c08f83d90722 0x123c16280090746)) (q (w 0x2fbc5a483790712 0xd8c0dd84f30016 0xf3c26284ef050a 0x88c0028007005a) (w 0x327a036c1410052 0x13471e86870a4a 0x17aa134c22317de 0x23459b81ef058a)))))) (q (q (q (q (q (w 0xf3c26284ef0376 0x6ee142806d0972 0x1341348e3d1cdd 0x13cc5f783e70376) (w 0xa40368e970446 0x38f41ac41bb8282 0x1c41658d6b009a 0x88c2798bef0376)) (q (w 0x504014806d1d2e 0x6ee16581708283 0xd5431f89c914fe 0xe242478ac50c5e) (w 0x131403684b90282 0xd8c1e7828509da 0xbc470406d8016 0x123c253800b010e))) (q (q (w 0x145d58e34805f 0x2aec16a41418016 0x7c40a0860284d3 0x16ec2dc84a1005e) (w 0x2c264858d023e 0xbe165848f00da 0x16dc156ca1504d1 0x129401a85bd0296)) (q (w 0x5041e389ff0942 0x2fbc0f886690af2 0x14111848f00da 0x47c0038409005e) (w 0x16f415640358016 0x15e471a89ff1c0e 0x1b42288a0d0cd2 0x10240178223091e)))) (q (q (q (w 0x21c005811f000e 0x5065f78035011a 0x5c453384f104d1 0x16fc25384a10296) (w 0xd4043808d0282 0x1b40058bef023e 0xbc1658223091e 0x12c45138390806b)) (q (w 0xd2c1a7844b09ee 0xbc0368005006a 0x1c1c0ab8cb8805f 0x6540cc874f0d4a) (w 0xb4165802f0336 0x1f1a017c005000e 0x1a94648879d0142 0x2860038b28806b))) (q (q (w 0x28402682950d61 0x44c0a1899101a2 0x14003802d17de 0x359c0b6810e823f) (w 0x280a0a0c1431a9e 0x229405085b70a3e 0x1404681b5166e 0x354c4c84171891e)) (q (w 0x1c6411241f18d62 0x1e7a134c02f00da 0xb2c017806d023e 0x47c2a48268823f) (w 0x2fbc0178171009a 0x47c6348140823f 0xb2c01a848f0016 0x2fbc0178171009a))))) (q (q (q (q (w 0x52c2428dca823f 0x2c0178035023e 0xbe01482cb091e 0x1ac201ac02b1235) (w 0x1e7a08fc7a919da 0x152408f8141852a 0x1b455d813d04c6 0xa40028007005a)) (q (w 0x35ac5f78071009a 0x1c2036c02f0596 0x1074722402f805e 0x27c41280cd0202) (w 0x1c656d80690426 0xb0c03882c70011 0x21c01c8c890246 0x384005814b10b2))) (q (q (w 0x48e495835080e3 0x121a09ec41b04f5 0x1c46b54171800a 0x98e014822280e3) (w 0x132468b89b30fe5 0x2f42fd42698986 0x264c664827b8182 0x24dc2f542ad8512)) (q (w 0x183c40c80c1053e 0x147437f82f51812 0x98c1c783bd030e 0x26ac15684b31126) (w 0xd66144842b0b82 0x319c0fc88f305dd 0x45c154860f1032 0x12cc14488930172)))) (q (q (q (w 0x28ac3d34379855a 0xe262f987b70d5e 0xe8e34f85c70d61 0xe246aa8b250a6d) (w 0x15dc1928d8b133a 0x1444627804d1ad6 0x34406f82f7053e 0x39a403f84751682)) (q (w 0x2fbc60183790bf6 0x10ac449848f09e6 0x26ac15683590512 0x37a213dc27b0b82) (w 0x2bac29e43259c4a 0x10241a5834f06ca 0x269c44b8c13053e 0x277410d8055064a))) (q (q (w 0x61c44a8d2f03fa 0x12cc1ac833f04f6 0xa24449842b055a 0x345c13185c11356) (w 0x98e43a860280ab 0x24d202ac0550445 0x1d9a13dc0050116 0x52c253429f96ce)) (q (w 0xeac05343259912 0xf9c0a583250802 0x32240e080150492 0x541f6829f1b96) (w 0x704644829f1b96 0xc960a8865c814f 0x194c03041af835e 0x20c4d7838d00ce))))))) (q (q (q (q (q (q (w 0xe412480a486b3 0xe61f3800b010e 0x92405180671b6d 0xe40d780110106) (w 0x32240a583e7014e 0x19e14f81c11b96 0x35b2043c3250dc5 0x1b0c02685c70a86)) (q (w 0x2fbc660866308aa 0x1b1c6658e010296 0x29e64486c11baa 0x1b5a0d7c19312b1) (w 0x14c429343258b32 0x2c3c0dc8ca686cb 0xe266e284da86f3 0x9c0e680030385))) (q (q (w 0x7361f48034804f 0x17fa1c6c6430d89 0x1b14478838d0a9e 0x1b442e185990c1a) (w 0xc9619286d0871b 0x1aec35e80a71971 0x14fc24786cb1546 0x2fb2192c38d064a)) (q (w 0x1b0a1c6c1f912ce 0xeae24788f1193a 0x1c6c4db83571c5d 0xeac4f68349069e) (w 0x123c362843f1a9e 0xe3435d86d10d8e 0x175c30184b30bae 0x14fc35b86c90d96)))) (q (q (q (w 0x15342fc85430a82 0x128a1d5c3250d9e 0x179a1e7c4a519a6 0x2c4a1ecc6090aa2) (w 0x27421f0cc191826 0x2acc38e43fd88e6 0xbfc612428f851e 0x196c67486e28827)) (q (w 0x342c3d7443990e6 0x11460fb88bc8897 0x1a4a22fc27f1991 0x18245184483876a) (w 0x8fc0db87d6890b 0xbfc3f644878a8a 0xe362ed838c8917 0x1942258cbef1c81))) (q (q (w 0x8cc72544b586c6 0x12c2276c72117de 0x13cc25844ef86fe 0x1dbc0b2886a89e3) (w 0x12445d187a51c76 0x391c0ef44f58d5a 0x1fac14a87568a1f 0x1c843d2848f1546)) (q (w 0x1ab427a87b502ae 0x33f427844f58ede 0x1c8427a87dd0a8e 0x145e67e84b089eb) (w 0x27242b183a90919 0xfdc226816f07da 0x93c12687e30d12 0x1c843c787c7048e))))) (q (q (q (q (w 0x262a246c4f50ede 0x14661f68cc10492 0x1d5a28fc48f02de 0x1dbc27981611546) (w 0x1b3c2a387dd091a 0x147c344848f089a 0x13d439085430fc6 0x13c2246c7c70f1e)) (q (w 0x123624684f19a2e 0x393a276c4f309d9 0x1ed421f876f11d2 0xaa42df4527891a) (w 0x244c27384571646 0x1f541f4889d130a 0x1c842a387dd0a92 0x1e3c27a848d015e))) (q (q (w 0x149c3f544f58f8e 0x13b43f184f50fd2 0x1fec34444ed89e2 0x1dbc24688e909da) (w 0x12c2246c72109e6 0x1dba276cd171c4e 0x2a6c07f88af1c72 0x3406887c708ea)) (q (w 0x263c2ed848d03ee 0x3fe0688d5f17de 0x12346de88bd01d1 0x8cc04585ff09eb) (w 0x340028e2717de 0x3fc67e848d03ee 0x17bc62187e881ff 0x1fac3d2876f08e6)))) (q (q (q (w 0x2be405c82ed05ee 0x14fc73d87e30ca2 0x2fbc3c784b11b7a 0x1f7467e8e27091a) (w 0x6b412e8e7c8963 0x8dc4bd452789d6 0x310c3f484e71626 0x1f8c3f587a508e6)) (q (w 0x12e47138dbd0a7e 0x357c25881eb0fba 0x8cc2ff80ff091a 0x12c667e8e2717de) (w 0xd426e855b0fc5 0x1f7425c8dbd0a7e 0x12345bc80310066 0xc4015882689bb))) (q (q (w 0x2be405c84748a6b 0x3fc25885350ca2 0x13d207fc48d0f1e 0x7dc0068aa30116) (w 0x3fc3da84ef091a 0x2852258caa319fa 0x91440f83c509aa 0x14fc3f183e516ba)) (q (w 0x12345f784ef1b7a 0x3fc3da80d11abe 0x12c455187dd19fa 0x3ce079845c89df) (w 0x243c4a084a5069e 0x8e458985630a76 0x13d655383e5047a 0x139c55080f319b9)))))) (q (q (q (q (q (w 0xe4450a834f073a 0xf9455384f5078a 0x1f1c6de853f0fc6 0x12e407f87b50f1e) (w 0x7ac2588aa30fba 0xdfc2ff848d09de 0x33f45f780ff0f6a 0x1372079c2331546)) (q (w 0x2a8c28b80f31546 0x3ce07f87b506fe 0x3fe30081f91699 0x2c8c29f85270fc5) (w 0x7e40f584b90fba 0x964591437f891a 0x1f7429f87e30a4e 0x2b02258c48d0972))) (q (q (w 0x176c32744dd8bb6 0x2fbc31c44ef83f2 0x123c74284a689eb 0x1724187876e8a2f) (w 0xb1c726430f8fd6 0x1b3c73f87568a9f 0x12343e381070226 0xbcc72487568aa3)) (q (w 0x40c300820b0426 0x154459d87568aab 0x6442aa87a50226 0x1556300848d0f1e) (w 0xdfc5b982810ca1 0x307c17982f11b7a 0x15de24688d70f1e 0x12340fc837f1b79)))) (q (q (q (w 0x12dc1ef8dbc86ff 0xdfc1208a01077a 0x12342bb85510612 0x1b3c08184f10c02) (w 0x1e940898757020e 0x1ab42a7873c86ff 0x13822a7c0d501ba 0x8dc14084b9096a)) (q (w 0xbcc1788afd10a2 0x1b3c3ab83091592 0x180424681070226 0x1e9425ac37f0206) (w 0x1554246825d1646 0xefc26f455186fe 0x2c8c45781c903aa 0x1e9408984b50eae))) (q (q (w 0x15443f1853f0fba 0xdfc2aa84f1091a 0x1d5c18488508393 0x1e9408381130d9e) (w 0x15043f1825d1646 0xdfc0e487d51b7a 0x13c424681030aaa 0x123c39287b48393)) (q (w 0x14a21bfc76f048e 0x12d63008241077a 0x7740fc830f0ead 0x36f41bf84b50aa3) (w 0x724278848d096e 0x7242a8848c89e3 0x155627a82408aa3 0x390c0e4848d0aa2))))) (q (q (q (q (w 0x348a2a8c48f0f6a 0x154425c8cd7036e 0x123424787b51c86 0x1fa20e4c4f10392) (w 0x12445d1843f059a 0x7261bf81c889e3 0x1cc39e81ef1179 0x50c0a280dd0a9e)) (q (w 0x21f21bfc48d17de 0x17c40f454f853a 0x17c5d545518792 0xe022bbc8b3122e) (w 0x32e43ab438180e6 0x12345f7878f1c26 0x32f22c3c1c91abe 0x6dc56345b989ce))) (q (q (w 0x6d40db80028b7b 0x90c5e783c68b97 0xe060e483808ba7 0x3a22f7c5d30ac9) (w 0x2dcc0068ba5036e 0xc3e724830e8be7 0x16e43d28d790fd1 0x389c0e48d5f0fd6)) (q (w 0x36f43ee853f0fc6 0x120c4d1460789da 0x6dc1c082408907 0x13b46de848d047e) (w 0x72455146078c0e 0x9040ee830e8c13 0x1cc6ba430f891a 0x7246af8757061e)))) (q (q (q (w 0xc3e30381c91546 0x1dbc30185db07d5 0xc3c12381c91abe 0x7246af8e4e87d7) (w 0x357c1bf46078fd6 0x13c4258437f8392 0x13b41f5830f1b7a 0xa643f4430f8c0e)) (q (w 0x13b60dc8c2a87d7 0xdfa278c2131889 0xdfe30487571c92 0x181218bc4f3062d) (w 0x181616b84f306fe 0x3740e48d5f1349 0xed466146078f4a 0x1cf40db84e10486))) (q (q (w 0xb5c30287e30c0e 0x18161bf84b9091a 0x19442de83810ba5 0x33cc5b988d707ca) (w 0x724302875701e6 0x3ce18787b5091a 0x8cc0798e770fc5 0xdfc3ee8cfd17de)) (q (w 0xdfc6bd40f389e6 0xe062798bef0466 0xcac3678e370edd 0x91c0e48d5f17de) (w 0x174e079876f09e6 0x174c0b58bc30d59 0x13cc123830f0f6a 0xfaa2e9c0f30ede)))))))) (q (q (q (q (q (q (q (w 0x1cf442e82c50aae 0x12c43f183e50ba6 0x357c5f783810a7e 0x123418787b50392) (w 0x3cc1bf87dd0972 0x14ec1f543818ede 0x77c2528ad30ce2 0x12c43f1819707ca)) (q (w 0x2fbc3c787c70a7e 0xc3c3da81c91abe 0x1dbc079837f0fba 0x33f427985ff0702) (w 0x3ce5f7823306fe 0x8cc2ff85871b79 0x1dbc27980f317de 0xbba079cd170fd6))) (q (q (w 0x7260db823f09e2 0x6dc143875f185d 0x24bc371423383f2 0x11d40e480b91876) (w 0x7e42ed823310fa 0xc3e1748a228467 0x1cc06882330e86 0x17821bfc87d117a)) (q (w 0x22943b14381888e 0x229c2f043eb8882 0x1a6405e80d107d6 0xdfc0fd86e301be) (w 0x29fc0e043eb90fa 0xed421b84cf134a 0x17843b08089152e 0x175c28d8a7301e6)))) (q (q (q (w 0x1d0c3b383eb0c02 0x1d7c0db80d10466 0xdfc0fd86e301be 0xe0434c43eb90fa) (w 0xb1415487711b46 0xfac12181d1189e 0x7ec37180bd01be 0x6dc3b3837f03de)) (q (w 0x1dc21bfc87d01a2 0x22842718c471292 0x2d2426f84e10d32 0xcc01580e116aa) (w 0x13cc43e837f000a 0xc3a1bfc233036e 0x345aa807301aa 0xb141648293167a))) (q (q (w 0x6dc72d84470ee2 0xc3e119837f0e86 0xe242558b8b0ec1 0x1d9c13e81350596) (w 0x3cc1bf826f036e 0x9f638682330b9e 0xdfc13e82c30525 0x8cc18786991142)) (q (w 0xb1c70b42338e1a 0x1a64119823f053a 0xdfc0db8767061e 0x7645e942338e1a) (w 0x9f60db823f16ea 0x3c459e82171145 0x12cc13f827d03aa 0xdfc0db87671696))))) (q (q (q (q (w 0x158a119c70d0466 0x6dc1c488b7076a 0x9f638682330972 0x9f42d68e7710c1) (w 0x132c17484f3055e 0x8cc25c8cfd0ed6 0x6dc11c8bd11142 0x27d213ec70d0466)) (q (w 0xabc2d688610a7e 0x1dac26582e909e6 0xa4e11984b901e6 0x123c3b088590ffd) (w 0x156c187c2e9078a 0x3441498be704be 0x16dc006805f0c6a 0x1d0c50e827d0486))) (q (q (w 0x8cc25c885d036e 0x365c5bc427d8e1a 0xb9460b89431762 0x9f40f582e705c2) (w 0x21740db87670ebe 0x9f638682330972 0x1dc434c844717a9 0xa4e59f82c50586)) (q (w 0x80c0c680df12c5 0x156c02b830e85c3 0xb845d2805f04be 0x34442e875f0712) (w 0xcc50e82930e86 0x22dc1ab827d10fa 0x6dc07982330972 0x22458e40578e1a)))) (q (q (q (w 0x90c0398293828e 0xb2c162869901e2 0x3440db876705d2 0x12e413e8a1d10fa) (w 0x15e02b870d0466 0x37c13ec70b0d31 0x37c149869885c3 0x2d14068807305d2)) (q (w 0x22f411984b9097a 0x9f2149c70d00ae 0x95c1c486770596 0x21f414e8b3d026a) (w 0x8fc6ca80730526 0xba425c8057117a 0x8cc38681b70ece 0xa2c170887c80af))) (q (q (w 0xba4046808b0dc6 0x21f213ec0570e1a 0xa4e13f82c3185a 0x9b213ec27d0ced) (w 0x22f4170c20b03a2 0x1c340db827d0486 0x9741498b3c85cb 0x90c45e820b05ca)) (q (w 0x1c3402b81b704fa 0x16dc3198c028527 0xb0c3b886990526 0x97459e82c50552) (w 0x22f4121820b05ca 0x8cc38681b704fa 0x2e4016427d80ae 0x17644ba85611222)))))) (q (q (q (q (q (w 0xa4e03987670b6e 0x82c07181d11cc5 0xa4c00680050486 0x1cc45e81b700ae) (w 0xb96119870d04fa 0x15c43e81d117a5 0x1c340db8243117a 0x8cc149800505ca)) (q (w 0x6dc13e807300ae 0x29343b8427d8e1a 0x2cf429f842b058a 0x97c12b825b0eda) (w 0x1dac38682e909e6 0x90a119c27d0466 0x6dc13e82330112 0x167421942338e1a))) (q (q (w 0x34dc186427d888e 0x150c11988288527 0xbfc6c242e58a9a 0xc3e2cc8bbc861b) (w 0x108c20b8bf917c5 0xe065a480f286ff 0x22121f5c9f301e5 0x1a82246c46f08e2)) (q (w 0x1ac1ba44b182be 0x3ca182c3dd060a 0x1c5c3d34375936a 0x12f62ec80f287bb) (w 0x23fa267c9ab01e5 0xf941e244f18992 0x16062c080f28a37 0x161e19c833b12dd)))) (q (q (q (w 0x13e41a583730245 0xdce6c087828247 0x1dc227cc4f319a9 0x13d412082470656) (w 0x295417b84f317de 0x2eac459432b8bb6 0xcac0a28073103e 0x340038bef0206)) (q (w 0x198c345432b8996 0x54c0a786af0f6e 0x1e4c3e5814b029a 0x45c19585ad8da2) (w 0x2fbc19487708657 0x13cc3008a5505ee 0x25522e7c1170b5a 0x173c19587d710fa))) (q (q (w 0x2e405f81170b5a 0x16b44aa40b98206 0x39ec3308119043a 0xa44aa40bf8206) (w 0x2fc0818c3f0cc2 0x12bc1ef87de8657 0x1744d580f3096e 0x173e27987d717de)) (q (w 0x247a2e9cbef16b9 0x13cc3b882f717de 0x238c43745e18ba6 0x15043ef87e50bb6) (w 0x1f5c3c987cb0a8a 0x2fbc2ff8605917a 0x181e27985e100aa 0x198405c828705d9))))) (q (q (q (q (w 0x1784303808b011a 0x174c58082448c0f 0x9bc303873f17de 0x2cda2f0c5e105da) (w 0x50a303c08d118e 0x1836081860997de 0x2fbc52045e18bc2 0x18ce06e873e8c1f)) (q (w 0x1782307c4f30c1d 0x190e2d6863981ba 0x9bc1438d310e7d 0x84c243860e8c9f) (w 0xbb41528bf105a6 0x1f7c05c8b4f0c9e 0xc2c32144878bb6 0x2ab41438bf10e7e))) (q (q (w 0x2e42438a5505ea 0x2340c64487969e 0x2fc41098937195a 0x2d3c3c98aad05e6) (w 0x388c319460f890e 0x16b42f0832b01a2 0x1f2c1098bf10612 0x1e4c2438a6d169e)) (q (w 0x16b65a786388657 0xbbc5a7829d17e1 0xfaa2f0c60f0656 0x1cfc3d38c090c0a) (w 0x1dc4345815b0b5a 0x30bc11d85e104ae 0x2d3c5f7832b05de 0x1e4c243860f14da)))) (q (q (q (w 0x181c330432b89e6 0xfac05f85ce87d7 0x121c19586010bb6 0x2fbc25787d6817f) (w 0x156c5cd45ad89e6 0x18e22e7c4d9078e 0x1a2c3b887b702ce 0x1843f2809907ca)) (q (w 0x1cfc5f783af177a 0x12e465685cf036e 0x91405f85ad169e 0x1f7c24383eb0116) (w 0x1fb42ec80f30bb6 0x1eda030c32b0c02 0x2664217846513ae 0xe0c50a87e50a7e))) (q (q (w 0x2f3c1ff8061078a 0x16b40db85cf06ae 0xfac0458cad048a 0x1e9c07987df0972) (w 0x17042ec85db0fda 0x2d3c243832b0c02 0x22f46b4406197de 0x184045884100fe)) (q (w 0x39ec56686608133 0x26403088431c42 0x26403f8d068133 0x39ec41c409980c2) (w 0x20e40db8840817f 0x2fc330808b048a 0x18603080990172 0x18204cc42b07e1))))))) (q (q (q (q (q (q (w 0x2b3407940b983f2 0xb1c1618c4e817f 0x37406a873f0d5e 0xcae03081eb0f96) (w 0xcac0a3815b0ee1 0x1cc5f780890d16 0x4c45b2891c8657 0x65c08b83090192)) (q (w 0x1db21d7c14b0382 0xc3e3b9876b061e 0x28c120820f1765 0x2e641f383030492) (w 0x52c14f81c10112 0x15a445043eb891e 0x16741658c5a87e3 0x132243c8791b96))) (q (q (w 0x372c5f7854307d6 0x1d7c28f43eb9912 0x173e27989d28b5b 0x372c0e0829f0b59) (w 0x121c2ff45ad9912 0x2fbc2d6876d07d6 0x121e27987730b92 0x349c2d582cb0d71)) (q (w 0xf822d6cdcb02a2 0x316a2ecc9131bc2 0xb2c43c45e18b3a 0x16b66e585ad0bc2) (w 0x52c6448d090381 0x1db41f585fe8bc3 0x37cc1d585fe87d7 0xfac27985c702a2)))) (q (q (q (w 0x2fbc70080fb0b8e 0xeae27985e10b5a 0x158a1f5c48f1911 0x387c20083a90492) (w 0xa7c6bf83eb07da 0x32241d583f71b96 0x52c28c43a98382 0x70414f875f0756)) (q (w 0x123c1d48c891b96 0x13cc4f8429f9912 0xeae12d8b3c8753 0x1da21f5cc571a91) (w 0x21e42d389050466 0x1af452387608a33 0x12622d6c7630e52 0x1d8c2d68925092a))) (q (q (w 0x125614f848f09e6 0x216224cc4f309fd 0x23544f143ab8756 0xeac42c8b3d0ebe) (w 0x33ac42443ab8506 0xfd43af8e6504ae 0x52c1d588dd10b2 0x23721d5c15f0922)) (q (w 0x12440af83ab015e 0xfd625886988757 0x12445d7815f1a7d 0x12446b582cd0756) (w 0x12440578d6a8757 0x12440af851889ff 0x17861658c828b5b 0x9da2ffc49110b1))))) (q (q (q (q (w 0x1db213bc25704b6 0x57c68186059cee 0x10ac12f84f30922 0x2fbc27f85ff0b5a) (w 0x16345c68b3c89ff 0x26a433480c30b1e 0x142e3008afb0a16 0x1cc0cf88690291)) (q (w 0x163e0ee8241047e 0x57c681850b0c09 0x12442158bef09fe 0x17fc2f085ad0756) (w 0x13cc04c43ab89e6 0x13fe04480ae8133 0x142e12d82570bd5 0x16b6341815b0ed1))) (q (q (w 0x1db2243c4870e85 0xe9c632412b8256 0x4ee15382a50276 0xe9e0ad81570cd5) (w 0x19f43d18aff0e91 0x9d44ca45e18f52 0x181e2798cb68c0b 0x304a307c3ff12c1)) (q (w 0x16446d146338612 0x9645ff45919516 0x190e2798bcc8c73 0x3ca327cc230cb1) (w 0x13cc53b46519146 0x175c2598b948cb3 0x9fe13f80f28cbb 0x3ca141c28301e5)))) (q (q (q (w 0x15e4079457b8af6 0x15f62be80f28af3 0x3ca2bfc57f01e5 0x12cc07945d78bae) (w 0x16562b485948967 0x12e2341c84901e5 0x15d407944b98ad2 0xc9e27983268aeb)) (q (w 0x16ca24ec4f30939 0x13cc2da45b389e6 0x16be27985ae8b6b 0x3ca2d8c4f30b61) (w 0x15a42034405880a 0x102e2b4840a880f 0x178a2f3c4f30bcd 0x13cc24d45e389e6))) (q (q (w 0x17762b485dc8937 0x3ca144c28901e5 0xa34079458d8b1a 0xa2e14580f2851b) (w 0x219a194c4f30651 0x15a444f468989e6 0x12de2b484b68d17 0x3ca351c5691229)) (q (w 0x25d407946a59326 0x1abe2798a348d5b 0x3ca35bca5301e5 0x13cc64746c1901a) (w 0x1b3e52280f28d8f 0xa6a36bc4f312f9 0x15a41bb429b89e6 0x1bfe41e80f286ef)))))) (q (q (q (q (q (w 0x3ca381c4f31529 0x15a431a441f883e 0x1c2e5d380f28c6b 0x2bf2386c9f701e5) (w 0x13cc0b0471b8ad2 0x12be27984ae82c3 0x3ca38ec4f319bd 0x165c07947219816)) (q (w 0x1c9627989f48b2f 0x3ca39ec9b301e5 0x15a45f247579812 0x1dbe64c80f28ecf) (w 0x3ca3c6cc0301e5 0x25cc079478f95b2 0x1ed651080f28f4b 0x32fa3e3ccc901e5))) (q (q (w 0x32d407947d589e6 0x1f8e27988988fbb 0xe523f4c4f31425 0x2f24079439589e6) (w 0x1fd62b48d068fd7 0x1c623fdc4f31455 0x215407947198ad2 0x20365ad80f28fff)) (q (w 0x26c240cc9eb01e5 0x15a46b4481b89e6 0x21262b48c1a907b 0x3ca280c4f30a01) (w 0x79c0794045808a 0x21562b48e2083cf 0x3ca38fc71f01e5 0x248c079483b9076)))) (q (q (q (w 0x219e49380f290c3 0x3ca266c4cd01e5 0x13cc32a486995f6 0x21e627989f28cab) (w 0x3ca03fc07f01e5 0x15a4560489596b2 0xa4614880f29133 0x3ca44dc4f31785)) (q (w 0x36cc079489f91a6 0x228e72e80f29143 0x3ca453c4f31bf9 0x13cc30b48ab9696) (w 0x208627988208c2f 0x1712463ce6901e5 0x13cc11545c589e6 0x23462798ae08457))) (q (q (w 0x3ca469c5691a2d 0x17ec07946d58daa 0x1bde37b80f28bf7 0x3ca46ac5691535) (w 0x104407948939126 0x237664680f28823 0xb7a46fc4f31b4d 0x86407942df8ad2)) (q (w 0x19c62b486708433 0x3ca22fc45f01e5 0xdf407948e19c32 0x238e2798e3c86fb) (w 0x1f1226ec56909b9 0x15a405047c58ad2 0x23a673680f28143 0x3ca061c0c301e5))))) (q (q (q (q (w 0x15a456542ad855a 0x15a402b44f389e6 0xdfe1bf80f280af 0x3ca2b4c5d901e5) (w 0x164407943ab8756 0x3ce32e80f28b23 0xd52093c1270ec5 0x14841c58c591a66)) (q (w 0x2fbc59545d98fa2 0x23f62d08c5c8cbb 0x241a31bc6370f6d 0x1bec35848ff8322) (w 0x96c12b800e9207 0x241e1e5849a84b7 0x3172484c85518b9 0x34f43cc491591a6))) (q (q (w 0x247606481389237 0x16e658982370b71 0x17f62fe85470099 0x22ca48fcbef0099) (w 0x131c1a786250692 0xf6c1cf834513fe 0x84428a8601121e 0x34443e8dd28693)) (q (w 0x21f45674625828e 0xebc312814701a2 0xd246c78809123a 0x60c17582e305ce) (w 0x80403980890472 0x194c1e289ff0406 0xd141ed839f075a 0x1454300853b121e)))) (q (q (q (w 0x84429c8bef0422 0x3dc3d042118a2a 0x2cc090813681ef 0x1ce429f873a8167) (w 0xd263e88c5c826f 0x318c0b2c1650961 0x239c62e43ad967a 0x145643c872e875f)) (q (w 0x178a29cc43710d5 0xeec4cb452b8a56 0x178e0fa8c5c8a77 0x1452309c3d10c25) (w 0x245228ac8330776 0x20cc29d46258b46 0x11546358e828a77 0x1d0421b853b0e7e))) (q (q (w 0x12e0258bea8a77 0x123430d8111028a 0x36c5e3886b06ce 0x1cba329c71701b2) (w 0xeec3a088330752 0x123c1f649239082 0x53c34a87310ce6 0x1cb439a814d02a6)) (q (w 0x31720a9c4890d72 0x330433948899112 0x1ae40a58153029e 0x249c1dd8888924f) (w 0x53434a872f0b8e 0x20cc3a081530d72 0x3340978ce0829b 0x53439688f4819b))))))))) (q (q (q (q (q (q (q (q (w 0x25c729412f8e6a 0xee01d8a6700d6 0x4bc04bce1b0e51 0x123c04b412f9b22) (w 0x3340804097825e 0x248a066c06b0802 0x1cb4247814b021e 0x19ca080c14d0e6a)) (q (w 0x1a54080812f82aa 0xfcc0974101812e 0x1cd425184a714ce 0x1a540a6814b0e5a) (w 0x406080848f012e 0x1a5408081590e61 0x5b46624101812e 0x40463589a4825f))) (q (q (w 0x1c9c38b84ce829b 0x1cbc4bf8c6b029a 0x2c54530414d891e 0x1cec2a0891482a7) (w 0x5560fa87371066 0x214445c8cb30e4d 0x15143848739029a 0x4a409685e30a92)) (q (w 0x1ca43a0894114ce 0x404396873502d6 0x234c39b853b1066 0x14ec0aa81df02aa) (w 0x4b641989148253 0x29fc0b580250299 0x14ec3968735094e 0x4b2094c48f0252)))) (q (q (q (w 0x32e43a0412d8b46 0x4a61f28128829b 0x31ac0a18aa3101d 0x1cb439a815302d6) (w 0x123c29d88330202 0x4a60968129026e 0x404096c14d0e51 0x12f4452414d8e4e)) (q (w 0xfce0a6812902ab 0x1c241c684b30e6d 0x1cec2a181370a82 0x129e259838c8803) (w 0x399c5e78aef121d 0x22412183e918ee 0x178e2c185b08a77 0x54384cdf90ef5))) (q (q (w 0x2a1a419c00b0022 0x18dc368436f86de 0x32b2291c49b0a46 0x7ac41f463783da) (w 0x41448048898322 0x22e627185b0820b 0x1e7a491cdf70f5d 0x4438449278e2e)) (q (w 0x13fc31847098016 0x57400b492f815e 0xf2c24e415d8dde 0x8e1ff8022926b) (w 0x60249dcd050e5d 0x18c473580a300c6 0x2ea42f5494784be 0x253620a84069293))))) (q (q (q (q (w 0x9aa4a8c2cd14e9 0x105c203426b8b0a 0xd0c27d8372880f 0xdce0fc84b88687) (w 0x8ca20bc3cb11a1 0x3a5433f48d1920a 0x1d8c308867e92ab 0xaa41f0495998da)) (q (w 0x256e12e82591452 0x31724b9cd0d0f6d 0xdcc50c49758a7e 0x89c74c43739cf6) (w 0x1dca4becba11d3a 0xc3c3b8497f980e 0x230c4a98772861f 0x262e3f1804c92a7))) (q (q (w 0x189a4c7c85d0f75 0x91c126856707ee 0x13140cc81950336 0x159e12787c3098e) (w 0x1c1c3a782ff0e39 0x1342b385a30e7a 0x131426484c310ba 0x6640ca8bef167a)) (q (w 0x169c63945678336 0x6640ca819b0ace 0x1efc0b9804c8acf 0x131c26185450a92) (w 0x1cf44698c5d0c4f 0x159c5f784c90986 0x6540cd819918e6 0x150442d87c28e3b)))) (q (q (q (w 0x317442dc4c7098a 0x159c5f7871d0fe6 0x66c0ca819918e6 0x2f641fb82648e3b) (w 0x13140cc81950aba 0x9a462e47f3898e 0x1343f987c30a86 0x130c2b3871d10ba)) (q (w 0x3242134cbef098a 0x1f3a2b3ca5f08aa 0x1cd238ec79d0b8e 0x39823e7c26918f6) (w 0x1cd42b387cb0b3e 0x1eea134c2690e3a 0x1314261885b09b6 0x9a63e7819f04d2))) (q (q (w 0x1a022b3c71d1cc1 0xf2c12f848502ce 0x131c262855d17b2 0x1c1c13487ad167a) (w 0x1e740cd8199032a 0x13642ed855882cf 0x15745ec87bb0f7e 0x131426186270bfa)) (q (w 0x59437d4559898e 0x1f2c35182cb086e 0x159c2d285990e6a 0x2cf426283530ab2) (w 0x1c1c13487ad17de 0x1e740cd8199032a 0x12f437f416782ce 0xd4c26484c302ce)))))) (q (q (q (q (q (w 0x224c6788d4c82cf 0x2fbc19345598336 0x1c1c35a8b3c8abb 0x91c0cd8199032a) (w 0x59e0b3874f17b2 0x66c2ec85431609 0xd4c0ca834d0986 0x1f0c5f7877f098a)) (q (w 0x10fc2a9434d82ce 0x16844c7873486a7 0x150438145d98b4a 0x6540b387c318e6) (w 0x189e3a781990336 0x2fbc02685430b9d 0x65438381670f86 0x173e3a781990336))) (q (q (w 0x67c158cbef0561 0x130c26284db0d03 0x217439a82750e6a 0x1d3c26284c30b9e) (w 0x14fc2b345cf8c4e 0x31722b3c1670f86 0x1efc2eb8559069a 0x1c745f785cf0ace)) (q (w 0x1341278c7e869b 0xbfc0b387c317de 0x66c0ca8b3d0e0e 0x17622b3c74f0332) (w 0x199a2e7c4c50986 0xa2c0fd8d99005e 0x15644498bed10ba 0x130c2b385cf0bae)))) (q (q (q (w 0xd340b384c50332 0x1eb4612879c805f 0xbfc0b387c304d2 0x66c0ca8b3d0e0e) (w 0xbc3df874f0332 0x130c2d1873c805f 0x1cd20cac02f0992 0x1efa0cac1950b56)) (q (w 0x131c261817312ea 0x59c3e1871d17de 0x132017c195005e 0x59c3e1802f11c6) (w 0xbe38e8bef032a 0x20c0b3cdf90ddd 0x102c267417390b2 0x6666f187ae832b))) (q (q (w 0x2e7c24783e70941 0x66e02684311ace 0x317a134c83917de 0x5c42eb8839114a) (w 0x38c036802904d2 0x2d4c57b83fb01a2 0x29d2134c0bd0816 0x63c375873d134a)) (q (w 0x3840c58187031a 0x1024205841904d2 0x9a605e833d01a2 0x102c1c081710335) (w 0xfec5f78af716a6 0x13840c3802900da 0xd364d288868337 0xa40708dc90335))))) (q (q (q (q (w 0x9a4270818700da 0x66e39180bd01a2 0xe9c2478af7025d 0x2f419e8d6b1b96) (w 0x320400b4269805e 0x9a407080870dde 0xb40cd815f02b6 0x21e01780bd067a)) (q (w 0x216403189810265 0xa7c0a5800502e6 0x14c02e81328337 0x52c251819a80a7) (w 0x24dc161800e80bb 0x21647148d2b009e 0x17424780af02e6 0x2d4c204841b053e))) (q (q (w 0xbc002814b15ee 0xbc161825a80bb 0x313c334845e8337 0x32b431b8cab0be6) (w 0x22c3008d2b0336 0xbc2478c2d015e 0x22544378b1e8337 0xd6c16182bd0ac2)) (q (w 0x102419e819b11ee 0x22c30080bd0816 0x21c2478c2d015e 0x19a43e3419b805e) (w 0x66c1e14269857e 0x123c61680af0116 0x9a4122419b810e 0x66c1c7805f117a)))) (q (q (q (w 0x180424780af0116 0x2f42058087185a 0x17c15e82448337 0x359a02cc08700b2) (w 0x13432b805302d2 0x1740688bef00b2 0x102420d8b53185a 0x2f4043819b032a)) (q (w 0x1345748d6680a7 0x6540298bef1422 0x30b402e80d10336 0x10d2029c0bd010e) (w 0x114405740598b46 0x17626784bd114a 0x17e165834d0f4d 0x21e1f3816f0951))) (q (q (w 0x1741658b6100bd 0x2bdc04384350b3a 0x22cc04183fb06ae 0x2d4c20584090696) (w 0x5be6d4843480bf 0x8cc3a180790c91 0x2fbc6ce816f02b6 0x14445e416f87f6)) (q (w 0x1cc026816b0266 0x51c6b386570206 0xb2c0ca816f0286 0x106c5a98bef091e) (w 0x1bd46b140518812 0x2e04136416f97de 0x6dc12181ed03f6 0x5bc05783bf117a))))))) (q (q (q (q (q (q (w 0x5be42c834b11ee 0x200a0cacbef1ac5 0x22f40db824306b6 0x21640b781950116) (w 0xefc02e416f805e 0x17c028816f099e 0x1024205834b1166 0xcc071835701a2)) (q (w 0x10d2028c053017a 0x63c0c6818b1b56 0xd5c1fd833d0596 0x14c01980e300a2) (w 0x1fb2028c0d1017a 0x3a243b140539b8e 0x254c461874280bb 0x5be5358af480bf))) (q (q (w 0xf0c1e4848f11ed 0x19b429986bc832b 0x14d4083804d0da2 0x52c0b589c70286) (w 0xe0406884f714c2 0x356a0cdc0330062 0x184417b82230206 0x367433e831f0286)) (q (w 0x66e068819b0ec2 0x91c3f789e70099 0x66e0188bef0336 0xc45bc82e1166d) (w 0x1c540cd8c5c83db 0xd3c1c880310702 0xcc0158005032a 0x10241a5841901d2)))) (q (q (q (w 0x2f457b8b530816 0x66e5f7805101ca 0xe441c081ed0fed 0x10241a7802b032a) (w 0xcc2058031000a 0x66c02880bd01d2 0x7b62a0879e8337 0x195a134c9a50f46)) (q (w 0x1bc3678859051e 0x14d4105851d0242 0xd40578b79166e 0xe442eb819b07f2) (w 0x3940688bef032a 0xac0198031000a 0x102c5a9805101d2 0x2f4204834f0696))) (q (q (w 0xf0c28e80c280df 0x30e01985d70056 0xdb40cac8010ee1 0x66c04d87628337) (w 0x2164061855b0b7e 0x3445bc8b37048e 0x5ba04dc5350062 0xd3c0908d670296)) (q (w 0x2fbc02684090836 0x2a8c57b8b531282 0x2d4c4a0809b015e 0xfec57b84090832) (w 0x102c01883810e2a 0x3a4002803300de 0x34405e805101ca 0x30e33488a28137))))) (q (q (q (q (w 0x9742ad80f109be 0x2bc5bc8b37195e 0x141c883c90786 0xbc01580330062) (w 0x39403789410136 0x2d4c57b805101d2 0x2f4204834f0816 0xc449781cc80df)) (q (w 0x5be1b687d68137 0x7363d3836d0f31 0x110c23c81111b19 0x171c218846508d6) (w 0x1bb43bc87ab0f72 0x5ba147c7990f6e 0x14c218416f8a82 0x3440e6816f1332))) (q (q (w 0x125c3f3416f8e2a 0xa3c0b787a30fca 0xe0427b871501a2 0xf241e583830722) (w 0x141fd8bef006a 0xac01980310032 0x10341a7834b0816 0x21c04d84090832)) (q (w 0x3940378af716a6 0x6602880bd01d2 0xd600280c3195d 0x2bc28582cd0335) (w 0x32ea061c02f010e 0xc9c0a1865d05ee 0x1d2c3cc87630226 0xd429a81210186)))) (q (q (q (w 0xb3442084fb09be 0x2de469d82470a16 0x21c04d8019015e 0x102c1a5841b00de) (w 0xac57b8b530812 0x39400280310066 0xfec0688bef01d2 0x660178051017a)) (q (w 0xc633e8c8b0ec1 0x208201aca050a51 0x9f43b840518b0a 0xd3c204406f8d32) (w 0x175c334857e810f 0x2f60178a7e8137 0x16c42da858500a5 0x48601783548187))) (q (q (w 0x4a0b7c02f0c7d 0xbc0074013805e 0x260178008801f 0x115a0cdc02f15bd) (w 0xbc07341cd805e 0x9f60178b8681cf 0x2cc2147c02f1255 0xbc60b42bd805e)) (q (w 0xb860178864857f 0x23d218fc02f07d9 0xbc5814327805e 0xd360178d488697) (w 0x219a1aac02f189d 0xbc08a436d805e 0xfb60178a66822b 0xdea1fcc02f10dd)))))) (q (q (q (q (q (w 0xbc1f7437b805e 0x103601785ea87df 0x227a20cc02f1129 0xbc73f4451805e) (w 0x1136017844c88af 0x3c2124c02f0491 0xbc41240f1805e 0x76e01781da892f)) (q (w 0x6a2254c02f117d 0xbc60c41a9805e 0x62601781888987 0x43a22cc02f08b1) (w 0xbc09a410f805e 0x13160178662826b 0x145a263c02f1309 0xbc33844c9805e))) (q (q (w 0xdf6017837c89ef 0x147a1f0c02f07c1 0xbc1e74517805e 0xe60178038879f) (w 0x48a28fc02f19c5 0xbc2854123805e 0xfae01783ea8a17 0x16420f1c02f03c5)) (q (w 0xbc2b44533805e 0x96e017825a8a6b 0x33201dc02f0075 0xbc09740cd805e) (w 0x54e0178152825f 0x256a2acc02f1291 0x32c098402f805e 0x15864ba87b28263)))) (q (q (q (w 0x1cc4191c3230d5d 0x15862b087b08acf 0x15a618d8d1f1a61 0xe6407680ab01dd) (w 0x26e04d857c8157 0x2582076c0dd15a9 0x3b22c8c335066e 0x301440240ed8b56)) (q (w 0x143a275c4eb1402 0x170c2c845b184be 0xccc1b087748b23 0x17243ca45b5866a) (w 0xccc1b045b58b6a 0x16443ca4361866a 0xcd419989828b23 0xd862ea83608b93))) (q (q (w 0x26822e7c4e30bc5 0x1a6a2ecc3370666 0x16d43a240eb81d6 0x17262e487948b6b) (w 0x304a2f1c53119ed 0x17ae2f18529003a 0x90a2e4c5c90ee9 0x311439045f384ba)) (q (w 0x18fe49683e08c4f 0x1de220fc41f0dfd 0x260c3ca45c98b92 0x133c24780550ef2) (w 0x1cac3ba83350666 0xd843a2464981da 0x1e521b0c7750c92 0xc1e3ae8329060e))))) (q (q (q (q (w 0x162324ca9f18dd 0x1661b083350662 0x51a2c8c5990b21 0x172232bc32d14b2) (w 0x1726076872b00aa 0x184435f812f0cf1 0x123c3ae832f060e 0x340421784370b92)) (q (w 0xcc419a83610b46 0xc1e2c88360825f 0x16421782cb01d5 0xcd419883070f22) (w 0x168c09780ed0e56 0x1e4202cc3610e1e 0x168c1b040eb860e 0x1e542ec8784825f))) (q (q (w 0x172424785b51546 0x11942ef8506860f 0xcd419b83330ada 0x2a8c09787950eea) (w 0xd842e4848f0b6a 0x151442f8780825f 0x12e41838789025e 0x16d42478aa30f0a)) (q (w 0x1642e4836101d6 0xd8446980ed0e56 0x3ae2eb88a480b3 0x602076c48f0941) (w 0x4be1a386cf0516 0x1d8a0c0c35f0241 0x1d8434c82e90ff6 0xc2411742e98a32)))) (q (q (q (w 0x12f42ed84b8845f 0xcbe0d685f2860f 0x2ea42ac830906d9 0xcce319836c8663) (w 0x12f408b8a9d0f8d 0x1d5219ac0290512 0x6dc73c43378102 0x2d5c556840c868f)) (q (w 0x36c21b0c1f9115e 0x7bc15e446590d6 0x1f7425980f3096a 0x12860c88b1a81e7) (w 0x2a0a283c4050241 0x1322acc6010426 0x344407b879f0fba 0x10c22b6c7a30a82))) (q (q (w 0x15b462e440f881e 0x2cb22b6c54d17de 0x2dbc39745918592 0xb243b08b6d009a) (w 0x15b42fb82230856 0x242c47d456d8b22 0xb2434f8d010e5e 0x286a2dac7130b22)) (q (w 0x2bc2da45c98966 0x17242f645b5891e 0x177e6d0849c8bb3 0x17243d085470bb1) (w 0x16443898d010b6a 0x1e6416785de8b23 0x164464283cb091e 0x1a7a2b6c56d0f46)))))))) (q (q (q (q (q (q (q (w 0x15b4167876102ae 0x16461d3888e8adb 0x1a722dac48f1ad5 0xb3c2da45c99bbe) (w 0x177e281872c8bb3 0x1ee43d98aff0e95 0x1ee22f6c7630cfe 0x17ce2e383a30ff6)) (q (w 0x17de5f7820918b9 0x3174104884d0775 0x3812319c7150446 0x247c3f58c5d0b8e) (w 0x17642b6863316da 0xdf438a870b17de 0x2edc30085bb1142 0x1d02319c2cf091e))) (q (q (w 0x171c1d18b9311f6 0x317469883ba8cbb 0x26c48f826f0cba 0x116c2888415047e) (w 0x1c5431988e50abe 0x2edc2b6870b06fa 0x7645f782cf091e 0x16ec45081d10396)) (q (w 0x180420f437d8c02 0x1a544e7801e8777 0x14642d5887b0e62 0x19a426f83570c16) (w 0xb3c2ec856d06fa 0x72c0ec8437091e 0x72e16485bb0776 0x14fc3ec87dd0fc1)))) (q (q (q (w 0x238c62e88110a82 0xe5c1d28b5083b3 0x21ec0ec87e686fb 0x331c3a541d98446) (w 0x76437d83a58ec6 0x33641ec8998882b 0x1a6434a82ff0b56 0xe942398d9f0882)) (q (w 0xe960ec8223082a 0x1ecc3b689450ea9 0x1d2a0ecc1d9074a 0xe9624287631972) (w 0xe943dc8ce70939 0x160c0ec83970796 0x21ec3fd41d99312 0xb245f787b90d62))) (q (q (w 0xe962b682cf091e 0x150c35384a71021 0x1aa44cc86ab0a82 0x1a5435585ab044e) (w 0x171c4c4858315ae 0x105c1cb441588e6 0xb245f781d9082a 0x1764167848f0396)) (q (w 0x247a20ac56d074a 0xfbc4878b6d12b2 0x6441cb837d16a2 0x2db42b0437d8ef6) (w 0xdf43d988e31022 0x171c20a87310b56 0xb245f781d9074a 0x123c0e589890b1a))))) (q (q (q (q (w 0x72e2b685d9059e 0x1ee402985530ee5 0x10ac21f86fb0fce 0x1f920eccbef1082) (w 0x7621bec7df12ea 0x2fbc2b041d98396 0x10ac27c43a58856 0xd5c51943ef97de)) (q (w 0x10641de88ae882b 0x105e45183df12ce 0x15ea20fc0eb0855 0x10ac25988ab0b9e) (w 0xacc15a826f033e 0xb52159c5c10b3e 0x8a419642d58442 0x116e00f87e68453))) (q (q (w 0x1ab408b84b3043d 0x12f441d88c7055a 0x1aaa10fc86101c2 0x107c1d7448582ae) (w 0x57c2d587b301d6 0x1e2c242821f0e76 0x8a440b441f85ee 0x8a606e83191d36)) (q (w 0x107c22d85370e76 0xbdc3aa821f0632 0x1eca18cc2210f16 0x8a416e87fb01d6) (w 0x16ac18d83190d56 0x137c54083308453 0xd8c73d81b90416 0x13438f808d16e6)))) (q (q (q (w 0xc6c16b878b0452 0xa4430422985ee 0xbdc3c582290e76 0x173418d83ae8453) (w 0x176c32442dd8b46 0xa42b782dd0633 0xbdc3c5873b0102 0x8432642298452)) (q (w 0x10d421e8047021a 0x168c38b81470286 0x39a16ec05907fe 0xbcc5ab8def045e) (w 0x37438b431b85e2 0xea65f783a88663 0x91c3a482f71675 0x18041968cb90652))) (q (q (w 0x1ea41d58bef0eee 0x7bc10b8650865b 0x85e19680f381e6 0x1282196c32d0ec1) (w 0x2cbc10b832d1252 0x2fbc3b08d610ada 0x85e24880af059a 0x2184184830b0831)) (q (w 0x130414d432d8c02 0x3a7429683cd044e 0xf2c1b581cb0a6a 0x10dc5d08b9d173e) (w 0x23440b2886b0936 0x16423984910b8e 0x110465c869882cb 0x180433482ad1b3e)))))) (q (q (q (q (q (w 0xa6e12c8562844f 0x15040268d9b0a62 0x178a1b5cbef0a92 0xdac0268d9b0762) (w 0x2fbc30085490a82 0x1064113844b0752 0x18045cf82c50396 0xef41fc42278922)) (q (w 0x1d7c41485e306d7 0xebe0c881970c02 0x18042f183bd15e5 0x2fbc19443cd83de) (w 0x1cc0818360883f 0x2ac222dc50313b6 0x7cc26e448597de 0x2fbc0a244918616))) (q (q (w 0x11a40568a7a828b 0x11ec2f3847b12be 0x13403e807b0286 0x1cc51c82471266) (w 0x1f9c6ac8537028a 0x1e8c36684fd0df2 0x2fbc25740ad97de 0x13063e88e60895f)) (q (w 0x239a066c03b0199 0x114c1f644dd81d6 0x144629b8c5c88a7 0x28a2afcbef1339) (w 0xf9c12480a50076 0xf3e22983ce8077 0x133c2928a570ed9 0x54a229c6ab17de)))) (q (q (q (w 0x114c00a83cf879e 0x15865f7899088a7 0x5ac0a585250d56 0x114e24784cf08a6) (w 0xbdc17f88610ea9 0x15b63b68015000e 0xca65f783290ed9 0xca21e7c16b079d)) (q (w 0xca63b6875505fe 0x111c0b6810f0fc9 0x1e8c30887170d0e 0x5406880df0d56) (w 0x123c040804d0eda 0x111e5f784530652 0x2b1c185818905e9 0x1c47383190bb6))) (q (q (w 0x15ee1438117002a 0x33406284070265 0x1f9452e86ab018e 0x1844343816d021e) (w 0x1e8c00a83ff088e 0x123c040804d0eda 0x114c1948117050e 0xc9a063c7e717de)) (q (w 0x55c3558e6f002a 0x31e247876d018e 0xffc0638d250e75 0x54a066c7a308a6) (w 0x33400a8133891e 0x20c20a9c16b019b 0x176c22d416b891e 0x1d5413a89de850f))))) (q (q (q (q (w 0xe1431d43298b4a 0x1dc30d888508f2 0xa1c28181110fb6 0x1f0437c80a914f2) (w 0x1345f780590f46 0x111421d83291936 0x1db40b686870e2e 0x1cec06e80cd0296)) (q (w 0x1aac3d18453018e 0x1de3f38bef02a6 0x2fbc03b8d5d0285 0x1a1c1398cc0818f) (w 0x1e8c063814b029e 0x31e06e80770d9a 0x1f9a066c5dd0c05 0x1dc36687a3181a))) (q (q (w 0x52c4ec873a8287 0xd220a9cbef0946 0xa2c06f837510fa 0x10b464f804d02a6) (w 0x1a1c0a587e70a6e 0x1e8c00a831f0946 0x50c03b8d5d0d9a 0x350a0a9c48f17de)) (q (w 0x21f43e84329829e 0xa5462e804d06ea 0x133c3aa898d0fce 0x1db4194828b01be) (w 0x123c18f8687029e 0x540a984551a82 0x50c03b86cd0f46 0x12643ed404d97de)))) (q (q (q (w 0x1db46ac87e70bea 0x11b46ae87a306ea 0x1dc0a1804d0a22 0x10b43f3404d97de) (w 0x1b343d1829f009a 0x1e8a026c48f00ee 0x1dc35586cd119a 0x1db2026c04d17de)) (q (w 0x2fbc02687b319ea 0x2fbc0af822a80ef 0x1f9c2b68d58829f 0x1db203bc0770eda) (w 0x54e3d9873b1942 0x8d203bc077009a 0x2fbc0a3423597de 0x5265f78148828f))) (q (q (w 0xada15acbef0569 0x2fbc4cc42b797de 0xca65f78996863f 0xa621a4cbef1795) (w 0x164311429997de 0x10b602c8884870b 0x186a21dc0590c8d 0x16430e444580b2)) (q (w 0x114e5f78bbc888f 0x11f222dcbef0e49 0x164310447d80b2 0x14465f787e28947) (w 0x343a29bcbef1385 0x2fbc3fd456d97de 0x17365f7881a8b3f 0x154a15ccbef0571))))))) (q (q (q (q (w 0x2fbc43c455397de 0x17665f786148b9f 0x327a2eecbef15d9 0x16474045e397de) (w 0x17165f785c48c17 0x7c2115cbef0455 0x2fbc47141f197de 0xc965f783248c2b)) (q (w 0x163a246c0590919 0x2fbc484458f97de 0xd4e5f783528c37 0x245230ecbef11f9) (w 0x2fbc312462197de 0x18965f7898a8c47 0xc3a27ccbef09f1 0x2fbc329430f97de))) (q (q (w 0x164055463380b2 0x2ae5f7865680b3 0x17ca1a3cbef068d 0x2fbc1be45f397de) (w 0xace5f782b286fb 0xb7216acbef05a9 0xcd403f42dd97de 0x191e0688608866b)) (q (w 0x2b201bc1bf006d 0x22c32d40ad9aba 0xd862ed8360837f 0xab2324c3071889) (w 0x16744df42ad897a 0x4ee0cb813a8c9b 0x124220bc601082d 0x16743074491832e)))) (w 0xc1f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312467073967462432332836933853198),(1,8486502173637977514081),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,1728663),(14,1085468127255675049),(15,563015380470546464),(17,98531808248163711540985928),(18,136904701649097),(19,8486502164842085818465),(20,12550856839),(22,100615112966208),(23,9187564043225642967215),(24,648567827518980118),(26,619041052373286498892597911634),(27,4665444488107986224187216522969223),(28,1013397887357427847),(29,68009235410685752694153358),(30,131948912320545),(34,74962071659600253641867378),(37,4501523517971802218507),(38,131956496031856),(39,66497856892333821558685842),(40,563016481593163831),(41,136354475245657),(42,1499259),(43,1040432126954569774),(44,136128400828878986717133758597675522015238),(46,1117015858259427360),(47,12483526717),(48,1116995523670524024),(50,9187482954240879911051),(51,122058072883233),(54,16711606407),(55,1116976275169738774),(56,123157584338977),(59,1080944732324888602),(63,842273747041992818),(64,1080966727188471920),(67,14161649810),(71,63173310847859545213141137),(72,122060623421575),(73,131956428636193),(75,100065826226209),(76,15704440942),(77,1099004767009914994),(78,75566534713555195119648906),(80,6863013050369096867955),(83,702623668639113244),(85,788221198617280534),(86,72544219988851293713604640),(87,123160269013145),(89,66497856892333821558620298),(91,126451823632416),(92,1117021912754937976),(94,68010268680583500262817949),(95,842266599142613106),(97,9150593933404841861224),(99,8855450546118566215735),(102,128657760141427),(103,534854175943384603354314457224),(114,12215058583),(115,98968060395688),(117,15772426354),(118,123709823844560),(120,98967926169768),(121,75264303281179430829269106),(123,131957099716698),(124,127006680727726),(125,10469720097),(127,1058468520529404079),(128,12214255649),(130,702624767815409719),(133,49482385825851),(135,75263934305749616066535569),(138,8228090128972100378763),(142,66497783078335928956305556),(143,83571205693472),(144,116561924391106),(145,614091105900306089425726095528),(146,69517404051404735983771680),(147,8855446063958139985952),(148,1013409982253522998),(149,131953878827120),(150,100059517992992),(151,619038331810635589948493840498),(152,56826191963904516446953612),(153,1013428676434591901),(154,1085466478256726191),(155,1080992565644091446),(157,8117508744270864162960),(158,7859263322892843270280),(160,69517846773262505013010464),(161,1080987615492989040),(162,2147696654),(163,2147663886),(164,1745010702),(166,12483739702),(167,563003285842698299),(169,1080987068085960730),(170,15101026418),(174,8264798949741574537249),(176,292766414593564689),(177,563003285641371677),(178,4746655842957007361353084870336603),(179,1008886590141939745),(181,123709823385745),(183,1121520016837673154),(184,1053944579668435079),(185,1008886590477484065),(188,122058878337168),(189,262473513392659557448776220682),(190,549504033443430435),(192,1040448075846967490),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,9224214304554571063450),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(202,1116994970223124502),(204,1053968771675185248),(205,9187564044874642194626),(206,107214464712872),(208,8892389092256384262289),(211,1765467133854670854),(212,70729023460508926341406892),(213,96768768680071),(215,131953543487632),(217,136904701403248),(221,1121496923335000208),(222,8523413684433464967302),(223,8855225365589321105520),(224,10470162465),(225,1035927981128999046),(226,30238314774542),(228,619039843484436965496116863146),(229,136904164319346),(230,1121515617918664857),(235,1116976278525599832),(236,326709956706789561201977851018574843043872),(237,1121520015293784209),(239,132506252411040),(240,8855274860649296289824),(241,75263934305757315601023136),(243,1126024162059640946),(244,63227824750614),(246,126451421405274),(248,102264782946336),(250,126456051982451),(255,837765199746654346),(256,1053937981860438154),(257,1053944578930204810),(258,1053944579064422538),(260,1080990366889271354),(264,16846266539),(267,75263860338606793057640538),(268,842273747243212914),(270,999899734335512715),(271,571986937988915041979329618034),(273,1523835),(274,12483215470),(275,313096833509703219939746083667195493818400),(276,39881525573202948886614776446089347104),(277,563003285842649120),(279,9224214309501433757843),(280,495422350444281870),(281,127005874454574),(282,495421800352890894),(292,1013416580665778321),(293,4464621008333423632416),(296,62125561430033),(301,810745251450986635),(305,5071216488996134202950719307579542),(307,1116976278525190177),(308,8855473044321735016470),(309,4612231017210325721143),(313,119304729878550),(315,6641625099886482169889),(316,74962034905765480810938520),(317,1035930730847658123),(318,72846082666534655126831298),(319,100617462112370),(321,102816485367922),(322,127008761110663),(323,1058448728513765408),(324,102816619585650),(325,100617327632498),(326,102816350888050),(327,132505379938498),(328,581899223236755724923204321394),(329,9187564043223831101620),(330,4612095881731566329888),(331,1080990369439408224),(332,8892393607397393309728),(333,1085497266528444589),(335,1277985),(342,124257364795506),(344,64874877435942),(345,8522949771336083759126),(346,64874877337622),(347,531454995955236886),(348,67078330392679),(350,810744701695393960),(351,842273747646120104),(362,1080990362594361391),(364,2393609092689340831520927024373787),(365,1035883995898552411),(366,34760380886610819437297686),(367,36876480542149558088843290),(368,9187491980132570366109),(370,100612898152512),(372,123160268832832),(384,4612231017210325721117),(385,14899765390),(386,67102946874344402356150414),(387,16846184635),(390,37783433350432045056516122),(391,1117024664687632448),(392,621516630368206037592755945606),(394,5050916748228279694518374927654944),(395,35738154885145),(396,581890458303198084178522620038),(397,41542310121263707962793300534238494854),(398,4353949547791886106646),(399,563014831990120539),(400,644071375254183978),(401,8188182583),(402,9150287690829002579996),(403,8302034738949739716753),(404,68727597850734),(405,1116995523670302840),(406,552179897323437446788677681266),(407,1085494515534733454),(408,63228026224695),(409,562081301574764766021884788850),(410,842273747042017394),(411,1080964527627829306),(416,1058467972182581387),(417,1117024662070820966),(419,71032915140395265203372058),(420,563017031751745646),(421,6899906541266771706006),(422,842273747176202390),(424,74962293200719308377424070),(425,36876702141798912486809632),(426,98967590625448),(428,999913480244043915),(429,1085468127255666827),(430,194621209362531),(432,1058448728514576526),(434,9224457533571145769130),(437,596758131555617846228917018792),(438,6936818041063652671602),(439,1085497268072366281),(441,1040434330004938867),(442,15772401778),(443,136903225057395),(444,9150666051479267565703),(445,136900741783705),(446,9150666053121555234934),(447,1035949424625729650),(448,1058472919313989746),(450,1841990940500246534),(451,58829979664395),(452,1117024664487215270),(454,1080993118353318063),(456,128656552321162),(457,53331817324569),(458,4501442453181932240922),(459,136905372598441),(461,999913479774527633),(465,10201554968),(466,1080992568462721120),(467,83572547919905),(468,68727396483163),(469,9187532513623359103009),(470,8264952087524081336353),(471,71032878409032306189525056),(477,1099002568859394162),(486,1085496717779263661),(487,1013431974969450649),(489,4543804506497413293108400376414352),(491,132506654679185),(492,309521886228307428464094838833),(494,1116958686003789846),(495,1058470170803527855),(496,9187564043223227007144),(497,481920898216353809),(501,56524034363528949110284430),(502,1013431425616593053),(503,136355146809454),(504,7986896960),(505,123707273224246),(506,123155503128600),(508,72846451475293346767110286),(510,563003285842837563),(512,8855279428574112505910),(513,7718092819),(514,117112149532786),(515,14832787571),(516,14228807826),(517,14161166451),(518,810744151738220686),(519,160629894423112259761890745613325424476166),(520,9224493557421100908658),(521,37783101309056312618262587),(522,13355384887),(523,8670987650767372279922),(524,1125998874433224818),(527,4362567712),(533,1917051),(534,1747451636638908488),(540,72540936247717693487439904),(541,1837523629186318408),(546,1751918947952836614),(547,1769933346462318598),(549,1035951069798907993),(550,8892344075502973329561),(552,75567051222393106338218098),(553,68727396507755),(555,6973711529761297465501),(556,9187564045425673248962),(557,7718420587),(559,9224389950988023382130),(561,136904701657289),(562,8264979065136010756118),(570,1058448728716075162),(574,15053106169082507141192),(576,4612231017210728382493),(577,9187564043226314047631),(578,50029926785038),(579,102265050890273),(580,15034196124),(581,1116958682648125499),(582,14315123814493904920648),(584,8670811987840976789619),(586,14966554688),(587,116562259886225),(588,309521886154502435021900972058),(589,53332488618016),(590,53332220182560),(592,8671005642625155195053),(593,1823983689890152463),(595,8855495628299160641650),(596,75263934305752916883120273),(599,7718396007),(600,1008889883777048600),(601,129208120270962),(602,8670987650766634082474),(603,15436898419),(604,15705333875),(606,16845856882),(607,1117024664016519257),(608,1080992568865407094),(609,98967590600871),(610,8301908627715014205585),(611,9187564045425069105346),(612,1013431426153185422),(614,5070902016860869279157476447936550),(615,14899699826),(622,1080987617304920175),(626,128658296397888),(629,8892389116445841547433),(630,8671010148973494280327),(631,1103511113872875695),(632,134702188298408),(633,8264659307362907324438),(634,9596829722),(635,75264524642107217510154355),(636,136351656657006),(637,1117024664621220008),(639,1008928922346332303),(640,309520677413186298173245317202),(641,3691249678),(643,7785444843393597464690),(644,9224214310602019102867),(645,810745251450986638),(646,7489927593560938135594),(647,72846082666528056580374688),(648,7718395951),(650,119309226369078),(651,1085491218274787473),(652,123160268562496),(653,1085491220154237070),(655,75264524615086170843922592),(656,9224430507025579278504),(657,9150593952644885774368),(658,131953878499355),(659,1085494518957334697),(661,1067421839351775292),(665,9150643533480057020530),(666,75264524642104469267742834),(667,53332421091350),(668,119303521927200),(669,72846414527759804796338321),(670,131957301805228),(677,1126003273486229651),(679,1040432131384664214),(680,1053964371884335246),(681,36876591438807675395645472),(682,792729753093406746),(684,1085496717779378349),(686,4362567728),(687,66524816048160),(688,2147696665),(691,1008906380277301344),(692,75564763501818758222503968),(694,3288653839),(695,8855279414832968810608),(696,131948845260890),(698,134705409581170),(699,70730646949638243274047622),(700,1126034062429536370),(701,594267742891341559500085813359),(702,1126034061355532402),(703,1099002567986659442),(704,1126024165750882418),(707,16175079619),(708,554662425350182837343914950792),(709,123709084401680),(710,136905641074802),(711,53199192954926677344215062),(712,10201727009),(714,134704402956403),(715,9224489053819258683506),(717,1008908577555087385),(719,64877696344089),(726,126453501706273),(727,545000433883349080),(728,596755109204197839506362335377),(729,66528373276760),(730,14966521889),(731,8633913992245169733770),(732,75264524655623515695079595),(734,8523238035801190350995),(738,68727396458543),(740,13087473697),(741,8191178623677325320289),(742,67078330368103),(743,7718420571),(744,136355146915950),(745,9596829718),(747,16846250098),(748,62126769537056),(750,69823804542535991254466582),(751,107214597783566),(752,1080966174814715969),(753,25840670949393),(754,4612235521360111829052),(755,563017030879117372),(756,8264983604474263158880),(757,619042866094201461242951229610),(758,1080987068354658400),(759,72845971922998924680749198),(760,914297802283778139),(761,1008889887670059099),(763,8855473085557649621050),(765,842273745968218226),(766,11677851755),(767,9664471073),(770,4612203968122623287322),(771,35738154917920),(772,2147696662),(773,1837523630058840140),(774,10402136086),(775,4612235524110098907227),(776,35737282281489),(777,508960090112991264),(778,67078129066031),(779,1004405533186727961),(780,100067437764751),(781,1116992771334234222),(782,67077927714919),(783,122059750948879),(784,7919788142),(785,942190),(786,11677884523),(787,619044979943412782976386547826),(788,1116994970424639603),(789,1117015865373171770),(790,3187015),(791,1040453573673099399),(792,1085463728604979342),(793,20273181392038444674110410491867447328),(794,6863013045421294633075),(795,96768768712843),(796,1085496714558021798),(797,63228093358154),(798,1035908187906162790),(799,9187564043223428399276),(800,1085496168627806416),(801,549502383840256055),(802,1067475171437813958),(803,10133700634),(804,1022419931495760042),(805,1116978477548363808),(806,66525151551513),(807,3651259630811455218102576257654844),(810,4362469408),(812,64878904459323),(813,1080944184179867760),(816,1116972981198831736),(818,1053922586415644778),(820,15705358563),(823,9150670550679036493991),(832,91817140215858),(833,7158178972145177116786),(836,292766965087731744),(837,136347428741184),(840,684627416971264024),(841,1121528813870399686),(850,1017928977057505394),(854,842273746773524594),(857,1067475719784079514),(859,9187564043225643262066),(864,1058473471284658290),(867,67078129041467),(871,1126024165952209010),(874,56524034345510701504708722),(875,563009333156601885),(877,819735405792378934),(879,837749804301860922),(881,80273610948672),(883,544971292731129894),(885,80273610948698),(887,1008886590141939808),(888,436899195996561422),(889,6862625694617493258272),(890,8191291227412979114123),(891,6936818045460558168178),(893,563003285842886688),(894,6899906537418346700947),(899,98967590600828),(900,123158389735457),(902,1121520564580032626),(904,309521886523473348041890078779),(907,63228026224662),(908,15436013683),(909,75564763627949240576204915),(911,58639839069350577887559794),(912,1117016964952678514),(939,846779546565165170),(947,138003944398963),(951,137455598067826),(966,1098993770350174322),(967,1121511768487010418),(978,8670816494190054449266),(986,9224493557419087405170),(994,7919788133),(995,1126024163603136626),(1000,131957100691567),(1002,68727396483131),(1006,9187537021625127215218),(1012,436899747497205792),(1016,1035906536960811024),(1018,16643973235),(1019,131956831797359),(1020,67705158993108058100850720),(1022,9150621011627119288416),(1023,73752813929218680074698866),(1026,1044962122311000233),(1027,126458401448087),(1028,130304208887976),(1029,1008908577555570715),(1030,1017936124017287282),(1031,102266795638811),(1033,126456320278555),(1034,66498779238544706291048588),(1035,35736275566606),(1036,1058472919582482546),(1038,64876689539127),(1039,1053964371884097674),(1041,128657893843040),(1043,1058448728514674830),(1044,131956831281216),(1045,9187564045425673109709),(1046,436899195996561463),(1047,100617260548135),(1049,15033983009),(1050,15704998011),(1051,9150287688078612422688),(1052,16644882551),(1054,136354877857907),(1055,8486322025807343861928),(1056,16644489335),(1057,136354878374007),(1058,481917598943272974),(1059,1080962878159519856),(1060,12483256435),(1061,1013431975237787790),(1062,50031738937376),(1063,74962293200719307437859016),(1064,1058449279075868826),(1065,53330005139470),(1066,136351656632435),(1067,8486398574354611904646),(1068,15033565217),(1070,1044962122311065775),(1072,58639839069354975934070898),(1073,436884902009765920),(1076,1126007121710071922),(1077,53332488683552),(1078,128649974784093),(1080,707150362641645626),(1081,80273610948732),(1082,5030609577711838081359729759944854),(1083,16644014199),(1085,12214829175),(1086,1040432131183337622),(1087,1117015865104736310),(1088,136354475204704),(1089,563016481593065532),(1091,136351925067834),(1092,8486344547104082747565),(1093,8892344075500490194977),(1094,8228090126223656927371),(1096,1085496717980688557),(1099,1058448729051619497),(1100,75564800543959236167942259),(1101,35737819283481),(1102,136905372278929),(1104,137455329632370),(1105,1017936123883069554),(1106,2048225),(1107,35738087587869),(1108,1085495065290580110),(1109,1058473471284396146),(1110,4612235520809952845850),(1111,1058448728514699406),(1112,1085494517078286505),(1113,126457260597382),(1114,131956831969391),(1115,1040455772025577647),(1116,128101225775220),(1117,1044962120432017583),(1118,1040432130981970062),(1120,126451555549267),(1122,100063276367942),(1123,846779546565034098),(1124,1121528813870391469),(1125,15503745190),(1127,8634112177563386011744),(1128,1040454674191671360),(1129,1007731),(1130,75564763627946491797192819),(1131,102816149790859),(1132,495422350444249102),(1133,1058470171004756141),(1134,70729097265501268822294642),(1135,549504032906371119),(1136,1058472916428152946),(1139,131957100232815),(1140,581890458266250536891381235826),(1141,4362289177),(1142,1053965465556877359),(1143,1053965469784858720),(1144,15033663581),(1145,1126029113016426669),(1148,14899871939),(1151,132506856063145),(1152,517946946456313882),(1153,5608247097605243535384),(1154,123160268111919),(1155,114905475416096),(1158,1126003273486385203),(1160,137451504312474),(1161,1121528813870252205),(1163,1035949973643051142),(1164,4612194984015327404091),(1165,136354474967129),(1166,66497856869814173953056908),(1167,1425454),(1168,1058442131310518414),(1169,126458870415393),(1170,85768417288256),(1171,1035891143059636246),(1175,8892339572451222691985),(1176,1085496717711909003),(1178,114905475383328),(1179,103915594293390),(1180,96218677321870),(1181,819708464401399840),(1182,1085497268072161425),(1183,8597218666330316988586),(1184,132506252443864),(1185,8597025012095827361942),(1187,40047212594591781869676308257458757774),(1189,128649974472752),(1190,14564352115),(1191,132506655146185),(1192,9187316312807323148346),(1194,1008889889079107600),(1195,63228026224665),(1198,132506990682288),(1199,68725584314397),(1201,16644415640),(1202,837728358858350635),(1204,75566719221522278862897286),(1205,819705164255944736),(1206,75567051289957547115929773),(1207,132506252296390),(1208,100066027634720),(1209,136354475212893),(1211,1053925883809448025),(1212,4543695556892443121413238981492870),(1213,1085496168627437740),(1214,594281949282255947001534054489),(1215,702628070041321532),(1219,1085490669525139472),(1220,136905573990569),(1231,549504033309073455),(1233,1121528813870252208),(1234,50031738748950),(1238,563003285842771994),(1239,122059750596747),(1244,128656552321165),(1245,1053928081825947675),(1246,1126002723126591515),(1248,83021047464006),(1250,15704481907),(1253,64877092192311),(1254,114907086069792),(1256,50583642456123),(1258,1035949974046195912),(1261,3691249690),(1263,64874877435926),(1264,1085494518957400233),(1266,7919296562),(1268,4612231007314720849945),(1271,995362595576438813),(1277,4462635249165255837419295248351370),(1278,4612235507614068727858),(1283,8486502187386436911298),(1284,7718002743),(1285,1126032413766205645),(1287,1080966173069672495),(1290,1085496168627699915),(1291,1085463728873414798),(1292,127008761045127),(1294,127008761110697),(1295,1121523315976364201),(1298,35188331773966),(1300,1121530463808970968),(1303,436899747295928352),(1305,5906153527),(1307,63228093358106),(1310,9261387053816064991401),(1311,562985691509030944),(1313,50031470313501),(1316,1053964372555694278),(1317,50031738748942),(1319,1085496168627699916),(1325,517964540790063178),(1329,10201284631),(1330,4612231017210325770269),(1332,102262836715584),(1335,68727597850649),(1336,616564265231199967617458257975),(1338,837768498281513018),(1344,10402324512),(1346,436899197540114461),(1348,9039909001651069100186),(1350,123157785567328),(1351,1058448728514699409),(1352,842258351462817825),(1353,1818747),(1358,1022419930287661190),(1361,15772401851),(1362,8855495625551522644155),(1365,12483518599),(1366,1126002723327918234),(1367,75264524556531677361733805),(1370,136905372786883),(1371,1121520013012050065),(1372,1121528812863561843),(1373,126456320417824),(1374,549472143847800861),(1375,819740898450972726),(1377,4543804506496269513908288044007562),(1383,12214550551),(1390,9224214307853508649130),(1393,63228026224710),(1394,1035949974650224842),(1395,75566534713553545852207242),(1401,1085463729074946190),(1402,123155772473377),(1412,72543814318143399229784206),(1413,8855495625550381531290),(1416,1085496167956553870),(1417,1121528813870399654),(1419,128657693171850),(1420,128108541304966),(1423,8633913992245639692430),(1424,563014832191553595),(1427,5906251831),(1430,12214788186),(1431,98967590600794),(1433,4612235520810356006938),(1434,56826413423925238221193362),(1436,619028659481759488578413715599),(1438,98967590600768),(1440,1004405533187612826),(1443,1040432129505370247),(1446,137451504312490),(1447,11745444009),(1450,6862977020473640075402),(1451,9224214306203972616334),(1455,9187577554024525258919),(1456,136354475212833),(1457,4612194978517701885969),(1460,1116994970222592022),(1464,72846340763301508094984358),(1465,127005405601927),(1467,9261310487122358526118),(1469,1062978720112394410),(1470,9224457533572756398253),(1471,1067480117562171565),(1474,72845455256526777952116878),(1480,1121523315976298665),(1484,123708615549073),(1485,1117024664621293736),(1487,136354475475033),(1488,1053965468308422745),(1490,96768768655499),(1493,1053964372085424266),(1494,1053944579600900150),(1499,123159866613912),(1500,136905372827849),(1501,107212048482320),(1503,4612235521359776063548),(1504,4058576456583313965070),(1506,62126769430560),(1515,9261323982526869790862),(1517,1040455772763635855),(1518,75264524655623515695136942),(1519,581900129672843494267743715462),(1520,67103057473724805773148186),(1523,9150666051479267508390),(1524,1085494515534741673),(1525,549502382565310490),(1526,9224453029973129003178),(1528,1116991675178483832),(1529,1058472371168862347),(1530,9187564045425672847533),(1531,8264573726324194410528),(1533,1126029114626924683),(1536,8634013085732770529418),(1542,68727195000861),(1543,8264965602721278402656),(1544,8892109854235006476430),(1545,124806650757288),(1546,74962256293718160435437736),(1556,6899906541816393212058),(1558,10201784459),(1559,7158142941151282643090),(1560,126452159619183),(1561,544998782937538582),(1563,914297802283769882),(1564,131956831387759),(1566,111608148492379),(1568,9224453029973129044138),(1571,136904432869548),(1572,810742502202212376),(1573,1053941280395296874),(1574,9224218816400804126867),(1576,563016480385097760),(1577,549472143847800858),(1578,128658296397871),(1579,842269349196734606),(1584,63225878470678),(1585,1008905284121591904),(1588,102264782405655),(1589,12215058455),(1590,123155504037921),(1592,126456051843095),(1593,1035926881885814886),(1595,132506721845393),(1596,63225878470681),(1597,450598),(1598,1085497268139065489),(1602,1121528812326477993),(1603,554661217604986372478236524689),(1604,15033663521),(1609,544971292731113504),(1610,4612194984015730008111),(1611,1035911484024561697),(1613,35737282199569),(1617,78621188775968),(1618,75566350250608711869808815),(1624,100617126535303),(1628,68723839295520),(1638,3549773293393632533466952254095386),(1639,56826413324833400894414988),(1640,9039467613148895076444),(1643,8523413698176957669542),(1651,83571206004825),(1652,4612194960923368480800),(1653,435807790716356108556700885127),(1654,50031738748953),(1657,132506722246832),(1659,9224435015573008933037),(1660,1126029113016328365),(1661,128649974784033),(1663,563016478237351968),(1665,128657893703713),(1670,136347495702621),(1672,131948845154351),(1673,6973711533059362496566),(1674,16643973210),(1677,8228094636420488208523),(1678,1121520012742893601),(1680,1121523314097250473),(1684,100063879888922),(1685,824254950418817166),(1686,100617059377294),(1687,1062978719642509451),(1688,450610),(1690,1080992565912526906),(1691,1121528813870096557),(1693,96218610016391),(1696,136355548946544),(1698,35188331773974),(1699,9224218816400468443279),(1701,8634112134683976319087),(1703,12483526683),(1705,12483264539),(1707,79171347521552),(1714,15033122849),(1717,15033630753),(1719,1008908583326973984),(1720,32439284269085),(1721,35188331962400),(1723,4169446081556575019022),(1726,1080990362393010288),(1727,13087506465),(1728,15571148995),(1729,102265050628118),(1730,4501487472134567878682),(1732,9187564045425672822929),(1737,56523075042764573104979992),(1738,1040455770481967273),(1739,1040455771018895529),(1742,9664413729),(1743,837753100084912186),(1748,136349106495504),(1752,1008908577555087382),(1754,74961702850853658038632600),(1756,7158178974346951868550),(1757,1117024664419237999),(1759,128658296504431),(1761,1008906382290452540),(1762,9150666052579115155622),(1765,10470228001),(1766,1053968769125048378),(1767,1053968767111782428),(1768,128658296397914),(1771,584378731421104036602837344431),(1773,4612235520810356006971),(1774,837749804301860987),(1778,12483256384),(1779,806211407468380186),(1781,126456051982426),(1782,136354877857856),(1783,7158178969948368552070),(1784,8855473063568490938479),(1785,1080949679992610849),(1787,126450683093025),(1788,657601420891791393),(1789,102262836568097),(1791,1035951071812313184),(1793,75566755930359545776693421),(1796,9187564044875917402320),(1797,58639802126322834567553158),(1798,8892168412026620747834),(1799,1121528813870227632),(1800,123157785034785),(1802,8264983604474263158817),(1806,1008906378531831834),(1813,9187523502580377649304),(1814,569520126145240954462455267481),(1816,116006396297238),(1817,9187564044874977771723),(1820,78619443724310),(1839,100616857919578),(1840,8188248174),(1843,132506990280849),(1845,62870636662092568835793031),(1847,131951059927073),(1849,63228093358139),(1850,137451504312347),(1853,127005338452103),(1859,14966702233),(1861,8744815151213257777294),(1870,1080987066072694873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577935 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30a328c59d06a5 0x2b43b640c38fea 0x1f92056c08111ce 0x7f45858c470abe) (w 0x15ec18c865b0616 0x239c056856f0452 0x20415787a30f16 0x3982040c0290eda)) (q (w 0x2fcc3e840ad8b46 0x222c0e041fd8fee 0x3154730422990b2 0x178e2f1868c8af7) (w 0x372a329c83d1cc1 0x52c64481c1098a 0xc7606e831c898b 0x1b2a32bc0dd026d))) (q (q (w 0x2714730465d8a7e 0x199e41a8e608cc7 0x1872216c4450859 0x22f425b466d91a6) (w 0x7ee0fd8bfb0116 0x7cc106821f0cd1 0xb0c16385970e0e 0xa7c35883350596)) (q (w 0xa2425e879702ae 0x5543ad421f8ee6 0x19c617b841e82ab 0x554131467991ba) (w 0x65c3ad8289097a 0x19c437b41558322 0x1dcc3ad815501c2 0x1d6c390866912c6)))) (q (q (q (w 0x21f406880aa82ab 0x19a41448773036e 0x1c843b981550cf2 0x17343f641558eb6) (w 0x1c8425987d90a92 0x98e3ad815500aa 0x19e608184f5126d 0x7e417784750c4e)) (q (w 0xa2425e8263123e 0x1dca0aac1550eb6 0x191a131c2f7083e 0x189e13188c70206) (w 0x1b4247832d12f1 0x1cc03c84cf0d1a 0x189c356819f046a 0x8643d287e10bfa))) (q (q (w 0xb2c164870701e2 0x1d5c0ee8155058a 0xb5c3cb891f04c6 0x7ac33882ee8433) (w 0x55416282c90e0e 0x1dcc14484bd05ae 0x18220aac21f0432 0x15ac4ef4219820e)) (q (w 0x36fc730421f8b66 0x6dc0448630846b 0x15ae41c8e6084c7 0x39822d9c2470ca9) (w 0x20e411246279576 0xb0413f840c8c8f 0x9fe5aa8d2d0142 0x234c338c7191cc1))))) (q (q (q (q (w 0x21604286308d0f 0xac050848f1545 0x9fa015c48f06ea 0x6d40158827000a) (w 0xac2d982428143 0x1c002802d036a 0x1c4258590800f 0x2840708033091e)) (q (w 0xc9c35540078056 0x39bc0af81570f66 0xae3b6878b1be6 0x1cec050c52513b5) (w 0x126024817a81c3 0x127400d811100b1 0x3bc304885310d6 0x112400dc0d302b2))) (q (q (w 0x3be4b2876a81a7 0x3120acc549123d 0x57c3b941b5929a 0x1126609852084ff) (w 0xc0a34dc1f90379 0x18040de84e1047a 0x60c19c818710d2 0x9d42d286808d47)) (q (w 0x1abc19c84e08d5f 0x1b6c3518183030e 0x2ca357c2af0dbe 0x27440a58d7f08da) (w 0x1bac43983ff052a 0x247c0ff820f041a 0x1abc39688b70dc6 0x1b7c0c18339030e)))) (q (q (q (w 0x81440c81fe841b 0x61c10686a3116e 0x7fe0c1833b0672 0x1892106c5870f15) (w 0x19940c38339116e 0x60c0ff86d503e6 0x176c08d8188841f 0x22dc10084e103fe)) (q (w 0x83c0c181870672 0x27a42c3877a8313 0x21cc16185c90d22 0x21c45528ab50f26) (w 0x6740c4830905e2 0x176c27081b1057e 0x61c45b820f0402 0x60c1a2833b0672))) (q (q (w 0x130a0c4c1ff05ae 0x360427081eb039e 0x8320d8c339037a 0x1443c941cf8a7e) (w 0x14422981b280a3 0x19940c388a30b4a 0x1384271823d0606 0x1a6c0d881bd1b02)) (q (w 0x7fc0c18339030e 0x14643981890db6 0x39820c4cae70409 0x152433641b180aa) (w 0x6f6028863d123e 0x812100c5cf0dd5 0x1baa102c5d7097a 0x83e74386910b3e)))))) (q (q (q (q (q (w 0x1b6c0ee83210605 0xcec10281890daa 0x14431e81bd030e 0x1bba0eec183123e) (w 0x16a40ee848f041e 0x8140c486d50db6 0x60c19d8187037a 0x1dba0c4c0510c7a)) (q (w 0x18040f5819d0396 0x1b7c6ee86c6833b 0x15e415185a7033a 0xcf40c386010b02) (w 0x6240c180510c7a 0x6f60ad875e833b 0x1ddc0c1867b1496 0x674181808900e6))) (q (q (w 0x77636f81890306 0x1b542ef81bd0cf5 0xc0c039808903ba 0x6760c48183033a) (w 0x1bac43486f10059 0x352c0fc86df0bae 0x37c44b786ef0312 0xce419d8051033a)) (q (w 0x72c27841bd8306 0xf242c085790ede 0x175c0f781bd00e6 0xcf40c3819d1a96) (w 0x624028833b0672 0x376c37541878306 0x1b7c4b786ef0bea 0x352c6f8887303f2)))) (q (q (q (w 0x60c028833b0672 0x61c10081870312 0x60e2cc8e6080a3 0x1804105821305e5) (w 0x6261e8848c830f 0x247a0cec50b0485 0x44c3a141bd9176 0x2ce418d41dd8ec2)) (q (w 0x18040d681b908ae 0x81612b88588403 0x9dc69d8ceb0011 0x52c64488591bf2) (w 0x16943104009815e 0x83e30a891e8417 0x9de154829d0af9 0xa8e3ac83290eb5))) (q (q (w 0xbce36983250d99 0xada18dc0891241 0x540ae4321833e 0x198a0aec00b0022) (w 0x16dc48f432583ea 0x9140e880f08653 0x37ec54643458486 0x9fe13f87b887a3)) (q (w 0x27c05181d30081 0x27e0a886ba8083 0x1b8a063c0c70cb5 0x1a120e9c01702b6) (w 0x163404d44f182b6 0x15e62a08e608137 0x1dc22d4c089123d 0x97c48f426784ce))))) (q (q (q (q (w 0x189601481708bbf 0x182c21983670939 0x157a23ec47f08fa 0x58c3cc447f85ee) (w 0x18f636187610f52 0x14fc48f831b1741 0x19ac34f85cf0a86 0x1a8218dc6a107aa)) (q (w 0x14fc73043d58936 0x19ae67386a08cc7 0x168c335831f0d41 0x1946dc466d8d3e) (w 0x4546c98b4080cb 0x1a3c16282c91892 0x27446cf806512be 0x11cc34e8b9f00da))) (q (q (w 0x1a7c1ff866b0d42 0x262448882d08cf7 0x1a465cf84370c02 0x61c35985631d39) (w 0xf5462483cb0636 0x367c08186911512 0x1824083868f134a 0x31ac33586a108e6)) (q (w 0x2efa18dc69f0cf6 0x2e7c44e83d305ee 0x2a3c56143d58322 0x14f42a18d2f123e) (w 0x1a641ea8e9d12fa 0x108c212834f0b06 0x1a3c3488a890b2a 0xe8c3048103020e)))) (q (q (q (w 0x11cc63589a51b3e 0x19ec350869f0cd6 0xfd418d81910cda 0x8ac00f83a88637) (w 0xea630089108747 0x19ac35083a30d3d 0x150c079891e8747 0x106418a81651d3a)) (q (w 0x180416282270d32 0x19ac350869f08e6 0x17e45cf831b0396 0x213434a40f38746) (w 0x592079c69f01e6 0x89e15682270966 0xf563008e750c11 0xb42211c259123d))) (q (q (w 0x17e41138c6b07aa 0x1a840798d9f0746 0x2e7c0e5869f0cd6 0x247a079c3f50636) (w 0x1104079422783d6 0xc6c2cd80f28637 0x2d0408188ea8747 0xb14144876318c6)) (q (w 0x188c0e5831b01e6 0x1d8a212c3a3173e 0xc8a29ec2830c2e 0x109439887b90b8e) (w 0x2d02212c31b0f32 0x35ac21245958c1a 0x171e1628b9e884b 0x1e6406a8d6b1349))))))) (q (q (q (q (q (q (w 0x1652335c31b01e6 0x1b46b58c6300ca 0x1dec5cf82c90b8e 0x19ac3a580f301aa) (w 0x3541ea40658636 0x19ac3a580f30b2b 0x7cc47745c78636 0xbdc6e1466d83d6)) (q (w 0x19ee300866d1132 0x14fc48f82871741 0x247a347c7b30a86 0x74447f8c9b115e) (w 0x22741cb8955076e 0x3cc06a8b9f0d1e 0x19433d8c630e62 0xc6c212866b0e96))) (q (q (w 0x35ac18d87630b8e 0xe8e6b583a280cb 0xc6c1d1853d01e5 0x40c2b0453d80ca) (w 0x19b4168807f0b8f 0x3cc18d83a3084a 0x72c300853d0832 0x1966b58065173e)) (q (w 0x398203fc46d1ce5 0x123c03240f38b3a 0x1c5a0ebc1d700cb 0x6dc055431b80ca) (w 0xc6c53787a88747 0x23120ebc0d503ae 0x7742b0431b86ae 0x1cbc6308748884b)))) (q (q (q (w 0x3542ce81948a7b 0x552335c0551cc2 0x398416b8d15003e 0x5560eb80550cd6) (w 0x1e320cac0d50329 0xbdc2f280190b06 0x21843f68d0d0bf6 0x6541568029153a)) (q (w 0x1e4c06a85370da2 0x1d6a0cac5f50f4e 0x65406a89a513d2 0x1ea20cac1d702aa) (w 0x17ee3a485e59972 0x185a0cac425032a 0x7e427244258512 0x1254468891f066a))) (q (q (w 0x5540ca8425120a 0xde448f415583ae 0x10940aa859a832b 0x35ac0aa876303ae) (w 0x1c0400d873e82ab 0x6e03287a70f92 0x1d3406941d782aa 0x34e4d287270dba)) (q (w 0x5540eb8c6b0bf6 0x2da4069876083af 0x34e0eb815518d6 0x6c39789e90e81) (w 0x18342b441d782aa 0x1804635801b03ae 0x167a00dc15501a6 0x6c3b081551082))))) (q (q (q (q (w 0x1cc406b8db08037 0x1d8c540856881a7 0x6c3db873101a6 0xdb200dc1550c02) (w 0x35e19980d38616 0x1ae200dcd6b0035 0x5563978741181a 0x240a00dc48f0035)) (q (w 0x6c34f81d780ca 0x6c34c86a10962 0x87c218401b891e 0xcce3198ae2843f) (w 0x840238399081d 0x18240a3886b06ce 0x1e6c279879903d2 0x6a0f4c7170dd2))) (q (q (w 0x4bc1c04335858a 0xe2c1c783b90242 0x12cc40c84630676 0x7c21bcc06d0c02) (w 0x1634147438182ca 0xde41c085fa8733 0x106455d8db10036 0x3543008519066a)) (q (w 0x123c00d86230592 0x10642e38b408703 0x6c1648601066a 0xe0631183810512) (w 0x21ec207c22b003d 0x123c2d5872f0e62 0xe1423e43818702 0x1184374879b0f32)))) (q (q (q (w 0x2c402384651aa6 0x10cc01086090862 0xa245a040b1828e 0x106430481030162) (w 0xb240328601066a 0x3541c0848f0036 0x165405844258c46 0xe0424780d500ca)) (q (w 0x1ba43cd805888c3 0x159c2cf886b093a 0x51c02384330042 0x3541c084250c12) (w 0xc2c486402180ca 0x1ea40b186c31a62 0x7cc3b087990e5e 0x2c4010842b0be6))) (q (q (w 0x10641c080d500ca 0x72c21284610c02 0x86247801b0c46 0x130c00980e30c69) (w 0x16638b8748808f 0x6c03682c5008d 0x2342023c01b0592 0x362433e40b18746)) (q (w 0x326c38b8d110f42 0x2344058891f0bfa 0x58e06a801b00ca 0x37443cf8b7d0ae1) (w 0x1c5c3cf81590703 0x1943008163096e 0x123c02380d50042 0x6dc2e98344808f)))))) (q (q (q (q (q (w 0x1e840b287e082b3 0xde40ac85fd11de 0x72c30082c50832 0xf3410441598036) (w 0x15043d941639b9a 0x5960cc87af079a 0x37443cf83cd0ae1 0xb1420c816319da)) (q (w 0x56400d81cb0c02 0x53c08f416381aa 0x15243d7879f0ea2 0x5640b1891f120a) (w 0x84023848f01aa 0x3544ab853c808f 0x2ac0cf82b4823f 0x10c41fd827682b3))) (q (q (w 0x3542fc80650c02 0x84023811f02c7 0x72c168427780ca 0x11c08f82770036) (w 0x38c1a5404780ca 0x1b419a82c90026 0x1424071411f8036 0x2fd213bc60101c7)) (q (w 0xec426c84b919f2 0x20448984e70766 0x354058891f0a86 0x1b4300811f04ee) (w 0x1c5c6e840818036 0x247c2a489268163 0x18044ab838084ef 0x224462a4335896e)))) (q (q (q (w 0x47c19a891f0fee 0x840328081096e 0x11a040c48f008e 0x31ac1ea411f81fe) (w 0xf8219ac0470102 0x304c1c6434b97d2 0x34841df893886f3 0xd2e0fc834b06f2)) (q (w 0x12e45c88957165d 0x6c03283350696 0x255c33e4335808e 0x226c123824d18ee) (w 0x139c715851505d2 0x247c040801b00ca 0x255c688424d8326 0x8448f824d05d3))) (q (q (w 0x1c5c018424d80ca 0xba412683e107ae 0x6c0328335123e 0xc60408c6b0042) (w 0x84032811f0161 0x1032058c08118d6 0x47e1ef83bd115e 0x2c408f89571ba1)) (q (w 0x12dc023802100ca 0x19401882770062 0xc60408c6b0042 0xc40cb819105a1) (w 0x1062018c48f0102 0xb14036887d01c6 0x6c0e586010512 0x194718878e8103))))) (q (q (q (q (w 0x2b72058cc6b0036 0x1804446823f0d06 0x18341b640e383d6 0x9de4788a2e849b) (w 0xbdc1858dc3092a 0x31ac0588419049a 0x17e403286010102 0xc40e580470042)) (q (w 0x35429b40818036 0xcb447787a10d96 0x72c156806d0966 0x247c2a181b30bfa) (w 0x2c4168424d8036 0x842fc8081049a 0x6c01881cb008e 0xebc13b81648103))) (q (q (w 0xcfc3348419065a 0x180415682c500da 0x19600d81cb00ca 0x2c638680ff0cd1) (w 0x9640c38a810801 0x2c420c81eb107e 0x11c010860100ca 0x20400d80310396)) (q (w 0xee4072803680cb 0x1e941488043077a 0x7cc0d08bb916f6 0x58c20c85310ab2) (w 0x1e7c06a85370d92 0x31542a487830f5e 0x204032891f0fee 0x72c02380210c02)))) (q (q (q (w 0x6e247801b0062 0xd9c011862d0919 0x86435849d15c6 0x7a200dc5b50035) (w 0x2bcc48f40238b46 0xde642891e8063 0x10e24683870889 0x6c34f81d70d41)) (q (w 0x6e247801b07ea 0xaa41fc40478596 0x1032032cab51452 0x25ea040c3a916ae) (w 0x2c6273802f1152 0x1e62040c6010101 0x25b44bd41639016 0x59630084e7005e))) (q (q (w 0x90c0ebc2c301e1 0x6c0db88bd1a56 0xb1c53a424d8112 0xef42f542778036) (w 0xf3413b81f9104e 0x18ac2a942918c02 0xba62fc85f50553 0x7e41a38db91379)) (q (w 0xa4419b82e906e6 0x234430081fb0586 0x6c05781b71196 0xefc0eb88bc83f7) (w 0x217445b8cd703aa 0x6dc0fd81d78972 0x1c9a0fdc01b015e 0xa463a4862b0662)))))))) (q (q (q (q (q (q (q (w 0x10fc174c2871275 0x2bc14881f900c2 0xcb631181fb0036 0xcd639380dd00b1) (w 0x183411782190da1 0x1840f58def17e2 0x246c21f80dd0f26 0x6c057860110fe)) (q (w 0xa44293893b066f 0x2bc19684b91432 0xd1e31181fb0036 0x37410fc21f07b9) (w 0x149c19b834706cf 0x2bc19684b91432 0x17e40fd82910036 0x14fc3ef43378c46))) (q (q (w 0x195c10f84bf087e 0x7ec1968337026e 0xd120fdc6230bf2 0x44c161814500e6) (w 0x6c05781b71236 0xb1c1b58448843f 0x6c30083cd0586 0x153a196c1b71196)) (q (w 0xefc12c840d1382 0x22dc50e8cd706ae 0xcde0db832d0972 0x304c1de8b7f19ed) (w 0xb0c1638389068a 0xd1e0db801b0c02 0x12e41b5ca1d1829 0x2bc10f8337068e)))) (q (q (q (w 0x246a10fc5f90036 0x13aa19bc87f109a 0xd9c49d437384ba 0x87c2fc8367866e) (w 0x1e8a0fdc62303f6 0xcb41a3421f8ca2 0x6dc0eb801b015e 0x1c5a0ebc01b015e)) (q (w 0xa1c196c74b066e 0x3743cc801b015e 0x8bc0c743378e62 0x257c36285e90e36) (w 0x6c05786010f72 0xd1e3cc83ff0ef6 0xd1c631847f1c05 0x1dec00d80af0c02))) (q (q (w 0x14fc3d98527065a 0xcdc25c87b11432 0x1d8c0eb873101ba 0x2bc0fd87b70f32) (w 0x268a0ebc6230036 0xdcc032802f076e 0x734147882a80cb 0x6c55a8065089e)) (q (w 0x736166801a80cb 0x7ee25584d314e1 0x8fc12283bd19f1 0x12d2196c1ef0c02) (w 0xcb40fd83379882 0xffc0e68a7503de 0x19430087490e4e 0x19600d8437059e))))) (q (q (q (q (w 0x7ee47983bd126d 0x7e407f88990696 0xcd2032c60100ca 0x11c2fa806505d2) (w 0x1d2c143873080cb 0x188c0eb804700ca 0x218a032c01b015e 0xff43a040ff87b2)) (q (w 0xa1e023872f07fe 0x73459783210659 0xa1c06e8275109a 0xa1e2fc801b059e) (w 0x1e64174c84d0e61 0x75c0238065050e 0x19600d80af0c46 0x1c9c28a8165026d))) (q (q (w 0xbc24180b0850f 0xc2c4dd86088163 0xf5462581eb1132 0x2d42c443358c02) (w 0x2d0401f830b0176 0x196c4238089189a 0x183438d83a90102 0x2c469a83350a7e)) (q (w 0x2e4450c84630c02 0x19414380dd0972 0x2bc31181d7008e 0xa1c06e82730036) (w 0x188c0eb804700ca 0xc6a040c01b015e 0x59405dc4d9086e 0x2043a480f709ce)))) (q (q (q (w 0x75c02380650972 0x20600d80af0c46 0x59609b884d01ed 0x59427380bb0161) (w 0x11c03284b90102 0x188c00d80af03ae 0x19608b822e808f 0x13b40448e1506c1)) (q (w 0x2164644801b015e 0x12ac2ee4081808e 0xffc06e82750ae6 0x38441268d65012e) (w 0x17d400d80af0102 0x11c42c86230bf2 0x24bc70582008103 0x6c057809304be))) (q (q (w 0x384413a85dc8163 0x25c1ff80dd0162 0x14fc1268a191aca 0x2bc0408d030972) (w 0x322431185f90036 0x11e023883310b2 0x399c50b866f1d15 0x22412f83e9125e)) (q (w 0xaf2040c01b015e 0x25e00d82c3058e 0x6c058c2cf12a1 0xb3c1bd8e2c8177) (w 0x18ac37941658036 0x9da100c74903af 0x1c1a117c01b0586 0x25a126c01b0586)))))) (q (q (q (q (q (w 0x6a126c24d03a2 0xff411742739cbe 0x318a117c27307fe 0x8bc161809703a2) (w 0x11c25b8b7d049a 0x25e300801b015e 0x11c38c83670521 0x44c694422f812e)) (q (w 0x14a2126c3ff07fa 0x14600a833b00a2 0x2df404b82c3023d 0x6c0578047096e) (w 0xb3459740978c02 0x8bc05d82cf049a 0x2bc02384b716fa 0x35bc04b86010036))) (q (q (w 0x2d3408f4097812e 0x2bc5be809703f2 0x11c25b86010036 0x2ee163801a812f) (w 0x47e30081ef066d 0x2ec29083bd0819 0x8be300801b0586 0x234c139c7190bed)) (q (w 0x47c117824c84ef 0x2bc02384b7012e 0x11c04b82770036 0x1e7c2bc87a2849b) (w 0x234c38c824d050f 0x8bc6b78047012e 0x11c25b8097023e 0x25c1c6801b015e)))) (q (q (q (w 0x11c25b801b015e 0x1ec425787ae812f 0x36406d8384849b 0x8416e83950c16) (w 0x44c16d84668043 0xa463cf88c10ea2 0x25c4e280470ce1 0x1e8443687e8857b)) (q (w 0x374443689d085b7 0x15146e68dd107fe 0x27140238291057a 0x25c023824d012e) (w 0x19840fb80608523 0xd3406f843f0596 0xd3406880230036 0x8e00d80af0c4a))) (q (q (w 0x31344398b330eed 0x1acc10d81031c06 0x235c12083b70ac6 0x1894011825903d6) (w 0x271400d80af0c02 0x25c0238291049a 0x1f5c2a287de8047 0x3742a287388437)) (q (w 0x37444d2829198e2 0x11c04b82bd1b9a 0x964444431b8046 0x15141ea8c72866f) (w 0x10fc10d82cf066a 0xc6c00d80af066e 0x25c6e882910332 0x1c5c0118047057a))))) (q (q (q (q (w 0x8c15e8dd10522 0x1c642608097008e 0x8e04b89c5008e 0x18041178b7d023d) (w 0x11c25b801b015e 0x11c2578df6812f 0x34101422f99f6 0x285c1f48c11128e)) (q (w 0xb2c5b042038036 0xf2148c01b087e 0x2d8415c83eb0406 0xa4438b80d10596) (w 0x322442c883309fe 0x2bc04b8d651bee 0x8c0a580470036 0x25c126429191a6))) (q (q (w 0x1a1a04bc0470522 0x5940404291808e 0x2bc044892104be 0x150401e81658036) (w 0x11c14885ff1bee 0x8c11780970046 0x15040b287b2845f 0x1ebc42c82910332)) (q (w 0x11c0118097045e 0x11e28183f28047 0x1ae204bc447034d 0xc04480816587e6) (w 0x123c01141a785fe 0x840258a4a8047 0x5f43988727101e 0x12e46985a307fe)))) (q (q (q (w 0x3744ed82dd02c5 0x168c3e2817d0096 0x19ca025c3ff11a6 0x1cec3a0816396c6) (w 0x1cec2a08736845f 0xae6161801a8523 0x244c27383b71151 0xb7632e86cc857b)) (q (w 0x18dc2cb828b0319 0x96433481710ede 0x180405d8419079a 0x37c43a431b8046) (w 0x2c7c045818d0516 0x180420c832d02e2 0x6dc46582b90046 0xb1c196c01b015e))) (q (q (w 0xcd600d82cb0036 0x1d443ac82090b99 0xcd441c81b0868f 0x7bc2d985548697) (w 0xd8600d80af0fa2 0xd84292811303d9 0x18041a580bb0832 0x2bc15c831b068e)) (q (w 0x8c02a83350036 0x1dc441485cc8177 0xae418d80bb0ed2 0xcd402a801b015e) (w 0x63a05dc01b0596 0x282c50c894f0a0e 0x1804259853317f6 0x75c3a541ed8046))))))) (q (q (q (q (q (q (w 0xc6e416887e83af 0x44c18d86fb1a51 0x22c2174c2e912d6 0x335a18dc32f077e) (w 0x10640d6880503aa 0x8c30084b3023e 0x2ec17481d6823f 0x75e2fd876083ab)) (q (w 0xa442e641d583aa 0x562174c7370e7e 0x1c9c3a185ab01ba 0x10620acc01b015e) (w 0x72c30081cd057a 0x8ac3a042bd8046 0x1f9c29f87e0865f 0xcbe426832e866b))) (q (q (w 0x1ee43d885ab08a5 0x1e821a3c7310f66 0x2cb43d187a908a6 0x73408f8347065e) (w 0x56400d80af057a 0x1ffa1a5c0bb03aa 0x2024334829b0732 0x2bc12c8e2d0942)) (q (w 0x180401188690036 0x17b412b84a084b3 0xd1e00d80af068e 0x9641a3832f042d) (w 0x5641a581cd0832 0x180405d81d50396 0x125a05dc0230036 0x28e0518669025e)))) (q (q (q (w 0x1a449086370486 0xcb415c84190a16 0x2bc30080711a56 0x20cc011829f0296) (w 0x4be00d885909fe 0x321a0acc1ed0405 0x2fec0ff88e1080a 0x14cc50c880d17da)) (q (w 0x2bc01186010966 0x75600d80cb032e 0xf62ce86630079 0x157462982470b1d) (w 0x340c01e876305fe 0x2bc0ac827f03aa 0xf44419829f0296 0x44c00d885909fe))) (q (q (w 0x2d842ce8e111aca 0x2ec097810101ba 0x90c0d682d2807b 0x13fc057803d0a16) (w 0x2ec097801b10b2 0x2bc0408202807b 0x20a473040818036 0x7562ce815f02b3)) (q (w 0x15740e2856d0999 0x1ecc17f87fd0a82 0x8c30081d50ec6 0x248c08080dd16c2) (w 0x4bc01e808104fe 0xf44419829f0296 0x44c00d885909fe 0xf605d8e111aca))))) (q (q (q (q (w 0x1dc3b1846d1231 0x59c13f83ab0166 0x2dcc03489370c6e 0x47c28584191a06) (w 0x2bc30082bd039a 0x216427f829f0296 0x38446b281130036 0x8c01e81cb0176)) (q (w 0x18dc05181c28103 0x90c67580691242 0x2040e6850b0832 0x20cc27f803d0396) (w 0x2ec0a5829f10b2 0x8c00d80af0c02 0x37c04586d4807b 0xa435683450392))) (q (q (w 0x6dc15c82ad0512 0x1a6011801b0c02 0x246c43f843f106d 0x1a4478808190d6) (w 0x6c057803d053e 0x2bc27f819c8147 0x11a448d40b38036 0x10fc2d740bb90d6)) (q (w 0x15f42c180bb12e6 0xf0c1c18391010e 0x97c2ad84e310b2 0x2345b981b909be) (w 0x346c38f810306c6 0xcfc25980d70856 0x228c14180650612 0xf403488410c02)))) (q (q (q (w 0x2bc011831b0146 0x2a0436d40878036 0x39ec1b68c4d1bf2 0x45420c81eb0616) (w 0x1a4300831b010e 0x6c057803d0046 0x300427d40878146 0x2340dc84df1736)) (q (w 0xd0c68d871f06c6 0x129c26581930612 0x39ec38f40bb8046 0xd0c20c81eb0616) (w 0x2ec26580230c02 0x76410f8760823f 0x2cc42c842b06fa 0x129c05d811f035a))) (q (q (w 0x1a442080a3010e 0xf400d80af0046 0x64c06b88a2810f 0xb3404340a38046) (w 0x19e417740b38036 0x18042df85751682 0x14e40f58023053e 0xa7c19f80e309a6)) (q (w 0x180420c81eb1cf6 0x2cc47880230396 0xf4043801b015e 0x33c09e84108177) (w 0x8c00d860101d2 0x18040f380be819f 0x16ec1dd40bf8046 0x2fc0ba803f019e)))))) (q (q (q (q (q (w 0x72c300841903d6 0xf400d80af0046 0xfc27f8c56807f 0x7ac73d80bb08c6) (w 0xb2c30080b30832 0x72c00d803d015e 0x334201fc023010e 0x21cc33288a108e6)) (q (w 0x39ec38f856f10e2 0xb5c15e84a70856 0x31341b681eb022a 0x106400d80af0616) (w 0x180401e803f039a 0xfe01180870396 0x6408d834d04f5 0x13bc23a857d0182))) (q (q (w 0x65c45182830cd2 0x66011801b0c02 0xab43ab81fb0cd1 0x21e0f580230c02) (w 0x61c1098c4d0235 0x7ac043827b107e 0x6401186010832 0xab444b86688167)) (q (w 0xc4c6a340bb8046 0x180433481f9115e 0x2fe05981910032 0x3066a585d10315) (w 0x304067c28d0b2d 0x9ec300825d0356 0x35e01184170176 0x2bc0c581d10355)))) (q (q (q (w 0x2c9c17440e38036 0x2042c0849307f6 0x38c215828d0a46 0x105c06b87d10ba2) (w 0x2cc05d827b017e 0x8c300829f0032 0xfc01e801b015e 0x6c05980ae8033)) (q (w 0x8c00c81cb007a 0xc246524019807e 0x8c30088a30506 0x276c1178ace8103) (w 0x40c00482570c12 0xdb46268337107e 0x10640f5830b010e 0x640408601022a))) (q (q (w 0x6c057803d007e 0x2a7447440098046 0xcfc33488af011a 0x9743e883ee8167) (w 0x105c0e580c10356 0x2405d827b0166 0x8c01e803f0032 0x2cc067801b015e)) (q (w 0x240e580bb04f6 0x6404080230c02 0x6c057803d007e 0x180406984188013) (w 0x131452140198046 0x1cc43cc877b0d8a 0x6c057803d00d2 0x2164304403f8012))))) (q (q (q (q (w 0x40c08f8b7304be 0xc2405181cd0e3e 0x1a439880dd0ef6 0x6c057803d0046) (w 0x39ea051c03f0012 0x6463185e903d6 0xf400d80af0146 0xe9201fc03f0012)) (q (w 0x16ac01f831b094e 0x6c05780690e62 0xfe0118009007a 0x208c034c1991cc1) (w 0x2bc05f80a3882e 0x169c011803d0036 0x2fe004803f0f5e 0x20fc398820513b5))) (q (q (w 0x318c08181eb010e 0x2bc01e80810032 0x2cc05140198036 0x2fc00c80bb04f6) (w 0x8c01f87af0b4e 0x2401e801b015e 0x1ce4229873a8013 0x2624780088033)) (q (w 0xd1200dc241123d 0x107a011c1b70a9e 0x1cc011403d80be 0xfe304814501a2) (w 0x2d82040c00906e9 0x1d62043c3d101e6 0x32e43f640a38306 0x2ce2cc868b015f)))) (q (q (q (w 0x1dc439f86050fd9 0xa8c05986588177 0x55c226869e8167 0x243b0877701f6) (w 0x2ee08980ba817f 0xc0434c844d0d79 0x2fe05f8d648183 0xe0c01089870789)) (q (w 0x1f141ff8beb02fa 0x292c039807b00f2 0x2408988d30996 0x34e31586fa819f) (w 0x2f8206bc43f1c39 0x1cc4e680e38012 0x35c19887311496 0x1d2a06bc3ff0226))) (q (q (w 0x31a461940d381a6 0x1aec06983cf0d2e 0x1d643a383ff12be 0x1dc2074c75b0012) (w 0xfa42f140af815e 0x3440718023123e 0x292c628871700e6 0x4561ff8113087e)) (q (w 0x1ac4226805f0c0d 0x2465c87b90f2e 0x1d8c06087728237 0x158408a811b0ebe) (w 0x306004811311a6 0x4563b58cb90fc1 0x2be07480c1015d 0x44c06b81a71a51))))))))) (q (q (q (q (q (q (q (q (w 0x2bc07480bb12d6 0xfa40bc40af91a6 0x1122060c00911f2 0x341c7845f1032) (w 0x1b0206bc5d70966 0x1b3c090835f09d2 0x1dbc06b80450516 0x175c4f082851416)) (q (w 0xa2c0c240458966 0x344123887d174a 0x35e0db80ab0caa 0x171448f40e982e2) (w 0x1d6c3a9888701d2 0x3a605780450e86 0x8840b880d70465 0x32e443b88de81af))) (q (q (w 0x35606a86988237 0x8ac3b189a50a2e 0x46c03c87730cee 0x35c48f81151496) (w 0x2bc022822301d2 0xce445b80c081af 0xa6206bc0d7067e 0x3ac06940e9873e)) (q (w 0x25bc0748a488237 0x1a5a074c00907ca 0xd5c6c1844d0c9a 0x37408d80d301d2) (w 0x1d0c3ac875b0e4e 0x2be00480d7015e 0x25ac0898cb91a51 0xc0a057c0af01ae)))) (q (q (q (w 0x2405787471946 0x34e2c2852a815f 0x1d82057c0af03ad 0x113434b40d78bca) (w 0x30a074c0091c22 0x14c41308c7d09c6 0x24c40b382c30026 0x35ac16383e90c5e)) (q (w 0x340a061c00916c2 0x9fc17f80c31b0a 0x24f2061c263123e 0x1ac46da82ff01a6) (w 0x44c061844d04ce 0x2fc0a5815701d2 0x19c11483e911f2 0x30e00488d3015e))) (q (q (w 0x28da069cb330ec5 0x1dcc06984a508da 0x52c46980c303ba 0x2bc11483e9017e) (w 0xc3468140c38012 0x9e2069c91f04fe 0x44c02280d3089a 0x2fc0a5815701d2)) (q (w 0x98c03383e911f2 0x2bc02a80c30452 0x11343b1411b8012 0xd5c1c1806f135a) (w 0x1cc09f83c7078a 0x1dcc3b585470002 0x46c0ee8743008a 0x19c131891f0186))))) (q (q (q (q (w 0x23e405f84cb055e 0x24057822907d2 0x2d84135827e8003 0x1fc34b40459c22) (w 0x55c0228517094a 0xfa447c80bf0296 0x2bc00081010452 0x1cc0a440458012)) (q (w 0x7745f58383078a 0xfa405f88d3008a 0x408080dd0452 0x14ea022c009015e) (w 0x34c044825f170a 0x88c1f4814b0102 0x145c13c406f853e 0x241f488f901d6))) (q (q (w 0x44c000806e80ff 0x8a4022807f1c22 0x2405780bf0296 0x105430f81c480df) (w 0x44c0378763087e 0x11403f8e1116c2 0xfa4000810101ba 0x2bc0a58229017e)) (q (w 0x44c01f40018012 0x1ec0104045841e 0xaa43a54021923e 0x1d642cc875500df) (w 0x12e428e88bc80ff 0x2be5cc836b0112 0x19d4061c2550ca9 0x28c2a1891f015e)))) (q (q (q (w 0x234c000875500fe 0x292c01f802080ff 0x1edc010c1130996 0x8201fc7c90e02) (w 0x234c3d986f90f82 0x9541a9867e8147 0x1d9c30140d38caa 0xdac0698089117a)) (q (w 0x28c2e78543123e 0x1fc4698001007e 0xd4a01fc0090fea 0x1e9c3cc87a311a6) (w 0xfe00087f5007e 0x1a32051ccb90fcd 0x150c48f80af0186 0x1fc0518cb90b9e))) (q (q (w 0x176201fc001007e 0x1fc01f87a30216 0x4070403f8002 0x132c025407f807e) (w 0x1e62070c03f01a7 0x3843d387a30ca2 0x1d62070c8d30002 0xffc40e40bb8176)) (q (w 0x2241e383570217 0x247c061867507ce 0x2ec42a87270496 0x2401f80e100fe) (w 0x9540b086b88177 0x44c4ed81290ce6 0x1cc61b83c48187 0x46e00481131496)))))) (q (q (q (q (q (w 0x1fc05d80c307ce 0x1fe070803f11a6 0x1cbc05dcacf18c1 0xfe01f807f0e92) (w 0x6dc04482c30689 0x35ac2e78543123e 0x1fe0af87b310b2 0x359403f8a090201)) (q (w 0x1fe01f80011c22 0xec5a380830cb5 0x1e2c737804d0d56 0x150c2e740c38296) (w 0x232c1e7859081c3 0x150c48f81b7015e 0x403380c30b9e 0x2401f807f02ae))) (q (q (w 0xe404180c6815f 0x39bc6f986ab0076 0x1a5a063c14b0f16 0x243a38675064e) (w 0x47c6308100823f 0x40406e80c7014e 0x5440ad8001015e 0x29e03f803f02ae)) (q (w 0x22448f85430c45 0x3ec6ce869f0076 0x1fc05387770f46 0x401f814b02ae) (w 0x1d8c01080d2807f 0x1d843b286e111a6 0x1e42c5407f8e86 0x1d0c02b8a4b0236)))) (q (q (q (w 0x234c03f896b00af 0x173a053c7430ec2 0x43b6876105ca 0x9ac3b940af807e) (w 0x1a2c05380af0202 0xfc3b087430ee2 0x29e011891e807f 0x202057c0dd0565)) (q (w 0x122c2ec40d3807e 0x46a088870b3a 0x28e051875481f7 0x15408dcd351cc1) (w 0x40518081008a 0x11607d8055007e 0x20408fc0f71cc1 0x11407d8055007e))) (q (q (w 0x2bc03740458002 0x43ac87270eaa 0xfc07580fb008a 0x4426873a80df) (w 0x154a057c06f008a 0x276c094c73110fe 0x1bc05781130baa 0x3ec022803f01d6)) (q (w 0x3ec000811a80df 0x54a057c06f106a 0x2bc08980450002 0x46c42681288237) (w 0x1bc41a80fb008a 0x2340df406f815e 0xfcc45386b88237 0x114057806f109a))))) (q (q (q (q (w 0x1e64159865080df 0x1e9c3d180eb01ba 0x2bc41a811e815f 0x11407d806f0e5e) (w 0x1fa2022c03f0002 0x1d943b1805d0312 0x1dac64a877280bb 0x197c1ae805d01d6)) (q (w 0x1ec06c84a3088a 0x8cc52589a500fa 0x1d84370803f0996 0x4022876d0e86) (w 0x1143b0874312d6 0xae004802a808b 0x18c61682a50261 0x22f4011825b00b6))) (q (q (w 0x8e0db82430b6e 0x22aa02dc8410ccd 0x8a02ec4b31b8a 0x198c68140238112) (w 0x43d9888100df 0x34c02a804502be 0x1cc6bb891e815f 0x99c3ef803b0046)) (q (w 0x16746d488870f26 0x30c069815b0296 0x1140ab829f015e 0x20bc46c40fb8002) (w 0x1b7c127828b01be 0x2d1c0398083123e 0x1a5c69a803b0046 0x1a32041c7470cea)))) (q (q (q (w 0x37e0ad868508a6 0xf141af89b90081 0x1cc425803b060a 0x18bc127894b108a) (w 0x8c1f3891f11f2 0x30c07d808301be 0x52c00080d3015e 0x55c0ad803f053e)) (q (w 0x172020c009008a 0xfc0008c7b033e 0x17602280410202 0x21040af806f0f65) (w 0x22426e406f906a 0x39bc35584f90076 0x55c14f814b0f16 0x2be044803a8107))) (q (q (w 0x16e020805d00b5 0x13c43c380af0d51 0x20c02d853f09ba 0x10402e883500de) (w 0xa7c0a5800102ae 0x3ca01fc03f008a 0x1db4069876b0a7e 0x401f8de50ee2)) (q (w 0xfe4248e608003 0x247a020c0090c05 0x14fc3f24045916e 0x4dc22d405b8fbe) (w 0x5ac2c8405d8e72 0x1be004814b079e 0x194a041cdcd1cc1 0x20f42fb40af8002))))))) (q (q (q (q (q (q (w 0x34e46980ae8187 0x37e41e86291cc1 0x3332079c0090735 0x44c525807305fe) (w 0x1d643f688490f4e 0x43eb8549123e 0xf6c17b89fa81f7 0x1b4c34480cb08da)) (q (w 0x103423380e30d62 0x9741ff8561150a 0x14c0428639048e 0x145558cb1011a) (w 0x1ea442480030b96 0x122002c0091aa6 0x292c37382df038e 0x240417d82f904ea))) (q (q (w 0x247c00287411926 0x1f646a987cd0a92 0x13f442480010f52 0x32e410080d301f6) (w 0x32e43dc40058402 0x30a002c0050e96 0x15e43f340499092 0x14e424883d0fb2)) (q (w 0xa1a042cdbb01bd 0x4042883d0e22 0x2124000804900a6 0x15041a44049800a) (w 0x1edc3d787b30f72 0x441e80050092 0x20f404140059092 0x20f411a40499092)))) (q (q (q (w 0x32e400080051092 0x1600080050092 0x24364844d0d4d 0x1e5c22681f08093) (w 0x14e002803d0012 0x2ba024c7830091 0x234c00080531872 0x20e3ac8cb900a7)) (q (w 0x195412388b919e5 0x14000883d0b0a 0x1132002c0530106 0x2c82041c0090b0e) (w 0x20f43ac87e51b76 0x33fc2e180c2810b 0x40298005010a 0x1d82029c773000b))) (q (q (w 0x143b8805318a2 0x1cc61b851a80a7 0x1d8c0ee8a69028a 0x2cc000882900a6) (w 0x143b08009000a 0x2a4a029c081000b 0x213c28d40858012 0x241f28b110012)) (q (w 0x2ce0008646815f 0x46e6800506e9 0x36fa061c0090166 0x400280b30102) (w 0x32e2a48140800b 0x160618cb90009 0x379402984e51cc1 0x1600080051bda))))) (q (q (q (q (w 0x294735885701e5 0x247c12f83e90112 0x34c029c549052e 0x44918d6b10b2) (w 0x30e002815f0296 0x83405f811301d1 0x353c40985410a4a 0x1f4a06fc0050002)) (q (w 0x1b2464b803b0fe2 0x52c2d687830092 0xee0ab815102b6 0x164435583e70b61) (w 0x126004820d0296 0x38e00485170451 0x39bc01cc0390cb5 0x12407181fd0286))) (q (q (w 0x15042a4820d123e 0x406180d30076 0x2400281570296 0x14c04380048187) (w 0x44918d6b10b2 0x14e002815f0296 0xe2043c0010ad5 0x20c0fe8e6f00ee)) (q (w 0x152406f891f0092 0x88c043803b0a82 0x4061829f00a6 0x2400281570296) (w 0x29401387628073 0x22412f86310a1e 0x152411483e9123e 0x1dc43b480b31052)))) (q (q (q (w 0x140a580390ebe 0x14d2002c0090002 0xb3c1f04027872e 0x4746a74039859a) (w 0x34ac206403b8206 0x8442b140499242 0x1de0fa8e6080a7 0x4e2041c2230645)) (q (w 0x67c18e40878742 0x3dc4268d34814b 0x30e00480cc8167 0x23ba066c4bf0e2d) (w 0x2922069c5fd19f6 0x241f48e670c8a 0xfa404485ee81bf 0x4402840898012))) (q (q (w 0xfa028c33f0016 0x20d4191403f8b4a 0x3ce00483c081d3 0x129207dc009078d) (w 0x241e4411d8012 0x4a600483c4823f 0x133a097c0090de9 0x244d741318012)) (q (w 0x4fe0048a06827b 0x2b920a0c00913a9 0x2452441498012 0x2f600480bc82a7) (w 0x9f20b0c0091545 0x24588416b8012 0x5d60048baa82e3 0x18ba0c1c009122d)))))) (q (q (q (q (q (w 0x2458441878012 0x62e0048db48313 0x375a0c9c00904f1 0x24001419d8012) (w 0x69e00483508007 0xd020d5c0091261 0x2440f41ad8012 0x70e004844c837f)) (q (w 0x8720e3c0090951 0x2418141c98012 0x73600488f88397 0x131a087c009021d) (w 0x2404841d18012 0x19e00480668123 0x147a0eac00906b1 0x2409141d78012))) (q (q (w 0x76600485768247 0x143a0eec0090aa1 0x240f141e78012 0x7ae004851a83c7) (w 0xf3a0bcc00902f1 0x2411441ed8012 0x26004884a83e3 0x7461f281d103c5)) (q (w 0x247a0f7c1ef123d 0x23448f41f983f2 0x6e60dc891e811b 0x247a0fdc23f123d) (w 0x97448f41fd8486 0x806110826483ff 0x247a101c245123d 0x6dc48f41f783ee)))) (q (q (q (w 0x83611e891e836f 0x247a107c23b123d 0x8e448f408b8116 0x85e11b891e8427) (w 0x239a10ec8d7123d 0x4bc48f421f8442 0x8a646d891e825f 0x247a117c937123d)) (q (w 0x2dc448f42359272 0x8e65a7891e846f 0x247a11dcb99123d 0x192448f423d917a) (w 0x9063ee891e847f 0x247a121cd2b123d 0x67448f424598ae 0x7600e891e833b))) (q (q (w 0x247a125cbd7123d 0x2f7c48f425786b6 0x96e1108bdc84b3 0x247a12ecb91123d) (w 0x24fc48f425f87f2 0x996206891e84c3 0x247a133c851123d 0x115c48f426b88ea)) (q (w 0x9f643e891e84f3 0x247a141cbfb123d 0x2fa448f4285907e 0xa3673d891e8513) (w 0x247a0e4c1c9123d 0x30bc48f41a98352 0x4d609a891e8547 0x247a154cd95123d))))) (q (q (q (q (w 0x9ec48f42ad8a4e 0xace1c6891e84f7 0x247a04ec2210139 0x2e448f42b98b7a) (w 0xaf6195891e8173 0x5e2030c061123d 0x37bc48f41798442 0xbe017891e859f)) (q (w 0x247a169ca19123d 0x18dc48f42d7866e 0xb962dc891e85bf 0x247a055c0ab123d) (w 0x98c48f42e9898a 0xbbe1a2891e84c7 0x247a14dc29b123d 0x1c48f4205840a))) (q (q (w 0x34e11080d2800f 0x3e2060c2210181 0x22448f40f98442 0x46e08d891e8113) (w 0x247a024c049123d 0x7d404040238046 0xb52110c7410faa 0x110c21642d58b56)) (q (w 0xbee21b8a2e85f3 0x20a180c4c90239 0x11cc07f43038412 0x20a417f85ab050e) (w 0x20c14b80a11862 0x3592050c3030446 0x57c41440ff8b9e 0x28605080ff052e)))) (q (q (q (w 0x88c32180dd04d1 0x43c33a415f8606 0x52c3a3809f02b6 0x43e170806e813f) (w 0x43c17442698296 0x14050820b116a 0x88c16a815f0296 0x27e04f87428143)) (q (w 0x33a4087c2950f45 0x286050808082bf 0x158a143c269053d 0x14bc1ed838b033a) (w 0xf2c61e8140833b 0x11cc21b8ab90936 0x1d6c06e874900b2 0x282400280a10e96))) (q (q (w 0x177c04442958102 0x3fa14bc8590113 0xc7a14fc9230a92 0x1d443ad87490a92) (w 0x152432142d58e96 0xa7c14b42e18fb2 0x20415780a1052a 0x41401e8742852b)) (q (w 0x5bc55c80bd00be 0x161c0ce81e30296 0x14050829507ca 0x37415a41058102) (w 0x6962d58751034a 0x32e2a480cb0ed1 0x16ac0d282e11cc2 0x742082c1050446)))))))) (q (q (q (q (q (q (w 0x4140d2c5870296 0x20400280a1052a 0x2ea000c0010143 0x2c434b40bb855e) (w 0x1d2c3a483ff0726 0x2b8c31e40b18002 0x2ee42680ba820b 0x132c157804b0e91)) (q (w 0x43c3f342958142 0xa5401f85430eda 0x3fc2a18092807f 0x2824058403f807e) (w 0x3fe23983148163 0x6a05dc0bb0529 0x2164102810f8b52 0xa5605d80b103de))) (q (q (w 0x13dc636881515e9 0xddc14783e9042a 0xfc4898bf51a6e 0x4157829501f2) (w 0x2ec0a580b10142 0x1a5c12a889a807f 0x360c0e381ed0cea 0x1d0c3a3802501ba)) (q (w 0x1d540508001007e 0x1a7c0f686c2804b 0x31e44268d710eee 0x121a012c025007e) (w 0xba2058c75f04d2 0x8ec0e940bb84d2 0x2c00880150676 0x82c2a180bb8176)))) (q (q (q (w 0x401f80250056 0x9455a8458804b 0x601f80010142 0x482012c4050821) (w 0x25a401284510452 0x175c12082d30506 0x1f9a015c4b308c6 0x20201fc15f0c2a)) (q (w 0x27409040018002 0x962eb800d004a 0x27629f86510f61 0x2863b6853f0ed5) (w 0x27e708809f0009 0x3e6681853f0125 0x3e4090c0bb0009 0x71e10f8e6081f3))) (q (q (w 0x405980010ccd 0x87c07440b38b56 0x74e10f866681d3 0x20a0e7c1cf0f0d) (w 0x3a400080b301f2 0x27f46e840b38002 0x9d42728dbf106a 0x3a600080831b9a)) (q (w 0xa1207cc423155d 0x79a029c03700a6 0x1bc20f3c3f70bbe 0x81c129817b00ea) (w 0x44c1388c53147e 0x1ef43428dd113fa 0x37346df82ff106a 0x3154157808909ca))))) (q (q (q (q (w 0x1d605980010106 0x374440984730931 0xbfc41a80750a8a 0x20c2728dcd1b7e) (w 0xdfc55740758002 0x312c089c0ed0846 0xdc35482cd08aa 0x11540898c7282f7)) (q (w 0x5ec2a286a7059a 0x37444fe831704de 0x6640e783e5006e 0xbfc62a883500ea) (w 0x20c2728dcd1b7e 0x3a400280b30002 0x6640e7828680eb 0x1404480750bfe))) (q (q (w 0x4157808318aa 0x70c0e040758166 0x44e6b9874281d3 0xffc31d850514e1) (w 0x1643a4843708e6 0x1d4c3ad874b01ba 0x139c0008083106a 0x5ee0598075000a)) (q (w 0x29625c80a51625 0x268c50a86190251 0x2940bd420789ce 0x1d400280830bf2) (w 0x2eda052c0010166 0xdc52783e1059a 0x9e2738913004e 0xa4c168819107a5)))) (q (q (q (w 0x1d405982af0276 0x108401e8177000a 0xa3c35b841d089e 0x44c052802707b6) (w 0x6cc00082af0112 0x1d4059854d000a 0x2cc1578296804f 0x3fc3d04027804e)) (q (w 0x34c3b587530fc2 0x4013854711da 0x1d405980050106 0x20c2fc89ca804f) (w 0xd5c70480ed086e 0xf942738a1512de 0x1403a80b3004e 0x292c2f040018002))) (q (q (w 0x30e2013c0730b52 0x89410488291972 0xb645f5403d9576 0xb7c0d4407587fe) (w 0x2963e886268107 0x21cc3778b63002d 0x22c2d4811b0dd6 0x132c025872e802f)) (q (w 0x3c2025c001007a 0xb2411e81fd058a 0x31a440b40b3836e 0x7bc2d981fa81a7) (w 0x8cc0db80170026 0xb2403680b3058a 0x12e002803d0096 0x29c19482cb1859)))))) (q (q (q (q (q (w 0x12e02580c2814f 0x1ce43a084130e5d 0x1cb439d87310056 0xf400087290e4e) (w 0x114a076c04b000a 0x1d543ad8749003e 0xac053401f8ea6 0xf407681b71196)) (q (w 0x2aa015c0050096 0x5c145827d01a2 0x12c119806d0056 0xf40768005036e) (w 0x16a41618048802f 0x404015c8591ad6 0x3592024c001002e 0x12b40c1838300ea))) (q (q (w 0x1c442c89230b52 0x6fa025c5a300aa 0x81416f801b03b2 0x16a412182c504ca) (w 0x1c4024800510b2 0x6e00080170202 0x52c42c80231911 0x8e00081010056)) (q (w 0x88200bc0170036 0x6e00087270522 0x12600d805504e5 0xb2c32a80d51a89) (w 0x1240c1824b048e 0x1400b8041000e 0x7b435d40078036 0x1d240a3848518d2)))) (q (q (q (w 0x9c512401b8e8e 0x1c039801b00e6 0x5c0908081002e 0x14b436b8dea800f) (w 0xfcc35c87410032 0x1c393873b0e72 0x22ca00cc001002e 0x29200dc1bf02ea)) (q (w 0x1e00c800700aa 0x663758a4b0dbd 0x1e00b8121000d 0x1cbc3a081091159) (w 0x1c9c02080810b82 0x400b83f30d72 0x14b423d85e6804f 0x2eb439c87410e5e))) (q (q (w 0xfcc35c82fd004e 0x439487270e76 0x292c5314027802e 0x9540954049828e) (w 0x34c65c86550d1a 0x2cc03985a90596 0x1c0138233000a 0x1c0908016800f)) (q (w 0x40968726800f 0x367c1618a74802f 0x104289886b0536 0x9e3ad874908e6) (w 0x9c0a48ab9027d 0x1d243ad8473120e 0x1416487470e96 0x97a013c017000e))))) (q (q (q (w 0x12203ac1cb058a 0xb2403a80730596 0x9c0038017000a 0x2ae405e81ba804f) (w 0xf942c3816f03c6 0xb2403a85a9004e 0x5c0038005033a 0x108c04140278186)) (q (w 0x3e0038257001e 0x4a024c4050135 0x12414780f9006e 0xde16280150516) (w 0x3c00d80730032 0x140368081058a 0x6600b8007004e 0xf8425c842317e9))) (q (w 0xed448940279626 0x2c4c62381bd05de 0x6dc00284e7058a 0x5e00380170032) (w 0x12a00cc1a50055 0x2ec4918d030a8a 0x140038019013e 0x6600080170202)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,1035928528602734689),(2,2031802),(3,16107651118),(4,123708346867854),(7,8633913996644155744302),(9,98967590600851),(11,12482625568),(12,126456320385070),(13,1053968766172479622),(14,1085468126920122414),(15,1080992565912092704),(16,314451315600096880445833052954424867307552),(17,1040454671707521057),(18,5050901891439418443948692507344943),(19,616566985867957660664397193262),(20,12550856839),(22,100615112966208),(23,9187564043225642967086),(24,1085462629361762350),(26,619041052373286498892597911634),(27,75264524637582723604430894),(28,1121528813869957273),(29,8117405160929678753819),(30,131956831895584),(31,72540050713892229730394144),(32,250),(33,17780452924772093471477383784403451910),(34,1040455772025577518),(35,1013409982252843022),(38,131956496031856),(39,66497856892333821558685842),(40,16779141315),(41,621521164245898494469209456686),(42,1499259),(43,4685793747683016958969136537927712),(44,837732758515564566),(45,1117024664687673455),(46,1080992565644124214),(47,12483526717),(48,1116995523334570030),(50,1126002723327811731),(51,12282200097),(52,8634112177563855929440),(54,16711606407),(55,1013430875457822753),(56,123157584338977),(59,1035927978041565294),(63,69823731061824266313400352),(64,1925234),(66,123),(67,66498484158208914511577236),(68,132503366148142),(69,9597706286),(70,9597673518),(71,63173310847859545213141137),(72,14832738439),(73,131956428636193),(75,30830265051093924579459078),(76,15704440942),(78,579423642733006939556472692768),(80,131957099716672),(81,1080966172667027488),(86,8188223598),(87,9150670556728431222926),(88,1121520014756151329),(91,126451823632416),(92,1117021912754487342),(93,136904297529377),(95,16173973537),(96,16174833711),(99,594279225177591430691938377752),(101,8486065284886670204960),(102,74962256262131935383085078),(103,4888632710482402265842909079527456),(107,6040281120),(111,1085496166345736337),(112,63229502644271),(113,1085491218274787361),(114,12215058583),(115,98968060395688),(116,8892344060107058970657),(117,15772426354),(119,1053944571681431595),(121,13960298694),(123,131957099716698),(125,13960265870),(127,5050916748228279694517825171841056),(128,12214255649),(130,1008892086156197958),(133,531487984055795767),(135,96768432939054),(138,128649974472736),(142,123709823778976),(143,13557612686),(145,74962293200720958181621928),(146,69517404051404735983771680),(147,8855446063958139985952),(148,13960298638),(151,936858685937901614),(152,1532018),(153,1013428676434591901),(154,1085466478256726062),(155,1080992565644091446),(158,13959913611),(160,126457797492936),(161,1080987615492989040),(162,2147696654),(163,2147663886),(164,126458401521866),(166,12483739702),(167,563003285842698299),(169,128656820764870),(170,100066028052534),(172,1080990362594361408),(174,123158389719073),(175,8855000141072093798432),(176,1925307),(177,450653700241579525231272706080),(178,123707272380444),(179,1008886590141939745),(181,8892344074404938547394),(183,1121520016837673154),(184,132506856267918),(185,1008886590477484065),(188,13087408175),(190,549504033443430435),(192,1040448075846967490),(194,873796743799586950),(195,127007552839815),(196,8855446083206707806350),(197,9150598484838728335512),(198,873793445264703622),(199,873797843311214726),(201,9150639026581760376984),(202,9150666051479267237934),(204,1053968771675185248),(205,9187564044874642194626),(208,8892389092256384262289),(211,9150670556728431083718),(213,132506922918027),(214,129206576095371),(215,131953543487632),(216,12281888878),(218,65590793448620689248641139),(219,127005875298350),(220,127004801294382),(223,128656149168266),(224,10470162465),(225,1085491218274820249),(226,30238314774542),(227,1080992561617616943),(228,100615716954158),(230,1704131),(231,128657961541743),(232,9187564045425270341792),(233,1080992565912584239),(234,114362967793803),(235,9187564039927376658592),(237,1121520015293784209),(238,128656149405838),(239,132506252411040),(240,8855274860649296289824),(243,8892344060107528740910),(244,8264672833005733281814),(245,132506252296334),(246,123708078530713),(248,16174415905),(250,126456051982451),(251,102815813951534),(252,129205167022126),(253,96768433111086),(254,96768164479022),(255,132503030800430),(256,797231703320035375),(257,93469629595694),(259,75264524655623514487177383),(262,94019452526638),(263,97317987409966),(264,16846266539),(265,97318255845422),(267,97318256042030),(268,50029926785046),(269,1117021365884354671),(270,102816149495854),(271,131957099716655),(273,1523835),(274,12483215470),(275,102815948431406),(277,563003285842649120),(279,103915459821614),(280,495422350444281870),(281,127005874454574),(282,93469830922286),(283,72846340763301507893608494),(284,11409891374),(286,1040432130646196270),(287,1022419931294416942),(290,842268247806033966),(292,1013416580665778321),(294,1053968771675218016),(296,62125561430033),(300,581900129672843482721797849134),(301,75264524655623515695136815),(302,1121523315976249390),(304,8597218666330316947502),(305,1085494516071407662),(306,810742502202130478),(307,1058449279075696686),(308,1121520015293784097),(309,1058448728715903022),(315,1080990366889304122),(316,6973711529760827613230),(317,1035930730847363118),(319,15033401377),(321,1126029114626629678),(323,136904298741793),(324,1085494515199189038),(326,127005002620974),(331,1085490667712790561),(332,8892393607397393309728),(337,7158142938402234974254),(340,1040455770146414638),(342,1085494518957285422),(344,64874877435942),(345,1080993118353317934),(346,64874877337622),(347,531454995955236886),(348,8523238035799512604718),(350,1116995521522630702),(351,842273747646120104),(359,7158178967747667476526),(361,127008760717358),(362,8486511182485425438767),(363,8892366574258851520558),(365,1053900593431011360),(366,1080992563899260956),(370,75264524655623515695046702),(372,106663097253921),(375,98967187734574),(377,1117024659453141020),(380,2454419176951408079074744158208006),(381,977334451627892768),(384,123709018079374),(387,16846184635),(391,1117024664687632448),(392,621516630368206037592755945606),(394,5050916748228279694518374927654944),(396,581890458303198084178522620038),(400,752166012648308758),(402,1053968768856645742),(409,2474753587895317953382618467942432),(410,131957099823215),(426,98967590625448),(434,9224457533571145769130),(439,1085497268072366281),(445,136900741783705),(450,1841990940500246534),(451,58829979664395),(452,1117024664487215270),(456,128656552321162),(467,83572547919905),(470,8264952087524081336353),(496,9187564043223227007144),(497,481920898216353809),(502,1013431425616593053),(504,7986896960),(505,123707273224246),(513,7718092819),(515,14832787571),(516,14228807826),(517,14161166451),(519,563015380873469984),(529,132503030833198),(533,1917051),(540,72540936247717693487439904),(541,1837523629186318408),(549,1035951069798907993),(556,9187564045425673248962),(561,136904701657289),(576,4612231017210728382493),(577,9187564043226314047631),(580,15034196124),(584,8670811987840976789619),(587,116562259886225),(589,53332488618016),(590,53332220182560),(601,129208120270962),(603,15436898419),(604,15705333875),(606,16845856882),(608,1080992568865407094),(609,98967590600871),(626,128658296397888),(634,9596829722),(640,309520677413186298173245317202),(641,3691249678),(646,7489927593560938135594),(648,7718395951),(650,119309226369078),(651,1085491218274787473),(656,9224430507025579278504),(677,1126003273486229651),(687,66524816048160),(688,2147696665),(701,1053968764830138415),(703,1099002567986659442),(710,136905641074802),(712,10201727009),(724,9731956782),(729,11878801440),(740,13087473697),(743,7718420571),(747,16846250098),(751,132503030603822),(756,8264983604474263158880),(760,914297802283778139),(773,1837523630058840140),(775,4612235524110098907227),(776,35737282281489),(777,508960090112991264),(778,67078129066031),(781,1116992771334234222),(782,67077927714919),(784,7919788142),(785,942190),(797,63228093358154),(798,123155772031064),(799,9187564043223428399276),(800,1085496168627806416),(805,1116978477548363808),(807,3651259630811455218102576257654844),(810,4362469408),(811,1080992565644091415),(813,1080944184179867760),(818,1053922586415644778),(832,91817140215858),(835,15435980910),(836,292766965087731744),(841,1121528813870399686),(850,1017928977057505394),(859,9187564043225643262066),(893,563003285842886688),(894,6899906537418346700947),(899,98967590600828),(900,123158389735457),(907,63228026224662),(908,15436013683),(986,9224493557419087405170),(995,1126024163603136626),(1000,131957100691567),(1012,436899747497205792),(1020,67705158993108058100850720),(1027,126458401448087),(1035,35736275566606),(1054,136354877857907),(1057,136354878374007),(1059,1080962878159519856),(1066,136351656632435),(1068,15033565217),(1077,53332488683552),(1078,128649974784093),(1087,1117015865104736310),(1089,563016481593065532),(1106,2048225),(1122,100063276367942),(1124,1121528813870391469),(1127,8634112177563386011744),(1129,1007731),(1130,75564763627946491797192819),(1142,1053965465556877359),(1144,15033663581),(1155,114905475416096),(1161,1121528813870252205),(1165,136354474967129),(1166,66497856869814173953056908),(1170,85768417288256),(1178,114905475383328),(1184,132506252443864),(1185,8597025012095827361942),(1195,63228026224665),(1198,132506990682288),(1199,68725584314397),(1207,132506252296390),(1208,100066027634720),(1211,1053925883809448025),(1213,1085496168627437740),(1215,702628070041321532),(1231,549504033309073455),(1233,1121528813870252208),(1250,15704481907),(1261,3691249690),(1264,1085494518957400233),(1266,7919296562),(1271,995362595576438813),(1287,1080966173069672495),(1290,1085496168627699915),(1295,1121523315976364201),(1305,5906153527),(1310,9261387053816064991401),(1311,562985691509030944),(1313,50031470313501),(1317,50031738748942),(1319,1085496168627699916),(1325,517964540790063178),(1330,4612231017210325770269),(1352,842258351462817825),(1366,1126002723327918234),(1371,1121520013012050065),(1372,1121528812863561843),(1373,126456320417824),(1374,549472143847800861),(1375,819740898450972726),(1383,12214550551),(1419,128657693171850),(1420,128108541304966),(1431,98967590600794),(1434,56826413423925238221193362),(1438,98967590600768),(1455,9187577554024525258919),(1456,136354475212833),(1467,9261310487122358526118),(1488,1053965468308422745),(1501,107212048482320),(1504,4058576456583313965070),(1506,62126769430560),(1517,1040455772763635855),(1523,9150666051479267508390),(1531,8264573726324194410528),(1543,8264965602721278402656),(1545,124806650757288),(1556,6899906541816393212058),(1558,10201784459),(1561,544998782937538582),(1573,1053941280395296874),(1576,563016480385097760),(1578,128658296397871),(1588,102264782405655),(1589,12215058455),(1595,132506721845393),(1597,450598),(1604,15033663521),(1628,68723839295520),(1639,56826413324833400894414988),(1651,83571206004825),(1652,4612194960923368480800),(1657,132506722246832),(1665,128657893703713),(1673,6973711533059362496566),(1678,1121520012742893601),(1705,12483264539),(1707,79171347521552),(1717,15033630753),(1726,1080990362393010288),(1729,102265050628118),(1739,1040455771018895529),(1743,837753100084912186),(1759,128658296504431),(1761,1008906382290452540),(1765,10470228001),(1767,1053968767111782428),(1768,128658296397914),(1779,806211407468380186),(1791,1035951071812313184),(1798,8892168412026620747834),(1799,1121528813870227632),(1813,9187523502580377649304),(1817,9187564044874977771723),(1820,78619443724310),(1840,8188248174),(1847,131951059927073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577935 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x640db82c5004d 0x40400380050592 0x59a00cc001002e 0x3c05d8023006e) (w 0x140368081058a 0x1c00b81010032 0x40a640078002 0x1da42d081588003)) (q (w 0x88c01f400f8446 0x16840924017800e 0x3c00380171afa 0x267c003400f84ee) (w 0x78400340178446 0xf41f8807e8033 0x1ea200cc0190047 0x49c38287cd0042))) (q (q (w 0x168c111800702be 0x64011803d0002 0xe3c0c287c68033 0x118c3da80250a42) (w 0x175c2598051143e 0x1b4003803d0032 0x20200cc0050002 0x5c3aa400f801e)) (q (w 0x88c02b8760802f 0x3e00780190002 0x1ea200bc5a3002d 0x5c0af87e701c2) (w 0x640758007001e 0x5e1658d6a801f 0x3c00cc0050002 0x5e41f381cc8043)))) (q (q (q (w 0x2c468e82690047 0x14003800f0042 0x8651f87e0801f 0x1dca012ca0f000d) (w 0x1d8c0128761081e 0x168c0e98006804b 0x3c00f4027801e 0xae6748d52803f)) (q (w 0x5a409e8ce71269 0x102420d804f0272 0x7540c0403780c6 0xfe008849701f6) (w 0x126111850d023d 0xb042df80f51859 0x12ac02484d709a2 0xfc2c680010afe))) (q (q (w 0x11b401b8de7000a 0xbdc02f87e90d1a 0x1a243d4807300f2 0x2fdc0158a3f0462) (w 0x88c010843903ca 0x93c10f800500da 0x94013801f000e 0x86000800f007a)) (q (w 0x10ea013c2db0f61 0x11c4237860b0c26 0x1f403d87e9070a 0x8c438287cd0f52) (w 0x9c0f28bf7147e 0x93c00f80210152 0x94003800f043e 0x1d540a787a28043))))) (q (q (q (q (w 0x9401087b30fce 0x17c55e86bc8043 0x3bc128867703b6 0x88c00387430ebe) (w 0x3c010876d000a 0x17c0ed868c804b 0x1c3f0868907c6 0x840078a3f000a)) (q (w 0x1c012824f003e 0x1c01280230146 0x1400b800f8042 0x2adc5dd40178002) (w 0x2c4134815b0b92 0x40368067002e 0x3e007814b000a 0xb5200bc2691a39))) (q (q (w 0x7e00387510b42 0x1ea43ec85490b9d 0x18743b44021800e 0x7c01080cb1972) (w 0x89200fc223000e 0x1cc094402598aa 0x19d42d98c768057 0xde00387430c22)) (q (w 0x1d2c6348d9f00b1 0x168c06780d6807b 0x400382cb007a 0x7e002800f003e) (w 0x20201ec5470229 0x2c6406f4049803e 0xdc30886751c1a 0x1c3a182c500da)))) (q (q (q (w 0x1240028001001e 0x1c02480248097 0x892024c04b016e 0x7c0408037007a) (w 0x1402484e7000e 0x2854094403d801e 0x1cc6ab83e90097 0x1ea452587e907c6)) (q (w 0x9c00387730f72 0x8ac3b0404f806e 0xec2b040518ec6 0x10841f4869f02ee) (w 0x66c52786b7089e 0x1e6418a846d058a 0x401b804f00a2 0x1c060801f0102))) (q (q (w 0x124007800509ce 0x28540158bc08077 0x139c70783db048e 0xfa407f87f88057) (w 0x1440158a4f0076 0x17e401381e5009e 0x139c0408037007a 0x3c003801f0092)) (q (w 0x254100401f800a 0x31a40b68d82804f 0x184433a851703a2 0x3c00f80c10e86) (w 0x892015c007000a 0x1c01580210196 0x1c6400380250e32 0x7ac01381d68043)))))) (q (q (q (q (q (w 0x285432084b91b2e 0x139c46484591346 0x1c06080010042 0x3c00f83e5000a) (w 0x8404080248043 0x18fa010cabb000e 0x401088c9058a 0x6007801f000a)) (q (w 0x5c05840198032 0x3c06080010032 0x1852000c005000e 0x1f4419240058b46) (w 0x3e1408000800f 0x200bc3090001 0x7cc00040198bb6 0x860fc8000803f))) (q (q (w 0x2012c1190001 0x45c000402785d6 0xde17880008057 0x201dc2f50001) (w 0x12f4000403d85da 0x13e17180008093 0x2028c2270001 0xb9c000405783ee)) (q (w 0x17e185800080b3 0x2031c21d0001 0x4c400040678d4a 0x1e60b0800080eb) (w 0x203dc2370001 0x2ddc000407d966a 0x20615f800080ff 0x2041cc290001)))) (q (q (q (w 0x9140004095847e 0x27e0d080008137 0x2051c5e90001 0x2a4400040a584b2) (w 0x2a61338000814f 0x2055c26b0001 0x1bf400040b1947a 0x2de13c80008167)) (q (w 0x205ecd130001 0x235400040c38a96 0x33e4a180008197 0x2069c27b0001) (w 0xa400040d58566 0x35e15c80008053 0x205cc0b90001 0xaf400040df955a))) (q (q (w 0x186030800081c3 0x2075c2cf0001 0x19400040ed85ae 0x3be183800080cb) (w 0x2078c3190001 0x333c00040f58922 0x3e611a82648003 0x3fe10d80030331)) (q (w 0x4263e888430c41 0x234c25b80d50981 0x1da089c07503ea 0x9844bd407791a6) (w 0x1e404c40ed81da 0x10fc10d41159086 0x45c37d8dd0822f 0x45603c81151b7e))))) (q (q (q (q (w 0x45e1ab8073037d 0x11cc48380530081 0x13942d98dd11b7e 0x44c08a807500ee) (w 0x37fc034405380f2 0x216403c842b00a6 0x182029c1130112 0x1a601080290006)) (q (w 0x1ee447883ff0069 0xa414180a50146 0x12dc010801900a6 0x1d402980690f32) (w 0xa407f8098806b 0xd641e8053006a 0x63a034c43f0665 0x1d2012c0250056))) (q (q (w 0xa9401e402b806a 0x6c04080570392 0xb242d4809b04ca 0x16a404d403580da) (w 0x1e43e8868680ef 0xd601a88588113 0x21ac26182cd1741 0x6c02b82030062)) (q (w 0xd4044806d0592 0x14c015807910da 0x14416283548137 0x20c62540a58592) (w 0x41c6e780a50166 0x22c23386650206 0x21b473083ff0136 0x1b446982c90f42)))) (q (q (q (w 0x1b6029802b00f2 0x151437d82cb0895 0x1b43108dd11b7e 0x14c0158079006a) (w 0x1d403c824d0e32 0x4d41308cf28057 0x8405580df01aa 0x1c01ac4b70032)) (q (w 0x2c6403d40538056 0x69c046820d0426 0xd402983e5015e 0x2502036c0510056) (w 0x48c3208a150292 0x1ee07681ff07ca 0xac01a806d00a6 0x2b3c0838164806b))) (q (q (w 0x14e0a381450a06 0x10201ac03500e9 0xd601a8027804e 0xac03c807b0211) (w 0x127c0c94035806a 0x52c037813303da 0x124452802a80db 0x3a42c84035806a)) (q (w 0x1a037c14b03ce 0x2441c8400780f2 0x2ae44a083110282 0x45c519407b87ca) (w 0x145421b80d300a6 0xd406988a500f6 0x1d403c80070056 0x1e01580350176))))))) (q (q (q (q (q (q (w 0xd605b805f04d9 0x1592029c08900e9 0x15c00d8b190426 0xf940d380070052) (w 0x201c160401b8056 0x19040578941041e 0x48c2b284230102 0x1c0d3801b003a)) (q (w 0x52200dc02b07ca 0x1041f2807b1c66 0x4ba00ec0750056 0x6c00e808b02e2) (w 0x1c015805307ca 0x215404c400780f2 0x42c43f401b8156 0x7642a88c51236))) (q (q (w 0x3dc050809d0199 0x10ac00d805b0cae 0xd5c0ee402b8156 0xac42c85a9003a) (w 0x7b4354402b8156 0xcd44af8c3305e6 0x195c07b853f07fe 0x134055801b00b6)) (q (w 0x1b4174401b8056 0x6c0ca80ea8057 0x1d405580070972 0x1362af80608037) (w 0x14e02f80170985 0x134029815105e5 0xbdc1548be7061e 0xec01e80ef0092)))) (q (q (q (w 0x6e00380ab0036 0xee00d80590081 0x398432b871701ed 0x1cba024c9c5087e) (w 0x136394874114ca 0x1d8c3d9809d1cc1 0x16e42a82b080b3 0x16c1f9804d0d71)) (q (w 0x2f9c0cf804900b2 0x9bc00380610552 0x12e442a803b0036 0x25fa024c079138a) (w 0x304c07a82f302a2 0x2a406a80df05ee 0x2f9a026c0190172 0x1c02684b90d02))) (q (q (w 0x215401d801b04de 0xec11c80490202 0x2494441401b80ea 0xee2af87730ec6) (w 0x1d0435c84810e61 0xec32540498e7e 0xab41aa80650092 0x8425c82f700a2)) (q (w 0xb4c0758037114a 0x6c01084b9000e 0x7f426a81dc806f 0x8345ed40498042) (w 0x844bd85630092 0x246c31e404d80a2 0x117202cc8f10c76 0x164180816b01fa))))) (q (q (q (q (w 0xe841a7839d123a 0x156c09483830722 0x134109821700fe 0xdc108804f06de) (w 0x144156835500ae 0x8425c82d301d6 0x3ac00780070036 0x1c156835505a6)) (q (w 0x8425c80510036 0x1660378296806f 0xea01bc01b006e 0x3d4298895d1912) (w 0x37c17b80e7026a 0x6405c80ab0152 0xdc003801b0512 0x80c71c8b3c8077))) (q (q (w 0x17c029801701ba 0x8643b0405b817a 0x55406e855f0d7a 0xbdc02d806100cb) (w 0x1c00d8289007a 0x1a4398406d806e 0x1b64399872f00d3 0x11c4e2850300f7)) (q (w 0xa24073803100e6 0x1a2023c061000e 0x1cbc1f987330db2 0x3c151819f0562) (w 0x9bc4e28855008e 0x279455f404780c2 0x11c42a806512e2 0x6c036826f00c2)))) (q (q (q (w 0x6c02c803b006e 0x276c02e401b80ea 0xee00d8103006f 0x11e4ed807b0e7d) (w 0xea02cc0270035 0x2714023403b80f2 0x3ec26a804a808f 0x11c1f284f50406)) (q (w 0x16401d801b0206 0x28a01dc079000e 0x43a015c0a70056 0x32246e581c10492) (w 0x1c14680790056 0x6e01d80590036 0x1d2015c06f10b1 0x6dc1c4401b8036))) (q (q (w 0x11e07780408077 0xee003801b0076 0x84401585b30099 0xa940c780c304c6) (w 0x1141aa80cf0066 0x15c25c89e109b6 0x6dc119802100a2 0xce003801b0076)) (q (w 0x136c2ad85570531 0x177c211802b012a 0xcc11e81fb01c2 0x6c01d81b70466) (w 0x38aa00dc075000e 0xdec15380e5036a 0x9741aa800f0092 0x12e4003801b00a2)))))) (q (q (q (q (q (w 0xdec635402b8042 0x1440158073028e 0x2714056402b8036 0xae01580ea8067) (w 0x4a420380870721 0x6bc072808f018a 0x13c00780c906f6 0x3dc52182dc8077)) (q (w 0xec019c033026e 0xd5407580570082 0x8425c805104ba 0x1c01582130036) (w 0x12e416980068057 0xb346b5403b8042 0xac022c01b0176 0x12e412e83550076))) (q (q (w 0x144003801b0042 0x22c0c64021804e 0x193c5974027845e 0x9c4238c4b0e0e) (w 0x6403e82f700b6 0x8406580ef0552 0xa7401e4027800e 0x32c07782a900b6)) (q (w 0x370c17d84268057 0x7a201dc2f70556 0xf41508427086e 0x122447889710076) (w 0xee63585930b46 0xec004816f16bd 0xfc1a78593059a 0x22c101802b04da)))) (q (q (q (w 0x9c0cb818f00c6 0x32c07782a90816 0x2601080070036 0x398409b8657056d) (w 0x1cc2013c1fb033e 0x2b3c39d874102c6 0x624039814701ba 0x9c10a8139162e)) (q (w 0x9bc03b85a311a6 0x12e4154805b007a 0xc840fd402780f2 0xfb46358139042a) (w 0x2d401381ed07e6 0x4c02d803d04de 0x1e425c82a908c6 0x84003801b0b46))) (q (q (w 0xca006c009001a 0xca006c00d00f2 0x3c00c803d002e 0x84004800d01be) (w 0x40c03c80368013 0x16a407c40098012 0x2ec42c400d80ee 0xa34004801b001a)) (q (w 0x2402280070042 0x1d40038021051a 0x108c24180308013 0x12e417280b107c2) (w 0x1c03c804100ea 0x81c1f28104801b 0x10dc14e803d004a 0x65c152897b005e))))) (q (q (q (q (w 0xb941ab81b9001a 0x10425c869300fe 0x2403a84e700f2 0xb02004c0070036) (w 0x6dc05280d70546 0x3600480070036 0xd40ed83ad102d 0x34415d803d00be)) (q (w 0x1cc1658233001a 0xb1417780a50592 0x24003801b036e 0x346e58654801b) (w 0x7ec12382cb0466 0x1c0db801b014a 0x76c1d3400d8012 0xb2c11984f51ad6))) (q (q (w 0xb14177800d0206 0x1c00481b70036 0x3c6e58144801f 0x1cc165800d0206) (w 0x6dc00d82c505de 0xf82006c0070012 0x2940fd800d0846 0x240db82c9058a)) (q (w 0x15ea003c0070036 0x234c0fa800700f2 0x186c11682b48013 0x1439d400d8b4a) (w 0x234c03c81c6800b 0x51a007c0070b4a 0x3c12d89c5001a 0x2403c84b901ba)))) (q (q (q (w 0xe0c1b2400d800e 0x3e01c801f14b6 0x1c3a085c30009 0x3c34a4005801a) (w 0xffc435873f0882 0x1cc4397847318a2 0x1cba007c0190e82 0xfcc4a086b913de)) (q (w 0x14543a085c3001e 0x3c2888738801f 0x1c004800d000a 0x362d181b1000b) (w 0x340038079043d 0x23245d08956801f 0xb1416583e10d52 0x1e43d080790592))) (q (q (w 0x340038547001e 0x1e462a4005800a 0x16003800d000a 0x255a00cc1430cb5) (w 0x1b2c0e186a912ee 0xffc628895f11da 0x1e43ef87e10f42 0x140068547001e)) (q (w 0xe0c08f4005800e 0x360e2846b00e6 0x168c00386150125 0x31a007c8d3000a) (w 0x188c2a1876d02ae 0x3c00280070202 0x641f381ac8037 0x188c2a1821f1cde)))))))) (q (q (q (q (w 0x14003801b0052 0x244c01c400f801e 0x68c04b401987d2 0x3463d8111021a) (w 0x1c5c1ab836902fa 0xffc46985a3003a 0x132c003810101ba 0x2fc0f88d6b0032)) (q (w 0x4a003c005001e 0x27c0d581670586 0xbe2006cd6b1912 0x10d4201842f01b6) (w 0x1ac00040138b46 0x3ec0a9805302e6 0x11e4009835709c2 0x12ec1c3850108ee))) (q (q (w 0x52c30784ab02fe 0x61c6b58c890b46 0x9fc2c283ff11a6 0x1c163800d1a06) (w 0x61c00c8b61017e 0x35ac00781f107d2 0x1e0048001800a 0x27c0788017181d)) (q (w 0x9fa004c0030146 0x2fc00488cf0c1e 0x1541658b610006 0x35ac000800700e2) (w 0x1400781f11912 0x2fc2f8896e8003 0x62c469846d06e2 0x38c0ef8287023a)))) (q (q (q (w 0x52c0f883e90002 0x603a800f000a 0xcf400040038016 0x1e19c8000800b) (w 0x2004c0110001 0xcec000400b802a 0x3e3728000801b 0x1cb2008c77d0001)) (q (w 0x42d585a300ce 0x2002c047000a 0xb439640138182 0x4c32d8503178a) (w 0xc00080090016 0x8c00580010e12 0x1cc08f40038002 0xe00680070006))) (q (q (w 0x260068007023d 0x1e006800701e5 0x2e03c87870001 0x16a2006c0730011) (w 0x1a001c0090006 0x10a402140078796 0x10f43bb80db01b2 0x1dec24e849b028e)) (q (w 0x44005800f02ba 0xc003800d0002 0x1e40e780008007 0x140428e610006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  intro h15 h43 h79 h92 h95 h96 h103 h107 h109 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577935 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1072,(R u43 Z2077 43),(R u127 Z3255 127)⟩,⟨Z329,Z1267,Z2345,Z3911⟩,⟨Z613,Z1510,Z2706,Z4013⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,(R Z2964 u123 123),Z4091⟩⟩,⟨⟨(R u1 Z101 1),Z1129,(R u98 Z2158 98),Z3325⟩,⟨Z402,(R u82 Z1322 82),(R Z2482 u128 128),Z3931⟩,⟨(R (R Z670 u79 79) u109 109),(R u63 Z1571 63),(R Z2747 u119 119),Z4031⟩,⟨Z922,(R u98 Z1938 98),(R u63 Z3029 63),(R Z4128 u109 109)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1179 u95 95) u119 119),(R u43 Z2230 43),Z3633⟩,⟨(R u65 Z450 65),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3948⟩,⟨(R u15 Z735 15),(R u34 (R Z1729 u2 2) 34),(R u63 Z2811 63),(R Z4049 u126 126)⟩,⟨Z966,(R (R u103 Z2005 103) u119 119),Z3124,Z4145⟩⟩,⟨⟨Z244,Z1224,Z2283,Z3820⟩,⟨Z546,Z1478,(R (R Z2646 u119 119) u123 123),(R Z3987 u96 96)⟩,⟨Z791,(R u103 Z1779 103),(R Z2908 u119 119),(R (R Z4069 u96 96) u109 109)⟩,⟨Z1027,(R u103 Z2043 103),(R Z3198 u190 190),(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1087 18),(R (R Z2112 u107 107) u109 109),(R u63 Z3267 63)⟩,⟨(R u103 Z336 103),Z1274,(R (R Z2378 u109 109) u126 126),Z3915⟩,⟨Z628,Z1532,(R Z2722 u181 181),Z4017⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1875 u39 39),Z2971,Z4095⟩⟩,⟨⟨(R u65 Z118 65),Z1139,(R u43 Z2174 43),Z3488⟩,⟨Z406,(R u92 (R u82 Z1329 82) 92),(R Z2487 u128 128),Z3935⟩,⟨Z701,(R (R Z1629 u28 28) u160 160),(R Z2752 u119 119),(R Z4035 u96 96)⟩,⟨Z948,(R u98 Z1948 98),(R u63 Z3036 63),(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z1184,Z2242,Z3642⟩,⟨Z491,(R u92 Z1429 92),(R u98 (R u82 Z2587 82) 98),Z3955⟩,⟨(R (R (R u15 Z750 15) u47 47) u143 143),(R u98 Z1735 98),(R u63 Z2824 63),(R Z4055 u109 109)⟩,⟨(R u82 Z997 82),(R (R u103 Z2010 103) u119 119),(R u63 Z3128 63),Z4149⟩⟩,⟨⟨Z287,(R Z1232 u96 96),(R (R Z2300 u47 47) u173 173),Z3868⟩,⟨(R (R Z564 u79 79) u107 107),Z1492,Z2679,(R Z3997 u109 109)⟩,⟨Z814,(R u34 Z1801 34),Z2912,(R Z4073 u96 96)⟩,⟨Z1046,(R u103 Z2047 103),(R Z3202 u190 190),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1109 82),(R u34 Z2131 34),(R u63 Z3271 63)⟩,⟨Z353,Z1285,Z2435,Z3921⟩,⟨(R u15 Z633 15),(R (R Z1550 u96 96) u126 126),Z2733,Z4021⟩,⟨(R u82 Z906 82),(R Z1903 u109 109),Z3001,Z4099⟩⟩,⟨⟨(R u65 Z128 65),(R Z1153 u151 151),(R (R (R u43 Z2193 43) u47 47) u171 171),Z3498⟩,⟨(R u1 Z424 1),(R (R Z1363 u28 28) u155 155),Z2512,(R Z3939 u126 126)⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),Z2783,Z4041⟩,⟨Z952,(R u103 Z1986 103),(R (R Z3093 u28 28) u188 188),Z4136⟩⟩,⟨⟨(R u65 Z226 65),Z1192,Z2266,Z3663⟩,⟨Z512,(R (R u92 Z1441 92) u96 96),Z2623,Z3959⟩,⟨(R u15 Z780 15),(R u98 Z1740 98),Z2863,Z4059⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2028,(R u63 Z3138 63),Z4153⟩⟩,⟨⟨(R Z298 u66 66),Z1236,Z2331,Z3900⟩,⟨(R u92 Z597 92),(R Z1496 u95 95),Z2690,Z4004⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1827 98),(R Z2935 u185 185),(R Z4077 u96 96)⟩,⟨Z1057,Z2054,(R u63 Z3236 63),Z1057⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1119 82),(R u98 Z2151 98),Z3317⟩,⟨Z395,(R u18 Z1297 18),(R (R Z2458 u47 47) u176 176),(R Z3925 u96 96)⟩,⟨Z652,(R u63 Z1562 63),Z2743,Z4027⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),(R u63 Z3019 63),(R Z4124 u109 109)⟩⟩,⟨⟨Z172,Z1158,(R u43 Z2224 43),Z3560⟩,⟨(R u65 Z443 65),(R u92 Z1369 92),Z2539,Z3944⟩,⟨Z722,(R u98 (R u65 Z1689 65) 98),(R Z2801 u126 126),Z4045⟩,⟨Z962,(R u103 Z1995 103),(R u92 Z3112 92),(R Z4140 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z1212,(R Z2270 u107 107),Z3691⟩,⟨(R u43 (R u15 Z525 15) 43),Z1464,(R (R Z2641 u119 119) u123 123),Z3983⟩,⟨(R u15 Z784 15),(R u43 Z1754 43),Z2901,Z4063⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u103 Z2039 103),(R u127 Z3163 127),(R Z4157 u126 126)⟩⟩,⟨⟨(R u15 Z308 15),Z1259,Z2337,Z3904⟩,⟨(R u92 Z605 92),Z1501,Z2697,Z4009⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R Z2959 u123 123),Z4085⟩,⟨Z1064,Z2063,(R u63 Z3241 63),Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1074,(R u43 Z2080 43),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u103 Z330 103),Z1268,Z2368,Z3912⟩,⟨Z618,Z1513,Z2710,Z4014⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z2965,Z4092⟩⟩,⟨⟨(R u1 Z103 1),Z1132,(R u98 Z2160 98),Z3327⟩,⟨Z403,(R u82 Z1323 82),(R Z2484 u128 128),Z3932⟩,⟨Z671,(R u63 (R u15 Z1572 15) 63),(R Z2748 u119 119),Z4032⟩,⟨Z934,(R u98 Z1942 98),(R u63 (R u43 Z3030 43) 63),(R Z4129 u109 109)⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1180 u95 95) u119 119),(R u43 Z2231 43),Z3635⟩,⟨(R u65 Z452 65),(R u92 Z1423 92),(R u98 (R u82 Z2577 82) 98),(R Z3951 u109 109)⟩,⟨(R (R (R u15 Z747 15) u47 47) u143 143),(R u98 Z1730 98),(R u63 Z2815 63),(R Z4050 u96 96)⟩,⟨Z967,(R (R u103 Z2007 103) u119 119),(R u63 Z3125 63),Z4146⟩⟩,⟨⟨Z275,Z1227,Z2294,Z3848⟩,⟨(R (R Z560 u79 79) u107 107),Z1482,Z2647,(R Z3988 u96 96)⟩,⟨Z793,(R u103 Z1791 103),(R (R Z2909 u119 119) u128 128),(R Z4070 u96 96)⟩,⟨Z1037,(R u103 Z2044 103),(R Z3199 u190 190),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1103 82),(R (R Z2116 u107 107) u109 109),(R u63 Z3268 63)⟩,⟨(R u103 Z342 103),Z1277,(R (R Z2379 u109 109) u126 126),Z3916⟩,⟨(R u15 Z630 15),Z1534,(R Z2724 u181 181),Z4018⟩,⟨(R u82 Z901 82),(R u103 Z1881 103),Z2989,Z4096⟩⟩,⟨⟨(R u65 Z125 65),Z1145,(R u43 Z2180 43),Z3489⟩,⟨(R u1 Z411 1),(R u82 Z1331 82),Z2488,Z3936⟩,⟨Z705,(R Z1630 u160 160),Z2753,Z4036⟩,⟨Z949,(R u98 Z1949 98),(R u63 (R u43 Z3037 43) 63),Z4133⟩⟩,⟨⟨(R u1 Z207 1),Z1187,Z2261,Z3644⟩,⟨Z497,(R u92 Z1430 92),Z2594,Z3956⟩,⟨Z777,(R u98 Z1736 98),(R Z2829 u39 39),Z4056⟩,⟨(R u92 (R u82 Z998 82) 92),Z2011,(R u63 Z3135 63),Z4150⟩⟩,⟨⟨Z288,(R Z1233 u96 96),(R (R Z2302 u47 47) u173 173),Z3895⟩,⟨Z572,Z1493,Z2680,(R Z3998 u109 109)⟩,⟨Z816,(R u34 Z1810 34),Z2922,(R Z4074 u96 96)⟩,⟨Z1051,Z2051,(R u63 Z3232 63),(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1113 82),(R u34 Z2135 34),(R u63 Z3272 63)⟩,⟨Z384,Z1286,Z2446,Z3922⟩,⟨(R u15 Z634 15),(R (R Z1552 u96 96) u126 126),Z2734,(R Z4024 u109 109)⟩,⟨(R u82 Z907 82),Z1905,Z3007,Z4100⟩⟩,⟨⟨(R u65 Z129 65),(R Z1154 u151 151),(R (R (R u43 Z2195 43) u47 47) u171 171),Z3500⟩,⟨(R u65 Z437 65),(R (R Z1364 u28 28) u155 155),Z2525,Z3941⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),Z2789,Z4042⟩,⟨Z953,(R u103 Z1989 103),(R (R Z3094 u28 28) u188 188),Z4137⟩⟩,⟨⟨(R u65 Z227 65),Z1199,Z2267,Z3665⟩,⟨(R u15 Z518 15),(R (R u92 Z1442 92) u96 96),Z2624,(R Z3960 u126 126)⟩,⟨(R u15 Z781 15),(R u98 Z1742 98),Z2869,Z4060⟩,⟨(R u82 Z1008 82),Z2029,(R u63 Z3139 63),Z4154⟩⟩,⟨⟨Z300,Z1247,Z2332,Z3901⟩,⟨Z598,(R Z1497 u95 95),Z2691,Z4005⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1828 98),(R Z2938 u185 185),(R (R Z4078 u96 96) u126 126)⟩,⟨Z1058,Z2055,(R u63 Z3237 63),Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1120 82),(R u98 Z2152 98),Z3318⟩,⟨Z399,(R u18 Z1306 18),(R (R Z2459 u47 47) u176 176),Z3926⟩,⟨(R (R Z666 u79 79) u109 109),(R u63 (R u15 Z1563 15) 63),Z2744,Z4028⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),(R u63 Z3023 63),(R Z4125 u109 109)⟩⟩,⟨⟨Z185,Z1161,(R u43 Z2227 43),Z3561⟩,⟨(R u65 Z446 65),(R u92 Z1370 92),(R u34 (R u18 Z2551 18) 34),Z3945⟩,⟨Z723,(R u98 (R u65 Z1692 65) 98),(R Z2804 u126 126),Z4046⟩,⟨Z963,(R u103 Z1997 103),(R u92 Z3113 92),Z4142⟩⟩,⟨⟨(R u65 Z237 65),Z1214,(R Z2271 u107 107),Z3756⟩,⟨(R u43 (R u15 Z530 15) 43),(R Z1470 u157 157),(R (R Z2642 u119 119) u123 123),Z3984⟩,⟨(R u15 Z785 15),(R u43 Z1766 43),Z2904,(R Z4064 u126 126)⟩,⟨(R u82 Z1012 82),(R u103 Z2040 103),(R u127 Z3165 127),Z4158⟩⟩,⟨⟨(R u15 Z314 15),Z1262,Z2339,Z3905⟩,⟨(R u92 Z608 92),Z1502,Z2699,Z4010⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),(R Z2960 u123 123),Z4086⟩,⟨Z1065,Z2064,(R u63 Z3243 63),Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1075,Z2100,(R u63 Z3265 63)⟩,⟨Z332,Z1271,Z2370,Z3913⟩,⟨(R u15 Z621 15),Z1515,Z2712,(R Z4015 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1860,Z2966,Z4093⟩⟩,⟨⟨(R u65 Z115 65),Z1133,(R u98 Z2163 98),Z3385⟩,⟨Z404,(R u92 (R u82 Z1325 82) 92),(R Z2485 u128 128),Z3933⟩,⟨Z674,(R u63 (R u15 Z1573 15) 63),(R Z2749 u119 119),(R Z4033 u126 126)⟩,⟨Z935,(R u98 Z1943 98),(R u63 Z3031 63),(R Z4130 u109 109)⟩⟩,⟨⟨Z194,(R (R Z1181 u95 95) u119 119),(R u43 Z2232 43),Z3639⟩,⟨Z455,(R u92 Z1424 92),(R u98 (R u82 Z2583 82) 98),Z3952⟩,⟨(R (R (R u15 Z748 15) u47 47) u143 143),(R u98 Z1731 98),(R u63 Z2817 63),Z4051⟩,⟨Z970,(R (R u103 Z2008 103) u119 119),(R u63 Z3126 63),Z4147⟩⟩,⟨⟨Z276,(R Z1229 u96 96),(R (R Z2297 u47 47) u173 173),Z3854⟩,⟨(R (R Z561 u79 79) u107 107),Z1490,Z2652,Z3990⟩,⟨Z796,(R Z1796 u107 107),(R (R Z2910 u119 119) u128 128),(R Z4071 u96 96)⟩,⟨Z1038,(R u103 Z2045 103),(R Z3200 u190 190),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1107 82),Z2117,(R u63 Z3269 63)⟩,⟨(R u103 Z345 103),Z1280,(R (R Z2380 u109 109) u126 126),(R Z3917 u126 126)⟩,⟨(R u15 Z631 15),(R (R Z1548 u96 96) u126 126),(R Z2726 u181 181),(R Z4019 u96 96)⟩,⟨(R u82 Z902 82),(R u103 Z1882 103),Z2994,Z4097⟩⟩,⟨⟨(R u65 Z126 65),Z1148,(R u43 Z2186 43),Z3491⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),Z2499,Z3937⟩,⟨Z713,(R (R Z1631 u28 28) u160 160),Z2755,Z4037⟩,⟨Z950,(R u98 Z1950 98),Z3071,Z4134⟩⟩,⟨⟨(R u1 Z212 1),Z1190,Z2262,Z3651⟩,⟨Z498,(R u92 Z1436 92),(R Z2616 u179 179),Z3957⟩,⟨(R u15 Z778 15),(R u98 Z1737 98),Z2859,Z4057⟩,⟨(R u82 Z999 82),Z2025,(R u63 Z3136 63),(R Z4151 u126 126)⟩⟩,⟨⟨(R Z295 u66 66),(R Z1234 u96 96),Z2329,Z3896⟩,⟨(R (R Z588 u28 28) u140 140),(R Z1494 u95 95),Z2681,Z3999⟩,⟨Z818,(R u34 Z1812 34),(R Z2933 u185 185),(R Z4075 u96 96)⟩,⟨Z1052,Z2052,(R u63 Z3233 63),(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1114 82),(R u98 Z2145 98),(R u63 Z3273 63)⟩,⟨Z387,Z1288,Z2448,Z3923⟩,⟨Z643,(R u63 Z1557 63),Z2735,Z4025⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),(R Z3016 u126 126),(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1155 u151 151),(R (R (R u43 Z2196 43) u47 47) u171 171),Z3521⟩,⟨(R u65 Z440 65),(R (R Z1366 u28 28) u155 155),Z2537,Z3942⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),Z2795,Z4043⟩,⟨Z960,(R u103 Z1991 103),(R (R Z3096 u28 28) u188 188),Z4138⟩⟩,⟨⟨(R u65 Z231 65),Z1202,Z2268,Z3670⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R u92 Z1446 92) u96 96),Z2630,Z3981⟩,⟨(R u15 Z782 15),(R u98 (R Z1745 u66 66) 98),Z2897,Z4061⟩,⟨(R u82 Z1009 82),Z2031,(R u63 Z3140 63),Z4155⟩⟩,⟨⟨(R u15 Z302 15),Z1248,Z2333,Z3902⟩,⟨(R u92 Z601 92),(R Z1499 u95 95),Z2695,Z4006⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1829 98),Z2947,(R Z4083 u109 109)⟩,⟨Z1059,Z2056,(R u63 Z3238 63),Z1059⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1121 82),(R u98 Z2154 98),Z3319⟩,⟨Z400,(R u92 (R u82 Z1316 82) 92),(R (R Z2460 u47 47) u176 176),Z3927⟩,⟨(R (R Z667 u79 79) u109 109),(R u63 Z1566 63),Z2745,Z4029⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),(R u63 (R u43 Z3024 43) 63),(R Z4126 u109 109)⟩⟩,⟨⟨(R Z188 u66 66),Z1167,(R u43 Z2228 43),Z3613⟩,⟨(R u65 Z447 65),(R u92 Z1375 92),(R u34 (R u18 Z2557 18) 34),(R Z3946 u96 96)⟩,⟨(R u15 Z725 15),(R u98 (R u65 Z1694 65) 98),(R Z2805 u126 126),Z4047⟩,⟨Z964,(R u103 Z1999 103),(R u92 Z3117 92),Z4143⟩⟩,⟨⟨(R u65 Z238 65),Z1215,(R Z2273 u107 107),Z3769⟩,⟨(R u43 (R u15 Z531 15) 43),(R Z1471 u157 157),(R Z2643 u119 119),Z3985⟩,⟨(R u15 Z786 15),(R Z1769 u39 39),(R (R Z2906 u119 119) u128 128),(R Z4065 u96 96)⟩,⟨Z1023,(R u103 Z2041 103),(R (R Z3175 u109 109) u126 126),Z4159⟩⟩,⟨⟨(R u15 Z317 15),Z1264,Z2341,(R Z3908 u109 109)⟩,⟨(R u92 Z610 92),Z1503,Z2700,Z4011⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R Z2961 u123 123),Z4089⟩,⟨Z1069,(R u43 Z2065 43),(R u63 Z3245 63),Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1077 18),(R (R Z2111 u107 107) u109 109),(R u63 Z3266 63)⟩,⟨(R u103 Z333 103),Z1273,(R (R Z2376 u109 109) u126 126),Z3914⟩,⟨(R u15 Z622 15),Z1516,(R Z2721 u181 181),(R Z4016 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1872,Z2969,Z4094⟩⟩,⟨⟨(R u65 Z117 65),Z1135,Z2166,Z3445⟩,⟨Z405,(R u92 (R u82 Z1328 82) 92),(R Z2486 u128 128),Z3934⟩,⟨Z700,(R (R Z1628 u28 28) u160 160),(R Z2750 u119 119),Z4034⟩,⟨Z941,(R u98 Z1944 98),(R u63 (R u43 Z3035 43) 63),(R Z4131 u109 109)⟩⟩,⟨⟨(R u1 Z205 1),Z1182,(R u43 Z2233 43),Z3641⟩,⟨Z486,(R u92 Z1428 92),(R u98 (R u82 Z2586 82) 98),Z3954⟩,⟨(R (R (R u15 Z749 15) u47 47) u143 143),(R u98 Z1732 98),(R u63 Z2821 63),Z4052⟩,⟨(R u18 Z971 18),(R (R u103 Z2009 103) u119 119),(R u63 Z3127 63),Z4148⟩⟩,⟨⟨Z277,(R Z1230 u96 96),(R (R Z2299 u47 47) u173 173),Z3866⟩,⟨(R (R Z563 u79 79) u107 107),Z1491,Z2678,Z3992⟩,⟨Z797,(R u34 Z1800 34),(R Z2911 u128 128),(R Z4072 u96 96)⟩,⟨Z1039,(R u103 Z2046 103),(R Z3201 u190 190),(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1108 82),(R u34 Z2122 34),(R u63 Z3270 63)⟩,⟨(R Z347 u79 79),Z1282,(R u127 (R u103 Z2416 103) 127),Z3918⟩,⟨(R u15 Z632 15),(R (R Z1549 u96 96) u126 126),Z2732,Z4020⟩,⟨(R u82 Z903 82),(R u103 Z1894 103),Z2995,Z4098⟩⟩,⟨⟨(R u65 Z127 65),(R Z1151 u151 151),(R (R (R u43 Z2191 43) u47 47) u171 171),Z3495⟩,⟨(R u1 Z423 1),Z1341,Z2511,Z3938⟩,⟨Z715,Z1659,Z2782,(R Z4040 u109 109)⟩,⟨Z951,(R u103 Z1985 103),(R Z3092 u188 188),Z4135⟩⟩,⟨⟨(R u65 Z225 65),Z1191,Z2265,Z3661⟩,⟨(R Z510 u66 66),(R u92 Z1440 92),(R Z2620 u179 179),Z3958⟩,⟨(R u15 Z779 15),(R u98 Z1739 98),Z2862,Z4058⟩,⟨(R u82 Z1000 82),Z2026,(R u63 Z3137 63),(R Z4152 u126 126)⟩⟩,⟨⟨(R Z296 u66 66),Z1235,Z2330,Z3899⟩,⟨(R (R Z590 u28 28) u140 140),(R Z1495 u95 95),Z2682,Z4000⟩,⟨Z821,(R u98 Z1826 98),(R Z2934 u185 185),(R Z4076 u96 96)⟩,⟨Z1053,Z2053,(R u63 Z3234 63),Z1053⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1115 82),(R u98 Z2148 98),(R u63 Z3274 63)⟩,⟨Z392,(R u18 Z1293 18),(R (R Z2456 u47 47) u176 176),Z3924⟩,⟨Z650,(R u63 Z1560 63),Z2736,Z4026⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),(R Z3017 u126 126),(R Z4102 u126 126)⟩⟩,⟨⟨Z139,Z1156,Z2223,Z3553⟩,⟨(R u65 Z441 65),(R Z1367 u155 155),Z2538,Z3943⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),(R Z2800 u126 126),Z4044⟩,⟨Z961,(R u103 Z1993 103),Z3111,Z4139⟩⟩,⟨⟨(R u65 Z232 65),Z1211,Z2269,Z3690⟩,⟨(R u43 Z522 43),Z1447,Z2636,Z3982⟩,⟨(R u15 Z783 15),Z1746,Z2898,Z4062⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2034 u39 39),(R u127 Z3161 127),Z4156⟩⟩,⟨⟨(R u15 Z305 15),Z1256,Z2335,(R Z3903 u96 96)⟩,⟨(R u92 Z603 92),Z1500,Z2696,Z4008⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1836 98),Z2956,(R Z4084 u109 109)⟩,⟨Z1063,Z2057,(R u63 Z3240 63),Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1126,(R u98 Z2157 98),Z3321⟩,⟨Z401,(R u82 Z1319 82),Z2472,(R Z3930 u109 109)⟩,⟨(R (R Z668 u79 79) u109 109),(R u63 (R u15 Z1569 15) 63),Z2746,Z4030⟩,⟨Z917,(R u98 Z1937 98),(R u63 Z3025 63),(R Z4127 u109 109)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1177 u95 95) u119 119),(R u43 Z2229 43),Z3632⟩,⟨(R u65 Z449 65),Z1381,(R u34 (R u18 Z2560 18) 34),Z3947⟩,⟨(R u15 Z729 15),(R u98 (R u65 Z1695 65) 98),(R u63 Z2808 63),Z4048⟩,⟨Z965,(R u103 Z2002 103),(R (R Z3118 u123 123) u128 128),Z4144⟩⟩,⟨⟨(R u65 Z239 65),Z1218,Z2281,Z3773⟩,⟨Z541,(R Z1473 u157 157),(R (R Z2645 u119 119) u123 123),Z3986⟩,⟨(R u15 Z787 15),(R u103 Z1778 103),(R (R Z2907 u119 119) u128 128),(R Z4066 u96 96)⟩,⟨Z1025,(R u103 Z2042 103),Z3194,Z4160⟩⟩,⟨⟨(R Z323 u39 39),Z1265,Z2343,Z3909⟩,⟨(R u92 Z611 92),Z1504,Z2703,Z4012⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),(R Z2962 u123 123),Z4090⟩,⟨Z1070,(R u43 Z2076 43),(R (R u63 (R Z3247 u47 47) 63) u191 191),Z1070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
