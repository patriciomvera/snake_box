import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 8389107741) (lf 3129438) (lf 141838208024582)) (node (lf 11879456911) (lf 12322848423588720623686) (lf 3490145) (lf 11879456911)) (node (lf 15100797085) (lf 121510733439179) (lf 138549069316126) (lf 15100797085)) (node (lf 1360113478899417102) (lf 1630361895557480490) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 11208417415) (lf 1630279) (lf 3293463) (lf 11208417415)) (node (lf 14161436819) (lf 62128917192781) (lf 3482023) (lf 14161436819)) (node (lf 96218610196615) (lf 68725987057693) (lf 2064508) (lf 96218610196615)) (node (lf 7583703057) (lf 132507057873069) (lf 7583703057) (lf 7583703057))) (node (node (lf 13624500363) (lf 15638012041) (lf 3457327) (lf 13624500363)) (node (lf 50031738724379) (lf 8265082710607389065360) (lf 3359103) (lf 50031738724379)) (node (lf 129204361732267) (lf 6510338139) (lf 129204361732267) (lf 129204361732267)) (node (lf 12550824083) (lf 132506990739664) (lf 12550824083) (lf 12550824083))) (node (node (lf 113809185431687) (lf 5436448843) (lf 3473729) (lf 113809185431687)) (node (lf 120409073868947) (lf 16443416787) (lf 86871887822876) (lf 120409073868947)) (node (lf 7315234829) (lf 196819561267238) (lf 7315234829) (lf 7315234829)) (node (lf 1414162721943142426) (lf 958553) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 9799024774) (lf 139100906021037) (lf 3293443) (lf 9799024774)) (node (lf 3422740499) (lf 114912858300559) (lf 3457383) (lf 3422740499)) (node (lf 1286289) (lf 120960977551514) (lf 1523770) (lf 1286289)) (node (lf 97318524510351) (lf 129758144315562) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 145140366778374) (lf 13423403142) (lf 3490079) (lf 145140366778374)) (node (lf 1237015) (lf 132505178595533) (lf 3424627) (lf 1237015)) (node (lf 15637815465) (lf 123709890977949) (lf 138553095848026) (lf 15637815465)) (node (lf 132503030849705) (lf 1080994218401956012) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 25840603766799) (lf 50033081278475) (lf 3277107) (lf 25840603766799)) (node (lf 50029859659787) (lf 6107586579) (lf 3473791) (lf 50029859659787)) (node (lf 129205167055019) (lf 6376087583) (lf 129205167055019) (lf 129205167055019)) (node (lf 12685058197) (lf 1085497268139327664) (lf 12685058197) (lf 12685058197))) (node (node (lf 96217938911371) (lf 7315529805) (lf 3227973) (lf 96217938911371)) (node (lf 10478164998020038606868) (lf 16443416725) (lf 1277980) (lf 10478164998020038606868)) (node (lf 15906218155) (lf 860233) (lf 15906218155) (lf 15906218155)) (node (lf 102816351084699) (lf 68726792364093) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 2617434119) (lf 499761) (lf 3482023) (lf 2617434119)) (node (lf 5570453523) (lf 114363102445710) (lf 3178861) (lf 5570453523)) (node (lf 1417385) (lf 53332555817037) (lf 123159127523406) (lf 1417385)) (node (lf 96768768688270) (lf 68726792478765) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 2885902347) (lf 7047094345) (lf 3227941) (lf 2885902347)) (node (lf 1302679) (lf 114912858284177) (lf 3424633) (lf 1302679)) (node (lf 58827026571307) (lf 139103322218709) (lf 131957099724906) (lf 58827026571307)) (node (lf 797232803100295312) (lf 62129722695761) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 43432789794827) (lf 129207314784459) (lf 3391803) (lf 43432789794827)) (node (lf 102814874558611) (lf 14631461010) (lf 86871082516496) (lf 102814874558611)) (node (lf 1053937981860438154) (lf 1585320401457348696) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1466535) (lf 203416228479026) (lf 1466535) (lf 1466535))) (node (node (lf 113810124955783) (lf 14832738507) (lf 3457359) (lf 113810124955783)) (node (lf 14832607389) (lf 15101272277) (lf 131951865233436) (lf 14832607389)) (node (lf 15906349229) (lf 16108036264) (lf 15906349229) (lf 15906349229)) (node (lf 103366643761306) (lf 1711436585126035516) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 13355786375) (lf 1679561) (lf 3293449) (lf 13355786375)) (node (lf 12013723795) (lf 53331750412361) (lf 3285391) (lf 12013723795)) (node (lf 1368103) (lf 68725987057749) (lf 1785946) (lf 1368103)) (node (lf 3288719405) (lf 13429788191944845393964) (lf 3288719405) (lf 3288719405))) (node (node (lf 11476787339) (lf 15638012103) (lf 3211559) (lf 11476787339)) (node (lf 118757323341960) (lf 132506252353741) (lf 3375485) (lf 118757323341960)) (node (lf 58827831861259) (lf 139103053652125) (lf 58827831861259) (lf 58827831861259)) (node (lf 3959840787) (lf 1657386792527724592) (lf 3959840787) (lf 3959840787))) (node (node (lf 96216999387275) (lf 129207314768011) (lf 3350935) (lf 96216999387275)) (node (lf 120407194820755) (lf 7852499029) (lf 123154966773776) (lf 120407194820755)) (node (lf 7315234859) (lf 123709823844560) (lf 7315234859) (lf 7315234859)) (node (lf 33539064487979) (lf 139104664330421) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 7600842263877932630150) (lf 15906513101) (lf 3391835) (lf 7600842263877932630150)) (node (lf 1288081172555022350) (lf 12765570287955625001034) (lf 119857371365406) (lf 1288081172555022350)) (node (lf 26941189349391) (lf 59930564976683) (lf 26941189349391) (lf 26941189349391)) (node (lf 4094124061) (lf 139104597409980) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 1138823) (lf 103916399665309) (lf 3162371) (lf 1138823)) (node (lf 7674638247921714299016) (lf 12322848423588720623630) (lf 3514795) (lf 7674638247921714299016)) (node (lf 1302673) (lf 121510733373595) (lf 1425454) (lf 1302673)) (node (lf 1360113478899384334) (lf 130307900137643) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 13355901063) (lf 5302198343) (lf 3375389) (lf 13355901063)) (node (lf 7748434236364146507923) (lf 62128917192777) (lf 3539313) (lf 7748434236364146507923)) (node (lf 11745419399) (lf 123709890978005) (lf 123159932829786) (lf 11745419399)) (node (lf 97318524526737) (lf 139104127639725) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 918828892453707914) (lf 1663051) (lf 3506479) (lf 918828892453707914)) (node (lf 32437673615379) (lf 8855378520966094717072) (lf 3383707) (lf 32437673615379)) (node (lf 102815948431499) (lf 6510338127) (lf 102815948431499) (lf 102815948431499)) (node (lf 12685058227) (lf 132506990739632) (lf 12685058227) (lf 12685058227))) (node (node (lf 96217938927759) (lf 6241755211) (lf 3522881) (lf 96217938927759)) (node (lf 120409073868939) (lf 14832836821) (lf 95667980976156) (lf 120409073868939)) (node (lf 11879686315) (lf 196819158614054) (lf 11879686315) (lf 11879686315)) (node (lf 103916399648939) (lf 860249) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 1105927) (lf 139100906021021) (lf 3326211) (lf 1105927)) (node (lf 5570224147) (lf 114363102478534) (lf 3359083) (lf 5570224147)) (node (lf 1843357) (lf 120410617757850) (lf 123157785346106) (lf 1843357)) (node (lf 96218744414351) (lf 15772237994) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 9731907719) (lf 1646665) (lf 3522847) (lf 9731907719)) (node (lf 152833659912198) (lf 114912858316945) (lf 3473779) (lf 152833659912198)) (node (lf 15637749897) (lf 139103053766869) (lf 128657893703776) (lf 15637749897)) (node (lf 132503030849681) (lf 1135037413930401964) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 43432789811215) (lf 12175328519691929477130) (lf 3309875) (lf 43432789811215)) (node (lf 50031738740763) (lf 1522266157712302098) (lf 3506559) (lf 50031738740763)) (node (lf 129204361715851) (lf 6375989279) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443220149) (lf 203417436569682) (lf 16443220149) (lf 16443220149))) (node (node (lf 113810124955787) (lf 7315628109) (lf 3293509) (lf 113810124955787)) (node (lf 10478164998020038606860) (lf 1777753) (lf 119857237147676) (lf 10478164998020038606860)) (node (lf 12685025453) (lf 7584161865) (lf 12685025453) (lf 12685025453)) (node (lf 846779546229620890) (lf 1711436585663037532) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 4764917767) (lf 21475328048) (lf 3514795) (lf 4764917767)) (node (lf 10403094675) (lf 113813011087502) (lf 3244397) (lf 10403094675)) (node (lf 1482921) (lf 68725987057755) (lf 128656685744206) (lf 1482921)) (node (lf 96768768655502) (lf 68727060930637) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 5033385995) (lf 5973286921) (lf 3309861) (lf 5033385995)) (node (lf 1237127) (lf 132506252353743) (lf 3449251) (lf 1237127)) (node (lf 58827831877675) (lf 139103322218701) (lf 138554169589866) (lf 58827831877675)) (node (lf 1080961229026328744) (lf 62129722695729) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 25840603750407) (lf 129207314800843) (lf 3473723) (lf 25840603750407)) (node (lf 102814874558603) (lf 1744981) (lf 95667175669776) (lf 102814874558603)) (node (lf 1053944578930204810) (lf 1585320401457348688) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1368215) (lf 2007157) (lf 1368215) (lf 1368215))) (node (node (lf 113811198697607) (lf 15906480331) (lf 3490127) (lf 113811198697607)) (node (lf 52228882915343) (lf 15101272265) (lf 138548935098396) (lf 52228882915343)) (node (lf 15906218125) (lf 15638003880) (lf 15906218125) (lf 15906218125)) (node (lf 102816283967642) (lf 139104664527069) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 10134610055) (lf 1745097) (lf 3522833) (lf 10134610055)) (node (lf 14161207443) (lf 62128917192783) (lf 3375473) (lf 14161207443)) (node (lf 3154436103) (lf 53332555767837) (lf 1835104) (lf 3154436103)) (node (lf 3288719377) (lf 13429788193594314162220) (lf 3288719377) (lf 3288719377))) (node (node (lf 13624270987) (lf 14564335817) (lf 3162411) (lf 13624270987)) (node (lf 1269787) (lf 132505178579089) (lf 3391869) (lf 1269787)) (node (lf 10994520702001000833034) (lf 8265136760400524181660) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 168229171781650) (lf 1657386792259289136) (lf 168229171781650) (lf 168229171781650))) (node (node (lf 113809185431691) (lf 981897982156300426) (lf 3375425) (lf 113809185431691)) (node (lf 102815008776331) (lf 7852433429) (lf 128652524994576) (lf 102815008776331)) (node (lf 4094042157) (lf 876643) (lf 4094042157) (lf 4094042157)) (node (lf 33539064422427) (lf 16913440948) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 1187857) (lf 15906611405) (lf 3490139) (lf 1187857)) (node (lf 10671579279) (lf 12765570287955625000986) (lf 123155906297886) (lf 10671579279)) (node (lf 26941189316623) (lf 1630362445917470794) (lf 26941189316623) (lf 26941189316623)) (node (lf 8389107771) (lf 139104597278908) (lf 8389107771) (lf 8389107771))))) (node (node (node (node (lf 1204359) (lf 139100906021045) (lf 3187075) (lf 1204359)) (node (lf 1204243) (lf 12322848423038629232654) (lf 3359079) (lf 1204243)) (node (lf 1843359) (lf 120960977617098) (lf 123156980039726) (lf 1843359)) (node (lf 1360112928808026126) (lf 15839617226) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 13356032135) (lf 5302181895) (lf 3359007) (lf 13356032135)) (node (lf 12147925139) (lf 62128917192721) (lf 3359091) (lf 12147925139)) (node (lf 11879653543) (lf 123709890977997) (lf 128657491050586) (lf 11879653543)) (node (lf 132503030849709) (lf 139104396091597) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 1171471) (lf 50033081294923) (lf 3522863) (lf 1171471)) (node (lf 50029859659795) (lf 1728595) (lf 3408255) (lf 50029859659795)) (node (lf 129205167038635) (lf 6510338079) (lf 129205167038635) (lf 129205167038635)) (node (lf 12148170901) (lf 132506990543024) (lf 12148170901) (lf 12148170901))) (node (node (lf 113810124972175) (lf 7315497035) (lf 3547567) (lf 113810124972175)) (node (lf 8043492070650799079562) (lf 16443449557) (lf 102265050841116) (lf 8043492070650799079562)) (node (lf 12684992683) (lf 1908841) (lf 12684992683) (lf 12684992683)) (node (lf 103916399648923) (lf 206715971502168) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 2617319431) (lf 851282596235411612) (lf 3350935) (lf 2617319431)) (node (lf 3422773267) (lf 936862535504150670) (lf 3391851) (lf 3422773267)) (node (lf 1843345) (lf 1810525) (lf 138550948364346) (lf 1843345)) (node (lf 792729753094504590) (lf 1941613) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 900812294115631238) (lf 5973286983) (lf 3178789) (lf 900812294115631238)) (node (lf 10671546515) (lf 123709085573321) (lf 3252619) (lf 10671546515)) (node (lf 1044931881915957384) (lf 139103053766861) (lf 131956428636256) (lf 1044931881915957384)) (node (lf 132503030833297) (lf 1135039063399170220) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 43433863553039) (lf 120410416455883) (lf 3326259) (lf 43433863553039)) (node (lf 102815008792731) (lf 120410819158163) (lf 3539327) (lf 102815008792731)) (node (lf 129205167022219) (lf 1843297) (lf 129205167022219) (lf 129205167022219)) (node (lf 1098981675319574676) (lf 203417436569650) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 113811198697611) (lf 7315496973) (lf 3342661) (lf 113811198697611)) (node (lf 12684861595) (lf 6510288981) (lf 123155772080156) (lf 12684861595)) (node (lf 15906250925) (lf 132506789159081) (lf 15906250925) (lf 15906250925)) (node (lf 103366643826858) (lf 1711436585663037500) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 4765048839) (lf 696397) (lf 3547567) (lf 4765048839)) (node (lf 12013707411) (lf 1712209) (lf 3309933) (lf 12013707411)) (node (lf 1482925) (lf 53332555816989) (lf 131955220676686) (lf 1482925)) (node (lf 96218677297294) (lf 68727060930605) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13624254603) (lf 14027399367) (lf 3326245) (lf 13624254603)) (node (lf 10671546515) (lf 123709085573265) (lf 3187075) (lf 10671546515)) (node (lf 58827831894059) (lf 139103322218653) (lf 138554572243056) (lf 58827831894059)) (node (lf 1080961228892078224) (lf 1657386792527921232) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 43432789794823) (lf 120410416439435) (lf 3506491) (lf 43432789794823)) (node (lf 120409073885339) (lf 5973385299) (lf 113259361976336) (lf 120409073885339)) (node (lf 4094009387) (lf 1585320401457315920) (lf 4094009387) (lf 4094009387)) (node (lf 11946737814) (lf 1024117) (lf 11946737814) (lf 11946737814))) (node (node (lf 113811198828687) (lf 13758980237) (lf 3162451) (lf 113811198828687)) (node (lf 1288081172555055126) (lf 1794139) (lf 113260301500446) (lf 1288081172555055126)) (node (lf 1433647) (lf 1925227) (lf 1433647) (lf 1433647)) (node (lf 1548349) (lf 139104127525053) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11208351879) (lf 1745101) (lf 3162391) (lf 11208351879)) (node (lf 12013756563) (lf 53331750412305) (lf 3441009) (lf 12013756563)) (node (lf 161631296610310) (lf 68725987057741) (lf 1917034) (lf 161631296610310)) (node (lf 7583703087) (lf 139104396091627) (lf 7583703087) (lf 7583703087))) (node (node (lf 11476885643) (lf 15638077641) (lf 3309867) (lf 11476885643)) (node (lf 32437673631771) (lf 132506252353737) (lf 3416479) (lf 32437673631771)) (node (lf 10994736881380184383498) (lf 9298154428528259072156) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12550840499) (lf 132507057856721) (lf 12550840499) (lf 12550840499))) (node (node (lf 87420906365063) (lf 1053955576194228362) (lf 3408193) (lf 87420906365063)) (node (lf 120407194820747) (lf 14564368595) (lf 131951059927056) (lf 120407194820747)) (node (lf 7315267629) (lf 196819561496646) (lf 7315267629) (lf 7315267629)) (node (lf 1414163272303001626) (lf 16443408564) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 10035389090457605750796) (lf 15906480269) (lf 3318163) (lf 10035389090457605750796)) (node (lf 87421510402190) (lf 12765570287955624935450) (lf 128653464518686) (lf 87421510402190)) (node (lf 25841409253391) (lf 1630362445917470762) (lf 25841409253391) (lf 25841409253391)) (node (lf 68723570860061) (lf 139104060407996) (lf 68723570860061) (lf 68723570860061))))) (node (node (node (node (lf 1204363) (lf 103916399599773) (lf 3260675) (lf 1204363)) (node (lf 1812127763) (lf 114912858300615) (lf 3424615) (lf 1812127763)) (node (lf 15100797073) (lf 120960977617050) (lf 131953073193006) (lf 15100797073)) (node (lf 97318524510375) (lf 15839617194) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 7305658333200028598407) (lf 113812943986823) (lf 3408159) (lf 7305658333200028598407)) (node (lf 954862087519248530) (lf 123709085573325) (lf 3391859) (lf 954862087519248530)) (node (lf 15637749927) (lf 139103322218715) (lf 131956025983066) (lf 15637749927)) (node (lf 97318524493969) (lf 139104396091565) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 17043571204103) (lf 58829979639883) (lf 3162419) (lf 17043571204103)) (node (lf 32437673615371) (lf 6107603027) (lf 3441023) (lf 32437673615371)) (node (lf 102816082649227) (lf 6376087631) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443154611) (lf 132506722107568) (lf 16443154611) (lf 16443154611))) (node (node (lf 113811198713999) (lf 6241787981) (lf 3178821) (lf 113811198713999)) (node (lf 8043618171440365453450) (lf 16443482325) (lf 113260167282716) (lf 8043618171440365453450)) (node (lf 11611234445) (lf 925801) (lf 11611234445) (lf 11611234445)) (node (lf 103916399583387) (lf 2072701) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 1543626759) (lf 1135011022027194524) (lf 3416479) (lf 1543626759)) (node (lf 5570256915) (lf 114363102478478) (lf 3457387) (lf 5570256915)) (node (lf 2392108) (lf 53332555817045) (lf 1687630) (lf 2392108)) (node (lf 96768768688294) (lf 68727060930667) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 1138699) (lf 5973352521) (lf 3195173) (lf 1138699)) (node (lf 1237139) (lf 132505178595529) (lf 3375481) (lf 1237139)) (node (lf 1400875) (lf 139103053766813) (lf 138553498501216) (lf 1400875)) (node (lf 132503030800529) (lf 1974385) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 25840603750411) (lf 129206509478091) (lf 3359035) (lf 25840603750411)) (node (lf 120407194837147) (lf 14228807826) (lf 85771570872336) (lf 120407194837147)) (node (lf 837765199746654346) (lf 12986944728738600517712) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12013854871) (lf 203417436438578) (lf 12013854871) (lf 12013854871))) (node (node (lf 96217938911367) (lf 14027432139) (lf 3342667) (lf 96217938911367)) (node (lf 14832345243) (lf 6510288969) (lf 128653330300956) (lf 14832345243)) (node (lf 12684992653) (lf 16108036296) (lf 12684992653) (lf 12684992653)) (node (lf 103366643826842) (lf 1711436585662906428) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 9597689991) (lf 178126521466952) (lf 3383707) (lf 9597689991)) (node (lf 10403111059) (lf 53331750412365) (lf 3342701) (lf 10403111059)) (node (lf 12081004712) (lf 68725718605853) (lf 138552290541646) (lf 12081004712)) (node (lf 1450033) (lf 13429734148749316948012) (lf 1450033) (lf 1450033))) (node (node (lf 10403045515) (lf 14564270279) (lf 3162407) (lf 10403045515)) (node (lf 10671546503) (lf 132505178595473) (lf 3219847) (lf 10671546503)) (node (lf 58827026554891) (lf 139103053717661) (lf 58827026554891) (lf 58827026554891)) (node (lf 1466419) (lf 1657386792527921200) (lf 1466419) (lf 1466419))) (node (node (lf 43433863667727) (lf 129206509461643) (lf 3522875) (lf 43433863667727)) (node (lf 102815008776339) (lf 6241820755) (lf 1179664) (lf 102815008776339)) (node (lf 3020251149) (lf 15101272273) (lf 3020251149) (lf 3020251149)) (node (lf 1531963) (lf 958549) (lf 1531963) (lf 1531963))) (node (node (lf 6420178585566483398790) (lf 14832771277) (lf 3293523) (lf 6420178585566483398790)) (node (lf 1288081172555055118) (lf 52233044189267) (lf 1294366) (lf 1288081172555055118)) (node (lf 26941189349415) (lf 59930565173323) (lf 26941189349415) (lf 26941189349415)) (node (lf 4094124077) (lf 139104597410012) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 13355835527) (lf 14228750536) (lf 3277079) (lf 13355835527)) (node (lf 14161240211) (lf 62127843434513) (lf 3457393) (lf 14161240211)) (node (lf 11745435815) (lf 53332555702301) (lf 1966192) (lf 11745435815)) (node (lf 7583703085) (lf 132507057873101) (lf 7583703085) (lf 7583703085))) (node (node (lf 13624369291) (lf 15638143177) (lf 3359023) (lf 13624369291)) (node (lf 50029859676187) (lf 132506252353681) (lf 3473789) (lf 50029859676187)) (node (lf 102816082665643) (lf 9298167940976408625308) (lf 102816082665643) (lf 102816082665643)) (node (lf 12148170899) (lf 132507057660081) (lf 12148170899) (lf 12148170899))) (node (node (lf 96216999387271) (lf 1053962173263995018) (lf 3440961) (lf 96216999387271)) (node (lf 120409073901723) (lf 14832804051) (lf 138548129792016) (lf 120409073901723)) (node (lf 7315365933) (lf 196819561496614) (lf 7315365933) (lf 7315365933)) (node (lf 1414163272302936090) (lf 958569) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 10035389090457605750792) (lf 44535523139655) (lf 3375457) (lf 10035389090457605750792)) (node (lf 1302685) (lf 12765570287405265141786) (lf 131951999451166) (lf 1302685)) (node (lf 1360113478899417126) (lf 1630362445917274154) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 8389107757) (lf 1139544861982818492) (lf 8389107757) (lf 8389107757))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134e0d0819d09a5 0x14de1498235051d 0x121229cc4d30775 0x130c21244858986) (w 0x14ee261845a884b 0x7ba29ec0cb01e9 0xaac147453f812e 0x118e20a84628a83)) (q (w 0x12722a1c4b30961 0x10fa24ec4b10966 0x6841dd44b18986 0x151e1b383e48a8b) (w 0x104c265c4cb0801 0x152e07c85498852 0x153620b84c10801 0x130c260454f895e))) (q (q (w 0xd542a8c40108fe 0x1556261844e8aa7 0x43c235847d0865 0x10442444557842e) (w 0x151a1b1c3630913 0x14ec21f454f8a9e 0x156612983048a77 0x13042adc4c30935)) (q (w 0x15761b384010776 0x157e15582b1043d 0x124a215c4150855 0xe642188561895a) (w 0x15842344563821e 0x6522b0c2170732 0xc5427845658292 0xd0428c45678a4e)))) (q (q (q (w 0x3da2b5c51b0ad3 0xd9c29c456d8196 0x15be09a81808a73 0xc542b8c0ff09d1) (w 0xeea2b9c3530a32 0x126c1aa857587c6 0x12d4223457788fe 0x64401d8388888f)) (q (w 0x5940b483f88713 0x15ee1ce83c08af3 0x12022bec39d0709 0x128423844818906) (w 0x11ce241847288e3 0x12f422e44438886 0x104c22a457f8976 0x160625e845088ab))) (q (q (w 0x87a22ac45508f5 0x10022c1c325055a 0xcc410f44c7898e 0xd1c28c45858666) (w 0x110620884408b0f 0x1626287806b0011 0x16242c5c3430a35 0x143c03a85028b13)) (q (w 0x163e153821e8b1b 0x1646287834b09ed 0x84c2c9c54d08b5 0x111620a84448b2b) (w 0x12ea2cbc32d043d 0x104c2144599897a 0x10a603a80fc8827 0x85a2cdc0750321))))) (q (q (q (q (w 0x103421a459d88ce 0x26c183440d821e 0x167e2a88352886b 0x168606d80d70011) (w 0x168e06d806901f9 0x11e22d2c327060d 0xec03b45a7897a 0x14622d4c2910516)) (q (w 0x13ca2d5c4f70692 0x16522d6c1fb03f2 0xd9c1b045af8402 0x146c1a284f686c3) (w 0x16ce1ad84fc8b63 0x29a2dac35b0a55 0x2fc29141c5838a 0x51c0c845b789da))) (q (q (w 0x8f41b945b980da 0xf1a2ddc3c50786 0x127a2dec23b047e 0xc5c29145bf8822) (w 0xeb22e0c4ed0a5e 0x130c24545c384f2 0x105c22781de8b8b 0x12a625984a88b8f)) (q (w 0xdf41db855b0915 0x129626184a48917 0x156e1bd85c50971 0x7bc0f9816502a1) (w 0x1ac03885a10b93 0x173625a84028b97 0x173e0878001085a 0xf32098c131026e)))) (q (q (q (w 0x12f4253413787aa 0x17461ea8520894f 0x14022e5c1c10b95 0x14ec10945d387aa) (w 0x66c0fd853b8302 0x135c2e58509026a 0x1c4032806b0012 0x1484287858d00ea)) (q (w 0x146c1a185b10a3a 0x100c00045d5808a 0x8d41144403880a 0x36421a80fc880b) (w 0x175e1ea83ce886b 0x10161498405051d 0x140a2ecc16302a5 0x4bc0cb85db8322))) (q (q (w 0x135c0ef82130336 0x103c081844f08ba 0xfbc25c84bb082e 0x113e19081fb07aa) (w 0x17660ca85d90325 0x33c284844f09d1 0x146c29080bb01be 0x17762b585b10baa)) (q (w 0x17742efc0b101f9 0x87a2eac5d50b62 0x105422b45dd855e 0x115e1ea83ee882b) (w 0x3c419f827b0709 0xb7c16780a103de 0x94c06f830b0612 0x17542b5850f0a12)))))) (q (q (q (q (q (w 0x113a2f0c5b10686 0x33c0a784e900ea 0x75c29080bb007a 0x94c1c281690bc2) (w 0x15ac1a185b10a1e 0x10a40a7444f8baa 0xb7c1678007016a 0x5a4227830b0612)) (q (w 0x178412981d7070a 0xd0c2ea856b0a1e 0x94c1c5444f8b62 0xd0c2ea850f0bc3) (w 0xe2a227c56b089e 0x64a2f1c03d007e 0x5a40a785c3077e 0xa3c1c58385004a))) (q (q (w 0x144412980710526 0x15ac22785d50b16 0x37c06c80dd0012 0xe2a2e1c5b10ad6) (w 0x17522f2c0390076 0x15ac2c585110bc2 0x3c40f745e1889e 0x5a413d814f067e)) (q (w 0x28416685e1070a 0x1ac2c4830b0612 0x144403a807104a6 0x113c2ea858b0b62) (w 0xb3a078c5c30ad6 0xb7c07880fd0136 0x15ac2e1830b0612 0x162c28840f18b62)))) (q (q (q (w 0x113c2b580f104a6 0x94c28740f18baa 0xe1a19fc58b0ad6 0x1044230444f873a) (w 0x170e1e983f68b13 0xfda2c4c589093d 0x1140c045d5873a 0x52407e85030bc3)) (q (w 0x84c0fc850901be 0x105c208843f08c2 0x6841da849b093e 0x13a428f8367054a) (w 0x4bc1c6839d09ae 0xe14058810301fe 0x179e19f80f10716 0x52407e85e10a09))) (q (q (w 0x84c0fc850b01be 0x105c208843f08c2 0x6841db849b093e 0x1364276852d06ce) (w 0x3fc097838d073a 0xe2c1c280b10206 0x16c419f80f10bce 0xcac2cb433f8ad6)) (q (w 0x14162c5850e893f 0x170a285c2e507b9 0x123a2cbc3cb071a 0x170e22984a18942) (w 0x17861fe81cb07ed 0x179e0b4816d0321 0x17a60b2816b0321 0x6422f5c5e707fa))))) (q (q (q (q (w 0xf40ca45ed824a 0x12f424645d98bb2 0x77c2e1837c8bdf 0x17641ad8503026a) (w 0xfdc01281f5071a 0xb84004850907f6 0xb3c05d80dd01be 0x127c18284350612)) (q (w 0x16c419f80f10a3a 0xa4c14782350ad6 0x7e40ef44358a0a 0x170e247841108a6) (w 0xdfa2f8c2e1059d 0xabc14845c38b86 0x17d61df83a88be7 0x15ac2d880df0bbd))) (q (q (w 0x17e605885b08bef 0xdfc0fa838d07f9 0x1146246845103be 0xa4408b85f50bc1) (w 0x17ac0c880250242 0x4bc09a85030bb2 0x48408b448d8a3a 0x135a2ecc5d90bd6)) (q (w 0x17d60cd85e18206 0x72c2ec85030426 0x123c1bf838d07ee 0x7d40ef84530822) (w 0x1234228840f08ba 0x93412a80d90012 0x2ec2b583030a0a 0x14242d885f901fa)))) (q (q (q (w 0x90c19f851d0bee 0x170a1bfc0f1086a 0x12341bf83fd071a 0x33c181800909d2) (w 0x17e407e80bb01b2 0x95428e85f70a12 0x141421a8243049a 0x16c419f80f10ad6)) (q (w 0x3c62e58508819f 0x105c22d821303f2 0xcfc0228181087e 0x162c2c6819b02ea) (w 0x3fc274806509ae 0x141403580710012 0x3c21bfc5b1019e 0x1c4004837f026a))) (q (q (w 0x141428e817500d6 0x16c419f858b0b1a 0xb9c1fe40cf819e 0xcfe25a847481e3) (w 0xdfe10b82cb08ce 0x160a207c3d50a2d 0xacc1ac44118646 0x141c0cd84dc882f)) (q (w 0x10fe0ba819d086b 0xfc221ac4d30869 0x12cc2434451871e 0x11d601b828e88a7) (w 0xa3a243c3250609 0x9c4183448d80ea 0x6d608a81b4891f 0xf041e2812906e5))))))) (q (q (q (q (q (q (w 0x134e15983c48967 0xfc2282c59706f5 0xab42c745078ab6 0x15ae03a82928ab7) (w 0x119a2c1c2b30515 0x119e10b80010b9a 0x143a15ec2bd043d 0xb941fb45878b0e)) (q (w 0x146406084e88b17 0x1636129828a8183 0x155a2c7c32707f5 0xfc416d826d02c2) (w 0x12e407480eb07de 0x123c18540e98846 0x58625e842681d7 0x1312136c55106a1))) (q (q (w 0x100417c82db8b4e 0x91412484668847 0x80405f80e8848b 0xc1401f825c81d3) (w 0x71c1ee4249860e 0x119e13d83aa884f 0x123e1b283d307c9 0x11e22a8c38f06f5)) (q (w 0x32c17e853d02c2 0xbcc178821e82c3 0xaf615c82bc85e3 0x16a2179c5ed0329) (w 0x11d223cc291003a 0x152407a4475807e 0x14f60fa81f081eb 0x10022a4c29906a9)))) (q (q (q (w 0xc841364597898a 0x16c6189826c8b53 0x100425d84bd0989 0x85a25ec3eb0977) (w 0x1ac07e446d88da 0x15fe2bf83f0898b 0xd4a264c4c90801 0x130626084c308fe)) (q (w 0x10040f084150999 0xa3c00f828a83c3 0xd4a261c2b3003f 0x7c11445c38536) (w 0x9e41ac45cb8516 0xd9c1ae45cd84f6 0x11a623482168bb3 0x121a1a0c3410b61))) (q (q (w 0x11ac10b448784a2 0xd7423e8223042f 0x16c61a4840088d7 0x11ea2b0c15d0ac1) (w 0x38c185447b8906 0xe14020825a8907 0x13042d845ed870e 0xc342cf44c18626)) (q (w 0x100416d82fa8b63 0x25604a81c485b7 0x13020e2c5690ae5 0x10240004345868a) (w 0x102e20580008813 0x43a000c4070001 0x10bc0874407885a 0x10be218810e885b))))) (q (q (q (q (w 0x1002087c433021d 0x119420d4401899a 0x107625a841c8837 0x10ea218c4b5086d) (w 0x12dc2164433896a 0x10be256842e885b 0x221bc4ad08d1 0x11f420c40018932)) (q (w 0x108623e84208833 0x102221dc47d08ed 0x11f410b440988fa 0x113622c844c842f) (w 0x109a205c4590815 0xd240b0442785c2 0x4441b983c682c3 0x12cc22cc3ab02da))) (q (q (w 0x11a610883ec88cb 0x165c2df8599076e 0x91c21144778992 0x11f611785568847) (w 0x112a24cc3690aad 0xf40a8444b8876 0x1c04f85c8895b 0x12de12685ca896b)) (q (w 0xa44145803b04bd 0xf1c0b683aa8983 0x5c41d444cd8782 0x7fc206456987f6) (w 0x17de01c81508ae7 0x9122fcc2c5060d 0xddc1f542458592 0xbe62cc82f90796)))) (q (q (q (w 0xeb21bbc2e107f5 0xe141c585fb82d2 0x17fe00e80088bfb 0x57c1cb82170929) (w 0xb601680b8892b 0xe4e1ca83930aad 0x17f21cac56907ed 0x7ec2ca456984a6)) (q (w 0x18060e583fc8bfb 0xfdc1fe81cb07b9 0x181613883848c07 0x181e123835b06f5) (w 0xcde19b8339043d 0x162a19cc40d092d 0x162e30182e385c6 0xe5a304c38f07d5))) (q (q (w 0x8d41e043978926 0x8f41e1460b8472 0x9cc12e460d878a 0x184614d85528c1f) (w 0xf341e580910595 0xeec13585608c27 0xdea2b0c367076a 0x182230ac26b04c6)) (q (w 0x8240a8460987aa 0x3540f7461783e6 0x8ec11f857a8c33 0x53406981f08477) (w 0xc2404f82ce8c37 0xc9412884870c3b 0x8fc2664251843a 0xf261c683c8864b)))))) (q (q (q (q (q (w 0x12d2074c31701d1 0xd941e444878142 0x12d630e83048793 0xe94301461d84e6) (w 0x188612e83088c3f 0x9241678007013e 0x18961ce85ec8c47 0x17ea2a2c29f0a89)) (q (w 0x17ee1c2838b04f6 0xc2416282430a09 0x7ec1094505860e 0xe8c10483fc8c4f) (w 0x131c25483ca8c53 0x91616382448c57 0x87a316c17107f5 0xe9c1fc462f84ee))) (q (q (w 0x17ec10e84b48c63 0x8dc2e544b58ad2 0xd6c1ae45fb8516 0xb9c17085588c67) (w 0x12d612984b48ab3 0x10321ffc42707fd 0x93c2a04427833e 0x150613983c0849f)) (q (w 0x87a154c2a90bb9 0x8ee1ce823b05c6 0x1332171c27308b1 0xb8c25944598a82) (w 0x15060f2830685c7 0xf92224c4490375 0x87430f45dd895e 0x18d613c821e8c3f)))) (q (q (q (w 0x77a31bc21d0751 0x1134236445588aa 0x284167444d8376 0x18ee0a381f08c73) (w 0x7ca31ec1f90b29 0xe3c245463f8292 0x190609781908917 0x189a321c36b0725)) (q (w 0x664203457f8afe 0x191e134839a8c8b 0x7ca324c199021d 0x7c20e1c1f10386) (w 0x17c0c9464b81aa 0xc2404f83048c9b 0x193e0a9818e813f 0x96a328c26f04bd))) (q (q (w 0x194e1c5838704e6 0x2760f8809d03d9 0x3da0b5c16b0789 0xf7232ac0bf0692) (w 0x127c183465785c2 0xc9619282e28cb3 0xdf232dc2af0515 0x6942dd465d871a)) (q (w 0x5dc1be465f8222 0x122425083b706be 0x11140c046618b7e 0x19962a8852e8cc7) (w 0x18ba333c26f0581 0x18be185830905be 0x19441484235846a 0x5560aa85ce8ca3))))) (q (q (q (q (w 0x19a60fc832f09d1 0x8d61498235051d 0xf2a2e7c11b0b9d 0x129c1e7466b86b6) (w 0x19b6222817e879f 0xe020e3c1c707f1 0x40c26c466f8486 0x19ce0b883ac8ce3)) (q (w 0x2233ac19b0c4d 0x7ba33bc0b7016a 0xb7c18446178c2e 0xb3a241c483059e) (w 0x66c26b467985be 0x17ce11385f28cf7 0xabc26682390521 0xcac1bb86588cfb))) (q (q (w 0x4640bf432b8436 0xabe157822886ef 0x33a33fc2390451 0x1a0e2d58681820a) (w 0xf32342c2370451 0x9cc1c5468786b6 0x15c2684689870e 0x12426a468b809a)) (q (w 0x152a345c68b09ea 0x16a4278468d80ae 0x804276468f8a6a 0x1a4e1d083868d23) (w 0x1a241c3867303e1 0x4ec204843c8ce7 0x63c01b85fe8277 0x36c0f8443d8322)))) (q (q (q (w 0x7c404e843c8bff 0xf7234bc13f0d2b 0xff434cc3f905ce 0xf1c13c83aa8d37) (w 0x35c07e42798786 0x1bc00440ad815a 0x284185469d80d2 0xe8c34c86288143)) (q (w 0x3c41ee46298412 0x18b631683f681e3 0xe1a32fc3a70cbd 0x7c21d1c1410746) (w 0xf6a2f4c13f0bd2 0xa9428a40f181e2 0xc5427943db853a 0xe842dd46998626))) (q (q (w 0x1a7e15e83c68743 0x54a350c39d0785 0x68c08b403d807a 0x62c0f946a389b6) (w 0xc2c075825c8d4b 0x13ac190852881d7 0xf5426f44eb8d32 0x1a9e13d83a88d33)) (q (w 0xe2a329c1490ca5 0x86c19e46a98292 0x13ac2e0433d8432 0xfe435383fa8b83) (w 0x1936090864c8d4f 0x1aae00d80210325 0x9dc2c2849f0675 0x1a4a13bc2e7066e)))))))) (q (q (q (q (q (q (q (w 0x5060df81170282 0xed40ad826708f9 0x6fe1db83ed07d6 0x36119800d0051) (w 0x55c0068419021d 0xb02006c07d00fe 0xd9c1db4029843a 0x45a03fc19d00fb)) (q (w 0x192a0abc1ad035e 0x18042ea41ad8416 0x9dc1fe4233873a 0xaf41ac427787f2) (w 0xb9e12382fc8583 0xdf219bc0d5060d 0x94c147433b826a 0xad4033828e876b))) (q (q (w 0xd6c1b184c88833 0x11f60b885ba86c7 0x180610d821d0585 0x192e06c80dd0011) (w 0x63a356c2470a65 0x52c1c440398072 0xe601c81928713 0x1abe09481270325)) (q (w 0x14da33ec2190cf9 0x3f2358c21904be 0x1a9605a81c10d4a 0x102a359c0350085) (w 0x87a35ac46d009e 0xd242b646b787b2 0x18a608a86288693 0x12da1d0c1110741)))) (q (q (q (w 0xd0c2e144b78432 0x108e1a384228b87 0x97a35cc1690751 0x106235dc03f0606) (w 0x57c2ab441984a6 0x1af61ad835e8aaf 0x139a00ac0150239 0x54a08ec4cf053a)) (q (w 0x54e0c7803902d2 0x15aa35fc2190755 0xdca157c48d055e 0x1ac4114448d8d7e) (w 0x1afe02084048ad7 0x87416f82c306b1 0x1040a742c38436 0x1b0e1c386c1870a))) (q (q (w 0x1442362c0710be5 0x14da363c4d9053e 0x1a241d646c984a6 0x2dc0ea43ad870e) (w 0x95c20246cb8246 0x91c1c042578006 0x1b3e04b80e48d9b 0x752021c27d0085)) (q (w 0x12b40f7427d823e 0xe9c0788630895b 0x1b4619383fc8c63 0x45a369c149070d) (w 0xf5429a46d5837a 0x7c401f80e48daf 0xd5c2fd46d9813a 0x38405081ee86af))))) (q (q (q (q (w 0x17ee06a83088143 0x7cc36a820703e1 0x1b7601b80088db7 0x1a9c34d863707b9) (w 0x1b7600d86dc8c6f 0x1b7e31b816d0d35 0x1b861d6816d070d 0xa3a246c48d04f1)) (q (w 0x6f431b46e38082 0x12ee25d84568dcb 0x7ba373c0e10879 0x11cc14246e9840a) (w 0x4fc04e42858996 0x144412385228dd7 0x60422182828ddb 0x19b633684008887))) (q (q (w 0x33c377c1050b21 0x115622a82fc8de3 0x189a090c1210325 0x160c11c83c7032e) (w 0x16ac212856c8de7 0x40428c845b09ee 0xa3c02283290de6 0x13a40fe857e884b)) (q (w 0x65c305838d084a 0xf1c11b82c1061a 0xaf42c1821f0472 0xaf602484f683fb) (w 0x155a212c319042d 0x155e1dd83b70542 0x15b62d584b50b21 0x11b4150856106a5)))) (q (q (q (w 0x11b22b0c2ed05de 0xe2a2bfc31d0632 0xbbc2a4458384b2 0xc7618e84248a93) (w 0x1032118c23107c9 0x10960ce821303ee 0xbb413682d90a8d 0xed2212c42508da)) (q (w 0xa9428784d700ce 0xdfa379c2950536 0x19ba17bc2f705ae 0x541af437f825e) (w 0x164200ac3670bb2 0x10c400a466f80c6 0x19ba218c407090a 0x12841be466f80ce))) (q (q (w 0x1bde09783768deb 0xdfe0f9837f0611 0x154a063c0c70805 0xe5a379c5190de6) (w 0x42c2744397885e 0x45a05ec0bd085f 0x1bee0d486f9834a 0x1bf6259860b0521)) (q (w 0xacc2e5821b03f9 0x164412985aa83fb 0x30608080c08b97 0x135a37fc10709ad) (w 0x4042744701853a 0x77c02286408e07 0xa9c25b464181ee 0x10ac20a86408e0b)))))) (q (q (q (q (q (w 0x183424f44158802 0x33c19385aa8c83 0x1c26141850e8e0f 0x147a061c0c3018d) (w 0x31e1c6838f09a6 0x134e029804f0811 0xafc385c39d0789 0x6740cd851f09ae)) (q (w 0xacc1e342bf832e 0x1c0e0fc87028e1b 0x154a387c31d0c91 0x10342bf82ef0462) (w 0x12bc25c83ed02ba 0x7ec25d854d0bfa 0x1744284851b019e 0xa6414042318a42))) (q (q (w 0x11bc236824b0446 0xa0603a86668497 0x2a40fa81c703a9 0x8cc186816108aa) (w 0xe740d48187022e 0x58628480cb025e 0x3dc04580470155 0x7640ed83d101ea)) (q (w 0x4c061404786fa 0x11420380f901ee 0x4bc09983630322 0xe340a9837d0232) (w 0x100421581130b76 0x30e1ad85970bde 0x165411986690a31 0x14240cb86fb02c2)))) (q (q (q (w 0x114144870882c3 0x1a842dd82950d5e 0xe1412181610e16 0x11cc32f839d089e) (w 0x191c1be41618996 0xc341e6859f03b2 0xf9c1fc83fd07a6 0xe3402341c783ea)) (q (w 0x43c24b8421038e 0x165426b81f7081a 0x10ac28f81970356 0x165c25385ef0802) (w 0xe432740478a12 0x11c0618117023e 0x197c0b0851d06b6 0x146c067850909ee))) (q (q (w 0xc0c07340478a3e 0x75407e814101de 0x1bec0c381890466 0x30e0a586770352) (w 0x183435780630501 0x30c38586a10b76 0x18e1ce844f070a 0xf8c287827f0aa5)) (q (w 0x90c1b1835f055e 0x54c1bd81190246 0x165c2f7835b071a 0x30e28e84c708a6) (w 0x1834089820d04ed 0x65c06185bb078a 0x18c07f84e90c7a 0x33c28480470cbe))))) (q (q (q (q (w 0x11e28f82310a36 0x158a031c0af0011 0x15dc0fb807d0542 0x14242a685950936) (w 0x1bca073c3750187 0x109c20a85610196 0x11fc0cb83750422 0x13da077c54d0936)) (q (w 0x39c07781a10bc2 0xf9c28d80cf0a12 0xf4c2a740e78a06 0xe342ab83f905da) (w 0x15dc03e81f50546 0x153424d83670b2a 0x10e41ad801481df 0x131c229819f085a))) (q (q (w 0x146c06780ef019e 0x11c11880e70a3a 0x1b0422740158a06 0x8c41ce8175022a) (w 0x5943184047802a 0x113c1c28041029e 0xe7400a8175008e 0x33c06140478462)) (q (w 0x8c41ba83e70a36 0x54023851f033a 0x30e19c839a808f 0x10da073c59503ee) (w 0xd7428782d30446 0xadc15d821f0926 0x183426b839b06ca 0x66c0cc83c3078a)))) (q (q (q (w 0xe3413280e7032e 0xebc1ad833b0702 0x165c2f7813507ce 0x142406784c708a6) (w 0xa84151842481cf 0x39c28f819d0aee 0x33c2a6845b095e 0x39e28e85090a36)) (q (w 0x39a077c2430519 0x5600a8231008e 0xd6c2cb85ef0701 0x9ac0ae8396808f) (w 0x12e42e884bb07da 0x7ec1d785fd0a9a 0x39e1ba85090a42 0x6840a0c10d09ad))) (q (q (w 0x54073851f0bfa 0x11aa073c5090a42 0xb5c287810f0932 0x18541e580c70722) (w 0x174425d835b07da 0x12e42f784a708a6 0x15342cb84c7032e 0x54073851d0bfa)) (q (w 0x39e284852103f6 0x16420a7c1050b55 0x94408285cb03fa 0x5862848015029e) (w 0x15b20d5c1a10dfd 0x148400a8161020a 0x8b41f2416181ce 0xe4424c82f706ba))))))) (q (q (q (q (q (q (w 0xfb416b80910c2a 0x150c335868708ae 0x12142e284a50b32 0xd6c22d845d08be) (w 0x90c1868506838f 0x31c17881fd082e 0x65c0a786f10e0a 0x17441ad81c70c4e)) (q (w 0x142429081fb002a 0x31e0b0851d01ce 0x189c25c819f0861 0x17441ad81c707da) (w 0x1474063851f071e 0x142429081fb02c2 0x19d40a040c781ce 0xe1c0b183a08283))) (q (q (w 0x71c0a041d98d86 0x17440b0851d03f6 0x5429080c701ce 0x30428440c78a12) (w 0x50615986fc81cf 0x58610981f9085d 0x5840cb82110829 0x32c00a854d08b6)) (q (w 0x10ba0e3c5090a32 0xae412d41db8c7a 0xf141c283890566 0x6ac28f41f7873a) (w 0x5840cb81f703f7 0x71c27b854d08b6 0x7de0638509002a 0x5410880bd0829)))) (q (q (q (w 0x83205ec1970a12 0x197c11983fd0202 0x13dc0fd8101873a 0x153422d8161017a) (w 0x31c00a81f7064e 0x18f42b840bd8a12 0x143c112836283ef 0x63c20180750232)) (q (w 0x4cc0dc84070322 0x77c0ee812f0272 0x16040fb81970e06 0x13dc07381338b2e) (w 0x14742848015038e 0x17ac01e40e7817a 0x3dc0cb80450322 0x2ec09984f703b6))) (q (q (w 0x104c2f784a70a0a 0xc9c1ad84cb0b2e 0x142405e851d01ce 0x76a01ec0c7002a) (w 0x140c0638015057e 0x192205ec509007a 0x6e41a481db09a6 0x4d426581e10826)) (q (w 0xdb410f40cb8196 0x1424065801481cf 0xf428180bd0a3a 0x13dc0828014817b) (w 0xafc0b040bd817a 0xc142f883f68197 0xcec121838d013e 0x165c2f7835b008e))))) (q (q (q (q (w 0x32c28e8509026a 0x2f428c83270b26 0x54284803d0a06 0x84403e403d818e) (w 0x1d603a8140817b 0x1d42c383270201 0x32e00a83850b96 0x1d62d580750b0d)) (q (w 0x180c20b82e10491 0xc9c2c583f70c3e 0x1d600a80cb00ea 0x32e01e814f0029) (w 0x17ac33782890c01 0xc1c18280ed041a 0x180c1ac81cb05c2 0xc9c2c583fd07ee))) (q (q (w 0x31c00a80750196 0x3042e34075807a 0x4d42d5821308b6 0x3040ec851c8183) (w 0x140c15983c5032e 0x16ac381858700ea 0x3b62848015007a 0x4540b280f10af1)) (q (w 0x30428e86c3070e 0x1c0c076851f033a 0x31c00a85090b56 0x30603a8503007a) (w 0x195c20b81d90491 0xfdc0e5858b0c3e 0xe12076c32707fa 0x3cc0ef40f18b96)))) (q (q (q (w 0x3c428e81350ade 0x3c61fe81f509ee 0xd6414a81070a71 0x15542df80f10b16) (w 0x84c22d84610962 0x7d4076851f033a 0x140c060832707fa 0x31c00a850900ea)) (q (w 0xbc420b4075807a 0x192c34e80fc8183 0xefc0a9812303a6 0x188c16682dd06b2) (w 0xe9406085910492 0x541938075073a 0x3b606380cb007a 0x1f4078c58902c1))) (q (q (w 0x3ce20c84d70342 0x142c04f828906b1 0x1b4039858f0012 0xea408a85e702e2) (w 0xc9c1c6870501e6 0x7e42b840f38a3e 0x1f425184630426 0x147c07985910356)) (q (w 0xf400a850901da 0x31c0658075071a 0xe9406086ee81db 0x32c1938075007a) (w 0x1fa01ec0c7002a 0xe34284819d01e2 0xf428f801500ea 0x60200ac0ed0a06)))))) (q (q (q (q (q (w 0x594107403d809a 0xbca03ac1ef03e6 0x1cc0ca40c780da 0x135414d84dc8197) (w 0x65c2ca40ed87b6 0x4fc0d1819081e3 0x4060a2869281e7 0x4ce0d3811f0325)) (q (w 0x1ad209ac19d0b29 0xb2416a826100a6 0x10ac17d82fd0caa 0x100413685a7045e) (w 0x2fc18a85970b3e 0x4e625681ec817f 0x50602083830c1d 0x51627882010a69))) (q (q (w 0x19220a7c4030921 0xc6c2364153842e 0x1c2c2894161863e 0x104c32a41658a2a) (w 0xfbc13484948357 0x98417e41b987d6 0xc442cb859f0b4e 0xc00280e4838f)) (q (w 0x146405f84e88397 0x45c36a86e8817f 0xbf412282fa83b3 0x144c1c7851483b7) (w 0x4a40b1811683bb 0x139c190851683bf 0x7760ee851683c3 0x7de29085d107dd)))) (q (q (q (w 0x18e20fcc5e504ad 0xcbc19b81ef0656 0xa6c0f041fb81aa 0x151a0f0c35106aa) (w 0x1a1a0fec4dd0d32 0x752106c5310dae 0x90423c80b9012a 0x119410d8239047e)) (q (w 0x7843474095899a 0x12f20f0c54d08fe 0x9c435d420f871e 0x10e0b980428423) (w 0x152204cc0990a7d 0x45431841738686 0x8b616e82c28447 0x1a32117c0d70d49))) (q (q (w 0x82c0fd42318696 0x9061a3828483f7 0xb9a128c0970db9 0xd1c0ed425b868e) (w 0x92e1a1824a83b7 0x120a130c29d0505 0x86c014426b8076 0x145420785468053)) (q (w 0x7f615281fc84e3 0xb3c16f821d0c41 0x1f4293427f81d6 0xfec30f86b68503) (w 0x4640ea4285893e 0xa360b181508513 0x9aa14cc38f0a55 0x129c17c426b800e))))) (q (q (q (q (w 0x1564300429b8b4e 0x163c28583dd06b2 0x170425d429d864e 0xb1419b42a58a5e) (w 0xae60b883ac855f 0xaee03e849d0a8d 0x1a5215fc1c10011 0x422442c38292)) (q (w 0xb7e24685ba85ab 0xb7a036c06d04ad 0xe4c0df42e788fa 0xff41c682ba837f) (w 0x7f42a942bb87a6 0x4d20fec4c70a86 0x11d40f042f783ea 0x6740bf41e181a6))) (q (q (w 0x2d411781d482ff 0x5c404e422f8382 0x7c402d86e285f3 0xa540fa827103c2) (w 0x4d40fe8611095e 0x27202dc54d0aa6 0x11140fa81d50dee 0x140c0ce8401026a)) (q (w 0x16c00480af0382 0x19242ca405b8a06 0x9b42bf831d0ae6 0x12bc0f0c3e506d2) (w 0x16c29a86d70a9a 0x7d40f5405b8a06 0x3cc0cb86d50b2a 0x9c42dc8475018e)))) (q (q (q (w 0x1844257829500b2 0x51c2a6855303fa 0xc162f1867283d7 0x464148822106c1) (w 0xa5413881d500ce 0x7f430884af08a6 0x7042a684c70aa6 0x16c0f58009015e)) (q (w 0x149c157862a83d7 0xd041ad830d09e2 0x7f6298826d0b52 0x22138c1470609) (w 0x5241c383ad05f2 0x14d436b81fd04e2 0x11da02dc05b03d6 0x14842e883670726))) (q (q (w 0x16c28f82ef05da 0x8240ec405b802a 0x50c0ec41eb83e2 0x7d429d41d983d6) (w 0x5340a186e483d7 0xbdc02d81f103de 0xafc0f741438a06 0x754258837683fb)) (q (w 0x7d4097821308b6 0x240e081fd03e6 0x140c0ce814300c6 0x9c605f84f68287) (w 0x140c06d80d301c6 0x34406b8270855f 0x50c157800901c2 0x50e00a851f0a06))))))))) (q (q (q (q (q (q (q (q (w 0x6000841f0155 0x146427483150b85 0x109c0b042af8a1e 0x9b427382a305ef) (w 0x170a17cc6110aa6 0xbbc28784e905ee 0x65c23f85b905f2 0x7d410585950a9a)) (q (w 0x1f217bc14703e2 0x109c206859502be 0x126c2a782d908da 0x9b415082a30a9a) (w 0xbdc00a42a18aa6 0x52e0a5858285b3 0xb660a182d900b5 0xaba17bc0db0029))) (q (q (w 0x38c2a6847f080a 0x5401b803f01a6 0x9f408b42af85b2 0x7f403186e90412) (w 0x2aa13ec0090382 0x9f400a40ab883a 0x16e157814300b6 0x50e0a481c103e5)) (q (w 0x3d42ce800f0155 0x13a427b81c70caa 0x2ae26584130a32 0x35c15082ed05de) (w 0x21405d80e101a2 0x5402d82af0012 0x71e197830680b7 0x147a150c20b03f9)))) (q (q (q (w 0x35c00a405b80b6 0x16540cb8038855f 0x7c40ec81f5023e 0x94c2024039828e) (w 0xbe603585de85b3 0x167c28781030e01 0xc54274430585f2 0x3fc182831b8a32)) (q (w 0x2fc281430589ee 0xc7601c84ea817f 0x13a407480390a41 0x153418e826d05de) (w 0x4bc32e4039817e 0x82c0f883fd017f 0xc3428e852106b6 0x132c24083510682))) (q (q (w 0x1132074c5970bde 0x12f41e682c904d2 0x165c29085d10536 0x1a6a14dc4c70952) (w 0x82c0f88113017e 0xa6c1a240bf83b2 0xd6c05f85210626 0x3a417682ef0a3a)) (q (w 0x2fe0eb85970bde 0x12e4290831303ed 0x186c22781f50a9a 0x16c01c80bf029a) (w 0xa6a01cc519060a 0xbb4177851d06b6 0xd342e0826d0b3e 0x75c00481c10c2e))))) (q (q (q (q (w 0x3a61a08520817f 0xc4c1ad829b0b3d 0xbb417785210a3a 0x2fc15081f781d2) (w 0x167a05fc03903ae 0x14842e883130372 0x12e407482ed05de 0x17d42ca40e98a9a)) (q (w 0xa840fe81f504e2 0xebc05f837501d2 0x2fe01c850300b6 0x7da074c1430011) (w 0x2fc07481d704fa 0xf540f040398072 0x146205fc4c70a86 0x2bc0ea40398072))) (q (q (w 0x1754247857a83c3 0x154c2a1830d052a 0x12ca0fbc4c704da 0x1304145821904e6) (w 0xe601c801484e3 0xa6e0d4811f031d 0xa8602080070905 0x120a182c63b03f9)) (q (w 0x50e0a180e904b2 0x148426384a90bad 0x2402081f3036e 0xc1c18482c5090e) (w 0x64218ec26d061a 0x120c01d804101e2 0xf241f640f1800e 0x12e40cb83d507ca)))) (q (q (q (w 0x15342ca8295095e 0xc140fa805b0aa6 0xc342f7837e863f 0x9b42cb81c106b6) (w 0x3c418f80090a66 0xe418e830503ea 0x7f415081f0863b 0x148405f85028543)) (q (w 0x2fe01c831d0286 0x7d41f7870f0b29 0xbbc29082a10ba2 0xe4281854d0972) (w 0x17e431540bf817e 0x147425d835b061a 0xc140fa85210ba2 0x2fa18ec039017e))) (q (q (w 0x2fe01c831d0286 0xd6c206824b02c9 0x1040f981b707a2 0x11cc17a802f04aa) (w 0x66416282cf05a6 0x7c40fa8595032e 0xc2424380090082 0x99c14a84a9060e)) (q (w 0x154c26584c7061a 0x2fc28183af04da 0x16c0fb805b0072 0x1c2c28e402f817e) (w 0x184c2cf835b052a 0x1914206833f02c2 0x65c0cc84a907c2 0x13a40fa8595098e)))))) (q (q (q (q (q (w 0xbb417a82a103f6 0xe4017850305de 0x1902017c05b017e 0x3c413e404187ea) (w 0x2fc017830503ea 0x86c171402f8072 0xbe01780148073 0x2fe07080e30011)) (q (w 0x38400440f1802a 0x58618d826c8287 0x596017800901a6 0xbc0b280d102c1) (w 0x11ec04582fa82c3 0x132c055831501ea 0x2ae28c84e909ee 0x2ec00480db01a6))) (q (q (w 0x58417782ed005e 0x35c06880aa81a7 0xbb401780bb01a6 0xbc05f816105de) (w 0xdc202402f802a 0xd6c366403f807e 0x7d415d83fa8157 0x6040c18213001a)) (q (w 0x12423184450836 0xad429c84d70946 0x6741788359052a 0x33c2c887050e0e) (w 0x147c34084f70a06 0x184c22581ba801b 0x1a1c30482d70122 0x198425584bf0796)))) (q (q (q (w 0x3429085d1071e 0xbd428f835b06ce 0x140c28e801503ae 0x164438380c0801b) (w 0xca404a40bf819e 0x8fc030801b0582 0x119422c80390be6 0x3426182b3017e)) (q (w 0x33c34085910e0a 0x195c10d8658801b 0xfdc30181e7040a 0x122a01cc70707fa) (w 0x148428f835b06ce 0x1c1428e86b90072 0x65c065812f019e 0x1cc00a81230326))) (q (q (w 0x2563408591001a 0x119408b82050509 0x25415985f30352 0x1cc0658193027e) (w 0x33c382800d0246 0x3600a86810b22 0xe2c2b481e70b1d 0x156c317855904a6)) (q (w 0x130c00f82ad054e 0x164400a800d04a6 0x3634180cf0d02 0xe204ac1c10c2d) (w 0x3840e081f30d72 0x16ac06785910e0a 0xe60068009002a 0x12e411084850bb1))))) (q (q (q (q (w 0xc3420886090516 0x2fe1ad80cf013e 0x126c25c846900f9 0x2fc12185510b8a) (w 0x14841c785d106b6 0x16ac2c8851d0072 0xe600680090a3e 0x94c25a8707013d)) (q (w 0x16ac00680090072 0x38c24140398b22 0xc8c167407d800e 0x27e067830b0612) (w 0x16ac0038255007e 0x1a042c8800d0072 0x2fe10e861c8073 0x2412a8475013d))) (q (q (w 0xe406782b3001a 0xc9c060409f8b56 0xe406782b3096e 0x172c19240c18b56) (w 0x33c15984b706ae 0x43403b40d38b56 0x105c191821f0cfa 0x33c15984b701a6)) (q (w 0x20434f40d78b56 0xb642c680770cfe 0x1c159800d01ae 0x34c20b8323013e) (w 0x33c2d580390182 0x4fc052811680ef 0x540e081f30146 0x196c1808303015e)))) (q (q (q (w 0x34266867f06da 0x105c191821f013e 0xacc25b80c101a6 0xe406785ab00ee) (w 0x19fc0c4869e813f 0x172c16c858d0716 0x105c1918077013e 0xacc00680c101a6)) (q (w 0x4142d58039019e 0x1f2006c6f1019e 0x804228403984aa 0x1f607d828e80ef) (w 0x147428f80770a41 0x9bc12e407789d2 0x29603880fc813f 0x167a057c00d0b61))) (q (q (w 0xa6429640c1801a 0x34e006854c819f 0x165206bc39d0c19 0x3409a40fb801a) (w 0x5860d48120826b 0x22067c0cf0a5d 0x342634165828e 0x87600682da83ef)) (q (w 0x3da07cc00d01f1 0x3417e40f7801a 0x92e0068352847f 0xbfa133c00d069d) (w 0x34141426d801a 0xa0e006854a84fb 0x1002142c00d0b5d 0x342cb428b801a))))))) (q (q (q (q (q (q (w 0xa8600684ca8533 0x3d2153c00d0991 0x342a940f5801a 0xaee0068362855b) (w 0x153a162c00d0c55 0x3422142d9801a 0xbd600684bc85b7 0x11a17dc00d0975)) (q (w 0x343364047801a 0x83e006820e85fb 0x982152c00d0549 0x340174261801a) (w 0x16e006805a805f 0xa82006c00d0ab9 0x91c28e41ab8356 0xaf615e84d685ff))) (q (q (w 0x92e14b83110495 0x21c018801102a9 0x3e407b81830302 0x5aa008c42b088a) (w 0x441094155874e 0x166414c401188c6 0x60e0cb80fa82d7 0x1032183c1f501f5)) (q (w 0x48c2b2415b82b6 0xc7609180ca8637 0x3aa18fc6510525 0x140a191c0e10136) (w 0x53c1cd43258352 0x20c01a8042829f 0xc35f4035851e 0x10d2021c1510bee)))) (q (q (q (w 0x140a195c1970b36 0x6542814339887a 0x182c0408290832b 0xc9c3114081878a) (w 0xcce199861e8677 0x9f219fc5650a05 0x7621a1c359052a 0x84405140db81b6)) (q (w 0x11414141d98602 0xd161ce82768603 0x9be1c2826f0bd9 0xee21a3c12906e1) (w 0x16fc2ba43498342 0x5ac1f6434b854e 0xbfe17f827c82d7 0x15c150841301ed))) (q (q (w 0xd3e1e78298869b 0x3da1a8c471054d 0xa2a1a9c4f7057a 0x4540d943558022) (w 0x128415343578226 0x5ae1c7816a86bb 0xd7e1af8489054d 0x13a4290832100ed)) (q (w 0x81c101811680ef 0xd8602280f68643 0x7ca17ac3d505e9 0xd741c0436383a2) (w 0x5c41fa846686bb 0xf34253829886d3 0x6960d2850286db 0x1c070848701d5))))) (q (q (q (q (w 0xdfe19785fa86ef 0x4a638581290af5 0x5240c881250ac9 0x18e05980628323) (w 0x63a0a6c14d0bfd 0xe060de829b0df2 0x1aca1c4c6630515 0x59c0a8427584ea)) (q (w 0x1a1c29241518106 0xe4e0cd82848723 0x84a1cdc43501f5 0x1b1c2964145828a) (w 0x16cc1b640ed81da 0xe86012831e86db 0xfa11bc23706b1 0x79c373403f8006))) (q (q (w 0x39e073869e874b 0xb0610f85bd0581 0x782196c32d0c3d 0x2dc07e41e18382) (w 0x17ca1d6c0df00de 0x82c30c43bf80c2 0x2fe13d80be8787 0x25213dc0070645)) (q (w 0xadc0404095800e 0x9ae071826a8103 0x482191c1710755 0x18d4147412180e6) (w 0x2fc1d443ab8a6e 0xbfe17f8518817f 0x66c26c435186a2 0xd7e2da835e8793)))) (q (q (q (w 0x9bc1e281df0781 0x14a20efc689073e 0x77c312426f8d5a 0x13fc0d084d083bf) (w 0x1394100850c873f 0x19e418543cb8b5a 0xe7c07d43cf8612 0xeee1b383ba873f)) (q (w 0x421edc35b0bb1 0x15c0d543dd887e 0xf8627f852709e2 0xee21a4c29f0691) (w 0x16fc28f83eb833a 0xe3434b8503054e 0x8241fe83a702da 0x18b42858359052a))) (q (q (w 0xa5403e43a7822a 0x147c083832b0772 0xa9c01f85bf01ca 0x5a404e81f10422) (w 0xc9c19a8209071a 0x82408a869b074e 0x45434d407d8c52 0x41407241078412)) (q (w 0x13ba08ac1f1013a 0x13dc12d80570caa 0xa8420982990b4e 0x16fc1f0819d0502) (w 0xc342f382a70a06 0x36c0f880370176 0x41c1c68169022a 0xe9c19a83270c52)))))) (q (q (q (q (q (w 0x1f428781110412 0x8ea01bc2090446 0x4a40d8407d865a 0x181431240db8e16) (w 0x2dc0524107873a 0x446039831a814b 0xa4c0f4802303a9 0x48c0658073079e)) (q (w 0x4bc28e80470486 0x45609180cb0222 0xd4a024c0490021 0x6020b4c0bb01be) (w 0x7c4108c12f057a 0x111428180fb03ea 0x104c0b480a50516 0x19ec08a85030542))) (q (q (w 0x12208ac1150a06 0x15641fd40498336 0x12d41d581e7093e 0xf3c15b83850716) (w 0x18412983b50d92 0xadc155839482d3 0x2cc01580b88477 0x157c11d82e505d2)) (q (w 0x8ee1588169093e 0x34c25c85fb00ed 0x140c0ce83ba8503 0x2cc01580270246) (w 0xa1c069849b0a3e 0xa5415b80610502 0x140c097831c8503 0x14ac2da83eb06fa)))) (q (q (q (w 0xa04067c0cf0a5a 0x34c24d82a70942 0x2bc14a82b7056a 0x126c250823b019e) (w 0xadc15a80d3054e 0x1992057c169052a 0x33e296852b0b6a 0x4520a8c28d02a1)) (q (w 0x14f409a423b821a 0x1a8a140c50302a2 0x64c0d3812f008e 0x6f410682810196) (w 0x129c030807b036e 0x6401181d50532 0x11e0308291004a 0x90c02383bf05c5))) (q (q (w 0x2bc0b480d5079e 0x1dc0674047822a 0xa9c25080d30972 0x5a411d804708ca) (w 0x2bc00f8227049a 0x11e0018005022a 0x79434d86df0069 0xd203bc3af0502)) (q (w 0x147a01ac4b302ae 0x1b7a03bc17500ee 0x140c065819303c6 0x11c0fd803500ee) (w 0x6401181d5037a 0x2bc0b48227004a 0xc002811500c2 0x2bc00f82430522))))) (q (q (q (q (w 0x66002811500c2 0xe341db83dd09fd 0x126c0c0812f070e 0x34c0228071088a) (w 0x10d414884c10516 0x864113823d0a06 0xdc41b783470242 0x12426b404786ca)) (q (w 0x147203bc28b09ee 0x2dc01382210c66 0x140c153848900ee 0xdcc093812b0d5e) (w 0x6400183650d62 0x2be03b850280f7 0x1ee03d807100e6 0x2be03d8111015d))) (q (q (w 0xdcc093812b004d 0x2bc03880b70d8a 0x1482038c019008e 0x2be26b84e90726) (w 0x29406681e9089e 0x1dc067c1110a06 0x1c4012802303aa 0x11c03d81110a06)) (q (w 0xf6c28e40478032 0xc7c15382210912 0xc03981110a3e 0x19741fc40718032) (w 0xf4c16480af0262 0xf341e880a5019a 0x1241ad81f509ee 0x135c28c851d026a)))) (q (q (q (w 0x128414585030016 0xa64253851f054e 0xbf203bc01900e2 0x75408c81ed025e) (w 0x6c011831e80f7 0x741d040af8006 0x1dc0db80af03aa 0x1ea03bc0190006)) (q (w 0x1ee21a8503060e 0x842057c435060d 0xd4a08ac28b088a 0x454090c1f10176) (w 0xa8420984350a06 0x147a057c071015e 0x7a41c3838d00fe 0x126c28180af014a))) (q (q (w 0x1de03b807101a6 0x1c403b80b300f5 0x1240e284f680e3 0xa2c24084d70a36) (w 0xacc14a80190542 0x7d4090407780e2 0x33c15080fb0826 0x97c092838303aa)) (q (w 0x65c0b682730362 0x1dc00f83c70782 0x6400185030166 0x752023c071008e) (w 0x32c09f80778daa 0x8c09181930352 0x1cc00c8003063e 0x11e03880470222)))))))) (q (q (q (q (q (q (q (w 0x7540de81090069 0x942f9802b0166 0x11c03082b70522 0xa8c3488398804b) (w 0x43c2068217092e 0x3403f826902be 0x87c34d82d3028a 0x5441ba824f0706)) (q (w 0x49401382270db2 0x126c05985030366 0xd5c084810301a6 0x65c00f80fb03ea) (w 0x6414584630006 0x1840158025021a 0x58c36c4027808e 0x3ec0fa801f004e))) (q (q (w 0x4240818019032e 0x9d400f4027808e 0x5bc0b381f0803f 0x72c0138083003e) (w 0xac08180190212 0x3200cc04700c2 0x6414a851f033a 0x1da00cc503004a)) (q (w 0x48c09980f30166 0x6602380610032 0x9c200fc0490515 0x44c05340258552) (w 0x44c0da40278172 0x6741a582ac8057 0x11e1f181be806b 0x11fc13383b105e9)))) (q (q (q (w 0x15cc1f6406181a6 0x56c1dc40718762 0x15fc038864307da 0xc641ea83e506d6) (w 0x34c25c84af0936 0x1c4177804680e3 0xf54069849b0972 0x11a038c4ed0632)) (q (w 0xf54069849b0972 0x11e27682ed05de 0x11c06980610bb9 0x11e1ea84ed00e2) (w 0x1241e586d309c5 0x41408684e1099e 0xa2c17d82f5071a 0xf541f3820f09de))) (q (q (w 0xfa405e4049808e 0x43426781a101f6 0x11c02480d30936 0x12615c8386808f) (w 0x52402486e10585 0x3d4045826c8093 0x186150847b018a 0x1c606d81550445)) (q (w 0x86010801b0ac9 0xd1203dc0410ba9 0x9dc1e2407f81ae 0x48c01740838c1a) (w 0x1fe03f870a814f 0xbf40ae83b30185 0x99415384890d7a 0x5aa057c35b06ba))))) (q (q (q (q (w 0xc442ce40b987aa 0xacc14740bd861e 0x86c11c8024818b 0xd9c2a2402586e6) (w 0x33e0b981da8197 0x36e153835b0de9 0xd9c35e40f38a26 0x11ec24080ce8213)) (q (w 0xc4c06040cf8542 0x4561c780da8223 0xb42090c329066d 0x26c16840398072) (w 0x2a41808292824b 0x18c092825509ee 0x26c01c8014824b 0x26c09280230012))) (q (q (w 0x5401c86768047 0x3a2011c0230136 0xe6091814b0286 0x3da092c3f306b1) (w 0x3f2028c0510192 0x70c08b405d80ba 0x4ae0a481910bd2 0x30a099c30307f9)) (q (w 0x8ca061c15d033a 0x14b2083c1df020e 0xfc1e7414380b6 0x4ea0a2c255000e) (w 0x91c366837b02b2 0xf60cd803c8277 0x52e07d81ff080d 0x5403980030ca5)))) (q (q (q (w 0x55611682ce82a3 0x55e091838103a9 0x55419385410539 0x55c01581d50092) (w 0x54400a8149031e 0x1400d805f00e6 0x159400a401b8246 0x36a00dc1230036)) (q (w 0x98c060402b815e 0xa84239829704fa 0xbec18b804680e7 0x13cc02384f0815f) (w 0x65c1e2843e808f 0x5560c6850282a3 0xd52033c0670a05 0xcc1ae4157833a))) (q (q (w 0x4fc28140318062 0x4fe2f485028067 0x140a095c12b0a05 0xb8432c41598d52) (w 0x1fc06b821f00f6 0x15c0ab407b865a 0x35e001802e80ff 0xd0417682ef0371)) (q (w 0x34c25c83130222 0x56e0c985028223 0x31202fc05f0a05 0x316159867d05c6) (w 0x134c20186490295 0xf54088404f809e 0x37412c83ce8223 0x47c28140dd800e)))))) (q (q (q (q (q (w 0x5260a48502823f 0x140a091c1230a05 0x5d403c406f80de 0x52e0c7850280f3) (w 0x140a0a3c1470a05 0x62c281406980d2 0x57e0c4850282bb 0x140a02cc0590a05)) (q (w 0x68c2814163834e 0x5a60c3850282cf 0x140a0b5c5b90a05 0x5d430b416f85e6) (w 0x61e32f85028303 0x140a0c4c6530a05 0x1b2c281418b8852 0x63e3558502831b))) (q (q (w 0x140a0c8c6eb0a05 0x31c28141938dce 0x68e14d8502818f 0x140a0d3c3050a05) (w 0x168c28140e981d2 0x6c611785028353 0x10a0d9c1750b91 0x18fc281404382ea)) (q (w 0x2560ba8094836b 0x140a09cc1750271 0xe8c28141b98da6 0x1b60368502837f) (w 0x140a0e2c17506ed 0xeb4281416182c2 0x76e1d285028397 0xe6a0efc3810a05)))) (q (q (q (w 0x1bec28141fb82ea 0x836326850283ff 0x140a038c17500e1 0x8428140498092) (w 0x29e05385028043 0x140a0b2c1650a05 0x6c28140398072 0x1ae03582568037)) (q (w 0x9f206cc0d90315 0xd24026829f06f2 0x364004403d807a 0xc7a026c1450cee) (w 0xa240bf40d98ad6 0x496285812482eb 0x126c28880cb0ce1 0x3fc27640cb81a6))) (q (q (w 0x62e0eb801482ff 0x7cc0fa818303b5 0x60e00a814903da 0x1b541dc816301d9) (w 0x147c06981830936 0x52c1298015032e 0x1241c581bf071a 0x540a481b90072)) (q (w 0x5412981588307 0x71c0a083fe82b3 0x82c1bf83c3065e 0x140206ac01501aa) (w 0x6f400a41bf822a 0x71e1028014837b 0x520ebc2030029 0x38c00a41498292))))) (q (q (q (q (w 0x386070801481c7 0x5206fc0df0029 0x79400a41db83d2 0x336066801483cb) (w 0x52068c0d10029 0x7c400a41e983da 0x7be0f7801483db 0x520f8c20b0029)) (q (w 0x62c09e41f383e6 0x6ee0c581ba827b 0x52019c0330029 0x70400a4147828e) (w 0x78e0f180148383 0x52101c2090029 0x79c00a4205840e 0x81e2d0801483cf))) (q (q (w 0x520b5c16b0029 0x60400a409d813a 0x2b605680148303 0x520c4c1890029) (w 0xcfc00a42098c52 0x4fe09f80148417 0x520d6c1ad0029 0x1b6c00a420f8daa)) (q (w 0x26604c80148423 0x52050c0a10029 0x64400a42178dd2 0x64e0c980148323) (w 0x5210dc26b0029 0x3a400a41a7834e 0x6a60d4801481d3 0x520fec1fd0029)))) (q (q (q (w 0x1d400a41b18362 0x6ce0d9801480eb 0x520dac1b50029 0x25400a422784f6) (w 0x8b61908014812b 0x5209cc1390029 0x71400a41b98372 0x8be1b18014838b)) (q (w 0x520a6c14d0029 0x77c00a41cb8396 0x406080801483bf 0x520f0c1e10029) (w 0x62c16a4037806e 0x12602480148467 0x5203bc0770029 0x8400a40198032))) (q (q (w 0x70e0e180148043 0x520b2c1650029 0xe400a41218242 0x8e615f80148073) (w 0x4ea00ac12b0029 0x5bc08b412b8316 0x4fe0e1813f0277 0x7520b7c1630419)) (q (w 0x90c18580238046 0x16d41af835d0232 0x8e4070852b06ce 0x147c00c816500b6) (w 0x9fa08cc147025e 0x62e02d8005028e 0x62c0ed80b303a9 0x46428d805b0246))))))) (q (q (q (q (q (q (w 0x3840f940b38306 0x51400c82390012 0x11407b84f68233 0x2ec0ca828b0856) (w 0xc002812304fe 0x2cc08c851b00b6 0x10418440b38306 0xcb408b825d064a)) (q (w 0x1060a38149038e 0x5240da803903bd 0x46609181d48073 0x69410780090042) (w 0xe407180e10326 0x146a010c1490346 0x60e00c8039805e 0x10412e80a104fd))) (q (q (w 0x52a020c32d028e 0x840c38041045e 0x28608f81d48083 0x704113818785be) (w 0x84019814704fe 0x4dc297418b8082 0x52c05381b70b6a 0x12a4020818b03e6)) (q (w 0x7ba010c02103ee 0x694192820f060e 0x60c010c021032e 0x63c0ea40418166) (w 0xce40ed81650246 0x1da053c04101c2 0x7d40f4406380c6 0x6941928062826f)))) (q (q (q (w 0x3840048123014e 0x106059804101c6 0x622031c1f503d9 0x18409540a78bc6) (w 0x38e0ee80f28167 0x14cc137835b0165 0x10ac02882a70942 0x6401740b38516)) (q (w 0x3cc06b818881e7 0x108a06bc0410a36 0x100c23680bd058e 0x1440b980610816) (w 0x146428782470496 0x11fc145842b0a3a 0xbc00584f701a6 0x2f60c180d70082))) (q (q (w 0x4ac02a82250481 0x1bb4288806100a2 0x13ec291852b0b6a 0xa9c21584a1017a) (w 0x10406b81830516 0x45c10181908083 0x2f618a825a80c3 0x8428f805b0195)) (q (w 0x1040e580df009a 0x2dc03780fc8043 0x13a2065c02f009b 0x147428c850f017a) (w 0x82c05ec2a108f6 0xabc004806f0246 0x32c05d80cd05ee 0x104010851b0306))))) (q (q (q (q (w 0x10606a81ac8043 0xd6201dc03b027d 0x18da04fc309013e 0x6fc27e40cb83c6) (w 0x14a408a852481ab 0x3ce02281aa81af 0x9e416f812702b5 0x35e06b8526822b)) (q (w 0x13f427a80ab09f1 0x35606a84fe824f 0x7d4095c12f03d9 0x1b3c0508116827f) (w 0x5240f481f1038e 0x24c19e802c8143 0x43436780e506b2 0x68c159810b05e2))) (q (q (w 0x7a40b880a10092 0x1a24036823901d2 0x8400d81590372 0x179411c402d8292) (w 0x8400d8015036a 0x8400d80f0802b 0x5401680a7002a 0x48408f8022802b)) (q (w 0x8e40d38021045a 0x180a00dc019028a 0x8e19385a5059a 0x8d414881d9046d) (w 0xb340ae855b043e 0x59438280a303aa 0x840a2823903e6 0xb600c81a70392)))) (q (q (q (w 0x12607c804502b5 0x65c01680a903a6 0x8c06a807501f6 0x1ae409781a703ea) (w 0xa8420980210e0a 0x51411c81f302ca 0x6e00a801b0032 0x5ac08f81e10011)) (q (w 0x81407d8197022e 0x69c00c81f503ae 0x2a40ea40238032 0x19c1cf80f9005b) (w 0x51c0f180d9008a 0x7d415084130032 0x7cc063823880cf 0x71c08b811f00ce))) (q (q (w 0x6c00a8021006e 0x362033c019034e 0x4bc06b80d501e6 0x65c0b5823903e6) (w 0x7d4033804701f6 0x6c00a8019034e 0xc94073401b8046 0x16940e38061059a)) (q (w 0xc8c0af83c48047 0x1c140b28023018a 0x5140d3823903e6 0x8e01082b30032) (w 0x36433f815f078d 0xacc1388019028e 0x83c0f940618042 0x941e381a500cf)))))) (q (q (q (q (q (w 0xacc01180610346 0x6e00a801b0042 0xc2404f81410b15 0x8e0a38021064e) (w 0x43426f80b909b5 0x147c01080fb0342 0x6c01181a703ea 0x1413f4025802a)) (q (w 0x5400d8147004a 0xf3c01d827e804b 0x6c01281f30382 0x6f40654025802a) (w 0x75405480488077 0xa8420980fb032e 0xa9c25081270093 0x85c0fa8117023e))) (q (q (w 0x5400d803b03de 0xee019812f004a 0x43c0d580550811 0x47c0cf822d008e) (w 0x147c028804901f6 0x35c07182a10826 0x122028c1f5025e 0x14404281650246)) (q (w 0xd42028c1ef03ea 0x22025c04b053e 0x14427b40558246 0x5400d80250076) (w 0x8e40b784d680a3 0x38c0258051041e 0xcc0a3803b09ee 0x147c00a801b025e)))) (q (q (q (w 0x65c0a5403b804a 0x7d4107811f01f6 0x8401b81ed03e6 0x2bc29040518076) (w 0x7b40fa811f0422 0x58c0b3820e80db 0x17c02c823880eb 0x135c03a806d02aa)) (q (w 0x14640f9850f0096 0x9401d805109ee 0x9628f80150036 0x12201dc03700cd) (w 0x7bc08b81f5023e 0x492025c033042e 0xcc409683fb077a 0x20c0738161002e))) (q (q (w 0x78c107823903a2 0x49c02581bd03fe 0xa9c25083330046 0x5400d8021004a) (w 0x8e0a38033025e 0x7040c3816903a9 0xcc075827f0136 0x5a416f404b828e)) (q (w 0x7ba028c033023e 0x1472024c04903ea 0xa541e2838d01b6 0x454022850f06a2) (w 0x14402481bd03fe 0xcc011804b024e 0x9415384a1025e 0xb9a00dc0150036))))) (q (q (q (w 0x7b40fa80fb032e 0x5400d81a30076 0x1b4200dc021004a 0x79c0198015017e) (w 0x752011c0210036 0x59404b80d902ba 0x76c0a380150032 0x143a012c0230036)) (q (w 0x8fc10e822b048a 0xa8423d830d0b0a 0x173417582d88077 0x3c07a40498752) (w 0x3e150841301ee 0x146402483fd0076 0xa9c2508025024e 0xf4c28f812f0176))) (q (w 0x79c01980150d4e 0x8e01180210036 0x48c012c02d01e9 0x76c05d80e102ca) (w 0x4bc01180d50036 0x2d802a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645591760902),(6,7583957040),(7,2080587783),(8,1950085030084861966),(10,15771877422),(12,1695879),(13,10604462126),(15,3154370577),(16,1835054),(17,1139542658596978734),(18,97867675197466),(19,65289816439871337284124808),(20,1008923428546789520),(21,558505180820488230),(22,1080984318569070638),(23,1097825),(24,58830448975883),(25,11611234350),(26,62128917184559),(27,16980385965),(28,1835142),(30,911224825362320089969479507985),(31,13892804747),(32,139102919442589),(33,1053956123802296367),(35,138554572505116),(38,87421510279214),(39,4611897704653512630278),(40,9298244509314147737646),(42,91819019943982),(45,16107225185),(46,716157013214765191),(48,8892384605701468938286),(49,11409768509),(52,87420772114478),(53,129206509101195),(55,87420772081710),(56,9335137998013805494319),(57,53331616178190),(59,94569275637910),(60,7600707155339020124207),(61,9335137998014543954074),(62,1139543212648259801),(63,62127708954655),(64,1085497266461548689),(65,1139543212715114672),(74,1139539358921154607),(76,12617703571),(78,12617859219),(82,113810125045895),(85,1630361895087759402),(86,10671513742),(87,702630268930580540),(89,5111746641949638876201929991774214),(94,8634058124475004362778),(96,6510313552),(97,558506282278330415),(102,10671595675),(103,3579082731498451976198),(104,10537361555),(105,413),(106,9298240005713646927902),(107,9298240005717673852970),(108,8634058125023820988550),(109,7248633898),(110,129207314407563),(111,14698143899),(112,14698111123),(113,9298240005716868448298),(118,1080987069696835665),(119,936862535235256395),(122,2080587798),(123,157232243359758),(125,491568),(128,16175161517),(131,1139543212648251598),(132,196820165550118),(136,563011533186801755),(140,97866602307630),(142,7600761199081552486428),(143,11342766126),(145,11208286254),(147,109416420733248415449038878),(148,1139543212648169641),(149,12617728043),(152,481911001537724422),(153,9335115471219240435867),(154,7583793199),(155,11946770493),(156,1053945678844493871),(157,810742502336348206),(158,1342130966025822218),(159,10335264811),(161,131956428816496),(162,14698537099),(163,11476754478),(166,129205234032779),(167,307042983687456023622700843014),(168,1062963870932803631),(169,378344154973216815),(170,792727004046802990),(171,62125561339918),(178,94018043166766),(180,97318256042030),(185,193520556695625),(186,11142635143725196894250),(191,123155973406748),(192,9335106441476708581423),(193,1835215),(198,97867206287406),(202,93469629595694),(212,87421241876526),(216,10671513646),(217,1053940179675463727),(221,20535730194),(222,1482931),(224,1466515),(226,1053962723153567791),(227,16980091061),(237,12013887643),(242,12685041819),(243,12684976283),(244,12617924778),(245,851206721006551054),(246,12617859226),(247,12617924762),(248,16980091037),(249,11946770586),(251,420),(252,15772278923),(253,131951059501103),(254,103364428906630),(255,132503232192558),(259,10671579270),(260,16980467885),(263,12013895848),(267,139100369076378),(269,14698012811),(273,139104395690157),(280,43433863667734),(281,28038754549766),(284,12013617286),(292,8634067138824709456076),(296,10403111055),(304,12322861933837510909966),(312,8892384605701536342214),(319,8634062628074497917066),(321,2080555022),(322,8389001245),(325,432),(332,416),(336,428),(338,9298167939323382202428),(339,424),(343,10671579283),(349,7181221926),(352,8892344074404670046384),(354,7785431122),(365,24181431311148993462222862),(378,8389492828),(379,10671579275),(380,113810125045899),(383,12323479003402921959438),(409,139104395993293),(412,792727003308638254),(413,76473192180282118280691916),(417,100953607963565375965708302),(422,43433863667738),(423,7785300018),(430,58830449360938),(432,157239759593498),(436,130307833176253),(438,1053929182008328222),(452,26391433527310),(456,13651644576712425685042),(459,504463088763371564),(484,1008885487811043375),(487,120410080493714),(518,3350572),(519,138552290484302),(521,3514655),(523,1085491220020134095),(537,3186987),(541,3318099),(543,131951059410991),(544,3481903),(546,3547439),(547,3186995),(551,139104396075178),(553,3449191),(561,3547457),(569,3514703),(576,3514721),(580,3481959),(592,3481963),(596,3449203),(601,132506990543048),(610,932332544376094859),(614,9298244509318241714380),(669,270242369075757070),(691,8855419025868775497821),(702,139104396075210),(711,1139544861244612796),(722,1139534415481421978),(730,128657893646432),(731,8265123215508995563547),(736,1135030266030686301),(743,211693374359617546),(744,2064501),(745,138549069258782),(747,203418040418354),(748,196820165476422),(749,96768432914478),(751,10671571086),(759,3416427),(760,16443400338),(771,1630362445917413455),(795,9335133493863080427692),(802,26038640687),(803,13429788193594314203180),(804,27112382511),(824,123155973406736),(831,15637995654),(834,14564253830),(837,927828394320977935),(840,1008892086827352125),(845,139104060145844),(862,196819762872358),(896,79171347423311),(902,1085495068646301872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x5400c836101b1 0xee0a3801b0176 0x11e0238201015d 0x11c068811902c9) (w 0x3d400780a90166 0xb406b803b01c6 0x2ec06a82a10826 0x147c00d81db025e)) (q (w 0x922007c023002a 0x163c0b285f10032 0x5401080e1064e 0xb02011c01b03ce) (w 0x24c0e683d907e6 0x5a408b81650106 0x2a40ea811f0246 0xa9c250812701ea))) (q (q (w 0x54199802300c2 0x76c019812f0176 0x6c010800f03ce 0x2ec01284f68047) (w 0x8c028801b03b6 0x18da007c015001e 0x752011c1bd03ca 0x45c08f813b04a2)) (q (w 0x6c01181e9038e 0x8401b8015001e 0x3dc02285da8043 0x104c07d819709ee) (w 0x6c05d81370542 0x1140ca4023801e 0x96150841301ee 0x92016c5d306d9)))) (q (q (q (w 0x6c00780bb03a2 0x8401181b7005a 0x7fc19c4015802a 0x5401181bd0382) (w 0x592007c01b001e 0x56007804d0362 0x18c07d401b83e6 0x1a40e78155032e)) (q (w 0x5400d82390352 0x59200ac00f009a 0x5415781db031a 0x1bc0ca401b801e) (w 0xabc02a801b040e 0x3e007801505ee 0x5629786910549 0x1a6c0fa80c301f5))) (q (q (w 0x36c1ae838d04ca 0x5dc008401b87ce 0x4c098402182fa 0x46c132814e8047) (w 0x11040c280db06ba 0x2441194025854e 0x46c00982ba805b 0xa0c07b8031005a)) (q (w 0x12a41e682a10826 0x3bc1ae401383ee 0x340be8221052a 0xa9c24481090bb2) (w 0x5e4015400d808a 0x79c099402b82f6 0x41c227839d0afa 0x360ce800c805b))))) (q (q (q (q (w 0x604380c90001 0x3c287807f0a3d 0x4c162403389ee 0xee09e81848027) (w 0x13c047808d0bad 0x12a407a828300a6 0x22c1a7404783ee 0x14c02740498112)) (q (w 0x4a410781ee8097 0xb6c29d829503ea 0x1ec121812f032e 0x3c2be844f005a) (w 0x54a026c1070202 0x134290405187ae 0x85a026c00f00ae 0x7aa02ac117041e))) (q (q (w 0x44c0d7869b0d16 0x1ec097819700aa 0x113c016839d020e 0xcc080804d0a2e) (w 0xc13f402d801e 0xd3405d8095005e 0x4c411282ba809b 0xc40cc80250b9e)) (q (w 0x14ac2da801100ab 0x21c1458057009a 0xe42026c231069a 0x6dc00880510002) (w 0x5cc001800b0302 0xa84240802f00e6 0x15c11881f70952 0x61a680bb0516)))) (q (q (q (w 0x148c0f8812b0155 0x134000852b0b6e 0xd3405d82990bde 0xb7412183428003) (w 0x1694193833b079e 0x181c28c40038666 0x103424b86470a3a 0xa642f780110332)) (q (w 0xbfc007828b00ae 0x11cc04a80010006 0xd3405d80570542 0x152000c00f075e) (w 0x4299801106b6 0x15c118834d010e 0x6007828b075e 0x940bb80230575))) (q (q (w 0x4404380310332 0x104c145828301ee 0x1af2001c35b0542 0xf3400d83df0042) (w 0x88c09c81b7037a 0xc01580fb03ea 0x428b851306b6 0xa2c0fb84530952)) (q (w 0x3c01983af005a 0xb5c1cb82f48003 0x6ec2eb82cb042a 0x1924322843b088e) (w 0xea00dc0110332 0x66432285cf0866 0x6a008c4450022 0x104c07b80110192)))))) (q (q (q (q (q (w 0xa2c0fb84a90542 0x4a008c0470092 0x461ea801106b6 0x124025401380ae) (w 0x4c2078011008e 0xebc007800107ce 0x6ca000c4f70066 0x3c0a280138472)) (q (w 0x11c024804e8037 0x8602985210ba2 0x4bc004809902e9 0x3c09a81f503d2) (w 0xa2c222851f0472 0x55a011c01903f2 0x14b429585b5001a 0x4e40de8636801b))) (q (q (w 0xac0014025806e 0x7d410981350a62 0xa2c23183e7004a 0xc01081568007) (w 0x3c011805b001a 0x400c80010a3e 0x3608684de8007 0xacc03880810965)) (q (w 0x3c1ce802f0a36 0x8400840238032 0x8c01c801f001a 0xc1d7800f0032) (w 0x384004400d8002 0x392008c1450036 0x10c04e81ed007e 0x5b42668369066a)))) (q (q (q (w 0x1c341e08219082e 0x9c433f82290d0a 0x6400881830566 0x40078003001a) (w 0x1e4056400189ee 0x19c2001c0070206 0x16c288852b007a 0x126c0fa81fd029a)) (q (w 0x34c09a8473088a 0x400782a10516 0x7d40fe40078286 0x1c17c800f026a) (w 0xe22003c51f0002 0x10fc02281fb027e 0x1c05b80fd00ba 0xd2003c001001e))) (q (q (w 0x3c28d810301da 0x159c067400d8002 0x3428a852d0a4e 0x2c06680df0176) (w 0x1c17b82af0012 0xabc00480190002 0x1e000800705ee 0xa141f8838d02a1)) (q (w 0x30414a811d0402 0x2e06984b90b82 0xe00780030011 0x1c403b8029004d) (w 0x3c020807d0412 0x984287400d800e 0x114150847309ae 0x1741e780fd0486))))) (q (q (q (q (w 0x3740018005016e 0x44429040118002 0xebc00881070a32 0xa008c00706ea) (w 0x5fa001c00101ba 0x66c006852f050a 0x3f426c8017003a 0xc00280b700ba)) (q (w 0xe0008011001e 0xc08380ff0029 0xe00380010022 0x71413f821b0bbd) (w 0x160018001001e 0xbfc28d87010a1d 0x11415084730a1e 0xe405b805d01fa))) (q (q (w 0xe00180050002 0x405a806b0011 0xe2401783c8800b 0x11403281f3025e) (w 0x1426280fd0472 0x2002c001001e 0x131400940098162 0x400780050012)) (q (w 0x400180a50006 0x1484081800a8007 0x1c0078107002a 0x400180df019a) (w 0x1405e851a800b 0xc06f80cd0176 0x6410340058002 0x4140008003000a)))) (w 0x2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h31 h32 h43 h55 h59 h60 h61 h80 h95 h96 h107 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u76 := (R (R (R Z3929 u12 12) u43 43) u107 107)
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u91 := (R (R (R Z4039 u27 27) u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u51 := (R (R (R Z4118 u43 43) u107 107) u115 115)
  have u57 := (R (R (R Z4121 u43 43) u107 107) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1516 32),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u80 Z387 80),(R Z1979 u55 55),Z3762,(R u80 Z387 80)⟩,⟨(R u80 Z807 80),Z2307,Z3980,(R u80 Z807 80)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2726 u55 55) u61 61),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z128 65),Z1746,Z3428,(R u65 Z128 65)⟩,⟨(R u65 Z452 65),Z2025,Z3830,(R u65 Z452 65)⟩,⟨Z949,Z2345,(R (R Z4123 u43 43) u107 107),Z949⟩,⟨(R u32 Z1202 32),Z2783,(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1841 98),Z3540,(R u65 Z239 65)⟩,⟨Z628,Z2059,Z3880,Z628⟩,⟨Z1053,(R u63 Z2385 63),Z1053,Z1053⟩,⟨(R u91 Z1273 91),(R (R Z2906 u119 119) u128 128),(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩,⟨⟨Z333,(R u34 Z1906 34),Z3617,Z333⟩,⟨Z663,(R u98 Z2151 98),Z3940,Z663⟩,⟨(R u18 Z1095 18),(R (R (R u51 Z2619 51) u55 55) u59 59),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R Z1473 u31 31) u61 61),(R u60 (R u28 Z3087 28) 60),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1535,Z3325,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z420 1),Z1988,Z3789,(R u1 Z420 1)⟩,⟨(R u80 (R u76 Z814 76) 80),(R (R Z2326 u111 111) u125 125),(R (R Z4054 u43 43) u107 107),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1158,(R (R Z2750 u119 119) u125 125),Z1158,Z1158⟩⟩,⟨⟨(R (R (R Z165 u2 2) u12 12) u20 20),(R (R (R Z1796 u97 97) u107 107) u115 115),Z3465,(R (R (R Z165 u2 2) u12 12) u20 20)⟩,⟨Z512,Z2040,Z3837,Z512⟩,⟨(R u82 Z1009 82),Z2359,Z4132,(R u82 Z1009 82)⟩,⟨Z1215,(R Z2802 u114 114),Z1215,Z1215⟩⟩,⟨⟨Z308,Z1867,Z3559,Z308⟩,⟨Z633,(R u57 Z2083 57),Z3884,Z633⟩,⟨Z1064,(R u63 Z2398 63),Z1064,Z1064⟩,⟨(R u82 Z1331 82),(R Z2911 u128 128),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z340,(R u34 Z1917 34),Z3635,Z340⟩,⟨(R Z694 u16 16),(R u98 Z2163 98),(R (R Z3950 u43 43) u107 107),(R Z694 u16 16)⟩,⟨(R u82 Z1109 82),(R u60 (R u51 Z2655 51) 60),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1490,Z3197,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 (R u28 Z1617 28) 32),Z3335,(R u1 Z102 1)⟩,⟨(R u1 Z426 1),(R (R Z2009 u111 111) u119 119),Z3810,(R u1 Z426 1)⟩,⟨(R u82 Z906 82),Z2331,Z4105,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2762,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1811 34),Z3491,(R u1 Z211 1)⟩,⟨(R u91 (R u76 Z544 76) 91),Z2044,Z3860,(R u91 (R u76 Z544 76) 91)⟩,⟨Z1027,Z2367,Z4158,Z1027⟩,⟨(R Z1229 u96 96),Z2871,(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨Z315,Z1886,Z3591,Z315⟩,⟨Z650,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3897,Z650⟩,⟨(R Z1072 u81 81),(R (R Z2458 u16 16) u64 64),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u123 (R u91 Z1382 91) 123),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u123 (R u91 Z1382 91) 123),(R u123 (R u91 Z1382 91) 123)⟩⟩,⟨⟨Z344,(R u98 Z1936 98),Z3684,Z344⟩,⟨(R u80 Z713 80),(R u76 Z2262 76),Z3957,(R u80 Z713 80)⟩,⟨(R u82 Z1120 82),(R (R (R Z2695 u114 114) u115 115) u124 124),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3201 u61 61) u64 64),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1735 98),Z3357,(R u65 Z118 65)⟩,⟨(R u65 Z446 65),Z2016,Z3823,(R u65 Z446 65)⟩,⟨Z917,Z2341,(R (R Z4114 u43 43) u107 107),Z917⟩,⟨(R u32 Z1184 32),(R Z2778 u50 50),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1828 98),Z3500,(R u65 Z232 65)⟩,⟨(R (R u76 Z615 76) u92 92),Z2051,Z3873,(R (R u76 Z615 76) u92 92)⟩,⟨Z1043,Z2375,Z1043,Z1043⟩,⟨(R u57 Z1254 57),(R (R Z2883 u55 55) u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨Z329,Z1898,Z3613,Z329⟩,⟨Z657,(R u34 Z2134 34),Z3909,Z657⟩,⟨(R u18 Z1083 18),(R (R Z2482 u111 111) u128 128),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1452,Z3010,Z1452,Z1452⟩⟩,⟨⟨Z349,(R u98 Z1943 98),Z3735,Z349⟩,⟨(R (R Z749 u16 16) u31 31),(R Z2297 u61 61),Z3971,(R (R Z749 u16 16) u31 31)⟩,⟨Z1132,Z2710,Z1132,Z1132⟩,⟨(R u32 Z1503 32),(R (R Z3225 u125 125) u128 128),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1532,Z3317,(R u65 Z24 65)⟩,⟨Z402,(R Z1982 u55 55),Z3763,Z402⟩,⟨(R u80 (R u76 Z808 76) 80),Z2311,(R (R Z4023 u43 43) u107 107),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2736,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z129 65),(R u51 Z1752 51),Z3451,(R u65 Z129 65)⟩,⟨Z455,Z2028,Z3832,Z455⟩,⟨(R u91 Z960 91),Z2356,Z4124,(R u91 Z960 91)⟩,⟨Z1211,Z2788,Z1211,Z1211⟩⟩,⟨⟨(R Z298 u66 66),Z1852,Z3542,(R Z298 u66 66)⟩,⟨Z630,Z2060,Z3881,Z630⟩,⟨Z1057,(R u63 Z2390 63),Z1057,Z1057⟩,⟨(R u82 Z1319 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z334,(R u34 Z1910 34),Z3619,Z334⟩,⟨Z664,(R u98 Z2154 98),Z3943,Z664⟩,⟨(R u82 Z1103 82),(R (R (R u51 Z2620 51) u55 55) u59 59),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1478,(R u60 (R u28 Z3091 28) 60),Z1478,Z1478⟩⟩⟩,⟨⟨⟨Z88,Z1536,Z3327,Z88⟩,⟨(R u1 Z421 1),(R (R Z2005 u111 111) u119 119),Z3801,(R u1 Z421 1)⟩,⟨(R u80 (R u76 Z816 76) 80),(R (R Z2328 u111 111) u125 125),Z4056,(R u80 (R u76 Z816 76) 80)⟩,⟨Z1167,(R (R (R Z2752 u113 113) u119 119) u125 125),Z1167,Z1167⟩⟩,⟨⟨(R u76 Z172 76),Z1799,Z3467,(R u76 Z172 76)⟩,⟨(R (R (R Z536 u12 12) u27 27) u43 43),Z2041,Z3839,(R (R (R Z536 u12 12) u27 27) u43 43)⟩,⟨(R u82 Z1012 82),Z2361,Z4136,(R u82 Z1012 82)⟩,⟨Z1218,(R Z2804 u114 114),Z1218,Z1218⟩⟩,⟨⟨Z309,(R Z1877 u33 33),Z3560,Z309⟩,⟨Z634,(R (R Z2086 u33 33) u43 43),Z3885,Z634⟩,⟨Z1065,(R u63 Z2402 63),Z1065,Z1065⟩,⟨(R u82 Z1332 82),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z341,(R u34 Z1922 34),Z3639,Z341⟩,⟨(R Z695 u16 16),Z2223,Z3951,(R Z695 u16 16)⟩,⟨(R u82 Z1113 82),(R u60 Z2664 60),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1494 u95 95),(R (R Z3198 u61 61) u64 64),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z3337,(R u1 Z103 1)⟩,⟨(R u65 Z437 65),(R (R Z2010 u111 111) u119 119),Z3813,(R u65 Z437 65)⟩,⟨(R u82 Z907 82),Z2332,Z4109,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2767,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R u34 Z1814 34),Z3495,(R u1 Z212 1)⟩,⟨(R u91 (R u76 Z546 76) 91),Z2045,Z3861,(R u91 (R u76 Z546 76) 91)⟩,⟨Z1032,Z2369,Z4161,Z1032⟩,⟨(R Z1230 u96 96),Z2872,(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨Z317,Z1892,Z3594,Z317⟩,⟨Z652,Z2117,Z3900,Z652⟩,⟨(R Z1074 u81 81),(R (R Z2459 u16 16) u64 64),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u123 (R u91 Z1387 91) 123),Z2965,(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩⟩,⟨⟨Z345,(R u98 Z1937 98),Z3686,Z345⟩,⟨Z739,(R u76 Z2267 76),Z3960,Z739⟩,⟨(R u82 Z1121 82),(R (R (R Z2697 u114 114) u115 115) u124 124),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3220,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1736 98),Z3399,(R u65 Z125 65)⟩,⟨(R u65 Z447 65),Z2019,Z3826,(R u65 Z447 65)⟩,⟨(R u51 Z936 51),Z2342,(R (R Z4115 u43 43) u107 107),(R u51 Z936 51)⟩,⟨(R u32 Z1190 32),(R Z2779 u50 50),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1836 98),Z3517,(R u65 Z233 65)⟩,⟨Z618,Z2053,Z3874,Z618⟩,⟨(R Z1044 u17 17),Z2377,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R (R (R Z1256 u17 17) u26 26) u27 27),(R (R Z2884 u55 55) u64 64),(R (R (R Z1256 u17 17) u26 26) u27 27),(R (R (R Z1256 u17 17) u26 26) u27 27)⟩⟩,⟨⟨Z330,(R Z1900 u97 97),Z3614,Z330⟩,⟨Z658,(R u34 Z2137 34),Z3913,Z658⟩,⟨(R u18 Z1087 18),(R u57 (R u51 Z2499 51) 57),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1455,(R (R (R Z3013 u114 114) u121 121) u124 124),Z1455,Z1455⟩⟩,⟨⟨Z353,(R u98 Z1948 98),Z3739,Z353⟩,⟨(R u80 Z752 80),(R Z2299 u61 61),Z3972,(R u80 Z752 80)⟩,⟨Z1135,(R (R Z2721 u55 55) u61 61),Z1135,Z1135⟩,⟨(R u32 Z1504 32),(R (R Z3226 u125 125) u128 128),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1533,Z3318,(R u65 Z25 65)⟩,⟨Z406,(R Z1984 u55 55),Z3784,Z406⟩,⟨(R u80 (R u76 Z810 76) 80),(R (R Z2323 u111 111) u125 125),Z4025,(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2747 u113 113) u119 119) u125 125),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),(R u51 Z1765 51),Z3460,(R u65 Z130 65)⟩,⟨(R u76 Z488 76),Z2031,Z3833,(R u76 Z488 76)⟩,⟨(R u82 Z997 82),Z2357,Z4128,(R u82 Z997 82)⟩,⟨Z1212,Z2793,Z1212,Z1212⟩⟩,⟨⟨Z300,Z1854,Z3543,Z300⟩,⟨Z631,Z2064,Z3882,Z631⟩,⟨Z1058,(R u63 Z2392 63),Z1058,Z1058⟩,⟨(R u82 Z1322 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z335,(R u34 Z1911 34),Z3620,Z335⟩,⟨Z666,(R u98 Z2157 98),Z3945,Z666⟩,⟨(R u82 Z1107 82),Z2647,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1479,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1547 u96 96),Z3328,(R u1 Z91 1)⟩,⟨(R u1 Z423 1),(R Z2006 u111 111),Z3803,(R u1 Z423 1)⟩,⟨(R u80 (R u76 Z821 76) 80),Z2329,Z4064,(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1176 u95 95),Z2753,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R Z190 u66 66),(R u34 Z1801 34),Z3488,(R Z190 u66 66)⟩,⟨(R u76 Z539 76),Z2042,Z3854,(R u76 Z539 76)⟩,⟨(R Z1021 u92 92),Z2363,Z4137,(R Z1021 u92 92)⟩,⟨Z1224,(R Z2805 u114 114),Z1224,Z1224⟩⟩,⟨⟨Z310,Z1880,Z3561,Z310⟩,⟨Z647,Z2097,Z3886,Z647⟩,⟨Z1069,Z2435,Z1069,Z1069⟩,⟨(R Z1337 u92 92),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨Z342,(R u34 Z1924 34),Z3641,Z342⟩,⟨(R u80 Z700 80),(R u60 Z2235 60),Z3952,(R u80 Z700 80)⟩,⟨(R u82 Z1115 82),Z2692,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3199 u61 61) u64 64),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 Z1723 34),Z3339,(R u1 Z104 1)⟩,⟨(R u65 Z440 65),Z2011,Z3816,(R u65 Z440 65)⟩,⟨(R u82 Z910 82),Z2333,Z4110,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2768,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1826 98),Z3496,(R u65 Z227 65)⟩,⟨(R u91 Z550 91),Z2046,Z3866,(R u91 Z550 91)⟩,⟨Z1038,Z2371,Z4164,Z1038⟩,⟨(R Z1234 u96 96),(R (R Z2880 u55 55) u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z318,Z1893,Z3595,Z318⟩,⟨Z654,(R u34 Z2119 34),Z3906,Z654⟩,⟨(R u18 Z1081 18),(R (R Z2460 u16 16) u64 64),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),(R u60 (R u57 Z2966 57) 60),(R (R (R u91 Z1388 91) u92 92) u95 95),(R (R (R u91 Z1388 91) u92 92) u95 95)⟩⟩,⟨⟨Z346,(R u98 Z1938 98),Z3697,Z346⟩,⟨(R (R Z747 u16 16) u31 31),Z2276,Z3969,(R (R Z747 u16 16) u31 31)⟩,⟨Z1129,Z2700,Z1129,Z1129⟩,⟨Z1500,Z3223,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1739 98),Z3422,(R u65 Z126 65)⟩,⟨(R u65 Z449 65),Z2020,Z3828,(R u65 Z449 65)⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),Z2343,(R (R Z4119 u43 43) u107 107),(R (R (R Z938 u17 17) u20 20) u27 27)⟩,⟨(R u32 Z1191 32),Z2781,(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1837 98),Z3524,(R u65 Z237 65)⟩,⟨Z621,Z2054,Z3875,Z621⟩,⟨(R Z1048 u17 17),Z2380,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u91 Z1262 91),Z2897,(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩,⟨⟨Z331,(R Z1901 u97 97),Z3615,Z331⟩,⟨Z659,(R u98 Z2145 98),Z3914,Z659⟩,⟨(R u18 Z1089 18),(R (R (R u51 Z2615 51) u55 55) u59 59),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z3015 u114 114) u121 121) u124 124),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R Z377 u16 16),(R u98 Z1950 98),Z3756,(R Z377 u16 16)⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2300 u61 61),Z3976,(R (R Z776 u95 95) u111 111)⟩,⟨Z1141,(R (R Z2722 u55 55) u61 61),Z1141,Z1141⟩,⟨Z1510,(R (R Z3227 u125 125) u128 128),Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1534,Z3323,(R u65 Z28 65)⟩,⟨(R u1 Z417 1),Z1985,Z3787,(R u1 Z417 1)⟩,⟨(R u80 Z812 80),(R (R Z2325 u111 111) u125 125),Z4030,(R u80 Z812 80)⟩,⟨Z1156,(R (R (R Z2748 u113 113) u119 119) u125 125),Z1156,Z1156⟩⟩,⟨⟨Z139,Z1779,Z3462,Z139⟩,⟨(R Z510 u66 66),Z2039,Z3835,(R Z510 u66 66)⟩,⟨(R u82 Z1000 82),Z2358,Z4129,(R u82 Z1000 82)⟩,⟨Z1214,Z2794,Z1214,Z1214⟩⟩,⟨⟨Z305,Z1866,Z3553,Z305⟩,⟨Z632,(R u57 Z2070 57),Z3883,Z632⟩,⟨Z1063,(R u63 Z2396 63),Z1063,Z1063⟩,⟨(R u82 Z1323 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z336,(R u34 Z1916 34),Z3632,Z336⟩,⟨Z669,(R u98 Z2160 98),Z3949,Z669⟩,⟨(R u82 Z1108 82),(R u60 (R u51 Z2652 51) 60),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1481,Z3177,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1552 u96 96),Z3331,(R u1 Z99 1)⟩,⟨(R u1 Z424 1),(R (R Z2008 u111 111) u119 119),Z3806,(R u1 Z424 1)⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50),Z2330,(R (R Z4103 u43 43) u107 107),(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2755,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z194,(R u34 Z1810 34),Z3489,Z194⟩,⟨(R u91 (R u76 Z541 76) 91),Z2043,Z3858,(R u91 (R u76 Z541 76) 91)⟩,⟨Z1023,Z2365,Z4140,Z1023⟩,⟨Z1227,Z2859,Z1227,Z1227⟩⟩,⟨⟨Z314,Z1881,Z3589,Z314⟩,⟨Z648,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3896,Z648⟩,⟨(R Z1070 u81 81),(R Z2456 u64 64),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u91 Z1381 91),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨Z343,(R u98 Z1932 98),Z3670,Z343⟩,⟨(R u80 Z701 80),(R u60 Z2240 60),Z3956,(R u80 Z701 80)⟩,⟨(R u82 Z1119 82),(R (R (R Z2694 u114 114) u115 115) u124 124),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3200 u61 61) u64 64),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3341,(R u65 Z115 65)⟩,⟨(R u65 Z443 65),Z2013,Z3817,(R u65 Z443 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2339,Z4113,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,(R Z2776 u50 50),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1827 98),Z3498,(R u65 Z231 65)⟩,⟨(R u91 Z555 91),Z2047,Z3868,(R u91 Z555 91)⟩,⟨Z1039,Z2374,Z1039,Z1039⟩,⟨Z1235,(R (R Z2881 u55 55) u64 64),Z1235,Z1235⟩⟩,⟨⟨Z320,Z1894,Z3596,Z320⟩,⟨Z656,(R u34 Z2122 34),(R (R Z3907 u43 43) u107 107),Z656⟩,⟨(R u18 Z1082 18),(R u80 Z2479 80),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1447,(R u60 (R u57 Z2968 57) 60),Z1447,Z1447⟩⟩,⟨⟨Z347,(R u98 Z1942 98),Z3704,Z347⟩,⟨(R (R Z748 u16 16) u31 31),Z2277,(R (R Z3970 u43 43) u107 107),(R (R Z748 u16 16) u31 31)⟩,⟨Z1130,Z2706,Z1130,Z1130⟩,⟨(R u32 Z1502 32),(R (R Z3224 u125 125) u128 128),(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3427,(R u65 Z127 65)⟩,⟨(R u65 Z450 65),Z2021,Z3829,(R u65 Z450 65)⟩,⟨(R u91 Z948 91),Z2344,(R (R Z4120 u43 43) u107 107),(R u91 Z948 91)⟩,⟨(R u32 Z1197 32),Z2782,(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1839 98),Z3536,(R u65 Z238 65)⟩,⟨Z622,Z2057,Z3877,Z622⟩,⟨Z1051,Z2381,Z1051,Z1051⟩,⟨(R u91 Z1264 91),Z2901,(R u91 Z1264 91),(R u91 Z1264 91)⟩⟩,⟨⟨Z332,(R Z1903 u97 97),Z3616,Z332⟩,⟨Z660,(R u98 Z2148 98),Z3917,Z660⟩,⟨(R u18 Z1094 18),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1471 u31 31) u61 61),(R u60 (R u28 Z3086 28) 60),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R Z378 u16 16),Z1959,Z3758,(R Z378 u16 16)⟩,⟨(R u80 (R u76 Z804 76) 80),(R Z2302 u61 61),Z3977,(R u80 (R u76 Z804 76) 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2724 u55 55) u61 61),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 Z1515 32),(R Z3228 u125 125),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
