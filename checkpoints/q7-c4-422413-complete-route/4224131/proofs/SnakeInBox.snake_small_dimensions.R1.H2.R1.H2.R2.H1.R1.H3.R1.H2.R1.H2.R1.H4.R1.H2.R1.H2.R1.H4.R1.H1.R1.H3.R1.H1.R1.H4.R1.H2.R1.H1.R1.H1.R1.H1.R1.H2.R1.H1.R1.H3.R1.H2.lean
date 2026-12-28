import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 105563585773596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 14564270217) (lf 133605898215603)) (node (node (lf 112711552966797) (lf 12885688384) (lf 112711552966797) (lf 112711552966797)) (lf 792729753094504590) (lf 1089988771796639890) (lf 3547567)) (node (lf 954862087519248530) (lf 12148170901) (lf 16980353229) (lf 3440961)) (node (lf 2214813711) (lf 95509714830349899516968988) (lf 1630362445917470794) (lf 3482023))) (node (node (node (lf 2617434119) (lf 12885426211) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 5436448781) (lf 1990887)) (node (node (lf 96216999387275) (lf 16912449603) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446953) (lf 14832803989) (lf 3408159)) (node (lf 117657878806662) (lf 3825639449) (lf 106390194929471084095537184) (lf 3293515)) (node (lf 6509830161) (lf 106115221553312) (lf 68726792478797) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 16241279011) (lf 84122371432583) (lf 84122371432583)) (lf 129204361715851) (lf 100948774286038799349235726) (lf 14020102025498824900700)) (node (node (lf 114910844559501) (lf 133055269191766) (lf 114910844559501) (lf 114910844559501)) (lf 106114751733905) (lf 6510288983) (lf 3244331)) (node (lf 1269787) (lf 33539064487979) (lf 958565) (lf 3473751)) (node (lf 417827) (lf 1630279) (lf 9298226494919463764140) (lf 105562780467216))) (node (node (node (lf 5033517067) (lf 138550143057966) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 62128917192721) (lf 1056865)) (node (node (lf 10403094675) (lf 16242221170) (lf 10403094675) (lf 10403094675)) (lf 102816485367955) (lf 14765670602) (lf 3408183)) (node (lf 1286173) (lf 35738222026781) (lf 7584161895) (lf 3506535)) (node (lf 1026919682631073954) (lf 5973286983) (lf 1085497268139327664) (lf 102264782405656)))) (node (node (node (node (lf 1204363) (lf 10469769244) (lf 1204363) (lf 1204363)) (lf 3825541129) (lf 58829174300683) (lf 7852679253)) (node (node (lf 1140973575) (lf 128655746220096) (lf 1140973575) (lf 1140973575)) (lf 1450033) (lf 5704933397) (lf 3178765)) (node (lf 5838675991) (lf 16443154581) (lf 139103053652125) (lf 3547567)) (node (lf 1288081172622163982) (lf 35738221944865) (lf 130307900334251) (lf 3424627))) (node (node (node (lf 10134560903) (lf 14362001443) (lf 10134560903) (lf 10134560903)) (lf 58827831894059) (lf 15906480331) (lf 7852597337)) (node (node (lf 44532435656719) (lf 1876046) (lf 44532435656719) (lf 44532435656719)) (lf 106114751783085) (lf 48934106488855) (lf 3522847)) (node (lf 84122774184073) (lf 532537) (lf 1859683) (lf 3457359)) (node (lf 53328528744465) (lf 680003) (lf 68727060930605) (lf 3359103))) (node (node (node (lf 110511187435657) (lf 102266258800686) (lf 110511187435657) (lf 110511187435657)) (lf 8633913990596238000266) (lf 1712209) (lf 139104664527069)) (node (node (lf 7674638256168252850312) (lf 15435874400) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7084346957107568115856) (lf 6510288981) (lf 3359023)) (node (lf 32437539397651) (lf 1414163272303001642) (lf 2007269) (lf 3342685)) (node (lf 1466531) (lf 56630687899719) (lf 62129722695729) (lf 9664462864))) (node (node (node (lf 11476787339) (lf 117660227125306) (lf 11476787339) (lf 11476787339)) (lf 1433647) (lf 114912656949392) (lf 8657838145)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (lf 1089973376486105250) (lf 120960373571738) (lf 3522871)) (node (lf 85837127663781805736280084) (lf 33539064438813) (lf 7584161833) (lf 3342697)) (node (lf 3154436103) (lf 5436416009) (lf 64329148424243) (lf 10201333784)))) (node (node (node (node (lf 1105927) (lf 128653330300956) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 13758980235) (lf 8389566517)) (node (node (lf 43433863553039) (lf 639043) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622121) (lf 6241820693) (lf 3178773)) (node (lf 5838659603) (lf 3825524759) (lf 794719) (lf 3260741)) (node (lf 2214830105) (lf 11806492703664571351072) (lf 129758144512170) (lf 3309941))) (node (node (node (lf 11208351879) (lf 1876003) (lf 11208351879) (lf 11208351879)) (lf 90068884478223274941366282) (lf 14027432077) (lf 1693423836420964408)) (node (node (lf 82209907356971112272592904) (lf 16241279054) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 97318524493969) (lf 12617996332616565440534) (lf 3260709)) (node (lf 119309428007063) (lf 4362543157) (lf 106994141370980030466244642) (lf 3342673)) (node (lf 106113677893777) (lf 11953940565911115726914) (lf 139104396091627) (lf 3473791))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 62127843434569) (lf 16980476124)) (node (node (lf 1812111379) (lf 16912449632) (lf 1812111379) (lf 1812111379)) (lf 7717953587) (lf 6510288921) (lf 3506479)) (node (lf 10404224881745549475850) (lf 102816351084699) (lf 1612345848116297798) (lf 3490145)) (node (lf 1417379) (lf 98530627489893313900199942) (lf 13577380161132188794928) (lf 128652524994576))) (node (node (node (lf 13624500363) (lf 126456320278586) (lf 13624500363) (lf 13624500363)) (lf 25841409253391) (lf 63227757748243) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 133056611369066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825639475) (lf 53332555767837) (lf 3522875)) (node (lf 86322065875085) (lf 68723839311925) (lf 132506789159081) (lf 3539307)) (node (lf 96218610196615) (lf 14027399367) (lf 1666395090623021106) (lf 128653061865496)))) (node (node (node (node (lf 4764803079) (lf 11677319203) (lf 4764803079) (lf 4764803079)) (lf 15637815465) (lf 6241755211) (lf 139104664330421)) (node (node (lf 3154239495) (lf 15435874371) (lf 3154239495) (lf 3154239495)) (lf 62125695688721) (lf 16443416787) (lf 3244315)) (node (lf 5838659591) (lf 170428060712982) (lf 53332555800657) (lf 3211591)) (node (lf 2214797329) (lf 106115221553312) (lf 1941613) (lf 3449251))) (node (node (node (lf 13356032135) (lf 15704342563) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 44535523139599) (lf 68727329366109)) (node (node (lf 97316511015053) (lf 15369683030) (lf 97316511015053) (lf 97316511015053)) (lf 132503030849681) (lf 1777753) (lf 3211559)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 1876069) (lf 3342675)) (node (lf 105563922071696) (lf 1745101) (lf 139104396091597) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 126455514972206) (lf 2885804043) (lf 2885804043)) (lf 4094009357) (lf 62128917192781) (lf 8658067569)) (node (node (lf 3422773267) (lf 15705350250) (lf 3422773267) (lf 3422773267)) (lf 7718002739) (lf 14832787659) (lf 3244337)) (node (lf 10537361547) (lf 102816283967642) (lf 15638257891) (lf 3309923)) (node (lf 1876137) (lf 117661167575174) (lf 132506990739664) (lf 85772107743256))) (node (node (node (lf 95118293049483) (lf 138550948364346) (lf 95118293049483) (lf 95118293049483)) (lf 1360112928808026126) (lf 118211795902611) (lf 3350935)) (node (node (lf 86321931657363) (lf 138554706460786) (lf 86321931657363) (lf 86321931657363)) (lf 7852204085) (lf 12839366271999003951132) (lf 3326269)) (node (lf 990879889489084564) (lf 68723570810909) (lf 59930565173323) (lf 3342701)) (node (lf 1035923583015338118) (lf 14564335817) (lf 134706483585203) (lf 10469269532))))) (node (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 8560262142083443769480) (lf 1099011914909499570)) (node (node (lf 918828892453707914) (lf 12885729344) (lf 918828892453707914) (lf 918828892453707914)) (lf 96768768688270) (lf 5973385299) (lf 3383707)) (node (lf 1237015) (lf 16443154611) (lf 14832738461) (lf 3473729)) (node (lf 2214780943) (lf 1581121) (lf 1630362445917470762) (lf 3539313))) (node (node (node (lf 4764917767) (lf 12886237248) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 7315628109) (lf 1990871)) (node (node (lf 96216999387271) (lf 14362001486) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446929) (lf 16443416725) (lf 3440927)) (node (lf 1253401) (lf 466997) (lf 106390194929471084095471648) (lf 3342667)) (node (lf 6510092321) (lf 106115221553312) (lf 68726792478765) (lf 3375485))) (node (node (node (lf 92919001325703) (lf 16241680498) (lf 92919001325703) (lf 92919001325703)) (lf 129205167022219) (lf 12322848423588720623630) (lf 14020102025498824900668)) (node (node (lf 6493974569610265067656) (lf 138552827412566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607913) (lf 53332287348761) (lf 3260715)) (node (lf 1946378259) (lf 33539064487963) (lf 1876195) (lf 3490135)) (node (lf 811043) (lf 47834058006599) (lf 9298240007367613317292) (lf 9664225296))) (node (node (node (lf 11476770955) (lf 105565599039546) (lf 11476770955) (lf 11476770955)) (lf 11879686285) (lf 101553901350691461164236816) (lf 1056833)) (node (node (lf 12013707411) (lf 16912449637) (lf 12013707411) (lf 12013707411)) (lf 133603213615283) (lf 120960373571738) (lf 3424567)) (node (lf 33537319477275) (lf 68723839311931) (lf 7047274569) (lf 3178857)) (node (lf 1368103) (lf 7047028807) (lf 1990771) (lf 105563317338136)))) (node (node (node (node (lf 1335435) (lf 10469810204) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 12175202411205714526218) (lf 7852679221)) (node (node (lf 43431850270727) (lf 131954281152576) (lf 43431850270727) (lf 43431850270727)) (lf 35737416622125) (lf 6241853525) (lf 3375377)) (node (lf 5838675991) (lf 1098979476296319124) (lf 1135028616360984732) (lf 3178821)) (node (lf 1288081172622131214) (lf 35737953509409) (lf 130307900137643) (lf 3473779))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (lf 58827026554891) (lf 13758980237) (lf 7852466233)) (node (node (lf 44533509398541) (lf 15435874382) (lf 44533509398541) (lf 44533509398541)) (lf 97318524526737) (lf 12617996333166656897094) (lf 3178789)) (node (lf 101715094462613) (lf 3825541145) (lf 63229100089443) (lf 3490127)) (node (lf 53330676293657) (lf 811075) (lf 110016382146554406048989228) (lf 3383707))) (node (node (node (lf 110512261177481) (lf 105564793733166) (lf 110512261177481) (lf 110512261177481)) (lf 1417261) (lf 53331750412365) (lf 139104597410012)) (node (node (lf 7674638256168252833928) (lf 15704342624) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855234388183685070992) (lf 53332287332377) (lf 3408175)) (node (lf 32437539397643) (lf 1414163272303001626) (lf 1892455) (lf 3318163)) (node (lf 1859747) (lf 56630687948871) (lf 62129454063665) (lf 9664503824))) (node (node (node (lf 13624270987) (lf 12483035194) (lf 13624270987) (lf 13624270987)) (lf 26941189349415) (lf 1728595) (lf 3162371)) (node (node (lf 12013756563) (lf 133056342933606) (lf 12013756563) (lf 12013756563)) (lf 1089970077883973778) (lf 14094516378) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 68723570860077) (lf 108807456308923179341512744) (lf 3391851)) (node (lf 6912598055) (lf 7047159881) (lf 1666395641519816786) (lf 10201374744)))) (node (node (node (node (lf 1006706695) (lf 131951865233436) (lf 1006706695) (lf 1006706695)) (lf 15637749927) (lf 15772246155) (lf 112434676543674628493180980)) (node (node (lf 3154239499) (lf 14362001475) (lf 3154239499) (lf 3154239499)) (lf 62125695688745) (lf 7852433429) (lf 3277077)) (node (lf 188423) (lf 3422871575) (lf 6376054863) (lf 3293509)) (node (lf 2214830097) (lf 11806492703664571285536) (lf 129758144315562) (lf 3252619))) (node (node (node (lf 13355835527) (lf 1876131) (lf 13355835527) (lf 13355835527)) (lf 90068884532266470469812234) (lf 15906611405) (lf 1693423836420833336)) (node (node (lf 82209907429036952849072140) (lf 16912449614) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030849705) (lf 14564384979) (lf 3309861)) (node (lf 119307280490633) (lf 4362543145) (lf 1053968771944571042) (lf 3162451)) (node (lf 106113677861009) (lf 1679561) (lf 132507057873101) (lf 3506559))) (node (node (node (lf 1006739467) (lf 11677728814) (lf 1006739467) (lf 1006739467)) (lf 4094042157) (lf 62128917192783) (lf 139104597410012)) (node (node (lf 1812127763) (lf 15435874405) (lf 1812127763) (lf 1812127763)) (lf 63225878454323) (lf 119311441764505) (lf 3522863)) (node (lf 102814874558611) (lf 12550815914) (lf 1612345848116297766) (lf 3514795)) (node (lf 1482915) (lf 98531217785703672605851654) (lf 13577380161131920359472) (lf 131951059927056))) (node (node (node (lf 7453250302387237781643) (lf 128655343566906) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899417126) (lf 12470386349580669698066) (lf 3260675)) (node (node (lf 46732801187861) (lf 138554169589866) (lf 46732801187861) (lf 46732801187861)) (lf 4094074931) (lf 68725987057741) (lf 3244349)) (node (lf 121506572230805) (lf 35738221912093) (lf 1080992019110461640) (lf 3178861)) (node (lf 127005338443943) (lf 14564270279) (lf 16443662563) (lf 131951596797976)))) (node (node (node (node (lf 1543626759) (lf 11678277678) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 7315497035) (lf 1135041812513980628)) (node (node (lf 5301723143) (lf 15704342595) (lf 5301723143) (lf 5301723143)) (lf 35737416605713) (lf 14295916693) (lf 3326235)) (node (lf 118207768879251) (lf 170427658059798) (lf 53332555735073) (lf 3342663)) (node (lf 4362346521) (lf 12953518256) (lf 68727060930667) (lf 3473785))) (node (node (node (lf 7305658333200028598407) (lf 15704809578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 44535523106831) (lf 68727329366077)) (node (node (lf 114908697059469) (lf 126458199326806) (lf 114908697059469) (lf 114908697059469)) (lf 106114751766673) (lf 53332287348821) (lf 3309863)) (node (lf 7969822186296669536392) (lf 105565532881064) (lf 827491) (lf 3359063)) (node (lf 864779649611399312) (lf 1876173) (lf 139104396091565) (lf 10939924496))) (node (node (node (lf 5033287691) (lf 128654538260526) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 53331750395921) (lf 8658067553)) (node (node (lf 5570256915) (lf 16107044965) (lf 5570256915) (lf 5570256915)) (lf 7717937171) (lf 14832787611) (lf 3162419)) (node (lf 12550643867) (lf 102816283967642) (lf 15638257831) (lf 3342691)) (node (lf 1482925) (lf 126457260597382) (lf 132506990739632) (lf 10200834072))) (node (node (node (lf 112710479093899) (lf 12885450816) (lf 112710479093899) (lf 112710479093899)) (lf 96218744414351) (lf 16309215443) (lf 3449251)) (node (lf 117108257235091) (lf 4094074901) (lf 12839492372788570325020) (lf 3350935)) (node (lf 990879889489084556) (lf 68723570745373) (lf 59930565173291) (lf 3285391)) (node (lf 1384489) (lf 15638077641) (lf 16309313747) (lf 10940022812))))) (node (node (node (node (node (lf 1204359) (lf 10469621788) (lf 1204359) (lf 1204359)) (lf 3288670217) (lf 1663051) (lf 2007157)) (node (node (lf 1171471) (lf 15369502784) (lf 1171471) (lf 1171471)) (lf 96768768655502) (lf 6241820755) (lf 3178761)) (node (lf 1677910035) (lf 12416622741) (lf 16980353181) (lf 3506497)) (node (lf 1812127759) (lf 35738222010417) (lf 1630362445917274154) (lf 3359091))) (node (node (node (lf 4765048839) (lf 639011) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 14027432139) (lf 1892567)) (node (node (lf 79174434898054) (lf 786510) (lf 79174434898054) (lf 79174434898054)) (lf 91882494582086001678942224) (lf 1761367) (lf 3473695)) (node (lf 84628054252200188107210772) (lf 4362543145) (lf 106390194929471083827036192) (lf 3359055)) (node (lf 53328528777241) (lf 581699) (lf 59930564993069) (lf 3391869))) (node (node (node (lf 110511187370119) (lf 16912449571) (lf 110511187370119) (lf 110511187370119)) (lf 6862972516324592599178) (lf 12322848423588720590862) (lf 14020102025498824769596)) (node (node (lf 7674566190327676371080) (lf 827488) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030800529) (lf 5973401673) (lf 3309867)) (node (lf 1946378251) (lf 33539064422427) (lf 1908965) (lf 3539287)) (node (lf 1368227) (lf 56630151028807) (lf 1974385) (lf 9664315408))) (node (node (node (lf 13624254603) (lf 12482797626) (lf 13624254603) (lf 13624254603)) (lf 15906250925) (lf 132505178579089) (lf 8657969249)) (node (node (lf 14161191059) (lf 16913309820) (lf 14161191059) (lf 14161191059)) (lf 133603213598867) (lf 14765670554) (lf 3473719)) (node (lf 51129505521691) (lf 33539064504349) (lf 7047274537) (lf 3211625)) (node (lf 3154452519) (lf 5973352521) (lf 64329148555347) (lf 10201186328)))) (node (node (node (node (lf 1335443) (lf 15369207836) (lf 1335443) (lf 1335443)) (lf 7046766601) (lf 12175328511995280900106) (lf 68727329415253)) (node (node (lf 3154255887) (lf 133053792796736) (lf 3154255887) (lf 3154255887)) (lf 26941189365777) (lf 7852466261) (lf 3457297)) (node (lf 188435) (lf 3825623079) (lf 6510338135) (lf 3195205)) (node (lf 1288081172219478030) (lf 11806208974138999439392) (lf 129207851638955) (lf 3506547))) (node (node (node (lf 13355786375) (lf 786467) (lf 13355786375) (lf 13355786375)) (lf 58827831861259) (lf 14832771277) (lf 7047159865)) (node (node (lf 44533509398537) (lf 15704342606) (lf 44533509398537) (lf 44533509398537)) (lf 132503030849709) (lf 12617996333166656897046) (lf 3195173)) (node (lf 119307280507029) (lf 466985) (lf 106993846205060452603936802) (lf 3539279)) (node (lf 88521223381137) (lf 630857) (lf 110016824868412175078228012) (lf 3408255))) (node (node (node (lf 110512261243017) (lf 11677491246) (lf 110512261243017) (lf 110512261243017)) (lf 3288703019) (lf 62127843434573) (lf 16980541676)) (node (node (lf 1204243) (lf 16107044960) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 6510288969) (lf 3440943)) (node (lf 3959644179) (lf 1414163272302936090) (lf 57731273482311) (lf 3375457)) (node (lf 10773348927599370633250) (lf 47834057990151) (lf 13577380161132188991568) (lf 15369109520))) (node (node (node (lf 11476885643) (lf 12483076154) (lf 11476885643) (lf 11476885643)) (lf 26941189349391) (lf 63227757764691) (lf 3187075)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 1089973376418857106) (lf 1810525) (lf 3391803)) (node (lf 85837127663781805736230924) (lf 68723570860061) (lf 132506789404873) (lf 3457387)) (node (lf 6912532487) (lf 5973286921) (lf 1666395641519816754) (lf 15369175064)))) (node (node (node (node (lf 1543577607) (lf 133051376877596) (lf 1543577607) (lf 1543577607)) (lf 12416589993) (lf 128656552321162) (lf 139104664576213)) (node (node (lf 5301723147) (lf 786499) (lf 5301723147) (lf 5301723147)) (lf 35737416622097) (lf 14564368595) (lf 3424537)) (node (lf 5838659591) (lf 170428060811302) (lf 778327) (lf 3342661)) (node (lf 4362346525) (lf 11806492703664302850080) (lf 1062978719843958954) (lf 3375481))) (node (node (node (lf 11208417415) (lf 15435874339) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 8707854109071898132620) (lf 1693423835615526968)) (node (node (lf 82209907429036952849072136) (lf 14362083414) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783057) (lf 14430134423) (lf 3326245)) (node (lf 6789122479188201341064) (lf 4362543129) (lf 1089997568963535010) (lf 3277139)) (node (lf 88521156264080) (lf 1745097) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 1812045835) (lf 11677769774) (lf 1812045835) (lf 1812045835)) (lf 3288702989) (lf 53331750412305) (lf 25636634718)) (node (node (lf 3422740499) (lf 15436914790) (lf 3422740499) (lf 3422740499)) (lf 63225475784723) (lf 119311441666201) (lf 3178801)) (node (lf 10537361555) (lf 12550815898) (lf 1612345848116068390) (lf 3539297)) (node (lf 1417385) (lf 118210990497927) (lf 132507057856689) (lf 133050571571216))) (node (node (node (lf 9887797121270329483274) (lf 131953878499386) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1360113478899417102) (lf 12470512450370236071954) (lf 3293443)) (node (node (lf 10182981059645284720658) (lf 133057014022256) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3557187605) (lf 53332555702301) (lf 3277117)) (node (lf 720662262378037388) (lf 68723839311917) (lf 1049465172316979368) (lf 3244397)) (node (lf 127005338427527) (lf 15638012103) (lf 16443662547) (lf 133051108442136)))) (node (node (node (node (lf 2617368583) (lf 12482723875) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 6241787981) (lf 1135041812513980596)) (node (node (lf 43433863536647) (lf 16107044931) (lf 43433863536647) (lf 43433863536647)) (lf 62126769446957) (lf 14832836821) (lf 3490077)) (node (lf 118207768879239) (lf 1515577) (lf 53332287299617) (lf 3162443)) (node (lf 6509830169) (lf 12953518240) (lf 62129722712141) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 16107044899) (lf 40133852274697) (lf 40133852274697)) (lf 102816082649227) (lf 43435743043599) (lf 68727329235005)) (node (node (lf 114909770817679) (lf 128657222615126) (lf 114909770817679) (lf 114909770817679)) (lf 132504104607917) (lf 5973401685) (lf 3326247)) (node (lf 7969822190145161576584) (lf 101716906541208) (lf 860261) (lf 3408215)) (node (lf 319523) (lf 1876181) (lf 132507057627309) (lf 95667175669776))) (node (node (node (lf 2885902347) (lf 131953073193006) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 62128917192777) (lf 8658067521)) (node (node (lf 5570453523) (lf 16108003440) (lf 5570453523) (lf 5570453523)) (lf 63225878437907) (lf 14832722075) (lf 3309875)) (node (lf 12550627475) (lf 35738222026805) (lf 1044962122311188646) (lf 3424615)) (node (lf 1876141) (lf 1646665) (lf 132506990543024) (lf 10939990040))) (node (node (node (lf 95118293082253) (lf 12885540928) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 14430134419) (lf 3482023)) (node (lf 99516339658901) (lf 7852236853) (lf 16980353237) (lf 3375425)) (node (lf 990879889489035404) (lf 95507501207548606221221916) (lf 59930564976683) (lf 3375473)) (node (lf 3288670247) (lf 14027399305) (lf 16309313715) (lf 95667980976156))))) (node (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 58829174317131) (lf 8389566579)) (node (node (lf 1140973579) (lf 126456722931776) (lf 1140973579) (lf 1140973579)) (lf 96218677297294) (lf 7852433491) (lf 3326217)) (node (lf 204823) (lf 16443187381) (lf 139103053717661) (lf 3522881)) (node (lf 1288081172622163990) (lf 35738222010401) (lf 1630361895557480490) (lf 3391859))) (node (node (node (lf 9597689991) (lf 1335374) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 14832738507) (lf 16242229462)) (node (node (lf 1187857) (lf 827470) (lf 1187857) (lf 1187857)) (lf 91882494649641645356941328) (lf 48934106587159) (lf 3490079)) (node (lf 84628054252200188107210760) (lf 4362543129) (lf 106390194929469984315408416) (lf 3440975)) (node (lf 53330676293661) (lf 614467) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 16912769148) (lf 92919001391241) (lf 92919001391241)) (lf 8633859947400709554314) (lf 12322848423038629232654) (lf 14020102025498287898684)) (node (node (lf 7674638256168252850316) (lf 1876064) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607889) (lf 5973401625) (lf 3326251)) (node (lf 3959660571) (lf 32439015923739) (lf 1941733) (lf 3244381)) (node (lf 1400995) (lf 43435608825863) (lf 62129722695761) (lf 117657408552976))) (node (node (node (lf 10403045515) (lf 12482887738) (lf 10403045515) (lf 10403045515)) (lf 1062946280693907596) (lf 132505178546321) (lf 8657969217)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 837768498751226002) (lf 14765605018) (lf 3506487)) (node (lf 51131384569883) (lf 68723570860085) (lf 7584161865) (lf 3309929)) (node (lf 6912548903) (lf 7047094345) (lf 64329148555315) (lf 117657945423896)))) (node (node (node (node (lf 89070240874630) (lf 126454307012636) (lf 89070240874630) (lf 89070240874630)) (lf 11879653543) (lf 15772262603) (lf 8389566549)) (node (node (lf 5301739535) (lf 138551351017536) (lf 5301739535) (lf 5301739535)) (lf 62125695688749) (lf 7852499029) (lf 3490065)) (node (lf 5838659603) (lf 3825623063) (lf 6510338127) (lf 3227973)) (node (lf 1318945) (lf 11806492703664571351088) (lf 129758144512202) (lf 3539315))) (node (node (node (lf 10134610055) (lf 1335392) (lf 10134610055) (lf 10134610055)) (lf 90067113590792198824411146) (lf 15906513101) (lf 1693423836420964440)) (node (node (lf 82208726765350394861289480) (lf 16107044942) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 106114751783081) (lf 12617996333166656798742) (lf 3227941)) (node (lf 101715094462601) (lf 466969) (lf 106994141352965631956762658) (lf 3211601)) (node (lf 106113677893785) (lf 696397) (lf 110016824881924623227781164) (lf 3441023))) (node (node (node (lf 900812294115631238) (lf 11677581358) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 53331750412361) (lf 16980541660)) (node (node (lf 1543675923) (lf 16241279072) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 53332287234073) (lf 3457327)) (node (lf 3959644171) (lf 1414162721943142426) (lf 57731273482279) (lf 3440993)) (node (lf 1384611) (lf 56630151012359) (lf 13577380161132188991536) (lf 126453501706256))) (node (node (node (lf 13624369291) (lf 15369453626) (lf 13624369291) (lf 13624369291)) (lf 26941189316623) (lf 63227623530515) (lf 3195139)) (node (node (lf 14161436819) (lf 131957099724906) (lf 14161436819) (lf 14161436819)) (lf 1482805) (lf 68725987057749) (lf 3506491)) (node (lf 121506840682651) (lf 35738221977629) (lf 132506789404841) (lf 3506539)) (node (lf 88859811084653856798556166) (lf 7047028745) (lf 1666395641519685682) (lf 126454038577176)))) (node (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (lf 11879653513) (lf 5436448843) (lf 139104664576181)) (node (node (lf 43433863536651) (lf 1876035) (lf 43433863536651) (lf 43433863536651)) (lf 62126769446959) (lf 14832804051) (lf 3490073)) (node (lf 712727) (lf 170428060811286) (lf 778319) (lf 3162439)) (node (lf 6509830173) (lf 106115288670369) (lf 129207784521898) (lf 3424633))) (node (node (node (lf 13355901063) (lf 15436374118) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 44535523139655) (lf 2072701)) (node (node (lf 79724190736521) (lf 14362124374) (lf 79724190736521) (lf 79724190736521)) (lf 132504104607919) (lf 972895731106496662) (lf 3162407)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 1089999767986790562) (lf 3293523)) (node (lf 105563922071704) (lf 1876169) (lf 139104127639757) (lf 83572547584016))) (node (node (node (lf 1812062219) (lf 15369355310) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 62127843434513) (lf 1056893)) (node (node (lf 5570224147) (lf 15704342629) (lf 5570224147) (lf 5570224147)) (lf 3959840787) (lf 119311374647496) (lf 3211569)) (node (lf 102814874558603) (lf 12550750362) (lf 1612345298024710182) (lf 3162467)) (node (lf 1482921) (lf 127007083520135) (lf 132507057660081) (lf 138548129792016))) (node (node (node (lf 86321394720907) (lf 133053390143546) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899384334) (lf 14430150867) (lf 3326211)) (node (node (lf 10182981059645553156114) (lf 138554572243056) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4094107701) (lf 68725987057693) (lf 3309885)) (node (lf 8117288054694580748428) (lf 68723839311901) (lf 1925227) (lf 3309933)) (node (lf 1035920284480454790) (lf 13490512009) (lf 16443662515) (lf 138548666662936)))) (node (node (node (node (lf 4764852231) (lf 12483584058) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 7315529805) (lf 1103514964915290292)) (node (node (lf 5301985295) (lf 16241279043) (lf 5301985295) (lf 5301985295)) (lf 35737416572945) (lf 16443482325) (lf 3359007)) (node (lf 83573018345606) (lf 4362543157) (lf 106390194929471084095537232) (lf 3244363)) (node (lf 4362346513) (lf 12953452704) (lf 62129722712109) (lf 3187075))) (node (node (node (lf 9740205152083657170950) (lf 16107462768) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167055019) (lf 12322848423588720623686) (lf 68726792364093)) (node (node (lf 97316510998665) (lf 131955757547606) (lf 97316510998665) (lf 97316510998665)) (lf 132503030833297) (lf 53332287348809) (lf 3162411)) (node (lf 7969822190145161560200) (lf 1531963) (lf 893029) (lf 3424599)) (node (lf 352291) (lf 125358554317000) (lf 8855504637150434525356) (lf 102264245534736))) (node (node (node (lf 5033385995) (lf 133052584837166) (lf 5033385995) (lf 5033385995)) (lf 11611234445) (lf 53331750363153) (lf 1056881)) (node (node (lf 10134659219) (lf 16241279077) (lf 10134659219) (lf 10134659219)) (lf 92487031319405306755432466) (lf 14161633435) (lf 3359031)) (node (lf 12550627467) (lf 35738222026797) (lf 1908841) (lf 3457383)) (node (lf 1876149) (lf 5436416071) (lf 132506722107568) (lf 95667712540696))) (node (node (node (lf 112710479126669) (lf 117660629778496) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688294) (lf 16309182611) (lf 3514795)) (node (lf 117108525703317) (lf 12416622771) (lf 14832803997) (lf 3408193)) (node (lf 2214813719) (lf 95509714816837451367415836) (lf 58830516477995) (lf 3457393)) (node (lf 3825541159) (lf 15638143177) (lf 16309182643) (lf 102265050841116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ee3e4829910a5 0x23f6229850f087d 0x23fe0de81c30aa5 0x9d2480c3f9077d) (w 0x1eac34f4903811a 0x24163cc86cc8d3f 0x1fba483c5611191 0x242e2b0890989a2)) (q (w 0x1fca486c7ab0df9 0x1c1a487c8cd09a2 0x24461ca87078d02 0x1c12484c9091191) (w 0x244e35383950cfe 0x1c0448ac7990f2d 0x24661ca8631122f 0x1aa431986810f39))) (q (q (w 0x247626a83be9237 0x1d3a364c7ab0d91 0x14943a7c7970f32 0x144429247978c66) (w 0x18ba490c1a3123f 0x1a7c3a649238ac2 0x1952493c18b124b 0x1e52341c6830f52)) (q (w 0x1eac3a649298f56 0x24b63d587a89257 0x1494497c6550e9a 0x1bae3d586ea9263) (w 0x24ce47484610f9d 0x155c49ac67d0ebd 0x24b64968794926f 0x1e5431849398caa)))) (q (q (q (w 0x24a649486de9277 0x1df249ec4251201 0x1aa249fc7a90f56 0x1e4c3ba49418d02) (w 0x16b61d885ad0e1e 0xa1a347c7530d1d 0x7ac1394943847e 0x251e14b8394928b)) (q (w 0x1ed24a4c7b30ca9 0x1aa635486550d02 0x252e36787810d49 0x9d24a6c3611025) (w 0x67c3e4494f8452 0x18b42e949518346 0x1df41ca852512a7 0x3a4aac6fd0e9a))) (q (q (w 0x1b6a4abc1c905ca 0xca418a46db8f3e 0x18441b3864292b3 0xfc41ed495b8cae) (w 0x257e4a5818892bb 0x25860ce81070315 0x1bf24b1c2610c99 0xd8c1c883490dd6)) (q (w 0x17624b2c65b0346 0x1e4c38749678b62 0x13e627c83b10e8e 0x7824b4c5b10b1d) (w 0x20ac007496b866e 0x25be3a9875092db 0x1e0439449718e0a 0x25d61a3831a92e7))))) (q (q (q (q (w 0x1caa4bbc2c30741 0x25e6368872b8ea6 0x148a4bdc67b0dc5 0x1e9c37f497d924a) (w 0x1e9c376497f8f4a 0x3a4c0c6a10ddb 0x208c0074983908e 0x2616417800e9047)) (q (w 0x1c5240fc81f001d 0x261e35a83b10cf2 0xe7a3d7c7af0ca9 0x25aa4c4c65104ca) (w 0x134c48e496b8672 0x262e4b88392923b 0x9dc4c6c67d0d9d 0x144c45a498f8e06))) (q (q (w 0x145445149918a1e 0x20cc00749919322 0x264e3d586de9067 0x18ca4cac9290631) (w 0x264c37e4997922e 0x266e33f86e69333 0x192a4cec6a70632 0x1cfa4cfc5470a92)) (q (w 0x2686351873f8f32 0x1eac39d49a3895e 0x1a8a4d2c7950e77 0x1a043c149a792f6) (w 0x39c09047838ba6 0x26ae3c087b09353 0x9dc367c6550d9e 0x26be34086d2935b)))) (q (q (q (w 0x21fa4d8c2a9073d 0x14041df49b38652 0x26de39d874c936b 0x1a9a4dcc7a70f49) (w 0xca444049bb8cfe 0x19fc3a88522937b 0x26fe15481e08ea3 0x1a9c13b867f0da1)) (q (w 0x22e441581e08cff 0x20ae38583b08d4f 0x27060e381c906a5 0x270e2a385490c99) (w 0x7824e0c9c112d6 0x2704423c8e5108e 0x1ad24e2c3370672 0x26fa33cc1cd0cf2))) (q (q (w 0x9741a946b5855e 0xadc1cd49bf8736 0x27264c78392938f 0x1d34392c7ab0e49) (w 0x27364b986a49397 0x273e33186611101 0x231c42986b5073d 0x241437146b5905e)) (q (w 0x241615e839e905f 0x213a4e8c9a30315 0x24343d449d38a2e 0xddc486c6550726) (w 0x275e2b0855493ab 0x3a489c9130315 0x5cc08049d99036 0x3a0b9c0e10942)))))) (q (q (q (q (q (w 0x14ac4654827904e 0x2776281817693b7 0x62a4efc6611191 0x177a4f0c2771296) (w 0xfec2ba495d92ba 0x203a4f1c5dd0bb6 0x1eca4f2c871028e 0x1aa40c547b38ea6)) (q (w 0x197c33088cc93cf 0xedc1de84d693d3 0xfe41ff85de93d7 0x19f633e877e93db) (w 0xcf23bfc4c110a1 0xe524f7c1d503b6 0x145c45249f1852a 0x1e263cc878893e7))) (q (q (w 0x30a4fac15b0369 0x1e12031c06300d2 0x16642ed47858f56 0x176c21785c08f57) (w 0x27de0ec821b0bbe 0x27ca4fcc477096d 0x25fc1c849f38a22 0x1e1c3d386e093f7)) (q (w 0x149e3a7852693fb 0x18d24ffc21b0805 0x151c2e04a018f2a 0x189431188ea8b83) (w 0x22ec31088c09407 0xbfc1aa4a059406 0x282610a86a6940f 0x282e13c882f0629)))) (q (q (q (w 0x19aa506c82f04f1 0x43558a0f8f3e 0x88c1158a11839a 0x28562af86309427) (w 0x18ca50bc6090c65 0x1e9c3c34a1989a2 0x287611482789437 0x222250fc401009d)) (q (w 0x19ac0004a218652 0x9741cd466b8cda 0xcbc18c466d848e 0x289630385ee9447) (w 0x289e18c89290c69 0x1b2a514c25d0491 0x28a41424a2b8f4e 0x71c1434a29850e))) (q (q (w 0x212a514ca29038a 0x1c42754a2d8652 0x1a0634086f0945f 0x149c378c32f1431) (w 0x7ac2ab452789a2 0x72c2a185349433 0x28ce27b86409463 0x28d6036806f0b2d)) (q (w 0x176c2ee83fb08d1 0x28e61948394946f 0xa0a51dc5b10b21 0xb644354a3d847e) (w 0x2906302864e947f 0x290e2b084610ba5 0x26d2522c2d90be1 0x291e27089b589fa))))) (q (q (q (q (w 0x29260ed861f12c5 0x292e48e811b096d 0x734399879f0d55 0x1e1e5158786949b) (w 0x2902524ca49048d 0x5742724a4f89da 0x1db63c0876c94a3 0x1daa529c2d90695)) (q (w 0x18143264a558f4e 0x296624c848094af 0x194252dc5d70b7d 0x1a041a44a5d8b32) (w 0x29862b685d894bf 0x1daa531c1e30ab9 0x1b8c18a476b9456 0x1b8e166867b8cf6))) (q (q (w 0x1942515c5990bb1 0x1e7c3994a65893e 0x1c72533c70b0e67 0x181c459471d8f3e) (w 0x29ae14485d094d3 0x191a536c5df1115 0x11ec2754a6f8b36 0x29ce2cd85d094e3)) (q (w 0x18c23aec7990eb9 0x12741df4995932a 0x177410c857494eb 0x10a420a4a778bb2) (w 0x29ee037841494f3 0x2222417c82f04e5 0x131c3194a7d8b2e 0x221c295888894ff)))) (q (q (q (w 0x2a0e3b685849503 0x1b4a542c98d04e9 0x1f7400746d38f06 0x1f7614483a08f07) (w 0xec40008a0f0e15 0xb3c16b8a108e17 0x1e603c8174941f 0xcf20e7c1cf001d)) (q (w 0x2a1e1cf839d042a 0x732544c3fb077d 0x20bc18d4987930e 0x14ce2a18532905f) (w 0x12e0ec804b077d 0x14924c5c98b0a41 0x109c2724a8b88c2 0x24b4319442789d6))) (q (q (w 0x2a36303892d8caa 0x14d2547c92f0a41 0xd3229ac6230c4a 0x29ec2704a919302) (w 0x269c0c54a7b89ca 0xddc1c84a93862e 0x17e430f4a958cba 0x265c1c84a978606)) (q (w 0xd1c2f849978cc6 0xb0c2ed4a998b0e 0x2a762cd85809537 0x26de25789b70a49) (w 0x177a54fc1af0739 0xe1c3194aa18abe 0xc0c1a94aa38a42 0x2a9e4928524954b))))))) (q (q (q (q (q (q (w 0x1f62554c147030d 0x1912555c7b70326 0x2a8e26086071546 0x165a2dbc5b70b1d) (w 0x266c3a14aad8826 0x2abe4d383169337 0x2ac625689a10315 0x1732553caa7030d)) (q (w 0x268c0c34ab388a6 0x1dc03949a3822e 0x2ade2278524956b 0x1d0a55cc2c10741) (w 0x1ece25786550f66 0x2a3a55dc7ad0ca9 0x1e9c3d64abd89ee 0x19043d2c6550f4a))) (q (q (w 0x1c5638a83b08f4f 0x165a3d6c7a30c85 0x26ac3af4abf8a52 0x21742b085510caa) (w 0x1b7e49586de8ebf 0x147a4bfc97f0c8d 0x1d0a3d4c7a91256 0x45c3d947438ea6)) (q (w 0x24ae34087b48f67 0xe824d5c655069e 0x1c24374496b92d6 0x195418b87b50dd3) (w 0x2b06085832f0e13 0xc6a561c1ab151d 0x45c0c34ac58dd2 0x24fe49f8654958f)))) (q (q (q (w 0x25aa564c5610aa1 0x212c3de87df058e 0x63c0d181a1033a 0xec240dc8571036) (w 0x1c4c1d8470f8e1e 0x25ae12b85ac8e27 0x1952565c74f0c5d 0x272c29147a98f52)) (q (w 0x6224e5c08f0886 0x1ca639487810d4a 0x1ef2533ca670761 0x68c0d0884b058e) (w 0x2b3e0af84ea959b 0xc5a495c92b0ca9 0x1d7c42c4ad1822e 0x2b4e27e864a8ebf))) (q (q (w 0x214a495c92b0695 0x23c0c44ad58cc2 0x14ce0e5853295af 0x186a0fcc1c503f1) (w 0x152430f461b8a92 0x14de0e585368c3f 0x912175c1c905d5 0x71c1244245838e)) (q (w 0x91e0e382468493 0xbb20fbc1c503ed 0x152430e42ed8392 0xba60e482e88c3b) (w 0x16fa173c1c905cd 0x15142b945bf8a8e 0x170e2a385c28ae7 0x2a5a2bac5450ae9))))) (q (q (q (q (w 0x72c29a4a978a92 0x8c60df82308a6b 0x15aa491c65f1245 0x1504309456b8a7a) (w 0x248633489208c27 0x102a206c3a70819 0x6fc119440b874e 0xb7e0e082de8467)) (q (w 0x16aa2d7c53f0b5d 0xea423a45ab8a7e 0x11ce1d4847288eb 0x7ba117c1bf045d) (w 0xe941e941ef837a 0xf461d283d087a7 0x14b2297c1c30a5d 0x70c298452d8386))) (q (q (w 0x258628889608a63 0x296a378c6610de1 0x71c3364a5b8a8e 0x2a2e3328a8a8cdb) (w 0x284a293c6610a4d 0x14344db4a13837e 0x262e334898a8a1b 0x27524dbc511154d)) (q (w 0x71c52449d58cba 0x255633189549493 0x233ac6750001 0x19bc00046778cee) (w 0x19c633880008cdf 0x732000c6730001 0x1ab40e646738d56 0x1ab635781cc8d57)))) (q (q (q (w 0x732357c6b10399 0x1c341d841cd8d66 0xec638883b08d63 0x1952359c7b50ca9) (w 0x1e6434a46558f62 0x1a363c0868c8d2b 0x1a7234bc7530d2d 0x1e7c3ab469d8ea6)) (q (w 0x1c463cf87168e1b 0x1afa35bc79f0d6d 0x1e8433746bf8f3e 0x1aae3d086aa8cdf) (w 0x19c2358c7a10d61 0x1e4c35646718f26 0x1c3e3c9870e8d5b 0x2361c77b0d85))) (q (q (w 0x1dec35740018ef6 0xec63bd83b08d5f 0x1cda38bc74b0e41 0x1d2c33a47218e96) (w 0x1c4e3a587128ceb 0x1a6a343c6fb0d0d 0x1bec35e469b8df6 0x1b1e37d86c68d7b)) (q (w 0x19da37cc6fb0df1 0x71400746778df6 0x74e0e9800e838b 0x3a0e5c1cb001d) (w 0x72400741c7838e 0x7460e8800e8393 0x3a37dc837001d 0x20fc00747379086)))))) (q (q (q (q (q (w 0x1d4e3fd800e8e97 0x3a3abc83b001d 0x1c0f0400f8f76 0x2e00581e0800f) (w 0x14ba006c00d03c1 0xeac29641e18756 0x14be1d585308a5b 0x14b20f0c53b03c1)) (q (w 0x14ec297452d8a76 0x14c62a185368a5f 0x296a29bc499152d 0x1454563477b885e) (w 0x1e4e28a87b28f03 0x1e6626284bd0e25 0x1e7e00580070391 0x261a3d0c3610721))) (q (q (w 0x15944c347b187ca 0x1b412347b38ac6 0x1eee07683548f6b 0x17423fdc6830df9) (w 0x19d436e4837927e 0x18cc4d284ac9077 0x2a743b68654907f 0x19da421c85b10ba)) (q (w 0x26960c58115021e 0x1c2a52dc3750cf1 0x174254bc3cd0786 0x1fec1ca4a9d8cfa) (w 0x2b1e33b8738954f 0x2c006800713b1 0xce419b82bd15b3 0x2b6e42b839d073e)))) (q (q (q (w 0x23c22b87290885 0x2b7618e839a8e53 0x139241bc59b106d 0x2b860a08adf88d6) (w 0x2b8e4a489bb030d 0x20fa572c7070721 0xc741ce483f8216 0x2ba63fd839095cf)) (q (w 0x3060bd80c1073d 0x193a535c59914d5 0x9842e14aeb8932 0x15a4129898695db) (w 0x1744321895b0ace 0x2bbe3be87a30b9a 0x20fa578c0310389 0x664558483f865e))) (q (q (w 0x1da2558c4c70212 0x1c4c3bb4af38cee 0x2bde12d8af58b56 0x2be635587650ad5) (w 0x292e525811d13b1 0x2bee2d485a7130d 0x139a57ec93f0b99 0x2c062028aff8282)) (q (w 0x504581c2cd06a9 0x2c1e144839e960b 0x1ea256cc85715b1 0x82c2b547a988a6) (w 0x24b4585c62f1613 0x245429585e5161b 0x14241df4b0f8f5e 0xe7c42545078a0e))))) (q (q (q (q (w 0x148c2e981a30512 0x1de2284c4530ac2 0x80c31847798cf2 0x1902588c5690ba6) (w 0x7f40e64b138b36 0x2c5e56d884a962b 0x96c2d54b198346 0x16aa58dc6410c8a)) (q (w 0x157c51545ab8eea 0x2c76163839e9457 0x6ac0d4884b0f7a 0xcdc56c4b1f831e) (w 0xfc42ec4b218672 0xfec2ed43f587ea 0xb1c2ef4b238bba 0x2c9e0d1884a964b))) (q (q (w 0xf34257801b088d 0x18d417c86129653 0x161442d4b2b8c5e 0x111a596c5990b62) (w 0x1c5433b8409012a 0x206c292844f0896 0x16ec2d8885b022a 0x2cbe40c884d10aa)) (q (w 0x158c2aa83110c69 0x1d7442688550762 0x4243ef4b31922a 0xdd44258b33953e) (w 0x158c17b8713039a 0x18bc321831d0416 0x1cd423a8607151a 0x13dc27987fd1662)))) (q (q (q (w 0x21542cc8b2f10c2 0x26e448a8819109a 0x25244b7872b1576 0x12ac25780d7090a) (w 0x2cd61e587af0e7e 0x2cde20e8419087d 0x1ef402d808b0ced 0x11242338445087e)) (q (w 0x22e40c884d0bb2 0x152c42b844914ed 0x16c00d867694ef 0x29da59cc445087e) (w 0x12ac06b8b390116 0x21441e5877f095e 0x158c38a884d1032 0x2184303862f0abe))) (q (q (w 0x2cc439a84750ca2 0x121406b8b35166e 0x245439584ab095e 0xf2c3d789490e7e) (w 0x2144276884d10aa 0x188442f408b8efe 0x732598c85914ef 0xe5417783730666)) (q (w 0xb144258ad90726 0x206442a8289058e 0x157c520862e95b3 0x1d1c27d8ad90bbe) (w 0x213442a870f0e26 0x2b6631b87bd09da 0x285c2f7830f0959 0x2b6459ac609090a)))))))) (q (q (q (q (q (q (q (w 0x1acc38385bb1662 0x1ebc48a87890e7e 0x35c23a4ad98892 0x2a3259dc4ab095e) (w 0x1d9459886071616 0x2b6443084ef0d62 0x113c22584550a36 0x1dfc428884d10aa)) (q (w 0x1ebc48a808b0b8a 0x63c0d38b1695b3 0x2ce2585cb1f0fbe 0xf0c25584af08e2) (w 0x13ec3a387490e1e 0x21545988b35162f 0x1e2439f8819109a 0x18dc39587af122a))) (q (q (w 0x25244b785251616 0x11c45798b0e963f 0x2bcc0c184ac95e7 0x2cb42c080591662) (w 0xeb420c84431652 0x21342d8885b163e 0x1ebc39f85c51032 0x16643958abb14aa)) (q (w 0x2bce4a4896f0a4a 0x35c23a8b390e71 0xe8a587c4ab095e 0xc741c3884b159a) (w 0x2cc43038a8d0c86 0x14940c78af310c2 0x22c3bf885115b2 0x25244b78abb1372)))) (q (q (q (w 0x24545864acd8b32 0x2b6635887650f5e 0x149425781830889 0x181c56c844f0786) (w 0x2cc4328886109e6 0x2144276884d10aa 0x1cfc04585c50efe 0x25244b7872b0f5e)) (q (w 0x1944430408b959a 0x13b4566808b09de 0x2b365338b3a8117 0x2bce3178b090c65) (w 0x16a42e882530c85 0x14b42f682f1039a 0x18bc2b387130eb2 0x1e243038a8d1622))) (q (q (w 0x2aec4dc87af122a 0x18ba584c6550cfa 0x29da586c5cd0c72 0x213442a85771612) (w 0xdf258fc8591032 0x2bbc1c582f704a6 0x2bbe3038a8d0c86 0x9340e6895b045d)) (q (w 0x78442185830812 0x216c2cd85d115de 0x20644268855163e 0x2aec4dc8a550d06) (w 0x1d6442e86550cfa 0x1c4c36086f30ac2 0x2c342b485670e1e 0x215427b84f309de))))) (q (q (q (q (w 0x19f43d78915109a 0x25244b785250caa 0x212a421c85d08a6 0x2c360c781a7073a) (w 0xa241c583a31095 0x2c7e21183a38ba2 0x215418e8b0d162e 0x63c2298819109a)) (q (w 0x1f7c1258b209653 0x69458681cd1096 0x215458b8713034e 0xc5a0d2c819109a) (w 0x60c25685e98bd2 0x69258bc4190886 0x182c2b48b170ace 0x1ba4594892d0c6a))) (q (q (w 0x1ebc48a873f0d66 0x149432a867d0e56 0x29dc229894912de 0x1dfc045884310ba) (w 0x1d1c27d41a590a2 0x2c3458f87478e1e 0x6960d288589087 0x1d7c25585e5161d)) (q (w 0x6942a583cb1246 0x1dfc4288819109a 0x1ebc48a873f08a6 0x22c42e89490e56) (w 0x2ccc490884a834b 0x1ff4256892d063a 0x6942788485091e 0x1ebc4a4873f12de)))) (q (q (q (w 0x1dfc045885d08a6 0x374239408b90a2 0x163a0d2c5ed0bd6 0x22a2d9c5b3081e) (w 0x95c1c9475f8c4a 0xcc40e683750c86 0x2c3e16383a094ef 0x29dc4258b178362)) (q (w 0x215422a851b0f7a 0xc7427b87fd1032 0x10fc02d840c94ef 0x15342958b1f888a) (w 0x1c7c3998a77034a 0x158c38787131056 0x2a34303862f0aca 0x1acc383884d10aa))) (q (q (w 0x26e43d789150f12 0x13cc4a4872b1576 0x10ac0624a7789de 0x2b6453b885c8857) (w 0x213442a844f08a6 0x2b6630384ef09e6 0x12943af8a7710b1 0x1d7e045862310be)) (q (w 0x166c3798aef0ba1 0x248c2b38b090e1e 0x2b64292875f10ba 0x188c42f86070c5e) (w 0x215427b84f309de 0x22c2528819109a 0x26e43d789150d06 0x19f44a4896f1576)))))) (q (q (q (q (q (w 0x10e40c446f38caa 0x1d1c0a08b0b0a4a 0x1824202840709ce 0x216429585eb0b02) (w 0x11dc1df83dd0c4a 0x16e442d8a7b08d6 0x215c32885990b62 0x22c276884d10aa)) (q (w 0x1ebc3c486b31282 0x25244b78abb14aa 0x210a3afc6f310c2 0x24b4317831d0ace) (w 0x1ebc48a884d10aa 0x14940c786550cfa 0x13b4520894912de 0xe8a421c45310c2))) (q (q (w 0x285c328831d0b32 0x114c292818f1086 0x2454276875f10ba 0x19f44a4896f0f5e) (w 0xe8e37988610caa 0xe8c379c62310bd 0x189442c43a38116 0x28b40d78ada8ebf)) (q (w 0x14ac58f854d0c62 0x1c3c38f85190ebe 0x1334264884d10aa 0x181c27984d10fbe) (w 0x732421c4f70ffa 0x173431885a90646 0x2174588875f0ac2 0x1cac33e81a51086)))) (q (q (q (w 0x252432a8789122a 0x1c4c41587330f5e 0x213442a84f30c0e 0x132426684a51032) (w 0x1d7c04548438a32 0x174c211896a8ebf 0x19424b5c5610b9a 0x25ac42e8a178b62)) (q (w 0x13b442688550aee 0x29040d24a2d90c2 0x213442a882b0e66 0x10642c04a778a56) (w 0x129453b4ad98846 0x2b6442d87af0f12 0x1d7c516885b0a56 0x2aec32a8a550cfa))) (q (q (w 0x22c276884310c2 0xe8c28c84c9099a 0x22e045862310be 0xc741d1cb0f1095) (w 0x206a3afca8d1546 0x1d7c43086510b76 0x63c28f84550f7a 0x2a3c48a89b912de)) (q (w 0x21443d78abb1292 0x206e04587a910ba 0x210e28281970ff9 0x11543de875f10c2) (w 0x26e44b7818f0a3e 0x2aec4a48a8f122a 0x2174428881b0f5e 0x2cc43afc08b0f52))))) (q (q (q (q (w 0xc741c383a29037 0x2aec4dc892d0c8a 0x183c56643a3831e 0x215440d83cb0746) (w 0x1ea442e8851109a 0x1ebc39f8a8f0ebe 0x11543de844b089e 0x22c4a4896f0a3e)) (q (w 0x1ff45998b269037 0x2cbc325484b961a 0xc744968605090e 0x12ac25780d71096) (w 0x1cfc5478b310796 0x25244b7872b0f5e 0x212e3d4885d10c2 0x1ff62828b0b0ff9))) (q (q (w 0x2a3c40d88611096 0x21443d4885d0ebe 0x181c379475f8116 0x29ea1d1ca8f0746) (w 0x11ac42186510b72 0x259c42d852b0bd6 0x24543c4862f0abe 0x206e31288590f5e)) (q (w 0x193a421c5bb0c99 0x1bcc40d86050ffa 0x11543de83a310c2 0x2a3c4b7851f0892) (w 0x22c3d4885d1292 0x1ddc58d43a38ebe 0x63c58c46f38e26 0x15dc379844b0a46)))) (q (q (q (w 0x1324266884d10aa 0x181c2e284d10fbe 0x168453381a48de7 0x1904379885b0a56) (w 0x25243c489b912de 0x189442c87af1576 0x213442a885f0c0e 0x188c26484c1099a)) (q (w 0x16861d1877f0116 0x26d41fa8a4b096d 0x19421fac8570ca2 0x103c20983f509b2) (w 0x16c43128a310b1e 0x101c2d2858087eb 0x16411744d98ce6 0x110c2c085870b4a))) (q (q (w 0x1b0c1d8844b080e 0x17b40d282d90e6a 0x20aa203c84d10aa 0x14433544d989b2) (w 0x47438489d905b6 0x206442681030236 0x166426d86508b4b 0x1024524858106b6)) (q (w 0xb64335884900a2 0x11dc2f882cd05b6 0x13642d284b708d6 0x154c1e083cf03ce) (w 0x18a4315860b0aa2 0x189442c852b080e 0x1d743c48a550e56 0x216c3d78abb1292))))))) (q (q (q (q (q (q (w 0x215442b885f07ea 0x133425c8819109a 0x1f7c3bf84c90982 0x168443083a309a2) (w 0xf3e1d1877f0c46 0x21621fac6250efd 0x19f41d183f50a12 0x25bc291818f0caa)) (q (w 0x2174229808b1292 0x181c589408b879e 0xf3e181861e8747 0xd521fac4dd06a9) (w 0xd52203c64f0bf2 0x25f40c344d982b6 0x168637e83948a13 0x12022d2c15706ad))) (q (q (w 0x24322fcc4e701da 0x3bc3dd46c386c6 0xccc150838e8de7 0x1914308860f15f6) (w 0x8ec1ab475f8c8e 0x1eee2d385cc8eff 0x101427347bd889a 0x1ff620a84e68fbf)) (q (w 0x29ec240800901da 0x4fc06f81009033 0x290449640df827a 0x22e04588529037) (w 0x212628184ff077d 0x163c2cb843315d9 0x1ab436082309097 0x215616e85ee8d83)))) (q (q (q (w 0x147a3a8c7511291 0x240242bc4ef0976 0x138242cc49d085a 0xd8c1c845f98bf2) (w 0x21760aa84e490b7 0x16da430c3630725 0x3ac175440f881e 0x8ba2dbc35306ae)) (q (w 0x17aa35fc6730d7e 0x177a480c7af0f12 0x27ec32249d98892 0x28b6310853293f7) (w 0xefa524c107030d 0xeb41e9442d885a 0xa9435586d69497 0x1aae0748354854b))) (q (q (w 0x3c236bc5370ca5 0x181c32240fb81f6 0x1d3e3a7852094cf 0x19e253bc6b10e31) (w 0x154a551c29d0542 0x62a566c56503ce 0x6c41ce4adb822e 0xe7c15d89c495db)) (q (w 0xc7418a4aef873a 0x19cc06c866a9613 0x2a6e2b78a9a9617 0x161a586c7130f21) (w 0x11fc42e4b13845a 0x2c663ca862e90bb 0x1e32565cacb0a49 0x16e4328478d8e86))))) (q (q (q (q (w 0x21e043866a9637 0xe5258fc3b90b7d 0x1bf429286350b96 0x1ebc341896f122a) (w 0x1ba45844b219292 0x2c9e2b085d29613 0x213a4cbc607132d 0x41c549408b8116)) (q (w 0x2ca630b864e909f 0x1dba596c6170c99 0x1a041a6476f8e56 0xefc21985d8965f) (w 0x2cce07784809663 0x1932045cad50115 0xa241cd4ad584ca 0x18443078afa966b))) (q (q (w 0x2cf64de86309677 0xa0a59fc23f06b5 0x15a457d4b41843e 0x25fc4304b438ace) (w 0x2d162688a8e92ff 0x2d1e0a6814f0ced 0x2d2619883710721 0xdc41c882f90c89)) (q (w 0xa2c14886729697 0x2d3e20f85ae969b 0x2d4614582910399 0xd5a5a9c6070bd5) (w 0x5540e94b5582b6 0x2d5e051828483a7 0x13825acc23f06ad 0x27425adc4e701da)))) (q (q (q (w 0x63c1cf49d18212 0x14cc301862696bb 0x2d86171835296bf 0xe82586cb0d1655) (w 0xe72595c2c10672 0xaec1cf4b63866e 0x2d9e172835496cb 0x7da5b4c6691291)) (q (w 0x7cc13f4b6b8426 0xd5c075835296db 0x17d424c861e96df 0x2dce4da84e496e3) (w 0xbaa5bac2d90bd9 0x16642e84b778606 0x75415689e296f3 0x2df64d7827496f7))) (q (q (w 0x722369c6d304ed 0x125c2164b7f81d2 0x190a216c4eb09ce 0x93c5084b818b46) (w 0x71c0e282869707 0x6ee15b81ba970b 0xd845c3c505100d 0xe9453b83d09713)) (q (w 0x2e2e50d85ee94ef 0xc525c6c9af04e5 0x14ec5084b8f85b2 0xaf41cd4b918756) (w 0x2e560f5852c9727 0x17c25cbc46111e9 0x14142734b999436 0x2e7624b84809737)))))) (q (q (q (q (q (w 0x2a825cfc1eb1191 0xd9c1a44aa18892 0x14ac2f64ba1859e 0x164421485969747) (w 0x27c04687c4974b 0x274e4e9808a974f 0x279a5d4c3cb0889 0x45c2564bab813e)) (q (w 0x22040d087c0975b 0x219c0a38804975f 0x21d40a388129763 0x2ed627b85209767) (w 0x2eba5dbc5b50b21 0x45c549495192a2 0x2ee62298442975f 0x1aca559c6651565))) (q (q (w 0x2eee1b18a5f94be 0x1b125dec09f10f9 0x22325dfc22f0cea 0x1cda5e0c7d5056a) (w 0x2f0e470800b000e 0x16645e2c4ed0ca1 0xabc1548006978f 0x2c003881e9793)) (q (w 0x71413f481f90de 0x7160058007038e 0xa0c13f806715e1 0x207e006881e95e3) (w 0x7125e5cb6f15e1 0x2f2c1ab41c5801a 0x187a5e7c235179b 0x2f46328864d093e)))) (q (q (q (w 0x1c005800d1045 0x10bc2e04bd3910a 0x18ca217c5db0bbe 0xf2c43f474f8e9e) (w 0x18843118bd5910e 0x854108827e97af 0x2996532861e97b3 0x2dea5edc045026d)) (q (w 0xbfc1a94bdd8b76 0x1876532861c97bf 0x299622a8461115d 0x176a5f0c4d10fb1) (w 0x1d6c0f04be38b62 0x13ac213841497cb 0x281c175835497cf 0x2fae53488b097d3))) (q (q (w 0x20a5f6c06906ad 0x10c606180c90862 0x8fc5f7c4330b7d 0x2f7c5f8c64f0c9a) (w 0x8fc2cb4bf3860e 0x2d7e3108b5e97eb 0x57427580ef06a9 0x180c11f8a2c97ef)) (q (w 0x3b65b380ed16de 0x28b63268bef0c9d 0x2fcc1ce4b67860e 0x2fce26d860297df) (w 0xa125fcc1f116ad 0x19425fdc02f006a 0x8dc5db4bfd936a 0xbdc20e87b097ff))))) (q (q (q (q (w 0x19042e682530406 0x1ec632c85cf0c86 0x104c600c15909cd 0xed41dc84689807) (w 0x301e2298522980b 0x2f6414280690491 0x302610a821103aa 0x4da605c5610b9d)) (q (w 0x6401f4c0d8092 0x2d4292844507da 0x14140da43ed88aa 0x303e3da8a068a4b) (w 0x2b0e4f986691585 0xefa608c5b10c99 0xa244884c1388ce 0x19642cd8afc9223))) (q (q (w 0x3056114858295fb 0x19ca41fc4c7107d 0x19844684c178db6 0xc9c5534c198cae) (w 0x195260dc1ab0cd2 0x1fa249bc52b126e 0x1f9a60ec4c1098e 0x307660e88b509a2)) (q (w 0x307e3f284c31145 0x9fa610c2a90735 0xb3c3844c2380d2 0x308c1424c258646) (w 0x86410982849847 0x29260c88a48984f 0x1952614c4ed09c9 0x9d2615c66512e6)))) (q (q (q (w 0x1954206898d00c2 0xe9c42b882b0e3a 0x174429e85a7125e 0xf0c49f86650ba6) (w 0x143c6158443088a 0x248a38ec4530cca 0x29742e848579272 0x21240be492f89da)) (q (w 0x30ae07e813e9273 0x14d2616c619077d 0x9943bd45358a86 0x30be0d78b628ef7) (w 0x2b4a595c1b31655 0x19744304ad38c2a 0x29ce32c8a7290c3 0x299a3cfc00d0f3d))) (q (q (w 0x19645374a678cae 0x2eb628a8bac94df 0x2b5a5eec1dd17b9 0x195c5a44ad78a2e) (w 0x2b6e28a8ada9693 0x2e425b4c51116d1 0x19946034b918386 0x2efe0df8bbe980f)) (q (w 0x215a5f7c1db17dd 0x195c54648578cbe 0x1ea633287a8951b 0x2c42394c5170e51) (w 0x14545584b118cbe 0x27ee32e89fa9563 0x2d0a57dc53f15f5 0x19745a54b438a7a))))))))) (q (q (q (q (q (q (q (q (w 0x2cee29f8b3a9697 0x27423d9c53d0f65 0x198456549d18a2a 0x269628a89a49597) (w 0x1ef21f6c50f07d9 0x143c5dc47bd8cb2 0x301e2878c069773 0xe8a076c2e501d9)) (q (w 0x7745bd43a38cbe 0x3060d880c096f7 0x1b0a3d4c50f0f51 0x19745dd46c38cba) (w 0x25ae32f896a9777 0xe6a618c3611219 0x17dc1e74c3393de 0x23440cb8816879f))) (q (q (w 0x207e437881e986b 0x154a437c37713f5 0x11543eb4c378a56 0x11544024c399166) (w 0x9841244c3b8f72 0x30fe2c58071187b 0x30f613f8c231879 0x15522e0c3b30b81)) (q (w 0x78c1424c418796 0x1d6c2974c43810a 0x15142a385da988b 0x15d62e08574988f) (w 0x23b22e0c31d0741 0x1c41224c498ac2 0x2292122c5910b1e 0x170a625c7c908ae)))) (q (q (q (w 0x23aa2e1c591174a 0x15844734c4d8ac2 0x2de633e8b78989f 0x314646086071185) (w 0x2f32629c4dd0b1d 0x14143274c55847e 0x31660b781b498af 0xd5262dc0e706a9)) (q (w 0x16ec3284c5d8f6a 0x16ec30e884298bf 0x238430388e498c3 0x260c3038bc291cb) (w 0x2394003800b001a 0x2c00681ca91cb 0xd4a4c1c543000e 0x115c4584c63843e))) (q (q (w 0x181c47a4c658faa 0x1abc37a4c6791ee 0x31ae11f8b5498d3 0x18c2636c2af0735) (w 0x50c33b4c6f8ac2 0x56c2734143828a 0x31ce2098ace98e3 0x164a63ac2b90505)) (q (w 0x1d40b64c77880a 0x31e6551871480eb 0x193a5b3c1db16cd 0x187a63dc53709b6) (w 0x2c7e5168bd1163e 0x17ba63ec4610f2d 0x9942c8478d8f1a 0x10142754c7f8b86))))) (q (q (q (q (w 0x15d62ba842e9903 0x299a614c46b1851 0x154a3d2c6570f4a 0x27cc3d24c838ac2) (w 0x2db61578b6c990b 0xcbc263810b144d 0x321e16c8316944f 0x2f665ef8bd91305)) (q (w 0x1fb4005800d0f05 0x1d5a3c1c7ed000e 0x2364006800b000e 0x3400381c68eaf) (w 0x2c00388269913 0x22aa645c8a9001a 0x1e1c1394c8d83d6 0xb1c23447878bda))) (q (q (w 0x15142a38c470bb2 0xefa1dbc3b70776 0x3bc5f343bb88ca 0x45c08387e6991f) (w 0x324e33087509923 0x233c3fa86611689 0x1c4c24b4593e6 0x24c264ac00b001a)) (q (w 0x9241414c978cc2 0x7dc64cc0030062 0x1f8408488689937 0x7ac08387ee993b) (w 0x6640ce87c8993f 0x328e005800e9943 0x1c9a64ac8c71929 0x1c37d4ca592f6)))) (q (q (q (w 0x235646a800b001a 0x110a5e1c00d1785 0x1612653c27512f2 0x1aca654c599080a) (w 0x27c4934b8d971a 0x246c5244927980e 0x32ae32c86549237 0x32b61e5809f088d)) (q (w 0x2922657c1170631 0xf2c4524cb1828e 0x32d604f88a49967 0xc6a65bc2970725) (w 0x32ee0698cb985ae 0xd241a5805d0461 0x7fc17c81cc997b 0x4740e34cbf8a82))) (q (q (w 0x2344894cc18236 0x153c5c74cc3852a 0x1acc3ca86e90c62 0x7ac4734cc58d06) (w 0x3052663c277129e 0xca45534cc98b36 0x332e15a839e954f 0x1a0a666c1f10509)) (q (w 0x114c4514ccf93e6 0x334e0d188b499a3 0x13bc3894cd590fe 0x296e1b88a5a99af) (w 0x228a3ddc4590f75 0x13bc38a4cd988aa 0x133455b4cdb89e6 0x335e2798cd6956f)))))) (q (q (q (q (q (w 0x31c266ec75903c1 0xb841aa4cdf89da 0x338e01081ee99c3 0x339619683230cf1) (w 0x9d4673c09f1145 0x33ae673827699d3 0x25b2676cc510c61 0x56c4034cef82a6)) (q (w 0x23046288b7499e3 0x33ae0f58cea99e7 0x33d62e8863f0a45 0x33de33986b703dd) (w 0x160a2d6c4230b59 0x29342394cf98eda 0x33ee6728714949b 0x19aa361c9f30d85))) (q (q (w 0x27cc5dd4cfd829e 0x16ae35685aa9777 0x32aa67fc147100d 0x1aca680c59b19f2) (w 0xab43534b2f965e 0x68c5744d038566 0x341645a8ae98a22 0x1eaa683c21f1775)) (q (w 0x26cc68247ab8abe 0x21fc1b18d058cba 0xc3c5714d0990d2 0xadc1cf4d0b9256) (w 0x22fc52187c69a1b 0x290e14482b7056a 0x6241a680851681 0x343e19c86a69683)))) (q (q (q (w 0xa12688c1af073d 0x310c4b04d13810a 0x34443f38c911446 0x290c5a08147100e) (w 0x1acc34086e91282 0x22ec45a86550cfa 0x21a468486570c42 0x345e0f1827e9a2b)) (q (w 0x73268ac9f31a29 0x18f45474d1999ae 0x34443f38c1d0de2 0x195433e88b51486) (w 0x281432b87af122a 0xdb440385e31a12 0x290e68a89f310d2 0x1a9a68ac08f1145))) (q (q (w 0x344461782af0552 0x1c5436382309a37 0x122c27983eb0b52 0x29cc2e985d10692) (w 0x19f434089310ea2 0x32ac3598461029e 0x224c4f988b51256 0x22fc3e38659116e)) (q (w 0x9a414482b7056a 0x347643488c105b2 0xc6c04281e304f9 0x87c3f38c9112c2) (w 0x1a0440383491a36 0x1acc0a389410dd2 0x27cc45a865b1256 0x21a468e88c105b2))))) (q (q (q (q (w 0x19f44b78cf49a3b 0x22d4655894908c2 0x22fc3e3865913e6 0x33d614482b7056a) (w 0x27cc45a865b0e11 0x324467a839b063a 0x34741b688071a36 0x290c43488c105b2)) (q (w 0x346c3f34a439a12 0x33d60cb819d100e 0x64c3f38c2f100d 0xaa43e386a70332) (w 0x22d268ec2af056a 0x290e6848a4319ea 0x31f645a8c1d18f9 0x22d423084f70ea1))) (q (q (w 0x19aa684c65913e6 0x87c1404d1f8226 0x6c1f2870a8503 0x10840298493019e) (w 0x61c29085230c8a 0x1e8c0b581690312 0x1bac34e89bb12de 0x51c27b834b0dde)) (q (w 0x33e32d851106da 0x315a0b4c2ff138d 0x26cc1c844218c2e 0x15bc5f1449390fe) (w 0x194459185069a43 0x108435345078b76 0x148a210c2ad0566 0x19f44b785d1178e)))) (q (q (q (w 0xe525e3c7030e0a 0x2f1e2308bc71366 0x230c1448421117e 0x348e43f86691486) (w 0x21fc33487fb0925 0x349656b88a28927 0x30f40f189590686 0x1acc2d889410dd2)) (q (w 0x290c46188690ca2 0x290c46184930a0a 0x1f1c691887f0cd2 0x124e4f988b5035a) (w 0x124c45f82a3178d 0x27cc45a87c70cd2 0x290c461887f035a 0x2f1e13181748927))) (q (q (w 0x230a691c4611169 0x1742210ca430842 0x1c0c3e3867d1a46 0x26cc35383950562) (w 0x194430b859904ca 0x21fc33382890c9e 0x230c21088bf0a0a 0x3e409044219486)) (q (w 0x13464c813d027e 0x1a9c61e8c0913da 0x185c2dc85b1077e 0x141c32786510c2a) (w 0x141445c8a431186 0x2812026ca431186 0x33442e645078bc6 0x1584318879b0cfa))))))) (q (q (q (q (q (q (w 0x181445a85990a0e 0x230c32788bf0ca2 0x22fc33389b31486 0x116463c479b90fe) (w 0x134282879a98f3 0x290c46184930842 0x22d43348c30809b 0x201c43f828913e6)) (q (w 0x26d2210c869009a 0xc45b544939646 0x1a7c3758b408f37 0xd844d983910dfa) (w 0x27cc4348807028e 0x13443f88b50cd2 0x1814378404d8842 0x1c0448a85050c9e))) (q (q (w 0x230c45a8669072a 0x2922210c289064e 0x1bf434f89919322 0x201c1b08147071a) (w 0xe3619382890842 0x27cc3028c1d1259 0x230c45a866918ae 0x21fc3f383271486)) (q (w 0x29261a187088843 0x345a210c04d0841 0x25ec1a68319043e 0xc9c35086a30dda) (w 0x201c1b081471322 0x1f9c648838d0842 0x21fc5218869009a 0xe3604a88a2809b)))) (q (q (q (w 0x1f1a210cb290d4d 0x1adc33949919a2a 0x22d43348aa69683 0x22d25b5c28913e6) (w 0x2b842f74c318cd2 0x840fe8cf69933 0xd7c16c8959190e 0x286c64c4d1586ba)) (q (w 0xb6464ccabb1256 0x193c61886051182 0x290c461887f13e6 0x2141414d1790d2) (w 0x2a9c6628d149a4f 0x21fc41488b71366 0x286c2f686b30dd2 0x9a446082d91576))) (q (q (w 0x230c618864f0c0a 0x345c434887f1486 0x1a9a68ac04d13e6 0x1344604d178b76) (w 0xd2a026c86905b2 0x34a60a386fd0dd6 0x43408980530cd5 0x19cc0a38aa90312)) (q (w 0x1a744dd816b04aa 0xc9418f834b0dde 0x22dc44983930722 0x51c276887f1052) (w 0x14144038d291862 0x21fc5c489f310fe 0x230c434804d1a2a 0x13643f8cd31486))))) (q (q (q (q (w 0x14e37e86eb14a5 0xcbc54586df190d 0x1f9c6488c1d1182 0xaa41578d1b0842) (w 0xad43e382b7117e 0x5ae45a89f31a3a 0x17e420287291145 0x22fc32786170c32)) (q (w 0x1a9c0b58807028e 0x1f1c68e82a9055e 0x34920b5c2b7056a 0x25042828807028e) (w 0x5ac27685230eaa 0x1f1c4f988b508c2 0xadc45f865f056a 0x290c46188691a3a))) (q (q (w 0xc1c327416b809a 0x86c5f18c088843 0x22fc5208c7c8dbf 0x1f1c21086a70dbe) (w 0xe6c0d8831d13de 0x290c4618d1b073e 0x22d467a866113e6 0x10841cd4729809a)) (q (w 0x30c636f8d169713 0x13d40c480871055 0x13244dd810d0226 0x25245718c93099a) (w 0x6cc3e38461192e 0x20a445b8893067a 0x51c45a866113e6 0x1f9c60e891a810f)))) (q (q (q (w 0x30c445f80870672 0x198432786510c0a 0x1ca440381471712 0x230c4f988b519ea) (w 0xc741cf88691486 0x1ca60b5804d0736 0x2e1a48dc65f18dd 0x14843aa89411962)) (q (w 0x27cc27687e7183a 0x124a5c3c8b50cc2 0x22fa249c8b90b76 0x201c3538493010e) (w 0x2e1c68d83370672 0x21a467a839f0736 0x5ac0268a431186 0x2b5a026c8b50e52))) (q (q (w 0x19944f988a30d52 0x44c0c54087916a 0x5340a7866b0132 0x2da46858b4d1376) (w 0x5ae0d18ae9121a 0x5ae0b5831f15d1 0x22dc44989f3116a 0xd8c32e88511052)) (q (w 0x13443488c310fe 0xb5c65d892a8927 0x2b32354c6b30dd2 0x19d433987590a5e) (w 0x10cc1df47298cd6 0x2852521c5dd13da 0xb1c3e34a15922a 0x2e1e1968a1096d3)))))) (q (q (q (q (q (w 0x178c13c81eb1409 0x63408987289713 0x2e1a394c2cf068e 0xc6c18a81130646) (w 0x26ec0f586a90e52 0x1d7435986e91292 0x281411082270f5e 0x224c451809f1712)) (q (w 0x26bc4288829116e 0x22d432d89f30d66 0x1ca62bb85e31186 0x214413a82891a21) (w 0xc525c3c493009a 0x19cc5c4c32d03ca 0x434089866b1863 0x89c1a28341031a))) (q (q (w 0x27c4b087e7170e 0xdac1b388071146 0x22dc449872906da 0x26ec02688511052) (w 0x1acc37489af1292 0x230c45a865b13e6 0x6c42e0472990d2 0x2340c287c70632)) (q (w 0x7ac13982790512 0x95c60a4b879176 0x19ac3ad867303c2 0x9e40f481e5168e) (w 0x152c451809f129e 0x51c0a78807170e 0x22dc449834d029a 0x8a45d085e31052)))) (q (q (q (w 0x9ca5c3c8c3117a 0x26aa583c229160e 0x1f9a63ec14d05ae 0x253c4b082891a22) (w 0x1acc4d789491376 0x32c61b688070cb6 0x19cc0d881e5160d 0x264046866b0f8e)) (q (w 0x201c63e8cb10126 0x2e845c3836d06d6 0x224c39488bd0452 0x1344288829116e) (w 0x1a0437489af0926 0x196c55d8a550d66 0x21a44f988c3116a 0x9e40c2831a8927))) (q (q (w 0x7a40f28b908e53 0xd240a7836b0e52 0x26bc5d08c7d1356 0x2c1e35986810dd2) (w 0x1e963d284ed1931 0xcb408681131721 0x1ba40f58cc50636 0x2e3a5c3c2d90d66)) (q (w 0x1d6c672867903ca 0x1e941b38b870a5a 0x1ba441488b70aee 0x2c1c11082270d66) (w 0x8a445e47a585b2 0x33cc16c8b070f4a 0x1e2424988c118a2 0x21a402688510f5e))))) (q (q (q (q (w 0x230c45a865b13e6 0x1e960a68cfc8927 0x7a40f28b078ce6 0xd245d0872906d6) (w 0x1a0437489af1356 0x43468f4b878d66 0x3266297855298fb 0x89c0f481e5141d)) (q (w 0x8a452f4cb18442 0x19dc6228acc94bf 0x14b2622c2d7141e 0x11ca65dc6730e1a) (w 0x19a40b54cc58e42 0x27cc41488b71126 0x22fa0b5c87f116a 0x5ac4344cd397c6))) (q (q (w 0x283a0b5c04d10a2 0x9cc00d82910126 0x256418c834104f2 0x7ac35989af0dd2) (w 0x228a679c35f0cd2 0x188445d4cf5812e 0x5ac4d98cf319fb 0x21444f988b510fe)) (q (w 0x22dc4148869009a 0x35c2394d0b9126 0x17b42f886091a2b 0x345e3908abb1436) (w 0x14b411487a51355 0x734339870d1a2e 0x1ba45c78b8903d2 0x230416c86b30e12)))) (q (q (q (w 0x22dc4498cf31a16 0x27cc02688511052 0xd741af88b50cd2 0x26cc43f886902d6) (w 0x16142828a5c82d7 0x6bc67f4cf380be 0xc7419787e70732 0x9e414481850632)) (q (w 0x7ac67fc34d04e6 0x157c2b08cd29a17 0x8c13b85550512 0xa245f14cd38036) (w 0x158400f88bf04ee 0x14bc2a985570abe 0x334c18c8ce50eb6 0x342c1138221188a))) (q (q (w 0x20a445b8893117a 0x8a467f4c4583d6 0xc8c6698a1099ff 0xc5418d82270442) (w 0x22dc44983491712 0x3112669c1eb1052 0x33fc45e8cd305b2 0x1bb44d786e90eba)) (q (w 0x2aec35987af0d52 0x31f433946a983d6 0x1aa467e4c458646 0x311418d4cd38cc2) (w 0x20a445b8893171e 0x17b2622c2d91712 0x1d640e6852d0c16 0x33fc0a6867499ff)))))))) (q (q (q (q (q (q (q (w 0x89c1108c4503d2 0x294c52f83491712 0x1ba466988c105b2 0x2aec35986ed1436) (w 0x20a445b88930d52 0x124c026885110d2 0x22d4330816b13e6 0x22fc1618be28d53)) (q (w 0x2cb2622c55f0ac2 0x311445f86a70b62 0xaf45f14c458ac2 0x157c2b08c45117e) (w 0x33d400d8a0e988b 0x20a445b88930632 0x342e673885099a7 0x19d2526c4871499))) (q (q (w 0x73468ec0990126 0x94c11082729a3f 0x224c1968d1e9a4b 0x184a68fc829116e) (w 0x18c431a87910992 0x334c67a82070cea 0x9cc68f83190036 0xb3c16b834104f2)) (q (w 0x178c31b88291126 0x349448a88b50cc2 0x311464c461383d6 0x9e23c8c5e30aee) (w 0x8a4622c9ab030a 0x33943ad8791117a 0x349430983150636 0x1ebc4d786e90eba)))) (q (q (q (w 0x20a445b86610d66 0x21a40f588b513e6 0x2144354816b0926 0x26bc6224613809a) (w 0x89c63e47918d66 0x2e2419186730f22 0x1ba46928b8f0636 0x224c33086b3135e)) (q (w 0x1e4616c8829116e 0x21a40f586131182 0x22d44f9804d10a2 0x1e4450246138d52) (w 0x27cc45a86a90c26 0x1e46434804d10a2 0x52e0a58cf3100d 0x19ac37a81490701))) (q (q (w 0x19d2622c6730d5e 0x9d41298cff029e 0x22dc449818501a6 0x26bc55d8a1b1052) (w 0x198416c89ab0d66 0x33a61298ce899a7 0x17c40a4860908e5 0x1bd429683810bda)) (q (w 0x339435787210eb6 0x29246128ce919fe 0x20a445b857719a6 0x2aec50d83830c6e) (w 0xb644d586b3135e 0x132423941498cc2 0x19cc17e892d0bde 0x19dc33582530e72))))) (q (q (q (q (w 0x321c0c280d3129e 0x286c41488b71126 0x1acc37489af1576 0x201a357c2d90cc2) (w 0x1f9c6228369153e 0x1abc18e832f0646 0x26ac0a488bd0296 0x18dc41488b71126)) (q (w 0x198455d8a550706 0x19e20a4c8c105b2 0x14b42f7875b0c16 0x286c67f8d1701ae) (w 0x33fc33a818d1576 0x89c110834504e2 0x230416c81490452 0x1e440f481e519fa))) (q (q (w 0x252455d89bb1436 0x20a445b88930cc2 0x124c026885110d2 0x1aa40b588b513e6) (w 0x16c42ee404d8c26 0x52e24e8a428293 0x2ba20b5c94b04e9 0x119460944938cd2)) (q (w 0x1aa611483488c27 0x1abe16282bf0d4d 0x10341e2844f087d 0x25b21e2c7230e2a) (w 0xacc36f46f597f6 0x1e46183864c8dbf 0x9fa521c5050ca1 0x2ff2124cc230492)))) (q (q (q (w 0xa244ec4a499646 0x2ba62338a6093b3 0x16ba609c08d0f8d 0x119c2ef47798ef2) (w 0x20ec16f4c258ada 0x334e11a842e988b 0x1692674c2951471 0x1a640a84cf3847a)) (q (w 0x33d606c86998ce2 0x252e0c5894b04f1 0x2eb267ec26106ad 0x1a6c39c4d1788d6) (w 0x54606d847502a2 0x1a6e1d283a90961 0x78c13782850115 0x311268fc289010a))) (q (q (w 0x1902622c1c101b2 0xa7c1ca4d25883e 0x2abc3c04d29864a 0x15c67a4aaf822e) (w 0xdfe634837e99eb 0x2862634c4b90275 0x34ae3ae8a198796 0x1a62696c31f0ce5)) (q (w 0x1432697c0950136 0x14361e184bf089e 0x1f4a698c08f13cd 0x299653287c508a6) (w 0x1f8a699c07f077d 0x2eda69ac329065e 0x27c0c54bb78476 0x34e614b890c9a6f)))))) (q (q (q (q (q (w 0x174a644c00b1911 0x7ac4d6493f927e 0xafc162879e935b 0x1f4c2d887d09a77) (w 0x241238b6e9a7b 0x31741a94d3f85d6 0x2f0e4708bc298bb 0x13a4038858b048d)) (q (w 0xd54328853719fa 0x2d54282815b0c9e 0x2a7654e86a48a6f 0x29e6038858b14f1) (w 0x40267ec2971779 0x23da070c0e10946 0x251a251c81306ee 0x1c526a0cc0712e2))) (q (q (w 0x19e227ac4f509e2 0x14f43174d4386de 0x8243394d458a82 0x107c57b42098cd6) (w 0xd5a320c6410c8a 0x55c6774af78472 0x351e03e817a99df 0x35260af815d104d)) (q (w 0x336a6a5c05d0d31 0x346514d4d94b6 0x13dc40a4ca3800e 0x3546181879e9a9f) (w 0x354e27f80ff02ed 0x285a6aac0fd02f1 0x36468e4d5789da 0x32663868c989ab3)))) (q (q (q (w 0x356e3318297154d 0x190a506ca0d0635 0x199c69c4d5d85f2 0x357e16c892a9a73) (w 0x31026b0c0470269 0x130431a4c4183d6 0x155a6b1c6690652 0xb8c1aa4d658796)) (q (w 0x35a602c86749acf 0x35ae456859b115d 0x1d4a6b6c85902ed 0x1d4e0058007001a) (w 0x2c003800d0e95 0x236c44e89869adf 0xb3418d4d71907a 0x13a26bac3531ae7))) (q (q (w 0x11b43854d7788d6 0x35ee0cb88009af3 0x1ffa6bec25d1911 0x7ac61b4d7f832e) (w 0x239c63788ee9b03 0x65c0d087b89b07 0x361e0ed8a2c9b0b 0x36260eb81db0595)) (q (w 0x219a6c5c1b3161d 0x51c56b4d8d813e 0x363e0c781af1012 0x1f1a6c8c1971551) (w 0x64c4044d938122 0x363e6c787c89b2b 0x28b26cbc413039d 0x222a6ccc1db0c2e))))) (q (q (q (q (w 0x1f8a6cdc7f30356 0x1e0a6cec1a3033a 0x6840ce87b70576 0x6740cb87d88f07) (w 0x36862d88a9a9b3f 0x23a26b7c8dd1add 0x13443f24da38796 0x115426887b69b4b)) (q (w 0x369e29085231b4a 0x328a6d4cc8906a5 0x13443fb4dab8f9a 0x201427b88b29b5b) (w 0xaec1638d6e9b5f 0x36ce0d883a09b63 0x148c6d28453121d 0x6743db490f8a42))) (q (q (w 0x35ac4594db58342 0x36e615d83989b6f 0x6c458e4dbb8362 0x2c362478b0c9b7b) (w 0x912630c1db18c1 0x18044254dbf8b62 0x24c2300c4e709d6 0xe5c5e34dc188a6)) (q (w 0x370e0d88b64978f 0x371645884550fa9 0x116422e84cb0e29 0x371e12185968997) (w 0x1584500c6831401 0x372e0d881789b93 0xe726e6c28f0399 0x11745864dcf831e)))) (q (q (q (w 0x2a3c42b879508b2 0x1a0e2b08683192e 0x36143e68c2f1945 0x99416547cd8342) (w 0x328e5d38274961b 0xe7249fc561127d 0x319c5d14dd18366 0x29ca6e9c8f511de)) (q (w 0x27c3f24a7388c2 0x375e2cd87a69bab 0x1d4a4afc95f04e9 0x16c46294753901a) (w 0x13dc61d4dd9942e 0x130c45f4c399872 0x118440944c38fe6 0xc240704c3b8f72))) (q (q (w 0x32fe0de8cbe81c3 0x2ea26d8c2c11b61 0x14446c84ba98a26 0x316e0748c5a9b23) (w 0x251a289c5131959 0x19643dd49478cce 0x2ade2878ab68f77 0x302a519c65b1465)) (q (w 0x1e0c6ce4c0b8cbe 0x278e62389e28f07 0x2bd235fc1bf0d7d 0x14545d74af58a7e) (w 0x16ae29f85aa975f 0x32c22d6c53f0b59 0x14544d14cad8382 0x268e0cf8cc28a2b))))))) (q (q (q (q (q (q (w 0x1e5a3bcc53f0ef1 0x144428447978cc2 0x144628789268a13 0x283a067c197019d) (w 0x19a46a049278382 0x145e28b8baa941f 0x1d7a5d5c4dd06ad 0x198455b475f8cce)) (q (w 0x32c63318ce8956f 0x20da553c663154d 0x311c0a548378cb2 0xf1628783c48297) (w 0x23a2287c4550885 0xee43fe4cc39ba6 0xee65f38481092e 0x36a224bc2611911))) (q (q (w 0x2c6c61647fd8f3e 0x30b60ef89b50c9e 0x232a674c25d048d 0x27640584d418b36) (w 0x5041ab40af815e 0x6643dc40b1843e 0x2ea20cccaab0322 0x1a6c449445788ae)) (q (w 0x2aae15789d293b3 0x21a643484c110d5 0x1f222bac57513c5 0x1f1a6cacd851b2a) (w 0x230a6d4c8071a12 0x1eca6e9c8d10982 0x9453b4ddb85e6 0x6444044a778aa6)))) (q (q (q (w 0x377629588f28323 0x23425f0cbe11011 0x2bec3d84ddf9b5a 0x37860a3834a8f63) (w 0x130464a4de386da 0x13044664de58d4e 0xabc1d04de7917e 0x28a60f18a289bd3)) (q (w 0x32226f5c1a11515 0x71c2e14ded846a 0x9cc67e82789bdf 0x37c65a48aa299fb) (w 0x2bea6f9cbd510f9 0x21f257dc8391136 0x2de42c94df588a6 0x3e40d681348b27))) (q (q (w 0x37de04f88aa96f3 0x2ab26fcc09f115d 0x6b40ba42418482 0x35ee0d18d7a955b) (w 0x13926fdc1a310f9 0x68c4434dfd8a0a 0x38060d188229bff 0x287e09c8a1f0269)) (q (w 0x35a60e6801b1ad1 0x27c26aecd5d0721 0x70c2f847fb8ff6 0x28463a49f18382) (w 0x380e6308dbe98eb 0x4ea702c3030c9d 0x100a1f9c3f307ee 0x2002025c5710096))))) (q (q (q (q (w 0x1d52703c88f09ee 0x296432749119222 0x3826424817894b3 0xeea705c1a31109) (w 0x18c6a980c70092 0xae463a80770142 0x31d62388d788777 0xa1414382151bd9)) (q (w 0x308e0f18c229af3 0x15162a285470bb1 0x263e4a38297131d 0x13826f6c47d14a1) (w 0x3222706ca7b0826 0x166c57d4e0f857a 0x72c0e88dee95f7 0x230c1bb8a6e83a3))) (q (q (w 0x29be40388bd117e 0x1ee26f7cc3d0bb9 0x1f5a708c19f032a 0x32843f44e13811e) (w 0x37ec4524ca19b6a 0x232c0d188889b6b 0x7ac36782789bf7 0x25f456b46cf93e6)) (q (w 0xc624bec9f308aa 0x211a70ac32d03ce 0x233270bcb2b185e 0xce46f44d419a82) (w 0x22040ca88089bd3 0xae41424e199af6 0x27cc4ce81869c37 0x387e15c8c249c3b)))) (q (q (q (w 0x388607c811b026d 0x3802711c5b11645 0x197c4774e258142 0x38a633088a49c4f) (w 0xaf4715c6611929 0x19844654e2d8586 0x27cc04582291c5f 0x178615e85e08117)) (q (w 0x222a718c1b11995 0x16ec2f0494d929a 0x366e2298d9a8bc3 0x1b3a719c31d1725) (w 0x7ac3e74e35813e 0x2ef436788869c6f 0xb8c11a879e9c73 0x27cc22a89ca9c77))) (q (q (w 0xd5c71d83549397 0x2d5e0fa8b569c77 0x91a71ec95706a9 0x72a71fc07700fa) (w 0x35ac2c141cb82a6 0x72a6b5c8b3115a 0x350446841cb82ae 0x390e0d7833c9c83)) (q (w 0x71a4e5c1a11395 0xa245e64e45847a 0x39260f588e89c8f 0x5d271ace3511d1) (w 0x267469b4e4b8256 0x3936083899d93e6 0x2332723ce470729 0x39320d3c813034e)))))) (q (q (q (q (q (w 0x2f3c4e04e4f83d6 0x383a728c9c7056e 0x16c45fe4e0f8586 0x1d3a72ac9c31ca7) (w 0x27cc0c3474f93e6 0x62e4f9818a830f 0x1482255c9f30955 0x27cc0c4452193e6)) (q (w 0x6364f9818c8313 0x147a291c9f30a45 0x27cc257451f93e6 0x12c64f984b0895f) (w 0x2552256c9f30959 0x27cc221495593e6 0x11164f984448887 0x10fa220c9f30881))) (q (q (w 0x27cc223443f93e6 0x279e4f989e6888f 0x244a4f0c9f313c1 0x27cc4ea491393e6) (w 0x2a4e4f98a9293ab 0x262a547c9f3151d 0x27cc545498b93e6 0x2a364f98a8c9517)) (q (w 0x1c22554c9f31551 0x27cc560470993e6 0x24b64f9892c9583 0x1eba359c9f30d65) (w 0x27cc55d47af93e6 0x25264f989489577 0x20fa32ac9f30ca9 0x27cc59c483f93e6)))) (q (q (q (w 0x26ae4f989aa9673 0x2cda571c9f315c5 0x27cc4984b3793e6 0x2bf64f98afc9263) (w 0x240249bc9f3126d 0x27cc565490193e6 0x1e5e4f987969597 0x1d4260dc9f31835)) (q (w 0x27cc42b475193e6 0x329e4f98ca690af 0x24aa3d3c9f30f4d 0x27cc553492b93e6) (w 0x325e4f98c96954f 0x32aa649c9f31925 0x27cc6804cab93e6 0x297e4f98a5e9a03))) (q (q (w 0x243241bc9f3106d 0x27cc5c3490d93e6 0x2e364f98b8c970f 0x347a4d6c9f31359) (w 0x27cc5974d1f93e6 0x1a6e4f9869a965f 0x34c24d1c9f31345 0x27cc6d34d3193e6)) (q (w 0x243e4f9890e9b4f 0x213a6adc9f31ab5 0x27cc69c484f93e6 0x357e4f98d5e9a73) (w 0x257a341c9f30d05 0x27cc6e4495f93e6 0x375e4f98dd69b93 0x143a4a5c9f31295))))) (q (q (q (q (w 0x27cc5da450f93e6 0x28064f98a00976b 0x276255ec9f31579 0x27cc3fd49d993e6) (w 0x37064f98dc08ff7 0x24fa590c9f31641 0x27cc69b493f93e6 0x37ae4f98dea9a6f)) (q (w 0x278240dc9f31035 0xa0c4e949e183d6 0x395e3a184ae93e7 0x7da72cc9a10961) (w 0x1e6c1414e5b8062 0x278445d479b84fe 0x397611a86a693c3 0x99a72fc08f0315))) (q (q (w 0x24942914e61846a 0x399604f88b09cc7 0x1112733c4531161 0x118405a4e69813e) (w 0x39b673388f49cd7 0x62a737c1470311 0x39c6046816b82d6 0x39ce34f874d123d)) (q (w 0x1c2a73acd3708a6 0x9ca73bc48501b6 0x3443854e7983fe 0x5410444918922) (w 0x624069805504b2 0x2340c580b3016a 0x7fc5c1401585ee 0x9d4069805d0042)))) (q (q (q (w 0x26bc0c5818904ee 0x357205ac2f71282 0x82666d867914b6 0x34c010805d0ced) (w 0x34dc0c4827704ea 0x96604f869f0d92 0xe4a385c4f710dd 0x2d63838395016a)) (q (w 0x41409280d1030d 0x3fc30980c481a3 0x25bc28f41058252 0x21be33084c11292) (w 0x30c6dd82c11785 0x4a6094812b01fa 0x4fc5c1c3371785 0x5f442c82bb0582))) (q (q (w 0x238409480c50186 0x2f0c19b8aec9abb 0x39ee40a807d0582 0xe645c1c3391705) (w 0x357403e8e7b1cfb 0x56439b802f0052 0x1f543fa888d01ce 0x1f473e4029902a)) (q (w 0x22c404f871c81cf 0xbb41ab8e3f0aee 0x23e430d830b01d2 0x127448e88c10a0a) (w 0x2f0c07e8c2b1b96 0xb0405f885f11ea 0x39c14482b5058e 0x238403e807f1706)))))))))) (q (q (q (q (q (q (w 0x4a40ba40e7902a 0x5d2073c81501ce 0xb045e1812981fa 0x36ea05cce7d0172) (w 0x39c05c807d1c96 0x1fd43ea88150052 0x63c0ce81a1032e 0x10b2014c1a3111a)) (q (w 0x4f406583f9127a 0x3f45e182c1008e 0x370c5c188e101fe 0x2ae45e140b982ea) (w 0x2e0c176c0fd01cf 0x4d405f8398885b 0x2e0c05c842d017f 0x65c3ea88151b86))) (q (q (w 0x68c446818f0342 0x5c405f40b98052 0x4d40248938817f 0x2fc1768b8311c2) (w 0x216406540bf9706 0x370c05f4171826e 0xbb66b08bc2817f 0x65c3ea80bf1029)) (q (w 0x68c446818f0342 0x1fd2014c0b90052 0x632014c029033a 0x250435940b98282) (w 0x233a216c18d017f 0x1e8c3af40298052 0xd8c3598ccf0e0e 0x4cc065461b8cba)))) (q (q (q (w 0x62a099c07f02ee 0x8a44d5471d9282 0x1a8c4bd8cae8ebf 0x240e14c89029273) (w 0x296a55cc2530cf1 0x35761ca839103fa 0x29fa6b0c607111d 0xa144e94a7f8c0e)) (q (w 0x372e5ef85b69b77 0x1e1a71fc2d910e9 0x9e23c3c1eb05b2 0x9441a6497992f2) (w 0xb6418d4e4b84b6 0x39fe08081369cf7 0x273622189cd15ad 0x2202740c1410311))) (q (q (w 0x16820cdcd9d0336 0x2340c445a1999e 0x331c4d688709d07 0x3a164b88522998f) (w 0x220443587a11011 0xab45e74e87939e 0x17b43c487ae9d13 0x3a361668ad09d17)) (q (w 0x1952747c23f1c8d 0xca443e4e918cfa 0x168433e89529d27 0x1d0c2584e958caa) (w 0x3a6608b8ae29d2f 0x161a5c5cb8b1575 0x63274dc1bf0386 0xadc5e64e9d813e))))) (q (q (q (q (w 0x2b943594e9f847e 0x3a86609818895cb 0x3a8e05180410191 0x33864b68cef19c1) (w 0xcdc3f3819d1169 0xe7a752c18f073a 0x2d9475286a70582 0x2a0c32a4ea5831e)) (q (w 0x33567528cd49507 0x33543e381a11169 0x3a960ad804c99ab 0x32a753c339153d) (w 0x35b2754c8bf0d5e 0x349438a40bb8176 0xb7c26684c90c0e 0x13b436d85210a46))) (q (q (w 0x5e41bf86730cf2 0x1d341c882f304a6 0x1a7c06689b90dfa 0x2a4c48981210d42) (w 0xc74081802f0316 0x20a445b813f026e 0x58419f8cd51126 0x3a9c43f89cf03f6)) (q (w 0x283a36dc085009a 0x214430988bf19be 0xc7410a80cb1146 0x4f403b80a100d6) (w 0x335445c8121039e 0x3fc0268ea710fe 0x11c75286db01f2 0x34ca549c1ad116a)))) (q (q (q (w 0x352a66fc0cb0806 0x1a7c69b8189021a 0xa5c4aa86c904ea 0x337c2248613117e) (w 0x228c09e82150436 0x28c017803310a2 0x1b6c07f8a930022 0x335445c88931052)) (q (w 0x22d40d68161067e 0x134753887f008e 0x1c5236dc0851d4a 0x18cc37e848f04b2) (w 0x113c22589b3072a 0x1d543ce891f0a42 0x224c41488b7016a 0x21fc4e788b519aa))) (q (q (w 0x177a12cc4b91d4e 0x3fc26b49558ade 0x135e10d83ff026a 0x119603f84650195) (w 0x6b405d80ff0c25 0x40c38e879c8177 0x177c2af84d70c6a 0x335445c89b30176)) (q (w 0x3a9c4e78047035a 0x1b6c25c80851d4a 0x26cc66a8b208177 0x3a9c43f89cf116a) (w 0x2ec45f86db0972 0x214412c88a28177 0x1b6c05d82890562 0x334448f40bb810a)))))) (q (q (w 0x3a9c4e788b519aa 0x1d5467380b484b3 0x224c41488b704b2 0x3a9c43f89cf19aa) (w 0x96615888510512 0x21fc66a89b3128d 0xec095821c89af 0x73c1fd83f103e2)) (w 0x1b6e07f80f9077e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,3189376807222061793794119817057447900183003153),(20,16241279009),(37,4888595568657767060404891605606545),(38,14362820694),(41,1445718706331541530),(49,6494024117452704669832),(58,386605299826214757733571640212996262854666),(60,6383294111765882896523),(67,7895715417586728648721),(69,1053937978973839403),(87,673512227711312025688995889160),(88,12549709851),(90,71947061667895796566125446952206467086),(92,157240564826126),(93,64683767056028838543876182),(95,2351232),(96,8117508750867732578449),(103,309515236545801054768156917789),(104,86448526675474819022266387),(111,534854176828936409132123234440),(112,134700644655253),(115,599221316474133020535635976306),(118,1099011912291967123),(125,64383048328715367900954771),(130,40047618158598491807209221849269518476),(148,6678442016945235763340),(153,36558171682014199202284711022618157201),(161,15089733908563463725062),(164,1139543212648169648),(165,1085489020795486384),(168,34457485285851971472023562),(180,1085473625216540847),(181,1771099123350495215630),(184,37887480728195765903539943364824760456),(185,121508115734677),(195,157232310468630),(196,157232310468622),(197,157232310435854),(198,157231907782670),(200,85768349687833),(204,85772108693537),(205,105563317084185),(210,111838108835827811588161620),(211,1080949679992610849),(221,72844311567401956903420048),(226,8412526042313250930856),(227,94018043199622),(228,98416089710726),(229,1022419930287661190),(230,14905419600110310195234),(231,92918531571846),(232,9298240006262598221958),(233,815237854619844742),(240,194621209362531),(247,10847144907794660253702),(251,126455112851590),(252,126455515504774),(260,2329632686237818402079537309984024668240984465563009171488),(279,10994520702001000833034),(280,10994736874783114616842),(281,10994736881380184383498),(288,129207784300683),(290,8707921672960638042284),(291,1053937981860438154),(292,8633913992795529773222),(300,4340873937038273340829718660448342),(320,792729752825872427),(338,2271877479334687806636249575604240),(367,11289920815357093109778),(371,102266662445202),(372,133053390684339),(373,133052988022930),(374,40212879281571180919325734689263722610),(447,2515266397298923014271456770277404),(454,117653515657227),(465,14020088509202183315548),(472,14794739153262386675778),(475,16175112385),(476,8929278091646307811466),(477,4888625268034374978970069171839115),(482,555396320233986056471815483610283811291146),(487,16443408563),(488,12027664488512367419398),(489,12027736546106405347334),(502,32156760615999101144776266769758340247714883837966),(505,7416487435122425118868),(506,121509659500722),(515,9335146996966924705946),(517,1486230763086635018),(518,1486246156249423882),(519,139103993348301),(528,139102986379445),(531,14094540954),(533,62871706699349633019265160),(534,70370489188366),(535,9298244509318241452204),(536,435806883542358030672054009992),(543,1504246261309063238),(544,12322785372643846045710),(545,1504246261309063182),(546,1504246261309030414),(547,1504245711217672206),(555,100949475365900790123339790),(562,72845344589573134576918664),(569,1522263958689046546),(570,1522279351851835410),(584,16617236399593237087901235419493253126),(585,53330676514872),(587,1067478468093370536),(593,9298239962829606625341),(597,1540279456911474758),(598,1540279456911474710),(599,1540279456911376406),(600,1540278906820018198),(609,8855401009271242760281),(613,1010193227901060130431339872281),(619,11806880083055070593071),(620,12550815901),(634,123314123386407213708361757),(636,247617025508219547944967749660),(643,16308289622),(644,38689205310393581574504470),(646,38689205287875036433350678),(647,12322861933837510909966),(648,34155733486838173420224534),(649,12322888959833657655343),(650,396364600662294554),(651,576504186167099414),(655,12987084341976316444752),(656,12987084341976316444704),(657,12987084341976316379168),(658,1139532212565377168),(659,4280081524847374762009),(662,194620672491619),(663,194621209395299),(664,16242262243),(665,15705358563),(666,1859799),(667,139100771696797),(674,16175112400),(693,13282160193960348811304),(697,131957033582792),(698,76171219020333934464827560),(713,1052320065237725881219909550128),(720,576496490189815840),(722,102815746990219),(725,277331515939561726010775109666),(726,307042076882487431396084695084),(727,13429788193594314162220),(729,132506923581645),(731,133053457793194),(735,1080994218401956012),(736,106114684551225),(737,9298240006267967209642),(752,9335137996364538454189),(756,11437508310083813441558),(764,1089992070465749194),(768,76171292834334577591214234),(777,1085492868750647441),(781,2535581005131877314506286954930210),(782,134706416681140),(783,134706416484532),(800,4237315833064222388369022851401518292576829506),(810,3473536),(821,14351864145614343323654),(822,8633945522390900760714),(823,14499438098204019736582),(824,14647012050793696149510),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,231450956152870),(830,3481969),(831,1292559484488826894),(832,3547451),(833,21270163233633991685543990853955502112),(835,3350793),(838,3481873),(839,3514641),(842,3449113),(843,3514649),(844,163425615864559321056148537350),(845,188022327369750),(846,3514653),(847,3383583),(851,963869287847886934),(852,11585037196439035723823),(853,102814673199251),(854,14647165183078376472610),(855,8892294512816187121750),(856,14499591248083033849922),(857,3539072),(858,869293694867210286),(859,3186983),(862,3350823),(863,247605539200129040543652315146),(864,2150183021712667094620374800023562),(865,562985691509030944),(867,3350827),(868,3383599),(871,576517380306714638),(873,316946806048744545341571121166),(875,1139540462862491827),(877,2542569462590120972626221376024007031540236424),(879,9335137971074227364009),(881,231459210592294),(884,3547447),(885,3383611),(886,3416379),(888,206715971444761),(889,14161502355),(890,64684025391509564325707862),(892,3350845),(893,1035908187906162790),(899,3547457),(900,70372502683670),(901,37783211944467164066742301),(902,3187043),(903,14647165200672710262850),(904,3187015),(905,14942313105852063088706),(906,15052993570294320398402),(907,3318091),(912,3318099),(914,3383631),(916,93702893078760104319565851),(917,3514703),(921,3187027),(923,1089951383434608754),(925,3383639),(927,3449175),(929,3514711),(931,307039356319737415769300418588),(933,1080944184179867760),(935,38689906309192981502427168),(936,576514084792041504),(937,810742502202245148),(939,1053941280395296874),(942,3449191),(943,4722848400468722704410),(949,2973999),(950,3481963),(951,2974031),(956,307042983687456028022492430370),(957,130307833077937),(959,129205167038618),(960,157236001505306),(961,6641625096038661234721),(962,3383667),(963,287236849531992808751834193962),(964,3449203),(966,1544798451580682290),(968,139104060121269),(969,70374650470470),(971,4280081522648351703072),(972,14942313108601580388418),(973,1049465168827113642),(975,1026919683100868776),(976,96718788228419618752167965),(978,14351864159359312551942),(979,576529479565672540),(980,508960090381549647),(981,132502963200105),(982,15200693646216236204092),(983,3440768),(984,2329668603827925542803029412029136331589442111276283396130),(985,259998541189180248672323338274),(986,1053937981860438171),(989,13577366650333038387277),(990,13577366650333038239821),(998,58337017233056073467568161),(1006,106115221422129),(1007,14765211723),(1021,4722659247634904252433),(1022,1026923531458674856),(1036,8929278094948869767372),(1037,1139531660594446392),(1039,837768498281513018),(1041,864771402066083904),(1043,80273610948686),(1045,14315123807345938333762),(1047,1844890605994411081750),(1049,125903880405126),(1051,563012083009585200),(1053,11326598117525976858630),(1055,576524529816977433),(1057,139104597450925),(1059,1135006073687965820),(1060,125359158263965),(1061,9298240006267967611082),(1063,252229069071130638),(1066,13651113095329265180691),(1067,63779258556504),(1068,125359158403281),(1069,96718788498638895130804256),(1070,133605428011155),(1072,11806479192865622065184),(1076,117660227149882),(1079,53332488675408),(1130,1035926881885814886),(1138,9298248983227028275317),(1149,783705507583754289),(1150,12322934001327489499206),(1151,196819561537571),(1152,576524531696156754),(1153,1360149213027319825),(1154,132504104575136),(1155,126451421356128),(1156,126454038577241),(1157,8486186883179208253529),(1158,576496490458251296),(1159,106394327247860266573725728),(1160,13024198523546094731296),(1161,38688024556625685391785998),(1162,3449209),(1163,3088705),(1164,38689906340703333339496480),(1165,1693417239149862968),(1166,1026940026482163865),(1167,12987084341976047943712),(1168,1585320401054597185),(1169,1693417239149863000),(1170,2892063),(1171,247607957310045204831870730246),(1172,3088695),(1173,576493741612089370),(1174,70376529526840),(1175,111230510033570062058258480),(1176,576514084523606048),(1177,8855473062466563088465),(1178,3481959),(1179,4722884455657577693222),(1180,157785757515814),(1181,1855553423006302264),(1182,1026940026280878283),(1183,576522881623261232),(1184,3547423),(1185,1058448728514674830),(1186,1360143715536330794),(1187,11806425149669892284448),(1188,3506304),(1189,1734183115005916004366),(1190,8855301932278463569979),(1191,11142315338119512449038),(1192,12886081569),(1193,111225898279984445247660080),(1194,1085494517749383337),(1195,1094477525801844870),(1196,170428664791078),(1197,1711436585125765173),(1198,8892375605098747134086),(1199,1771099123350495248398),(1200,157236672536590),(1201,139104596893867),(1202,37782510824073876493189162),(1203,1139543212648366288),(1204,1139543212648317130),(1205,500916249433730844048614312445708524388418),(1206,963850593868234838),(1207,3514721),(1208,2892097),(1209,3481935),(1210,11437247061719987216406),(1211,1085473625417785504),(1212,1508731716511252494),(1213,3449143),(1214,38689205310393031818690577),(1215,2596457946921626782605488307961888),(1216,2580767),(1217,124806650757288),(1218,80273610948704),(1219,2028448957264014187371642338213922),(1220,1139531664957218976),(1221,29319845722916825407553568),(1222,3481903),(1223,34154552733070276633559054),(1224,117657408552975),(1225,3383607),(1226,4722888957604783243286),(1227,37783175010446620269936672),(1228,2629943),(1229,2810167),(1230,2914837791066315554838),(1231,16980418780),(1232,2810143),(1233,4722659247634904170513),(1234,1012721393541574235948188811274),(1235,2547999),(1236,117658147283078),(1237,576493191252230170),(1238,576517380373864462),(1239,3547439),(1240,106114617548960),(1241,117660629778489),(1242,139103523545288),(1243,38689205292379183065022486),(1244,3416445),(1245,3514655),(1246,12885688377),(1247,869297544769192109),(1248,9334921798841869369497),(1249,2072805),(1250,7121285487298574753916),(1251,132504104665263),(1252,316932297315451575566598406158),(1253,4722803382616337235985),(1254,24181431311140195959709710),(1255,1572993),(1256,3247018808625516978190),(1257,1425454),(1258,562985690770702365),(1259,1612350795918393382),(1260,188030850195478),(1261,1053905541636317280),(1262,7563885732483294199948),(1263,15436095590),(1264,569517098775680488415271501838),(1265,1085497268004847784),(1266,1035930179346415643),(1267,70370891841550),(1268,1966209),(1269,15369707734),(1270,132505715417264),(1271,12416557208),(1272,203417369329699),(1273,96768432914478),(1274,842261651407437968),(1275,76171219020309195453202601),(1276,972895731307823254),(1277,37783211921949166198521888),(1278,3039543),(1279,65289669010057027776749704),(1280,70375724220472),(1281,14429339750),(1282,7651246166),(1283,102816753819802),(1284,7896039728446677811286),(1285,2066260542078180442126),(1286,1844886099645736075278),(1287,279803768724178326555694850080),(1288,2028404384168011861222355525255174),(1289,2170465435547780508135207559380998),(1290,1896143544818499640),(1291,139104396075228),(1292,13208332681419566997551),(1293,3416435),(1294,11142315338119445266446),(1295,455612715245090992391564951686),(1296,128655746220089),(1297,170426852646934),(1298,1666400589322010674),(1299,576517932746850329),(1300,8633913992243559088167),(1301,132505110683753),(1302,1139544862251368620),(1303,115460197793931),(1304,16242229475),(1305,14020088509751603503133),(1306,129207784136843),(1307,1085497266260017296),(1308,1441222253865205792),(1309,1139543212648317098),(1310,1058448728581857422),(1311,102262299689011),(1312,16980344949),(1313,16980476061),(1314,1666395090623021115),(1315,1139536064144818376),(1316,1139543212715442352),(1317,12027736546106740891654),(1318,2373289537630070031098943830769682),(1319,16979501149),(1320,120960373448851),(1321,1414193508939948058),(1322,3416427),(1323,16980476021),(1324,9335142493367498858642),(1325,123617277192009961460531234),(1326,16980344941),(1327,4722848401019082522671),(1328,1085497268072218825),(1329,1044962122311188519),(1330,131951059804241),(1331,1711436585595797564),(1332,138546317779022),(1333,13577871088677286715472),(1334,8560226104488653357120),(1335,7707939643711617809718839538794561),(1336,133605092835482),(1337,111225787599529899735777297),(1338,1026942225639637192),(1339,487301631484064890391735115939970007236679),(1340,15906463915),(1341,128657626120396),(1342,8338838154005971812416),(1343,113643749973271193246433305),(1344,8634112159971199967296),(1345,576520133112578090),(1346,1914056233065988110),(1347,106114952986776),(1348,1049464071731683532),(1349,12987016787981636993041),(1350,68727194976312),(1351,576514084792107040),(1352,1292566082363932698),(1354,11806479192865420607517),(1355,16617114724944771795730637837180223498),(1356,7505387856700126030729720984199195),(1357,1085497268072095913),(1358,10589007621191241433136),(1359,106115221397657),(1360,132502963167313),(1361,123616834470152191827386402),(1362,134702725243050),(1363,4362469408),(1364,1288061931168702486),(1365,106114751733806),(1366,5792971277609987088524),(1367,391843957262516250),(1368,391858249235832846),(1369,13577312604388730871887),(1370,61057026490673648194666635),(1371,1585320400450560032),(1372,123616354679158742884614178),(1373,3408000),(1374,4722929486155286315037),(1375,129206173646947),(1376,70374583058457),(1377,436899747295928345),(1378,238047623168022),(1379,12507189738243388162054),(1380,1612350795918622790),(1381,4280113052794082689056),(1382,196819494387753),(1383,115462278439051),(1384,170430141235250),(1385,139104530301141),(1386,139104596926637),(1387,1288072926284955665),(1388,1630361895557636173),(1389,157236001505294),(1390,12953452601),(1391,14765211731),(1392,14764630043),(1393,70370891874326),(1394,576496490458316832),(1395,12953321529),(1396,1085497268072161425),(1397,139102986608851),(1398,106115221397649),(1399,7121285473553404272764),(1400,792729753094414482),(1401,931039717589260245355782144072),(1402,277331515939597768003812868140),(1403,102815948292235),(1404,2271889873848535090615370251567138),(1405,579393721486876025016562384936),(1406,563012083009781840),(1407,14765604891),(1408,14764564507),(1409,12550619187),(1410,12549775387),(1411,2028404386283927211470834052063238),(1412,238056682962982),(1413,16616688715106468934918845048620662790),(1414,8855504605810728960144),(1415,1085473625417711761),(1416,13873608931871713525801),(1417,13355924648406880313355),(1418,122105197364106410166902818),(1419,1085473625417687185),(1420,1855553423006302296),(1421,139104395952333),(1422,132504104468625),(1423,9335142504363957059756),(1424,38689795628726338678358048),(1425,132506990485680),(1426,1085495067505336465),(1427,13577380161131853250608),(1428,139104530170037),(1429,106114214731921),(1430,139104530301109),(1431,576493741612023834),(1432,72846340947973834312122568),(1433,1089988771796639923),(1434,12953518129),(1435,1504253408134668358),(1436,8296332496021207130562548075782162),(1437,309520375071023889232731373602),(1438,13872816304934567608416),(1439,1058448728716075162),(1440,10884029392041627942946),(1441,309519165997612314212440637474),(1442,1089954680358535200),(1443,15089733922307694616582),(1444,1441220604597805088),(1445,114859759342597481028821024),(1446,117269494144196338226946082),(1447,13429788193594314203180),(1448,122105197422654854925770786),(1449,1666400589322141778),(1450,12550750365),(1451,1040428282691068039),(1452,129205167055002),(1453,14765605011),(1454,12953452577),(1455,9003105611336935686322),(1456,133603213615274),(1457,106115020095641),(1458,106114483224721),(1459,1139542662825058485),(1460,8892294519963012218896),(1461,963867632808239136),(1462,1040437628540108969),(1463,12550750355),(1464,16443400372),(1465,1139536064144801946),(1466,1666395641519816763),(1467,134706416214162),(1468,55616380669045303061651592),(1469,1085497268004839597),(1470,1950085030084952078),(1471,98416425255046),(1472,114852675792886373519163437),(1473,8929093428119875035250),(1474,788210208669253766),(1475,2596457944502815885657300934148130),(1476,170427658133545),(1477,576524531696025650),(1478,576487143736950822),(1479,1396179110363332646),(1480,29922832695026112912244742),(1481,132504104665261),(1482,1594332548849590311),(1483,8929305058264664907793),(1484,1878064273109434418),(1485,139101778190490),(1486,1089992620221554834),(1487,126450280030247),(1488,1414199006430928938),(1489,13651113095330943262770),(1490,129207784546474),(1491,9664061455),(1492,12322888959833724805134),(1493,121509659500714),(1494,188022394642514),(1495,391843957262516238),(1496,102265051004955),(1497,1080966175620202523),(1498,106390195055573522660458525),(1499,1085496717980688557),(1500,12322934001327489499150),(1501,562985691509047338),(1502,105557411618831),(1503,163425616307353245215308726278),(1504,8929021365024385925136),(1505,1089970077414260850),(1506,16980475997),(1507,58337496888945382551404692),(1508,8412584591307564245127),(1509,842269899086971035),(1510,102816149790890),(1511,102816149790893),(1512,139104463192244),(1513,864790096045736000),(1514,8486466149785069477952),(1515,1094480267869478976),(1516,8375664084311025746090),(1517,65289410570967669760229511),(1518,1139543212312354989),(1519,102816753819818),(1520,85772108242972),(1521,1139543212648366256),(1522,224308023312483),(1523,128656954572938),(1524,1089973926577258642),(1525,138554706403406),(1526,102814673133707),(1527,76473413397078220452782240),(1528,76473561182699992212930731),(1529,9003105606939358675099),(1530,1058470170803527855),(1531,13557522579),(1532,792729753027223687),(1533,96768768532615),(1534,139104060473544),(1535,1085496717980590253),(1536,120959836332171),(1537,129207381500043),(1538,14295900304),(1539,12987016787981905813536),(1540,1053944579802652841),(1541,1657386792527913008),(1542,65289410570967669760229521),(1543,70729060363004822636822699),(1544,139104597450987),(1545,963849490866233359),(1546,13355929156955920621615),(1547,11326751249810657181730),(1548,2064513),(1549,53330676416537),(1550,14362542169),(1551,963853889651286094),(1552,106115221545133),(1553,96768768434215),(1554,1085494517279621265),(1555,128104850071694),(1556,10335526995),(1557,65288783476248604570755208),(1558,139104395788469),(1559,106115020071065),(1560,960735165926058256496238886946),(1561,106114684657816),(1562,138548935098401),(1563,13208386729564038815782),(1564,9297861653862831333457),(1565,8855139796093801996316),(1566,8744810635517526139046),(1567,130305752514731),(1568,13208337187767973437487),(1569,96768767614991),(1570,282270278373146871828672757766),(1571,16175112368),(1572,1135033558256984169),(1573,79172421288017),(1574,1089997561312190569),(1575,1053968764226060393),(1576,1135040161366581334),(1577,1062978719844114587),(1578,129205167063215),(1579,16980541597),(1580,995384038738034832),(1581,12550594707),(1582,1053945129088696492),(1583,139104395952301),(1584,139104463233197),(1585,12550815787),(1586,1089950282312196177),(1587,1135040163111411824),(1588,6789090952341407989849),(1589,129205167055005),(1590,106115221545129),(1591,13872528067961144795192),(1592,120959836577949),(1593,129206710657163),(1594,19109680895795185690677187267669344262),(1595,129758144053323),(1596,153824247165813226898073070772647151149090),(1597,139102382350491),(1598,1751936541212729354),(1599,9298240006267967250602),(1600,14094123083),(1601,1612350795918622758),(1602,68727195009084),(1603,1396179110363332630),(1604,1026919682631098536),(1605,98967590600782),(1606,126449072070695),(1607,1053940729431351434),(1608,14362542103),(1609,53332488618016),(1610,98967590600800),(1611,53332220182560),(1612,117581244339748101895807014),(1613,579425458483167335003517681831),(1614,963872585039691799),(1615,1035911480333361175),(1616,10201727009),(1617,1360166255524700202),(1618,2744631),(1619,24181431311148993462222862),(1620,1630433370859986986),(1621,28455182449),(1622,30225580726323877744304167),(1623,170430141235238),(1624,1441187618040840209),(1625,56631291994183),(1626,6442835983),(1627,96718788444595699669393440),(1628,1396148322628190227),(1629,262474119626695491017844785186),(1630,777516413555760094553181634604),(1631,1819518574713471015),(1632,968367938397724810),(1633,916151800327122249307646722098),(1634,1824005133722869778),(1635,747786514375157155654841786382),(1636,109412398870107956040917039),(1637,106114617442449),(1638,792729753027199111),(1639,3383424),(1641,623994626214584604382704558251),(1642,14362001441),(1643,122408351372412926619615298),(1644,963823652343259153),(1645,123315045737123898500644930),(1646,222109000056931),(1648,64684431246904081698046038),(1649,10847144907794660253719),(1650,1842027227001487394),(1651,117653515919375),(1652,1053939631262097546),(1653,11142797247471447048239),(1654,931007080798429660733552377912),(1655,7896048723000072126550),(1656,963873134997061660),(1657,102816082534539),(1658,163425616491775641710397349894),(1659,2069053383298060412922936460328966),(1660,1914089222441812010),(1661,247613398103517356857225478178),(1662,11142698173774585741350),(1663,67133518563449852033142546417290903586),(1664,563012083009732650),(1665,8892294512816187367510),(1666,7896071223401391857724),(1667,770184260119650354),(1668,64682143544355127275266065),(1669,117659421818895),(1670,132504104591520),(1671,64684652625860011387723862),(1672,106114684526745),(1673,96768768655375),(1674,1522263958689046551),(1675,188030649040983),(1676,20771215915288153484462606280588328994),(1677,7896075754493575372886),(1678,14942159963120948363279),(1679,3288653839),(1680,9335137998015349260457),(1681,963832448436281361),(1683,96768768688143),(1684,11806492703663296086033),(1685,15532622434706970501167),(1686,117269494144199086670413858),(1687,195614475623089175148057739279),(1688,576504185160384529),(1690,12886147129),(1691,1288072927291637782),(1692,508942496047685664),(1693,8892357563211104788625),(1694,9335119933581074186256),(1695,73148646005183659518574764),(1696,1080992561818869856),(1697,1012665177679282903948303024157),(1698,206716776783960),(1699,8117346603139205382289),(1700,102814740168782),(1702,20771215915288153484462613428554760226),(1703,8928926761944420720733),(1704,1103507265045233832),(1705,7859033637662647066764),(1706,8117382631936224346265),(1707,139104396075101),(1708,122406174435908355400884239),(1709,62126769430560),(1710,67963271972527425215304686119762018336),(1711,576523978249035802),(1712,1135012667066310720),(1713,1693410641006223425),(1714,13208332681419566997542),(1715,133603213615258),(1716,16616688715104353277841031299877453839),(1717,109417084915129649931599914),(1719,1080962878159519856),(1720,594245071879327059109264850984),(1721,170436315103254),(1722,1396218700230869014),(1723,120959836307539),(1724,68915671633582329186009230),(1725,105563586043937),(1726,1026919682966642856),(1727,837755299107913761),(1728,13208386729564038815791),(1729,931003453725894969261518831672),(1730,85771571437601),(1731,1139544862251368629),(1732,1080963428250927248),(1733,1085473625417654417),(1734,102258474082319),(1735,708160039082574644748722233403),(1736,1288082823701569558),(1737,7895855029178331422735),(1738,10470162465),(1739,1058457524204880006),(1740,1139544312495554741),(1741,72542633411202530060918817),(1742,105563317608481),(1743,85772108308513),(1744,9335137998015349399721),(1745,8855473044873370263623),(1746,83569393999950),(1747,106391080584874496673677344),(1748,64683287382120731628978208),(1749,810742502202146832),(1750,1134990677303369817),(1751,1134992874514653262),(1752,869293696008462448),(1753,869295894964707473),(1754,12885540897),(1755,1135039063197065294),(1756,869295894763405457),(1757,96768164479022),(1758,132504104444049),(1759,76473450479738993033724076),(1760,4722875442959758254112),(1761,106114483200145),(1762,1089950282312065105),(1763,1058470170803527819),(1764,576522881623326776),(1765,133053457834154),(1766,1000289707586574404256400736290),(1767,12953518113),(1768,106115221364881),(1769,138552827412569),(1770,83566038024207),(1771,4722929496602325114972),(1772,1139543212648317083),(1773,2129908049421764597128621059309602),(1774,9298212923639857995875),(1775,138548666663001),(1776,1414163272303001629),(1777,1414199006430904349),(1778,963869287847886937),(1779,131955757547609),(1780,869290946692645017),(1781,1585329197751664657),(1782,120960708993171),(1783,72846414644858892733243558),(1784,8296297847301777124283881437282336),(1785,1035945574924869696),(1786,864753257372328000),(1787,126450682683407),(1788,131948911910927),(1789,128655746220065),(1790,139102315061402),(1791,1035933474257379361),(1792,7084207325725359611937),(1793,76473487400253688703828142),(1794,139102986346675),(1795,9298023790046486437952),(1796,8412616105508497211540),(1797,125906967076897),(1798,120960373588107),(1799,8892357570357997478059),(1800,85771571175457),(1801,1134986279256711183),(1802,170431214854166),(1803,76169447853639547732762748),(1804,12886179873),(1805,1085463728604979342),(1806,252222472001372182),(1807,1085494517279613073),(1808,65289927079803932852248712),(1809,1139543212648112304),(1810,475421870977296535680889659425),(1811,131957099864170),(1812,1056846),(1813,98967590600833),(1814,1085473625149415553),(1815,15704531050),(1816,106114617417873),(1817,132504104575033),(1818,72544035255673987132678186),(1819,1035907082286850064),(1820,8486367035407888408618),(1821,8966144543353965183130),(1822,1094477524124123270),(1823,1080966172868739123),(1824,1135039063197065312),(1825,7121276477350272573597),(1826,842269349062525062),(1827,792338148881836467957459779616),(1828,1080990361922691111),(1829,1414190210337841178),(1830,2914837791066315554841),(1831,3800385094344209858585),(1832,9335137974922652278937),(1833,1139543212648333512),(1834,139104396075208),(1835,1932092624492609558),(1836,1292580927314640918),(1837,126455112851599),(1838,64684431242410379890196566),(1839,1288072926284922897),(1840,8707705472689995358348),(1841,10589007612394074669088),(1842,133048557756431),(1843,1089933789570539601),(1844,1504246261309030447),(1845,673473537104535523494402834440),(1846,1090003058870198353),(1847,1288061931168702478),(1848,1771099123350495215633),(1849,10589007612393806233632),(1850,316946805790526174149086543894),(1851,16617236416925606785221221818539524102),(1852,11142090152090762821673),(1853,1396179110363185174),(1854,73147133322625620112515186),(1855,4381525415372983356216728001593480),(1856,157240564908046),(1857,1288055334098911249),(1858,11843386209406324178976),(1859,96721149956649937485103136),(1860,132503701938349),(1861,576524531696156722),(1862,170436315504696),(1863,792352656434416219274722344992),(1864,3022976),(1865,12885540921),(1866,38689795592693143612817440),(1867,1932092074401251350),(1868,70374582911002),(1869,199018785882147),(1870,1288072927291588630),(1871,1085496715766096047),(1872,86446091957475162175307802),(1873,62870636662092568835793031),(1874,117658281533526),(1875,106114214764697),(1876,4340950692645365682779890639568982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6c09f831d1641 0x335445c84d713a6 0x24843aa8707139e 0x1b6e753887f0892) (w 0xfe41df80ff02f1 0x1dc03f86db10b2 0x22e412c80c90186 0x3a9402388b5035a)) (q (w 0x21640bc42598176 0x35e44e946db9172 0x4dc10881031a6e 0x1d544a086db027e) (w 0x184c49080ff1146 0x22fc35780c90892 0x6b466a88b904b2 0x21fc02381d7116a))) (q (q (w 0x2ec752804d1d4e 0x15c1798b0a84b3 0x62c18b8319003a 0x14243aa89410dd2) (w 0x94c0bc84ed0a46 0x33d2284c3950722 0x61c18b8319003a 0x1bf434f89930316)) (q (w 0x40c06484490a12 0x4fc09b831d042a 0x33544498829116e 0x22d40d68161067e) (w 0x21fc4e7804703f6 0x2ec752804d1d4e 0xea36dc2590972 0x1fc0e783bf07e2)))) (q (q (q (w 0x85410880c300ee 0x3fc02381ad0256 0x1fc544403b81f2 0x34da38ec0c3043a) (w 0x135c45186fd0d3e 0xd438e82b110a2 0xec09e81030242 0x335445c8613117e)) (q (w 0x2ec0238ea7035a 0x3e407f82590972 0xdc201403b8db6 0x1fc09e81cf077e) (w 0x31410a821900ee 0x3fc07c803b0192 0x2ec12c84b90db6 0xde02381ad1172))) (q (q (w 0x30ac27684b9151d 0x13466a8a0702f2 0xd5471d82eb01fa 0x332c4e788b51172) (w 0x140268037035a 0x397201dcea50082 0xec679835719c2 0xee02680371d4a)) (q (w 0x25b205dc31d141d 0x1f40ba80f915ee 0x9660d68ea5009a 0x216429089110191) (w 0x338226bc4ed0972 0x1a9c07e817500ee 0x13401b81ad1d4a 0xa44284425984b2))))) (q (q (q (q (w 0x148c3aa8707072a 0x228c04f89128a13 0x142422480c90512 0x22dc18e833710fe) (w 0x214466a88931052 0x1a9c33084ed0206 0x5e412c804100fa 0x6b401d8ea502ea)) (q (w 0x135a284c8b5006e 0x30ac54f887f1366 0x1f435386610a12 0x335445c817902ea) (w 0x6b47528037116a 0x228a284c2590082 0x41427688bf0a22 0x3f4353807d02f6))) (q (q (w 0x335445c81030a12 0x3a944288037116a 0x21fa082c1ad0076 0x4f445f88a30176) (w 0x13b442c86130576 0x1f40bd80c50186 0x22e407f80fd0d4e 0x21fa05dc1ad19aa)) (q (w 0x1a9c19b866109ae 0x4d409b807d063a 0x41405d817902ea 0x335445c82590082) (w 0x3a944288037116a 0x48201dc1ad0076 0x1340178cef0d56 0x25bc4a440bb8076)))) (q (q (q (w 0x12e44e78a8e820b 0x1a9c09b8135066e 0x5d4276807d016e 0x22d40d68cd502f2) (w 0x2de05d803b006e 0x2ee22484531d51 0xa5c0658613117d 0x148c3aa80b50512)) (q (w 0x28c42888a30176 0x224c41488b70082 0x2ee0428cd51172 0x21fc05d8bed12d9) (w 0x5ec2768dc3139e 0x3e407e86a700fa 0xec75280b701fe 0x1340d688b5006e))) (q (q (w 0xee2508100806f 0x2de1da83f91cfd 0x2f3205dc0370fcd 0xf62080c2350552) (w 0x1db432a42598066 0x196466787ac87f3 0xa2461944a18b36 0x87c0368275048e)) (q (w 0x1a941a98355131a 0xcbc427818b059a 0x13466a87e71922 0x324438444d790a2) (w 0x14463028a2c8a13 0x1aae1418e5b04fd 0x148a018c03103f1 0x51463e41f98996)))))) (q (q (q (q (q (w 0x224c41489e10312 0xdcc33984cb99aa 0x1f9c4dd8037100e 0xc9c192831f0da2) (w 0xa5c4c782771392 0x20a445b89cf10fe 0x21440f5854b19aa 0x324459a89e08db7)) (q (w 0x335436d839d0366 0x1b6e68588510a96 0x1b4c10683ef007d 0x1b4434784611cd6) (w 0x22d4332829904ee 0x1b444dd84cb0d0a 0x41c08981eb04ee 0x1f1c14c8d0b13c2))) (q (q (w 0x33542a588510db6 0x27246918014807f 0x2a7c4e7887f131e 0x2784648803f100e) (w 0x33544498829116e 0x1b444dd868f0a96 0x1b6c3e3829904ee 0x56685885103d6)) (q (w 0x22d40718c691bd5 0x1b441aa896f05d6 0x85c0a081031922 0x35f44af816b1206) (w 0xe6c6c485b7043e 0x33543e38c130532 0x188442885c51172 0x5600a88bb009a)))) (q (q (q (w 0x33544518c1d1ce9 0x22d4332839d0366 0x541ce81b31922 0xc9c05d401590a2) (w 0x27542d0803f900e 0x3bc17540bb99aa 0x2c60588274841b 0x1bf434f86c90312)) (q (w 0xa5c66a89b3128e 0x134428801510fe 0x148a00ac85119ce 0xa5c2d0421788c2) (w 0xc74265c66707df 0x1a1666a8851002a 0x271436dc1b316c9 0x1e761308bd08e3b))) (q (q (w 0x348c36947ad9b96 0x304c32f85610532 0x1c7631b871d0f8e 0x1c74648899d1145) (w 0x335431088bb03d6 0x21fc00a831d10a2 0x279a38ec04d0d0a 0x324466a865f1a16)) (q (w 0xcdc3d689c49207 0x18dc00a871d1206 0x1a16026868510fe 0xe7c3e381b31921) (w 0x1ba414482990632 0xc7442886b3171a 0x1a144618659002a 0x240e19b8d0e8e3b))))) (q (q (q (q (w 0x244666a8c911339 0x304c14c84610da5 0x1b4e0d988b50f8e 0x9dc36686e306a5) (w 0xe7c5b282891826 0x1b4e42885610da6 0x1b4c45d86211b95 0x1a144618659063a)) (q (w 0x1b4e00a8903009a 0x1b4e369821f0e39 0xe7c68881b31b51 0x22ec3108dcb1afa) (w 0xcdc19c86d303d6 0x5442888b919aa 0x1b4e02686851186 0x5418e8c1d1519))) (q (q (w 0x22ec31088c10da6 0x21440f586851186 0x1c7664883188dc7 0x1b4c37189111145) (w 0x1b4e00a831d10a2 0x196436983ef10fd 0x5418e86851186 0x247a00accd510a2)) (q (w 0x76c2db43ef88a6 0x1ebc179867a8d0b 0xe5412982a106fe 0x58466786fd0722) (w 0xcfc66a8829116e 0xe3463e467b8c6e 0x335444988290312 0xc6416683550282)))) (q (q (q (w 0x25244bd89bb062a 0xdbc15086730f5e 0x1bf41c8839504a6 0x201c66a8829116e) (w 0x273c43f89b30cf6 0xe364e78ccf009a 0x324233dcccf0df9 0x201c3e38319006e)) (q (w 0x1acc54a82a30dd2 0x230c66786fd0b42 0x273c43f89b3071a 0x346c648438d99aa) (w 0x1b8e0d98cca8da7 0x244e66a8d090f8e 0x85e230892f042d 0xe6c14482b50f8e))) (q (q (w 0x230c1a982351382 0x201c64888b51226 0xc5418c82cd0da6 0xe3400a8cd5009a) (w 0x195433e87af12f6 0x2a2a369c94912de 0xad43e3846112a6 0xc7466a839b0512)) (q (w 0x19f44b786d3116a 0xe3400a86551292 0x1b4e33288b4871b 0x2fbc504438d871a) (w 0x24861ce839f1362 0x2d643e38141010d 0x335411f827f056a 0xe340f1804d002a))))))) (q (q (q (q (q (q (w 0x24840d98990810f 0x346c40389131186 0x2b8c4dd8c910312 0x171466a86d31292) (w 0x244e0a0804d002a 0x240c3f38d13109d 0x38ec157839b063a 0xe340f188b919aa)) (q (w 0xd5c11a8355059a 0x248602680151226 0x24be5168303163d 0x13b46bb4953846a) (w 0x161420283a3144a 0x1e244a988c30b36 0x19543d787a30eda 0x248446086d3199e))) (q (q (w 0xd541ab82cd043e 0x13400a85c51226 0x29ba043c087117a 0x1b4e40388c309ee) (w 0x1c4c27a84591925 0x13341b781cd0cf2 0xe44150829d0992 0x22dc4d98aa71642)) (q (w 0x273c66a88931052 0x2b0a489c08710fe 0x133c48f41f983f2 0x1bf448944cf88ba) (w 0xdfc17985089227 0x306c1c882a1053a 0x201c01b87e7064e 0x335441488b71226)))) (q (q (q (w 0x21fc4e7804d067e 0x142631b86fd010e 0x14243e382a3042d 0x21c43f89cf19aa) (w 0x29ca284c77d0e9a 0x133c10442a38546 0x3574150829d03f2 0xdc3f383271836)) (q (w 0x1b4c2cd82a30f8e 0x20a445b85091186 0xe342e28cd51126 0x15dc043887f139e) (w 0x1e8c3be874d0dfa 0x21c4e78ccf116a 0x8fc5b5827e83f3 0x7e445e838d03c6))) (q (q (w 0x335400a808710fe 0x33545534015809a 0x7e6552864c810f 0x2f42104c23f1475) (w 0x2a8450042a38f22 0x335445a8c1d1262 0xadc1cd831d1ca2 0x22fc043887f071b)) (q (w 0x22d2043c04d002a 0xe3445f44cf8cc2 0xe36267804d002a 0x2562284c20715f1) (w 0x112c2f38713162a 0x13b42cc87510b06 0x1324302864f0c9a 0x2adc2848a010c62))))) (q (q (q (q (w 0x20a445b82ef116a 0x1e543a6854b1126 0x19543b686b30dd2 0x333c37e839104a6) (w 0xfc412c46d399aa 0x7cc4aa82850aba 0x1b4c35341f38ade 0x391c10f823503e6)) (q (w 0x33544518ccf0dfa 0x22fc10488bd1182 0x21c144804d002a 0xe344d9887f099e) (w 0x160c2cc8a4884b3 0x1bf43b68e47043e 0x22ec2958ccf0caa 0xe3443f89b304b2))) (q (q (w 0x335426780870512 0x82445e88c11172 0x21e0268015117e 0x22fc02685d51799) (w 0x175c5e64259802a 0x2d621c6c23f0b22 0x26e4321837719e2 0x21fc4d983950dfe)) (q (w 0x195c66a8289056e 0x13411f85910b32 0x177a369c015117e 0x16443698259071a) (w 0x5445f804d047e 0xadc553887e84b3 0x5445f8cd50512 0x134369cbcd071b)))) (q (q (q (w 0x2486667893a9227 0xc74490493b9366 0x10bc2af893b138e 0x9644898235071a) (w 0x22fc026865718a2 0x21e04388c3002a 0x10bc12cc55f1275 0x22fc026823f046a)) (q (w 0x244e4618657002a 0x25224c7c289154d 0x8fc36949918e56 0x21e02680870a62) (w 0x16c402681f90b6d 0x1b4e00a88bf0a62 0x2ff430982c91c45 0xa242af8918933b))) (q (q (w 0x267448cc5dd0bb2 0x273c45c8cd51366 0x194424f860510fe 0x5445f85b10c9a) (w 0x75c2d88bd0933b 0x22fc043899d0a62 0x134369823b002a 0x19844be46d38a62)) (q (w 0x13b466a88b51146 0xb1c1aa87c70282 0xa8c5e8839b0606 0x16c436986510c9a) (w 0x5445f8531009a 0x2726197892c8da7 0x5445f85590bb1 0x250475045599462)))))) (q (q (q (q (q (w 0xb1c62885ed0f1e 0xd4c1cd8141059a 0x33542c48dcb06ae 0x21444608015117e) (w 0x1b4c2988529010e 0xcbc3cb49d5809a 0x201c61787e7183a 0x278666a88b509ee)) (q (w 0xd54504c1411d41 0xcdc6c585ed059a 0x1d343f389410f0a 0x278429185270eaa) (w 0x33546288657116a 0x156422488c31182 0x14a4043885113aa 0x1343698015117e))) (q (q (w 0x162454d86a68a4f 0x22fc29385b70476 0x1342988a31002a 0x15661948ae48a4f) (w 0x3a8405980550d31 0x1a7c3468113021a 0x304c37e87031346 0xdc3e382951962)) (q (w 0x20a445a8797183a 0x13419f8cd51126 0xca44e7808710a2 0x1b4c628852710fe) (w 0x112445a870b100e 0x21fc19488c319aa 0x1563698c510a4e 0x16d4353898f12a9)))) (q (q (q (w 0xca462880551232 0x273c2988a3119aa 0x22fc369852710fe 0x285438040b3802a) (w 0x314402a8cb10bbe 0x33543e382c91366 0x5445f808710a2 0x149c43f89cf0da6)) (q (w 0x2ce05981db03ae 0x2ea12cc9cf04b1 0x15412c85df0512 0x230c00a88bf18a2) (w 0x149c43f89cf0da6 0xddc01f40558166 0xfe66a8393072a 0xdc4038d4309e9))) (q (q (w 0x26cc60e8ab70722 0x20a445b82910516 0x22d44288cd51126 0x1bf455380b38706) (w 0x24c43a88ccf0e9a 0x21c2248cd5116a 0x31844e08c1c84b3 0x56c06045278736)) (q (w 0x149c46184f7100e 0x13b412c887f058e 0x13445a87511262 0x112400a88bf19aa) (w 0xd5459984e88183 0x13b427b880702b6 0x335445a8c050ea2 0x110c20288c30892))))) (q (q (q (q (w 0x252439587c70122 0x2f1212cc8a30892 0x22d429387510bae 0x112445f8cd504b2) (w 0x149e53188ba84b3 0xa546948c1b07d9 0x96438a887f0d0e 0x24c4245841907c2)) (q (w 0x110c22288b50ea2 0x1cac06087c70122 0x252437e868b0e9a 0x22dc02688a3199e) (w 0x214400a8cd51126 0x2822060c449010e 0x2445b4425999aa 0xa2410c8275133a))) (q (q (w 0x5244b3821f0476 0x5445f804d1476 0xfb6043885100aa 0xb1c2dacd9304e9) (w 0xc7467645d78512 0x177c343c55f0736 0x333c3ca85d70d17 0x24ea346c6b3135e)) (q (w 0x16d2369c55f18a2 0x1b4c2ef82890176 0x22fc10f868d10fe 0x26bc1f688c3002a) (w 0x228c04388510d66 0x24405a45b58182 0x177c14480bb0f8e 0x22dc43f80bb8da6)))) (q (q (q (w 0x230c66a88931052 0x214435989af07da 0x22fc06088a3010e 0x1754343468d802a) (w 0x9dc4d685268d0f 0x364a293c4470782 0x177c1448527164a 0x1644202868d0d0e)) (q (w 0x1cac1f685b50b2e 0x1acc4a48795135e 0x15400a88bf199e 0x21c42888a30182) (w 0x289406d8ea080ab 0x7940f48a1305b6 0x1a9c04882ef04ee 0xb1c16185d70f8e))) (q (q (w 0x224c45b8289057a 0x230400a88bf19aa 0x1e243598941135e 0x1a2c04388510f5e) (w 0x30400a88bf1186 0x1546678795117a 0x303c19e43ed9146 0xe6c4e08dcb0436)) (q (w 0xd5a293cc610bbe 0x175c2dac21f04b2 0x1341f68527058e 0x26bc0608015117e) (w 0x228c02a86b31282 0x263a1f6c08710a2 0x30b4353452799aa 0x360445d89550ada)))))))) (q (q (q (q (q (q (q (w 0x177c2ee855f0b76 0x230400a88bf0a4e 0x195449a88bd0182 0x21fc043885100aa) (w 0x2ec461405587da 0x1acc1f6887f00aa 0x224c41488b71146 0x214400a88bf19aa)) (q (w 0x22d202ac0c1010e 0x16c43da40878cb6 0x2ee3c88bdf140e 0x135a02ac4cf00a9) (w 0x2f8c19c885119ce 0x22fc161839b0436 0x25044b040c1802a 0x3074330891f0eaa))) (q (q (w 0x2143f38cd5116a 0xa142ef844907db 0xe6c108821b0672 0x22fc35380c10586) (w 0x18844f140c1802a 0x1540ea85bb057a 0x2d7a267c015117e 0x193c2d884d789b6)) (q (w 0xb8c30b83550c9a 0x5445f84cf0182 0x38ea060c04d00aa 0x133e0eb82e309ae) (w 0x27b422a813707d9 0x26d445a803b0372 0x9c3e388a30a0a 0x25b45fd8ccd0146)))) (q (q (q (w 0x1a9c6818bcd047a 0x193407685b1099e 0x2da01dc8b90c9e 0x13a205bc3fd0372) (w 0x1bd405b43ed880e 0x30741f6815b02ba 0x11243098797082a 0xefc2b885df116a)) (q (w 0x22e466a85b90c92 0x8fc11e86150c0a 0x292430b8d03179a 0xec30b86a71a06) (w 0x13402a88b91366 0xee00a88bf0182 0x6240c581130285 0x22d47428cb0816f))) (q (q (w 0x13b422486130f8e 0x22e466a86511232 0x101e2fa8a7a87db 0x1f1c14486130bbd) (w 0x101a20accb1072a 0xfb42dc85b10c92 0x22fc30286151366 0x21fc4e78055002a)) (q (w 0x101e01d88510182 0x105645c8cd50829 0x177c3578cd90f8d 0x25bc45a85230892) (w 0xefc2b884150e0a 0x10cc27688b919aa 0x13f4428864d0c9e 0x22fc4e783290c9e))))) (q (q (q (q (w 0x101c060887f002a 0x3172203c03b0d4e 0x101c0eb82e3133a 0xec060804d00aa) (w 0x21444d983ec8077 0x210c74486050c2a 0x5445f803b0b76 0x21fc4e7804d00aa)) (q (w 0x3414461403b8182 0x2a52060c87f0076 0x230c0438cd50cf6 0xb3463186ce87db) (w 0x101e0f5897b062a 0x1b3435185b504f1 0x188445d81eb080e 0x3a243e38851011a))) (q (q (w 0x21c02a89030366 0x5445f803b1186 0x18d2203c31d009a 0x61c3518915183a) (w 0x324419e8a070282 0xe7c1cd831d080e 0xec461808719aa 0xfb2203c55f009a)) (q (w 0x32c21f6c87f0076 0x201c01b87c70cf6 0x230c0438cd507da 0x1c221f6c87f0076) (w 0x2d4457189e71ab2 0x311220acb491472 0x18c402b801d0c22 0x61c0c583170632)))) (q (q (q (w 0x1c0434f8993122a 0x22dc64884150dfa 0xcfc66a88931052 0x230c04380550bc6) (w 0x21fc2af804d0076 0x2a5440344159366 0x333c3e386fd006e 0x230c0438cd50ff6)) (q (w 0xfb420a44cf8076 0x2fc0c443ed9366 0x8fc3108574882b 0xfb44e98e89179a) (w 0x22fc01d8055080e 0x31f2203c04d002a 0x228c3e38d310812 0x25b433985850146))) (q (q (w 0x3b41ba863b0eda 0x181430880c10caa 0x87c489887f117a 0x271c11e823f184e) (w 0x224c41488b7179a 0x230c043805519aa 0x22fc0fd804d0076 0x306203821b002a)) (q (w 0x7ac19484cf0e39 0x230c04386b30dd2 0x22ec06088510076 0x21fc00a88bf0ade) (w 0x306203821b0736 0x9cc36889bb04b1 0xd5410f8a0503d6 0xb1c35382e306a6)))))) (q (q (q (q (q (w 0x178c1f68407857a 0x13400a88bf00aa 0xfb606082190512 0xadc43f89b30b41) (w 0x30414483ed13a6 0xec461808719aa 0x101a060c015117e 0x22fc02a85e30586)) (q (w 0x2144144804d002a 0x141c02a43ed871a 0x1bf43648ceb080f 0x75c0ed82c9007e) (w 0xa2401d88c3010e 0xfb443f838d10a2 0x304c33f8ea0807f 0xb2666a83590282))) (q (q (w 0x251436486fd1961 0x33540f582c9043e 0x22fc35787c70512 0x13400a803f10fe) (w 0xe34428840707da 0x1b344bd8958807f 0x34ec60982c984ee 0x7ac01f82cd05c6)) (q (w 0x21441f6887f080e 0x15445c8289071a 0xfe0268015117e 0xb3467381eb0591) (w 0x1bf43a680b28593 0x335466787511262 0x9a401d88c3010e 0x1f1c45a84491146)))) (q (q (q (w 0x22fc16485df052a 0x2ce01f80c1002a 0xc74164cd8b1921 0x5445f83150636) (w 0xe6c58486b2871b 0x2cc43f88c3010e 0x7ac01f803b059a 0x1f9c19389108167)) (q (w 0x1aca01bc0371146 0x21e01d88c3010e 0x1f1c14a8c1304ed 0xde4d781eb006e) (w 0xdc40389b31529 0xec4618cd510fe 0x34da01bc0870e0e 0x22fa1f6ccd5061e))) (q (q (w 0x2412164c0150592 0xb2448889030366 0xe3445183ed0632 0xb260f58015117e) (w 0xd6c10f808d04f1 0xdc16487c704b2 0x21c4d789410dd2 0x281405981eb009a)) (q (w 0x2f3201bc0550bc6 0x30462a805599a6 0x5445f803f0076 0x56026803710a2) (w 0x221a01bc337138d 0x12fc38a403b9592 0x23c4e6403f8976 0x11442268714810f))))) (q (q (q (q (w 0xe7410a8d7c8167 0x14c42ae40c1873e 0x13dc3a842598c42 0xacc66642c98cb6) (w 0xfb672b8948871b 0xbec50844078796 0x494102801304a6 0x62c093839501a2)) (q (w 0x81630387a68027 0x1e8217dc1eb1c39 0x2d9c58f44bf832a 0x4e0098390899f) (w 0x2aea26bc1a31199 0xfe42c34507939e 0x149e194886287f3 0x22022b8c02915b5))) (q (q (w 0x108c2d545b59b3a 0x17d64de83168baf 0x5040ad8e191d31 0x18564e78623116a) (w 0x2a0a33dc5f706a9 0x258c4f18c191c82 0x75410f825d04c2 0x1aca33fc8cb0c42)) (q (w 0x214c0f58687958a 0x193c08081171832 0x19fc1ab84dd0c2a 0x22d420282cd0bee) (w 0x19fe31088c90c46 0x45c18e818f05f5 0x8d44df80c110a6 0xd541a981410c2a)))) (q (q (q (w 0x23240ee81db0cfe 0xbee31188b50c42 0x18c425e84c519f5 0x1674326860510ae) (w 0x1e543b685851c82 0x27a44838ccf0caa 0x97413089e3119a 0x225412581d5043e)) (q (w 0x188c45a88c5105a 0x185646586211192 0x20244f481471d31 0xe6c0c781af057a) (w 0xcbc4de839d0fd2 0x295c720467f863a 0x23344838c0b0c62 0x2e32345c6211192))) (q (q (w 0x2dec429822903d6 0x19fc14482650d16 0x1e543be8623116a 0x232c31088c9199e) (w 0x214c0f58cae8d17 0x1acc374868b0d56 0x19fc202861503aa 0x22d431088c910d6)) (q (w 0xaf44f1468d8c46 0x273c60c89e90b76 0x1a34357c62103aa 0x45c18d42fb85f6) (w 0x1ba44e9827f03c6 0x1a3616c86b314be 0x1b2660c8c6113d1 0x189445a868d1195))))))) (q (q (q (q (q (q (w 0x76c2db886b0d92 0xe7a369c2fb119e 0x2204404839b1c86 0x7540ed836306da) (w 0x16142cc8bd08deb 0x78c13f88530452 0x1954374876d171e 0x1bd4468867f0d66)) (q (w 0x76c2db886b0da6 0x22d446588cf080a 0x1b4e17d86c90c4a 0x18c418e866d1379) (w 0x16146a085db0abe 0x333c32a87950eda 0x2aea336c21f1196 0xb6437a83490dda))) (q (q (w 0x181c3368e6110d6 0x97c30e896311a2 0x1b4c10f807104c2 0x233c20281db0d92) (w 0x1b2432a46d385f6 0x14ac10f85870eda 0x233c20286d31192 0x274a37ac8cb05f6)) (q (w 0x7541fc82290d56 0x1bd436488c90a56 0x232c20288cf0da6 0x2f44468470185f6) (w 0x16042f685990c0e 0xb3455d8a551436 0x1b24380886b06a6 0x1b4c464852b0dea)))) (q (q (q (w 0xbec467840503b6 0xab44e946d39196 0xfe42c082291c82 0x1bd655d8a551196) (w 0x2a3438484a71449 0x22d433f82d90e03 0x1bd429588c90c4a 0x21ac2028abb1436)) (q (w 0x187432688d10b6e 0x97436488cf04ca 0x76c46582fb0da6 0x286c30385ec85f7) (w 0x1b245e88abb11a2 0x178c0ed8353059a 0x23443038b748da7 0x187455d864d1436))) (q (q (w 0x1b4c43581db0d92 0x1b4e2f1826504ba 0x195449a8a191149 0x188c35788c9116a) (w 0x1b4e36988cf0c42 0x193433f870111a1 0x189416c861d116a 0x14ac2db88c910d6)) (q (w 0x2aec50d81db0bc6 0x233415e89bc8deb 0x15ec1668c0b062a 0x21ac0f5894506a6) (w 0x233c310868b1192 0x19f44c686e90dea 0x99414486550d66 0x232c42986d304ba))))) (q (q (q (q (w 0x1a2c35786c88d17 0xa244a88aa68d17 0x1a2c15582a91102 0x166460a88528d17) (w 0x23444b1864d04fe 0x29542f686050c0e 0x17c4d546d39436 0x8a45c48b910b0a)) (q (w 0x30f4346885306ba 0x1a2c125859904c2 0x78c55d8a55067e 0x1acc37482d912b2) (w 0x189445a85e30d92 0x1a36465852b1192 0x193437a8d0711a1 0x22d4088868d0c3a))) (q (q (w 0x1b4c29588c90c4a 0x25642fa81e30042 0x1ba455d81db05b2 0x232c34586c90d66) (w 0x23222fac8810bc6 0x1b4c45a852b0c4a 0x321c16c81e3022e 0x17d41cd831d171e)) (q (w 0x1b2455d86b30dd2 0x17d62f188cb0d16 0x21ac30ec5e30d09 0x11ac270468d8bea) (w 0x190c27685791202 0x2aec4dc8607190a 0x2b8c5ae88808da7 0x56c4048377022e)))) (q (q (q (w 0x2fdc17583550282 0x189445a866d0da6 0x2f4446886071196 0x39042c1466d8bc6) (w 0x19b446489e30a56 0x8d45e88abb14aa 0x1a3410f823904c2 0x178c2fa886b0d92)) (q (w 0xbec46581d503b6 0x6cc06342398d16 0xa5c47d87e91102 0x2e345138449010a) (w 0x214c0f58afd0d9e 0x385425489d685f7 0x1e645d081cd03ce 0x24d46e486ed0dd2))) (q (q (w 0x2aec3598afd082e 0x21ac30a8cab0cfe 0x87c12f82fb046a 0x231441688950496) (w 0x188c45a86af0d16 0x188448388cb1192 0x229212fc239119e 0x195449a82fb9882)) (q (w 0x97c35585f590a6 0x22d4357868b03aa 0x188448388c90c46 0x248212fc239119e) (w 0x8d4302886b0cfe 0x23442fa86ab12c6 0x1a2c0ea890704be 0x232431188b50d5e)))))) (q (q (q (q (q (w 0x97e11c88cf0c42 0x256418a8e331101 0x19aa2fac353059a 0x19cc06a811900b6) (w 0xc6418a86cf0b0a 0x21ac33f822912b6 0x1ba417d85650bea 0x1acc3d18a55126a)) (q (w 0x7ac6678abb0caa 0x98446886ab10a6 0x23344f185bb0b32 0x1abc46488b504be) (w 0x8e446786210c46 0x20b444a824b03aa 0x46634588cb118a 0x9ca11cc2d91355))) (q (q (w 0xf5c2ae425f852e 0xbee19787b684e7 0x321a1ebc9811bc5 0xd4a2fac4af1336) (w 0x17f4299864d0b12 0x216a2f9c6210be6 0x11d22fecc871332 0x185625784b10906)) (q (w 0xc941af8b070311 0x24344a08113063e 0x273c35989e70b42 0xd74339466d8706) (w 0x19fe0c28c7d0696 0x2b8c38487a51a59 0x1acc34089270cfe 0x175a33fc383139e)))) (q (q (q (w 0x26c33f468b84ae 0x19b41af8325012a 0x333c37e8393072a 0x10aa336c383139e) (w 0x1bcc5f34425884a 0x2f0a215c00902ba 0x31c2346c2bd0586 0x11409d46af8a0a)) (q (w 0x1b4e0d68c0c8d93 0x329a143c28713a5 0x83c4a146f3843e 0x302107c23f0506) (w 0x29d237ac39d05fe 0x100609a81390802 0x111a0bac15302e9 0xc9c18c4701813e))) (q (q (w 0x45c72c8ada8e07 0x52e42c814a8e17 0x3a2a38ec2ad0f3d 0x1e3425647978a56) (w 0x23240ce87ee8f1b 0x36740cd87e88f43 0x1ed64ed88c88337 0x1cfc5478c290959)) (q (w 0x273c4a447c78f5e 0x130e26188cc8fcf 0x23323fdce0b118d 0x6d2414ca651896) (w 0x8fc2c848438a6e 0x1d3e330874e90a3 0x39ba429c1090315 0x198443540bf817e))))) (q (q (q (q (w 0x3222045c08b1147 0x381245ac211140e 0x2aa245bc3531756 0x23442943d787ae) (w 0x39bc3dc87d9100e 0x1f22403c18b193a 0x1e5c44648538cc2 0x1e5e4e78889110e)) (q (w 0x148245cc5011635 0xae42ef48bb8982 0xed423b8b729187 0x41c69b88ac88ef) (w 0x240e22588ac91f7 0x1b22488c3cb1159 0x151c24b4913823a 0x151e6fe8e18892f))) (q (q (w 0x384440081930f81 0x24ee32d8bb49243 0x32da42dc65d10b5 0x19941f746678cce) (w 0x259e32b8a7e87df 0x52a4b6c6631a51 0xef423b414b988e 0x11de4e18bfc877b)) (q (w 0x1b024bec1a112f9 0x14f428446c1837e 0x2ee0ed80ba8a13 0x375a2fec65d0bf9) (w 0x196c55e465d8cb2 0x24fe32f893e9303 0x39da025c3b50095 0x6b409949998752)))) (q (q (q (w 0x7ce15981f28267 0x2c824cdc3a918e9 0x6b41dd46698cd2 0x246633189188777) (w 0x206a4a9c23f12a5 0x273c1c946638cc6 0x1a7c37e881b8706 0x197c6e4499d8316)) (q (w 0x81632b82049347 0x37024d9ce271b05 0x119c02546658cca 0xeee0ac83ba8097) (w 0x1eb2233c9cf1c71 0xcdc00347ad83b6 0x27c4e949bf8672 0x19ee33d8602939b))) (q (q (w 0xd5432785f317e5 0x276e260874e93ab 0x110a4f0c15d039d 0x746224a098fbe) (w 0x32bc568836f00ae 0x1ba41c88adb0f02 0xb7a507c7071282 0x6bc0604a11821a)) (q (w 0xdac5c04a15985e 0x1ab436c82a69493 0x1b664e187fc8d5b 0x1ff64988c39151d) (w 0x6466cf81910fd1 0x1c2252bce050f3d 0x298e3f4832f020e 0x13a532c21b0675))))))))) (q (q (q (q (q (q (q (q (w 0x29be09d81390366 0x1aaa539c1af1361 0x41c5714237846e 0x11543a84a758fd2) (w 0x242c3184a7f8342 0x242e3d78915125a 0x27a446689071679 0x2a26194888a9507)) (q (w 0x29ae3288a6b0735 0x16e430983f108d1 0x31b2234c5db0bbe 0x22b2545c1d5138a) (w 0x62404f826d0b06 0x2aec4a48a551376 0x416082890e9527 0x312a487c32910b5))) (q (q (w 0x110a55ec4431772 0x39cc0c4476f8ede 0x2b1608d8b789587 0x1f2257cc91d1c41) (w 0x46c0784b079cbe 0x2c263d9850881e3 0x12aa38ec2b30e39 0x114c6db44ab8796)) (q (w 0x13aa585c5d30b9e 0x365258ac4e7173a 0x25fa58dcca1185e 0x125c2cb497f86c6) (w 0xb6447c44978b1e 0xd361a6834f06c6 0x2cc2590cda3115d 0x147a598c49d10b2)))) (q (q (q (w 0x222a599c5211b36 0x114c43a4b359bea 0x2d7e6528cae967b 0x148448f844f19b5) (w 0x2d2c12b867296cf 0xe4c1c882030c8e 0x17412686c08727 0x5b25b4c34b0692)) (q (w 0x1a4c33c80f504aa 0x13e207ac3b10e2a 0x3e40ba416d8846 0x95610f8c7682eb) (w 0x221a349ca391111 0x2c9e4e7888b164e 0x2dae32a8973088d 0x2dd61e5852b1591))) (q (q (w 0xc1609e8305026d 0x321a5bcc5bb14c1 0x2b76351897b15ba 0x1a425bdc9a70319) (w 0xf407b83d30e22 0x494093848905ea 0x2ac435180dd0d2a 0x49a01ec4c70316)) (q (w 0xf435180190d2a 0x131c083884f0316 0x29dc2a84019865e 0x3de19787d8807b) (w 0xd541ab82e30181 0x4460888cb885eb 0x1cec4c985e90959 0x105c20f858087a7))))) (q (q (q (q (w 0x82c0ff85528913 0x21cc2958870898f 0x1c4626089308d23 0x124253bc2291289) (w 0x1cac22343e987d2 0x1ebc2bf8d2a8923 0xf2c4c884470d9e 0x273c5ea8b6a9323)) (q (w 0x2dae36282329563 0x2ea45c0c62310fd 0x2e760c486a512e6 0x273c27084ed1175) (w 0x2ed4235870a976b 0x28c4e98513080a 0x1d345ce84550f82 0x624352869f12e6))) (q (q (w 0x21f4443887f010a 0x2e7631086231be6 0x1d340c584a70a41 0x111c39687251282) (w 0x13ac272840509da 0x2e740a0870b08d6 0x21f443f89cf010a 0x220431086231be6)) (q (w 0x273c3a18948894f 0x2ea418e8b5e973b 0x12bc25c851d027a 0x274c5ce811703d6) (w 0x66c051887d1be6 0x129c0c7888112a2 0x1884443862310fe 0x129e042802f004e)))) (q (q (q (w 0x2d7e03381551045 0x2ac25cec957167d 0x13ac202887d010a 0x2d7e2538b5f176b) (w 0x112c28e89a5007d 0x1cac3a18ba90956 0x21f435989491282 0x21ec44189cf010a)) (q (w 0x208c44080511042 0x129c5af846b08fe 0x1c2a028c54b094a 0x13ac2358df31c32) (w 0x152c252808500d6 0x11fc5da49a580a2 0x129425389a51046 0x273c05f44a58a96))) (q (q (w 0x20040428e1910c6 0x1294033882302ba 0x221a028c4a700a2 0x1465c080510c42) (w 0x60422283e10a3d 0x25243a8897312de 0x29f2033c44f0caa 0x155c4c884050a52)) (q (w 0x188c5eb887f1562 0x152c32a893510fa 0x273c367821f03d6 0x56c70c8a92817f) (w 0x15f443183570282 0x165c444852b0452 0x28c444689ad080a 0x1b3c10f80bf0a96)))))) (q (q (q (q (q (w 0x158453644a5939e 0x2cd444044a78abe 0x18bc28c88809047 0x28ec44782050c0e) (w 0x22242c885991046 0x110c22484a71b02 0xa244468a31094a 0x1b3c4d680bf043e)) (q (w 0x195449a897310fa 0x152c4e78ccf0f2a 0x2fe3128887177a 0x6a622a81a91261) (w 0x2d2252ce910ba5 0x4da14ac295011a 0xddc4074495892a 0x267c52b44a791da))) (q (q (w 0x24fc6ff89069047 0x135c4e78297094a 0xa5614a86b2894b 0x21fe1ca828904cd) (w 0x204133843302f5 0x10ce24d849484cf 0x325a24ac4370b09 0x31124c8c2971d2a)) (q (w 0x339463749a580be 0xccc31687b094db 0x11ac51247b18662 0x147c2e3820494fb) (w 0x200228fcccf0e9a 0x171c3218a5b1ba2 0x17143fc880b1876 0x2ae2549c20b063a)))) (q (q (q (w 0x2ac632185d105ee 0x16a45a182f119fd 0x335c5498ab10b36 0x18bc105856719b6) (w 0x200c3fc880b10ae 0x1df407b84ef0c0e 0x1e2466787a30f2a 0x339207bc65f0f5e)) (q (w 0x336c5888ab10b52 0x1e8c07b84cd0a32 0x202c667877d0f2a 0x181c32f88030ff2) (w 0x1ffc1b58ce481ef 0xc5a105c7f91016 0x19e41798a251a2a 0x14b4250883704a6))) (q (q (w 0x1ebc3748789034a 0x18c463785690d66 0x1d643998ccf0f2a 0x146466d8cd71056) (w 0x3dc54684c1099a 0x1fe440584ef09e6 0x2024303865f1006 0x2d0c1798cfe81ef)) (q (w 0x197c3188c6f0ad2 0xdf228cc5a90c0e 0x1ec417b820b067e 0x1c5438986f90a32) (w 0x1e8c3c485a90b4e 0x1ebc64282050efa 0x200c3fc880b199e 0x1e54303865d0cbe))))) (q (q (q (q (w 0x197c26484cd199e 0x2c62105c0f71012 0x3dc1058ccf0a3e 0x3de303865f1012) (w 0x253c4a28d1d19b9 0x1b3c0f0420b8452 0x19cc0e6870d1a3a 0x3324105828f0526)) (q (w 0x112451541e18452 0x311c01b81c48417 0x146651387e886fb 0x62c0c380890f49) (w 0x8fc63f8c548a3f 0x1a9420285928b4f 0x22c46328ad7010e 0x5040ad88150326))) (q (q (w 0xad45e0823f06ae 0x19641c18c550512 0x272a043c8f511f2 0x139427584ed080a) (w 0x3ac45888cf0cc2 0x28122c9c7d501de 0x28541ab46599176 0x6cc5b28b828cbb)) (q (w 0x1be46dc82ec8df3 0x36e407342ed8366 0x27c4b088ce81cf 0xc5c37389bb1162) (w 0x1fd408380e7063a 0x1be6732884e81cf 0x1be2401c5171161 0x1fd4073818f065e)))) (q (q (q (w 0xb84071859305da 0x39e166885f01d2 0xd5c10f8e6502d5 0x164e33088ce85db) (w 0x63c1cd828905d9 0xbfc42f8107073a 0x24ea176c0e705d6 0x198440146f98982)) (q (w 0xa3433948038052 0x87c13c827503ca 0x6240a2835718fa 0x200c35989af1282) (w 0x198446f889f1082 0x1f5404688150052 0x233c1ce81b3035e 0xbbc42f82ed0fea))) (q (q (w 0x39e07382eb05fe 0x1acc4a08e650311 0x217c33080290282 0x1aca073c8cf01ce) (w 0x1962146c9410cbe 0x13b446789450cc2 0xe6c50b818f0512 0x270410f8c5d073a)) (q (w 0x39c42f835318c2 0x1a7c3a686a5131a 0x23e432b86b285db 0x250414688f505da) (w 0x2d945c1839c851b 0x64c74142ed8366 0x64c17687d48327 0x20520c9c28d10be))))))) (q (q (q (q (q (q (w 0x64e073819309b2 0x64c146c14106a9 0x41c4f340e781ce 0x64e2c980e70fea) (w 0x64c3fa819d119d 0x39e42f8e6501ce 0x279a0c9c68d0741 0x27c3308107033a)) (q (w 0x10641f0882a85db 0x2ee46038e690916 0x164e04f84530cca 0x24146178b830325) (w 0x20540d7859311ea 0x44c0c48e6f0f4a 0x279c4dd872b12de 0xbb43fa80291292))) (q (q (w 0x227c4208661013e 0x217c073887711be 0x121c23a40e7919e 0xbb62608a048327) (w 0x22c2073c0e71161 0x251c382896f07de 0x223419a81ab10be 0x2c221f7c4d101ce)) (q (w 0x94c24783e70896 0x24b4500893105fa 0x21045728b450b42 0xcd40d589cf113e) (w 0x22c43fa84d1111a 0x233c07387f507de 0x1acc73280b48357 0x237c44f8841052e)))) (q (q (q (w 0x223401489cf10be 0x15c4460433581ce 0xa244708133123a 0x2104359889f016a) (w 0x27c0c4814111be 0x11240d589bb10be 0x148427688b11262 0x273c4a4896f119e)) (q (w 0x4ce073888d0052 0xcc03e804b1785 0x119406480cb077e 0xce0d688e10082) (w 0xefc5e185bd0869 0x32c0358049008e 0xcc39b8077018e 0x5e407c80ff01fa))) (q (q (w 0x148422484ed0266 0x23d446788e11262 0x2d4144896f066a 0x237c42086b3113e) (w 0x22c404f81890282 0x26ec446802910be 0x6b407389cf1292 0x99c5e1404b8356)) (q (w 0x1a40248047077e 0x1cdc03b80c70196 0x3fc07e86130066 0xce0d688e101f2) (w 0x12e401986d31c11 0x6ac47081ad0096 0x145c081833511ea 0x1acc44f80b50512))))) (q (q (q (q (w 0x6240a088df1082 0xa442f88b1013e 0x273c4a489bb111a 0xdbc03a403381ce) (w 0x13d45a8868901e6 0x50c33a866b0e2a 0x110c1ef80230896 0x34c145809f0e02)) (q (w 0x123407a404b828a 0x1d65a583770c8a 0x7ac13c857f0aad 0x388c61288f111d6) (w 0x10dc03a88f9136a 0x2a3c3a880670896 0x12c20284e709da 0x5040698033102a))) (q (q (w 0x2d40c482890522 0x1bf4458809f0a2e 0x1cac3ae898d1372 0x333c359869d1376) (w 0x25243d786551576 0x238446f889f1082 0x233c09189cf10be 0x6ac073888d0052)) (q (w 0xce19a88f5014e 0x12e1e584c1095d 0x237c44f88410529 0x223401489cf10be) (w 0xce01987d501ce 0x8fc5fa88b70b6d 0xa1470d81ba80cf 0xd4017894280eb)))) (q (q (q (w 0xb7c04a883a806b 0x347c18a88b105e6 0x2b8c0c48113021a 0x1ba44a0889f1082) (w 0x114c16440c98d66 0x3ce7118e5281cf 0x174a07acb2308ed 0xadc5cb4123989a)) (q (w 0x4ce019888d1782 0x29b20d5c4ed0cc5 0x167432587150c0a 0x13342e685990b3e) (w 0x237c44f8841189a 0x333c3be87af122a 0x24c43a8848b09da 0x6ee47580290cc2))) (q (q (w 0x6ec133c54b05d9 0x23c433080291262 0x2bf41338c4c8377 0x24c447881bb11f2) (w 0x21da0ddc6610052 0x94c62a81cd06ce 0x210410385c90c86 0x2d0a176c03311be)) (q (w 0x21c43b8cbd059e 0x18fc2d4890d111a 0x9a444f88410ba2 0x333c3be80290066) (w 0x15dc2e28abb0dda 0x18a4176433591f2 0x122c66787a3066a 0x335c36281bb1262)))))) (q (q (q (q (q (w 0x19840148751113e 0x32f2176c8f911be 0x9a40438877059e 0x21da043c5770066) (w 0x2b941788cbd18aa 0xa41348087111a 0xcc2bb8abb0dda 0x21c5888678810f)) (q (w 0x174c31f82570c72 0x336c36282ed0b9a 0x237c44f884119ae 0x333c3be87af122a) (w 0x171433080290ea2 0x24c426688f90376 0x2812043c6610052 0x1df446f889f12d6))) (q (q (w 0x130431b8577199e 0x122c0dd8087099a 0xa433089310ea2 0x19840148710810f) (w 0x3a3c42d88768377 0xbb619480290066 0x223419ac1af1cf9 0x1fd429a8bff05da)) (q (w 0xcc164881509a2 0xa44988ccf0dfa 0x230404388f50cc2 0x285c47c41bb8376) (w 0xa43a884ed0376 0x6ee04388f50cc2 0x18c21f7c9c70065 0xfbc44683291482)))) (q (q (q (w 0x376c4ac43ef8abe 0x160c2c2854f0832 0x21dc1a08958886b 0x87c13f8bcd03c6) (w 0x193c3028631086a 0xca4553839104a6 0xa4019889f1082 0x1bf43d7897b122a)) (q (w 0x13b432a876d199e 0x10d41cd888c886b 0x24541f785db0b32 0x1d4424584ed0f5e) (w 0x21c47a81bb11e2 0xfbe01486611262 0x2e0c4468a5d0869 0x99c5018bdd07de))) (q (q (w 0xcc3a8848b09da 0x21c47a81bb11e2 0x13443fa84c11182 0x21e01486611262) (w 0x6ee26086251181 0x37a21f7ca5b0ab1 0x284418a4435835e 0xca470a81e710b6)) (q (w 0x237c4208b4907de 0x1bf43d7897b0052 0x29cc19a4559999e 0x6ec4758559111a) (w 0x1fd466b8cdb0dba 0xb2440a84d1099a 0x237c44f808711f2 0xa43a889310066))))) (q (q (q (q (w 0xa44c780878cc2 0x23d413381228377 0xcc0dd888d056e 0x19844988ccf0efa) (w 0x21e04382890052 0x1aaa091c029154d 0x125445841bb84f6 0x15540dd8283043e)) (q (w 0xcc109855b11d6 0x17742cc86550eda 0x399c47a85df0abe 0x112433087af0eba) (w 0x10dc45841bb810e 0x15546b18a048427 0x9fc10f85850426 0x1db448a80330376))) (q (q (w 0x23c42ee85990caa 0x23d42ef855f0292 0x19843d7875d1cce 0x48c14480870892) (w 0x132417e89868377 0x2804318825307ca 0x1bf43d789150722 0x105c1948267999e)) (q (w 0x7f413f821f0b0a 0x23c42af81bb03c6 0x17740a485df0b32 0x227c4208e6711ea) (w 0x1db4014803311be 0x21c22486610caa 0x1a620a4c1230512 0xca40898a9510b6)))) (q (q (q (w 0x17c014889f1082 0x111c066818913ce 0x28405188b10e6e 0x333c37e80290066) (w 0x25244dd865512e6 0x2140a488f90cc2 0x1c4c2648a8e8377 0x117c22d81cd19ae)) (q (w 0x1bf45a4896d0536 0x2c14064427b999e 0x256442d839110ee 0x6ec14281e30652) (w 0xcc14487af12f6 0x9ec3ea8ccf0dfa 0x21c091814911f2 0x227c46f80290cc2))) (q (q (w 0x1645df40c99082 0x18ec58285850312 0x256418c8113021a 0xa9410381fd0c62) (w 0x216c1c8887704a6 0x2104176832911e2 0xcc13488df113e 0x1db43d7897b122a)) (q (w 0x2d244a489bb0caa 0x84c66786fd0052 0x21042e2827b0192 0x198401488df113e) (w 0x52447c8123010e 0x2802064c0871cda 0xdc18e87f509a2 0xcc2dd8bc30736)))))))) (q (q (q (q (q (w 0x177c2af85dd0cc2 0x1124064888d0266 0x353c5a24123810e 0x223401481b30362) (w 0x48c47c8b1d0192 0x22c422988f51b8a 0xa604380c9111a 0x2146c589610fe9)) (q (w 0x177c0148c270436 0x22c46e2845311ea 0x19844a489bb0066 0x32444681330892) (w 0xd0c3844029810e 0xe0c4e78ae315ca 0x21e39c86148067 0x233a064c5d50f35))) (q (q (w 0x101454c40298052 0x37f4282846b09ce 0xb5423785f08247 0x1dcc3ba866b0e1e) (w 0x81c2e485af0ef2 0xf8c02d801f04ae 0x26bc61b8279171a 0x286c32a89350d66)) (q (w 0x14ac1fc841b1576 0x5940b18a668267 0x58e30384a08293 0x5962cf82250b05) (w 0x6ee318838b0ba5 0x1fa2109c6210051 0x8a45c3427b8346 0xb3c16b81e085ab)))) (q (q (q (w 0xb544d7876d05b2 0xa20f0c6b30caa 0x2b845c542cf8c46 0x1e0a176c2d90472) (w 0xe7c32783070582 0xcd60c7850515da 0xa418e86071215 0x63c3118625073a)) (q (w 0x1fcc3f487f70cb6 0x1fa419a827b0fc6 0x9ec3f1818f163a 0x9ee3f48d9f1942) (w 0x85a19ac2f70ce5 0x2c210bc77d0e9a 0x7ca058ce83011a 0x1eb419e8b1f0c4a))) (q (q (w 0x2f44fa41f38a62 0xc1c19e821b0bbe 0xd441cd839f13aa 0x27a42164437979a) (w 0x324421b8141010a 0xb345d744378c46 0xe7c0c78623002a 0x10dc1aa839b063a)) (q (w 0x185c4ea4437810a 0x22d410883510db2 0x10dc142445b9386 0xe6c0808bcd08b6) (w 0x18dc08089c5086f 0x185c5f8445b8736 0xabc15486d916c2 0x2d6222dc45b056e))))) (q (q (w 0x12e4561445f82be 0x233454e878088df 0x20a409d89e908de 0x250c0428027036a) (w 0x117c0e4803503ea 0x2dbc18080671462 0x8fc0a0816f06a6 0x193c516859916b2)) (q (w 0xa2422d80150c9a 0x2fbc1cb818f056a 0x19e15b82af0db2 0x5422fc9e91d31) (w 0xd540a08bef031e 0x1b6403382b70606 0x67855e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,239478555724340992991440336951216474191485872852090890),(10,1753174),(12,2069021204715979103684770658394126),(20,1982578),(24,126455515504783),(25,292766415130460182),(26,1058448728514551943),(27,1085473625216508057),(29,108207347222536474969292864),(30,59485062437019639940397353020015870024),(31,123314123386405015691821122),(37,12618036870511105531926),(38,14362820694),(40,133603548848192),(41,1445718706331541530),(42,76171219020335034714685615),(49,6494024117452704669832),(51,76472454166386387287662764),(58,72844237739893265418879118),(60,6383294111765882896523),(67,123323051687096784127180818),(69,1053944579064078379),(87,673512227711312025688995889160),(88,91284451760714186305568785),(89,123314603015258981840576578),(90,71947061667895796566125446952206467086),(91,123623216890462264229077006),(92,157240564826126),(93,9335137971623983227054),(95,118210385412143),(96,1026926829993549984),(100,8892398124748231794858),(103,309515236545801054768156917789),(104,86448526675474819022266387),(111,534854176828936409132123234440),(112,134700644655253),(115,4612194978516896579613),(118,1099011912291967123),(120,64987511238522682488291475),(121,1139543212648333488),(122,139104396083376),(123,702630269064978460),(125,64383048328715367900954771),(128,106115422871725),(130,8855121772899199582240),(136,1396163717200396307),(140,15704891488),(145,61484137663773996925431986227134291995),(148,6678442016945235763340),(153,11693395901397533929811390012770551132068507861026),(161,15089733908563463725062),(164,14020088509196813967387),(165,132505983983792),(168,34457485285851971472023562),(177,563013182924087356),(178,13355951674954057474093),(180,1085473625216540847),(181,1771099123350495215630),(182,269901155251897008759276847132),(184,37887480728195765903539943364824760456),(185,121508115734677),(186,6899802945829683224716),(195,157232310468630),(196,157232310468622),(197,157232310435854),(198,157231907782670),(200,10470228001),(201,1522281003132542994),(204,85772108693537),(205,12886147105),(210,111838108835827811588161620),(211,1080949679992610849),(212,4722803380417313579025),(213,1139461838921539640),(221,7627097173531848500543664312295457),(226,8412526042313250930856),(227,94018043199622),(228,98416089710726),(229,1022419930287661190),(230,14905419600110310195234),(231,92918531571846),(232,9298240006262598221958),(233,815237854619844742),(240,2596457948433337617075271555735586),(247,10847144907794660253702),(249,5132048863433570426804413509525656),(251,126455112851590),(252,1139540460647653546),(258,68727195140188),(260,9335137998015013806255),(261,132498466873425),(262,133055068405939),(263,1058448728514699406),(265,1892466),(267,1020139061652119414769252040721),(279,10994520702001000833034),(280,10994736874783114616842),(281,10994736881380184383498),(283,8671005639326553186472),(284,576523978181787674),(288,129207784300683),(290,8707921672960638042284),(291,1053937981860438154),(292,8633913992795529773222),(298,129758143275051),(300,1053969871657287846),(303,11142342363015744405542),(307,11693172873526612238920480740820278246354452758560),(313,8560329705973458714759),(317,118207700803608),(320,792729752825872427),(323,93469629595694),(326,12550815771),(330,316942875637810693649788567569),(337,139104463192249),(338,2271877479334687806636249575604240),(356,563003285104230429),(359,1761394),(362,2596457946619690480110059634679842),(367,11289920815357093109778),(371,102266662445202),(372,133053390684339),(373,133052988022930),(374,8117143916963898548266),(378,8966144546653305307290),(381,83572547854352),(386,7969808679346279465096),(410,117269494126184688160931874),(422,94909975088668387739779098),(446,72844901867723612891709593),(447,2515266397298923014271456770277404),(454,1085463728806281351),(457,528181378281784302400333540721769660563488),(465,14020088509202183315548),(472,14794739153262386675778),(475,16175112385),(476,8929278091646307811466),(477,72846193135295276053045387),(478,139102651064474),(482,555396320233986056471815483610283811291146),(487,16443408563),(488,12027664488512367419398),(489,124825907931286051821649942),(491,4611951758295341178902),(500,136128400686889749762659555718424179056646),(502,576509136654090262),(503,1012673642373805147128011702304),(505,7416487435122425118868),(506,121509659500722),(508,576519582752784426),(512,564567458592767445992035500180),(515,4722830402015615115286),(517,1486230763086635018),(518,1486246156249423882),(519,139103993348301),(522,70370891874318),(528,139102986379445),(530,7564079388915934544008),(531,14094540954),(533,15705006227),(534,70370489188366),(535,9298244509318241452204),(536,435806883542358030672054009992),(537,7859263322892843270280),(538,869290946692620441),(539,76473524077542662374547608),(543,1504246261309063238),(544,12322785372643846045710),(545,1504246261309063182),(546,1504246261309030414),(547,1504245711217672206),(555,100949475365900790123339790),(557,1139544309341053103),(559,131947234066458),(562,72845344589573134576918664),(563,1035933471706832938),(564,76473450466229295408275632),(569,1522263958689046546),(570,1522279351851835410),(571,16980476104),(580,1630361895557537869),(584,1932087675817869326),(585,53330676514872),(587,1058470170803470504),(593,9298239962829606625341),(594,72544035543886770158821409),(595,9298194926832661831741),(597,12618036865563303231567),(598,1540279456911474710),(599,1540279456911376406),(600,1540278906820018198),(607,11806492703664504242205),(609,1080981568514555993),(611,1612345298024603689),(613,508942495779250208),(615,9335142504363957100716),(619,131948912058401),(620,12550815901),(634,123314123386407213708361757),(636,247617025508219547944967749660),(643,3408064),(644,277330306866150144393750085666),(646,38689205287875036433350678),(647,12322861933837510909966),(648,1139542662824951925),(649,12322888959833657655343),(650,396364600662294554),(651,576504186167099414),(652,5608386716341054922790),(655,963203791195364248659031146513),(656,12987084341976316444704),(657,12987084341976316379168),(658,1139532212565377168),(659,105565598990393),(662,194620672491619),(663,194621209395299),(664,16242262243),(665,15705358563),(666,1859799),(667,139100771696797),(674,16175112400),(675,1139526167331815457),(693,13282160193960348811304),(697,131957033582792),(698,76171219020333934464827560),(720,576496490189815840),(722,102815746990219),(723,9298240006267967332527),(725,277331515939561726010775109666),(726,307042076882487431396084695084),(729,132506923581645),(730,105563317338145),(731,133053457793194),(735,1080994218401956012),(736,106114684551225),(737,9298240006267967209642),(747,277331515939638287204440408098),(752,9335137996364538454189),(756,11437508310083813441558),(761,139104530227387),(762,34759864332729216101974038),(764,1089992070465749194),(766,37783174906860530036899862),(768,76171292834334577591214234),(777,1085492868750647441),(778,103375628089502813068115986),(781,2535581005131877314506286954930210),(782,102815948423283),(783,134706416484532),(800,4237315833064222388369022851401518292576829506),(810,3473536),(814,8412584595154512593049),(818,508960090113040416),(819,11806425149670160719904),(820,4169401058205087760416),(821,14351864145614343323654),(822,247611886577276428050279710752),(823,14499438098204019736582),(824,14647012050793696149510),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,8966135548799899549850),(830,3481969),(831,136123914217843325402955460236762236928006),(832,3547451),(833,21270163233633991685543990853955502112),(834,133053457735850),(835,70372099932182),(837,277331515939638287204775952418),(839,3514641),(840,8634112156672665083962),(841,96722699510158334359896096),(842,3449113),(843,3514649),(844,163425615864559321056148537350),(845,188022327369750),(847,3383583),(851,963869287847886934),(852,11585037196439035723823),(853,1035924683063902376),(854,2271877482961575959455378239143952),(855,139101778436253),(856,14499591248083033849922),(857,3539072),(858,869293694867210286),(859,3186983),(862,3350823),(863,247605539200129040543652315146),(864,262473513392659557448776220682),(865,562985691509030944),(867,3350827),(868,65289410679054060817121415),(871,576517380306714638),(873,65289410557456870878118033),(875,1139540462862491827),(876,1139513522142937256),(877,106114483167377),(879,9335137971074227364009),(881,106114617385105),(884,3547447),(885,3383611),(886,3416379),(888,206715971444761),(889,51684530623402246461054990),(890,1026926829926441120),(892,12987070831177098330141),(893,1035908187906162790),(896,1504245711217672239),(897,1396151621163098134),(899,3547457),(900,70372502683670),(901,391858252255854606),(902,3187043),(904,576514084456497184),(905,14942313105852063088706),(906,15052993570294320398402),(907,3318091),(910,8892357563211104788655),(912,3318099),(914,3383631),(916,93702893078760104319565851),(917,3514703),(921,3187027),(925,3383639),(927,3449175),(929,3514711),(931,307039356319737415769300418588),(933,1080944184179867760),(935,4280081524847911829536),(937,810742502202245148),(939,1053941280395296874),(942,3449191),(943,4722848400468722704410),(949,2973999),(950,3481963),(951,1634850650502807566),(956,307042983687456028022492430370),(957,130307833077937),(959,129205167038618),(960,157236001505306),(962,3383667),(963,287236849531992808751834193962),(964,3449203),(966,35063091916325800731099158),(968,139104060121269),(969,70374650470470),(971,73148646198845036336513074),(972,14942313108601580388418),(974,1139543758712709291),(975,1026919683100868776),(976,126454038577185),(978,14351864159359312551942),(979,576529479565672540),(980,508960090381549647),(981,132502963200105),(982,1139543759182569645),(983,3440768),(984,34714767393885933500563570483212995619966648000546),(985,259998541189180248672323338274),(986,1053968764360220768),(989,13577366650333038387277),(990,13577366650333038239821),(995,46548366858543641076695062),(998,58337017233056073467568161),(1006,106115221422129),(1007,14765211723),(1011,3506368),(1021,15369502753),(1022,76168082668461356982403104),(1027,5801299041201998564864136048803854),(1036,8929278094948869767372),(1037,1441187618913386528),(1039,837768498281513018),(1041,1139531664017686696),(1043,80273610948686),(1044,16107307089),(1045,14315123807345938333762),(1047,1844890605994411081750),(1049,125903880405126),(1051,563012083009585200),(1055,576524529816977433),(1057,9334894770095668789392),(1059,1135006073687965820),(1060,125359158263965),(1061,9298240006267967611082),(1063,252229069071130638),(1064,1062978719843836079),(1065,9664733200),(1066,13651113095329265180691),(1067,63779258556504),(1068,125359158403281),(1069,11806479192865622130720),(1070,133605428011155),(1072,11806479192865622065184),(1076,117660227149882),(1079,53332488675408),(1087,6490955433159391457044966790332448),(1105,12483305530),(1115,1139522318705795242),(1116,16980517069),(1117,12987084341976316436512),(1121,1085495067505189009),(1130,1035926881885814886),(1138,9298248983227028275317),(1149,10552591510751938871321),(1150,12322934001327489499206),(1151,196819561537571),(1152,576524531696156754),(1153,1053900593431191629),(1154,132504104575136),(1155,126451421356128),(1156,126454038577241),(1158,576496490458251296),(1159,1441220604597854240),(1160,1053900593833893959),(1161,65289927264466360981422215),(1162,3449209),(1163,3088705),(1164,72846488431796697214418976),(1165,1693417239149862968),(1166,1026940026482163865),(1167,12987084341976047943712),(1168,105563586428961),(1169,1693417239149863000),(1170,2892063),(1171,247607957310045204831870730246),(1172,3088695),(1173,576493741612089370),(1174,70376529526840),(1175,9335142504363957051564),(1177,8855473062466563088465),(1178,3481959),(1179,4722884455657577693222),(1180,157785757515814),(1181,12987070831177165439005),(1182,1026940026280878283),(1183,62129319837744),(1184,3547423),(1185,1058448728514674830),(1186,1360143715536330794),(1187,11806425149669892284448),(1188,3506304),(1189,1734183115005916004366),(1190,8855301932278463569979),(1191,11142315338119512449038),(1192,12886081569),(1193,76473487395723697643184299),(1194,1085494517749383337),(1195,1094477525801844870),(1196,170428664791078),(1197,1711436585125765173),(1198,8892375605098747134086),(1199,1771099123350495248398),(1200,157236672536590),(1201,139104596893867),(1202,37782510824073876493189162),(1203,13872514556610761654297),(1204,1139543212648317130),(1205,500916249433730844048614312445708524388418),(1206,1441187617638187025),(1207,3514721),(1208,2892097),(1209,3481935),(1210,11437247061719987216406),(1211,1085473625417785504),(1212,1508731716511252494),(1213,3449143),(1214,4722803382616336842769),(1215,316950432973831394360954322976),(1216,563003285641101341),(1217,124806650757288),(1218,80273610948704),(1220,1139531664957218976),(1221,29319845722916825407553568),(1222,3481903),(1223,11878801440),(1224,38689795628721940631773216),(1225,3383607),(1226,4722888957604783243286),(1227,37783175010446620269936672),(1228,2028471242300489109506482273075206),(1229,2332724718724998253256490438705158),(1230,2398346971950310670350),(1231,16980418780),(1232,2810143),(1233,62129319903288),(1234,282272998751415932072799461382),(1235,2547999),(1236,117658147283078),(1237,576493191252230170),(1238,576517380373864462),(1239,3547439),(1240,106114617548960),(1241,113647882534899287434543160),(1242,139103523545288),(1243,38689205292379183065022486),(1244,3416445),(1245,3514655),(1246,12885688377),(1247,8412584594056007590023),(1248,9334921798841869369497),(1249,2072805),(1250,7121285487298574753916),(1251,132504104665263),(1252,70376529526809),(1254,11677589519),(1255,1572993),(1256,3247018808625516978190),(1257,1425454),(1258,1139544862452310194),(1259,1612350795918393382),(1260,188030850195478),(1261,4280081524847844720672),(1262,7563885732483294199948),(1263,15436095590),(1264,842266049453834374),(1265,1085497268004847784),(1266,1035930179346415643),(1267,70370891841550),(1268,1966209),(1269,15369707734),(1270,132505715417264),(1271,12416557208),(1272,203417369329699),(1273,96768432914478),(1275,76171219020309195453202601),(1276,972895731307823254),(1277,37783211921949166198521888),(1278,3039543),(1279,65289669010057027776749704),(1280,70375724220472),(1283,102816753819802),(1284,12323415917823766683662),(1285,2066260542078180442126),(1286,1844886099645736075278),(1287,71947061702564464563639126842423902237),(1289,2170465435547780508135207559380998),(1290,1026926829389455513),(1291,139104396075228),(1292,13208332681419566997551),(1293,3416435),(1294,11142315338119445266446),(1295,455612715245090992391564951686),(1296,128655746220089),(1297,170426852646934),(1298,1666400589322010674),(1299,576517932746850329),(1300,8633913992243559088167),(1302,1139544862251368620),(1303,115460197793931),(1304,16242229475),(1305,14020088509751603503133),(1306,129207784136843),(1307,1085497266260017296),(1308,1441222253865205792),(1309,1139543212648317098),(1310,1058448728581857422),(1311,102262299689011),(1312,16980344949),(1313,16980476061),(1314,1666395090623021115),(1315,1139536064144818376),(1316,114852675792886373519155245),(1317,12027736546106740891654),(1318,2373289537630070031098943830769682),(1319,16979501149),(1320,120960373448851),(1321,1414193508939948058),(1322,3416427),(1323,9335079442970366541992),(1324,9335142493367498858642),(1325,123617277192009961460531234),(1327,4722848401019082522671),(1328,1085497268072218825),(1329,83571474432050),(1330,128105991053492),(1331,1711436585595797564),(1332,138546317779022),(1333,911200341589567195945001427024),(1335,4381495708741934918596408827347078),(1336,133605092835482),(1337,869290946961055897),(1338,684617518547206170),(1339,11142315362309506465839),(1340,15906463915),(1341,128657626120396),(1342,1666447868993364018),(1343,576514084792033297),(1344,8634112159971199967296),(1345,13873032533796874780768),(1346,1914056233065988110),(1347,106114952986776),(1348,131954281152569),(1349,7121285481800815288444),(1350,68727194976312),(1351,576514084792107040),(1352,1292566082363932698),(1354,11806479192865420607517),(1355,16617114724944771795730637837180223498),(1357,1085497268072095913),(1359,106115221397657),(1360,132502963167313),(1361,123616834470152191827386402),(1362,134702725243050),(1363,4362469408),(1364,1288061931168702486),(1365,106114751733806),(1366,5792971277609987088524),(1367,391843957262516250),(1369,13577312604388730871887),(1370,61057026490673648194666635),(1371,1585320400450560032),(1373,3408000),(1374,12323073621712031006734),(1375,129206173646947),(1376,70374583058457),(1378,64986551913254707258335368),(1379,12507189738243388162054),(1380,1612350795918622790),(1381,4280113052794082689056),(1382,196819494387753),(1383,115462278439051),(1384,170430141235250),(1385,139104530301141),(1386,139104596926637),(1387,1288072926284955665),(1388,1630361895557636173),(1389,157236001505294),(1390,10589300389802106380310),(1391,14765211731),(1393,70370891874326),(1394,576496490458316832),(1395,12953321529),(1396,1085497268072161425),(1397,139102986608851),(1399,7121285473553404272764),(1400,792729753094414482),(1401,931039717589260245355782144072),(1402,277331515939597768003812868140),(1403,102815948292235),(1404,564565645203929936007949082760),(1405,579393721486876025016562384936),(1407,14765604891),(1408,14764564507),(1409,12550619187),(1411,10552186181290064871446),(1413,7464550728467797377298265874898992),(1414,8855504605810728960144),(1415,1085473625417711761),(1417,13355924648406880313355),(1418,1089988771125084306),(1419,1085473625417687185),(1421,106115019964449),(1422,132504104468625),(1423,9335142504363957059756),(1424,1080990361923018823),(1425,132506990485680),(1426,1085495067505336465),(1427,111230030877634737438457904),(1428,139104530170037),(1429,106114214731921),(1430,139104530301109),(1431,576493741612023834),(1432,8892375604000712237256),(1433,7140002449738292699976076913999951),(1434,1080969470195408960),(1435,1504253408134668358),(1436,8296332496021207130562548075782162),(1437,309520375071023889232731373602),(1438,8855274878243026100282),(1439,1058448728716075162),(1440,10884029392041627942946),(1441,309519165997612314212440637474),(1443,15089733922307694616582),(1444,1441220604597805088),(1446,117269494144196338226946082),(1447,13429788193594314203180),(1448,122105197422654854925770786),(1449,1666400589322141778),(1450,12550750365),(1451,1040428282691068039),(1452,129205167055002),(1453,14765605011),(1454,12953452577),(1456,133603213615274),(1457,106115020095641),(1458,106114483224721),(1459,67797767510161627584789409332214644768),(1460,52174349017582079009859655311515041832),(1461,14905446625006609326090),(1462,1040437628540108969),(1463,12550750355),(1464,16443400372),(1465,1139536064144801946),(1466,108203104115611853010952271),(1467,134706416214162),(1468,9335137995814782705837),(1469,170975803129870),(1470,1950085030084952078),(1471,98416425255046),(1474,788210208669253766),(1475,2596457944502815885657300934148130),(1476,170427658133545),(1477,576524531696025650),(1478,576487143736950822),(1479,1396179110363332646),(1480,29922832695026112912244742),(1481,132504104665261),(1482,1594332548849590311),(1484,1878064273109434418),(1485,139101778190490),(1486,73450914353572713774268550),(1487,126450280030247),(1488,1414199006430928938),(1489,13651113095330943262770),(1490,129207784546474),(1491,9664061455),(1492,12322888959833724805134),(1493,121509659500714),(1494,188022394642514),(1495,391843957262516238),(1496,102265051004955),(1497,1080966175620202523),(1499,1085496717980688557),(1500,12322934001327489499150),(1501,562985691509047338),(1502,105557411618831),(1503,163425616307353245215308726278),(1506,16980475997),(1507,58337496888945382551404692),(1508,8412584591307564245127),(1509,842269899086971035),(1510,102816149790890),(1511,102816149790893),(1512,139104463192244),(1513,864790096045736000),(1516,8375664084311025746090),(1517,65289410570967669760229511),(1519,102816753819818),(1520,85772108242972),(1522,224308023312483),(1523,128656954572938),(1524,1089973926577258642),(1525,138554706403406),(1527,76473413397078220452782240),(1531,13557522579),(1532,792729753027223687),(1533,96768768532615),(1536,120959836332171),(1537,129207381500043),(1538,14295900304),(1539,12987016787981905813536),(1540,1053944579802652841),(1541,1657386792527913008),(1544,139104597450987),(1547,11326751249810657181730),(1548,2064513),(1550,14362542169),(1551,963853889651286094),(1552,106115221545133),(1553,96768768434215),(1554,1085494517279621265),(1558,139104395788469),(1559,106115020071065),(1560,960735165926058256496238886946),(1561,106114684657816),(1562,138548935098401),(1563,13208386729564038815782),(1566,8744810635517526139046),(1567,130305752514731),(1568,13208337187767973437487),(1569,96768767614991),(1570,282270278373146871828672757766),(1571,16175112368),(1572,1135033558256984169),(1575,1053968764226060393),(1577,1062978719844114587),(1579,16980541597),(1580,995384038738034832),(1581,12550594707),(1582,1053945129088696492),(1583,139104395952301),(1584,139104463233197),(1587,1135040163111411824),(1589,129205167055005),(1592,120959836577949),(1593,129206710657163),(1596,153824247165813226898073070772647151149090),(1597,139102382350491),(1598,1751936541212729354),(1599,9298240006267967250602),(1600,14094123083),(1601,1612350795918622758),(1602,68727195009084),(1603,1396179110363332630),(1604,1026919682631098536),(1605,98967590600782),(1606,126449072070695),(1607,1053940729431351434),(1608,14362542103),(1609,53332488618016),(1610,98967590600800),(1611,53332220182560),(1612,117581244339748101895807014),(1613,579425458483167335003517681831),(1615,1035911480333361175),(1616,10201727009),(1617,1360166255524700202),(1619,24181431311148993462222862),(1620,1630433370859986986),(1622,30225580726323877744304167),(1623,170430141235238),(1625,56631291994183),(1626,6442835983),(1629,262474119626695491017844785186),(1631,1819518574713471015),(1632,968367938397724810),(1633,916151800327122249307646722098),(1634,1824005133722869778),(1635,747786514375157155654841786382),(1637,106114617442449),(1639,3383424),(1642,14362001441),(1643,122408351372412926619615298),(1645,123315045737123898500644930),(1649,10847144907794660253719),(1650,1842027227001487394),(1652,1053939631262097546),(1659,2069053383298060412922936460328966),(1660,1914089222441812010),(1662,11142698173774585741350),(1663,67133518563449852033142546417290903586),(1664,563012083009732650),(1667,770184260119650354),(1670,132504104591520),(1673,96768768655375),(1675,188030649040983),(1676,20771215915288153484462606280588328994),(1678,14942159963120948363279),(1680,9335137998015349260457),(1683,96768768688143),(1686,117269494144199086670413858),(1687,195614475623089175148057739279),(1688,576504185160384529),(1690,12886147129),(1691,1288072927291637782),(1692,508942496047685664),(1694,9335119933581074186256),(1695,73148646005183659518574764),(1698,206716776783960),(1699,8117346603139205382289),(1700,102814740168782),(1702,20771215915288153484462613428554760226),(1704,1103507265045233832),(1705,7859033637662647066764),(1706,8117382631936224346265),(1707,139104396075101),(1709,62126769430560),(1711,576523978249035802),(1712,1135012667066310720),(1714,13208332681419566997542),(1715,133603213615258),(1716,16616688715104353277841031299877453839),(1717,109417084915129649931599914),(1719,1080962878159519856),(1720,594245071879327059109264850984),(1721,170436315103254),(1722,1396218700230869014),(1724,68915671633582329186009230),(1725,105563586043937),(1726,1026919682966642856),(1727,837755299107913761),(1728,13208386729564038815791),(1730,85771571437601),(1731,1139544862251368629),(1732,1080963428250927248),(1734,102258474082319),(1735,708160039082574644748722233403),(1736,1288082823701569558),(1738,10470162465),(1739,1058457524204880006),(1740,1139544312495554741),(1742,105563317608481),(1744,9335137998015349399721),(1746,83569393999950),(1747,106391080584874496673677344),(1749,810742502202146832),(1750,1134990677303369817),(1751,1134992874514653262),(1752,869293696008462448),(1753,869295894964707473),(1754,12885540897),(1755,1135039063197065294),(1756,869295894763405457),(1757,96768164479022),(1758,132504104444049),(1759,76473450479738993033724076),(1761,106114483200145),(1763,1058470170803527819),(1765,133053457834154),(1766,1000289707586574404256400736290),(1767,12953518113),(1769,138552827412569),(1770,83566038024207),(1772,1139543212648317083),(1774,9298212923639857995875),(1775,138548666663001),(1776,1414163272303001629),(1778,963869287847886937),(1779,131955757547609),(1780,869290946692645017),(1782,120960708993171),(1783,72846414644858892733243558),(1784,8296297847301777124283881437282336),(1785,1035945574924869696),(1787,126450682683407),(1788,131948911910927),(1789,128655746220065),(1790,139102315061402),(1791,1035933474257379361),(1792,7084207325725359611937),(1793,76473487400253688703828142),(1794,139102986346675),(1795,9298023790046486437952),(1798,120960373588107),(1799,8892357570357997478059),(1801,1134986279256711183),(1803,76169447853639547732762748),(1804,12886179873),(1806,252222472001372182),(1807,1085494517279613073),(1810,475421870977296535680889659425),(1812,1056846),(1813,98967590600833),(1814,1085473625149415553),(1815,15704531050),(1816,106114617417873),(1818,72544035255673987132678186),(1819,1035907082286850064),(1822,1094477524124123270),(1823,1080966172868739123),(1824,1135039063197065312),(1826,842269349062525062),(1828,1080990361922691111),(1829,1414190210337841178),(1830,2914837791066315554841),(1831,3800385094344209858585),(1834,139104396075208),(1839,1288072926284922897),(1841,10589007612394074669088),(1844,1504246261309030447),(1847,1288061931168702478),(1848,1771099123350495215633),(1852,11142090152090762821673),(1853,1396179110363185174),(1856,157240564908046),(1857,1288055334098911249),(1859,96721149956649937485103136),(1862,170436315504696),(1863,792352656434416219274722344992),(1865,12885540921),(1866,38689795592693143612817440),(1867,1932092074401251350),(1868,70374582911002),(1869,199018785882147),(1870,1288072927291588630),(1871,1085496715766096047),(1873,62870636662092568835793031),(1875,106114214764697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc0da8c251859 0x7cc50383070c9e 0x133c31b89c5073e 0x19c1cd8dcb047e) (w 0x19e22d862708b6 0x116c03382350d09 0x1a140ed879c80cf 0x11be33087e888b7)) (q (w 0x2a1a24ac25d1865 0x2c3461944a183b6 0x2b422aac1d50ca2 0x130431985599252) (w 0x45c0468b7a8ab7 0x18142ad87c915a2 0xd4c4f4864d059a 0x30418e82650282))) (q (q (w 0xe7c48282f516ca 0x76c4e18015073a 0x99603389d308b6 0x194427689db0231) (w 0xb341a9823b04c2 0x9940c78015155e 0x2345d7455b863a 0x194427689db0f92)) (q (w 0xd5c1aa8261059a 0x274c00a855b0282 0x9940d9818f00ce 0x504557455b863a) (w 0x27544b182cd06ae 0x116c00a855b0c0a 0x116e18e8265031e 0x9741ab814108bd)))) (q (q (q (w 0x63c22d839b1726 0x1552132c01504ca 0xe6c5c982bb18b2 0x12541ab84a100ce) (w 0x99613289ef04ca 0x16dc6e58d890735 0x87c4bd8d748577 0x7ac0c5894b0d46)) (q (w 0xbfc4ea862688b7 0x117e1ce8a87060e 0x125630b82e313a9 0x232446685610a31) (w 0x189a250c9e9173e 0x32cc25745558bee 0xcbc18c86e70e86 0x274c5cf88c90fd2))) (q (q (w 0x32440338015183a 0x25bc27a85208ab7 0xc6470e86e70286 0xcbc04c88050ac6) (w 0x229c22d81b1144e 0x38a44558891104a 0x274c0c78c8d0f8a 0x19c00a8c1d08be)) (q (w 0x116a0a1c55b1922 0x644e8455b811a 0x6d40b0855b011a 0x274c0c78143014e) (w 0x19c00a8c1d08be 0x277c28b40199922 0x1ba4511414393a6 0x7ac1e584af0e8a))))) (q (q (q (q (w 0x274c0c780190286 0x19c00a8c1d08be 0x375422d40199922 0x274c0c780190fde) (w 0x66648806708be 0x247a0a1c92f18b9 0xf0412c445f8cc2 0xc5c3738743095e)) (q (w 0x156e6908c5d059a 0x317451685f7099d 0x15741e083ec8ae3 0x18846e582a30b12) (w 0x86c2ad89e90ae2 0xb041cd831d0422 0x156e2c588b68547 0x12541aa82e11629))) (q (q (w 0x2b8a2b8c2650db2 0x15c64f485710282 0x1944326830307e9 0x50c2b8855b8ab6) (w 0x324415186d9092a 0x19c00c818f183a 0x1d322b8c265002a 0x2ec1cd43d387a6)) (q (w 0xa8c36c8571058e 0x19c00a8c1d1922 0x19c421801904ca 0x24542af86348547) (w 0xf0435181e30aba 0x64428a87811c3a 0x5429b8c910a2b 0x16240a0831d0032)))) (q (q (q (w 0x281c036839f19d2 0x27a460e879117be 0xa8c1ce8a870176 0x26ec0c4401980ce) (w 0x163a036c2770da2 0x1b205dc5b10ab6 0xa244e981e3174e 0xe740d9818f0736)) (q (w 0x6403382651382 0x9cc616406d8282 0xfcc5988a6e8547 0x17542ae82a31352) (w 0xd44702830103f2 0x125431380bb18ba 0xe6c4e182c30db2 0x19c13289c100da))) (q (q (w 0xf642ae40bb8032 0x87c4af42a38c4e 0x2dbc6cb859687b3 0x5044e98ba707b2) (w 0x31742aa8a2c87b3 0xa8e151862107b2 0xecc2df8a3513c1 0xb2c10c82890546)) (q (w 0x26d452c8a468547 0x144e1862704e6 0x2dc432484e084e7 0xd442c5827313aa) (w 0xa8c16582191b12 0xe6c0c781b300da 0x9944e0839d0176 0x193a036c01900ce)))))) (q (q (q (q (q (w 0x16dc2cb85f71756 0x2ec6c4806d06a6 0xe740d9839b00ce 0x1b600c82651382) (w 0x317451685f70285 0x2ec033826500da 0x3ac2fb8b7680db 0x2ec6298c5c8177)) (q (w 0x99403686510c9a 0x2e9c4af406d80ce 0x19345e88aa5043e 0x63c1cd828913a6) (w 0x9944e0839d0366 0xaea05dc01900ce 0x14c405d85b10b12 0xe740d9806d0be6))) (q (q (w 0x6403382651382 0x2e9c0b5406d8282 0xd5c10f89d3022e 0x63c0d9806d0512) (w 0x644e0839b073a 0x6600a806704ca 0x274c0458e7110a5 0x22e134808a80db)) (q (w 0xe7c5ef82150db1 0x273c4828c19073a 0x2ee10f808b13d2 0xe9c075c7011121) (w 0x84c5cf4143874a 0x116c31289de82d7 0x63c0468c190032 0x2364e7808b0176)))) (q (q (q (w 0xc741cd82c710a5 0x61c351897b062e 0xd4c1ab82cd0282 0x22c046818f139e) (w 0x23610f80bb13d2 0x4ec1f9802d009d 0x6d448e804f896e 0x7e4180816f0b72)) (q (w 0xb1c36c8a5718f6 0xd4c5c9839b0586 0x8664e789c306ae 0x27c18a89a70311) (w 0x18844ef8e2903d6 0x50410c831d1b96 0x30641a98357059a 0x45c00a8103031e))) (q (q (w 0x87c05d89e9011a 0x14ac4ef408b8116 0x188c31285830052 0x1b2c52a864d0b32) (w 0x306416382891946 0xc0c4e7808b1c5e 0x23408b8014811b 0x273c16182bd1c56)) (q (w 0xe740c7806c811b 0xb1c14482690032 0xaf460c8e2b05fe 0x189404689cf0586) (w 0x23441781eb13be 0x1b614482cd0116 0x27a2046c5491aa1 0x1eb469f406d80da))))) (q (q (q (q (w 0x38a205dc2ff05d2 0x188c00a8baf013e 0x63c16682690176 0x273c1cd831d073e) (w 0x201a036cc1900da 0x186432740bb8332 0x16ec2dc8e2b077e 0x2b740c34199933e)) (q (w 0x273c31180188433 0xce4726846e84cb 0xe7c1cd818f063a 0x2a6c4ef81eb0586) (w 0x2ea2139ce29139e 0x188c00a8c411542 0x1b34368875d0e56 0x38a4045809f04f2))) (q (q (w 0xa8e4e781eb0586 0xa8e151862113bd 0xe6a15dc76f0b09 0xb2e4e782590422) (w 0x126408380b909d1 0x2cac327894108de 0x111460284fd0e5a 0xb0c0ec83c108d2)) (q (w 0x1dac2c140b9939e 0xf660f5852b04f2 0x112415d84050171 0x277c2b789550596) (w 0xa8c014809f07b2 0x22c16182730b32 0x273c60c8e2f1c52 0x11dc4da81988173)))) (q (q (q (w 0x282a139c9c30333 0xe6c451831d05b2 0x96431281e30032 0x9cc1f883d913be) (w 0x2e44e78e2f0116 0x25e45d442599832 0x5431089df03d6 0x1dec12c80290c46)) (q (w 0x966714808b0892 0x78c08b8e7b1145 0x18942ae80150032 0xa429883d913be) (w 0x38ac366861712f6 0x3d414482bd04ea 0x9cc1f882590c9a 0x2e44e78e2f0116))) (q (q (w 0x2e413983fb1832 0x45c25842599832 0x38ac30b860308d6 0xf2c620855f0bc2) (w 0x1cfc3ae8623002a 0xf6413c80290d9a 0x22c29989df03d6 0x2e47178e2900da)) (q (w 0x9ce12c8c19139e 0x39418583370175 0xd3c0a084eb162a 0xa416c86490a0a) (w 0x6431088a31032 0x26ec2c284050c4a 0x1b2c36886ed14aa 0x2c94715828904ea))))))) (q (q (q (q (q (q (w 0x2de4530856d0bbe 0x1b404583b3076a 0x30644e780b91c5e 0x306205dc27304b2) (w 0x151405d80b90332 0x298461640bb84b2 0x3964e782bd1c56 0x181462e87871145)) (q (w 0x3944ef852b0c9a 0xa24717806d04d2 0x38ac59680290116 0x27c05d8599057a) (w 0x30644e780b91c52 0xb6462e88a281cb 0x15e432686050bda 0xa40728449194e))) (q (q (w 0x38ac3658a1b165a 0x9a414482bd04ea 0x1664717806d0116 0x38a405c809f0176) (w 0x166407a89cf1832 0x38a460c809f0176 0x22e493834880db 0x9d471b82991c91)) (q (w 0x1b44f440b984f2 0xd94169834a80db 0x164420286f28177 0x189400c40e58b1e) (w 0x27a212cc9cf0333 0x9ce60c806d1caa 0x25cc13a82550885 0xa243c7878b135e)))) (q (q (q (w 0x38a404f8a610892 0x16c44e180f304e6 0x9564f48c1900da 0x17b416c82591145) (w 0x2cb40148c110c0a 0x270c07982bd1c56 0x30642d889cf1b42 0x95612a89e900da)) (q (w 0x27c12a852901c9 0x9cc53084491c52 0x16c44e180f30512 0x3964f4806d1832) (w 0xb0c04683f50489 0x19440798c11057a 0x16c44e782691386 0x1b460c89e912d2))) (q (q (w 0x3cc5968e2c811b 0x39404685431462 0x1b44f48c190b62 0xadc07a406d939e) (w 0x273c03689d313d2 0xadc62389b4811b 0x27a403689d3139e 0x39470f852481cb)) (q (w 0x38ac01b82b7073e 0x274c4e7808d0b76 0xc1c32789e900da 0x2342dd8e2b138e) (w 0x27a403689d3139e 0x274c64d8c3c81cb 0xe425b424580da 0x273c15b81f717f6))))) (q (q (q (q (w 0x62201cc06d13a6 0xe403a8255810a 0x14ac2c187711282 0x50426d816f0296) (w 0x9941aa864f0052 0x1aac10f824500ce 0xdc18380e513be 0x63c4e38e2b02d2)) (q (w 0x311c0798e2f073e 0x1b44e989cf056e 0x27a404685bb0b32 0x8344ae84b68073) (w 0x2fa41aa800518b6 0x19c4e3814b18b2 0xe7c2ef80bd04ca 0x273c03689d3056e))) (q (q (w 0x193c602861e80eb 0x35e40f980bd00ea 0x86c10882650bbe 0xe40eb86df1516) (w 0x271c623839f01e6 0x1b44e989e9056e 0x115a01cc637139e 0xe460c406d811e)) (q (w 0x22240b1888a8073 0x69c4864075911e 0xe443a888b129a 0x174c1c58a00811b) (w 0x333c3be856708a2 0x27c20a40bd8072 0x6f450640e58072 0x23ba0a5c1bf0382)))) (q (q (q (w 0xec445416f989e 0xb6418f8b688077 0x398c72f41f38406 0x2ad210dc03908aa) (w 0x9c434340a18142 0x91601c823905b2 0x24671b80911919 0x13444e48a4f151d)) (q (w 0x36bc3a742598072 0x1f94197825917d6 0x6cc65a809f1b4a 0x9965d3818f0362) (w 0xa2139c47b0051 0x180c014429985c6 0xaee2f1861e8547 0x14c2165c9570051))) (q (q (w 0x17ec01442e38bc6 0xe5601c83948767 0xbaa1c7c039071d 0xe429042eb8bc6) (w 0xfc601c863287b3 0x18ba1fac0390c69 0xe431843fb8072 0x11462f18480882b)) (q (w 0xa222bc47f0051 0xe42e8445b8bfe 0x11be01c85cc88d3 0x173a23bc0390c8d) (w 0xe4321447b8072 0x120601c852288ff 0x189a24ac0390c89 0x178c17444998bc6)))))) (q (q (q (q (q (w 0xb96172802885d3 0x174a1c8c0390721 0xe44f344e98072 0x1486538802889fb) (w 0x2a3a291c5e31461 0xe438445258072 0x14de01c8ac08a63 0x1e4a2aac039136d)) (q (w 0xe4667455b8072 0x15b601c892c8abb 0x1aca2b7c03915e5 0xe43d745718072) (w 0x162601c8aba8af3 0x19522c7c0391291 0xe441f45938072 0x16e601c89aa8b5f))) (q (q (w 0x2b8a2decad30051 0x178c40c45c98072 0x173e2f185f88b9b 0x24da2e8c85d0051) (w 0x178c5f445d38072 0x178601c89008bab 0x3182076c0ed0051 0x178c63345f38bc6)) (q (w 0x17e62f188e48bef 0x2c7a2fdc5e317a1 0xe43d345ff8bc6 0x185e01c892a8c07) (w 0x243230cc03914bd 0xe45c3461f8072 0x188e01c8b8c8c43 0x26b2313c0391a89)))) (q (q (q (w 0xe4320462f8072 0x145e01c85168c63 0x1432319c039165d 0xe4698450d8072) (w 0x18ee01c8da68c6b 0x357a2dbc5e30b6d 0xe4341463f8072 0x180630080288c83)) (q (w 0x2802321c5e31985 0x178c70146458072 0x192601c897c8c8f 0x28e2325c0390d9d) (w 0xe471a46558072 0x196671e80288caf 0xee205ac0390169 0x178c6e543b98bc6))) (q (q (w 0x168601c85a08cb7 0x2dda32fc039198d 0xe425f46618bc6 0x8e601c8238897f) (w 0x3a52009c0390025 0xe420346638072 0x1a0e01c8994880f 0x3a3a1fcc03907f1)) (q (w 0x178c4a946858072 0x1a2601c88ba8d0f 0x10b2346c0390f8d 0xe41f6442d8072) (w 0x1a7601c8a0e87db 0x1ff2352c5e30f2d 0xe45c546b38072 0x19ee33d80288d97))))) (q (q (q (q (w 0x2c52367c0391491 0xe474c46dd8bc6 0x41601c81048dbf 0xa2379c0391665) (w 0xbd401447099652 0x1c3e01c8ae485eb 0x1d7a396c03912fd 0x178c1a647378072)) (q (w 0x1d3e01c8a62869b 0x29d23a8c03916cd 0xe4585475f8072 0x1dbe01c8a6a8ed7) (w 0x1a4a1c9c0390725 0xe414a46938072 0x1dc66b38028852b 0xa23b9cb610051))) (q (q (w 0xe428c405180a2 0x1dd601c8a7e8a33 0xa23bdc0391321 0xe443f4783973a) (w 0x8362f1820c8f0f 0xfba0d4c0390351 0xe413343ef8072 0x1c4601c871084cf)) (q (w 0x6ea099c0390265 0xe416a41bb8072 0x78601c81e085ab 0x85a176c03905d9) (w 0x178c26742178072 0x10de21b8028899f 0xa201cc0390a29 0x178c13240299b32)))) (q (q (q (w 0x145619487c084cb 0x27da2f1c94d10e9 0x34345f7478b83aa 0x1e4630384148f1f) (w 0xac615882ab0015 0x1e4e43e84551925 0x1e5e2c9852b19f1 0x21c23cdc8ab115a)) (q (w 0x30da3cec8730ba6 0x360443847a78ac2 0x117463c47ad90e6 0x1f1e16c86a48f5f) (w 0x1f564438d811111 0x21d4435866510cd 0x1ff616c85308feb 0x1cda401c1971021))) (q (q (w 0x136c25b480785b2 0x205604d818c89b7 0x11fa342c68513a5 0x5b63038a6702da) (w 0xbd240cc73f0af1 0x115428a42f58362 0x13044ed8acb1d26 0x22044de8918905f)) (q (w 0x17662ec855f105e 0x276c69a81b901bd 0x157437e40df9242 0x37c44089bd0f0e) (w 0x542ec885907fa 0x24843268605059e 0xaf46be82630676 0x7540ed8b23057e)))))))) (q (q (q (q (q (q (q (w 0x141427685bb0b7a 0x16ec32881dd136a 0x6e618685ec81bf 0x1aaa06fc5f301bd) (w 0x3a1a131c1d5046a 0x245c1c842bf937a 0x1dba186c329082a 0x164c649867d09da)) (q (w 0xc5c671831487fb 0x16f658d89508b77 0x176646381971019 0x19f619b83390015) (w 0x3e4c281a1001d 0x10b23c3c4c11345 0x18dc5774245848a 0x7941498276905f))) (q (q (w 0x20ee0c18c7d0ce6 0xbdc1c0825304e9 0x32fc2f64381868a 0x1864110883f8a5a) (w 0x1d6437b83810692 0x5340f581e90cea 0x14c418d814f0302 0x1ba44d782d9048a)) (q (w 0x15e43c485710d02 0x2e3c5ca85ec8703 0x20ec3ac82f705fa 0x8e411082270cea) (w 0x4340bf87370c7e 0x1ba43c483810226 0xb642b88579135e 0x186666589d28703)))) (q (q (q (w 0x154237bc9730b25 0x1e5a1e4c3e70792 0x38c175483b843e 0x21061aa81790602) (w 0x18ea421c6070b5d 0x1e242bc485389da 0x217e374857090bb 0x10c09a48778636)) (q (w 0x21fe60f88a48087 0xe3a1c8c3290721 0x16221c7c5710e0e 0xe74442488d9372) (w 0x1a22442c31d0652 0x1e5a44fc39112e2 0x114c45448a38b36 0x11242a288c711ba))) (q (q (w 0x22c638886a68a8b 0x7740ec81df0c4a 0x221420a48b5918e 0x1014454843f0a9a) (w 0x69429588d9092e 0xec43f68735035e 0x25cc40684cd09a2 0x13bc27989150f12)) (q (w 0x164c38882c9192e 0x150c2fc8c930af2 0x211c46388970a72 0x151445a88d51386) (w 0xec60ef81d903ba 0xec424bc2cf1161 0x7740ec88c70a8a 0x125c46343b183be))))) (q (q (q (q (w 0x125e0ee81df03b2 0xfbe1f785650829 0x245426687150652 0x15e464b84ef09e6) (w 0x235424b85f91926 0x225c4188539116a 0x2f4c4e18847118e 0x7740ef81d90762)) (q (w 0x22142b643b18a8a 0x84c31285f91bca 0x77c0ee81d91386 0x191224bc3b1031e) (w 0xa8c5bf8139063a 0x150c419845701f2 0x4e61d8818f0a92 0x15e4151873f1a2d))) (q (q (w 0x15242a181df05ce 0xd5c22d8a2e8547 0x240ac82a309b2 0xb342ac83f485cf) (w 0xa8c54f84d9063a 0x4e61738139000a 0x4e43f6832f0f0d 0x12646f289eb118e)) (q (w 0x1a9c1db88dd0ac2 0x7640ee849711aa 0x1fec1d885d903be 0x246c6d841398762) (w 0x1f340ef839f110a 0x1fec24b88d5031e 0x15e448a86f10fda 0x270c16785f9118e)))) (q (q (q (w 0x4e40ec81dd03be 0x130433441398762 0x1ebc64941d98652 0x77e144862e83bb) (w 0x5da151ce011309 0x163a032c06500de 0x1c44440406f9d2e 0xec60ce87e085cf)) (q (w 0x1960c780651c31 0x27721dbc1390cb9 0x4e448e807b035e 0x47c090812d02b2) (w 0x4bc54f407b8006 0x19f2090c003023e 0x6bc090813f00f2 0x4e403d8003023e))) (q (q (w 0x1e40958a9e80f3 0x1e60ac8003023e 0x71203dc33912ed 0x374a08fc13914e6) (w 0x48620a83f50c0e 0x2df2095c2b713a5 0x24631185710122 0x24f2096c139077d)) (q (w 0x4e448e412f8272 0x3609c800c877f 0x1a005c1390015 0x4e442c40078272) (w 0x14e609c8848892f 0x291a2a1c1390f3d 0x4e45b945458272 0x153609c8bc88a93)))))) (q (q (q (q (q (w 0x32220e2c1390389 0x4e41dd45598272 0x176609c8e0e8777 0x5c22fcc1390c25) (w 0x4e406041718272 0x100609c84008183 0x26fa309c1391429 0x4e438e465d8272)) (q (w 0x3ce09c80f28d4f 0xac237ac1390de9 0x4e417a42b18272 0x1c7609c8af885eb) (w 0x28fa09cc1390cf9 0x242233ec0290f1e 0x2a3400a891b0c4a 0x23223c7c9670c0e))) (q (q (w 0x23341448c0b0426 0x2344720878f073e 0x1d3c48a877d0cfa 0xcdc3f485790aba) (w 0x325233ec31d119a 0x10b233ec67d0232 0x1d3c1668d13051a 0xce410a87e9020e)) (q (w 0x19f4604867d0422 0x52108cd0d073a 0x315c404428d859e 0x9240f18e1d028e) (w 0xdc18387e9020e 0x63c4358c09192a 0x8444e3831d056e 0x1894033430781be)))) (q (q (q (w 0x391233ec30700cf 0x13640ae81b516ae 0x32541be82ff140e 0x1e2c1088bcf179a) (w 0x6d64e382b70cfa 0x543418607059d 0x78c3f48519020e 0x3254124855f006e)) (q (w 0x1e2c468831d085e 0x6d44e382b70cfa 0xdf631f82ce806f 0x5408b86351149) (w 0x1f241b6814706fa 0x27bc53981b31012 0x23440da886b006e 0x271c108818f0cfa))) (q (q (w 0x1aac1308574806f 0xadc604830713c6 0x15d20dac037138e 0x166441d43078f16) (w 0x270421b80f5179a 0x23240da8263060e 0x232c15b89c7006e 0x27042678436806f)) (q (w 0x1d3c4d2875e836b 0x39142c280110cba 0x181c0768bcd043e 0x295448d86050c22) (w 0x39042bc8589122a 0x63c44a81b511a2 0xcfc4658037119a 0x8441cb831d1192))))) (q (q (q (q (w 0x3b6108839704c6 0x20a441b41b58736 0x232c46688d1060f 0x1e9c0dc891a86fb) (w 0x28b401486050f6a 0x24543ae878906fa 0xabc15a8c950af2 0x3b461081b50512)) (q (w 0x23244658037119a 0x7341bd84f88053 0x1c4c35d85bb05a2 0x231444a882d0832) (w 0x15e44bd854b04d2 0x161410f865a81db 0xfac245856901da 0x8140b18a8d082a))) (q (q (w 0x29542bc89150c0e 0xe6c18e88cd0b12 0x390446880291196 0x3b60148213006e) (w 0x3b414482b5060d 0xdc46888cb119a 0x1f240478abc81db 0x19c07641b5914a)) (q (w 0x2c1c45240298052 0x26ec0a388090362 0x5408b858f0b92 0x844014886b031e) (w 0x19cc295816480cf 0xc6c195832103de 0x1ae416782d9190e 0x1f2428f80890cde)))) (q (q (q (w 0x20240d781b10fd2 0x13f4554814f029a 0x231444a882d0b92 0x163c4dd886b031e) (w 0x162452a857912f6 0x363a044c8cb119a 0x26ec08387e90366 0x2294435858f0112)) (q (w 0x844134802900ce 0x2b1c23a4029806e 0x101c037848301b6 0x172402b809b0796) (w 0x3a341aa403789fa 0xfa40934067870e 0x1682044c41d024a 0xeac5a940db8622))) (q (q (w 0x1cac0a140ed8752 0x1520a1c58f024b 0x1e5418e84150abe 0x21343c282b7138e) (w 0x22840a1860701da 0x1562bb82130332 0xe9c4e9822907f1 0x111a076c8650756)) (q (w 0xfe4395821f1a4e 0xadc44881438b1e 0xe9c1d2805501da 0xe940a140558756) (w 0x2a9a076c3ab074e 0x1cac223843f0152 0x21ec1d383a50b1e 0xa2415c87c300aa))))))) (q (q (q (q (q (q (w 0x1cac38040a981da 0x274c1d383a50fce 0x15644880550152 0xadc21a8c2f023d) (w 0x14e40aa81788153 0xe5414480f281db 0x343443d411f8652 0x29120a1c18f0346)) (q (w 0x21940b2c3a90756 0x1f0c15c8a3d0426 0x1cf4042808f1436 0x224c08b869b0e16) (w 0xe9444a81430c4a 0x224402a889b0752 0x1d044b980ea80ab 0x1894449811713b2))) (q (q (w 0xe9c1d28055109a 0x157c46187c280ab 0x10fc2a8808f0892 0x1d044b98935088e) (w 0xe9c1d2811713b2 0x15444c88930756 0x592075c2cf1122 0x16820a1c0eb10ba)) (q (w 0xae443d87c3033e 0x3242ef8289056e 0x50c432823f10a2 0x32602a80eb0a46) (w 0xe9444886f7087d 0x3260648449074e 0xeac2ab81250ec1 0x32442681eb074a)))) (q (q (q (w 0x111a064c0551132 0x1d744b985571886 0xe9c1d285790b26 0xca443d82b70756) (w 0x32402a88991122 0x3ae49a85928193 0x32442681eb0aae 0x15444c83ab074a)) (q (w 0x10fc10585808193 0x1d744b9876d0aa2 0xe9c1d285790b26 0x226c02a88990756) (w 0x23f202ac8910192 0x22541d383a50dee 0x15602a889d1122 0x3782064cb990b11))) (q (q (w 0x19dc043412586c2 0x15dc54083f88287 0x6e62fc85dc82cb 0x17c41e0846b096d) (w 0x112c240420b8aa2 0x274c1448bca8423 0xc866c689d2860f 0x2144138b851399)) (q (w 0x250c10781f68657 0x27c64641f793a6 0xdee70282ea841f 0x149207dc47901f5) (w 0x75411b437d89a2 0xe1e5488186846f 0x77602a838903b9 0x21d21c4cdc31c2d))))) (q (q (q (q (w 0xe5e47b888b121e 0x1bf43338a890e1d 0x3a4c26543a58aba 0x36c13b43a7915e) (w 0x164c4c68517013e 0xe0c1d3829701b7 0x27404b866a8753 0x17463e409780aa)) (q (w 0x9e404ec05501ca 0x3541798b4d012e 0x2a2418c8315154e 0xea446d883d1c92) (w 0x26342bc897b074e 0x25e1c183a50b26 0x158c2a883e107f5 0x70c6b2883481ab))) (q (q (w 0x25042b843a5837a 0xeae02a8a968753 0xf0618b89a7030d 0xfa6734872b0fcd) (w 0x2332217c2b51115 0x1c3a21ac813032e 0x20a221bc88b0bc6 0x45c10c8555056a)) (q (w 0x233431288bf1bce 0x5540a08875086a 0x1bf41c8447582ba 0x69c09284798dd6) (w 0x204c23a888b0bc6 0x57443a82d902aa 0x80c6b48e6e824b 0x2344dd82d3049a)))) (q (q (q (w 0x172430b8633086e 0x21d446d883d0b1e 0x222c0d385e31026 0xcb45c7408d80aa) (w 0x164335867303ce 0x10d42e48e6f0226 0x26ec4bd836906ca 0x163c2bc86170472)) (q (w 0x236c41e80cd05b2 0x204c0ae88750282 0x69e02a88e902aa 0x2c8404a809b0285) (w 0x1e04351873f115e 0x33416788bf022e 0x1540d38141107a 0x50c1d481888287))) (q (q (w 0x50e0aa84350282 0x84c0a14125824a 0x274c07288ae8287 0x10d40a08143024a) (w 0x135c445412582aa 0x69e0ce88cc8287 0x35ba1b2c21b115d 0x4fc19b83391b86)) (q (w 0x4fe02480f90362 0x36c46b7807d02e1 0x6c419b83390262 0x10de6d883a08263) (w 0x7342d58d1d129d 0x107c196849506d6 0x15b4301898d1372 0x274c2c9858910de)))))) (q (q (q (q (q (w 0xe643028289056a 0x3a421b82ef0616 0x12409f81310802 0x236c41e80cd01f2) (w 0x1540d888f709da 0x45c0d3868c81d3 0x1f4c0d083648263 0x14e409887f301d2)) (q (w 0x139427684271bfa 0x45c43a8457024a 0xb3c6f388cd117e 0x4c6492868881d3) (w 0x204c21a813f9552 0x139427688cd01d2 0x45c43a8457024a 0x23da074c2cf117e))) (q (q (w 0x227c2f183631bfa 0x2334074888b0346 0x115c09284e509da 0x3a616788bf10ea) (w 0xe5c44f8dfd0bc5 0x1a243aa87071116 0x19ec2c6835a834f 0x13ac07480050596)) (q (w 0x2f9c004812508ae 0x3a622b81250012 0x325a165c7690ad5 0x1922185c3ed0876) (w 0x2ecc27288cd09da 0x34621adc7d3115e 0x143410d829b053e 0x45c0478363133a)))) (q (q (q (w 0x6bc47b888b119a 0x287c0c7835b1bfa 0x236c41e80050fa6 0x1544578875024a) (w 0x6b41eb88128437 0x10d41eb41ad831e 0x4d402480ed1026 0x2dfc07182cd035a)) (q (w 0x69a076c0050012 0x233427684010366 0x37f421384e5086a 0x86c08b80ed11ee) (w 0x245bf80e3024a 0x75c43a80ef000a 0x3a417482ff05de 0xb3429b40ed917e))) (q (q (w 0x3b645f80ed0fe6 0x12e41df86f31199 0xfcc08387f2834f 0xc5c0d384b707b6) (w 0x109c27284ed1512 0x22bc00283830c4a 0x20a424041a7824a 0xe6c0c782b5119a)) (q (w 0x49427284ed073a 0x1d344bd81a71116 0x77a0d6c55d0af2 0x23a41ce839b04ca) (w 0x274c0d3888b0c4a 0x15e40d6874d12f6 0x3b417482ff0aba 0x245bf80e3059a))))) (q (q (q (q (w 0x38e07480ef000a 0xc6c65f81ed0ce9 0x3b602a811715a2 0x69e1ab8a790c99) (w 0x274c10f8df90c95 0x1dfc0d385a70b86 0x3a431288e90a46 0x3bc0048be709d6)) (q (w 0x1f720d3c0e3024a 0x2b6c13a831d031e 0x26344bd8df915a2 0x163c2c985791376) (w 0xb3410f823f13a6 0x494077800917ce 0x77e08b84fc835b 0x6b609281ad06ad))) (q (q (w 0x2d644e98df903bd 0x6b444584d717ce 0x38c0d381ad917e 0x69e092800901de) (w 0xf3a046cbb30119 0x69c0d68ded093e 0xd54092800901de 0x38e07180ef824a)) (q (w 0x25820d3c52b11dd 0x4240ce83a90616 0x22fc45787f30986 0x2cdc6494109919a) (w 0xfc0f7844b0796 0xc2c33a86770d76 0x172427e814f0136 0x1542c7872b0a2e)))) (q (q (q (w 0x68c54f888a835b 0xc6c40981ff035a 0x26ec4bd831d1b22 0x3342c785790a62) (w 0x233445788db107a 0x3bc43a82d90212 0x42645f811701d2 0x6b619c83371add)) (q (w 0x1fcc083832f0a61 0x1b8c4e941df85b2 0x23456b80e50fa6 0x3c407c84351766) (w 0x3342c789bb03be 0x3bc43a88af024a 0x42423e80e301d2 0x38e6fc842c811b))) (q (q (w 0x1e62074c0551425 0x15433840ef80aa 0x602a800081e3 0x19da084c0550ce9) (w 0x1544b5412580aa 0x86e02a874683bf 0x20aa14dc0550e25 0x15438a42e980aa)) (q (w 0xd9602a86b086b7 0x19ba1cbc0550cd5 0x15459c43a980aa 0xf5e02a84f8879f) (w 0x2cea1f9c0551685 0x1545a3443780aa 0x11d602a8bbe88af 0x2bd224fc0550f65))))))))) (q (q (q (q (q (q (q (q (w 0x15466b44c380aa 0x13e602a8cda89af 0xf12067c055019d 0x15431043c580aa) (w 0x146602a8d1c8a1b 0x249a28fc05518f9 0x1543d2453780aa 0x155e02a85ac8aa3)) (q (w 0x13d22b1c0551959 0x15434c44f580aa 0x16b602a86308b1b 0x34ba2eec0551889) (w 0x15432045e380aa 0x2d602a80b48c07 0x19fa308c0550c35 0x15405b461b80aa))) (q (q (w 0x4e02a8012816f 0xfa310c0550cd9 0x154059403f80aa 0x18c602a869c8167) (w 0x1d4231ac0550f5d 0x15414a464180aa 0x192602a87b0852b 0x99a0f0c05503c1)) (q (w 0x154099426780aa 0x193602a8d4c8267 0xb52045c0550115 0x1540b642d580aa) (w 0xe0602a838082db 0x22201bc055006d 0x68c445405580aa 0x1e600480788113)))) (q (q (q (w 0x206c335c34504e9 0x1c1c4d781890cdb 0x19be3f385711376 0x218a338c46b00dd) (w 0xb6c18d46758c7e 0xbf412985088cef 0x191424985a1089e 0xbf60d187110ada)) (q (w 0x1fda2b6c27309c9 0x6743eb888f0712 0x234461a81a10346 0x19f612884748713) (w 0xfa075c0eb186d 0x10744cc467f966e 0x17a41f8468387be 0xccc33943f18652))) (q (q (w 0x2d2430f85a106ea 0x2c4a2f4c55d0dfa 0x147c33944098812 0x236c43a835d0c3f) (w 0x1741a54699907a 0xc3c2e4434b8692 0x14c40d430f8c2e 0xac407e8aac80a7)) (q (w 0x1a6e19787e48563 0x10ba34ec3970ce5 0x6843e9442f8572 0x1ac60518e248d57) (w 0x223a379c1a310c5 0x1dc70046f78346 0x36740c780c71d46 0x17e44a886b11af6))))) (q (q (q (q (w 0x4cc3cb46b192a2 0xd9439784628267 0xf2c248858e8e17 0xcbc08383c08923) (w 0x294a38ac2d90e27 0x78c18a447988f2 0x87c1cd827f063a 0xb6437386ef069e)) (q (w 0x14262848414869f 0x112c22184191925 0xa92377c58f0e56 0x25641ae835f03fa) (w 0x2542397c391154e 0xad43e682ab0552 0xaae0c78de9073e 0xc1608e80410609))) (q (q (w 0xbd2358c2b90d61 0x134432242f582b6 0x217c5c742fb85f6 0xb6457385308e7b) (w 0x9ee0ce827a8e8f 0x17b41cb85410ce5 0x6fc16c8221044e 0x21ac3fe82ce8ea3)) (q (w 0x1e2e28c81cc8ec3 0x1d3a3c7cb9f10ed 0x1d823a7c4d9059a 0x1fa43a7810715ce) (w 0x9ee0c8818f04f6 0x204a3a7c3a90e31 0x10b207bc81701ee 0x1e6612287619b1a)))) (q (q (q (w 0x1cf23cfc51f0859 0x274c18e881f03d6 0x15646658a9f0b6e 0x30bc6e18b2b11aa) (w 0x9ec0c78625059e 0x1d4c0cb8c948f4b 0xde61bc8c848ea7 0x2cac3a9cb650ea5)) (q (w 0x1e963d2827b031e 0x1e923d7c8031195 0x1e960c7827b16c6 0x1ec65c48cbb0bd9) (w 0x7a433985510f3d 0x9dc113822103ca 0x1e7e2b889af04ea 0x1e946ca8c2f04f5))) (q (q (w 0x197402180068f67 0x1e40074043823a 0x1e946ca827b0236 0x5640aa800e80f3) (w 0x27e409647c39b2a 0xefc09b8045005a 0x1f0c08e80430102 0x9ec0c7817902fa)) (q (w 0xb63d987a51b2a 0x10e26a811d17b5 0xe7c0078bc70271 0x4dc1fb84b708fa) (w 0x10c03c87c30802 0x63c29c850309aa 0xb43d28d9504f6 0x36ac0d08c94805b)))))) (q (q (q (q (q (w 0x11616182bd0087 0x3e003800b001d 0x1e943d9804516b9 0x23440d087d6808b) (w 0x24fc41b88e680f3 0x2a341448c7f0a3a 0xb3c29a839f0c26 0x1140c786ab0c4a)) (q (w 0x9ec6e7831d0c6e 0x31fa040c7a51b2a 0x14d408c839f0c26 0x3e419c800f0102) (w 0x365402286370f66 0xb46e7818f0f4a 0x5cc4c4400f84f6 0x20675386d9076e))) (q (q (w 0x5841c18381059d 0x20443588c5105a 0x1ecc016800f00f2 0x1e940c7827b1b2a) (w 0x63c35a8045119a 0x2c34521402d8f66 0x63c1ce839f0672 0x365401682ab008a)) (q (w 0x9ec3d2800f00f2 0x4f45328402801f 0x10426a83d5060a 0x38644a8811d0a72) (w 0xb6007818f0336 0x189429a8ba50cbd 0x15c44d78275043e 0x32c144808502b6)))) (q (q (q (w 0x1fc06280a313a6 0x1040c78e19077e 0x5ec00789510336 0xb40c783bf00fe) (w 0x3c0cd89511c32 0x1c1ea89fe805b 0x11603f807d025a 0x11406582150675)) (q (w 0xc1409b813d01fe 0x254408e8041005a 0x3c0c7819b1c32 0x1166ff88c8805b) (w 0x254203cc6f310d5 0x1040cd4081801e 0x2fa040c00f0102 0x8545fc89d3094a))) (q (q (w 0x4f418284490676 0x4dc07f85f90c4a 0x66c040818f023a 0xb400789511c32) (w 0x46641b81428103 0x134c097849709c1 0x3c016819b0102 0x112016c0810966)) (q (w 0x55427140818c4a 0x3004151411d88fa 0x3c70c802d023a 0xe2c3cf89d2823b) (w 0x12543fe80a105f2 0x1e8c0c0817f043e 0xb642ae86171776 0x20b4462888106c6))))) (q (q (q (q (w 0x3c4a880791c32 0x2063178080825f 0x32c4e980850512 0x63c2fc86b1018a) (w 0x386401682a300ee 0x3c4a8819b0092 0x20600780808197 0x1ca05fc297017d)) (q (w 0x2040428bbd1a0e 0x254470c8077017e 0xac40314073801e 0x22403989d30142) (w 0x63c16c812f0196 0xb4151807700f2 0x25440cd80491c32 0x14e427f84ed001e))) (q (q (w 0xa8c0ac811d0a42 0x1ce0078e19005a 0x3e429c83bf0da5 0x47428180730236) (w 0x3c4a88e190336 0x2062a3838880e7 0x3c70c847d02aa 0x28637b88d08113)) (q (w 0x22415181591736 0x3c70c802d00e6 0x85425a813c80e7 0x4b400580490186) (w 0x3f407f8d47077e 0x56403584111c1a 0xa8c282807700ca 0xb40c780890142)))) (q (q (q (w 0x3c4a88e190336 0xa2408c406580e6 0x31406184490bf2 0x354c6fd812d0092) (w 0x1dc209806b0822 0x254470c819b031e 0x12438e4089801e 0x3e40bc85030a72)) (q (w 0xb40c780890546 0x3c4a88e190336 0x5640aa82a28093 0x386403980650092) (w 0x3212024c02d001e 0x9f44e9406586c6 0x22633c835a80e7 0x274a05fc60707f5))) (q (q (w 0x55c57b40c38572 0x63c03e81750546 0x38640cd8049005a 0x386203ec00f12a2) (w 0x32e024800f0b4a 0x12441b86af0141 0x50c224800f1c32 0x37ec0628289058a)) (q (w 0x90c038806900c6 0x4a400580470196 0x66c024818f02ae 0x1f400789511c32) (w 0x2b1410a817080c7 0x4a40bb800d008e 0xa8c0a9811b01f2 0x124016818f00c6))))))) (q (q (q (q (q (q (w 0x3c4a88e190336 0xb8407d406380fa 0x1b4c023812d001a 0x1c740a9811b01f2) (w 0x1dc03f82a3077e 0x38644a8807d00c6 0xb4007818f0336 0x2d42b8400f8092)) (q (w 0x94c23b402d852e 0x11bc23d81cd0a36 0x183c3dd84370536 0x21bc31c846e8093) (w 0xc8c1fd804908ba 0x26e43be8795065a 0x13042c4855d0c8a 0x30bc59587568093))) (q (q (w 0x6743e887f11b86 0x18e6fd87af0342 0x1894034c4c11179 0x1b145c4823080e3) (w 0xda428f81090ce6 0x8e431f80bb00b2 0x39bc0a38113021a 0x105203bc2d91b22)) (q (w 0x2bec1f9807d865a 0x13dc26684c90b5a 0x181c4c082c91466 0x1e5403188d71072) (w 0x13dc1bc855d0f46 0x26cc482875680ff 0x2d60d7831d0672 0x1fc4088c2f153e)))) (q (q (q (w 0x15743ca88f30c0e 0x1d5c3028ad480ff 0x2a7c1cf8339016a 0xe6a05ac1af185e) (w 0x9844e085ff0bb2 0x23ba062c5fb0b6e 0x2c410b89d3056e 0xe6c0d982890fa2)) (q (w 0x21cc062833716c6 0x20e405a881100ee 0x25044d7806311ae 0x1e542b886810dd2) (w 0x1de312807f0aba 0x1fe078871f0819 0x172203bc077059d 0x1dc45e811700c6))) (q (q (w 0x193c07f82ba8163 0x20440d78d5502f2 0x21cc0588141028e 0x141409f8810816b) (w 0x45c03180b509da 0x2d64398077117a 0x1e32062c1310f01 0x32e236860d0976)) (q (w 0x73418d801d0211 0x299c3aa836b0dd2 0x2234344832d0646 0x5340a7813115b6) (w 0xb6405a88f3018a 0x1dc45e811710e6 0x14c441c88d700c6 0x22f408b887305b2))))) (q (q (q (q (w 0x7c4cc40c580ee 0x2eb407dc45f07be 0x2ebc02b81170bea 0x1b9c4b78743155e) (w 0x20e426082d915a2 0x22f4439806311ae 0x23cc06284f300ee 0x1dc03440ff816a)) (q (w 0x117c21d88ac80d3 0x1a7c39f874d095e 0x12ba08cc0630d46 0x1d0c4b78bad01f6) (w 0x4643c0814f0b1e 0x22f408b806300d2 0x21cc46b883900ee 0x2d447980c509e6))) (q (q (w 0x12bc1ef845e81f7 0xfe27984f9007e 0x12bc038c07111cd 0x22f408b802503da) (w 0xd9c33c411980ee 0x46422b8a5306d6 0x1d3418d81ff007e 0x1a7c376897b0e7e)) (q (w 0x3ec56d86a10d46 0x2d447980c501fe 0x235c41c887305b2 0x1dc45e811700c6) (w 0x18c2608524807f 0x210205ac077117a 0x13b427b8811035e 0x23cc0588141016a)))) (q (q (q (w 0xfe03b803f0032 0x6bc6f48a730ead 0x274c28b88ac816b 0x5e407e80b5018b) (w 0x1dc45e811700c6 0x13b427b8811035e 0x45c03180c4816b 0x2d40a085c8818b)) (q (w 0x1dc45e811700c6 0x1dc06288bc816b 0x26c46f48756818b 0xfc38481af018a) (w 0x31627680b511e6 0x31440881470161 0x2d4479801910e6 0x84c47340b180ee))) (q (q (w 0x1cec01f84af1222 0x2c403183d90e9a 0x1a403b88bd022e 0xfc26887f0807f) (w 0x1de04d845680d3 0x1ba40428a290635 0x325a058c57109fa 0xad447787d108c2)) (q (w 0x22b205ac063056e 0x1912062c8e7080e 0x268c4778c971542 0xcbc03188e7016a) (w 0x1894034803f0fe2 0x50438a8872816b 0x3f632788f281f7 0x1fc42d788430c0a)))))) (q (q (q (q (q (w 0x56c01c40ff807e 0x11ac272814101f6 0x42c197806301fe 0x84c17180b5117a) (w 0xe601f87f100d2 0x13b41ec83d313b5 0x1a403182130072 0x2d445e810b065e)) (q (w 0x42c062803f0fe2 0x1fc403480b5117a 0x18f410d4039807e 0xf6424783e7083a) (w 0x24543a686f107ea 0x158c351869f070e 0x15541e08e1d030e 0x1a608384d1065e))) (q (q (w 0x117c1ec801700a9 0x25ec3a681270632 0xcbc351869f0d2a 0x1a40a788fb09a2) (w 0x274c03188d71072 0xfc3f881070072 0x26ec068858c802f 0x1b9c02b80990d2e)) (q (w 0xb343898317109e 0x41c00b887309b2 0xe44e980631072 0xfc3f884d1065e) (w 0xdf43f840179022 0x23ca01cc063007e 0x5c01c84f704b2 0x5e031803f0fe2)))) (q (q (q (w 0x13b4302860701f9 0x2e3c2a7852c8073 0x1d6c27a837f034a 0xfe0e686790e42) (w 0x25642f6854f00e1 0x81c326803f05a2 0x235c41c8039082a 0x162450d855d0f2a)) (q (w 0x132426685710dd2 0x94c26080171112 0x172c2ef88ee8073 0x112414484150abe) (w 0x179c2a9807080ab 0x1d742b886e912b2 0x18a400b88890af2 0x7f4481826680c7))) (q (q (w 0x324c02a862900c6 0x2224349870f0072 0x1bf446b8839002e 0x174a01cc55d0f2a) (w 0xfe202ac01d003e 0x39e2031c05d00be 0x12a41e740698406 0x4044e94071821e)) (q (w 0x31611a89d2816b 0x13f2068c1ab0a49 0x141440440fb8616 0x3fe5ac89d281fb) (w 0x25ec39f83f10959 0x20943414101922a 0x3ec2928c97114e 0x172427e8057003e))))) (q (q (q (q (w 0x7e2c78743095a 0x7c257410b87da 0x163c2038743114a 0x22ac07d88c8803f) (w 0x1bf4009401f803e 0x2292009c6971376 0xaa411b4119880e 0x7bc08486ba8237)) (q (w 0x49e1c281f2823b 0xea404a814f0859 0xc6c19681ef0d72 0x15c437482d9190e) (w 0x4be08b8e7a8253 0x23a2098c2ad04c5 0x301a09bc8ab0cca 0x325a038c0710cfe))) (q (q (w 0x49c42d413988ba 0x1bb42ae86fd0d86 0x6f413c41278b12 0x1584024413f837e) (w 0x55615c81b88093 0x11fa0b8c4c1003d 0x2d042dd417385f2 0x5de49c8ada82eb)) (q (w 0x14bc0bdc1250eb5 0x6965a48b4c82fb 0x14220d5c2d90e5d 0x243c46841b986ea) (w 0x18241ae830c83e7 0x1da41ad8b4d0ad6 0xa440108125072e 0x10340118700842b)))) (q (q (q (w 0xd1c67f87170212 0xd8c23c402384f2 0x45c167804c842f 0x219c48788b2846b) (w 0x2a3443c423790fa 0x19a443542438a4e 0x85401142598a4e 0x163c395814f029a)) (q (w 0x15c44d7813f09fa 0x1bbc072828b0522 0x13cc2404023956e 0x238c01142158896) (w 0x8e2ae874d1166 0x321423f84f30b55 0x8c1b186071692 0x4fc33682910516))) (q (q (w 0x1e8c2b889af0e0e 0x69436140238aba 0x229c41288b30aa2 0x11fa0d2c09f0132) (w 0x181c5a48c850bae 0xa4414588d106c6 0x69409f866d0046 0x1e8c2b889af0e0e)) (q (w 0x13b424040238aba 0x47c382896f142e 0x133414f864c823f 0x90c55384930eea) (w 0x21e4293881d10da 0x15ac26b8766834b 0x21ac0d2886684c7 0x21ac3df8455023e)))))))) (q (q (q (q (q (q (w 0x355c3ba411f90ce 0x168474989bd0a2a 0x16c451b8289034b 0x424362427b9172) (w 0x27f42dd42318462 0x13213ec6bb19fe 0xca45d7829f8c4a 0x17f2155c11f05b2)) (q (w 0x384c1948217030a 0xaae08f827b0556 0xaac45381271165 0xaae13d811f0aee) (w 0x122c1f589b902d9 0x286c01142ad8dfe 0x1f12011c0e50a0e 0x8c4538825052a))) (q (q (w 0x152c08f827b0556 0x395208fc5c50aee 0x6e213dc5b115d2 0x1c3c3ca84cd06e2) (w 0x149c40e855d0486 0x98a0dcc8790c0e 0x27ec18684cd040e 0x2a9a131c607132e)) (q (w 0x152c435827b0372 0x11020dcc11f0b8a 0x135c04d844f078e 0x17c429687590212) (w 0x1394273846b080a 0x130a14ac57709da 0x12042468251089e 0xa544c584950e5a)))) (q (q (q (w 0x26e44b78349042a 0x53437587250f0a 0x1bfc3828141029e 0x15dc43080530dfa) (w 0xa7a029c36305b2 0xe5437e899315a2 0x1cf2155c32905b2 0xd7c1ae82a503fa)) (q (w 0x211419480a70b8a 0x42413e42b191c6 0xd2401081fd049a 0x264c3758959190e) (w 0x53415883910dfa 0xb642bb854b029e 0x8647188450652 0x6241a680950461))) (q (q (w 0x1b9c37089bb0dda 0x44c15281fd171e 0xf041af835d021a 0x238c155802108f2) (w 0x29c2e28577108a 0x13e2010c32905b2 0x44c266853d024a 0x27ec0a7814d037e)) (q (w 0x25942fe8997061a 0x841b18607042e 0x15dc01182d90652 0x171408f81b904f6) (w 0x13cc4cc40218a96 0x53c0898a25099a 0x17f43c2899713f6 0x1bf416c8363042e))))) (q (q (q (q (w 0x8dc7498a691166 0x9ec01088a7104a 0xab2010c11f0372 0x265c18689fb028e) (w 0xd8c3038217121e 0x8446288d1137a 0x8608f81b904f6 0xc5c13e80d71989)) (q (w 0x18a401f82f30bde 0xa7415085571566 0x13243be86e91436 0x1c44553870f099a) (w 0x15742b885071926 0x20744368d5b04b2 0x18dc293886b08a6 0x21d443385770a96))) (q (q (w 0x37c427c40238042 0x324c26686630dfa 0x8c43c86650aba 0x219c43a886b08a6) (w 0x8e010886d103a 0x115c3ad852d0191 0x300c235874b0022 0x5045d98dfd0a0a)) (q (w 0x46046883d0aee 0x2a240088aaf053d 0xbb2008c54b1c7e 0x86c37780950d82) (w 0x18a438784bf06ba 0x155c559853d0c5a 0x1bf43be829d0542 0x1334264866309da)))) (q (q (q (w 0x19943bd8c930aba 0x842bb801108a6 0x2152008c6370046 0xd6c2e480d70c12) (w 0x19cc33c8551072e 0x264049835f1436 0xcc4199845908ba 0x1dec0168d390a0e)) (q (w 0x76414f403f8996 0x460108011115e 0x23dc029836304c5 0x14e41e88db1512) (w 0x2114471835d02e9 0xca442d870f05b2 0x1bf4374829d0542 0x1dec2ae8571154e))) (q (q (w 0x842a5805308a6 0x49a029c0110046 0x229c41288b3007e 0x15dc0088053115e) (w 0x5d2008c0230042 0x14e1af835d0542 0xb646ad83910c42 0x15c437e86e9137a)) (q (w 0x20b446288a50aba 0x840118011119a 0x154469640118a96 0x26bc313813f05fa) (w 0x454148828b0f2a 0x394337855d0ae2 0x1994260809f01f6 0x4410940218982)))))) (q (q (q (q (q (w 0x25404d861a8023 0x188427e829d0542 0x32608b81008047 0x3ee26081170215) (w 0x22043128101809a 0xb9c14f40118022 0x12b425e83aa823f 0x534272846b00de)) (q (w 0x26ec74e8141029e 0x2822093c58f0e86 0x3a740938141089a 0x5d62c7872b1376) (w 0x33544de81170ff9 0x6e60d1800f00f2 0x10421942178022 0x85e10b821284b3))) (q (q (w 0x157443787a30b59 0xb6406582638c0e 0x1ea41ee888f022e 0x220c27685390a0a) (w 0x3c66a88810982 0x13cc13140cb90fa 0x4a2131c3ad075e 0x98c1e68471024e)) (q (w 0x45c260855b0d96 0x285c447860705b2 0x3c66a854b0b8a 0x21f444088831042) (w 0x85c4318e190196 0x3802093c5770022 0x173c5ad84e104b2 0x5d42218103080a)))) (q (q (q (w 0x220c410818f177a 0x1cac44089510336 0x3c66a887d0b1e 0xf34238812882eb) (w 0x5d408b855b175a 0x222c59a858f0e86 0x21f40658c03024e 0x218c41085770a96)) (q (w 0x335444084c11c32 0x84c0088217001e 0x32e31288688023 0x21ac43a84531925) (w 0x1a2415f412790ce 0x1342ae86fd0e9a 0x90a0bac4ed0c4a 0x1a240f9421790d2))) (q (q (w 0x85c2ae86fd0e9a 0x5d42828625009a 0x194468417589da 0x1e470c81a30a0a) (w 0x6aa032c4ed02ea 0x1e6487884511c6 0x22e453d8aeb0b99 0x1c4422a807882eb)) (q (w 0x25ec2ae86fd0042 0x8dc10b81f30af2 0x1bf4312804d02ea 0x442a585c50aba) (w 0x32d4016402180ca 0x13d41b78aa2805b 0x1e606587f480cb 0x1adc2a880e50b75))))) (q (q (w 0xd7408981fd0ce6 0xe440198b8f06be 0x236c5448e3f154e 0x157437e88af107a) (w 0x2aca065c57912f6 0xa7a0bac53d0a7e 0x152c06586650982 0xe5416c80528357)) (q (w 0x209474983a70926 0x157437e81ab114e 0x152c065857912f6 0xb6402983908357) (w 0x23144de8d5b154e 0x1e406581ab105a 0x15742bc86fd12f6 0x860dc854b0042)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1761313),(8,129208119984314),(9,583992998906572183929797398953586816368650),(10,1753174),(11,128655813328993),(12,139102583791803),(15,1035876298645569558),(16,1040437079522041921),(17,279804674938864637916332949526),(20,128655813894240),(22,34155844185309317605638176),(24,126455515504783),(25,292766415130460182),(26,1058448728514551943),(27,34458186280152716219252758),(28,70726403676027652705550368),(29,108207716328598165709701184),(30,59485062437019639940397353020015870024),(31,31903804655747076494737547951375400992),(33,810742502202146849),(34,126456722931745),(36,309519165776228874478023884833),(37,12618036870511105531926),(38,14362820694),(39,4381532852081048213366829793575056),(40,105562713768000),(42,517972787932028935),(49,58830448975883),(50,18777373921610779675102397038678261789),(51,93698650796019504145473569),(52,1360118426701742121),(54,12322934004626561294353),(55,47834259308566),(56,32156760399552265980371310896859619160863998738455),(57,792727004046802990),(58,76171182126824892230271036),(59,15089792469102850433039),(61,1085473624411078809),(62,206715971502121),(63,32039338462675541940060166),(64,945861485199851553),(67,123323051687096784127180818),(68,247613398103517349159771635746),(69,6368924221690545797376028109258758),(70,16107331696),(72,1035907082354024490),(75,1080990358768574496),(78,117570950754779157617704983),(80,138551351017505),(84,1085473624813707417),(87,673512227711312025688995889160),(88,70729023424457031121371158),(89,15053052125886106181711),(90,106115422855214),(91,15090724700481686577166),(92,91282754853966965561966606),(93,11585073224685896048666),(94,4169360520861176045601),(95,1693422187086413912),(96,106114953076896),(97,132503030603822),(98,102815948431406),(100,1896078670947868737),(103,37782621648653506423570461),(104,9334489398843762212896),(106,13873563895874768879689),(109,355820107911782432),(111,16980517037),(112,134700644655253),(113,1080925486374404118),(114,43433863675930),(115,4612194978516896579613),(116,264949393471234821048244518918),(117,517972787999858726),(118,6287836686234260424157673910583306),(119,1824012830639841356),(120,1787947744971800582),(121,139104396075184),(122,139104396083376),(123,1135039057962623004),(125,6510272544),(126,139103052759068),(127,129205166882862),(128,117660227215392),(130,1080947479962943520),(132,1823976541990764550),(133,436897548205293590),(136,1396163717200396307),(140,463923544083587094),(141,1058472369222705325),(142,252553672137058329290067755014),(143,8523260555442218598432),(144,13873086568191142723640),(145,61484137663773996925431986227134291995),(146,1841990940500246534),(147,1080966171324792864),(148,2332729668066418176703913280028678),(149,132504104607790),(150,14228750536),(151,1396179112242405414),(152,1085493966584275117),(153,20605366676720917908702815054700265506),(155,8855473039376483287072),(156,508960090112991264),(159,166029410197518),(161,131954281152545),(164,14020088509196813967387),(165,25840872243214),(168,34457485285851971472023562),(170,1085497266796880017),(177,563013182924087356),(178,69520318695538267999698986),(180,1085473625216540847),(181,62678605619239),(182,7707625169157763201295759501131804),(183,1080992568865276009),(184,1035881246447894550),(185,14020088505350335438901),(186,1657386792058101839),(187,391843956457209870),(189,1598796560622239750),(190,34458297014635613919461382),(195,157232310468630),(196,157232310468622),(197,157232310435854),(198,157231907782670),(200,10470228001),(201,1522281003132542994),(204,139103724642491),(205,12886147105),(210,626470506329868685447876968480),(211,8855491060922825105507),(212,436897547668365329),(214,8855306451825036828784),(218,1504281447963033674),(220,864793390754570273),(221,931042134998164101646697111585),(226,810744701695393960),(227,94018043199622),(228,98416089710726),(229,1022419930287661190),(230,14905419600110310195234),(231,92918531571846),(232,9298240006262598221958),(233,815237854619844742),(236,508960090045816864),(238,18777373921610477886369351150615273506),(239,61147003104703472173903114312220278856),(240,37783101309057959738073122),(247,10847144907794660253702),(251,8671005645371652227118),(252,1139540460647653546),(258,68727195140188),(260,9335137998015013806255),(261,61484056442545548688442607980019204146),(262,116010557792371),(263,126446991630351),(264,12986944727638216384544),(265,1892466),(266,12987070831176561827872),(268,58337164568266198330064918),(269,37480390175749196260900892),(279,10994520702001000833034),(280,262457192598933338477446643718),(281,10994736881380184383498),(282,12483182615),(283,11807051219845809553440),(284,63225878364186),(288,129207784300683),(289,9298023806540368773178),(290,517946395894956054),(291,1053937981860438154),(292,8633913992795529773222),(298,157239759601690),(300,64383085141138172070207623),(303,11142342363015744405542),(306,869283246486446095),(307,141574081956652013061740298643342526529568),(313,14430134386),(320,792729752825872427),(323,93469629595694),(326,933974),(330,2268343350421034819254806426978886766280091101879699914762),(332,102816485367922),(333,1824012830304206920),(335,15503671382),(337,864771402066083873),(338,2271877479334687806636249575604240),(351,11806781000567619321888),(356,563003285104230429),(357,15053047625036465766440),(359,1761394),(362,37782879916581337239511074),(367,11289920815357093109778),(370,102816350888050),(372,1747451636638908488),(373,98968060182643),(374,990855697413922858),(378,869297542956982386),(381,5608458773935159451664),(387,842266599208919086),(390,522474735742189600),(391,270248417060716570),(400,102266258800655),(405,80273610948623),(410,117269494126184688160931874),(421,1414163272303001611),(423,129362183934707522983125018),(429,1837523629186318408),(434,1769969634775760968),(445,1139531664017473651),(447,2515266397298923014271456770277404),(454,1085463728806281351),(455,35738154893360),(456,175926223011872),(457,64475265903537215234865257122017591328),(458,1441187618644951072),(459,1751918947952836614),(465,14020088509202183315548),(466,1612415116274950179),(468,1769933346462318598),(472,837753100084658209),(473,15235440754),(476,8634040081488521805939),(477,8892118859784725340299),(478,139102651064474),(479,119311441690777),(482,67797402372312751034157163526645973002),(484,13208332681419567013961),(488,12027664488512367419398),(491,30226687684108831536250908),(500,864735114222420015),(503,67964407780034869500880107978954653728),(508,58830449360938),(509,206715971502168),(510,76471679362562207540445216),(515,463919145969901590),(516,13355924648407215857675),(517,1486230763086635018),(518,1486246156249423882),(519,139103993348301),(522,206715971502136),(528,139102986379445),(530,7564079388915934544008),(531,14094540954),(533,15705006227),(534,1745010702),(535,797233351043711040),(536,435806883542358030672054009992),(538,131951865233441),(543,1504246261309063238),(546,1504246261309030414),(547,1504245711217672206),(552,963886882650996851),(555,1842004685469474822),(557,14161436786),(562,72845344589573134576918664),(563,1035933471706832938),(564,1657386792527724592),(567,1657386792527921232),(569,1522263958689046546),(570,17531121683048928624328710),(573,1657386792527921200),(575,1711436585663037500),(580,1630361895557537869),(584,463918595677175822),(586,1711436585662906428),(588,15436791923),(591,31738103172507353634668578),(592,8855473066864206864431),(593,9298239962829606625341),(595,9298194926832661831741),(597,12618036865563303231567),(598,1540279456911474710),(599,1540279456911376406),(600,1540278906820018198),(607,1441187618846343197),(611,1612345298024603689),(615,9335133493862879035507),(620,12550815901),(621,8154433776309922652310),(628,1657386792259289136),(634,15052993577442286829597),(636,15053106169082507141192),(638,2147663886),(643,3408064),(646,37782621477511772579905570),(647,12322861933837510909966),(648,1139542662824951925),(649,12322888959833657655343),(651,43433863675926),(652,1823983689890152463),(655,213857293492234),(657,15436898419),(658,53332488683552),(659,105565598990393),(662,194620672491619),(663,194621209395299),(664,3758506006),(665,15705358563),(667,30225322435874200030887942),(668,14832697501),(673,98968060395688),(674,139102315430088),(675,1139526167331815457),(676,139102315413658),(678,869293696008708231),(680,1751932692922064902),(684,98967590625448),(685,5906292806),(686,413),(693,13282160193960348811304),(694,120960708722802),(695,113652309221987349571502152),(696,432),(697,131957033582792),(698,76171219020333934464827560),(700,420),(708,416),(710,17530678889124769464139782),(711,428),(713,424),(723,9298240006267967332527),(729,132506923581645),(730,105563317338145),(731,102816418185331),(732,32438948806682),(733,93702598165047053929267240),(734,12147884065),(735,1080994218401956012),(736,106114684551225),(737,9298240006267967209642),(740,2147696662),(743,990909579994415219),(744,120956816351346),(745,517972787932479526),(746,842274845479813235),(748,1085473625149415595),(750,34456525915544701768908806),(752,63779392733266),(753,23878424912839258813906959),(756,117270416639033157420859424),(761,139104395567219),(763,1135039055345377392),(765,139104060080243),(767,9335133493862543491187),(768,76171182131333993711485042),(769,307043588298061411508531429408),(776,309519165665512367493376073762),(777,106114348982425),(778,103375628089502813068115986),(779,32989308665882),(780,106113610686510),(782,102815948423283),(783,30225064149929771279769610),(785,26391433527334),(791,56628070440974),(792,1072090531617024569684957331485),(793,32989308600346),(794,2292159902540046377447467346436130),(797,12987192454206232166432),(799,63225945612314),(800,1010265462141132823407404638240),(801,916151800253308249208303517746),(803,76473450479738993033724019),(804,4237642504136466491768013975001586379323285538),(805,56628003291150),(806,2535548817784198423395765091368994),(810,175926222913568),(811,8855473044872833130538),(812,842257801975742578),(813,102816753729651),(814,869296444452053127),(816,134702188085363),(818,508960090113040416),(819,11806425149670160719904),(820,4169401058205087760416),(821,91276150149420264703877134),(824,116004315774998),(825,14315123789751604543522),(826,7084387457061372788762),(827,1396179108953767955),(828,15089887040847405711394),(829,8338874180054748971122),(830,32945368614000418885812230),(832,3547451),(834,96722736381093845670412320),(835,76473413370052224239362163),(836,1585320401323089952),(837,277331515939638287204775952418),(838,5682034072250747191318),(839,3514641),(840,8634112156672665083962),(844,4868238852423336363892571126292490),(845,10201186361),(846,247603725516224686323537100806),(850,70730646814484620961644594),(851,1085466478256726191),(852,11585037196439035723823),(854,2271877482961575959455378239143952),(855,139101778436253),(857,9297861653862831292448),(862,3350823),(863,247605539200129040543652315146),(865,562985691509030944),(867,3350827),(868,65289410679054060817121415),(869,63779392602162),(871,14020088509751536082989),(875,1139540462862491827),(877,106114483167377),(878,963881381267652723),(879,5838733338),(881,106114617385105),(884,3547447),(887,436892599731879950),(890,106114885968032),(892,12987070831177098330141),(893,1035908187906162790),(897,1396151621163098134),(899,3547457),(900,139102986346610),(901,277328795487568756363026300944),(902,3187043),(903,35738154893344),(912,3318099),(916,93702893078760104319565851),(917,3514703),(919,435612939515515381987260193317015376887824),(921,3187027),(923,481917599077490714),(927,3449175),(929,3514711),(931,869282696730730518),(935,1472695771055865862),(936,61479127524810860338346756622883373062),(937,58337312380965101916790817),(942,3449191),(943,83569326424090),(944,837701419682447382),(949,911200040096166663786538475568),(950,3481963),(951,111230510447945214348632144),(952,102816485163122),(953,102816485294194),(954,53332488609809),(956,307042983687456028022492430370),(957,4169401053807041175584),(959,129205167038618),(960,157236001505306),(961,71031291772857637833588850),(963,508963389251969080),(964,3449203),(965,247603725626923168463912583183),(967,1035880694209175574),(968,1693422187086413880),(969,7083986624050152865809),(971,517973337956999210),(972,837732755763838998),(973,8634112117639532363818),(974,70730646787462470421659686),(976,126454038577185),(979,13208386732862775025702),(980,508960090381549647),(981,132502963200105),(982,886435798775119739300476305455),(984,4126059831139285923338622190640939315199574050),(986,1053968764360220768),(990,13577366650333038239821),(995,70730646814484620961644603),(1002,886435798775146760898240577583),(1006,106115221422129),(1007,14765211723),(1011,3506368),(1018,1080966171056357408),(1027,517972784979501082),(1034,1288072925882269703),(1036,343),(1041,1139531664017686696),(1044,16107307089),(1047,9334921798840191492241),(1055,67133519155187911042231414372339908647),(1056,8117409653533988569203),(1061,9298240006267967611082),(1064,1062978719843836079),(1065,12987503206981721399328),(1067,63779258556504),(1069,11806479192865622130720),(1071,311),(1076,117660227149882),(1079,53332488675408),(1087,117657945448526),(1105,4612203994514123972650),(1116,16980517069),(1130,1035926881885814886),(1151,196819561537571),(1154,132504104575136),(1155,126451421356128),(1159,1441220604597854240),(1161,65289927264466360981422215),(1165,1693417239149862968),(1169,1693417239149863000),(1177,8855473062466563088465),(1178,3481959),(1181,12987070831177165439005),(1184,3547423),(1185,1058448728514674830),(1186,1360143715536330794),(1187,11806425149669892284448),(1191,11142315338119512449038),(1192,12886081569),(1196,170428664791078),(1197,1711436585125765173),(1199,1771099123350495248398),(1206,1441187617638187025),(1207,3514721),(1209,3481935),(1210,11437247061719987216406),(1213,3449143),(1216,563003285641101341),(1217,124806650757288),(1218,80273610948704),(1222,3481903),(1223,11878801440),(1225,3383607),(1228,2028471242300489109506482273075206),(1229,2332724718724998253256490438705158),(1232,2810143),(1233,62129319903288),(1239,3547439),(1240,106114617548960),(1245,3514655),(1246,12885688377),(1251,132504104665263),(1257,1425454),(1259,1612350795918393382),(1266,1035930179346415643),(1270,132505715417264),(1271,12416557208),(1272,203417369329699),(1273,96768432914478),(1283,102816753819802),(1292,13208332681419566997551),(1294,11142315338119445266446),(1296,128655746220089),(1298,1666400589322010674),(1302,1139544862251368620),(1305,14020088509751603503133),(1307,1085497266260017296),(1309,1139543212648317098),(1312,16980344949),(1313,16980476061),(1317,12027736546106740891654),(1318,2373289537630070031098943830769682),(1320,120960373448851),(1322,3416427),(1325,123617277192009961460531234),(1332,138546317779022),(1337,869290946961055897),(1339,11142315362309506465839),(1340,15906463915),(1341,128657626120396),(1342,1666447868993364018),(1344,8634112159971199967296),(1345,13873032533796874780768),(1346,1914056233065988110),(1348,131954281152569),(1350,68727194976312),(1354,11806479192865420607517),(1359,106115221397657),(1361,123616834470152191827386402),(1363,4362469408),(1364,1288061931168702486),(1365,106114751733806),(1369,13577312604388730871887),(1371,1585320400450560032),(1375,129206173646947),(1380,1612350795918622790),(1382,196819494387753),(1383,115462278439051),(1384,170430141235250),(1387,1288072926284955665),(1388,1630361895557636173),(1389,157236001505294),(1391,14765211731),(1400,792729753094414482),(1407,14765604891),(1408,14764564507),(1409,12550619187),(1415,1085473625417711761),(1419,1085473625417687185),(1422,132504104468625),(1427,111230030877634737438457904),(1429,106114214731921),(1434,1080969470195408960),(1438,8855274878243026100282),(1439,1058448728716075162),(1444,1441220604597805088),(1446,117269494144196338226946082),(1447,13429788193594314203180),(1448,122105197422654854925770786),(1450,12550750365),(1451,1040428282691068039),(1453,14765605011),(1457,106115020095641),(1461,14905446625006609326090),(1462,1040437628540108969),(1463,12550750355),(1466,108203104115611853010952271),(1479,1396179110363332646),(1480,29922832695026112912244742),(1487,126450280030247),(1488,1414199006430928938),(1489,13651113095330943262770),(1491,9664061455),(1492,12322888959833724805134),(1494,188022394642514),(1495,391843957262516238),(1496,102265051004955),(1497,1080966175620202523),(1499,1085496717980688557),(1500,12322934001327489499150),(1502,105557411618831),(1506,16980475997),(1509,842269899086971035),(1516,8375664084311025746090),(1519,102816753819818),(1520,85772108242972),(1522,224308023312483),(1523,128656954572938),(1531,13557522579),(1533,96768768532615),(1537,129207381500043),(1539,12987016787981905813536),(1541,1657386792527913008),(1547,11326751249810657181730),(1550,14362542169),(1552,106115221545133),(1553,96768768434215),(1554,1085494517279621265),(1558,139104395788469),(1559,106115020071065),(1560,960735165926058256496238886946),(1562,138548935098401),(1563,13208386729564038815782),(1567,130305752514731),(1569,96768767614991),(1572,1135033558256984169),(1581,12550594707),(1582,1053945129088696492),(1583,139104395952301),(1589,129205167055005),(1592,120959836577949),(1593,129206710657163),(1600,14094123083),(1601,1612350795918622758),(1602,68727195009084),(1603,1396179110363332630),(1605,98967590600782),(1606,126449072070695),(1607,1053940729431351434),(1608,14362542103),(1609,53332488618016),(1610,98967590600800),(1611,53332220182560),(1612,117581244339748101895807014),(1615,1035911480333361175),(1616,10201727009),(1620,1630433370859986986),(1623,170430141235238),(1626,6442835983),(1631,1819518574713471015),(1632,968367938397724810),(1637,106114617442449),(1642,14362001441),(1650,1842027227001487394),(1659,2069053383298060412922936460328966),(1662,11142698173774585741350),(1664,563012083009732650),(1670,132504104591520),(1690,12886147129),(1691,1288072927291637782),(1694,9335119933581074186256),(1700,102814740168782),(1706,8117382631936224346265),(1712,1135012667066310720),(1717,109417084915129649931599914),(1720,594245071879327059109264850984),(1721,170436315103254),(1727,837755299107913761),(1728,13208386729564038815791),(1730,85771571437601),(1731,1139544862251368629),(1734,102258474082319),(1738,10470162465),(1739,1058457524204880006),(1750,1134990677303369817),(1753,869295894964707473),(1754,12885540897),(1755,1135039063197065294),(1756,869295894763405457),(1757,96768164479022),(1758,132504104444049),(1759,76473450479738993033724076),(1763,1058470170803527819),(1766,1000289707586574404256400736290),(1769,138552827412569),(1772,1139543212648317083),(1774,9298212923639857995875),(1775,138548666663001),(1780,869290946692645017),(1783,72846414644858892733243558),(1785,1035945574924869696),(1787,126450682683407),(1788,131948911910927),(1789,128655746220065),(1790,139102315061402),(1794,139102986346675),(1795,9298023790046486437952),(1804,12886179873),(1816,106114617417873),(1823,1080966172868739123),(1824,1135039063197065312),(1826,842269349062525062),(1828,1080990361922691111),(1829,1414190210337841178),(1831,3800385094344209858585),(1839,1288072926284922897),(1847,1288061931168702478),(1856,157240564908046),(1857,1288055334098911249),(1862,170436315504696),(1865,12885540921),(1869,199018785882147),(1870,1288072927291588630),(1871,1085496715766096047),(1875,106114214764697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569750 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e2768689053d 0x1e623584c11759 0x22e43128a7b009a 0xd6c26486408197) (w 0x16ea0d5c215156e 0x339420a8b8f0402 0x1b3c16a81ab0d7a 0x32a0f9c2d90c0e)) (q (w 0x223c2c7874300a6 0x1e8c2bc897b03e6 0x21f42ae874d0f2a 0x208444188631112) (w 0x147a029c54b0022 0xba47378aa9012a 0x2cd408f40cb8436 0x14e010888100a6))) (q (q (w 0x201c16a81410101 0x11ac23883cd0252 0xb6408b8bad0ab6 0x3c66a858f0e86) (w 0x14c0078cd50982 0x218c444888110fa 0x152c01088211106 0x12fa008c2130022)) (q (w 0x1bf40a38361061e 0x20b401640218aba 0x44c0c5402d918a 0x13f403b85c880a7) (w 0x44c086812480ef 0x15b4026407780ee 0x47e047850e8103 0x3cc14482b90349)))) (q (q (q (w 0x69600885230c8e 0x19e414d84f50421 0x17b20f9c36f039a 0x7cc1bf860b05e6) (w 0x34456682530992 0x1a445538391156e 0x219c435852710e2 0x1bf431b886d103a)) (q (w 0x1e243ae855d0e9a 0x43434e42018af2 0xd7c0f381ed0812 0x2564295803306ba) (w 0x1fe440583290722 0x157437e880f1022 0x8416c857912f6 0x11ac52085ee8423))) (q (q (w 0x85e2bc878914f6 0x85c28282111009 0x22e410082d90042 0x440d2850714aa) (w 0x51c09188088043 0x13340ef41238282 0x49c332877d0992 0x219c229886d0aba)) (q (w 0x15dc31b81a590ea 0x80600888710042 0x79c56b814f0d31 0xcc5c7872f06be) (w 0x25c5448e3f0722 0x22bc41e88db11d2 0x163c4dd855d0dfa 0x846008857912f6))))) (q (q (q (q (w 0x114c4538825007d 0xd7467b403f8ef6 0x256414e82a10226 0xb6455380230722) (w 0x1bf445588d3106a 0x8e2bc897b0aba 0x301c55b84c903bd 0x5d60ba84530cca)) (q (w 0x13340ee863503bd 0xe44334835d0992 0x5d44538e93154e 0xfc011856111fe) (w 0x842bb86370422 0x15743be874d0dfa 0x4410085790eba 0x1bc0c28490807f))) (q (q (w 0x37f4273846b080a 0x5040a388090a0a 0x2cc237406f8796 0x18243298aa30b32) (w 0x2a9c28286050c16 0x20b445282bf1506 0x23344648561118a 0x1e543be86fd0042)) (q (w 0xfe008803f0aba 0x132414e81f30435 0x2b645538391159a 0x219c09387f5156e) (w 0x21cc43a88710d22 0x1d3437e886d103a 0x2ce2bc875d0aba 0x2b34204835f0d31)))) (q (q (q (w 0x2a2429580330e1e 0x1d7445788e911de 0x442838a550af2 0xe4295820a824f) (w 0x19a402681030972 0xb6419481d9062e 0x2cc09380230ac2 0x1d744bd8637012e)) (q (w 0x141c52a85790f12 0x8e0088021007e 0x13a42c382890501 0xb421d843d13a6) (w 0x2142ae877d114a 0x1e9c483818903c6 0x232446681231592 0x8c3da88cb10d6))) (q (q (w 0x26ec3ae878914aa 0xfc2c785790a0e 0xfba010c0110042 0x219c30381ab0a4e) (w 0x21b440e887910e2 0x842ae87950e9a 0x154456b40238022 0x7f40f582a50ce6)) (q (w 0x25641ae835f03da 0x238c42282d90722 0x8dc553890f11da 0x157437e85c50046) (w 0x15e44bd858f1376 0x1a2a011c0110042 0x2d2424a847f0666 0x181c1b1885b0d86)))))) (q (q (q (q (q (w 0x8c435882d11a2 0x842ae86fd0f46 0x1052011c5c50aee 0x1e8c26484cd0c92) (w 0x157442b877d0f2a 0x21e443885610c0e 0xb6436881d10ea 0x1d343be81751165)) (q (w 0x15dc47688f70aba 0xfe194870e8073 0xb401c809786c6 0xb601180210022) (w 0x181c2b083630619 0x21ac46488cd11a2 0x840088023005a 0x127c2448c928047))) (q (q (w 0x10541ba864d0992 0xca41c88acd0486 0x1d7452a8b4901aa 0x15e428387070f2a) (w 0x1a442b886070aba 0x2074439887910e2 0x434526402d90da 0x17c42f6835d06be)) (q (w 0xe44566853115a2 0x1d743c482d90652 0x14ac2bc87070dd2 0x238c42288f30ae2) (w 0x84011802d11da 0x8c01680970022 0x222016c0110042 0x1b3c1018ad9090a)))) (q (q (q (w 0x1c3c6428b4901aa 0x1e543d1875d14aa 0xd8c36185e10dfa 0x181c2ae85790a0e) (w 0x20b446288c911a2 0xb43da88cb10d6 0x8600880210046 0x8e244859d08dd)) (q (w 0x10bc27687930f81 0x16c42e280f30ca2 0x4401085230c8e 0x93c30f85c8805b) (w 0x16043cb8061068a 0xbdc2bc875d098e 0x12242118c928073 0xbdc01c825b0ef2))) (q (q (w 0x295443188831042 0x15e43ae84c70a0e 0xe60088021110e 0x1f1a044cb0102c9) (w 0x2ce43185250c56 0x3562768aff0ce9 0x29542c084050166 0x48e4448a810a0e)) (q (w 0x218c12880891c95 0x182c16986a48113 0x13b456c80890ef2 0x131c01c81230166) (w 0x20840168a811112 0x1714447888710c6 0x15c434085790eba 0x44010850714aa))))) (q (q (q (q (w 0x220201cc0211102 0x732016c021005a 0x182c06b8109159a 0x62435285f10036) (w 0xd1412783410b92 0x20842c0879700c2 0x26ec44388631106 0x15e43c4875d0b1e)) (q (w 0x2224540850714aa 0x132414d87768167 0x149424483e5169e 0x96c5e280d79926) (w 0x171444180b30b32 0x2a042838a55111e 0x147c64340b39112 0x12241f284c905d2))) (q (q (w 0x220c4108c930a4a 0x184431857912f6 0x1e5c2838a550b02 0x160420280d5110e) (w 0x2224540850714aa 0x51c282880081ab 0x2264318e4b0112 0x35c2768651111d)) (q (w 0x2cc06a85990112 0x15c434085c51106 0x2a0401c850714aa 0x223c01688890022) (w 0xb601088810042 0x222c440817510f9 0x15743be874d110e 0x842bb8011005a)))) (q (q (q (w 0x2adc26480ca8073 0x208443e8665180e 0x8c3a688631106 0x15743be850714aa) (w 0x2224443888b0ac2 0x22042c789bb1502 0x44010802d0072 0xd0c53e84e4805b)) (q (w 0x181c102847f09da 0x1dc0d540398282 0x20840a7887d0113 0x1d3401688631106) (w 0x13e2059c0210aba 0x10541fd84cd19ca 0x13cc277836b093e 0x2084102847f12b6))) (q (q (w 0x1e5430388631106 0x492065c55d0f46 0x16e40d5809505ba 0x16642c8821f10fa) (w 0x17240c4801b0196 0x220c41085230166 0x1d34016888710c6 0x842c789bb0aba)) (q (w 0x1f1c01088810022 0x84431802d0c0e 0xb3c43440218022 0x21ac010852701a2) (w 0x45c346402d90f2 0x504167804d0982 0x32e6fe88088167 0x1344de81170065))))))) (q (q (q (q (q (q (w 0x8405980cb04e6 0x22ca019c1470282 0x13b4272846b0956 0xb3c0268dd30d12) (w 0x1d0c2ae874d0282 0xcc46888ed0b1e 0xb60088021005a 0xce2488185006d)) (q (w 0x2ce16787810099 0xb406ac58f1376 0x5544e9402d8042 0x48e08b804a81af) (w 0xe4a051c0a313a5 0xe5c2c684ed06ee 0x17c069811509ce 0x1bf40198037080a))) (q (q (w 0xce0a0855d0f46 0x14641cb8b510bd1 0x157437e8b490126 0x105c02f807e824f) (w 0x11fa03fcba9088e 0x178a0aac5410a7e 0x77629884fd01b2 0x45c43588690215)) (q (w 0x841674201809a 0xb601680970402 0x12aa044c089111d 0x15b4235804d0982) (w 0x200404485051bfa 0x20840a08147029e 0x1d3444388631106 0x2cc2c787430aba)))) (q (q (q (w 0xb42c789bb0042 0x2204016887d0022 0x10740ef4021805a 0xe2c605402d875a) (w 0x22649189a30c72 0x3c66a84c50179 0xf5c2458088812f 0x1df404b87bd0c22)) (q (w 0x2262b0855d0f2a 0x3c66a806f1b69 0x12f420b870a80df 0x101c5d48491098a) (w 0x1cac0078cd50112 0x1bc0508db50b1e 0x6540cf817f0302 0x68c462882d008a))) (q (q (w 0x2f60dc802080df 0x12c423580f314f5 0x11943a1800f19aa 0x11c1628117031e) (w 0x317c05e8709192a 0x254470c819b0b1e 0x22941e5819501fa 0x335400880450346)) (q (w 0x6ea023c021001e 0x2544cd85e5089a 0x33540c688150962 0x15743ca877d001e) (w 0x25c2c787431376 0x138412c82a2812f 0x124420285cf16b6 0x300c04b81030306))))) (q (q (q (q (w 0x38640cd818f0f6a 0x3f4462882d12a2 0x2b242b081a3032a 0x1141e585790eba) (w 0x14ba04bc00f19aa 0x3bc53d87590aee 0x10fc020844d084a 0x13840ac84050546)) (q (w 0x12c4042846b0a8e 0x26ec0c7818d080e 0x66c2c787430e56 0x15e43ae8ac912a2) (w 0x17440078cd50796 0x233404b81171c32 0x3c66a88a5008e 0x21ac03788c5008a))) (q (q (w 0x68c0ca80fd0022 0x11e01080a10042 0x12c404a84c51335 0xf2c0c68407102a) (w 0x15f42ca8dfa812f 0x25c0c18491080a 0x321423f84230b32 0x3c66a85230c0e)) (q (w 0x1d0c4dd855d0f46 0x25e10f80450b1e 0x25406e8125010d 0x26ec0c688150962) (w 0x15fc1e440878e86 0x1c8c398840d08c6 0x124420b8061024a 0x60c08a810f1752)))) (q (q (q (w 0xf2c0448097010e 0x6540cf800f19aa 0x15e43ae858f0e56 0x68c462882d008a) (w 0x36d41b186330c2e 0x68c435806f008e 0x1852023c0110042 0x1fc39c87270e7e)) (q (w 0x5fc0c0814d08ae 0x1be0078cd50796 0x335444084c10ab5 0x4403fc00f1be6) (w 0x13ea008c021008e 0xe52010c7490dde 0x2cf443340478542 0x11e19280468113))) (q (q (w 0x139a029c09b00a5 0x97407940979096 0x199205eca3b1b7e 0x2241e5803700e2) (w 0x1d34436887110ea 0xe942c7872b0aba 0x1722038c5790eba 0x122c01040dd83ba)) (q (w 0x20e468088448043 0x472077c1bf0386 0x274a081c1ff037a 0x45c14f410f8052) (w 0x1fe405487da822b 0x6f4094411d907a 0x25ec04d814d0636 0x15e427e85c90a2e)))))) (q (q (q (q (q (w 0x1f8204dc54b05b2 0x78c18c832f0dc6 0x274c3df82b5050a 0x145c4bd8085011e) (w 0x45404d857909fa 0x14b4113817a8137 0x29a416a850d0bda 0xb6441288a71166)) (q (w 0x322a094c5790f12 0x2e9c2828b2b1aaa 0x1ae412581ef0252 0xe5c1d481af0ce6) (w 0xcb4191869b003a 0x15c0a0814d1762 0x13f42e485310636 0xb642bc897b022a))) (q (q (w 0x26c4538867104a 0x1304085409b8a96 0x26e04d82128217 0x1fac3ed80cf0fb1) (w 0x40c18d40cf8fee 0x40e16c8c87029a 0x3a6c1fc812517c9 0x4562c48a550452)) (q (w 0xad415485bd0085 0x4a60c783a1055e 0x37a402182b50389 0x10e0c789b1185e) (w 0x9d44a7852d0ea1 0x15c44d785790f12 0x14b417c85ec82b3 0x1d6c3ee894f02b2)))) (q (q (q (w 0x4bc0f481e508ae 0x1e244d7831d0296 0x14c40c0814d12f6 0xb643cc85790ae2) (w 0x335408b818f0a96 0x26620acc09b001e 0xf0c1e68bad0832 0x163c3a1855b0f52)) (q (w 0x1814365417b80be 0x2ee4434817a82ff 0x21ac3cc858f0e56 0x207443388751b1a) (w 0x335408b815910da 0x4a20acc09b001e 0x45c16c8531063a 0x1efa0c1c00f19aa))) (q (q (w 0x21ac0d083b10dc6 0x5644e9809b0306 0x4243ad883e82b3 0xd240a684570442) (w 0xb6431f86a90696 0x15c434085790f12 0x19aa0c1c1e9037a 0x1f740c182450302)) (q (w 0x4bc09489d30307 0x14c44bd89af063a 0x45c0c785790ae2 0x152c16c800f19aa) (w 0x2b7c5d6418d8136 0x309429c874310d2 0x219c74e8141058e 0x26ec08b81a10f7e))))) (q (q (q (q (w 0x274c0078cd50b1e 0x21ac6bf83b10086 0x26e04d8159031a 0x15c44d7818f0305) (w 0xb6408b8531063a 0x33542bc897b025e 0xcd45684159801e 0x7a429b808b0aa2)) (q (w 0x287440581fd051e 0x51c0a7814b04ea 0x15e44bd81170302 0x33542b88681135e) (w 0x141421a8229001e 0x7a408a840509ce 0x6040a7814d143a 0x22e2b889af0282))) (q (q (w 0x14c204dc09b0425 0x5c46541838b82 0x234c16a88ec802f 0x201c39481bd03d6) (w 0x15e44bd822905b2 0x820c6c571135e 0x1dc09b8c07013e 0x2e7c72481eb191a)) (q (w 0x1ca40a3814f037a 0x1d3411482d9100e 0x26bc2bc897b0aba 0x5c0c686370ae2) (w 0x7ac09740218136 0x1de0078cd502b2 0x862bc897b0042 0x4be46981e111d9)))) (q (q (q (w 0xd0c29b815511c5 0x7ac149828f0636 0x53c077812f14ee 0x4dc08588cc826f) (w 0x25ec2ae87a3002e 0x45c2b889af0af2 0x26ec56d80990f02 0x139a09bc9d30b1e)) (q (w 0x5562828a431952 0x566149828f0a6d 0x29dc0f5831b1766 0x4dc0aa880f1016) (w 0x2aa40a0814f0132 0x8a408b878115b6 0x84167804d002e 0x25ec2c789bb13a6))) (q (q (w 0x29542b889af0af2 0x23a209bc09b0b12 0x192c0a5812f825e 0x170418c418d8452) (w 0x29dc0f58289033f 0x1cdc0e0812f0373 0x15e44bd818d0302 0x4be0c78571135e)) (q (w 0x8a40c0864b0115 0x1854525840a8117 0x1cd438f8719022a 0x407883a90372) (w 0x26404981c105ae 0x22c74e842d0e6e 0x4dc0c78117025e 0x26ec3a1897b135e)))))))) (q (q (q (q (q (q (q (w 0x1342c785790ae2 0x8400b809b059e 0x166c01c402193a6 0x15743d1809b11da) (w 0x11ca01cc5790f12 0x22e2f885ed090e 0x115c39c80390a56 0x15e43c481170226)) (q (w 0xe607782d9029a 0x32fc2cf82250f2d 0x424081852b0bda 0x13f4643831b003a) (w 0x25ec13480ef0072 0x5340a785790f12 0x1e2416c864305b2 0x40200ec09b0af2))) (q (q (w 0x5c00e8039859e 0x1f200ec0210052 0xd9c33986070ad2 0x14ac47488d311da) (w 0xe5c00087350116 0x8e412781bf045a 0x1e54167863f05b2 0x1342bc87890aba)) (q (w 0x1e042e4810d0226 0x163c4dd8017003a 0x29cc4f7401d8136 0x10a449985bf0ede) (w 0x14145218e3109ce 0x15743be88e913ca 0xf203ec1410136 0x89420f85c701da)))) (q (q (q (w 0x161c2c08c93180e 0x1fe41ee840509da 0x37f42a484eb09ca 0x17b42358541090e) (w 0x1d3416c852b0be2 0x1e243ae897b0aba 0xe42c48a550af2 0x5040a3814d029e)) (q (w 0x3084539833c807b 0x10a42df81db03aa 0x2ecc2828a4309ce 0xf60a0807d007a) (w 0x29cc0d78de911a9 0x7f423d407d985e 0x19cc1968569171e 0x1fbc03e880f0176))) (q (q (w 0x14ec295857b11d2 0xe5c00087350116 0x8e412781bf045a 0x1df4167863f05b2) (w 0x15e43c4897b0aba 0x41c02685710d02 0x1e042e4810d0226 0x163c4dd801d007a)) (q (w 0x8401480170136 0x1e8403e880e8003 0xf608b8746803b 0x3354094831d0f0d) (w 0x26c40d6407d801e 0x1f4094818f0fe6 0x760cb801d033a 0x26c01080010052))))) (q (q (q (q (w 0x22ac14a8c068003 0x5340a7814105b2 0x1d34474883511a6 0x1e242c7872b0aba) (w 0x5fa010c8ed0af2 0x37f403ec64f08d6 0xe416c80210a0a 0x232404d89e50282)) (q (w 0x377a010c0010136 0x13b464b82ed0c7a 0x184c71881051052 0x1a0416c821f0692) (w 0x170c0a380f70ae2 0x404d85230236 0x13408b81708177 0x3be04d80ed859e))) (q (q (w 0xb464940bb8176 0x1234174802d88b2 0x14ec188891b1346 0x1ce41e8808b13ae) (w 0x23fc28f84570e36 0x53c089856102ea 0x1df43a68637029a 0x1e243ae855d0f2a)) (q (w 0xff2078c2d90af2 0x78c14282b51052 0x321c18d8085063a 0x25ec2bb80f109fa) (w 0x47a078c2d90af2 0x38c42738d3d080a 0x2ecc2828a43115e 0xef409683dd01e2)))) (q (q (q (w 0x1cac0108577009a 0x2ec20781410b1e 0x3ec000809b0a46 0x79c5c740bb81de) (w 0xe642a88673063a 0xad40d8805306d6 0x6d44528ba10692 0x25c2e18405043e)) (q (w 0x20b4462814111a2 0xb640a38809119a 0x3f403e80ca812f 0x46c29182d9012e) (w 0x1cac4dd81470282 0x1a042bc897b0b1e 0xdc452407d8ae2 0x1f4167804d022e))) (q (q (w 0x404d80bb105a 0x93c11840218042 0x8e408681bf00b2 0x26ec0c4801b0c7e) (w 0x15dc2c785c9006f 0x354010800104d2 0x323418d40218042 0xc8c5c840598a2e)) (q (w 0x18bc5c782210406 0x22c29681eb0c96 0x4fc22b875b0e72 0x15dc0a7814d030a) (w 0x44c2b889af0f12 0xb640008059022e 0x844e9857912f6 0xbdc618407d8136)))))) (q (q (q (q (q (w 0x24c110851f171e 0x8e441288a7191a 0x1f407281890c7e 0x163c4dd89d300b2) (w 0x26c010857912f6 0x5644a2407d85b2 0x22ac45388af068e 0x13f428b809900b2)) (q (w 0x15e44bd814f046a 0x26ec0598571135e 0x70c0be40978b1e 0x274c03e80968167) (w 0x4e2010c09b0042 0x63c01e407d899a 0x1da01ec00f19aa 0x2ee203bc9d310be))) (q (q (w 0x23a445584c102f6 0x8204bc8d3106a 0x192a00ec09b003a 0x335205dc1eb12ea) (w 0x3c2c7872b012e 0x60405d81810136 0x25ec4e98cd5022e 0x84007801d0af2)) (q (w 0x4440598c82812f 0x25ec07188ab191a 0x26ec74e85790eba 0x10b404980990b1e) (w 0x744e98097022e 0x26c0008577007a 0x76010800f19aa 0x1bc1e581ed13ad)))) (q (q (q (w 0x15dc452800f19aa 0xad40c1406f905a 0xf2c03680870f92 0x163c395882d022e) (w 0x33540c7806f114a 0x3c2bc875d1192 0x45c0c080ba80db 0x10b2037c00f19aa)) (q (w 0x1b44e9806f196a 0x23342bc897b007a 0x26c000801d1192 0x840078cd5022e) (w 0x3c0248cd48003 0x860c78cca803b 0x14ac4f280a90fdd 0x47422b87390116))) (q (q (w 0x171408b8113020e 0x5340a382d90136 0x2c4611831a807b 0x15e44bd8789007a) (w 0x400b82d9056e 0xa0c10f85b8807b 0xd3c4dd8189010a 0x415b82d9007a)) (q (w 0x1e5a01ec09b01da 0x6cc1cf40498f56 0xb540aa88ec80db 0x6f40f588d313ca) (w 0x201c16c81410e52 0x26bc2bc897b0452 0x26c2c48a550ae2 0xb3c085804c810f))))) (q (q (q (q (w 0x274c0438038812f 0x139a01cc017007a 0x29461f865d10a6 0x2e3c0f1828504fe) (w 0x90451b89c7063a 0x46c00082b70b66 0x15743a681410072 0x26c291857912f6)) (q (w 0x13f4621831a807b 0x33a052c57912f6 0xb647188ccb0366 0x294083803d01e6) (w 0x415b803905b2 0xd3a01ec09b01da 0x15dc01bc219006e 0x415b82690072))) (q (q (w 0xf601e80d5007a 0x1492058c31d162d 0x1b2c2398483090a 0x88410181cd05f2) (w 0x7ac325862f171e 0x1ce4045853b0a5a 0x4fc22b81090eb6 0x53c16c8113030a)) (q (w 0x15e43c4897b029a 0x274a059c571135e 0x45c059405980b2 0x15dc2bc897b00b2) (w 0x30c202cc2d913a6 0xbdc1cd82c70f96 0x147c1388b8f063a 0x89c1108e830312)))) (q (q (q (w 0x18fc4dd897b037e 0xb642c785790472 0xe401e89d300b2 0x1642e4809b0002) (w 0x3bc04d803d0072 0xa404389d28073 0x41c0524029802e 0xf615b80a90fd2)) (q (w 0x1644339859902e5 0xd141108b8f0406 0x1e8c4bd862f043e 0x15e465a851f0a1a) (w 0x1e3c5cf88d10aba 0x202401e89d3017a 0x20b44628147029e 0xb6404d85231192))) (q (q (w 0xf600080390052 0x15dc13482b7006d 0xf400080390052 0xc740d78b0e806f) (w 0x3a0c5c788090f92 0x1d7c4dd897b06da 0x23442c785790c2e 0xdc4e980bd173e)) (q (w 0x148c16c8029007a 0xa604d80390002 0xde27e8cb513a5 0xb3c60e81190099) (w 0x8d404d88c90152 0x202411a8037007b 0xa401c8001028e 0x60a014c02901aa))))))) (q (q (q (q (q (q (w 0x335408b818f056e 0x416c8077001e 0x63c68640378052 0x1ce40c9856e8073) (w 0xf0c2a884570ec6 0x12b4455814d079a 0x25ec03784c10ab6 0x15e40a587950e86)) (q (w 0x45c2e2855d0b1e 0xe44e9800f19aa 0x60400080370136 0xb1c0cf40378052) (w 0x15e44bd8ba7191a 0x45c0c7842d013e 0xdc02cc00f19aa 0x404d803913a6))) (q (q (w 0x126401e40378052 0x217c037403d8136 0x51c404803d13a6 0xdc464800f0002) (w 0x274a01bc09b0052 0xa401b803900b2 0x13d2000c0010136 0x301c2c6844507c2)) (q (w 0x21b443380890fea 0x1cac2ae874d10d6 0x4940c288750b1e 0x1a44031810d0226) (w 0x19f2014c81d10e6 0x17c41fc858105b6 0x1394273846b080a 0x21ac4338c0709da)))) (q (q (q (w 0x15e43c4855d0e9a 0x1a4443a858914aa 0x21c443984fd00aa 0x18c014809b0002) (w 0x404d88730d22 0x202014c14104d2 0x219c60384ed00e2 0x50443a855d0e9a)) (q (w 0x404b886a806f 0x21ac0148036807b 0xba2014c0010136 0x122c56c851f156e) (w 0x219c3fa8c07012a 0x21cc435881d10da 0x162452a855d0e9a 0x163c4dd818910ea))) (q (q (w 0x26c34880290b92 0x1e0402682cf0002 0xa62c789bb0052 0x44c086874f07a1) (w 0xb440744037822e 0x13f418d809905b6 0x21ca026c57912f6 0x7ac2bc875d0f4e)) (q (w 0x8d402cc09b10e2 0x443a802913a6 0x1c617885dc80df 0xc6c18c80990126) (w 0x16403785c909fa 0x21c401489d303d6 0x21d404d857912f6 0xc7454f40298002))))) (q (q (q (q (w 0x33546bf83b10f0e 0x21c443a8029001e 0xa604d800110d6 0xf202cc0710631) (w 0x13d43ba403d846a 0x163409286d5054e 0x18c111809d040e 0x3634072864b0c5e)) (q (w 0x1eb43ce83e310ce 0x2074436838303d6 0x1d74439886b10e2 0x1a4401485c50af2) (w 0x434089809b007a 0xb2443c406f8002 0x37bc124844901be 0x13d4030812480e3))) (q (q (w 0x166464987970b02 0x157c2ef85db0892 0x78c3ce8c3707c6 0xadc05487ff00e2) (w 0x4343f0806f13a6 0x20744368113020e 0x1d74439886b10e2 0xa42c48a550af2)) (q (w 0x404d803d0d22 0x87c0248c3680df 0xadc142828303c6 0x13f40428d8d13a6) (w 0x21cc438803d00de 0x26c00085790eba 0x7ac0cf40498052 0x45c3df89d3058e)))) (q (q (q (w 0x3c66a81a10072 0x25ec0148049031e 0x21ac04d88710af2 0x16418d40298002) (w 0x12602b81eb0132 0xb7c1268293182d 0x60406c864b0c5e 0xc6c18c82f10ec2)) (q (w 0x21c440e886d03d6 0xf40078cd5022e 0x42bc897b10ea 0x844e940598136) (w 0xf40d087bf00b2 0xc62010c00110d6 0x7ac2bc897b0162 0x1efc010803913a6))) (q (q (w 0x33540d08d7f022e 0x26c438803d001e 0x2daa010c00110d6 0x18bc02e824d0212) (w 0x43408981850c96 0x17c09283c48073 0x301c5dc86ef0916 0x21b40c288670fea)) (q (w 0x15dc4358871103a 0x15743a688750052 0x44c04d858f0e56 0x69201ec001021a) (w 0x25402cc1250356 0x21b401e818910ce 0x15dc4358871103a 0x26ec2ae874d0052)))))) (q (q (q (q (q (w 0x434089809b0b1e 0x1df4016403d8002 0x17c5dc402d8aba 0x16202ec0950312) (w 0x1efc15a80a505b6 0x363472f805313a6 0x172427e805710ce 0x21c440e886d007a)) (q (w 0x84014857710d6 0x163c4dd855d0e9a 0x101a010c09b0002 0x335408b886710d2) (w 0x26c4388021001e 0x6ac43c40218002 0x207443680b701e6 0x1b43df403d8ffe))) (q (q (w 0xadc054803d011e 0x1d34010802910d6 0x1f842c789bb0aba 0xf60008867020e) (w 0xf44e9803901c9 0x26c438881d10ce 0xa601485770002 0x1efc0d9832f0fc1)) (q (w 0xc741d088671cbe 0xadc14281e30632 0x25ec2c789bb0042 0xa427e80850af2) (w 0xa427e83210002 0x25ec0cf40298002 0x274c16381eb0af2 0xec402181170f7e)))) (q (q (q (w 0x3c66a81a11afe 0x21c40108029031e 0x6000886b0136 0x1ba40c380490315) (w 0x271c4e940219282 0x22ac5348ba28053 0x10e68689d2807b 0x180c264802d05d1)) (q (w 0x32041fc402d80fa 0x15e43c485f108d6 0x2f840d4880480a7 0x18ea02bc7d90f72) (w 0x1acc02b8dad09ee 0x1b615a89d280b3 0x274a037c23f13a5 0x7c44e9407183ea))) (q (q (w 0x20613f89d280ef 0x91a043c2b313a5 0x8f44e9408984d2 0x2562a689d2811f) (w 0x274a04bcaf113a5 0x2fec4e9409b9286 0x29663589d2813b 0x274a054cbd913a5)) (q (w 0x5a44e940b19796 0x2ee12089d28167 0x274a05ec3bb13a5 0x2cfc4e940cb96ae) (w 0x35674f89d2819f 0x274a06cc26918b9 0x8244e940e390a2 0xc6134803081db))))) (q (q (q (q (w 0x274a077c68713a5 0x1a9c4e940f1871a 0x4063c189d281fb 0x274a081c5a713a5) (w 0x39144e94035806a 0x44609889d28217 0x335208acb6d13a5 0x1d7464c4119801e)) (q (w 0xb62b08579005a 0x46e2a0853b0bd9 0x239a08ec6250029 0x232c47788ad02ea) (w 0x47e2ae877d0e9a 0x1142094c1a711d1 0x37f40bc849b01f2 0x358435240f98a0a))) (q (q (w 0x4be52d82ca825b 0x42098c5a31ae1 0x260445940018002 0x2008c8a5100a) (w 0xc1c1ab4137867e 0x166445788ab1816 0x38e000806f01c6 0x4640008e8106ad)) (q (w 0x10140fb80850922 0x403785230b2e 0x13741bd83528273 0x40c09c800506ae) (w 0x148c071806f0b2e 0x196c1fe41398002 0x23244078453032e 0x38c09c88e9110e)))) (q (q (q (w 0x15742b8877d1282 0x1bc291810316aa 0xb3c00c40e38002 0xb444341398002) (w 0x14470c828703c6 0x4e4441888b1102 0x1bc2bb863716aa 0x104c300402d8002)) (q (w 0x2c403b8101019e 0x1dcc4c18aab0102 0x4081806f016a 0x78c6418886819f) (w 0x33c4458051050e 0x24d401681030a52 0x4071806f0b26 0x38641948684805b))) (q (q (w 0xb41c1806f16aa 0xb6000855d0dfa 0xff44578ad70fa5 0xe6c0a0806d1052) (w 0x31407784cf06aa 0x400c800f021e 0x2dbc3308a2c80a3 0x4028861d06a6)) (q (w 0x141470285fe80a3 0x1de2067c00109b2 0xdcc1fc841b06de 0x2b343cb839101c7) (w 0x23a440988ef0252 0x24d42ae86fd107a 0x2dc27a40ef8b26 0x2adc0a3cc07087a))))))))) (q (q (q (q (q (q (q (q (w 0x59443e88010076 0x220c44588811502 0x25042ae874d1042 0xee2c989350ae2) (w 0x42958b0300a5 0x1960328c06829b 0x22ac5538391156e 0x27c40a688d3101e)) (q (w 0x1d3437e8be708d6 0x5362bc87890aba 0x41466083bf0d91 0x19442a284ed0a02) (w 0x17ac2cc840508d6 0x1e24295879707f2 0x187a082c21f0af2 0x11c2e4805d053a))) (q (q (w 0x20d446988ab154e 0x181407082ef020a 0x133c51685ff038e 0x1bf40a6814102ba) (w 0x25cc2b889410aba 0x87c06780ef0b26 0x2a0a070c0010c6e 0x52082c7950a22)) (q (w 0x3bc08280e103b2 0x87c2ae80cf0076 0x1b5a067c637023e 0x13642828dfd14f2) (w 0x386000815b0d5e 0x33a032c065154d 0xb42b8894100a2 0x316000808f018a)))) (q (q (q (w 0x14406280e11c31 0x31601685711282 0x13d412b86c7045d 0x15846038b2708de) (w 0xec400805d00fa 0x2204443887d166a 0x1df43a688831116 0x25cc2b889410aba)) (q (w 0xee09b8e190b26 0x42cc81f90b6d 0x229c7498266819f 0x11bc6058ab30542) (w 0x158447f8023019e 0x1db449a855d0efa 0xe42011c52b0b26 0x234c40788ab00ca))) (q (q (w 0x1bf403e8023106a 0x45aa855d0e9a 0xdcc26481f28047 0xe445668ab701a2) (w 0x23a44098a890252 0x8c41e88db115e 0x15743a686fd020a 0xec30e8593126a)) (q (w 0x2d5470c8637023e 0x250402880c50002 0x31c2011c02d0ae2 0x8142c284ed080a) (w 0x14c29588ed0b36 0x56c26c82cd0c86 0x15e43c485930eda 0x28843c840518002))))) (q (q (q (q (w 0x15743ca88f302de 0x14fc422814680cb 0x228c6b583f91592 0x15743a6852b0f2e) (w 0x1db449a85711282 0x22aa062c07d0b26 0x314067c8ed01ce 0xfe421c80b681cf)) (q (w 0x23dc09481ab0592 0x39c41e88db115e 0x15c44a0855d0e9a 0x14407b8197016f) (w 0x14610f8017021e 0x1e9c06e831300a5 0x223c47683290a56 0x4dc2c989351166))) (q (q (w 0x234c023864c81bb 0x228c1d18163110e 0x1e8c37e807d01ba 0x17dc2f040dd8aba) (w 0x11ac4f880dd0252 0x2dc07b815b17ce 0x403285790f12 0x2324720879681bb)) (q (w 0x1145ba814281cf 0x39c06e81191b6a 0x87c047805100ca 0x1460008593126a) (w 0x11d206ecb550001 0x62427e80d300c6 0xa241268073010a 0x2b243b581e3004a)))) (q (q (q (w 0x1df429585610f4e 0x24d42b889410aba 0x2dc06781370b26 0x28cc2648130804b) (w 0x2adc49d8acd05a2 0x4a432185f7042a 0x9445788e911ee 0x24d42ae87a30e9a)) (q (w 0x65c2bc87890b26 0x5c08780dd01ee 0x96016802300a2 0x1afa031c39100e9) (w 0x2344062804700ba 0xf41b98377094e 0xbbc07b803b0236 0xd4c2db815b059a))) (q (q (w 0x157437e806306ae 0x164c4b985711282 0x19402885790f12 0x11201dc001026e) (w 0xec08c8db516ea 0xee0328593126a 0xe441ab815b0945 0x9401d888b0286)) (q (w 0x157437e802300a2 0x2011c001005a 0xb84000402586ae 0x11e14c80008077) (w 0x2028c23b0001 0x57c000405d80de 0x1960ae800080c7 0x2037c15b0001)))))) (q (q (q (q (q (w 0x55c000407386a2 0x2160a9800080eb 0x205bc3530001 0xd5400040c586b2) (w 0x34e09b8232819f 0x2047c08f0001 0x1dfc00040e785ca 0x416528800081df)) (q (w 0x208fcacf0001 0x26c00041318baa 0x51e50380008137 0x20a6cbdf0001) (w 0x316c000414f98e6 0x5565fb800082a7 0x2052c0a50001 0x2c400040a98152))) (q (q (w 0x55e09b837e8163 0x20acc1370b19 0x4dc0a8415b9a92 0x5760e5800082a3) (w 0x20afc6590001 0x196c00041639b8e 0x5a62db800082cb 0x207fc0ff0001)) (q (w 0x36400040d581aa 0x3b6076800081b3 0x20b7c42b0001 0x136400040b5816a) (w 0x5d609b863082e7 0x20bccbb70001 0x1dc4000417b8cf6 0x5fe3b9800082fb)))) (q (q (q (w 0x2080c1010001 0xd400041038206 0x6600c8000806b 0x2085c10b0001) (w 0x44400041819082 0x60e41780008223 0x2033c0670001 0xbd400041858332)) (q (w 0xce09b80328003 0xe2024c1370091 0x4dc0104039826e 0x20240ba828c8043) (w 0x45c0b88881137a 0x38400c80150ae2 0x1e0209bc023059e 0x20b445288d10066))) (q (q (w 0x43c46488c51102 0x542b8894101f6 0xb40118137059e 0x8e01182ce8067) (w 0x1e02008c6650021 0x15c44a080250282 0x8e0198023002a 0x43c047807917cd)) (q (w 0x1bc30c8d848067 0x43c08c818f0066 0xce011802d1032 0xf2c5f381170ce1) (w 0x38640228db500de 0xb408c808f0066 0x202c00e40338046 0x10d461a880f0ff2))))) (q (q (q (q (w 0x43c00c80dd032e 0xca4298401d801e 0x31408b82cd00fe 0xcc00e8e1900de) (w 0x76011802d0232 0x43c4de870f1101 0xb609585748047 0x2744f684db0841)) (q (w 0xa61ea812b0052 0x2b5c2cc80d70f81 0x2a04444887d0b06 0x1eda019c05d043e) (w 0x7cc4b6820705f6 0x94c02b863b09e2 0x14ec0db86550862 0xc244f885eb0276))) (q (q (w 0x193c210846b0c0a 0x136c25b802b0f36 0x2744f68dbb0b32 0x1d3437e821f01ea) (w 0xf742bc87890aba 0x1db4019803f07aa 0xa42b889410b26 0x44461683b50932)) (q (w 0x23c03281c700ba 0x95400e814100de 0xed40148033131e 0x1db42b88941185a) (w 0x23c03281c70b26 0xa600e84990282 0x1564019c25501e1 0x250400e81110052)))) (q (q (q (w 0x23c03281c70ae2 0x250401940298282 0x10e464940338ae2 0x21f470383f90312) (w 0x15c44a08a811112 0xfc4c78574807f 0x4440148033005a 0x1940e3821f003a)) (q (w 0x1740a0806f011e 0x2a5456680e28053 0x1ed401188090f2e 0x20b446589bd1102) (w 0x24d4014810f1192 0x1bc2ae85930dfa 0x87c00e85c5019e 0x50436f402380ba))) (q (q (w 0x8c1678015019e 0x23c647810a8047 0xa602e802300e6 0xb646587b500a5) (w 0x18ec22480a3018d 0x263c3648c93036e 0x12cc25a808309da 0x38441188b9185a)) (q (w 0xc0405981d70262 0x141dc8be705d6 0x15743a68073011e 0x3774476403380ba) (w 0x17c454080330c0e 0x11ac2bc86cb0f12 0xbac059802d17ce 0x740888029000a))))))) (q (q (q (q (q (q (w 0xb34047805d043e 0x2f9a014c02300e6 0x8c039802908b6 0x162011c05d011e) (w 0x157425c874d009e 0x2b5c3e440298d66 0x15c40148941114a 0x21c01a83010932)) (q (w 0x72417581650186 0x1bc03280b109be 0x165c05b80ff0282 0x7429180ed0176) (w 0xecc0b140298046 0x1dc0808d97029e 0x3f42a18081012e 0xa405b804701ce))) (q (q (w 0xa6011801d0222 0x149431d84b91225 0x2202016c55d0e9a 0xb2019c12b131e) (w 0x208c616849909da 0x4b2016c3010222 0x724019802d131e 0x59405b8169059a)) (q (w 0x2c409580c3010e 0x74012806300ca 0x47a014c0290046 0x1dc0e7806b08b6) (w 0x3f42a1808113e6 0xa405b804701ce 0x8e00e81110046 0x7406a80a51c31)))) (q (q (q (w 0xb600784988053 0x36d45f383cb0ce1 0x11403780bd022e 0x10c0cd8e1912a2) (w 0x8c0c781190052 0x53409a401d803a 0x221a011c05d006a 0x74a014c87d0246)) (q (w 0xbfc1cd403380ea 0xac04d403585d6 0x6c2e44027804e 0x6e2c789bb0312) (w 0xae03280630df5 0x43c0b9819701ed 0x18941dc403f830a 0x323c02e808f003a))) (q (q (w 0x84c067808f00ba 0x52023c025003a 0x50400e86250dbe 0x1bc70c404f808e) (w 0x7202bc18500a7 0x3864039805d007e 0xfe023804f00de 0x21406180cb0215)) (q (w 0x63c0218e1912a2 0x11c00e803f009e 0x43a01fc01d0426 0xcc0b44059832e) (w 0x57401380228067 0x1b41808ca11b2a 0x260c0548399016e 0x61408a80b50206))))) (q (q (q (q (w 0x11c029818f003a 0xe72011c04f007e 0xcc04b8095029a 0x16407b4027810a) (w 0x15c0c7803f004e 0x740238023009e 0x194031832a8047 0x4640a08117085a)) (q (w 0xa1c0518950804f 0x74011802700e2 0x8e027803f008e 0x38640618085012d) (w 0x63c011804312a2 0x84c01f8047009e 0x2e9c05c401d803a 0x552011c593131a))) (q (q (w 0x17ec13080890b16 0x33c1758009003a 0xce17580ce804f 0x87c01181b10181) (w 0x307400884a0807f 0xed41ed84b7002a 0x414213850b093a 0xfc0028191011a)) (q (w 0x8c028800d1656 0x33c1068153043e 0x5bc019801d004e 0x3602002c0250066) (w 0x4647688f31892 0xa5c12f820f04e9 0x8c32b88ae8047 0x742338593131a)))) (q (q (q (w 0x622002c21f000a 0x2ef4013c4fd0072 0x1600280248067 0x9a01cc21f0049) (w 0x2084019403f9bf2 0x1f9c4dd8577110e 0x164c4c680228067 0xb4418f83148047)) (q (w 0x20f42bb803e8087 0x3c07c8e18807f 0x3732023c18f0336 0x192c31180690a32) (w 0x13e0f58593131a 0x13c028c21f0189 0xc6c16682db05a2 0x208444181eb195e))) (q (q (w 0x45c2bc897b110e 0x15e5cf801c809f 0xc6c12f82cd00a1 0x45c02781a300ae) (w 0x25ec2c9898d0232 0x13e0a1801d0af2 0xbac07980090111 0x9406785f30bb2)) (q (w 0x142d885fa8013 0xb4430586a480a3 0x134086811301d2 0x7ac2b285d30266) (w 0x208444188890faa 0x1362c98935110e 0x1d8c305856b0829 0x34428f8b91099a)))))) (q (q (q (q (q (w 0x160c2c288c900be 0x13f40c48599021a 0xa2c137826b0bf6 0x7941948aa711ce) (w 0x26ec0de81eb03d2 0x1db42ae87950b1e 0x146202bc01d0b26 0x235c5a8895905b6)) (q (w 0x209409940599072 0x1642e980eb0a7a 0x26343258945013e 0x15e44bd80430b26) (w 0x3ac29e80e880b3 0x9c08681130522 0x163c4dd84fd0c5e 0x6fc2bc897b0086))) (q (q (w 0x1741368aa680bb 0x146413c405980b2 0xb6c5a8811301d2 0x256455381fb0632) (w 0x234c47388d50652 0x15c0218059106a 0x263431b85c501be 0x742bc897b0b26)) (q (w 0x2431b8051009a 0xc62004c01d000a 0x2cac3f2869b020e 0x14604f8ba71916) (w 0x7ac2bc897b0c96 0x1440134057803a 0x740f58057037e 0x163c4dd81790aee)))) (q (q (q (w 0x2ba02bc57912f6 0x157c16480ab015a 0x1054464880f0f9e 0x327c1888ea71656) (w 0x1a3c27e827504f2 0x26342ae87950b1e 0x37dc00e405d8b26 0x1a401c805c80d3)) (q (w 0x15c47688d50c0e 0x242918179003a 0x4fc0134057800a 0x164c4c6858f1376) (w 0x2d3428f8318804f 0x229c4128043154e 0x15e44bd8bbd1d26 0x7ac021c093013e))) (q (q (w 0x742bb802700ae 0x10541f5812e80bb 0xca41c881fb151a 0x23b444388d50c0e) (w 0x1e5402e883511a6 0x242e2855d0dfa 0x15c291800502f2 0xb44191831480af)) (q (w 0x2b3429e81cc80bb 0x88c2958d810212 0x9c08681130456 0x263427e813f0c96) (w 0x7ac02e8593126a 0x1e2a034c57912f6 0x1e5c3118257104a 0x14ac16d8acd01d2))))) (q (q (q (q (w 0x27c456803d114e 0x24d402e80690132 0x15e43c4897b0b26 0x11ca01ec01d03d6) (w 0xfac2b587630e66 0x2a3420a86cb0906 0x1e540f283110626 0x1052035c6070aba)) (q (w 0x9e4074832d040e 0x44c035805d04ee 0x26ec27e8adb021a 0x26342ae87950b1e) (w 0x234c2bc897b0b26 0x23b46fb860711ce 0xf62e2801d007a 0x1a7202ec04300d1))) (q (q (w 0xfe402a85a300b6 0xf202ac64b0f2e 0x16004800500ae 0x1ab2004c0e900a9) (w 0xe2c101824d1106 0x36d202ac62f0c96 0x29c02a4057813e 0x18bc14483a112a2)) (q (w 0x15618e818f0b8a 0x9d2002c02d0009 0xe6c144839d04ca 0x107414d402d843e) (w 0x8143ac8567090a 0x16a4296846908f6 0x28943d885ed051e 0x25ec2ae877d0c0e)))) (q (q (q (w 0x16e2bc87890236 0x1401281470059 0xb600e8593131a 0xfa011c0230065) (w 0x8c474858f1376 0xb400e8025043e 0x3641818d868047 0x228c00b402d83b6)) (q (w 0x164c49a80110072 0x2640044011805a 0x190c0348acd05b6 0x236c47b812911de) (w 0x24d41778011107a 0xb42bc87890b26 0x1db43ef85848013 0xe8c276859b0b26))) (q (q (w 0x1e8c47488ed11ce 0xb400480390aba 0x461f180368013 0x251a00bc1eb00b9) (w 0x5c47488870652 0x8c2ae86fd0012 0x188a004c005003a 0x2a142c9401783d6)) (q (w 0xa2416380908047 0x33c10f803b006a 0x24002801d004a 0x7406d88aa804b) (w 0x22a016c025110e 0x13f456d810d0626 0x163c4dd872104de 0x19da019c5790f12)))))))) (q (q (q (q (w 0x9e404985190a3e 0x15e44c6897b0066 0x2d34386852d0b26 0xbbc00e802d16a2) (w 0x234c41a8577000a 0xb601c8025110e 0x9a019c10d0ced 0x7ac01285770086)) (q (w 0x5a012c01d005a 0x51c1cd402d8072 0x8ac0f2861e806b 0x8c13b84fd0446) (w 0x8e6fb8593131a 0xce13780330a31 0x26012803d0011 0x234c41a82ef0045))) (q (q (w 0x5140ab83908047 0xcc27e81890a3e 0x2d445a682910516 0x8c1448035110e) (w 0x234c47380090c6e 0x26ec00282ef106a 0x25ec2ae86fd0b1e 0x8e00e80250af2)) (q (w 0xa2401a80590099 0x7ac0048637005a 0x7401280050046 0x8e0a3839c8013) (w 0x7402280570c5d 0x14004818f0046 0x7045de8054804b 0x25ec657831b0716)))) (w 0x45c02281eb0af2 0x8c08c82ef003a 0x940028009031e 0x4b))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,106113409359986),(2,126455918051443),(3,98967590600839),(4,126454172901408),(5,98967590600843),(6,98967590600851),(7,1761313),(8,3874167575284885413898),(9,583992998906572183929797398953586816368650),(10,1753174),(11,56628070441002),(12,16980295873),(13,2147696647),(14,46),(15,1035876298645569558),(16,15975393834817995145238),(17,106115020095642),(18,132506587447411),(19,477438188504481806),(20,12618608879891255058496),(21,126454240165990),(24,126455045546031),(27,2878016373706805403658),(33,7084067664102689079311),(34,126456722931745),(35,1139516269176709153),(36,93695957341679168772030479),(37,12618036870511105531926),(39,8855473088858331963425),(40,93698872274088707007758351),(41,12886171681),(45,2535585960821560013709286469656610),(49,1269899),(50,1269907),(51,11437674927875655442465),(55,1286299),(61,1085473624411078809),(62,62128917127200),(80,138551351017505),(95,1693422187086413912),(100,1896078670947868737),(103,1458330),(105,1342130966025822218),(110,1392797),(114,43433863675930),(119,15772000410),(123,1135039057962623004),(124,76472454017751105366335603),(125,6510272544),(140,704545),(142,1892438),(144,13873086568191142723640),(146,1841990940500246534),(147,2535548808111094594869019747147782),(151,20771459324013159049212607835098382370),(156,16980123762),(161,131954281152545),(164,14020088509196813967387),(165,25840872243214),(166,12416622762),(168,4206235996806088712202),(172,1254504712646430900230),(173,10402971726),(175,84671657459826),(181,62678605619239),(182,7707625169157763201295759501131804),(185,1458333),(187,391843956457209870),(188,132506923581613),(189,1017928976453288050),(190,12147966066),(191,12148097138),(192,990879889489084531),(193,1139516819335487633),(194,16980435137),(195,157232310468630),(196,157232310468622),(200,10470228001),(205,12886147105),(232,9298240006262598221958),(258,68727195140188),(265,1892466),(306,869283246486446095),(359,1761394),(434,1769969634775760968),(455,35738154893360),(500,864735114222420015),(534,1745010702),(536,435806883542358030672054009992),(575,1711436585663037500),(599,1540279456911376406),(600,1540278906820018198),(636,15053106169082507141192),(638,2147663886),(649,12322888959833657655343),(651,43433863675926),(652,1823983689890152463),(657,15436898419),(664,3758506006),(665,15705358563),(685,5906292806),(686,413),(693,13282160193960348811304),(696,432),(697,131957033582792),(698,76171219020333934464827560),(700,420),(711,428),(713,424),(730,105563317338145),(740,2147696662),(745,517972787932479526),(791,56628070440974),(814,869296444452053127),(819,11806425149670160719904),(877,106114483167377),(878,963881381267652723),(884,3547447),(890,106114885968032),(892,12987070831177098330141),(897,1396151621163098134),(917,3514703),(927,3449175),(929,3514711),(937,58337312380965101916790817),(960,157236001505306),(1067,63779258556504),(1079,53332488675408),(1087,117657945448526),(1154,132504104575136),(1178,3481959),(1186,1360143715536330794),(1199,1771099123350495248398),(1207,3514721),(1209,3481935),(1213,3449143),(1218,80273610948704),(1222,3481903),(1225,3383607),(1232,2810143),(1239,3547439),(1245,3514655),(1246,12885688377),(1259,1612350795918393382),(1292,13208332681419566997551),(1332,138546317779022),(1350,68727194976312),(1363,4362469408),(1375,129206173646947),(1422,132504104468625),(1429,106114214731921),(1457,106115020095641),(1487,126450280030247),(1491,9664061455),(1494,188022394642514),(1495,391843957262516238),(1500,12322934001327489499150),(1502,105557411618831),(1550,14362542169),(1562,138548935098401),(1606,126449072070695),(1608,14362542103),(1616,10201727009),(1623,170430141235238),(1626,6442835983),(1662,11142698173774585741350),(1690,12886147129),(1691,1288072927291637782),(1721,170436315103254),(1728,13208386729564038815791),(1738,10470162465),(1753,869295894964707473),(1754,12885540897),(1755,1135039063197065294),(1756,869295894763405457),(1758,132504104444049),(1772,1139543212648317083),(1788,131948911910927),(1804,12886179873),(1831,3800385094344209858585),(1857,1288055334098911249),(1862,170436315504696),(1870,1288072927291588630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569750 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x63c0028023009d 0x22aa002c0250012 0x260a0801d01ca 0x9941ce4023800a) (w 0x5c317821f029a 0x41c3f24017803a 0xc7419b831901ca 0x25ec00b82890736)) (q (w 0x7401181eb0af2 0x14200bc0050282 0x148c00b817903d6 0x26ec0c4857912f6) (w 0x50400e80230b1e 0xf8401b4017800a 0x29a4412885713ae 0x24d445581eb1bf2))) (q (q (w 0x24c2e480e50b26 0x5c2c789bb0312 0x5e00e80050282 0x2ef44538825024d) (w 0x15dc01380e51166 0x742e4810d0036 0x5c00280230282 0x6e2918dd8802f)) (q (w 0x34a011c1b30305 0x2ef467e8667049e 0x209428c86c50046 0x32346fc87c50fca) (w 0x43474181890126 0x26ec37e898d020e 0x163c2ae85930b92 0x50400e80e50036)))) (q (q (q (w 0x5e00b8577000a 0x20946c080110ba5 0x24d400481eb115a 0x24c2e480e50b26) (w 0x5c2c789bb0312 0x2600e80050282 0x21f4021826f154d 0x61400e8011813e)) (q (w 0x45c08e40178012 0x2400b801b89fa 0x8e00d8008802f 0x16a012c6f91149) (w 0x33c16685310646 0x20942bb81870282 0x45c459858f1376 0x152c6fc8625002a))) (q (q (w 0x7404f80170012 0x9400a40278046 0x25bc012c625100a 0x24008858f1b7a) (w 0x27c00b88b3174e 0x8e0138023003a 0x59c40281b10301 0x13b400e8ba70282)) (q (w 0x32d403e84f8804f 0x9c2e4810d024a 0x446fc80990126 0x29a423f8825114e) (w 0x36dc102855d0f46 0x2400d809f1166 0x8e00e8023002e 0x446de80251165))))) (q (q (q (q (w 0x8c00d8ba7013e 0x163c4b780170012 0x26840254009803a 0x2fc44740119a6e) (w 0x6e0298046802f 0xf3436e80cd02b1 0x2ee41f4840500be 0x3864440816108a6)) (q (w 0x5044108119001e 0x16d403780f88047 0x3c0c780191c32 0x222c0118e9c804b) (w 0x1cac4dd887d177a 0x1bd406e40238b1e 0xb60c7802782e6 0x65c45281491d39))) (q (q (w 0xb4019cc3501ee 0x26ec08b80250046 0x4642ae87a30b1e 0x22011c01d0012) (w 0x19c1c7401b8036 0xe0c0a189bd052e 0x4642b886e90346 0x7400d80f700de)) (q (w 0x2401181950706 0x63c3a98d948047 0xd94225886e804b 0x15ac272876509da) (w 0xf8c196846b08da 0x156c5468bad002e 0x1e540a088810982 0x163c2ae842d0e86)))) (q (q (q (w 0x2ef4441801b111e 0x46408b801d1b6a 0x5e2e2854b0012 0x9c0c78b1d1b29) (w 0x240c78017005b 0xb60c7802c802f 0x5b200bc0170045 0x12f426281e5025e)) (q (w 0x26f40648121195e 0x152c00780a1118a 0x52c0ca81a30b8a 0x36d404f8119022e) (w 0x1ba43ca87a30706 0x6c2b8855d0af2 0x8c00480170706 0x1e8c0194017803a))) (q (q (w 0x45c2c7855d1376 0x1bc00780190232 0x2400b8005003a 0x140298008801f) (w 0xb40074005802e 0x1f92002c009000a 0xb3a004cc8d0e06 0x14109400f800a)) (q (w 0x21f47278886802f 0xc9c3f240198fc6 0x5c69a80188037 0x7200cc19b003a) (w 0x4a011cc910a2e 0x5dc37389930126 0x323400d887f0012 0x8c45388250fca)))))) (q (q (q (q (q (w 0x5c00780151922 0x2600c819b003a 0x22aa009c0050271 0x142b885170042) (w 0x307400f4019803a 0x5c00780151922 0x328400280008037 0x6004801b0322)) (q (w 0x3c00a81170031 0x1243c04009802e 0x1b34368897b1376 0x6608b8005003a) (w 0x286410f8405157d 0x25cc49a82790a26 0x2ef43a28741135e 0x7ac08c8db50052))) (q (q (w 0x5c022801d0012 0x54200dc0091102 0x12bc2588061097a 0xf2c2898e9d04f2) (w 0x26ec3a18db5196a 0x1b94373898d12e6 0x1145cf89bd195e 0x45c00d81a3002e)) (q (w 0x1470c8161003a 0x35ca00dc0090232 0x14cc022817b03d6 0x13045d6846b002e) (w 0x1cfc4bd81171102 0x46400d801d0af2 0x240028e1900de 0xca40b58cae8037)))) (q (q (q (w 0x25ec002801b0346 0x2408c801d0af2 0x2a009c0130037 0x2e002806302fa) (w 0x87409e83ff0ae5 0x400e8031005e 0x7c6d98430803f 0x10432e80070582)) (q (w 0x400d81b30006 0x3400581d08007 0x3bc0be80031656 0x1e00d8001000a) (w 0x3600d86db0001 0x27c45580191289 0xe6410f828912be 0x1432e800302fe))) (q (q (w 0x6c00081b3003a 0x261408b80108033 0x3400c802b02b6 0x1940a08015003a) (w 0x5c007800700c6 0x40d98b1d0026 0x2d8c012400d8036 0x400d81b31656)) (q (w 0x1c008c06f001f 0x1e00680170026 0x340038dbd001d 0x32d45d740078036) (w 0x33c18e80fb059a 0x26ec3c081411b72 0xb3c00a801d0b1e 0x6c00280010366))))) (q (q (q (w 0x57c595800a801b 0x5f400680038006 0x163c4dd87810282 0x5c00082cf002a) (w 0x3a32005c01b000a 0x1ba46dc80cf063a 0x1416780150ae2 0xc00d80010366)) (q (w 0x1400b800102fa 0xe00580110036 0x1ec48282c70ae9 0x40d980070006) (w 0x600b80130036 0x240c780271b29 0x1b0002 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h27 h31 h55 h59 h60 h61 h79 h94 h95 h97 h103 h109 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3946,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),(R u98 Z1840 98),Z2958⟩,⟨⟨Z293,(R Z4070 u112 112),Z293,Z293⟩,(R Z1178 u119 119),(R Z2114 u97 97),Z3339⟩,⟨(R Z510 u66 66),(R u82 Z1322 82),(R u109 Z2363 109),Z3616⟩,⟨(R u15 Z726 15),Z1526,(R (R Z2721 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3987,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R u34 Z1918 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z329,Z4101,Z329,Z329⟩,Z1200,(R u98 Z2161 98),Z3462⟩,⟨(R (R Z564 u79 79) u91 91),(R u27 Z1397 27),Z2458,Z3668⟩,⟨(R u15 Z786 15),(R (R Z1657 u95 95) u128 128),Z2761,Z3868⟩⟩,⟨⟨⟨Z172,Z4011,Z172,Z172⟩,Z1065,Z1980,(R Z3198 u61 61)⟩,⟨⟨Z395,Z4121,Z395,Z395⟩,Z1225,(R u60 Z2229 60),Z3521⟩,⟨Z618,Z1452,(R u34 (R u18 Z2561 18) 34),Z3721⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,Z2804,Z3903⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4033,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),Z2031,(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1267,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3574⟩,⟨Z671,Z1503,(R u60 Z2652 60),Z3791⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1801 34),(R Z2911 u128 128),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3952 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z984 18),Z1868,(R u60 Z2968 60)⟩,⟨⟨(R u15 Z305 15),Z4074,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1182,(R u34 Z2126 34),Z3372⟩,⟨(R u15 Z519 15),(R u82 Z1334 82),Z2375,Z3620⟩,⟨(R (R u15 Z748 15) u31 31),Z1620,Z2733,Z3837⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3995,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R u98 Z1937 98),(R u60 Z3085 60)⟩,⟨⟨Z362,(R Z4107 u103 103),Z362,Z362⟩,Z1210,Z2179,Z3467⟩,⟨Z593,(R u60 (R u27 Z1401 27) 60),Z2488,Z3684⟩,⟨Z795,(R u34 (R u1 Z1668 1) 34),Z2768,Z3880⟩⟩,⟨⟨⟨Z185,Z4018,Z185,Z185⟩,Z1074,Z2011,Z3220⟩,⟨⟨Z404,(R Z4135 u112 112),Z404,Z404⟩,Z1229,(R u60 Z2235 60),Z3536⟩,⟨Z624,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3749⟩,⟨(R u82 (R u65 Z864 65) 82),Z1754,Z2872,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4054,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1129,(R (R Z2059 u103 103) u112 112),(R u63 Z3274 63)⟩,⟨⟨(R u65 Z446 65),Z4154,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1283 u91 91),(R (R u109 Z2327 109) u125 125),Z3579⟩,⟨Z694,Z1508,(R u60 Z2665 60),Z3800⟩,⟨(R u27 Z934 27),(R u34 Z1812 34),Z2922,(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3956,Z88,Z88⟩,(R u82 Z998 82),(R u109 Z1887 109),(R u60 Z2978 60)⟩,⟨⟨Z310,(R Z4079 u103 103),Z310,Z310⟩,Z1187,(R u34 Z2135 34),Z3412⟩,⟨(R u27 Z528 27),(R u27 Z1349 27),(R u63 (R u15 Z2392 15) 63),Z3637⟩,⟨(R u15 Z778 15),(R Z1629 u31 31),(R (R Z2748 u119 119) u125 125),Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1046,(R u98 Z1944 98),(R u60 (R Z3093 u59 59) 60)⟩,⟨⟨Z375,(R Z4111 u103 103),Z375,Z375⟩,Z1214,(R Z2196 u59 59),Z3493⟩,⟨Z601,(R u60 Z1407 60),Z2513,Z3696⟩,⟨Z817,(R u34 (R Z1729 u2 2) 34),Z2781,Z3884⟩⟩,⟨⟨⟨Z194,Z4023,Z194,Z194⟩,(R u18 Z1083 18),Z2017,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨(R u1 Z411 1),(R Z4140 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1239 27),(R u60 Z2242 60),Z3542⟩,⟨(R Z643 u45 45),Z1490,(R (R Z2615 u55 55) u59 59),Z3762⟩,⟨(R u82 Z902 82),Z1768,(R Z2883 u55 55),Z3913⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4059,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1141,Z2080,Z3321⟩,⟨⟨Z455,Z4159,Z455,Z455⟩,(R u18 Z1290 18),Z2342,Z3596⟩,⟨Z702,Z1513,Z2692,Z3809⟩,⟨Z949,(R u98 Z1826 98),(R (R Z2938 u59 59) u61 61),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3981,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1009 82),(R u34 Z1910 34),Z3010⟩,⟨⟨(R u15 Z317 15),Z4091,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1192,(R u98 Z2151 98),Z3445⟩,⟨(R u27 Z532 27),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2446,Z3644⟩,⟨(R u15 Z782 15),(R (R Z1653 u94 94) u95 95),Z2753,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,Z1962,Z3194⟩,⟨⟨Z382,Z4117,Z382,Z382⟩,Z1218,Z2223,Z3500⟩,⟨Z614,Z1437,Z2541,Z3706⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1739 98),Z2793,Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4028,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1093 18),Z2025,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z423 1),Z4144,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u27 Z1248 27),(R u109 Z2307 109),Z3547⟩,⟨(R u109 Z653 109),(R (R Z1498 u94 94) u125 125),(R u123 Z2622 123),Z3773⟩,⟨(R u82 Z909 82),(R (R Z1794 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),Z3918⟩⟩,⟨⟨⟨Z281,Z4064,Z281,Z281⟩,(R (R Z1155 u31 31) u55 55),Z2094,Z3328⟩,⟨⟨Z486,Z4166,Z486,Z486⟩,(R u18 Z1303 18),(R Z2351 u45 45),Z3604⟩,⟨(R Z720 u94 94),Z1519,Z2706,Z3817⟩,⟨(R Z969 u91 91),(R u98 Z1836 98),Z2948,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3947,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),Z1850,(R Z2963 u125 125)⟩,⟨⟨(R Z298 u66 66),Z4071,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),Z3341⟩,⟨Z512,(R u82 Z1323 82),(R u109 Z2364 109),Z3617⟩,⟨(R u15 Z729 15),Z1606,(R (R Z2722 u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3988,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u34 Z1922 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z332,(R Z4103 u103 103),Z332,Z332⟩,Z1202,(R u98 Z2163 98),Z3463⟩,⟨Z565,(R u60 (R u27 Z1398 27) 60),Z2459,Z3670⟩,⟨(R u15 Z787 15),(R (R Z1658 u94 94) u128 128),Z2762,Z3873⟩⟩,⟨⟨⟨Z175,Z4012,Z175,Z175⟩,Z1069,(R Z1982 u55 55),(R Z3199 u61 61)⟩,⟨⟨Z400,Z4123,Z400,Z400⟩,Z1226,Z2230,Z3522⟩,⟨(R u15 Z619 15),Z1453,(R u98 (R u82 Z2577 82) 98),Z3722⟩,⟨(R u18 (R u1 Z840 1) 18),Z1751,Z2805,Z3904⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4050,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1114 82),Z2037,(R u63 (R u60 Z3271 60) 63)⟩,⟨⟨(R u65 Z440 65),Z4151,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1268,(R (R u109 Z2324 109) u111 111),Z3575⟩,⟨Z674,Z1504,(R u60 Z2655 60),Z3793⟩,⟨Z917,(R u34 Z1802 34),Z2912,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3953,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R Z1874 u45 45),(R u60 Z2969 60)⟩,⟨⟨Z307,Z4075,Z307,Z307⟩,Z1184,(R u34 Z2128 34),Z3392⟩,⟨(R u27 Z522 27),(R Z1337 u94 94),(R Z2381 u112 112),Z3632⟩,⟨(R (R u15 Z749 15) u31 31),Z1623,Z2736,Z3839⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,(R u98 Z1938 98),(R u60 Z3087 60)⟩,⟨⟨Z369,(R Z4108 u103 103),Z369,Z369⟩,Z1211,(R Z2191 u59 59),Z3488⟩,⟨Z594,(R u27 Z1402 27),Z2499,Z3686⟩,⟨Z796,(R u34 (R u1 Z1669 1) 34),Z2776,Z3881⟩⟩,⟨⟨⟨Z186,Z4019,Z186,Z186⟩,Z1076,Z2013,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z405,(R Z4136 u112 112),Z405,Z405⟩,Z1231,Z2236,Z3538⟩,⟨Z626,(R (R Z1470 u31 31) u61 61),Z2594,Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,Z2878,Z3910⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4056 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1130,Z2064,Z3317⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1285 u91 91),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3589⟩,⟨Z695,Z1509,Z2670,Z3803⟩,⟨(R u27 Z935 27),(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3957,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1000 82),(R u109 Z1898 109),Z2990⟩,⟨⟨(R u15 Z314 15),Z4081,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1189,(R u34 Z2137 34),Z3417⟩,⟨(R u27 (R u15 Z529 15) 27),(R u27 Z1355 27),(R u63 Z2399 63),Z3639⟩,⟨(R u15 Z779 15),(R Z1630 u31 31),(R (R Z2750 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1048,(R u98 Z1948 98),(R u60 (R Z3094 u59 59) 60)⟩,⟨⟨Z377,(R Z4113 u103 103),Z377,Z377⟩,Z1215,(R u123 Z2199 123),Z3495⟩,⟨Z606,(R u60 Z1412 60),(R Z2537 u97 97),Z3697⟩,⟨Z820,(R u98 Z1735 98),Z2782,Z3885⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4025 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1087 18),Z2019,(R (R Z3228 u94 94) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1242,Z2253,Z3543⟩,⟨Z650,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R u82 Z903 82),Z1769,(R Z2884 u55 55),Z3914⟩⟩,⟨⟨⟨Z244,Z4060,Z244,Z244⟩,(R (R Z1151 u31 31) u55 55),(R Z2086 u45 45),Z3323⟩,⟨⟨Z478,Z4161,Z478,Z478⟩,(R u18 Z1293 18),Z2343,Z3601⟩,⟨Z704,Z1514,(R Z2694 u124 124),Z3810⟩,⟨Z950,(R u98 Z1827 98),(R u123 Z2940 123),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3982,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R u34 Z1911 34),(R Z3012 u124 124)⟩,⟨⟨(R u15 Z318 15),Z4093,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1196,(R u98 Z2152 98),Z3449⟩,⟨Z542,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2450,Z3651⟩,⟨(R u15 Z783 15),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2755,Z3862⟩⟩,⟨⟨⟨Z139,Z4008,Z139,Z139⟩,Z1058,Z1965,Z3195⟩,⟨⟨Z383,Z4118,Z383,Z383⟩,Z1222,Z2224,Z3505⟩,⟨Z615,(R (R Z1442 u91 91) u124 124),(R u34 (R u18 Z2551 18) 34),Z3716⟩,⟨(R Z829 u112 112),(R u98 Z1740 98),Z2794,Z3899⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4029,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),Z2026,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z424 1),Z4145,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u27 Z1251 27),(R u109 Z2309 109),Z3553⟩,⟨(R u109 Z654 109),(R (R Z1499 u95 95) u125 125),(R u123 Z2629 123),Z3774⟩,⟨(R u82 Z910 82),(R (R Z1795 u97 97) u103 103),(R (R Z2907 u119 119) u128 128),Z3920⟩⟩,⟨⟨⟨Z282,Z4065,Z282,Z282⟩,Z1167,(R u109 Z2102 109),Z3333⟩,⟨Z489,(R u18 Z1305 18),(R Z2354 u45 45),Z3613⟩,⟨(R Z721 u94 94),Z1520,Z2707,Z3823⟩,⟨Z970,(R u98 Z1837 98),(R u123 Z2952 123),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3949 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z982 18),Z1852,Z2965⟩,⟨⟨Z300,Z4072,Z300,Z300⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),Z3351⟩,⟨(R u15 Z513 15),(R u82 Z1328 82),(R u109 Z2365 109),Z3618⟩,⟨(R u15 Z735 15),Z1617,(R (R Z2724 u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3993 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,(R u98 Z1932 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4105 u103 103) u112 112),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1205,Z2170,Z3464⟩,⟨Z588,(R u27 Z1399 27),Z2460,Z3680⟩,⟨Z790,(R u34 (R u1 Z1663 1) 34),Z2763,Z3874⟩⟩,⟨⟨⟨Z176,Z4015,Z176,Z176⟩,Z1070,(R Z1983 u55 55),(R Z3200 u61 61)⟩,⟨⟨Z401,(R Z4133 u112 112),Z401,Z401⟩,Z1227,(R u60 Z2231 60),Z3524⟩,⟨(R u15 Z620 15),Z1455,(R u98 (R u82 Z2583 82) 98),Z3724⟩,⟨(R u82 (R u65 Z859 65) 82),Z1752,Z2859,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4051,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1115 82),Z2053,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z441 65),Z4152,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1280,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3577⟩,⟨Z675,Z1506,(R u60 Z2656 60),Z3794⟩,⟨(R u27 Z922 27),(R u34 Z1810 34),Z2920,(R Z3928 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z986 18),(R Z1877 u45 45),Z2971⟩,⟨⟨(R u15 Z308 15),Z4076,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1185,(R u34 Z2131 34),Z3395⟩,⟨(R u27 (R u15 Z524 15) 27),(R u27 Z1343 27),(R u63 Z2388 63),Z3633⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1627 u31 31),Z2745,Z3840⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3999 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1043,(R u98 Z1942 98),(R u60 Z3091 60)⟩,⟨⟨Z372,(R Z4109 u103 103),Z372,Z372⟩,Z1212,(R Z2193 u59 59),Z3489⟩,⟨Z595,(R u60 (R u27 Z1403 27) 60),Z2511,Z3688⟩,⟨Z814,(R u34 Z1719 34),Z2778,Z3882⟩⟩,⟨⟨⟨Z187,Z4020,Z187,Z187⟩,(R u18 Z1077 18),Z2014,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z406,(R Z4137 u112 112),Z406,Z406⟩,Z1235,(R u60 Z2240 60),Z3539⟩,⟨(R u15 Z630 15),(R (R Z1471 u31 31) u61 61),Z2597,Z3758⟩,⟨(R u18 (R Z900 u2 2) 18),Z1764,(R Z2880 u55 55),Z3911⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4057,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1132,Z2067,Z3318⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1287 u91 91),Z2329,Z3591⟩,⟨Z697,Z1510,Z2679,Z3806⟩,⟨(R u27 Z937 27),(R u34 Z1814 34),(R (R Z2934 u59 59) u61 61),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3958,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1007 82),(R (R Z1901 u97 97) u103 103),Z2997⟩,⟨⟨(R u15 Z315 15),(R Z4085 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1190,(R u98 Z2145 98),Z3434⟩,⟨(R u15 Z530 15),(R (R (R u27 Z1363 27) u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z3641⟩,⟨(R u15 Z780 15),(R Z1631 u31 31),(R Z2751 u125 125),Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4005,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,Z1955,(R u60 (R Z3096 u59 59) 60)⟩,⟨⟨Z378,(R Z4115 u112 112),Z378,Z378⟩,Z1216,(R u123 Z2212 123),Z3496⟩,⟨Z612,(R u60 Z1413 60),(R Z2538 u97 97),Z3703⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1736 98),Z2783,Z3886⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4026,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1088 18),Z2020,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1245,Z2258,Z3545⟩,⟨(R u109 Z651 109),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3764⟩,⟨(R u82 Z906 82),Z1781,Z2898,Z3915⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4061,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1153 u31 31) u55 55),(R Z2089 u45 45),Z3325⟩,⟨⟨(R Z483 u2 2),Z4162,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1296 18),Z2344,Z3602⟩,⟨(R Z718 u94 94),Z1515,(R Z2697 u124 124),Z3813⟩,⟨Z962,(R u98 Z1828 98),(R u123 Z2941 123),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3985,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,(R u34 Z1916 34),(R Z3013 u124 124)⟩,⟨⟨Z319,Z4095,Z319,Z319⟩,Z1197,(R u98 Z2154 98),Z3456⟩,⟨Z547,Z1394,Z2453,Z3661⟩,⟨(R u15 Z784 15),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2756,Z3864⟩⟩,⟨⟨⟨Z159,Z4009,Z159,Z159⟩,Z1063,Z1971,Z3196⟩,⟨⟨Z388,Z4119,Z388,Z388⟩,Z1223,(R u60 Z2226 60),Z3506⟩,⟨Z616,(R (R Z1444 u91 91) u124 124),(R u34 (R u18 Z2557 18) 34),Z3718⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),Z2795,Z3900⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4030,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),Z2028,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z426 1),Z4146,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1254,(R u109 Z2311 109),Z3560⟩,⟨(R u109 Z663 109),Z1501,(R Z2643 u119 119),Z3787⟩,⟨(R u82 Z912 82),Z1799,(R (R Z2909 u119 119) u128 128),Z3921⟩⟩,⟨⟨⟨Z287,(R Z4067 u103 103),Z287,Z287⟩,(R Z1176 u95 95),(R u109 Z2103 109),Z3335⟩,⟨Z497,(R u18 Z1306 18),(R u109 Z2361 109),Z3614⟩,⟨(R Z723 u94 94),Z1521,Z2710,Z3826⟩,⟨(R u18 Z971 18),(R u98 Z1838 98),(R u123 Z2953 123),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),Z1855,(R u60 Z2966 60)⟩,⟨⟨(R u15 Z302 15),Z4073,(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z3359⟩,⟨(R u27 (R u15 Z518 15) 27),(R u82 Z1329 82),Z2374,Z3619⟩,⟨(R (R u15 Z747 15) u31 31),Z1618,(R (R Z2726 u55 55) u61 61),Z3835⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3994 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R u98 Z1936 98),(R (R u123 (R Z3068 u91 91) 123) u124 124)⟩,⟨⟨Z353,(R Z4106 u103 103),Z353,Z353⟩,Z1208,Z2174,Z3465⟩,⟨Z590,(R u27 Z1400 27),Z2461,Z3683⟩,⟨Z793,(R u34 (R u1 Z1666 1) 34),Z2767,Z3875⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,Z1072,(R Z1984 u55 55),(R Z3201 u61 61)⟩,⟨⟨Z403,(R Z4134 u112 112),Z403,Z403⟩,Z1228,(R u60 Z2233 60),Z3525⟩,⟨(R u15 Z621 15),Z1464,(R u98 (R u82 Z2586 82) 98),Z3745⟩,⟨(R u82 (R u65 Z862 65) 82),Z1753,Z2871,Z3907⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4053 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1126 u94 94),Z2056,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1282 u91 91),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3578⟩,⟨Z681,Z1507,(R u60 Z2664 60),Z3799⟩,⟨(R u27 Z926 27),(R u34 Z1811 34),Z2921,Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3955,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z997 82),(R u109 Z1886 109),(R u60 Z2977 60)⟩,⟨⟨(R u15 Z309 15),Z4078,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1186,(R u34 Z2134 34),Z3397⟩,⟨(R u15 Z525 15),(R u27 Z1344 27),(R u63 Z2390 63),Z3635⟩,⟨Z777,(R Z1628 u31 31),(R (R Z2747 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4000 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1044,(R u98 Z1943 98),(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨Z374,(R Z4110 u103 103),Z374,Z374⟩,Z1213,(R Z2195 u59 59),Z3491⟩,⟨Z599,(R u60 (R u27 Z1404 27) 60),Z2512,Z3690⟩,⟨Z815,(R u34 Z1723 34),Z2779,Z3883⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4022 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),Z2016,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R u1 Z408 1),(R Z4138 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u27 Z1236 27),Z2241,Z3540⟩,⟨(R u15 Z632 15),(R (R Z1473 u31 31) u61 61),Z2598,Z3760⟩,⟨(R u82 Z901 82),Z1765,(R Z2881 u55 55),Z3912⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4058,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1135,Z2074,Z3319⟩,⟨⟨(R u65 Z452 65),Z4158,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1288,Z2341,Z3595⟩,⟨Z701,Z1512,Z2680,Z3808⟩,⟨Z940,(R u34 Z1815 34),(R (R Z2935 u59 59) u61 61),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3960,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1008 82),(R u34 Z1906 34),Z2998⟩,⟨⟨Z316,Z4088,Z316,Z316⟩,Z1191,(R u98 Z2148 98),Z3437⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R (R u27 Z1364 27) u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3642⟩,⟨(R u15 Z781 15),Z1649,(R (R Z2752 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,Z1959,Z3177⟩,⟨⟨Z380,Z4116,Z380,Z380⟩,Z1217,(R Z2218 u111 111),Z3498⟩,⟨Z613,Z1432,(R Z2539 u97 97),Z3704⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1737 98),Z2787,Z3895⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4027,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),Z2021,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨(R u1 Z421 1),Z4143,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u27 Z1247 27),(R (R Z2270 u112 112) u124 124),Z3546⟩,⟨Z652,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R u82 Z907 82),Z1782,Z2901,Z3917⟩⟩,⟨⟨⟨Z275,Z4062,Z275,Z275⟩,(R (R Z1154 u31 31) u55 55),(R u109 Z2091 109),Z3327⟩,⟨⟨(R Z484 u2 2),Z4164,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1299 18),Z2345,Z3603⟩,⟨Z719,Z1516,Z2700,Z3816⟩,⟨(R Z967 u91 91),(R u98 Z1829 98),(R u123 Z2942 123),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3986,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u34 Z1917 34),(R Z3015 u124 124)⟩,⟨⟨(R u15 Z320 15),Z4097,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1199,(R u98 Z2160 98),Z3460⟩,⟨(R (R Z559 u79 79) u91 91),(R u27 Z1395 27),Z2456,Z3665⟩,⟨(R u15 Z785 15),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2757,Z3866⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4010,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1064,(R Z1979 u55 55),Z3197⟩,⟨⟨Z391,Z4120,Z391,Z391⟩,Z1224,Z2228,Z3517⟩,⟨Z617,Z1447,(R u34 (R u18 Z2560 18) 34),Z3719⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2802,Z3902⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4031,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1108 82),Z2029,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1260,(R u109 Z2320 109),Z3572⟩,⟨(R u109 Z664 109),Z1502,Z2647,Z3789⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),(R (R Z2910 u119 119) u128 128),Z3922⟩⟩,⟨⟨⟨Z288,Z4068,Z288,Z288⟩,(R (R Z1177 u95 95) u119 119),(R u109 Z2109 109),Z3337⟩,⟨Z498,(R u82 Z1316 82),(R u109 Z2362 109),Z3615⟩,⟨(R u15 Z725 15),Z1525,Z2719,Z3829⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R u123 Z2954 123),Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
