import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (lf 90119) (lf 102816619585683) (lf 12765570287955625000986) (lf 3342663)) (node (lf 7674566190327676371080) (lf 1414162721943142426) (lf 12986944728738600517664) (lf 3359103)) (node (lf 32437673631771) (lf 127008023044231) (lf 7315726417) (lf 12214255646)) (node (lf 160535408967714) (lf 63228026183699) (lf 139104597410012) (lf 123157785346106))) (node (node (lf 2617434119) (lf 12148170901) (lf 68725718605909) (lf 3408215)) (node (lf 14161207443) (lf 4094074909) (lf 827491) (lf 1597584)) (node (lf 837755303000948874) (lf 6107521035) (lf 134156727894226) (lf 12214255651)) (node (lf 96218610196615) (lf 1744981) (lf 3514795) (lf 16241942642))) (node (node (lf 900812294115631238) (lf 101717107957911) (lf 121510733455517) (lf 3514795)) (node (lf 30238650343447) (lf 499745) (lf 128108608413863) (lf 102264782405656)) (node (lf 18144022454295) (lf 15906480331) (lf 136905641320629) (lf 16644333688)) (node (lf 102816082665643) (lf 48934106488855) (lf 3326245) (lf 15705260122))) (node (node (lf 13624500363) (lf 8120639513) (lf 9298167940976408625308) (lf 3424627)) (node (lf 118209782145159) (lf 1745097) (lf 15772442795) (lf 100066027552796)) (node (lf 6509830173) (lf 663629) (lf 1693419987324829752) (lf 16912859260)) (node (lf 96218677297294) (lf 66526426882121) (lf 3522875) (lf 16913309820)))) (node (node (node (lf 1335431) (lf 6863008549520194945170) (lf 121510733439131) (lf 3293515)) (node (lf 936836693155217544) (lf 102816351084699) (lf 123709823778976) (lf 3473791)) (node (lf 50029859659795) (lf 5973286983) (lf 202317388120144) (lf 14362001438)) (node (lf 1417385) (lf 133605092925651) (lf 1139544861982818492) (lf 136351925076026))) (node (node (lf 10134610055) (lf 16443187381) (lf 68725987057749) (lf 3211609)) (node (lf 7748434236364146507923) (lf 103916399665309) (lf 1876195) (lf 1179749)) (node (lf 1286173) (lf 129207314768011) (lf 2007157) (lf 1597603)) (node (lf 127005875364007) (lf 7852466261) (lf 3244315) (lf 119861129461846))) (node (node (lf 2885804043) (lf 101167352135846) (lf 139103322218709) (lf 3342691)) (node (lf 47830836371475) (lf 614467) (lf 8121032807) (lf 119856968712216)) (node (lf 10551960966121102983190) (lf 15906611405) (lf 139104933028021) (lf 12483674170)) (node (lf 129205167055019) (lf 12617996332616565440534) (lf 3162411) (lf 126458870415456))) (node (node (lf 95118293082253) (lf 101717107875993) (lf 794719) (lf 3252619)) (node (lf 31338296188951) (lf 1026937276964864194) (lf 1639378441399468108) (lf 117658213859356)) (node (lf 123705863938193) (lf 6510223437) (lf 16712106168) (lf 117659958689846)) (node (lf 63225878454323) (lf 53332287332377) (lf 3440961) (lf 138553901154406)))) (node (node (node (lf 1597579) (lf 3825639475) (lf 120960977617050) (lf 3457359)) (node (lf 5570224147) (lf 103366643761306) (lf 123709823778976) (lf 10470162460)) (node (lf 85232590957988797898440714) (lf 14027399367) (lf 1666395641519816786) (lf 1875998)) (node (lf 1876141) (lf 133605361377491) (lf 3195139) (lf 14630469699))) (node (node (lf 13355901063) (lf 31339772796967) (lf 68725987057693) (lf 3539291)) (node (lf 99516339658901) (lf 139100906021021) (lf 57731273482311) (lf 16644178040)) (node (lf 121508719730843) (lf 1679437) (lf 68727329415253) (lf 14631067738)) (node (lf 12416524455) (lf 16443416787) (lf 3440927) (lf 126458199326806))) (node (node (lf 10403029131) (lf 100617260679318) (lf 139103322218653) (lf 3506535)) (node (lf 47832447049751) (lf 1663171) (lf 136904835915945) (lf 15704719384)) (node (lf 1318945) (lf 5436399631) (lf 9298276040562678857908) (lf 14631157850)) (node (lf 12684992683) (lf 14430027926) (lf 3277107) (lf 15435874405))) (node (node (lf 2080497675) (lf 136901614182553) (lf 6376087583) (lf 3449251)) (node (lf 6789122479188201341064) (lf 56630687899719) (lf 139104127393965) (lf 15369207836)) (node (lf 319523) (lf 114912656949392) (lf 68727329366109) (lf 15369420854)) (node (lf 63225878437907) (lf 66526963769369) (lf 3547567) (lf 136355683172466)))) (node (node (node (lf 1105927) (lf 7852204085) (lf 53332555817045) (lf 3277139)) (node (lf 12013707411) (lf 4094124085) (lf 133606435250403) (lf 1425552)) (node (lf 120407060603019) (lf 14027399305) (lf 134706483716307) (lf 16643981342)) (node (lf 56628540137479) (lf 8929206034056162730178) (lf 3326211) (lf 15435874371))) (node (node (lf 92919001325703) (lf 1396146674501828630) (lf 123709890977997) (lf 3375457)) (node (lf 1237015) (lf 1135011022429913260) (lf 1612345848116068390) (lf 10200834072)) (node (lf 8117288054694580748428) (lf 5436448781) (lf 112434676543674628493180980) (lf 15436374118)) (node (lf 15637749897) (lf 16443416725) (lf 3195173) (lf 123159932829786))) (node (node (lf 11476787339) (lf 8120639543) (lf 8265136760400524181660) (lf 3375473)) (node (lf 100615582834823) (lf 11953940565911115726914) (lf 15906726115) (lf 10469228572)) (node (lf 2214846489) (lf 1504253957957533710) (lf 66527500640313) (lf 15436464230)) (node (lf 15906218125) (lf 48934106603545) (lf 3211577) (lf 16241279077))) (node (node (lf 95667176464522) (lf 33539064487963) (lf 1843297) (lf 3375485)) (node (lf 828750302635278472) (lf 6912794631) (lf 1925351) (lf 138548935098396)) (node (lf 1368227) (lf 63228026200147) (lf 1711436585663037500) (lf 138550679928886)) (node (lf 100617462112403) (lf 51133398278219) (lf 3260741) (lf 100617462112403))))) (node (node (node (node (lf 9518817198302440800262) (lf 133603213631667) (lf 12765570287955624935450) (lf 3162443)) (node (lf 936828446616682632) (lf 103916399648939) (lf 12986944728738600452128) (lf 3383707)) (node (lf 50029859676187) (lf 1035937878814244998) (lf 893033) (lf 12482723870)) (node (lf 1384611) (lf 102157552558725185994768402) (lf 139104597409980) (lf 12483076154))) (node (node (lf 9597689991) (lf 16443154611) (lf 51133398294557) (lf 3424599)) (node (lf 12013756563) (lf 8389107765) (lf 860261) (lf 14362476630)) (node (lf 981870491076804746) (lf 12175256454401242972170) (lf 134156727894194) (lf 12215148598)) (node (lf 100616656707719) (lf 5973385299) (lf 3547567) (lf 16643981379))) (node (node (lf 900812294652502150) (lf 101717107859607) (lf 139103053766861) (lf 3228003)) (node (lf 47830836387863) (lf 466977) (lf 15504007335) (lf 10201096216)) (node (lf 18144022454287) (lf 14832771277) (lf 139104664576213) (lf 16912449571)) (node (lf 102815948431499) (lf 12617996333166656897094) (lf 3211559) (lf 136354072559706))) (node (node (lf 7453250302387237781643) (lf 11511308765289750364184) (lf 6510338139) (lf 3277173)) (node (lf 819738705199775878) (lf 1876169) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 6509830169) (lf 6510223433) (lf 136905641238713) (lf 102266795671606)) (node (lf 1466419) (lf 48934106505241) (lf 3277117) (lf 15705358438)))) (node (node (node (lf 1597575) (lf 8929043885775664726162) (lf 121510733373595) (lf 3342667)) (node (lf 1204243) (lf 846779546229620890) (lf 15101296800) (lf 3506559)) (node (lf 32437673615371) (lf 5973352521) (lf 1990771) (lf 14630469662)) (node (lf 1482921) (lf 118211795902611) (lf 3129438) (lf 138550948364346))) (node (node (lf 11208351879) (lf 12685058197) (lf 53332555767837) (lf 3359067)) (node (lf 86321931657363) (lf 139100906021045) (lf 1908965) (lf 1876112)) (node (lf 85837127663781805736280084) (lf 1053962173263995074) (lf 68727597867123) (lf 14362001443)) (node (lf 127005875298439) (lf 5973385237) (lf 3490077) (lf 123159664394326))) (node (node (lf 5033287691) (lf 101167352135830) (lf 123709890928797) (lf 3359079)) (node (lf 47832446984211) (lf 680003) (lf 7047274569) (lf 123155503644696)) (node (lf 10551960966121102983182) (lf 14832738445) (lf 9298276040563618513076) (lf 1425475)) (node (lf 129205167022219) (lf 14430126278) (lf 3244331) (lf 15705309280))) (node (node (lf 112710479126669) (lf 136901614297257) (lf 6510338079) (lf 3375481)) (node (lf 84122774184073) (lf 1630279) (lf 139104127639757) (lf 119857237147676)) (node (lf 123705863905425) (lf 6510223433) (lf 136905574121656) (lf 119858981978166)) (node (lf 32439284424723) (lf 66526426865689) (lf 3473729) (lf 16242262130)))) (node (node (node (lf 1335443) (lf 4094074931) (lf 120960977551514) (lf 3490127)) (node (lf 3422773267) (lf 846779546229620890) (lf 1859683) (lf 1179678)) (node (lf 102814874558611) (lf 15638012103) (lf 1666395641519816754) (lf 15435874334)) (node (lf 1876149) (lf 120410953375891) (lf 3227907) (lf 14631329882))) (node (node (lf 84122371432583) (lf 31339772796951) (lf 105180088500219139439820828) (lf 3244381)) (node (lf 117108525703317) (lf 139100905971869) (lf 57731273482279) (lf 16912613500)) (node (lf 121508719763613) (lf 5436448843) (lf 68727597867093) (lf 15033172003)) (node (lf 15637749927) (lf 14295916693) (lf 3490079) (lf 15705227350))) (node (node (lf 11476770955) (lf 1515577) (lf 139103053717661) (lf 3178861)) (node (lf 84023517546404981246148614) (lf 1728707) (lf 136904835670185) (lf 133051108442136)) (node (lf 18144022470681) (lf 5033746447) (lf 2039929) (lf 15033811040)) (node (lf 15906218155) (lf 118211594469526) (lf 3309875) (lf 15436914790))) (node (node (lf 2080497671) (lf 833265998702641304) (lf 778327) (lf 3506553)) (node (lf 720660063086346376) (lf 56629748359175) (lf 1135037413930598604) (lf 126454307012636)) (node (lf 352291) (lf 1728595) (lf 68727329366077) (lf 126456051843126)) (node (lf 92487031301390908245950482) (lf 66526426767385) (lf 3178821) (lf 138554706460786)))) (node (node (node (lf 1543626759) (lf 7852236853) (lf 53332555817037) (lf 3293523)) (node (lf 14161191059) (lf 4094124061) (lf 8634112179769926238370) (lf 12214992950)) (node (lf 120409073885339) (lf 15638012041) (lf 134706483716275) (lf 16912449566)) (node (lf 1324087979878400006) (lf 8043744303020015894674) (lf 3350935) (lf 15436636262))) (node (node (lf 110512261111943) (lf 1396146674501730326) (lf 139103322218715) (lf 3408225)) (node (lf 17044108140563) (lf 1135011022027194524) (lf 1612345298024710182) (lf 10939990040)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 112434676557187076642734132) (lf 1916963)) (node (lf 1044936279962468488) (lf 1761367) (lf 3227941) (lf 14630559834))) (node (node (lf 13624270987) (lf 66524279136281) (lf 9298167940976811344028) (lf 3457393)) (node (lf 118207768879239) (lf 1646787) (lf 15906726059) (lf 10469269532)) (node (lf 53328528793625) (lf 1504253957554880526) (lf 1693419988130267224) (lf 1917102)) (node (lf 1062952877763674252) (lf 53332287348809) (lf 3359035) (lf 16643981413))) (node (node (lf 95667176464518) (lf 1414163272303001642) (lf 53332555800657) (lf 3391869)) (node (lf 828750302635262088) (lf 98531217821732469624815622) (lf 1925295) (lf 286750)) (node (lf 1400995) (lf 63228026216531) (lf 1711436585662906428) (lf 13087752250)) (node (lf 133602945179827) (lf 51133398212635) (lf 3293509) (lf 133602945179827))))) (node (node (node (node (lf 1138823) (lf 133602945163411) (lf 12765570287405265141786) (lf 3195211)) (node (lf 936836693155233932) (lf 103916399648923) (lf 12986944728738332016672) (lf 3408255)) (node (lf 50031738724379) (lf 1646665) (lf 893009) (lf 548894)) (node (lf 1417379) (lf 102158438020455122562727954) (lf 139104597278908) (lf 126456320278586))) (node (node (lf 10134560903) (lf 12685090997) (lf 68725718605901) (lf 3490135)) (node (lf 14161240211) (lf 8389107741) (lf 893029) (lf 14630912090)) (node (lf 981886983818403986) (lf 129207314784459) (lf 134156727763122) (lf 12482723875)) (node (lf 127005875314855) (lf 7852433491) (lf 3383707) (lf 16644595832))) (node (node (lf 1138699) (lf 100617327796375) (lf 121510733389981) (lf 3260771)) (node (lf 47832447000599) (lf 175925887434784) (lf 1044962122311188646) (lf 13087473688)) (node (lf 18144022421519) (lf 15906513101) (lf 139104664576181) (lf 16912769148)) (node (lf 129205167038635) (lf 12617996333166656897046) (lf 3227943) (lf 138553095848026))) (node (node (lf 86321394720907) (lf 101717107974297) (lf 6510338139) (lf 3309941)) (node (lf 963853893275631750) (lf 1745101) (lf 1941613) (lf 10469531676)) (node (lf 88521223381137) (lf 663625) (lf 16712106216) (lf 12214362166)) (node (lf 32439284441139) (lf 66526426882073) (lf 3350935) (lf 133056342933606)))) (node (node (node (lf 1204363) (lf 8929061900174174208146) (lf 120960977617098) (lf 3359055)) (node (lf 1812127763) (lf 103366643826858) (lf 123709823778976) (lf 3539327)) (node (lf 50029859659787) (lf 7047094345) (lf 64329148555347) (lf 15033171998)) (node (lf 1876137) (lf 133605361361107) (lf 3162371) (lf 14362001475))) (node (node (lf 13355835527) (lf 16443220149) (lf 68725987057741) (lf 3391835)) (node (lf 99516071190675) (lf 103916399599773) (lf 1941733) (lf 15436218470)) (node (lf 85837127663781805736280076) (lf 981896882577490058) (lf 66528306159701) (lf 14362632278)) (node (lf 8486285992611741450374) (lf 7852499029) (lf 3359007) (lf 14362124374))) (node (node (lf 2885902347) (lf 828762948696850582) (lf 139103322218701) (lf 3424615)) (node (lf 30238650327047) (lf 811075) (lf 8121032777) (lf 10201374744)) (node (lf 10551960966121102950414) (lf 15906480269) (lf 9150688575524852891828) (lf 1597614)) (node (lf 6862972516324592599178) (lf 118211594469526) (lf 3309867) (lf 136354475212896))) (node (node (lf 918828892453707914) (lf 136901614297241) (lf 6376087639) (lf 3408249)) (node (lf 101715094462613) (lf 5839069255) (lf 139104127639725) (lf 123155772080156)) (node (lf 88521156264080) (lf 123709085556881) (lf 16712007864) (lf 123157516910646)) (node (lf 63225878470707) (lf 66526963769417) (lf 3506497) (lf 16644915320)))) (node (node (node (lf 1597587) (lf 4094107701) (lf 120410617757850) (lf 3539279)) (node (lf 5570256915) (lf 102816283967642) (lf 13060754226330580041762) (lf 1179683)) (node (lf 120407060603027) (lf 13490512009) (lf 1666395641519685682) (lf 1916958)) (node (lf 1026919682631073954) (lf 133605092909203) (lf 3285391) (lf 15033983072))) (node (node (lf 92918464454791) (lf 30239992635415) (lf 105181121517887267174711324) (lf 3342685)) (node (lf 954862087250813074) (lf 139100905906333) (lf 1612345848116297798) (lf 85772107743256)) (node (lf 121508719730837) (lf 6241755211) (lf 68727597867061) (lf 15033720928)) (node (lf 12416524425) (lf 16443482325) (lf 3522847) (lf 136353804124246))) (node (node (lf 13624254603) (lf 3825655861) (lf 139103053652125) (lf 3244397)) (node (lf 100615582834835) (lf 1859779) (lf 1117020816129425608) (lf 136349643374616)) (node (lf 2214846493) (lf 1504253957957566534) (lf 66528306077785) (lf 1425509)) (node (lf 12684992653) (lf 53332287348821) (lf 3424567) (lf 1917029))) (node (node (lf 96216999387275) (lf 1116994424494424216) (lf 6376054815) (lf 3187075)) (node (lf 828750302635278484) (lf 6912925767) (lf 1067481769849749676) (lf 15704752156)) (node (lf 417827) (lf 50033618231379) (lf 68726792364093) (lf 15704965174)) (node (lf 92487031319405306755432466) (lf 103972048106303450790821912) (lf 3195205) (lf 138555109113976)))) (node (node (node (lf 2617368583) (lf 12416622771) (lf 68725987057755) (lf 3342675)) (node (lf 10403111059) (lf 8389107771) (lf 8929260084949279064226) (lf 12483428410)) (node (lf 120409073868947) (lf 1663051) (lf 134706483585203) (lf 1425443)) (node (lf 1324114368157466630) (lf 8929188018558074372242) (lf 3449251) (lf 1916995))) (node (node (lf 92919001391241) (lf 1396146124410372118) (lf 123709890977949) (lf 3440993)) (node (lf 47830433718291) (lf 499769) (lf 128108608643271) (lf 11678187544)) (node (lf 8117414157133615939724) (lf 14027432139) (lf 139104933028083) (lf 1917091)) (node (lf 1400875) (lf 48934106587207) (lf 3260709) (lf 15369715802))) (node (node (lf 11476885643) (lf 3825639449) (lf 9298167940976811278492) (lf 3482023)) (node (lf 118209782161559) (lf 1745091) (lf 130307900334283) (lf 10940022812)) (node (lf 6509830175) (lf 1712209) (lf 1693419988130267192) (lf 16241770610)) (node (lf 11745452199) (lf 66526963769431) (lf 3391803) (lf 16644874360))) (node (node (lf 114909770817679) (lf 1414163272303001626) (lf 53332555800609) (lf 3416479)) (node (lf 1269787) (lf 127008023060679) (lf 1892527) (lf 1335326)) (node (lf 1466531) (lf 50033618214931) (lf 1711436585126035516) (lf 117660227125306)) (node (lf 102816485367955) (lf 50033349713947) (lf 3342661) (lf 102816485367955))))) (node (node (node (node (lf 1204359) (lf 133603213598867) (lf 121510733439179) (lf 3244363)) (node (lf 936836693155233928) (lf 103916399583387) (lf 15101296848) (lf 3441023)) (node (lf 32437673615379) (lf 5436416071) (lf 860241) (lf 1597470)) (node (lf 1482915) (lf 120410953392339) (lf 139104060407996) (lf 15704997946))) (node (node (lf 13355786375) (lf 12416622741) (lf 68725718605853) (lf 3539287)) (node (lf 14161436819) (lf 11658900734477227950108) (lf 958565) (lf 15033565280)) (node (lf 981886983818403978) (lf 120410282221707) (lf 133605831098546) (lf 12483584058)) (node (lf 100617059360903) (lf 6241853525) (lf 3211543) (lf 16913031292))) (node (node (lf 1812062219) (lf 828762948696850582) (lf 139103053766813) (lf 3309923)) (node (lf 30238650327059) (lf 581699) (lf 1908841) (lf 117657945423896)) (node (lf 17044242358287) (lf 14027432077) (lf 139104933028053) (lf 12215238710)) (node (lf 102816082649227) (lf 12617996333166656798742) (lf 3309863) (lf 15033213024))) (node (node (lf 95117487743115) (lf 136901614297269) (lf 6510338135) (lf 3342709)) (node (lf 1253401) (lf 1876181) (lf 8389501005) (lf 13087506460)) (node (lf 123705863938201) (lf 794705) (lf 136905574121656) (lf 13087719478)) (node (lf 63225610018867) (lf 66526963769429) (lf 3375425) (lf 136354877866086)))) (node (node (node (lf 1335435) (lf 1482805) (lf 990912328639266970) (lf 3440975)) (node (lf 3422740499) (lf 103366643826842) (lf 15101198496) (lf 10201727000)) (node (lf 50031738740763) (lf 7047159881) (lf 64329148424243) (lf 827422)) (node (lf 1482925) (lf 120410819158163) (lf 3187075) (lf 14362894422))) (node (node (lf 11208417415) (lf 1499191) (lf 53332555702301) (lf 3490139)) (node (lf 117108257235091) (lf 139100906021037) (lf 2007269) (lf 1917072)) (node (lf 103914386186389) (lf 1053954476615417994) (lf 66528306159669) (lf 14630469667)) (node (lf 8486322021408760414342) (lf 14832804051) (lf 3408159) (lf 15369683030))) (node (node (lf 5033385995) (lf 101167352037526) (lf 123709890863261) (lf 3457383)) (node (lf 47830836371463) (lf 1630403) (lf 136904835915977) (lf 126454038577176)) (node (lf 10551960965571011592206) (lf 5436432399) (lf 9298262528114529304756) (lf 14362722390)) (node (lf 8633859947400709554314) (lf 14430126230) (lf 3162419) (lf 138553498501216))) (node (node (lf 1171471) (lf 136901614280857) (lf 778331) (lf 3424633)) (node (lf 101715631349911) (lf 6912811079) (lf 130307900154029) (lf 10469810204)) (node (lf 123156108116120) (lf 123709085524113) (lf 2072701) (lf 12214640694)) (node (lf 63225610002451) (lf 53332287234073) (lf 3522881) (lf 16913350780)))) (node (node (node (lf 873787397950750854) (lf 3825639445) (lf 1810525) (lf 3162451)) (node (lf 5570453523) (lf 1548349) (lf 13060808269526108487714) (lf 1335440)) (node (lf 102814874558603) (lf 15638077641) (lf 1666395090623021106) (lf 16241279006)) (node (lf 1368103) (lf 133605361344659) (lf 3293443) (lf 1876163))) (node (node (lf 110510650499207) (lf 1396146674501828646) (lf 123709890978005) (lf 3318163)) (node (lf 954862087519248530) (lf 851282596235411612) (lf 1612345848116297766) (lf 10200793112)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 112434528969722038816768052) (lf 15435874339)) (node (lf 15637881001) (lf 14832803989) (lf 3178789) (lf 138552827412566))) (node (node (lf 10403045515) (lf 3825655833) (lf 9298167940976811344076) (lf 3285391)) (node (lf 118207768879251) (lf 630857) (lf 1049465172316979368) (lf 138548666662936)) (node (lf 53328528793629) (lf 1504253957957566478) (lf 66528305946681) (lf 1876142)) (node (lf 15906349229) (lf 66526426882133) (lf 3522871) (lf 1917157))) (node (node (lf 96216999387271) (lf 1531963) (lf 778271) (lf 3219847)) (node (lf 828746454143238280) (lf 5839052807) (lf 1135037413527748780) (lf 136349911810076)) (node (lf 811043) (lf 63227757764691) (lf 1711436585663037532) (lf 136351656640566)) (node (lf 102816619602099) (lf 1794139) (lf 3227973) (lf 102816619602099)))) (node (node (node (lf 4764852231) (lf 12685058227) (lf 53332555816989) (lf 3359063)) (node (lf 12013723795) (lf 68723570860061) (lf 8929278099347788546210) (lf 1179715)) (node (lf 120409073868939) (lf 6107537483) (lf 133605898215603) (lf 1425571)) (node (lf 100617059377319) (lf 8929206032956583854226) (lf 3482023) (lf 1917123))) (node (node (lf 110511187435657) (lf 101717107957927) (lf 139103053766869) (lf 3490145)) (node (lf 17044108140551) (lf 4094107681) (lf 15638257863) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 14832738507) (lf 136905641320661) (lf 16643981347)) (node (lf 163830118498314) (lf 48934106587159) (lf 3309861) (lf 126458467762266))) (node (node (lf 13624369291) (lf 8120639541) (lf 9298154428528259072156) (lf 3391859)) (node (lf 118209782145171) (lf 1679561) (lf 130307900137643) (lf 11678220316)) (node (lf 2214830105) (lf 6510223437) (lf 1693419988130136120) (lf 16644423800)) (node (lf 11745452175) (lf 53332287348761) (lf 3506491) (lf 16912449637))) (node (node (lf 720655664502898824) (lf 1414163272302936090) (lf 12986944728738600517712) (lf 3539325)) (node (lf 17044376608779) (lf 118210990497927) (lf 15705358510) (lf 1425438)) (node (lf 1859747) (lf 63227757748243) (lf 139104664395965) (lf 119859250413626)) (node (lf 133603213615283) (lf 12765570287955625001034) (lf 3211591) (lf 133603213615283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a23fbc3910795 0xd9c1aa47f9894a 0x118e3e687c308c6 0xd523fdc4e90a11) (w 0x1fea3fec36708d2 0xb3425a47fb894a 0x5dc25b47ff858e 0x1a0c325480182e2)) (q (w 0x16b634185ac9007 0x201e0a488058bce 0x1324404c3f10d9d 0x203608781489017) (w 0x1c643c4846502ba 0x168c2f7480f8f86 0x1f9c40487c88bdf 0x204607e828e9013))) (q (q (w 0x1e02409c6710cdd 0x19c431e4815821e 0x121231ec4850cde 0x156a337c15d08d6) (w 0x43c3c248178992 0x16b431c48198f7e 0x2076345858a9037 0x20862d9881f8b42)) (q (w 0x1a042c54823829a 0x209633585a58b4a 0x1a02413c6830cd5 0x162c414c6390d06) (w 0x176a416c4851057 0x20942af45db8d06 0x20c62cf864e905f 0x1572419c825102d)))) (q (q (q (w 0x94c1254835904a 0x20e61c8840c906f 0x1c5241dc6830cb1 0x168c2da483d82ba) (w 0x17dc3348654907f 0xa32274c2d909d2 0x57438948418406 0x211629488329087)) (q (w 0x211e2c585a30d19 0xf42424c0b90495 0x43c0a5484b81b6 0x213e0ae86a6909b) (w 0x21460be8207002d 0x7cc2db86750b9d 0x8a42a845cf8302 0x215618883d090a7))) (q (q (w 0x20ee284883b0c95 0x822408c2971021 0x74c2c14857843a 0x19a42fb485983a2) (w 0x10ce21982d90c66 0x5a42dc2b1051d 0x3c2396c78f0e5a 0x190431f40f184d2)) (q (w 0x217e32e861090bb 0x1752309c6410c25 0x206c241459d8b3a 0x45408c80168bab) (w 0x18ae341862a90c3 0x19f42ee48638c72 0x1dfa433c5af10cb 0x1c9e3bd872710c2))))) (q (q (q (q (w 0x45c3c98731002d 0x1c9e393811b0226 0x5a315c62b0cf1 0x5a398c7450f4e) (w 0x17f239ac7350f2a 0x1d162e082d90b36 0x175a434c6870b15 0x11241744847908e)) (q (w 0x11cc3d4486b889a 0xadc2c1486d88de 0x6440c984ad095e 0x49c00681248327) (w 0x4400a8120824b 0xb44169840c824f 0x21c60f1827c90df 0x187a439c6710c45))) (q (q (w 0x21de33588758d06 0x1c8c00b4879878e 0x110c17447238ece 0x1da41ee87768887) (w 0x19f433d487b8eda 0x16862d085b290fb 0x16ce3b682590f99 0x6042ec86770b71)) (q (w 0x7d42ca85d08b73 0x17cc16c45958b7a 0x12b425785828ba3 0x6042cd85c090ff) (w 0xb6410b85fd0b37 0x170629e8568842f 0xf3a440c4af0a45 0x5f412848838726)))) (q (q (q (w 0xb4c1e9488582f2 0x28c00b43d3859e 0x222629e8522910f 0x1832445c4670905) (w 0x223e31c888d8d06 0x1592448c67d0c59 0x4d405b48938a7a 0x1d3a09ac22b076e)) (q (w 0x1bfa115c6ff08ea 0xa6c37c489588ee 0xa6c3794897853a 0xa943b048998f0a) (w 0x132425c489b8dbe 0x1f6c2dc8262913b 0x1c7c3a680168b73 0xf4c4428016913f))) (q (q (w 0x228611080b6910b 0x228e25484af0a41 0x6b2452c38b079d 0x190434548a782f2) (w 0x12ac25785668d17 0x167e2cf865a9153 0x22ae3a783dd0ebd 0x1bb43e784270f71)) (q (w 0x19863388660915b 0x14e029805900fd 0x16610e8225051d 0x16dc457c6750b19) (w 0x1c62458c1810006 0x19f432f48b38a56 0x22d612c87ec8cbf 0xa459c8b30e35)))))) (q (q (q (q (q (w 0x14522c6c58f0b1a 0xa5c162458f8a56 0x95c12c86d4916f 0x22ee12c87469173) (w 0x15ea2d1c5a30bc1 0x12a424e48bd8a56 0x176c33c449d82fe 0x22fe25982368bb7)) (q (w 0x1612460c4c90ac1 0x732461c529052e 0x10fc22141cd851e 0x1042462c40d0887) (w 0xec41ce48c7823a 0x232e2d1827a9193 0x1052466c3b50b0d 0x185a467c2d105a6))) (q (q (w 0x19d430146178cea 0x234643a86588c07 0x1932469c3910829 0x10e417448d58ce2) (w 0x209e413860c91af 0x15942b682290a9d 0x235e21b88d68453 0x157a46cc67d0c41)) (q (w 0x87413948db87ca 0x15a40db84d691bb 0x6c445348df8aca 0x1aec00b48e18496) (w 0x22bc2f946bb8d8a 0x126a2f9c2d90006 0x22c2457c4fd09f6 0x15420f2c1e503d6)))) (q (q (q (w 0x122a0f5c57f045a 0x5a471c3cf075e 0x80c12841838306 0x123c1a1848a91cb) (w 0x23a6101829491cf 0x1d423a2c7450301 0x1592475c74f08da 0x12a424d48ed89a6)) (q (w 0x116c172845c8937 0x11761c883ce88b7 0x1044477c3b50a41 0x10ec2c248f1871a) (w 0x15940db856891e7 0x16562ca8180836f 0x23d620a833f0821 0x23de05182850241))) (q (q (w 0x23e623a80c30291 0x16ba47dc2030a4d 0x14ac41748fd8cfa 0x2406415848091ff) (w 0x17ca481c8910d09 0x9fa482c31f0642 0x219e08088f910ce 0x1044206805f065d)) (q (w 0x242615282c4920f 0x242e111851d0a99 0x121c245816906e1 0x10a486c2e505c2) (w 0x243e0da8027062a 0x17ca47ec8fd0c59 0x12ea488c37d06ea 0x1a242c549138336))))) (q (q (q (q (w 0x193c48bc65d122b 0x18dc2e389130c9f 0x11dc06780030b2e 0xf24064832105ea) (w 0xd6400e84cb1222 0x193430884bb096a 0x1a24338865d0c46 0xc8417a84770d0e)) (q (w 0x8b41464919863e 0x206c242491b8446 0x247608081489037 0x13241f8863d0ac1) (w 0xba41c3832c8c7b 0x8c021491f85a2 0x602011c089010a 0x86c3a249218b7e))) (q (q (w 0x19e42bb857d0752 0x249610185229247 0x249e265836b0a11 0x8e2494c15d0dfd) (w 0xa3c3a44847908e 0x24b641081489257 0x2302497c16b0d31 0x132425a48c18cd6)) (q (w 0x206e40d81489263 0x18a499c3670a11 0xd8c242493580ca 0x24e61f88480926f) (w 0x1a0c31c83670909 0x12d249dc58b0d02 0x171a49ec647092e 0xc0cd85970c6e)))) (q (q (q (w 0x19c43268930927f 0x1af24a0c58b0d0e 0x4fc36f494382b6 0x15dc2bc8427052e) (w 0x162c3458624928b 0x20324a3c3c70d17 0x1a142c549499042 0x253621889009297)) (q (w 0x107c3b082b10dbd 0x19f44a5494f883a 0x15dc4a9c67b12a3 0x68c134824e92ab) (w 0x256620e890092af 0x120a4adc0830d31 0x17f416c495d86ce 0x54407a86bc8bfb))) (q (q (w 0x12041e3825301d2 0x19b431d86210abe 0x10742bb867b0cfa 0x14a42a183b90ec2) (w 0x19ec46c83c681d3 0x107407485770172 0x3a629485430ec2 0x188634186790af1)) (q (w 0x148429f88450ebd 0x19ee41d84b48cdb 0x237a41dc29d0e91 0x1482422c53f0eae) (w 0x257e29f88d989b2 0x258626483670cf5 0x2582312c6410c49 0xbd407485210926))))))) (q (q (q (q (q (q (w 0x251a4b0c4e508de 0x22ac4b0494781a2 0x1bfa4b0c75f0e9e 0x1d1c17a846f128e) (w 0x18c00b49478eb2 0x81409281d900fa 0x23ec48684f706e2 0x136c24584870a4e)) (q (w 0xed42a182e509b2 0x1a0414e862080fb 0x1c7c03e44db8b16 0x12d203ec74d0eae) (w 0x25043ac44f78c9e 0x1f429084930c43 0x1d7c17a846f128e 0x1d3c4af89610ea6))) (q (q (w 0x1d443a683030796 0x5ac1b8407d8eb2 0xed4327c4870916 0x248c3b0494785ca) (w 0x5ac24484170892 0x14241ae83610d32 0x12d432586830cb2 0x1d5438e874b0992)) (q (w 0x1af44a385210926 0x139403e83e107ca 0x25843a9875f05ea 0xc0c1e5874f12be) (w 0x1f63ac87510e9a 0x1a32325c92f0915 0x257e2c582810b46 0xa7c13e85db0af9)))) (q (q (q (w 0x28c00b811f0e92 0x218436f80fd03c6 0x1d84292871f0e9a 0x103420b843f076a) (w 0x1f6272807d082a 0x25122edc3030795 0xcb402a805f12a6 0x13943a6875111d6)) (q (w 0xed41dc852905ca 0x137429085430ec2 0xca444384108773 0x149c1da85db0772) (w 0x13743a6871f0a42 0x17c42eb407d80fa 0x175e1ae85088773 0x1af2430c1030dfd))) (q (q (w 0xc41e7464b8c96 0x146c33648878796 0x1364293451b8eb2 0x221c47588d90a36) (w 0x2114455451b80fa 0x1af2336c07d110e 0x14fc3af83e5128e 0x1f4443874f11b2)) (q (w 0x146e28d866d0ea6 0x1d22336c8bb1069 0x1324336820309b6 0x10341da88d889b7) (w 0x8ac26d451b8a36 0x150c443875f0ec2 0x148429385290a7e 0x1d64272851b09ba))))) (q (q (q (q (w 0xd4041407d80fa 0xd740a8848c89b7 0x19642d885090292 0x187c31186830ce2) (w 0x146e1f2864a89bb 0x176a03ec4f900f9 0x21434c45db910e 0x2552325c06f02a2)) (q (w 0x19b63b085210a52 0x196423f89271245 0x162c34086830c72 0x1d643aa871d0e96) (w 0x1364336483586ce 0x1d8420e846509ca 0x1d3403e82e909d6 0x11c437f44d98eae))) (q (q (w 0x136424387528cdb 0x1d341748349068a 0x19ea26cc07d0eae 0x10343a8467b898e) (w 0xba41a4834109b2 0x1f63ab874d00fa 0x120a26cc4e51069 0x43c0ae840110c6)) (q (w 0x218e4948482906b 0x13ac3b0841d09b1 0x237a26cc4650662 0x136446cc2e90762) (w 0x136603e874d0eae 0xd9c28489170cb5 0x1d7c26484e508ca 0x13663ac875309b2)))) (q (q (q (w 0xbd428488d10785 0x192c1ac465b86ce 0x19c431c860f090a 0xf0c30f86230d06) (w 0x19ea307c36708ce 0x9c4323856d092e 0x15042fd81950c6e 0xf5446f86bd05b2)) (q (w 0xbd430783db07be 0x1c7c38e874b06ce 0x139428587570eaa 0x183e3ac807d06e6) (w 0x183a325c0d10291 0xd1419884ef069a 0x1d341c682e90ea6 0x1d441c8874f0eae))) (q (q (w 0x196a1a6c07d09b2 0xd343af88ab0992 0x1d441c8874f08ce 0xdcc272875309b2) (w 0x121a1a6c75900fa 0x13661a48345868a 0x1d3403e834d11b2 0x20942b044ef8eae)) (q (w 0x96e3a3825b0c1f 0x98432dc16b0d79 0x24bc35e467b8d32 0x234626c834c904b) (w 0x30c08184dd0785 0x1af436f82f507ca 0x1324327890d0dfe 0x13763ab874d05d2)))))) (q (q (q (q (q (w 0x1d441c488eb0e9e 0x1d3417483af071a 0x13bc3af88d10eae 0x1f41b98759069a) (w 0x284125407d89ca 0x15040fd8522869b 0x17de2fb82d889df 0x1772468c4c70a11)) (q (w 0x248e13f85dd92a2 0x209203ec4f900f9 0x226c162482587ca 0x251e3a685da928b) (w 0x1bfa4a8c53d0b01 0x5c06b89439286 0xa024b0c74d0e3e 0x5742414963821e))) (q (q (w 0x1a04341863912cb 0x32c1e449678b16 0x12ec0cc8911120a 0x17ec31b8647092e) (w 0xf6c1ea832105b2 0x1934308847f0ffa 0x19c432e86390c46 0x1a0434386890d06)) (q (w 0x162c1b382f508ce 0x1d5438e874b12d3 0x1d5c3a682e90662 0x1d3c23387470eb2) (w 0xcc040496b883a 0x222c0ab86fe92db 0x162c34086830c72 0x105c22286df06ce)))) (q (q (q (w 0x25ac3a88325081a 0x1d5c3a682e908ce 0x226c2bd488b8e9e 0x237c227852912d7) (w 0x19e42b78757090e 0x25be1ae86810d06 0x5244b8c151091d 0xf2434c83fd06da)) (q (w 0xbd41aa86ff01a2 0x188c34685f10b6a 0x197430886870ce2 0x16d63ac858b0d12) (w 0x109c24581690dbd 0x16d44b78699082e 0x1d5c3a682e90b16 0x8ac3a3874f0b6b))) (q (q (w 0x251c285888b0ea6 0xc9421c840c8c47 0x188c4bac75112e7 0xba4285888b0ea6) (w 0x188e4a387570e9a 0x1d4447589690ea5 0x254420b8443089a 0x1d2c3a386230ec2)) (q (w 0xcc428587550e3a 0x1d3c3ab874d05d2 0x188e3ac807d128e 0x125c489801d0975) (w 0x17ec31b86470b8e 0xd641ed83d505b2 0x18e4326861108fe 0x1a2434186710cba))))) (q (q (q (q (w 0x1c743a586810d0e 0xd9c17a84670eaa 0x132c31b893c9117 0x6c00189110b2e) (w 0xf0c1e3832106fa 0x183430f87fd06b2 0x18e432086830ca2 0xbd4233847f0c7e)) (q (w 0x6cc26b44cb86ce 0x142c445858a8367 0x119c11787590662 0x162a306c41d0e9e) (w 0x105c445874f08ce 0x18343a88325081a 0x1d3417483310a16 0x1d644a3874f0eae))) (q (q (w 0x258a233c623045e 0x138c0f18749037a 0x2464249852711f6 0x1d2c4b78355063a) (w 0xbd411787550e3a 0x184434685f10bc2 0x1d642c586890cba 0x14a42bd45e180fa)) (q (w 0x17862f086fe8be3 0x1234306c1690d31 0xdb434c461f86ba 0x105c344c4870cbb) (w 0x8ac31182e90bc2 0x1d5c3a684670ea6 0x1d4c4ba89470e9e 0x1d5c3a682e908ce)))) (q (q (q (w 0x1d8429e88de88cf 0xb62233c75708ce 0x18dc17785e18bf6 0x60424985bf096a) (w 0x14a429985350a42 0x19043398651102e 0xd9c264847f0c7e 0x17ee238858a8b7f)) (q (w 0x12d429484930a41 0x19c4335864d102e 0x132434086870d06 0x149c11185508c47) (w 0xbd427b463f8a42 0x1d643af84c908da 0x119c2b7863f0926 0x13de4a3874f0eae))) (q (q (w 0x1d4c11588ab0b7d 0xc9420684170872 0x1d2c4a384f70ea2 0xcc43ac87550e3a) (w 0x1d7c3ab874d05d2 0x188c2c544f788ce 0xb122dfc4650eb2 0x2312311c26102be)) (q (w 0xbd42df464d864a 0x1d443af87591156 0x1d343b0864d0e9e 0x21ac34445bf8eae) (w 0x251c2df87530c9b 0x1d3417484f70ec2 0x18ba233c4670eae 0x211423344f78c82)))))))) (q (q (q (q (q (q (q (w 0x194608f84148b7f 0x8e2308c9170c21 0x139c265467181a2 0x22ac17a80e9083a) (w 0x1c743a585db0e9e 0x1d7c285874d0eaa 0x150c3b087590b7e 0x20cc3ac40e988ce)) (q (w 0x1ff441388168997 0x176c3a788ab05ea 0x3a43a8840d063a 0x1d642df875f0e9a) (w 0x3a623383b50a52 0xf9406188790ab5 0x1af437f82f50992 0x251c3a786738c9e))) (q (q (w 0x1d7c17280e90ea6 0xed429487590b7e 0x251c11540e988ce 0x2502074c0e908cf) (w 0x1d7c3ac874f05ea 0x1d342ed85210926 0x1882074c0e90b7e 0x119c07445bf85ea)) (q (w 0x119e2ee827c81d3 0x12222eec9310eb1 0x1d42310c35d125e 0x11242c046818cda) (w 0x1a1e2c087608d07 0x10742fd88290905 0x209e07e84008bf7 0x20a62c589030801)))) (q (q (q (w 0x21ac2c04845820a 0x222e17a87fc90f3 0x1d3a074c4f901d1 0xe341c4886d0b7e) (w 0x21b607484930eb2 0x20a2317c81f0c5d 0x207e3a8846f01fa 0x207c14a88450e91)) (q (w 0x207e3a8846f0dbe 0x19f431688610801 0x207a316c58b0d0a 0x10e4227841706e6) (w 0x1d5c3a6886d05d2 0x147e074851f09c2 0xba233ec24b0e8d 0x1d5c3a6886d0d12))) (q (q (w 0x237c3af451f8a3e 0x3a43ab85190a3e 0xd7430883548a33 0x147e07483af090e) (w 0xcfc308c33d090d 0x1d343ab851f05d2 0x1d3c17a875108de 0x1d6403e84e3063a)) (q (w 0x219c3a4451f8a32 0xf9412d85730406 0x544264867309ba 0x1b7c3af86bd0dfe) (w 0x2364327848b0a46 0xb941d883af121a 0x3a41b9874d0eae 0x96e3ac846f0a32))))) (q (q (q (q (w 0x15440f5818f0399 0x9440d881ac839b 0x16d40e641ad8496 0x96c2b7846f0e3e) (w 0x14642918757037a 0x29c0d687470d12 0x1c00680a1014a 0x1c7c12d82e90736)) (q (w 0x1d44074874d0eae 0x73628f81bd0e9e 0x146c2b088770785 0x1c05081ad1176) (w 0x14743af839b0992 0x21ac43c89510762 0x1d3c17a81cd0ec2 0x1f43a687570e3e))) (q (q (w 0x11bc3ac80e906e6 0xdcc316407d8ea2 0xba422786df082e 0x1f43ab874d0712) (w 0x1a24074875108de 0x1d5c03e838905d2 0x1a2203ec0e90e9a 0xbc12441ad8872)) (q (w 0x6b417441cd8496 0x1d343ab807d071a 0xb5424e407d81d2 0x26604c88a0835b) (w 0x83212dc17f0935 0xb4c1cd420d82fa 0x126e257854c8737 0x127a24ec4af0a9d)))) (q (q (q (w 0x5f4105449f82fe 0xe7e169839e8417 0xcb20e7c17b039d 0xb4c1cc432d85a2) (w 0xe76169839c8733 0xc0a0d7c179035d 0x12bc2a54303859e 0x8260be820889bb)) (q (w 0x154228cc4af10a5 0x12b427a451b895e 0xcbe168832e89eb 0x1352195c2d10655) (w 0x12ac26b44d58956 0x12b625684f289af 0x2322279c17d10ad 0x5fc457451f85a6))) (q (q (w 0x1536257890a8a97 0x6fa0f5c3b503d5 0x129c29c41bf82e6 0xb1e16382fa8a73) (w 0x14ea17dc2c90645 0x129c29b4323894e 0x7d60ba81f48a6f 0x66a0f9c17503e5)) (q (w 0xb2c1c2419b82e2 0xe0e1658382870b 0x12520cec1710339 0x5dc24b449582ee) (w 0x14ee06b88a4892f 0x255a2a7c4711019 0x5d42e7455181b2 0x16d639f85b88ae7)))))) (q (q (q (q (q (w 0x24122dcc44b1219 0x11944ac45cf8592 0x1a1616589108ce7 0x17ea38fc46b1035) (w 0x165c00145fb88d6 0x16662cc80028b2f 0xa2c8c5910005 0x16dc0c040038b26)) (q (w 0x16de2dd81808b27 0xb620c0c5bd0301 0x17e416c45bb8bea 0x162e346858a85b3) (w 0x17222d5c6410b55 0x19dc30245bd8cea 0x164633b85908b93 0x190a2ddc6770b75))) (q (q (w 0x19a42e245f58cd2 0xe33480028b8b 0x17da2dbc6690b6d 0x195c32245f78cd2) (w 0x60632b81808bf3 0x182216cc65705b1 0x18dc30d46058c6e 0x165e31b85968c13)) (q (w 0x16622f0c6370bc1 0x5e400b45998bca 0x61e0c3801682f3 0x5a0bfc17f002d) (w 0x5f400b417b82f6 0x6160c2801682fb 0x5a2f2c6fd002d 0x1b7400b461b8e72)))) (q (q (q (w 0x19063a080168c6f 0x5a321c73d002d 0x240ca40178d2e 0x3e00781948013) (w 0x652009c0130329 0xb3424a41958e52 0xb361668496892b 0xb3224ac4a10929)) (q (w 0xb5412d42cd8942 0x125e254849e84b7 0x153224fc4a90a95 0x12bc0f5454b8762) (w 0x5fe16a817e83d7 0x17920cac7970329 0x1e6c30d454d8e0e 0x186e37386368bcb))) (q (q (w 0x190a31bc7a50c81 0x1a8400b46418f3e 0x190e23a864a802f 0x19161f083d70bc1) (w 0x1f2325c24d0e8d 0x904279407d89f2 0x19a615e855c8caf 0x169443e866b0af2)) (q (w 0x240be46759296 0x183436f4677801e 0x1a5e2d288c08d1b 0x98436ec29b0589) (w 0x1ca613089088dfb 0x1ce61cd80a70a45 0xaea39ec30b0e89 0x16942f3474183a2))))) (q (q (q (q (w 0x15ec40884008f2f 0x20462cb85d2901b 0x23ba40dc1030c85 0xec4293481f875e) (w 0x75c27a48538a46 0x1a0e34188578b0a 0x166203ec07d0eb5 0x21860a680cf0192)) (q (w 0x1872433c59b0c91 0x2444f461d8b32 0x1492436c00f0026 0x78c41b487786e6) (w 0x228608d874890f3 0xf1407e83730821 0x22be1d68744914b 0xd52410c82111f1))) (q (q (w 0x254c2bd48bb85d6 0x105c462c89b1183 0x1f43ae852b0896 0x1d5c17484490ec2) (w 0x17bc4a248c98e9a 0x1d4433688c891d7 0x1d343ab82e9086e 0x23262f782c48cdb)) (q (w 0x1d7a315c62b0801 0xed446f466d8cda 0x19b43a6875705d2 0x23be27c875a8cdb) (w 0x19b225fc4bf0795 0x1e5c162466d91de 0x414315857a8f2f 0x143c2bd462b853e)))) (q (q (q (w 0x1af408188208a1f 0x5441b8816b0dfe 0x122c30686df1207 0xf0a482c66d090e) (w 0x33c1a985cf07c2 0x1684496814b0192 0x2244202881d0c4a 0xec42c2490b9296)) (q (w 0xb141e782971136 0x98449685e70172 0x1bfc35e81030b4a 0x16e41b886df02d6) (w 0x121c3a6875705d2 0x1d7c336848b02a2 0xf2a482c9050e9e 0x1ca435e48bb9176))) (q (q (w 0x1a6433f816b0bde 0x14ac21382a50af6 0x1a36346867f82a2 0x2122394c66d0915) (w 0xbb42e7490d83c6 0x14a428842f785ee 0x244e06485ce9223 0x19ac16288c30abd)) (q (w 0x21d631388750bde 0xf3c443809d113d 0x1034208805f122f 0xba449ec3871233) (w 0x2506336874d0eae 0xf14313887511d5 0x208407e841106e6 0x1bfc35e80c304c2))))))) (q (q (q (q (q (q (w 0xba41b885b902d6 0x20940a8874d0eae 0x122c24389410e9e 0x24143a8875f0cda) (w 0x189e27286868b73 0x16e4340893d0455 0x19b43a6875705d2 0x16e6213862a8457)) (q (w 0x121a315c4e70e89 0x215c2c0468186e2 0x1d3a410c5470d0f 0x236436f85db1206) (w 0x1ca434084f902d2 0x1d343ab866d090e 0x20963ad87510456 0x20fc47c80fd0821))) (q (q (w 0x162c35e86ff11b2 0x1ca40a8864f09f2 0x8ac412893d0e9e 0x1d343ab82e90cda) (w 0x142448486268c9f 0x54434081690dbe 0x94c336848706ba 0x8ac2b284c70ad2)) (q (w 0xec42d285e70cb2 0x2094394864f120e 0x1d343ab82e90cda 0xdcc18e840c8c4f) (w 0x21cc30983c906aa 0xf3a327c869103a 0x2254313466d86e6 0x1d82394c8e70c4f)))) (q (q (q (w 0x113c43586df0cfe 0x1d4431387570e9a 0x189a33fc07d0eba 0x108c200465d8cba) (w 0x40c4a5890b1122 0x2096116849a8847 0x1d7c33f865d090d 0x78c147467f8e52)) (q (w 0x20942c3472981fa 0x1d5c43648258b02 0x105c4a7858690af 0x21d600f82c690db) (w 0x2366229845505d1 0x2174431c36710c5 0x41449548eb903a 0x17fc43a490381fa))) (q (q (w 0x11ec2dd835706aa 0x2841cf490587da 0xd52485c3d10796 0x212a43ac35710ea) (w 0x23bc3ac492b8602 0x13243fc850891df 0x107448a859f11de 0xfb42fb865508f6)) (q (w 0x106420d874b0eaa 0x14e232ac8eb0ebe 0x1212477c5610432 0xd9c40e885d1252) (w 0x148232ac6551283 0x156a4a2c5430712 0x3741e848ef91de 0x7ec2a28522928f))))) (q (q (q (q (w 0xcdc19a83548a8b 0x12c00d8598929f 0xe124abc35906aa 0x2461e183c70122) (w 0xb624acc341065d 0xdcc30c80e9060a 0x1d2c3aa83c30122 0xacc42b42d98eba)) (q (w 0x17dc31984348c33 0x78c119867c8c67 0x19f612980b90a2a 0xe0a455c8ab1281) (w 0x25e2898511012e 0x10342088329122d 0xe4c08c889e8707 0xbea4b1c40d0826))) (q (q (w 0x25a61ac83550096 0x250e4b080db1285 0xba444f82fd1095 0x1d5c3a683250652) (w 0xc74495896292c3 0x1d2c3aa8759120a 0xfc435e83e70776 0xe4c44f492b882e)) (q (w 0x25be19483831096 0x10c436f842d1255 0x14541b983829257 0x15743ad89210422) (w 0x204c309892b0992 0x1784434881d0cc2 0x1d2c3aa842d0a56 0xfb420b87510e3a)))) (q (q (q (w 0x4163492b87ce 0x17fc30382fb12d2 0xfb42dd85f7120a 0x258a000c47b07ce) (w 0x253c36f82eb1096 0xe4c4b08001085e 0xeec3a587550706 0x1d6449e83f10d7a)) (q (w 0x184c3ad84170ea2 0x22ac3af8941103a 0xcec27440018caa 0x13241c1c509058f) (w 0x1d7c3a5875509d3 0x241617583d08bff 0x24542cf85ff0001 0xfb432a88ab1256))) (q (q (w 0x1d7c4a0847b07ce 0x17fe1c889188003 0x22ac2ff80010eb9 0x632a8751082e) (w 0xf2a32ac67d0789 0x4475467d85fa 0x22ae08c88d28003 0xa3a04cc09901ed)) (q (w 0x8b428d49198236 0xc0618083d09257 0xa444a0c21f0415 0x17540a44961852a) (w 0x258e08b82908bab 0x2941ce49758396 0xc944b989778826 0x1a624bcc2e50872)))))) (q (q (q (q (q (w 0x25f6243897b86de 0x1d7c29584f90995 0x12540f488668997 0xbd41de85110a2a) (w 0xf9435e862106aa 0x1886295871d0eaa 0x207433086130996 0x1d3c206831d10d2)) (q (w 0x132e00087530ebe 0x10f436f829f1181 0x1d4c3af852b082e 0x1954417497f8002) (w 0x21cc33086130c42 0x104c18e8869103a 0x132c1b9839d014a 0x25e411582e112fe))) (q (q (w 0x14ac3a780010ea6 0x132e3af87610eba 0x43a9860d0915 0x1d8429585b90dbe) (w 0x1d7c3a7875106f6 0x100413c857a8b73 0x1984448887d0a2a 0x16e420b88691296)) (q (w 0x1d3c265875106f6 0x1d7c3b0875d0a56 0xb12265c7490eb6 0x1d7c0a8829d0cf6) (w 0x15722dcc0010ea6 0x16e424546218a06 0x43a9858b0bde 0x16fe2df87588b73)))) (q (q (q (w 0x195629a85330c55 0x21f433dc57d0af6 0x10f436f829f1296 0x1d2c3aa85b9082e) (w 0x1d243b0875f0e3a 0x1d4c265807d060a 0xc7c32245b98002 0x18fc1b983c307fe)) (q (w 0xbd424982cd0c8e 0x1d5c27c87590b7e 0x1d3c3af874b0eaa 0x132c03e82e10a16) (w 0x16e43a880010ea6 0x252c448886910e6 0x13e42df49798eb6 0x142c3a7875f059a))) (q (q (w 0x1d5421085e10c8e 0x1d844bc84250e96 0x1f418285b90ea2 0x1d6c00087530996) (w 0x16e606785ce8997 0x15ea2dfc2f50785 0x4741ce49798aae 0x121c19e840d0826)) (q (w 0x19fc31382e50872 0x19fe26580010ea6 0x121c20b843d12d5 0x1d84295894b10fa) (w 0x1d7a4b5c75d12f6 0x1a3600087530d1a 0x1a3424584171019 0x1d441bd851503c6))))) (q (q (q (q (w 0x43a9867f12d6 0x21a433084cb0e9e 0x14ac4a5887d1122 0x132e3af87610eba) (w 0x132c33fc97d00f9 0x188a346c0010ea6 0x1d4a311c6df1136 0x1f44bd8001091e)) (q (w 0x203600087530996 0x188e34c86230cb5 0x1d4c3af843d101a 0x1a342c585ef0002) (w 0x1f44bd848e8cb7 0x25fe27c875892d7 0x196c22f860d1019 0x1f417082df0d1a))) (q (q (w 0x132e00087530996 0x1422311c60d0c45 0x1a361b0865b89ce 0x162c2f786230915) (w 0x20363af80010ea6 0x105c462c43d1189 0x14ac0008753101a 0x26063af87610eba)) (q (w 0x260e17083111215 0x17bc31184890cba 0x43a984cb0b16 0x242a4c2c9810ebe) (w 0x123a4c3c2e105fa 0x113c11589899306 0x21f4311857b1136 0x105c2c5894b0bde)))) (q (q (q (w 0x1d742958981130a 0x1d4c26587610ebe 0x1d4c4b5822b8002 0x2e433649818002) (w 0xbac17e85dc930b 0xe4431f83cb0926 0x1776170875f0eae 0x1774306c60d08bd)) (q (w 0x260431185e71006 0x1f416f82e1101a 0x1d4c265875f0456 0xc74209422b8002) (w 0x17761bd862c8997 0x1d442ee89890e9d 0x21ac228843b0dbe 0x1d5c3a6848b082e))) (q (q (w 0x1d7400087530456 0x8ac1a288248bbb 0x189c17280010ea6 0x1d4a1a2c0010ea6) (w 0xd161a2800112fa 0x294311c32f0825 0x18b6483839d001a 0xde41c080bf0b9d)) (q (w 0x40c20084030292 0x1d540b586ff0d7a 0xe0634c81510e3a 0x1d4440e85a109ee) (w 0x114421d83050dbe 0x17741a2841710d6 0x1d4c11587570e9a 0x25ac1a2c75d0002))))))))) (q (q (q (q (q (q (q (q (w 0x9222eec0010ea6 0x230c162480d8406 0x19fc1a248c3905e 0x100a33fc0010ea6) (w 0xdd41be892d0b72 0x224437f84230206 0x1d7c38e87551296 0x1b7c20b8151060a)) (q (w 0x19fc21d875108a2 0x1d4c1a2807d0bba 0x10021a2c22b0002 0x1bfc081892d130a) (w 0x105c0a8894b1122 0x10ec3a884510dbe 0x43a985dd0cfe 0x61a2874f0456))) (q (q (w 0x22c2115c59b0ccd 0xa8405d80bf00e2 0x20fc16281490296 0x110417443458bde) (w 0x172c0df4423888a 0x20ac24144458b6e 0x17422eec3670b97 0xcd433fc9690c06)) (q (w 0xd9c44583db05ea 0xbfc1e8482b874e 0x93c10e820c9163 0x3241e4496b84a2) (w 0x20ac241498186fe 0x193c1ac8145090a 0x217448a885f05ea 0x1632327c367103a)))) (q (q (q (w 0x1d1c2e8851503de 0x120c07083e90ae2 0xe4c4a1889f090a 0xf2c1e886bd06e6) (w 0xbe4177807112de 0xca43fe835705d6 0x38418041ef863a 0x1d2c3aa864e85f3)) (q (w 0x1d540f743018ea2 0x22820f7c71d0e96 0x10c42ba86df04fe 0x138c0de896501fa) (w 0x1a3427281ef0826 0x1d5c11484c70a12 0x219443486610ec2 0x24542cf885f1296))) (q (q (w 0xd9c3ae881d10ba 0xc043a78001127a 0x6b43a886ff0ea6 0x8a20f7c4f90eb2) (w 0x133c1144301876a 0xc7420388ba8aeb 0xd9c20b8966880f 0x7be37f81ef0ea6)) (q (w 0x215a415c9770819 0x24442b248a1844a 0xfa41c184c70962 0xdcc4a184850906) (w 0x25bc1e583d10d7a 0xca41aa82eb05de 0xd9c3a58755063a 0xc3c3fd89268963))))) (q (q (q (q (w 0x181c30185f70ca6 0xf44175894f12d2 0x52424180b9074e 0x3f40ae8367090a) (w 0x193c3a784b10826 0x19842b7874b0eaa 0x24542cf885f10d2 0x1d4440e885d0b42)) (q (w 0x1d7427c87590002 0xc3e0f786ff0ea6 0xd9c36f81570b95 0x7bc1878417088e) (w 0x7be37f87530ea2 0x1042187c29d0589 0x7bc3ad44b1822a 0x9360f1824c83df))) (q (q (w 0x159e2a482670acd 0x180e27682af0b0d 0xa3414880a30415 0x1bc036895a8c9f) (w 0x138c0a681c50396 0x23441e884e50172 0x1fee189831b062e 0x8a245dc4f90359)) (q (w 0x1974468c2e1062e 0x40f784870eae 0xa94282857c8cbb 0x182a488c5a50cf2) (w 0x25a403880730b32 0x24f617a898106b2 0x2e43fd891d0e91 0x24f43a783d1080e)))) (q (q (q (w 0xc4c0a8868d1222 0x2344114848f098e 0x105c3b0871d0e96 0x19640d6843d0dbe) (w 0x189430985a10b4a 0x15d43ac875d103a 0x197421b84390c4e 0x1d5c00081ef0ea2)) (q (w 0x1a222bac75b0dfe 0x7bc3a885750876 0x19744bd86268cbb 0x1d442ba843b090e) (w 0x198428841ef83de 0x1074475457590d2 0x1d4c0f787610cbb 0x1fee10082508d13))) (q (q (w 0x161a488c22d0939 0x18624a1c4ed056a 0x215a30cc585036e 0x131c2b6856704d6) (w 0x159e27284ed0a12 0x248410988bf0a25 0x9c435e8163058a 0x1784263856d04a6)) (q (w 0x159c49385090e8e 0x1c743a5875509ca 0x16f40df827e8acf 0x1ff4329832107f6) (w 0xe0c28482ef0ff2 0xb14129856d098e 0x106420d874b0eaa 0xf407c438386ce)))))) (q (q (q (q (q (w 0xa5c49483828b7b 0x159c43685870e92 0x14a42a4885706ce 0x107c36f89430c32) (w 0x1d4c20b841b0832 0x179c34480010ade 0x207430985a50cb2 0x219443486610b3a)) (q (w 0x1d643ae81ef1296 0xe0e3a988eb09f2 0x159e17082e50c4d 0xbb41e4808f12ad) (w 0xbb632386490bc2 0x8411a8321127d 0xf2425c8355011e 0x1454176849505ea))) (q (q (w 0x187c28485710a22 0x105c21084270dbe 0xdec38e874b0eaa 0xf6435e42ed8d1a) (w 0xd9424785fd125e 0xf663a5875506ba 0xf641ac81470dfd 0x12e404680210b32)) (q (w 0x1d6417a83c30792 0x10041ff804f09f2 0x2354330868d05da 0x1964309862509ee) (w 0x131c2d2881d10d2 0x1c743a587570452 0x1d841c185670002 0x860f7875d06f6)))) (q (q (q (w 0x237c26b818b0939 0x242c18984f905db 0x1d5c010874f0452 0x159c00081ef07ee) (w 0x3143a340218706 0x9bc13383d98d7a 0x215a2b8c5490ad2 0x13ac276862709a6)) (q (w 0x78c11a864a8c33 0x2e429485630a2a 0xc742714235832e 0x105c42b83ff10b2) (w 0x186411a8581036e 0x131c25c837b0ae2 0x9ac13883d8846b 0x41418e840487b3))) (q (q (w 0x74436f874909c6 0x13b42c389430c06 0x100448186de8ac7 0x158c20b84510afe) (w 0x14540f183d910ae 0x15c42b2856d0a52 0x19841e4823506f6 0x21a431284f711aa)) (q (w 0x1d640d682f5103a 0x1d740f7837b09f2 0x6b601080010706 0x1d34189864d0c4d) (w 0xfdc48580210eae 0x1d3c1c1856703de 0x54445b4235835a 0x21ac27588e70b0e))))) (q (q (q (q (w 0x94c3ab874d0c4e 0x11441c086de87b3 0x260c243848f082e 0x168427b83d9060a) (w 0xfdc2d2881d0bce 0x1d3c2b6875d03de 0x8411a8001035a 0x227a010c75b0706)) (q (w 0xdec2df41ad8402 0xc4c1e541ef8d16 0x71414640e981d2 0xe5c29342358406) (w 0xe0e0eb85848703 0x10321ecc0c10291 0xa3a275c3490682 0x19743a945638406))) (q (q (w 0x218c3a945718ec2 0x25fa2dfc5a50c72 0xf6c2fb461985ea 0x18644b482d90c0e) (w 0xb66285874b0eaa 0x1d6a2fbc2a30b35 0x1894309836705b2 0x1d842168429103a)) (q (w 0x105c2ff874f0ea6 0x842b887510b7e 0x594034807e85b3 0x1a6442b889b007e) (w 0xac422c457184e2 0x187e29e89510b06 0x25442c281d71141 0x6dc2b485bf082e)))) (q (q (q (w 0x401082d90a7a 0x123c306848685b3 0x183639c85208b7f 0xb7c2b383f70b7d) (w 0x8416c807d062e 0x16942f389088c97 0x121c0a8843d0dbe 0x1d843258751091e)) (q (w 0x1f42b48253062e 0x1936000802105b2 0x192c3a888c5090d 0xc5c3b0864d0a52) (w 0x192e01082d900fa 0x20ea2dfc3110b7d 0x147420080fd051e 0x13dc3a883cb06e6))) (q (q (w 0x19e42bd8297103a 0x16fc01085290b4a 0x192c2b282df0ace 0x416c802100fa) (w 0x2f42cb45678ec2 0x1af434286470792 0x12d42b8801d059a 0x1c743a587550972)) (q (w 0xc84281806f060a 0x1d3c30c835506b2 0x1d6c27c87590ace 0x23542bb857b09ce) (w 0x21a433c86130c4a 0x142c3a885a5103a 0x15942a085290ec2 0xb6403e864b0ada))))))) (q (q (q (q (q (q (w 0x1d2205ec0010042 0x245c08f86df053e 0x17fc2038415087a 0x32c423429f8722) (w 0x16dc0cd85990426 0x1d6416684bb003a 0x182c27c85f50b8a 0xd644b4804b0c0e)) (q (w 0xa7c3a7861906aa 0x15dc2bd84e70eb6 0x21a433c861311aa 0x2f41fb85a5103a) (w 0x142c38e874b0eaa 0x94c2b285290ec2 0x8416c864b0ada 0x14142bb40bd8002))) (q (q (w 0x14a43b085a50cf2 0x2f4000864b0aca 0x2f420b897c817b 0x2f616c802100fa) (w 0x40c20083450c61 0x1c743a587550dfe 0x114436f815104a6 0x1af4243843b0ea2)) (q (w 0x123c18983d101de 0x14f42b48565062e 0x8416c807d017a 0x159407483730002) (w 0x2f400080210a7a 0xa8443382cc8197 0x179c46a82c5096a 0x1d3c17a85a510d2)))) (q (q (q (w 0x142c38e87550196 0x1d642b48253098e 0x1b7c2478151099e 0x159418b848708a2) (w 0x4010807d0a7a 0x105c3ad80bd05b2 0x14f42b28317090e 0x8416c807d017a)) (q (w 0x151c46f40018002 0x1a409b402185c2 0x208417440bd82ca 0x3a618b85648197) (w 0x104a14fc09f051d 0x152c2c442d98846 0x2be05780a8868b 0x532203c2e108b1))) (q (q (w 0x141c2b0456781a2 0x178433285368ae3 0xda41b587448b6f 0x171633684008b7f) (w 0x17d61ca80df079d 0x153a2ffc53f0a41 0x87c104461981a2 0x192e10382948c63)) (q (w 0x156a326c5e10cc9 0x97c2cd46538cd6 0x199617284f48cbb 0x217440985710909) (w 0xf122b8c81d10d2 0x2144147468986f6 0x1a6633c867a8d17 0x12da35ec5490ad1))))) (q (q (q (q (w 0x100236fc1970926 0x71c14846ff820a 0x1ce620b857a8e3b 0x4ac19c83ab042d) (w 0x574380412b825a 0x85e1308776825b 0x18aa19cc1c90529 0x42c2cc43ab899a)) (q (w 0xa8c1624749820e 0x8642bd475384be 0x165a10cc2a3058a 0xba23aac109021a) (w 0xb12227c44f0896 0xa523abc29904ba 0xa423acc291043e 0x87c2c2475b8236))) (q (q (w 0x104c052840c8ec3 0x193632688ee8ff3 0x8a410c207051d 0x8e04481b90636) (w 0x1d9c39188510701 0x7fc2a085228113 0xa44051828c8373 0x20ee22184108637)) (q (w 0x8a2180c3010ac9 0x88c105422985da 0x215e10f82ba85db 0x822431c09f02f9) (w 0x219e29385210446 0x149a436c3910a4d 0x226e1c885210446 0xe4444d82090a4d)))) (q (q (q (w 0x22860de81e0913f 0xba245bc1c712c1 0x83412542fd85fa 0x25ac453818b0362) (w 0x160c1a48458914f 0x197c28a48bf8b0a 0x23ae0f68236918b 0x2442481c31307a1)) (q (w 0x14ac2ae49118afe 0x249e2788586922f 0x160a494c53d1249 0x12ac33b84ed055e) (w 0x6dc2b284f3043a 0x148416980a70ad2 0x210ec53d0a46 0x24be27d8895912a))) (q (q (w 0xd5a49fc4fb0001 0x232c2c5494386ce 0x13f40d748cb853a 0x3c2a6495b83c2) (w 0x1c4400987110012 0x69c06c825092cb 0x148c429851892cf 0x25be157864e8a33)) (q (w 0x126a4bbc3af0735 0xd2427a48cd919a 0x13d21a4c5850b06 0xe0c2c0497b83a6) (w 0x25f60d881e08707 0x1be226ec8cd09b9 0x148a466c41d083e 0xfc435a497f893e)))))) (q (q (q (q (q (w 0xfc436449898dee 0x25f44ad498b8f86 0x105447a832e931b 0x26460d38250931f) (w 0xb8417283af0d01 0x1bac21887c48d03 0x239c22f4993919a 0xd1c03649958916)) (q (w 0x1a124cbc07f010e 0xa324ccc321063e 0x14a443b499b8556 0xb7c170845e90ef) (w 0x22b64c988ac88bf 0x264e1e7888701c5 0x6844cec07703c1 0xdb41b782e88343))) (q (q (w 0xb840d9856c86db 0x1cf24cfc569093a 0x15dc2848215066e 0x46420945778af2) (w 0x3ca4d0c3290e7b 0xac43ad49a3807e 0x48602f81208eb7 0x26962a482ab0b05)) (q (w 0xe7c48580070605 0x26a620e870a934f 0x26ae1ee83e50d95 0x26ac36a83df0f99) (w 0x1eac1f886c69357 0x26be053820c935b 0x26c617082e506e1 0x26b64d589ad0f69)))) (q (q (q (w 0x176a4d9c8850e59 0x8324dac3cb0626 0x26de1278249013e 0x1c22020c3190081) (w 0x54c1ec49b981ba 0xf2c189856c87b3 0x26f62b689ac9377 0x122a427c84f0d25)) (q (w 0x2c407d49bf887a 0x125e16a84969383 0x244224fc2d5093d 0x12ac0d94911876a) (w 0x19de00986768367 0x2642344c46d0d11 0x11c4426499181c2 0x213623a898088e3))) (q (q (w 0x241a2b3c4750acd 0x228c31f498190de 0x8617380208c7f 0x7ba2dbc4a70b6d) (w 0x129431541ef88de 0xeae25183aa8c57 0x218232ac4a50ca9 0x21bc316447588ea)) (q (w 0x218623b893c8c5b 0x1e603c800500f5 0x250a03dc1950ced 0x11a44ae467788d2) (w 0x22de00688b6927b 0x250e429851b0a45 0x20a4e1c1a712d5 0x105c20849c5862a))))) (q (q (q (q (w 0x272632482cc938f 0xf424e5c2f50fd1 0x13243fa49cd8606 0x13243f849cf8fd2) (w 0x13243f647e58fca 0x4c31b47f18fc6 0x27463ee8009001e 0x91a4e9c09d0245)) (q (w 0x37412549d5833e 0x26e64dc86b693af 0x144228cc2030a31 0x10ec2c3451186f6) (w 0x3c009817e93b3 0x1ea254c4a90012 0x4c0bc49db83ee 0x277e1d8849c93bb))) (q (q (w 0x48a0c0c1810bc5 0x178e18d829100be 0x1dd24f0c4c90ab9 0xe4429049e389f6) (w 0x279e1c8888693cb 0x104a05fc0bf0b31 0xca432849e98236 0x27ae2f885688ca3)) (q (w 0xa5414882ad13b5 0x138e45d84e293db 0x80c406802f0495 0x68c4ed824a9177) (w 0x39c13a402f805e 0x137626e858284eb 0xd2426e86650935 0x102e20585e289bb)))) (q (q (q (w 0x178e0158029049d 0x1272332c3170ad9 0xa5224ec20303ee 0x2742a649ef813a) (w 0x27ce06f824a93e3 0x22f24e3c373138d 0x21dc2bd495392a6 0x13dc33c88778802)) (q (w 0x1c524fac81d0b4a 0xf842ad49f789f2 0x12a24fcc62b0756 0xa3a4fdc26704d6) (w 0x184c1ad49fd8556 0x2432049ff903a 0x28063eb8013001e 0x5ea501c1c10635))) (q (q (w 0x1baa502c0130012 0x1b1a503c10f0202 0x1b62504c0d10182 0x1b8a505c105021e) (w 0x30c3be4a0d8206 0x1da2507c6c10e06 0x1da650486bf0186 0x3c00980090bc9)) (q (w 0xc4c3fb4a098fa6 0x284e18887f69423 0x207c3fb84bd1369 0x23d44678a1105d2) (w 0x8ea508c3910822 0x564162423b81a2 0x36c0bd4a1584ae 0x12ac2b24a1781ae)))))))) (q (q (q (q (q (q (q (w 0xbd43f144af895e 0x1c4a50dc3591433 0x18fa50ec6cf02b2 0x287e16a82d305ba) (w 0xf3a510c2030a49 0x13840e74a23813e 0xbd41ac41cf893e 0x289621485e089c3)) (q (w 0x17f232dc3690cb5 0x24da513c42d0852 0x10b4512493787da 0x28a60328136944b) (w 0x15e2515c397118d 0x107c2e546218c42 0x28be085858c945b 0x1e5a518c4fb0f65))) (q (q (w 0xdb2519c46b02ba 0x123c51ac48b0896 0x28e635186e9146f 0x1eaa51dc16b091d) (w 0x5440ae81551472 0xe6a51cc78f0f5e 0x21da51ec52710a6 0x78243bc87d1122)) (q (w 0xdb42474a3f832e 0x290e066858c9483 0x11ac087841d0ba9 0x291e20f86fe948b) (w 0x1612191c3a50645 0x41c5174a498a7a 0x290e0638a42945f 0x11fa525c2cd096d)))) (q (q (q (w 0x28c43a74a4d87da 0x144c19185169463 0x125429785128647 0x822527c6471242) (w 0x1da43844a51814e 0x295621d848a94a7 0x295e27c84970989 0x21c420e810f10ed)) (q (w 0x18a41fa4871821e 0x88c4cf48778b76 0x354396499f8ad2 0x15841d4853894b3) (w 0x8141c045398aba 0x158626486688703 0x132a4dbc19f136d 0x5ac24544cb882e))) (q (q (w 0x28e651c870894b7 0x1b8252ec2590589 0x20440fa4a5f84b2 0x20460e3896283eb) (w 0x1d0614787410529 0x44600185a90221 0x7d60ba809303e9 0xa9a2d4c0d10d35)) (q (w 0x10742bd41818302 0x258e12a8592854f 0x44603880730221 0x15a2530c4d30ad9) (w 0x10744604a639222 0x22e410b86be94cb 0x1da406286b6842f 0x3c50240c58776))))) (q (q (q (q (w 0x9c407b4a05832a 0xefc2004a67807a 0x3c0914a6989ee 0x29a44964a6b8026) (w 0x17ca534c901103a 0x96434d4a6d86d2 0x137c4ac4a6f8d62 0x5e412444df80c2)) (q (w 0x26a64d4871a92b3 0x10ae217842b0bf9 0x15b2538c2a10589 0x43c5344a7384a6) (w 0x29de0f1846694eb 0x29e625384a30ab5 0x29ee215865d0589 0x1c6438082590f2d))) (q (q (w 0x1ea4068876a94fb 0x172c0848a6c94ff 0x29b61ea83db14d2 0x172c44883330805) (w 0x48a540c41b1296 0x27f2541c005000e 0x289a542c00f13b6 0x43c3b145f78bee)) (q (w 0x11040598138950f 0x25660be89589513 0x34a2dec2690b79 0x8442da40d38b4e) (w 0x20603280808b4f 0x119a24ec49d0ad1 0xd8c5264a8b83da 0x12ee17a84ba949b)))) (q (q (q (w 0x1bda546c0490b2d 0x2cc07a4a5f94be 0xf6c1b1882c951f 0x1fbc20e87c09523) (w 0xae40ea81389527 0x29b653689008573 0x1e2254ac3770be5 0x275a54bc78513c2)) (q (w 0x247204cc0dd0132 0x58c35b415782ae 0xfc43c4416382ba 0x1af613386bc9533) (w 0x2a6e36b83f10fe9 0x1bda54cca990d81 0xf7c3db4a9d8862 0x2a743fa4a9f8dae))) (q (q (w 0x2a861ef86ce953b 0x21a449688731149 0x1ec44448a58186 0x240420b88a49547) (w 0x19320adc3df02b6 0xa447248a5875a 0x1e2c08787c4954b 0x2a640ab8988954f)) (q (w 0x243e48783d082af 0x3c0ca800913b9 0xda41b588a4832b 0x20b448088330cd6) (w 0x1a22452c4c90b4a 0x40c3bf49898c4a 0x1baa554c6e313bb 0x1ba2555c91d0a9e)))))) (q (q (q (q (q (w 0x10a1efc6b507be 0x10e03f80850632 0x31218cc4ab1421 0x11cc27040c5845e) (w 0x12ae2328a4688e7 0x1a0a270c469126d 0xb8c46846838892 0xb1e25282c685c7)) (q (w 0xb62468c165146d 0x11ac2ea42d9919e 0x11b62368a1a88d7 0xa420f2c17503c9) (w 0x11bc4ff440b8816 0x1756454899e88df 0x21c2326ca790c99 0x11a4526487188ca))) (q (q (w 0x1a0e2a1868288d3 0x188a232c46514c9 0x263c1ce83af05ca 0x92c4d783ce873b) (w 0x24de17a87128c47 0x138a4cfc0c31239 0x262440e432d865a 0x183c47f89ce9313)) (q (w 0x1a3c0a98690935f 0x273e17a87be82a7 0x5f2344c3c70d12 0xf743c049ff8402) (w 0x26bc3f2477d8efa 0xf9436747e58c1e 0x267c38949af8f62 0x1ec43c286cf0de6)))) (q (q (q (w 0x1f3c1ee87b6933f 0xb3e16783ca8f6f 0x15da0c5c18b136d 0x40413e45778c56) (w 0xf4c471836c936f 0x19f633e82e891c7 0x1e220a9c1530d25 0x65c44e477d8efa)) (q (w 0x281c3854a1185d6 0x8044f94a1b9416 0xb3e16982ce948f 0x19ac36984c9122d) (w 0x16941f888091536 0x37c44147e58fca 0xa5412281e09107 0x1b4c2958816949b))) (q (q (w 0x98433586d70d9e 0x246a369c7e50b4a 0x14644a1880d03ba 0x287c101849f12fe) (w 0x80c47088e48fcb 0x1f963f2800091c3 0x1b42369c4790da5 0x1f9449f86d307e2)) (q (w 0x1f960b1893a8da7 0x17f423e87530b35 0x179c33c865b0cf6 0x245414e85a50b3e) (w 0x202c36686b90d86 0xf9c1f68a991536 0x11f636987e507e2 0x1ae639d879d0c55))))) (q (q (q (q (w 0x2562361c0dd1365 0x1b3650f817f0a32 0x2e406e83c71461 0x944053896a8da7) (w 0x1c4c16186968fcb 0x1d12405c93b02ba 0x200425a865b0942 0x20f43a984c90ffe)) (q (w 0x179c32c88d50fc6 0xfb41f385a510d2 0x28c406e83d105d6 0x427d87ef07ba) (w 0x2a1223ec47d1016 0x2a1232dc291055e 0x1c2a32dc65b0386 0x1c5e38b87091312))) (q (q (w 0xa44147820102f5 0x246e06e8a589017 0x1e1438989490f7d 0x100423d84e89313) (w 0x28c252cc3ed07ce 0x1aea532c3dd079e 0x1a4a542c09d1236 0x78403780751046)) (q (w 0x24f2556c0b9048a 0x2abe3d486e9083e 0x1eb449e859b0855 0x1cae374872b0f1a) (w 0x65c0cf889d1411 0x1cac1e8824f05d6 0x97c49d83dd07da 0x235455682c504a6)))) (q (q (q (w 0x169443485e70c72 0xac415582af038e 0x71c1488295052e 0x20cc12f88ae8e57) (w 0x13243ff88010d2e 0x19ac53c886911aa 0x55c35b478d8b4a 0x262a0abc0b901ba)) (q (w 0x37435b8a990a9e 0x8ac29c48af8172 0x1574162821b0457 0x25ac127850b04a6) (w 0x227449881970942 0x9f210dc4c91002 0x1634047859b0532 0x6c54085d10bfa))) (q (q (w 0x1efc4c48471021e 0x1e643e887850e26 0xf44175821b0e6e 0xf9c1f68a31115e) (w 0x3449d83dd07e2 0x169433585e7008a 0x162c2d1881d0b42 0x1b4229cc86911aa)) (q (w 0x55c22384130652 0x55e40e85a101ba 0x55c1e882eb0435 0x19ac2f3800d0ade) (w 0xfc443488d50b4a 0x1ff20abc3dd1462 0xf44175893d0996 0x28c40ab880901ba))))))) (q (q (q (q (q (q (w 0x184c29c893b07ba 0x11e42d2881d0c72 0x1d5c2cd41578ade 0x1cac0ab44cb8bfa) (w 0x86a0abc00108fa 0x21a42f3866b11aa 0xdac3c6421b8b4a 0x1cae416890106d2)) (q (w 0x1e3605c892d1371 0x128452c84fb0f81 0xf441b982eb1262 0xfc43c68aaf079e) (w 0x23543ff872b07ba 0x21a431c865909ee 0x1ff626485a5103a 0x1efc457c41f0bb9))) (q (q (w 0x45c08f87fd0de6 0x86a3fec0fd0ade 0x28c43c683d105d6 0x86e39583dd07e2) (w 0x2264215865d1465 0x14e42e581190de6 0x1c4c3e887990e6e 0xfb400680fd0436)) (q (w 0x15bc3fe8367105a 0x55e0ab800108fa 0x275210dc0df0ff5 0xabc162801304a6) (w 0x202c48d89fd052e 0x1e3c36387af0402 0x291c4ac45398e5a 0x202c14b82c504a6)))) (q (q (q (w 0xf741f88539059e 0x14e62d285e70e56 0x24042f3836b14f5 0x275a32ec5a5105a) (w 0xf7440487b104d2 0xabc50286f30cba 0xa544fe82970562 0x179400a82011016)) (q (w 0x1cdc3cc87d10fa6 0x1f92134c4790a72 0x17d453283d11422 0x1b0c35d453981be) (w 0xfc451885390cbb 0x21a446a872b07ba 0xa5c05e86ac8a73 0x12ac1628a090de6))) (q (q (w 0x179c27b825304ca 0x20740cf89f30f7e 0x26c05383930b4a 0x17d453287e506e6) (w 0xf744048a3101ba 0x14e42f287851276 0x423e847904d2 0x80414a40bd82ae)) (q (w 0x61c13a42658392 0xb3c32e89590306 0x2a144d942698776 0x179439583dd07e2) (w 0x274532893a84eb 0x55c05e8275014a 0x5840ae86d8817b 0x5860ae854c82af))))) (q (q (q (q (w 0x9d60ab82b11022 0x8840a88a2902ad 0x1c5a1f8c20d043e 0x104229cc3dd02ba) (w 0x14e41b985e5888e 0xfc412580b9078a 0xf740ab8479109e 0x13a423f43f19462)) (q (w 0xbc41d2864d06d2 0x132405c86d3078a 0xda628583dd14f2 0x12e21d2ca8f0c19) (w 0xda4127819705ea 0x18e40b1856f07e2 0x18942d2866b0cb2 0x21a446a87ff103a))) (q (q (w 0x20cc34b82530992 0x12e21f8ca3107ba 0x58c06e8197120a 0x21442a83028c1b) (w 0xfc406e864d87a2 0x19403a816304ea 0x11e40a8884f02ae 0x202a13ac1611086)) (q (w 0x94c07a43f18562 0x2ac51883dd0d2e 0x354306824e8cbb 0x17d43f246c382c6) (w 0x94c34b860d14ca 0x21a446a865d0d86 0x58c06a81570992 0x55c1f8884302a2)))) (q (q (q (w 0x11f413a8015001a 0x55a13ac0bd0002 0xda429c460d822e 0x18e40b1856f0172) (w 0x18942d2866b0cb2 0x21a446a87ff103a 0x28c41ee88330992 0x83411080f486d3)) (q (w 0x58c00681510496 0x93c36f83a48443 0x94c29483690442 0x28c41ee86971066) (w 0x13240ab816302a2 0x12e2110c86911aa 0x3741e882eb147e 0x132443488d50442))) (q (q (w 0x55c08c884302c6 0x88602b805d0c1a 0x299442188370d2d 0x584051809d014a) (w 0x423e82750442 0x6c54640bd817a 0x2f43af42219242 0x196c4f68a9c84eb)) (q (w 0x1d449e81e1033e 0x1f742d286390d62 0xda613a81c7017a 0xfc43fa841d1279) (w 0x18e43d288af0dee 0x67c00943a58b4a 0x16d406a820f048e 0x1c643da815b0daa)))))) (q (q (q (q (w 0x7041628253148e 0x1f0c4058295052e 0x8bc2d285e7074a 0x18dc10087a50fba) (w 0x35613a80bd06d2 0xdac1d182110e89 0xb144808a8108ce 0x107c0828a2d0956)) (q (w 0x13dc2d285e70536 0x244c4454105903a 0x106440e86131522 0x56e2d28639127a) (w 0xf4418188551389 0x2e400d815b1462 0x19438c880f08e2 0x41437b86b100ea))) (q (q (w 0x1f6c3d1873f0f86 0x1e2440e85a104ea 0x35605e87e701aa 0x2a4417a894f0cfd) (w 0xe9c1b3881d0c26 0x24ec2d28639127a 0x104c19487ec820b 0x18e406a893d082e)) (q (w 0x132a06ac0bd0b4a 0x594326415b87de 0x1940ad86d501ba 0x1cfc2d685e70d62) (w 0x1bda0adc7db0f46 0x6c1e4420f888e 0x24f41ea83f90b9e 0x2a4417a84731116)))) (q (q (w 0x1cfc3e183671276 0x35431b808b0fb6 0x184c2d286390f6a 0x2f43f3881d0c4a) (w 0x91c1fb8104848f 0x1f9c3ed87a30f6a 0x13dc2e24105817a 0x1cc2e74247903a)) (q (w 0x1c641ac8463060a 0x1f0c48582eb0606 0x24f41c9838b074e 0x184c1e783671276) (w 0x17d42d2881d0c72 0x18dc045810501be 0x1f6c39f847901aa 0xd5817a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425502),(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80274013634694),(16,139104932905173),(17,8597119575042276073612),(23,68915671629080378624761991),(32,941344690761965702),(33,50780788066544879878111366),(41,770203506942501000),(44,102816753819802),(60,11678122127),(61,1026919683100868776),(62,133605763907758),(64,62870046285209169762017416),(68,601707171482019217629267410998),(72,6937420966373282454330931436748870),(75,916177787583101432530488442964),(76,64987585052536518210691208),(87,64383048328715367900954771),(94,74961887142613322434355294),(95,1012654900665982928595003260938),(98,83568722632727),(101,626472924144776597936163848386),(105,118477903405421912725274630),(106,614087779472378416521611558944),(116,136905573933257),(120,55314591967526261657600136),(136,1825580289944514910987658006249487),(144,914332989407846546),(146,119859250954395),(147,107214867234971),(149,25942769225122153660684405521167855158816384720922),(150,100062068129825),(154,121508719665298),(169,85772108693537),(171,10469777441),(173,14413745992150431776585132240159901840629700909323487652831264),(176,657601420891791393),(177,10201341985),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,37480390031619712922959900),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(197,8929061902373466005673),(201,139103590367388),(202,1026919682631073959),(205,161631833481222),(206,161635054706694),(208,788223404620783751),(214,6899906540717149864070),(215,1035927981128999046),(217,128108541313191),(219,16712106153),(220,1121529913046163637),(223,19998793738),(230,101167352135815),(231,124806113878154),(242,30225580726326077035724806),(245,136355885326525),(247,517970588104065111),(249,11289920813158069854226),(250,282270278373146871828672757766),(260,837769598330101906),(261,1089971177462849682),(262,1089973376486105234),(263,9335169515515353694236),(267,136351656902713),(268,14020966716625668972576),(269,968376736504135827),(270,9335174031210683580598),(272,247607957051754753504219119631),(276,76171514204267914326606024),(277,7626493056676983223133020365422626),(282,8966176069101918019757),(285,11437373169657520111647),(291,7932775543322434035738),(294,828762947891413043),(301,15705358563),(306,8670811988390866796691),(308,9150553435094935224454),(314,74961887142635313539326046),(335,846779544618852499),(339,14020088509750865256508),(348,5111711970866114490478215791067284),(355,4575283473772280610882),(358,23757471843),(359,1761475),(364,8412701696994047139994),(369,1135044011537080521),(374,1103514961828012178),(379,247615514129584100224161562642),(380,127008022913159),(381,1486237360156401674),(382,69823878766432928203858114),(384,9298280542513307353309),(385,126457260597382),(391,1441220604195176480),(396,1094502817254269082),(397,103366643761299),(401,921139219441970303187357696050),(405,128657491853515),(406,73148720008353628869181578),(407,128656552321162),(412,1058448728716075162),(418,76473708738656327737770163),(420,1139544861848338604),(422,950360688727310483),(438,8412728724089973784721),(448,1094498968963309715),(449,139104597278893),(450,12470512453668838203410),(460,1089990970954121427),(461,981902380739747986),(462,73148646149317537614151818),(463,1089990970819895442),(469,309521583849251543470790049826),(476,3547447),(489,14430003350),(492,86441664338046867269173273),(495,7895909108658951888924),(515,8265136760399987286172),(517,8154375214670621786268),(529,8412710713539151020189),(533,123314123386407213708361757),(537,2028478672963555933725056765018140),(545,9335079443522806939842),(546,450388552925331466),(551,8412728729037172129949),(557,1135030266232520860),(558,133605361377430),(559,1135028616763613340),(562,563013731606028348),(563,423371354281492506),(564,1585333595798208585),(565,29319845686869884500394006),(566,100953940049925980071526414),(567,50032745693198),(568,10551947470165694996494),(569,1504258906229702670),(570,8296213655892576140887563882840074),(586,23757373539),(587,16242262243),(589,1117027414004367540),(590,76171514069136283052466355),(591,1859759),(596,124806650757288),(598,138554371817676),(599,2040037),(600,990912328638898323),(605,1612345298024849446),(607,128108608544978),(618,136355080093896),(619,128108541313192),(620,15906644173),(621,7674606722724322705543),(622,76473708765685620539818156),(623,15906463915),(624,1585333595798052896),(625,1090000867967975594),(628,61147003124509605997392493151005507650),(629,130306826453197),(631,1121529913046130869),(633,837771247731761298),(634,130307833036972),(635,3514715),(647,114852565067372739238002739),(648,13651113095330339184727),(652,76171477315281164759933111),(653,1135043461982617780),(655,1103514963975757970),(667,13724918087124272185396),(669,118211795427475),(674,1139544311555612853),(677,136355885244595),(678,80273610948638),(679,10551947470165694996502),(680,100616656593031),(688,1693419988130259005),(689,1094478076094898330),(691,10551929453568162258958),(696,4464548966684518973472),(697,4206308038458818846738),(698,522480785271013458),(699,34714767393885933318021884050347961804440849514530),(709,3539038),(710,14351864145614343323654),(711,13651153631026661179442),(712,14499438098204019736582),(713,213311967100962),(714,34458075469069042502090770),(715,14942159955973048975366),(716,15089733908562725388294),(717,224856839192610),(718,3449143),(719,3481969),(720,3514655),(721,3547451),(722,3383390),(723,9150125523854927749144),(724,819734302857355287),(725,3514653),(726,3383583),(729,1117015865104793657),(731,297140974714950986839901093940),(732,16617195862012337758510131421869432850),(733,14499591248083033849922),(734,6752269527285920612497),(735,30226724537062932370325538),(736,139104933011640),(740,3219787),(741,436900847076114464),(743,247615514018863101733507317766),(744,14315123807345938333762),(746,76171514204267911373545639),(747,202324166148200),(749,1035946125889700034),(750,53332622934048),(752,14942313105852063088706),(753,101167351849095),(754,1139531116342124698),(759,3547457),(760,1711502556964552764),(761,2028448957264014187361744988487686),(762,133605092679827),(763,309515236545922659105995464738),(764,3285347),(765,4612122917624390877215),(766,15052993570294320398402),(767,1121529913046376658),(769,1139539913106481325),(770,3318091),(772,3318099),(775,544992735825428536),(776,123709823754443),(777,3514703),(779,3187027),(780,86441553801713007995387935),(781,702641815480746012),(782,12507189738243388162054),(783,5132066197314388150353245138157755),(784,114861825377949682839814200),(785,73147945024407458219982998),(786,3514711),(787,123708749971630),(789,37782953631507185939152930),(790,73148646153823890047664332),(791,2842718),(792,851282596369686674),(793,2515266406971510306941989988876316),(795,1116972981198831736),(798,299612622926008835875686055961),(799,9298276039463033012434),(800,128652659474566),(801,10551929453568162258970),(802,122408203798455938494070850),(805,1094477525197996179),(807,8929070911221921120426),(808,1058466323049701515),(809,1855549574715605080),(810,37783396502004084039499810),(811,837771247530205330),(813,76472970648196653763477643),(815,3416435),(816,3449203),(818,136903225057464),(820,1693419988130267197),(822,14429634643),(823,1585320401054597151),(824,11437373169657520209951),(825,563003285842886688),(826,4612231017761222754398),(827,183624952004622),(829,7707625170971151912696707281289250),(830,69823878766432928606552258),(831,55497297297740534176782494468967809090),(832,123709354041488),(833,9335147004664445837516),(834,2028466291749516060052333485178886),(835,1139544861848600780),(836,846820508149126330986011484182),(837,73449401725068866288173190),(838,202318528970829),(843,544992186069614648),(844,8356662278288005366263019322441762),(860,8633639236378512916532),(861,684627416971264024),(862,139104932520117),(870,623996742166607659126263726214),(878,1441184320109936669),(894,11806461175166765604889),(895,104575551798932480008347677),(910,846779546028163211),(911,29319698112917294823981078),(913,819735405792378934),(915,707150362641645626),(916,103366642786331),(918,963850593868234838),(920,1134987379708313724),(922,1008886590141939808),(924,1711489362825216060),(926,990912328102027403),(928,9298001285247925452954),(930,30226244885683271100694562),(932,123615100291544634567647238),(937,1441220608355901472),(938,122407096840658888262115334),(939,1441184319908610073),(940,102816485294234),(941,1139531114798727325),(944,1139544860908757171),(948,963870386016215063),(958,9150593984536695742522),(971,51681073496096),(987,9298167937122211668057),(1016,136355147202665),(1019,133605361377478),(1020,120960977551507),(1023,196819561537603),(1024,196819561537571),(1025,3383655),(1026,2629919),(1027,11843233051280771596310),(1029,58639839069354975732777094),(1030,1094477526137757862),(1031,86447346669393527331102742),(1032,846779546028187787),(1033,3449209),(1034,8264979067335235330075),(1035,1693419988130259032),(1036,8486484160886587252763),(1037,86441553801710807428620317),(1038,3506270),(1039,133605831188693),(1040,1094478076094660755),(1041,423355959239426062),(1042,9335169527061367455956),(1043,12765845008632473411666),(1044,423388948615282714),(1045,8929215044004330766538),(1046,436900846807679008),(1047,544999332895195192),(1048,3481959),(1049,544999333499224152),(1050,240188780772735499330029838367),(1051,100617260548153),(1052,1094495670428688586),(1053,76472970792326687394119834),(1054,15704268833),(1055,3547423),(1056,1094478076094898346),(1057,126450683093025),(1058,3468402267056396263453),(1059,423369154989801494),(1060,101167352135703),(1061,118210788794503),(1062,12618090908207934595091),(1063,15033565217),(1064,8965991420966902775942),(1065,133605831123122),(1066,118211527385238),(1067,1135011021960085660),(1068,139104596893867),(1069,1139513522008596634),(1070,3514721),(1071,3481935),(1072,465561775549399985527666119129726688968735),(1073,873796744135131270),(1074,3416379),(1075,8966135548799832473746),(1076,3440734),(1077,9335079445721964413122),(1078,1094498968963571890),(1079,14765744323),(1080,8458542304514273450104985848602655),(1081,3449175),(1082,827042477460491792596444201032),(1083,2434136767347830231678982132613144),(1084,100615380738099),(1085,9150593984536427307062),(1086,3416445),(1087,16980418748),(1088,133606032556210),(1089,120410953146515),(1090,7932924192900087103622),(1091,14430126215),(1092,1139547611231699122),(1093,1504258906900848714),(1094,3383631),(1095,2892111),(1096,3416411),(1097,139104933011688),(1098,174),(1099,138548934582331),(1101,1094498968963571893),(1102,1612355193964904486),(1103,73450582456316567458594962),(1104,96218408665131),(1105,16309330130),(1106,20605488388509700368837802018717843488),(1107,599232499111764944048062873734),(1108,16711983288),(1109,8966104026352293486731),(1110,1135030266030686301),(1112,118210990096519),(1113,1135043453391888414),(1114,136355145785399),(1115,8929066404873044705419),(1116,136349642858551),(1117,1094477526137757831),(1118,14020088512500852293692),(1119,76473561110659443088392348),(1120,563013731404709948),(1121,792358097817846380900806754336),(1122,1878064824006098994),(1123,990912328639144083),(1124,238048294404128),(1125,563001634427650090),(1126,1134992874514653275),(1127,14698438810),(1128,8412728714190879137937),(1129,1094495120404332698),(1130,3449191),(1131,8412728729038447247554),(1132,9335079443521531822237),(1133,13872496542762007986201),(1134,833265998635532440),(1135,1121530463070748872),(1136,73450729886136376067539078),(1137,68917073721255861844885649),(1138,1094477526070509718),(1139,15101173920),(1140,1094477526070542490),(1141,11437499272096421175334),(1142,136905573867689),(1143,931043344219167655751412547668),(1144,1094498968963555482),(1145,1139544861244612796),(1146,120410617782426),(1147,851278746333962378),(1148,10551929440923711389721),(1149,1094498968359362743),(1150,2842911),(1151,4612231017210527285304),(1152,436900847076180000),(1153,128107534688406),(1155,8634067138824709439682),(1156,1441220603993653277),(1157,1089990971021230278),(1158,101167351095319),(1159,968375634912002185),(1160,134706416558269),(1162,3473502),(1163,13872514559911175979064),(1164,986391685037965469),(1165,6752197464743073595478),(1166,86441664356061815668711446),(1167,68916704768357243251392650),(1168,222108060123170),(1169,423371354281426970),(1170,1099011914909311159),(1171,1139531665762648237),(1172,9335174031210079281335),(1173,1135043461982617789),(1174,423355959239458838),(1175,235),(1176,1612355193965133894),(1177,202317388120161),(1178,61057026490673648194666635),(1179,126449676247070),(1180,106389936675054052161355801),(1181,53332622901280),(1182,193520556802080),(1183,1925214),(1184,1089975025887764626),(1185,9298276039463032750258),(1186,1139544311555875029),(1187,118210789040281),(1188,3468397745861227175958),(1189,3407966),(1190,4612122919274195189789),(1191,1504253958830006342),(1192,1139547611231781084),(1193,4612231017210527318076),(1194,563013732344250460),(1195,8296332500252484392701897606357010),(1196,7158165463545855164550),(1197,6715403066234830438534),(1198,1585320401457348640),(1199,423370803921633306),(1200,8929066404872709161106),(1201,1747451634826797090),(1202,98967590600734),(1203,824256600088977543),(1204,100957481212298032757440582),(1205,8929061901822569136274),(1206,62870046267194771252543623),(1207,76473487157030168680571050),(1208,15101198369),(1209,1058469622188753101),(1210,1058449279075721355),(1211,995415378779332754),(1212,114852565094394337404878905),(1213,130307833036971),(1214,833262149740863630),(1215,1099011912761753775),(1216,1053963273782313164),(1217,1089990971021205705),(1218,14429085719),(1219,1089998118048161993),(1221,9150566928848098377817),(1222,6826115058623392628870),(1223,1053962723422060682),(1224,968374537145409671),(1225,968389380820631698),(1226,9298172442926768193692),(1227,51989713904173907562283144),(1228,247615514129579596624601300998),(1229,1139513522210095274),(1230,788223404419457159),(1231,5801338663746843256998559864307744),(1232,1058466873409249419),(1233,7416311777694326096017),(1234,1139547610761617589),(1235,73148498570861901959028936),(1236,1135026959375114270),(1237,1117015863091470423),(1238,1117015867252736089),(1239,8486466127797655748697),(1240,14295900304),(1241,6752183951195412414550),(1242,1049465171444646082),(1243,11584825526706189361181),(1245,1121514518809747640),(1246,8560298174177856389209),(1247,123709756276893),(1248,6789217058629136621704),(1249,73146875099735434166681735),(1251,120406858768467),(1252,27381350499),(1253,1135033558256771143),(1254,1035946125218201734),(1255,1035947767103152199),(1256,1116991675178483832),(1257,981870491076845706),(1259,968375087236792473),(1260,1139540463198101692),(1261,8412557571359201657000),(1262,8043618117555973234715),(1263,1135041812513841332),(1264,1693419988130259000),(1265,12215246902),(1266,1099011914909573335),(1267,133605361377415),(1268,990912328102273181),(1269,14020646993489933598780),(1270,68915671624569631903293594),(1271,842270998262898835),(1272,698140964632444958),(1273,968375087236792467),(1274,601692660903777071975251804186),(1275,1892382),(1276,62476251402708054862894843431422951458),(1277,1121521114201645228),(1278,1139513522210095258),(1279,7158178974346951868550),(1280,128654941454504),(1281,846779546028318867),(1282,1026919682631098536),(1283,981870484633411611),(1285,85768014356507),(1286,6862891406993494630427),(1287,963872585039691799),(1289,1094495120404390089),(1290,1441184869798633497),(1291,7932973744041330139274),(1292,128658296201287),(1293,119857236893723),(1294,126454038577185),(1295,138555110088899),(1296,1099011913835569335),(1297,118211594313875),(1298,122408351372412926619615298),(1299,123315045737123898500644930),(1301,1094495670428459155),(1303,117570471193471488694116358),(1304,1753174),(1305,53330340937759),(1306,68917073694226017743511697),(1307,8412728714191080497297),(1308,14362001441),(1309,123709018022033),(1310,8966135553199758000274),(1311,96218677100583),(1312,8412728724088966873233),(1313,117570471175457090184601610),(1314,309514329630138465305336471574),(1315,968376736571383955),(1316,1139547611231649980),(1317,13209463093723271061542),(1318,56524034363538295227605134),(1319,1000367381845531651193816104994),(1320,950361788171845811),(1321,963870386016665623),(1322,139103322202272),(1323,1089998668676251814),(1325,123709823328401),(1326,1441218405239021600),(1327,1116992773615460380),(1328,136902688047273),(1329,1121529362954821816),(1331,9187239741167089385617),(1332,240188780772735502075587452954),(1333,68916815309192502525001883),(1334,1115169305105191638688290884918023634225807366),(1335,136351656837177),(1336,1441182670641168413),(1337,16712007737),(1338,240188780772735502077399400479),(1339,806196014372839450),(1340,206716307021912),(1342,9150404767373192331294),(1343,8043744286519219970071),(1344,3579091738697572548634),(1345,119857237680263),(1347,6863008500583537827867),(1348,66196547657538609962229900),(1349,4243174508307478405146),(1352,436900846740512800),(1353,1135035763588341853),(1354,156546505898354161178027518096747805097990),(1355,113648177664765879021682744),(1357,9298275989428407902297),(1359,9298122867041077305433),(1360,8486186877131357364311),(1361,626472924476817994559859818664),(1362,8965959893569615552647),(1363,9298140900131283918875),(1364,8043618171433854951451),(1365,708167594684214036332414230550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed449680cf14d9 0x4163ed87a30e7e 0x91e49680b9048d 0x1bdc3e1841f020a) (w 0x2f408b811f0e32 0x41606a804501fa 0x33c06484190be5 0x2a0438c880f14ea)) (q (w 0x1f6c3d1873f0f86 0x20742d0804501fa 0x28ca022c7891522 0x23e414d84670b4e) (w 0x11408c87190dee 0x3f43da881d0b42 0x91c38c40458f12 0x41402280fd048f))) (q (q (w 0x2f43e1822f01aa 0x1fb427d88a686d3 0x1e2400689490172 0x2f43e18719020a) (w 0x203c0ad871e86d7 0x56e1b387190f12 0x20c1258165121d 0xf3c42a854b010a)) (q (w 0x13c4174815b0172 0x274415a81db0b0a 0x9d435881e1033e 0x1f7412d8545128a) (w 0x15c02880fd0f4a 0x8bc082804500ba 0x1bdc20d8419082e 0x1fd41b580d5083e)))) (q (q (q (w 0x2f43e18369083a 0x11427d875e808b 0x2e443c4045817a 0x1c644968a3308ce) (w 0x2163c486f70536 0x2f408280450232 0x1ed2022c0d501fa 0x107c123810594d2)) (q (w 0x47438c86f70f86 0x11431b80fd0226 0x7ca0adc0d5017a 0x248c4af837b0532) (w 0x16640258049080a 0x10642f085fd0ba6 0x203c0828471019e 0x2a442d084f70e32))) (q (q (w 0x1cfc3da881d1502 0x22c07e87db0f46 0x8bc1e787c30f12 0x11431b80a5013a) (w 0x41605e815b01aa 0x56c08281150109 0x3f405e80450c6e 0x57438c404581aa)) (q (w 0x11605e8045010b 0x2f61cf82e11399 0x3560ba81770a2d 0x236a05ec0bd079d) (w 0x179c461410584c2 0x1c74405415b8b4a 0x91e053834c83e7 0x3da111c2230ec1))))) (q (q (q (q (w 0x94c51940f7862a 0x9a6134872c84eb 0x28e05180a50a4d 0x21c21a6c37f1529) (w 0x11721b4c865053a 0x21e413e436b81be 0xdfe2f685df058a 0xa521d2c5191175)) (q (w 0x14fc46f43f1838e 0x8141ca8526883f 0x118e041816c840b 0x1c5223ec3270819) (w 0x3ca23bc92f08ee 0x90c2b643b38766 0xc9c08f84128957 0x13c61c988c68997))) (q (q (w 0x294a23ec47d1301 0x3bc4c940c5818a 0x14e624f88948a2f 0x59c07785c108bd) (w 0xf3617f83cc8b4f 0xbf63fb82cf05f9 0x15a40db88dd0a45 0x171618883ca8b6b)) (q (w 0xb54169801510cd 0x3e411380b685ab 0xcfc195422781e6 0x224420087c08657) (w 0x11dc53e433f88ee 0xb401483d08ba7 0x177e0aa8690805b 0x17b623b810f0801)))) (q (q (q (w 0x1f2a306c54f11fa 0x564365464d82ba 0x1b0e04785728cbb 0x19b605c866d067d) (w 0x1c52363c15d0e15 0x56435a46cb8c9a 0x11dc53b89f48da7 0x285406088068dbf)) (q (w 0xb8422b471788ee 0x21f44bc471d85be 0x11dc4a589011466 0x1cae36387b88e3f) (w 0xd7c1b182190b6d 0x172c2f7887d0752 0x162c4a584650ce6 0x94c4f5472d88ee))) (q (q (w 0x1d8614e86de8ebf 0x1d823c6c8a30cf9 0x1d8620b8715021e 0x18ec49e47a38f82) (w 0x1ebe2f687148c77 0x105c14e8a0b0dbd 0x113c182862a8f63 0x18ae3e987990e6e)) (q (w 0xbbc32482cd1261 0x20043ff867b0b36 0x129420b862b0992 0x15ec29a853309f2) (w 0x21f428584170afa 0x11dc43488d51296 0x14ce3d887a3053a 0xa7436f810f0e31)))))) (q (q (q (q (q (w 0x1952299c4170a66 0x1c3438286fb08d2 0x1b7c2be857b021e 0x207442e894b10fa) (w 0x1c62234c29d08ee 0x1f3423b894b06d2 0xda620b853308d2 0x1efc30282ef12d1)) (q (w 0xd9429a84f91242 0x184c33d857b05ae 0x105c4a5881d10fa 0xa7439787bb0f22) (w 0x1e8c1b487c308ee 0xda627c876085af 0x117c46f829d0be1 0xc3a234c4af082e))) (q (q (w 0x1594129831712e2 0x17bc2bd85290ad2 0x11dc4a5887d0b16 0x12bc234844f053a) (w 0x11dc4a5887d082e 0x119429488de88d3 0x17b43868711053a 0x176c38e841706e6)) (q (w 0x252c44884690e3a 0xda623b82d706d2 0x195a234c4fd0001 0x1e40314533813e) (w 0x1e613689d680c7 0x8a2f6c4af11bd 0x1482011c3430696 0x11a22f8c565097a)))) (q (q (q (w 0x17c41e5446988ee 0x181629488c08be3 0xa7420b845f0bda 0xb5e23b82d708d2) (w 0x1a92315c1690d49 0x112c315848f06da 0xb5e1b487bd05ae 0x1b1c225c4770b95)) (q (w 0xb5c3dc8367082e 0x13e43f742d786d2 0xdcc422436985ae 0x105c22f86f90bb6) (w 0x11dc16b83690f8a 0x18ae1b7848e8b97 0x172c22786b302d2 0x1c6a2e5c2d70fc2))) (q (q (w 0x176c1b38373106a 0x105c2e5871d0f9e 0x11dc1b482d70f8a 0xda60aa86d285af) (w 0x224423b86ff0de9 0x1a942e5c4771296 0x1b4e18883cb06e6 0x1c541e780b91555)) (q (w 0x20742d085cb06e6 0x1bf437545cb88ee 0x17bc2e587c30d92 0x54a36fc4770b16) (w 0x54e36f81510c56 0x28ea315c5cb0d49 0x1b4c247436f86de 0x54c1b7862b02a2))))) (q (q (q (q (w 0x11440c9886b082e 0x212a0a9c2d704ee 0x24e4368419385fe 0x207442e87cb0fda) (w 0x17743dc462b88ee 0x172c0ab87ca8da7 0x1bb40aa870c8b97 0x172c369415782ae)) (q (w 0x11dc0a9841702ae 0x219c04f85268b97 0xdcc1e780dd079e 0x21744ae87ca8da7) (w 0x105c36fc477103a 0xdcc31787ae8dfb 0x114c22a84170f1a 0x1b4c0b1462f88ee))) (q (q (w 0x252c44887cb0f5e 0x18bc12d847704ee 0x54c16b84170dfa 0x1b1c2ee45cb8b96) (w 0x105c0a985cb0f72 0x35c079415388ee 0x24fc0a945cb8156 0xb7c203415388ee)) (q (w 0x18be07088b0880f 0x169c29182410b69 0xc5c481825b091e 0x12bc2e0886b099e) (w 0x6122d3c53d0aca 0xbe427e802300c6 0x8e1a5816f04e6 0x11aa031c60d0e29)))) (q (q (q (w 0xd9c031870b140e 0x222425e83d10172 0x2164011826d09e6 0x116445f8225056e) (w 0x17c41b98395075e 0x17043e5832b036e 0x49420b853d0aca 0x9dc16b81530b4e)) (q (w 0x169c203853d0bda 0x169c0ab82d702a6 0x195a011c2d702a6 0x96c4da8523072a) (w 0x8c46c84cf1206 0x159425785c104ee 0x24bc16b81530a7a 0x18e23b85dc8047))) (q (q (w 0x2702092c9310e25 0x8a0a9c20909e6 0x85c3cb4023859e 0x13f403e427388ee) (w 0x1b6216bc45f08b6 0x57e1b486b702be 0x100417cc1030de9 0x11dc38a894b1122)) (q (w 0xb5c12d863f06e6 0xa943f7432b882e 0x252c336892c86d3 0x11662e982f908ee) (w 0x13ce37a81550e29 0xda452f88470dc1 0x2884279847708b2 0x149405c81e30f0e))))))) (q (q (q (q (q (q (w 0xcac1d783b5079e 0x1c0a195c023082e 0x13ec03e436982aa 0x117c22d832b08b3) (w 0x13ce0aa86f88657 0x117c22c832b0f81 0x11dc4a5432b88b6 0x135c255895a8bbb)) (q (w 0xa3415d818903c2 0xc0c02b805d07a2 0x1e1c3a08a830246 0x17b428e854100fa) (w 0x8c16b85db072a 0x116422d832b08be 0x1ea03ec45f08b6 0x264a16bc1ff0382))) (q (q (w 0x2044345432b9446 0xa4416b828e88b3 0x116e38f872c85af 0x6ae0d580e111c9) (w 0x158c02e811302f5 0x57438144ab9082 0x224441345418f02 0x5fa2f8c94b051e)) (q (w 0x5ec146460d8226 0x204422c88510226 0x183608b860c88b3 0x80c4fd81a50491) (w 0x1d541518920834b 0x21f418284010cf6 0x1f543f6844f1122 0x252c3f7879d0e76)))) (q (q (q (w 0x116400c87150fae 0x18fc1b98787082e 0x1f4234825b103e 0x1fb2200c4770046) (w 0x15f42bd873b0caa 0x1e74227887d060a 0xa5c3eb894b0fde 0x232ac477082e)) (q (w 0x11dc03e86550802 0x59403b896c8803 0x58c31546558d5e 0x116a315c6550f96) (w 0x1fbc3ce87cb02ba 0x18ac22c82970e2a 0x1f43c3850b082e 0x115c1a583430046))) (q (q (w 0x11a412d881f0802 0xd0e3e084770002 0xdcc2da851d0be1 0x116417f88871096) (w 0x159217fc47704b6 0x4cc24783170c0a 0x113c20b82ff052e 0x43f78477095e)) (q (w 0x11a41a180230f0e 0x5ea17fc47700fa 0x4c4474834b838e 0x18bc10284ab09fe) (w 0x12bc22782ff04b6 0x11a401183430f0e 0xd9c2fd407d80fa 0x1fbc3e587150c9a))))) (q (q (q (q (w 0x1f627d87c100fa 0x2252098c3af0bb5 0x204c115407d80fa 0xf6438b85b10542) (w 0x81623b815504b2 0x8c17fc92f0f0d 0xf6601187868687 0x814368836f0d5d)) (q (w 0x1c543f181030992 0x142c39d87d50dea 0x29c40fa44018fda 0x208c42385ef00e6) (w 0x11dc07f81550b16 0x1eec36480c1040a 0x1f0c26482590e5e 0x3fc1b786a481ff))) (q (q (w 0x1004375870b0f7e 0x1e742b780230a16 0x1f423487d710d6 0x55c36f40238eea) (w 0x11dc49f8023082e 0x1f8c31e86d08047 0x1fb43e5836708ee 0x116400040ff9172)) (q (w 0x236422880ff0326 0x8c1a182b110fe 0x1dd423b846900fa 0x1f3207fc477127e) (w 0x4b43b64085810a 0x114436580fe825b 0x11dc49f807d0046 0x58c32e870c8047)))) (q (q (q (w 0x58e23b882881ff 0x101c29e84fd0bd9 0x403e80230b4e 0x12a4551420588ee) (w 0x11dc49f82048803 0x5f408b8136840b 0x240c0c980ed01de 0x76444485b5040e)) (q (w 0x133c2e0834904b6 0x3b629e82b10aca 0x3b410e849f0001 0x11dc158887f11b2) (w 0x115422984510c3e 0x1f41a18023040a 0x158c02e88408003 0x26440f582690047))) (q (q (w 0x11a412d84ff124a 0x41ec82030776 0x3b649780010bea 0x12a20ecc2af0469) (w 0x8c15582af034a 0xe5449481ab02fe 0x17020d2c53d1442 0x69412d81d913f6)) (q (w 0x407683431252 0x1a4a000c2cf00fa 0x4c44d3407d8bbe 0x5ea076c0010bb6) (w 0x37e128899101be 0x5320a4c4770291 0x11dc1e1414d88ee 0x69623b848482f7)))))) (q (q (q (q (q (w 0x52a0d5c4770901 0x11dc0a7414b88ee 0x76623b8402829f 0x120a102c47707fd) (w 0x11dc23f421d88ee 0x9a623b83c6846b 0xf121a1c4770791 0x11dc20243c388ee)) (q (w 0xd5e23b8356878b 0xd521acc47706b1 0x11dc1ad435588ee 0xf1e23b882286b7) (w 0x23fa1e4c4771201 0x11dc48e43d988ee 0x100e23b884687ff 0x20ba202c4770b49))) (q (q (w 0x11dc33a440788ee 0x115623b858a88a7 0x207222bc47710d1 0x11dc48a445988ee) (w 0x11fe23b896888b7 0x255a240c47710e9 0x11dc4af448388ee 0x24623b8090890b)) (q (w 0x253a255c4771259 0x11dc33f458b88ee 0x169e23b882c8b4b 0x15d22d8c4771195) (w 0x11dc419457588ee 0x17c623b89548b6b 0x119a2fdc47712a5 0x11dc4fa446788ee)))) (q (q (q (w 0x187e23b8a748c0b 0x248a315c4771501 0x11dc545463d88ee 0x195623b88a48c9b) (w 0x1a2232bc4770d2d 0x11dc555465d88ee 0x19d623b899e8cdb 0x2532307c4770c1d)) (q (w 0x11dc022467f88ee 0x1a2623b893a808b 0x25222b8c4770ae1 0x11dc0ad468b88ee) (w 0x3b646b80ec82b7 0x1c0223bc62504d1 0xd0a062c769018a 0x49c467469785ea))) (q (q (w 0x11b623687b28d8f 0x2832369ca63090d 0x17f236fc1490a9e 0xd621f4c3e907de) (w 0x7e44f946fd85d6 0xd7c20d821c83f3 0x1c2e2a483488dff 0x1c460e3811f1499)) (q (w 0x27b238bc1010295 0x223c10e471d8236 0x1cb641f84548e3f 0x1a6614e84050d31) (w 0x101433c82c10cf5 0x1e3643e85dc8ec3 0x692248c16b0921 0x102c271479186ce))))) (q (q (q (q (w 0x138e10089ee8817 0x1e5e08e80a1131d 0x5e2132c11d04ca 0x93c12581a70402) (w 0x215c0c4895a8f33 0x1ebe1bd81628f47 0xf123d8c35d06a9 0x8942c247b586f6)) (q (w 0x52a2a4c5490ad2 0x281230ac615107e 0x18b2137c27104de 0xb3c3c747bd8876) (w 0xe664d383988fa7 0xd0a30ac61506ad 0x1b7c3bf47dd86f6 0x105c10e466d8cda))) (q (q (w 0x1f862cf845a8dbf 0xf0a178c2f10969 0x100a25ac3e50186 0x56447c47e583da) (w 0xd0c31284588ff7 0x1ecc3d787ea8ffb 0x201e46285dc8fff 0x1e3c3d0880986f6)) (q (w 0x53c1a983428f1f 0x232422a4353878a 0xe406c80f08f43 0x3c612987a08073) (w 0x12aa402c8050291 0x29c105480b81fa 0x296c1b7886a901f 0x165610985949023)))) (q (q (q (w 0x1c2a40ec41714b5 0x314201470b831e 0x209e29485609047 0xe6a414c61308b1) (w 0xe6e1d78409014a 0x122a2bec78d0af9 0x88413f478d91ae 0x11642d084ab0296)) (q (w 0x17f2110c5dd10ca 0x17f2416c3d507b6 0x112a417c36506c2 0x11dc22c48338862) (w 0x15f241ac2f508ef 0x14ac2f8457d853a 0x103409084108be3 0x3b607684868243))) (q (q (w 0x78236ec1550db9 0x364122886300ae 0x25f402b8294908b 0x20141624847838e) (w 0x1fbc21386f4900b 0x215e0aa86f49097 0x1212433c2590f11 0xeb429b486983da)) (q (w 0x19e414e857d0af2 0xa642c94537880a 0x21c60a38a4304fa 0x12ac2018a2f12c5) (w 0x11542d181e510e2 0x1bf637e83d090e3 0x27a214fc09d053d 0x5944d14875888e)))))))) (q (q (q (q (q (q (q (w 0x21fe06c891a90f3 0x1b4a447c113026d 0x134c0f982291362 0xa412082030ada) (w 0x1d402b8011031a 0x2e41e387148053 0x13ec03a884f00de 0x135c170849c831b)) (q (w 0x127627e82410ada 0x63424e84fd0051 0x63627d86408053 0x15a20d6c201035a) (w 0x271c1e1449d93be 0xf0e22b88730792 0x3fc1ce880b0e29 0x36405c82010406))) (q (q (w 0x6b444a84fb01c2 0xa0c2c38a928c83 0x131c28484e503c2 0x24f43448417137a) (w 0x167c42e87cb06ce 0x225427d845b08b2 0x9042f1824501fe 0x19040d680e101b2)) (q (w 0x202e1bd87c08c83 0x1f043eec2f50fb9 0x13f44c788918fc6 0x1b443fd889501fa) (w 0x20fc43987eb0f66 0x36405c845508ae 0x80c0d680e1093a 0x127638a81f70482)))) (q (q (q (w 0x32c44cc2af124d 0x1344267800910d6 0x2262268c00b14ae 0x13642c34899889a) (w 0xa0c0f0444d889a 0x48c148444d889a 0x1b4c00484510382 0x1ef433284d3090e)) (q (w 0x11342b6802105d2 0x80c24e84d109fe 0x2c12281f70402 0x22a401880e10bc6) (w 0x24bc0d682410c82 0x6b608b89ec8063 0xbe625582f90f81 0x23b2226c80b0a29))) (q (q (w 0x104c32d84430afe 0x440f9805b0052 0x1c44018811f000a 0x127612088a90062) (w 0x26d2268c3b1073d 0x15a42b684d109fa 0x441208203093a 0x804018800501ca)) (q (w 0x21140f940e5912a 0x3940088005093b 0x15fe44a8031038e 0x71c122802903c1) (w 0x1bc1e340298062 0x55c27d871503c2 0x91405c857f0562 0x22540148031038e))))) (q (q (q (q (w 0x54417c87148aff 0x122c26984fb1076 0xa1415889110cb6 0x22a401880110172) (w 0x15a428f88950052 0x15b4101820101ba 0x127412080e50afe 0x140728895038e)) (q (w 0x102a014c0310022 0x70c0ed40318396 0x72e4d4870c81cb 0x10a0edc3670d4d) (w 0x115a021c00500ce 0x1cb423840679026 0x102e2578a4085f3 0x164a24ec41d0c3d))) (q (q (w 0x16450244d38432 0x9b42b6451f8362 0x178e07e81388aff 0x1906255890d08cd) (w 0x93a0d9c4c10365 0xac55244c18052 0x138c0e8829e8057 0x147c2548880853f)) (q (w 0x6c410188e903a2 0x73c47d41b1844a 0x3427180a1053e 0x9440d88562839f) (w 0x23820d8c2030496 0x6c4051849f0986 0x80c00381cf04a2 0x74601b8082839f)))) (q (q (q (w 0x13d414fc18f12dd 0x152c34344c392f6 0x196e20b893c89c7 0x922369c3dd0355) (w 0x68c13584c18982 0x1c462f281568347 0x2462396c6390f21 0x14f429047918562)) (q (w 0x1a0e17286829017 0x10a3cbc00d0f2d 0xb3c2ed40438312 0xc0625783008bb7) (w 0x107a41dc2cf1369 0xb84098441f85c2 0x11160b984448263 0x12b2132c00d04c9))) (q (q (w 0xb2c1a644ad8986 0x8a625782288597 0x112018c9750061 0xb9c20f434d8aa6) (w 0x4c616e813085cf 0x27821f8c11f07e1 0x1c0220fc7c90b66 0x34434b44c384b2)) (q (w 0x11c00e81f48d2f 0x190c11d86710542 0x20fc1dc82c50ace 0xc743d842a18bde) (w 0xd644e787a88f63 0xdec2c7446d88da 0x220650389dc908b 0x13fa0d9c3130365)))))) (q (q (q (q (q (w 0x20cc1ef48a383c2 0x11321efc5a7153e 0x14cc292444d8cbe 0xae615c813a914b) (w 0x229e36082610f11 0x22a61ca82070a4d 0x1b82457c19f1129 0x8440fa48b18206)) (q (w 0x107e20f87cc9173 0x1d8a45fc4c30e31 0x278438c486790ce 0x1a243e648c18e26) (w 0x29240eb89509187 0x231612c830e83af 0x72c03148c78f86 0x232606b80a88397))) (q (q (w 0x225c37182a50f15 0x232e17a817a912f 0xa0414e81ed0fe5 0x344389427f84fe) (w 0x18bc0c242818ee6 0x1fce19488aa8c5f 0x218c04e817f0a4d 0x221c19483cf0822)) (q (w 0x1692431c8390722 0xb261aa83350592 0x6ac0d28363144d 0x9ec0268444834b) (w 0x98438c41ab84fa 0xc2c09548ab8d6e 0x221c4f883ce8257 0xf744f38a308617)))) (q (q (q (w 0x236e158815e91b3 0x20d246ec33b0865 0x1c2638480c507ca 0x1ada447c0ab111d) (w 0x24bc38a47098e12 0x2386136856891bf 0x23b646f81550de1 0x114437886e710d5)) (q (w 0x2aa247ec8df02aa 0x14f40db48ff940e 0x19061298640836f 0x1b9a248c36d0921) (w 0x16a4255490182aa 0x241624a85749207 0x1daa236c82908d9 0x6dc2004829950e))) (q (q (w 0x175e27285d6921f 0x1a1a0e4c1c91129 0x244616f82e10936 0x20263d988090fd5) (w 0x1ea43e181050d91 0x1bdc2da86f2820b 0x1c6449b81248f53 0x131403788a2824b)) (q (w 0xc4418b814b047e 0x122c24381510cca 0x125c3e0878f0196 0x1c5422c85a103c6) (w 0x22640c884d1079e 0xc6c30183830a52 0xa34014829101fa 0x125e157858703a6))))) (q (q (q (q (w 0x47c3de862f0195 0x6442a3849710de 0xc6c30183831132 0xabc2c381d30522) (w 0x180c44c8906892f 0x161c0e9828d0a96 0x125c24d82dd055e 0x412262c18f0706)) (q (w 0x204c4d888111012 0x78c294819108ae 0x161c30181d3051a 0x121c24d82dd055e) (w 0x13140c78383092e 0xc0c27e8626820b 0x244408288870796 0x22640c784970a96))) (q (q (w 0x74c14686030706 0xcb2082c2af0b0e 0x226427681c50062 0xc6082843b055e) (w 0x48c157805101c9 0x13fc50181c10522 0x41421d8451055e 0xc6c09140518062)) (q (w 0x1ffc3e040e58522 0x13fc0f08245079e 0x15c07e828d082e 0xc6c1cf80e50522) (w 0xc402881d30892 0xabc08284510876 0x1ebc39488068063 0x14a420b82af06f6)))) (q (q (q (w 0xc427e874f020a 0x3f43d7874e80a3 0xabc02888590522 0x41401884fd082e) (w 0x1d4401884fd0eba 0x41401884fd0876 0x1d344c3886a80a3 0x64401884fd00a2)) (q (w 0x48a018c1050876 0x74c2c384510876 0x21040118563039e 0x1ada011c2af0062) (w 0x10aa018c71907ca 0x14610e866f07b6 0x100202bc2610d69 0x17040db84af044a))) (q (q (w 0xe241e740e59492 0x292449482b6820b 0x169a091c54503ae 0x184c1ad419187ba) (w 0x7164288338836f 0x3920e9c36f11ad 0x1d8435940e583ae 0x1aa434f86950d62)) (q (w 0x113c2288417060a 0x1f442786ab0d42 0xdec08783c483af 0x1c543fd86d0844b) (w 0x14443d642458f66 0x129c25087bb0fb2 0x1ac442286b2856f 0x22cc46042dd8d4a))))))) (q (q (q (q (q (q (w 0xce622685dc865b 0x100636a81590e31 0x6c2224c0071385 0x23ec51e80a50142) (w 0x23b447140a18406 0x55c03e8151091e 0x163a0d8c15f01ba 0x55430d444d83c6)) (q (w 0x126e1b7878c892f 0x15f2257c92f0de9 0x1192262c44b0a0a 0x11963d083c90aae) (w 0x3d2268c3dd0cad 0x29404d874100b2 0x2a4056874080b3 0x15642bb405980b2))) (q (q (w 0x14042f840a984be 0x2b62028639046a 0x8d62bc82150b35 0x8d41d58211149d) (w 0x156c2668a27144a 0x1b9436d86ef0b6a 0x19e433584290a56 0x8d622b8661080a)) (q (w 0x19e411a83ed0151 0x1b6c37784050cb2 0x8d6214852b0dca 0x25a276c3d90ded) (w 0x278422b8661092a 0x191c30b84050cd6 0xf741f68a250ba2 0x10a4216823509da)))) (q (q (q (w 0x15bc37286ef119a 0x8d637686f70a56 0x27841d58213149d 0x1784054852b0aba) (w 0x196433c866109ce 0x101422b85fb0be2 0x14ac37286db0dde 0xfb4202866b0427)) (q (w 0x8d437686f707ce 0x1014056865289db 0x14ac376823509da 0x25cc33e40ad8dee) (w 0xde41bb86eb0dd2 0x192424a857506e6 0x8541d5859b0742 0x1b9c37885fb0be2))) (q (q (w 0x1bd437286db0dde 0x16d42af855b0a56 0x2b43d480670a56 0x19a2033c6f70a56) (w 0x126c3484215899a 0x8d637386f1132a 0x1ad411a816b0d21 0x85410983a107d6)) (q (w 0x19c20285fb0cd6 0x2b437b852b0ade 0x105c52d869080cf 0x1202109c0ad00ce) (w 0x166c30085fd066a 0x1b9436d86ef0ea6 0xfac22c86130bce 0x101433589e107e6))))) (q (q (q (q (w 0xd7424581510a56 0x105c35a83e5090e 0x84c02b83d900ce 0x19c202bc0ad0dee) (w 0x7ac292406784b2 0xe242ed40ad8c62 0x17142ed41eb85c2 0x18e444683548427)) (q (w 0x8d6452856a842b 0x2412090c3910241 0x165c2e786470a62 0x2a843e443778642) (w 0x166c333853686f3 0xeae15888408743 0x12321ecc169146d 0x17f21f5c451146a))) (q (q (w 0xf242d3841906c6 0x116442e86ff07d2 0x105c38f835687e7 0x120620a8411063a) (w 0xc7431c86df0819 0x3f40a586150b5a 0x16ac09544818902 0x116433f88330f42)) (q (w 0xf74344412b8862 0x123627d875c8863 0x30425582790471 0x1e82276c4550772) (w 0x12343f544ff84ae 0x14061b38832891b 0x92a288c5730355 0x8c14f453184da)))) (q (q (q (w 0x3241a9429f8382 0xf041ac435386fa 0xd3229bc68906ce 0x13f627e824f034e) (w 0x6a60d381a90699 0x12ac3d082790805 0x152e50988d68a8f 0x15722abc4510915)) (q (w 0x1d7c18745598586 0x24bc368455f853a 0x152e2a580008ad7 0x15d620c841b0ba1) (w 0x1f0a2bbc86d0919 0xd0c1bd86c907ca 0x3042b5426984d2 0x15f621d841087cb))) (q (q (w 0x21ba293c5270919 0x79413d45ab8876 0xb4c16d85da83cb 0x17c6325848c8b8b) (w 0x180624d800114b5 0x119c0b186790a1d 0x1f4c300450f880a 0x12be0aa84ae8c03)) (q (w 0x17b4170845f0921 0x19e42bd89f70a52 0x1c6c152881d080a 0x1b6438388110936) (w 0x55c03e815f11da 0xeec300445f82a2 0x117e257845e8923 0xf8424dc2c30c1d)))))) (q (q (q (q (q (w 0x19e433d857b899a 0x1c6c40e82a5080a 0x1c1437d87191022 0x12bc36c87070e1e) (w 0x23b40a884911472 0x117c0ab815f00fa 0x1246266849a88bf 0x1a3a24dc6410f41)) (q (w 0x9f2257c69302b2 0xd4a266c10f053a 0x24c43c243538212 0xbde17b83568c03) (w 0x6aa254c2a90951 0x24d2301c1ed04aa 0xe44246460f80ea 0x836285820c8723))) (q (q (w 0x12320fdc1fb0919 0x148c24641ff83fe 0x1486290848c8a47 0x1232292c5250919) (w 0x214424644998932 0x82e285820a8c2b 0x12321cfc50b073d 0x150c246453d8a7a)) (q (w 0xe261c4848c8a87 0x12321c6c38d0919 0xe542464397872e 0x147628e848c872b) (w 0x1232101c2030919 0x81c246453f8a7e 0x186e469848c840f 0x1232313c8fb0919)))) (q (q (q (w 0x18fc246462f91e2 0x18fe472848c8c63 0x2092325c6830919 0x142c48546538a16) (w 0x19f64a2848c8cd3 0x123233fc81f0919 0x1fdc246468390a6 0x18b6285862c8d2b)) (q (w 0xb8a34fc50b1055 0x142c4c142e38a16 0x17d62fa848c8d43 0x1232354c89f0919) (w 0x142c4b546ab9136 0x1b56494848c8d6f 0x1232114c50b0451 0x142c45b41b98372))) (q (q (w 0x226044848c8db7 0x1232180c50b0601 0x222424646df9042 0x1ba64bf848c8dcb) (w 0x123228cc5190919 0x279c24646eb9286 0x1bc64f2848c8ddf 0x1232382c8bb0919)) (q (w 0x2034246471f9082 0x1d3650f848c8e53 0x123226ec50b09b9 0xc6424646058c0a) (w 0x1d3e509848c8633 0x123222ec45d0919 0x292424644ef89de 0x17062e0848c8ea3))))) (q (q (q (q (w 0x12322a2c5450919 0x142c2ea475d947a 0x1d7e515848c8bab 0x188a327c50b0c9d) (w 0x142c0c546238a16 0xb9e173848c8317 0x2f21c0c3810919 0xe9424640bd8a16)) (q (w 0x1b36366848c874b 0x12321b5c36b0919 0x424640a38146 0x1d8641c848c8003) (w 0x250216bc2d70919 0xbf4246478d8a16 0xb5616a848c85fb 0xe723c7c8e90919))) (q (q (w 0x142c3de439d8a16 0xe6628583988f53 0x12323d6c80b0919 0x142c17647bd9126) (w 0x158e2b1848c85db 0x2582256c50b0959 0x73c24647d98a16 0xae015848c839f)) (q (w 0x12322ffc5ff0919 0x218c24647eb921e 0x9fe285827e8fef 0x12323fdc8d90919) (w 0x22a424647f38fe6 0x486090848c8fff 0x12321d5c3ab0919 0x142c15b40ad815a)))) (q (q (q (w 0x11262858448856f 0x123211ac2350919 0x71424640e581ca 0x416082848c838b) (w 0x1232404c50b101d 0x7ac24641238246 0x286050848c83d7 0x123214fc50b053d)) (q (w 0x117c246450b8a96 0x74e0e98a5a88bf 0x1f3a246c681073d 0xd2c148454b9536) (w 0xe444c746818dbe 0x202e34487808dbf 0x14ac45e88dd0af1 0x1afc0ac8700901b))) (q (q (w 0x1b840aa87008d7f 0x203c468812c901f 0x1222096c7710ece 0xfc22780b306da) (w 0x1afc096869a901f 0x14861b98520825b 0x1afe3b8876707b1 0x1de440ec29d0f41)) (q (w 0x1a6a40fc763025a 0x107422546bf8d7e 0x440b087949043 0x114407f47958016) (w 0xdbc47e482582be 0x20960ab807d104a 0x1172388c57d0e21 0x1aa63548577013e))))))))) (q (q (q (q (q (q (q (q (w 0x4b41b382150439 0x15b428b848e842b 0x8543b6843b0c62 0xc743a7869505d6) (w 0x186c47a82e9082e 0x1d9c18c862f0822 0x1aa42bb82070722 0x1c8c328877104b6)) (q (w 0x117447a86ef05fa 0x1aa42bb82070722 0x1bbc04442158ee2 0xc663548089823e) (w 0x85618c867f0429 0x1aa410a80890821 0x127c3a340898722 0x74c34d40898112))) (q (q (w 0x169210ac7710ece 0x116422586130b16 0x1dbc2d383d507b6 0x28c41fb812d0eca) (w 0x1db218cc3670112 0x2240628319042a 0xbd427c8772842b 0x85610a80891462)) (q (w 0x1db2178c30d05e1 0x173a186c12d0d12 0xc741aa431987b6 0x225427d87d68a2f) (w 0x18be000848a8b4b 0x114224c0e10891 0x16fe2df844a8e47 0x49e093843d10dd)))) (q (q (q (w 0x16ae2d285ab1021 0x1cd23a3c169137d 0x17c09c416182c2 0x1edc3fa405f80aa) (w 0x7560ea80828ecb 0x17e0a8805f02ad 0x822124c2530491 0x54c29242098446)) (q (w 0xedc07580b10a36 0x20a9c13d026e 0x169417443b7873e 0x110e2d2844285d3) (w 0x4a3b8c5a5123d 0x169400740138b4a 0x262d28008801f 0x108a065c5a50195))) (q (q (w 0x169403d44238b4a 0xdb62d2836c80f7 0x27b23dbc5a513b5 0x169401747d78b4a) (w 0x20ae2d288d0805f 0x281241cc5a514d5 0x169416c48418b4a 0xb5e2d282d685b3)) (q (w 0x235a17ec5a505f9 0x169422748458b4a 0x9be2d2826e889f 0x204238ec5a50e39) (w 0x169407648118b4a 0x6b62d281ac81db 0x147a0cac5a50329 0x16943f5451f8b4a))))) (q (q (q (q (w 0x21462d28a368fd7 0xfaa1ecc5a507b1 0x16940e943eb8b4a 0x142e2d2850a83a7) (w 0xe122d2c5a5101d 0x1ff41d180950c3a 0x11c03982f5106a 0xd6204ac3c70956)) (q (w 0x105c07242f785ee 0x99c01784c086b3 0x13ec3ce402f831e 0x10fc06543858e96) (w 0xe8e24f85188197 0x104221fc29b136d 0x2102192c3250ee2 0x2602017c02f0346))) (q (q (w 0x4340a5449f88c2 0x2ec05f451980e2 0x12a416b40bb870a 0x12a61b68486817f) (w 0x22520d1c1a30011 0x68e38281a30746 0x56412480b91009 0xeec35d81791366)) (q (w 0x149c3ae807905a6 0x3f4306854d0d9a 0x80c08b811b0226 0xa5c15482ad0346) (w 0x12220bcc71f0756 0x4c420841a3887a 0x88c1054131870e 0x57c1ec84ae8447)))) (q (q (q (w 0x2ba1d5c0ff0747 0x11c45c40af8716 0x190c2b3823d0476 0xe2e1c2883f0772) (w 0x187638381590d89 0x16fa35dc0150f29 0x1c6a160c3850582 0x137c32945bf82ba)) (q (w 0x1d2e15782908e0b 0xf14023858b0be5 0xf5c2e7846f040a 0x8161c2837b07c2) (w 0x1cda198c33105d1 0x11be0b881770976 0x15d225dc1010935 0x16841b185191486))) (q (q (w 0xe1422c85a70792 0x243db899a8be7 0x172c0da80f48013 0x169a0dac0ab02ce) (w 0xf3a1a8c47706a2 0x162c225477181ae 0x20b40ce835f05ea 0xd442cb85990b8e)) (q (w 0x12ac1e3810b00e6 0x6761c284590c26 0xd7422c861305ed 0xe561ca88c885ef) (w 0xa2e3c3850c89 0xe142cb4003870a 0x16661c285988b2f 0x13a223ac38508e9)))))) (q (q (q (q (q (w 0xe1431944e9870a 0x17861c285e08c67 0x17f22e8c3850ba1 0xe142dd45fd870a) (w 0x16361c2858c8b77 0x120a2c8c3850b21 0xe142db4483870a 0x19161c2867a8b6f)) (q (w 0x10ca33dc38510c1 0xe143aa4433870a 0x1d261c287488eab 0x28923cec38513f1) (w 0xe145134805870a 0x214e1c28a42901f 0xb1a42cc385145d 0xe1421542c7870a))) (q (q (w 0x7d61c281f48857 0x1952088c3850221 0xe141f44655870a 0x1a661c2869887d3) (w 0x21c2110c3850441 0xe1443b4861870a 0x20b61c2882c90c7 0xa82417c385105d)) (q (w 0xe140d242a1870a 0x1461c28050834b 0xfca054c3850151 0xe141bb43f3870a) (w 0x4ae1c2812a86ef 0x7922fbc3850bed 0xe142ba41e5870a 0x1d161c287448aeb)))) (q (q (q (w 0x252406c3851019 0x5e43c74095870a 0xe16094888082f3 0x3b21dbc3b712ed) (w 0x40431e40ed8b8a 0x21ae53782c48c7b 0x1c3436c88330e35 0xf6c1ea863290db)) (q (w 0x217c225866f0b16 0x19be202863908b6 0x1f3a2d6c5ad0e59 0xe4420845bf8b7e) (w 0x21c63ff86a88e5b 0x13cc0ae83d90f9d 0x13ce35987a70e36 0x22520d3c1a71129))) (q (q (w 0x162c41641c7838e 0xd442d6814c8f4f 0xbd4426811086a3 0x14a429045ad8fba) (w 0x9f2290c8171196 0x12aa026c27b009a 0x1112119c4670466 0x21a417c827b8092)) (q (w 0x9c407d486984aa 0x9c620b87ae81f7 0x2252240c3670901 0xa94095418d831a) (w 0x49e09388ce8257 0x1b1e43784470d8d 0x6de17a81b708b1 0x2644437c0150319))))) (q (q (q (q (w 0x4242cc40df81be 0x2ec1e384ab00e6 0x1464390876f07e6 0x112a05dc4590b42) (w 0x184c1af8357066a 0x1294499433588b2 0x16342ba44a38946 0xd541ab801f0612)) (q (w 0x7e28c810907f6 0x153c039859101a5 0x1742069c51908e2 0x146442985f307ce) (w 0x15a084c4590b42 0xd5e2a985fb084e 0x225202bc0570df1 0xecc1e743fb80ea))) (q (q (w 0x20144904427844e 0x5fc0be86ea88e3 0x21c1a3807e82ff 0xd1e12d8630810f) (w 0xf4228cc8430f91 0xe8a012c027004a 0xedc1e640278016 0x2cc245843d089e)) (q (w 0x36c079800b000e 0x109c0128151004e 0x1c0a8802701b6 0x21c1744027804a) (w 0x3cc059802d0326 0x55c07f802501b6 0x9c0a8884f0016 0x9e1618656804b)))) (q (q (q (w 0xb61c98115081d 0x94016873d02c1 0x14c307402d82ae 0x940b08151112a) (w 0x213c07f803f02ae 0x46401687950846 0x21e0ab802502c2 0x35c05588790845)) (q (w 0x3fc0168087002a 0x13ca016c84f02ae 0x55c1c981150e22 0xba401f807e810f) (w 0x16c19380b30587 0x584223806500be 0x940a880870b7e 0xb44427815701fe))) (q (q (w 0x2a24161405f805a 0x544032805b064e 0xb44427815701fe 0x108c01f85ca810f) (w 0x4ec10f82b88587 0x2ac1c988c90586 0x940a8808702c2 0xb44427815701fe)) (q (w 0x4540b040878ade 0xb402f80870232 0x122a016c02502ae 0x17e016843d02a2) (w 0x57c03e801103a5 0x21c24b854c810f 0x17e016802500be 0x21e1c9877102bd))))))) (q (q (q (q (q (q (w 0xe4c043843d0961 0x113a016c02d00be 0x17e24580010d42 0x1b8a043ca1b0c99) (w 0x1b9c408411586d2 0x4b404388970536 0x117c0af81b1022a 0x5444284087805a)) (q (w 0x102043c087059e 0x54406b85cb036a 0x239c1b84041804a 0x1f9208ac85502a2) (w 0x18bc09dc64d057e 0x1a7408781150172 0x21c01686a502a2 0x1aba08ac0870d26))) (q (q (w 0x21541e8830309f2 0x12bc08a812d01ba 0x1b2a043c025010e 0xacc007411589f2) (w 0x21c08a41b1856a 0x6d618880250606 0xf2a159c0a5073d 0x178c09d42b58712)) (q (w 0xf441e580b9075e 0x225209dc2b502a2 0x4540d742b583c2 0x3ac09c805d03c2) (w 0x54403a807f007a 0x213c0ab806501fe 0x58407f8947112a 0xf2c1db83d1004a)))) (q (q (q (w 0xb601681b5010e 0x19401680b30275 0x213c0ab802502c2 0x6d44a3812d0a82) (w 0xf42016c08701fe 0x3fc0da802d01ae 0x18741d1402d810e 0xb44b8405d81fe)) (q (w 0x1d649786ca805b 0x20ec2b6402d805a 0x15b40d986b6810f 0x2ce06e894704da) (w 0xfc3a7805b0101 0x186c3b8842302c2 0x54408d83910e5a 0x213c0ab80ff004a))) (q (q (w 0xe52040c02d0d76 0x58430a81130156 0x55c07f802d004a 0x183c44a40eb8d76) (w 0xb442780eb022e 0xaa409b411582ae 0x71c07540b18162 0xf403f4137805a)) (q (w 0xab4000813c80ff 0x45402d807f001e 0x45c03280b1026e 0xb40a8808101d6) (w 0x1fe427815701fe 0x70c0d6820b0525 0xab44478161022e 0x5440c7818900d2))))) (q (q (q (q (w 0x55c07f802d004a 0x1fa034c07f109e 0x55c08b800d0fb2 0x3742de400d805a) (w 0x213c034800f001a 0x2252006c15101fe 0x2c4006407f908e 0xb407f8157022e)) (q (w 0x3c01e805302a2 0xb40a881170162 0x1a4427815701fe 0x4c01e80f2801b) (w 0x44c06b80ab0162 0x940a8800d02c2 0x213c0ab80ff005a 0x7f4057400d80d2))) (q (q (w 0x21e401e82e90026 0x172c08980d70156 0x34032806b02c2 0x55c42786bb00d2) (w 0xb4012815101fe 0x4e4808706801b 0x3cc02c803f089d 0x294053809b0912)) (q (w 0x35c29d83cf06da 0x1f4c408802d02a2 0xf6424b402d8776 0xeec3e9802d0a9a) (w 0x123a016c00d004a 0xb403e80170082 0x174006802502a2 0x96408807c802f)))) (q (q (q (w 0x340a883ab0aae 0x1592016c0170022 0x55402b85ed097e 0xdb446f83af076a) (w 0x122c285807d06de 0x440a883ab091e 0xb6016800d002e 0x17a01ec6db1129)) (q (w 0x544247802d137e 0x3600b8011001a 0x8641b183a90b6d 0x19cc153850f08ca) (w 0x18ac14e841d1042 0x10142f385dd10fa 0x12ac4c28162802f 0xc30382fa805b))) (q (q (w 0x1a2c37f81088007 0x12aa01fc4050c72 0x184c20d801f0212 0x11641f6844b0b42) (w 0x1f5439d868906ce 0x1cc3a44041907a 0x14ac163850880a7 0xfb420286590aaa)) (q (w 0x125202cc47b07ce 0x60404b88eb0966 0x1784324842b0836 0x176490859b0c12) (w 0x79c11c89850a29 0x1642ae85f700ba 0x101433587d50e76 0x11541dc85dd0cbe)))))) (q (q (q (q (q (w 0xf743d983e707da 0x176283855c80b3 0x112c02e852f0581 0x1cec1f387a100b2) (w 0x166202866b0faa 0x120a02ec1ed0479 0xdfa02fc0c90782 0x70444a40698172)) (q (w 0x20616b889480d7 0x3943de84cf0885 0x1cbc04a87be812f 0x2ae14e84fe8137) (w 0xb5a057c4470dd9 0x12aa058c0bf055a 0x2fe35f876b1162 0x26642cc89c905e1))) (q (q (w 0x3ce1c685fe81d7 0x42641a83510f91 0x174208ac5f709fd 0x10a41b180910c2e) (w 0x169c439885f0b16 0x24622b845b0792 0x4de084893708ed 0x1c40a5804f036d)) (q (w 0x162c1b188cb0596 0x33c41f887310be 0x115c22d83c90b4e 0x4e617a883508aa) (w 0x180a09dc8150f71 0x21ec186413d857a 0x63e2cd882c8303 0x19ea02ec0d100b9)))) (q (q (q (w 0x24f41b382f50b16 0x1c6445f8570835b 0x3443908138835f 0xb2a0d9c0d10ede) (w 0xbd403987fd0b16 0x18e439f87db127a 0xf7422c8613080a 0xf1c255804707b6)) (q (w 0x17c3d3893c836b 0x1f6c1b383c10383 0x101431c81b50e7e 0x6d61ee84590c26) (w 0x70e29481e30671 0x6b209bc1b3026d 0x4f418741b388de 0x177443284050bce))) (q (q (w 0x1de430c878a827b 0x9c424441e78f8a 0xdec0a887fd0282 0x8e635f86e08433) (w 0x1952138c6430ee9 0x19543bb429387ba 0x12aa153c7730ede 0xd9c43642b981a2)) (q (w 0x8560688214857f 0x1cfc160c0950fcd 0xb1e08483dd0587 0x184c167c05f1059) (w 0xbc653c87da85af 0xbee225834f03b1 0x1b72188c8970f41 0x1a6c3708811042e))))) (q (q (q (q (w 0xce6408869c864f 0x17ca1a7c49d0ed9 0x218201fc03f07da 0x33417c836380e2) (w 0xc9e35f832686d3 0x1ac201fc03f0d15 0xdfe3d284011056 0x8761af842d0439)) (q (w 0x9742cd83e90349 0x165c2e6425d843a 0xc9416c41bf837e 0x87441642d99342) (w 0x12ac03986390e92 0xc961e38351080a 0x21820c7c255031d 0xd461e3807100e6))) (q (q (w 0x57a1cac0330765 0x6921d1c07d03a6 0x87427085fd07ce 0x5d42d88742834b) (w 0xa6c11986dc8753 0xeae20285e70202 0xf0a1d7c0cd0299 0x1d321e0c4ab01fa)) (q (w 0xf741e043c98d8e 0xf1c02984aa8797 0x334063859880a7 0x23c11043cd80a6) (w 0xffc3b787210422 0x297c08083ab087e 0x11642d088970f42 0x18f21f4c4550b46)))) (q (q (q (w 0x83c20944018536 0x2252107c0fd0202 0x10c45184427947e 0x10c6224834c8857) (w 0x43c42c87bb0b25 0x113e038814a8887 0x24f427083e709d1 0x119625183670d12)) (q (w 0xc743fe8147036d 0x111c2f2841306e6 0xbd407e81010dda 0x10ac218889488ef) (w 0x1c8c0da8a308857 0x10ac3f388c3112a 0x1642b841b588d2 0x6d43f6877504b2))) (q (q (w 0x16649787cb125e 0x6d63dd813d0ed5 0x1fb2215c9d71461 0x20443484431925e) (w 0x139441785088913 0x14bc296859b0b06 0xa5c15e8a970a52 0x1e0c202866b0cb2)) (q (w 0x1e1421884c90e4a 0xce4453449588d2 0x125424bc77b0f42 0x209c2c2449580b2) (w 0x122637384888963 0x1684200827b0e2d 0x7c40df427b88b2 0x10fc0b980490036)))))))) (q (q (q (q (q (q (q (w 0x168420083ff0e2e 0x12622a85a308b2 0xfaa0dfc8110d59 0x7c63cd86ad02d2) (w 0x14a424385d70b11 0x11440f884c913c2 0x101433586590dea 0x7c615e829b052e)) (q (w 0x114415ec1670915 0xfac024848887d7 0x7c43d082610da2 0x10c402c8495125e) (w 0x24bc3f741f188d2 0x121a0f8c1f107d7 0x278429485810bae 0x17a42f588130b3e))) (q (q (w 0x9321ffc4c9058a 0xdcc44e858f032e 0x3744a383cf05d6 0x139c49085c71462) (w 0x1d4c1298867114e 0x2354330855d08a6 0x115c26485e70cd6 0x1c943c285b5080a)) (q (w 0x10aa126c52b0f06 0x6ac2ad81e30b8e 0xa7439b85031242 0x1e742154401894a) (w 0x6ac40083a703c6 0x1afc20084c9102e 0x19ac2b7804900ae 0x11542d1845711aa)))) (q (q (q (w 0x1e8412f825904a6 0x15e42fd833b094a 0x14ac14e84050cf2 0x1e84130856b0862) (w 0x164218824d053a 0x882024c1f108d2 0x12ac233808f03d2 0xd9c00f893c80b3)) (q (w 0x1c943c1865503e3 0x18e43bf87850f12 0x116430985a1080a 0x12c2110c4690092) (w 0xcee24b824d852e 0x19ac110878108a2 0x11a43c48785080a 0x110a110caa711fe))) (q (q (w 0x29742a38299019a 0x179c087872f04b2 0x64c1984401880a 0x28c443f85d1020a) (w 0xf741f383ed1316 0x1400c88590caa 0x1eec3978793069a 0x1f0c3df84011052)) (q (w 0xdb42474331821e 0x192c352816982d2 0x1e4c198813b125e 0x2a9c47f8221021e) (w 0x1cb2110c04908d2 0x19543be83318cb6 0xf9e3c4878308f2 0x125c14b882711e5))))) (q (q (q (q (w 0x18e433583e70f02 0x1e243c58785080a 0x222a1f3c04908d2 0xfb622c8613063a) (w 0xfb43e681690d61 0x1794396838d1462 0x1fd410786f7088e 0x40407e88cf0fce)) (q (w 0x15f42f286ec841f 0x2be21d80ae87db 0x1b84200c0d10a8d 0x10043b6442b94be) (w 0x18e419844018b66 0x13f41534331880a 0xeb42038253112a 0xdcc0bd83070c66))) (q (q (w 0xcdc05c80d10822 0x1b4c17883c3082e 0xcc451883dd0322 0x19ac31c810107ee) (w 0x83c22c8625080a 0x12411080fd07ce 0x122435a42a788d2 0x1f22178c1010dda)) (q (w 0x59c347433188ee 0xbc419889bf02d2 0x12d41c688cf08d2 0xdcc02483911462) (w 0x189407e810107da 0xf9c10782a708b2 0x11a4024822101fa 0x2b402a8152854f)))) (q (q (q (w 0x35c022873102ca 0xe44396845d0c36 0x1d942a587fb0d66 0x1f7c3f484790caa) (w 0x6dc0a3809480ab 0x1cb418e8a31015b 0x1543e7843d0826 0xa9c3f487430df2)) (q (w 0xfdc1f38101041e 0x3f402484690442 0x54e070834c80ab 0x11720b2c3410d0d) (w 0x11943c4420f82a6 0xcec3c042218f0a 0x1e2c3c280010442 0x101433586590c72))) (q (q (w 0xce43c042218f12 0x8845188a0f0526 0x1e2c3c287830ef6 0x15402487890956) (w 0x6fc367422188d2 0x228424241bf8f92 0xd340d4899103c6 0x93432083fe8353)) (q (w 0x101433586a70d5a 0xa9c25487ca854f 0x96c33e83d30002 0x16840a5806f0352) (w 0x225425580b908b2 0x10c449784690092 0x56a0d4c0550442 0x24f427e841704a6)))))) (q (q (q (q (q (w 0x56e202863907ba 0x66e17a819b1139 0x170c0cd879b037d 0x11a423780710b22) (w 0x30c22b88d5045e 0x52c25580c9019e 0x22540ad84590b42 0x6a451884ab0172)) (q (w 0x1efa0adc0550862 0x128c39b8773007e 0x101432c863908ca 0x6a6193876c807f) (w 0x304335824d037d 0x10142f38a5d0956 0x179c00083d30352 0xa9e25580b9080a))) (q (q (w 0x28c432187670351 0x168420285e7054e 0x11a40ad803f08b2 0x15411084310092) (w 0x56e4088216807f 0x66a01fc03f07d5 0x66e03885910b86 0x6a63a187df06c5)) (q (w 0x12ac110c0b908b9 0x149c23e817c854f 0x121c1b686ae85e3 0xcc621d864b064f) (w 0x1a2219bc0450f96 0x1ccc0cd43398ff6 0xce4198822f0f92 0x235449787ed066e)))) (q (q (q (w 0x16840a5801b08ae 0xa9c51880c908b2 0x1f3a0cdc4ab0792 0x30c14986d703a6) (w 0x1f7c359845d1462 0x1fd425580b90fd2 0x12423483c90336 0x28c20cdc03f00aa)) (q (w 0x1ddc153c0d108ba 0x16ac34d43318172 0xa043b782930eda 0x117451880c50c86) (w 0x2e4024803f0662 0x66c25584590b42 0x1de2140c05508d2 0x12ac05c8281054e))) (q (q (w 0xfc02a80490336 0x24f420b87f6807f 0x1ddc11987a080ab 0x69400c85988337) (w 0x1dc44a41a5869a 0x4340cc81f480ef 0x219c321823b0ce2 0x11a43c2877f0ec6)) (q (w 0x1694352410d8092 0x23fc0b380f501f2 0x13f444a40f58f26 0x1b2406e80f50276) (w 0x1f0c3d0825304c2 0xa7424d829d021e 0x110a07ac03f05fe 0x1cbc3df8095019e))))) (q (q (q (q (w 0x43c20285e70ea6 0xa7424d810f0f86 0x11a407a8a310f0e 0x3d6497803f0092) (w 0x231a016c41d0059 0x1daa07cc829021e 0x8cc0ba808f01a6 0x39c07c84ab08ce)) (q (w 0xbfc14e830f042e 0x179c22c85a10776 0x23e07a803f080a 0x39e3c487530219) (w 0x190c3b586bf069d 0x28c407383e901f2 0x179c2d0859d011e 0x3d4202845908ae))) (q (q (w 0xc42047c03f0ade 0x3743c088a7087a 0x1e24396845d041e 0x163420b84d281cf) (w 0x13c04680cf0826 0xfdc0568095063a 0x3f420286790bce 0x3f40738a31011b)) (q (w 0x124047803f0ade 0x11a43c287250f06 0x3d627d825a81cf 0x1c943c180710349) (w 0x1e040e9869c81f3 0x28c450780c901f2 0x12ac0a580b908ba 0x116431c85a101ce)))) (q (q (q (w 0x1241e4803f080a 0x39e2348789011e 0xd6c199804f0005 0xca41a3400388e6) (w 0x3e637b86370882 0x3e42b582610f41 0x186c39680dd01c2 0x3f41c8836b08ba)) (q (w 0x51c067800281f3 0x116430982c705ea 0xfdc3e687e70e7e 0x40407c8a31020e) (w 0x2b2001c56f053a 0xc21e8413063a 0xfdc39f87e70dee 0x40407c8a3101fa))) (q (q (w 0x1442001c56f053a 0x11542d180950fa2 0x2b622b88d508de 0x43625384a50af1) (w 0x8bc056890d0355 0x1e8412984550b46 0x1e8412f810707ee 0xa742028679021a)) (q (w 0x40407c8a310006 0x23c024856f08d2 0xe01f80e7053a 0x96c29487390fed) (w 0x9f40f185770a4a 0x2b61c8886510fa 0x2b42d782210291 0x15ca056c29d0792))))))) (q (q (q (q (q (q (w 0x19e40648211021a 0x10143d084ab08ce 0xa7400180ad1462 0x124234822f01ce) (w 0x442001c08f007e 0x2b620183c70126 0x1c942b784610252 0x1802073c0b90ec6)) (q (w 0x297417585e71006 0x39c21e88970d2a 0x1cb447a84930262 0x11a41c886a908ba) (w 0x23c1fb803f0ade 0x219c3b187890092 0x1652073c0fd0006 0x3443d084030126))) (q (q (w 0x1e0c02480e71462 0xc43387630e4a 0x12411084ab0127 0xae451840e7811e) (w 0xc3b1809301ce 0x36c06b86368127 0x96c52f87f308ba 0x22435483ab118a)) (q (w 0x10142f3829d0f42 0x36e068809481af 0xfdc39f87e70eee 0x1e8410b80d71462) (w 0xfc0018093053a 0x39e024808f08d2 0xdcc407830702f5 0x105c0a3841108ea)))) (q (q (q (w 0x21ec36981910786 0x231439086bf0802 0x404085842b01ce 0x168431c85e701fa) (w 0x19e408684590c4a 0x85c06b8a31080a 0xc049829d0f42 0x11a4024803f011e)) (q (w 0x12ac12f86c2811f 0x23c0cd823308ce 0x10143d08679021a 0xfc0018093053a) (w 0x67c03d40038092 0xfe125824f03f6 0xd4c3ee80cf0409 0x184c2d081ef05ea))) (q (q (w 0x12622c84f70c4a 0x1ccc04284690a32 0x3451c815d0f8e 0x23e001872b0006) (w 0x24e3f387dd0f85 0x1f743bf829d1019 0x24c1f083d71032 0x23fc32e8557154e)) (q (w 0x55451c81510282 0x1894202867902ba 0x115c33082b708b2 0x51417b40d7801a) (w 0xd4c0f78219074e 0x1f0c17a87af0fba 0x168451c873f0fce 0xadc22c84f70c4a))))) (q (q (q (q (w 0x39e00684570cc2 0x1bcc07cc82b1439 0x23c0aa86ad0f36 0x2a2088c4690006) (w 0x16d44f083e107ae 0x1b2440887c50a56 0x44402487930d4a 0x19640ac8a3908de)) (q (w 0x235420286790cd6 0x3422b8661056e 0xc04780d701ce 0xf84342408f88d2) (w 0x5140398071106a 0x3451c83c5036e 0x1ff41f085b88153 0x108405483f91196))) (q (q (w 0x16843128353084a 0x28e417a845909ee 0x171c47740d7801a 0x58c0ec8375063e) (w 0x116427b84050cd6 0x4462fc86630c8e 0x2a42e383f91195 0x184c32381110b16)) (q (w 0xbd422c84f70c4a 0x1242054c00d1472 0x35c34686450b8e 0xb3432380a9053a) (w 0x28e417a84c91262 0x1f1c399872b001a 0x101433c865902ba 0x2272088c45711aa)))) (q (q (q (w 0xef40a78685003a 0x44200ec3bf07c2 0x1e042348519011e 0xc0ae813b010a) (w 0x342bd8a388223 0x97c29a86208253 0x4ec2bd87448277 0x78c30284250842)) (q (w 0x19e42d1829d099a 0x101422a87e90cd6 0x1e6c3df81bf1032 0x1e143f387d10e6e) (w 0x564234800d1472 0x4ee001808f02ba 0x444047837f08bd 0xff41a1414f8006))) (q (q (w 0x5040a182f5036e 0x1164312813b1472 0x11ca0a1c003001a 0xc840a280cf01d6) (w 0x1164309846f106a 0x28e41be845711aa 0x5442ab40eb801a 0x200405482cc82eb)) (q (w 0x24c43ef845711aa 0x28e426481751396 0x115c46a845f001a 0xc8400e80ea8153) (w 0x19640068a390d1a 0x132440085a1080a 0x7640b1845711aa 0x50c054845909ee)))))) (q (w 0x23c088813b029e 0x2a406b84690006 0x200404781110286 0x235409d814f0992) (w 0x76234800308ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121510666362994),(1,136351924355103),(4,76471457997162163891142791),(6,1761313),(7,98967590600843),(9,13087506465),(11,4612122917622981591066),(14,9150566947539997384735),(15,3724613747799689189566023328769605180508594203),(16,139104932905173),(17,1139534413333717165),(18,9335065917876289609761),(19,66527366414369),(20,1121499123834839191),(21,842273745229897842),(22,64984374927203939310100506),(23,9187320822454533054599),(24,1116976276444995614),(28,6752269527285920596103),(30,842273196212314227),(31,6789226074075735179378),(32,8633621215383403290655),(33,6383294109016499798155),(34,1117019163707097185),(36,299616249924855636294883360799),(38,1414163272303001611),(40,8276094658304262991257186722897949),(41,15089702383366273490966),(42,871580820129452357857944805408),(43,1135043456009134108),(44,284756434395002848873172688922),(46,93695994163116321102151711),(47,1012735900725291188674200068119),(49,6510313504),(51,11437526309087281037343),(52,129361814477344714772398103),(53,12550774955),(58,1835041),(59,9731956871),(60,1121514516997619865),(61,98968060395688),(62,10470162465),(63,842274847090614411),(64,846779545558401138),(66,136354475212833),(67,1121522765482574008),(68,986406528108871734),(70,36390151968093990966207137663171158043),(71,1117012566838501407),(72,2535583481012140433784463245754400),(73,846825948758500339643409162262),(74,282281462117727544507394940950),(75,9335174024612539809906),(76,64987585052536518210691208),(77,569518308734706944346763288598),(80,8338910223695779127410),(81,124255217016946),(84,38219868728022856926969061419507769370),(85,562982392705581081),(86,14954991471003223751557439553217454102),(87,1139532216457232412),(88,68613440133636077340803186),(89,75263565208732507506360435),(93,55009703870673182154547225),(94,69521278376613707965841523),(95,68010120953423849584844822),(98,117659959230487),(101,626472924144736061691226816706),(105,47521746761528195163645904610094415890),(106,203417369329699),(109,282281462117727556052401258527),(111,64986515114354248252702858),(114,139104932823154),(115,5030607102133806214299579775705114),(116,136905573933257),(118,1035951623783448776),(120,12415631392),(121,1121520566727778418),(122,15436898479),(123,7416487435122425118868),(124,69521536536458995948109857),(125,9187239745015581409416),(127,15033630753),(130,118211795402866),(132,69521499165550797536878614),(134,208915598712892),(136,1117015867521450015),(138,2535548817784198423390265721225241),(144,66499000721085074328666226),(145,76473745587108477003858034),(146,13208985775934041415710),(147,123709756563642),(148,8120770593),(149,37782621648639761320222746),(150,12214255649),(152,1035948325248606362),(154,121508719665298),(155,38219848589212484037817934551774920735),(156,2332732150294759442171190384525343),(157,1117012566838394911),(158,4612203987364076773408),(161,9150566947539392913435),(164,1288047087694594070),(165,1288047087694594062),(166,1288047087694561294),(167,1117012566838542367),(169,8486470648441726771297),(171,15033663521),(173,76473708689102436239024185),(175,10470228001),(176,1008886590141939745),(178,9335151509913944686795),(180,1013426477411311761),(186,139103321694241),(188,842273747042017394),(190,873796743799586950),(191,623996740358795194363834056818),(192,1117015867252981814),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(197,6863017558368448749683),(198,9799024774),(199,247617327592114009810460401698),(201,118210990121095),(202,98967590600871),(206,16617317556462402553823372480595804178),(208,788223404620783751),(209,1013430326641557661),(211,12282290311),(212,623959258677203228325073510406),(214,479174403896110726672110572876163757375519),(215,9150404769024338821150),(216,1139514620849135755),(217,3992312564940877937791401715865695722380984351),(218,65893172346853301678465056),(219,56630687907854),(220,1121520564580032626),(224,3925385788800913608120100188958981182145683479),(225,9039958558289265844311),(226,581890458266250536891381235826),(227,12550758539),(228,15772115115),(229,9298167939319422255134),(230,101167352135815),(231,102816619323506),(232,7674750837912398561415),(233,1013430325701976209),(234,7674696810110234247304),(235,136354274082849),(237,15033565265),(242,777456570030584209828567138310),(243,5801393134317497750423480742182943),(245,126458267345010),(248,479173073694522140766168832427823345164315),(249,58639839069354977142194310),(252,968375087236817043),(255,102816485367922),(257,102816619585650),(259,102816350888050),(260,9335043395481851289746),(261,819754100241612915),(262,837768498751094899),(265,126458267320529),(266,71032472395981558980534295),(267,136351656902713),(269,968376736504135827),(270,1585335794821341216),(273,9335043393282626437235),(274,104576326557677776622018591),(275,64078972100324597892792456),(276,9298280535914895179891),(277,7626493056676983223133020365422626),(281,18136064266755552825303066),(282,75264635327069211141005426),(284,123707272380444),(290,1288158150650953754),(291,116010826260627),(292,100617260679225),(294,13873091075089707622461),(301,15705358563),(302,871547570278556365934821638169),(306,8080516178032161120403),(308,846825948315481241548315213846),(311,1121498023584948377),(312,86446829998375445146624026),(313,1116992773347049504),(314,101711335620639),(317,3689614555709375242269),(319,94909974516707936260407322),(335,9335065914029274144883),(336,8782565635006407011434389515264029),(345,981901281160552563),(346,11409866894),(347,1666451723256750181),(350,123709823361177),(351,9298167905234561794078),(352,41210733120681299079371574772901339158),(353,5030607070395666391524850301919254),(356,826974172819624157223280246854),(357,2332724718724998253256490438705158),(358,23757471843),(359,55497297305167872291720336900775731223),(362,107214867447922),(363,71281879755113748282453045741604823063),(364,71032509456158425533882522),(366,916151800548384049514618216498),(369,1135044009322422387),(371,136904634441842),(372,116561924391106),(374,1103481976277581939),(376,4746643462651248569659384772214898),(380,409860003831472142),(381,104575662479396918909943823),(382,8523382168583935721586),(383,1523770),(384,1135044010866090099),(385,126457260597382),(389,968389379008577566),(390,123157516845110),(391,1441220604195176480),(396,16617317566374991582866159095785865222),(397,103366643761299),(401,921139219441970303187357696050),(402,2535548817783977003903041044471830),(403,1053966022628507842),(405,968389380820852888),(406,113648325319807451179450398),(407,128656552321162),(410,53331481591822),(415,15385638519639512858650),(417,1540278906820018198),(418,76473708738656327737770163),(420,1139544861848338604),(421,7158178969948368552070),(424,30225322453883100445532182),(425,104584702257691367991140371),(426,183623811153990),(427,5755947167478973161532),(428,139104931954781),(433,247605841542210358849799577606),(436,247615513096435805164627288087),(438,1013426478418247825),(439,123708548259985),(443,170160293181962034983775755310433935966214),(444,8486511163792654278743),(448,1017933924591100018),(449,139104597278893),(450,981886975428763675),(452,118211795902578),(453,71946777681972486200700469567958466566),(454,120410819158130),(456,120410953375858),(458,64383085141138172070207623),(459,120410684416114),(460,8486484175187554664563),(461,121510397894811),(462,70730241085215083955568755),(463,981901281160478835),(464,309521281802277600145097261090),(465,1013430325702000673),(466,76171477238698530349047922),(468,138542424866851),(469,265742616732360733),(471,10551785325735635435527),(473,7859263322892843270280),(475,995415378645115026),(476,3547447),(480,66192267688615845080326166),(482,1558295504352788506),(483,17594266599438),(485,66193153172863779785138198),(486,123614842019113204191584266),(489,14430003350),(492,123708078530705),(495,76170222544830296958304288),(498,83566574952471),(501,2064508),(504,986391134678147211),(505,15052993577442152284185),(509,9731956875),(511,626465670072868126606024441888),(513,30790016974870),(514,413),(517,9187491975184768041105),(527,113648177664786774172270688),(529,995415927595483293),(531,11409670183),(536,2031736),(537,247617025508246573941046968348),(546,54979071401994),(548,7932937721842857205875),(549,53332488618016),(550,13651396827605965365330),(551,1288047087694594059),(554,432),(555,420),(556,428),(557,424),(558,120410952876146),(559,10469916705),(561,62870083174197565844455560),(562,111234162470886656757735456),(563,32989308665882),(564,231),(565,29319845686869884500394006),(566,8634112174271494750222),(567,196828017123363),(568,37782621648672199597785122),(569,1504258906229702670),(574,1053963273782313099),(575,12323911278598405324870),(576,8080619713534993096718),(577,123624987840963526472687634),(580,1139534411253096476),(582,8302016733896340799603),(588,129208120270962),(589,6751778579393078878234),(590,37782510941182860168790047),(591,623992510225406864258479259804),(593,24696889441),(596,1013430876666085521),(597,17594266632214),(598,8744810645413869043827),(599,10201727009),(605,6751778579393078878237),(608,1121499123901980838),(609,100063678767134),(610,563003285909757984),(613,990912328303599755),(616,544992186270933048),(617,960756330244797695202607513632),(618,136355080093896),(619,128108541313192),(620,15906644173),(621,7674606722724322705543),(622,76473708729631534216478835),(623,15906463915),(625,76473708729649128483160243),(629,130306826453197),(630,18438295717155610491609113),(631,1121520564311597170),(632,990912328974688403),(634,130307833036972),(635,3514715),(639,32989040082969),(640,68725986557981),(645,8302030246898474434674),(651,183632065593414),(652,126458870415393),(653,1135043461982617780),(654,134704335839346),(655,6899915544067912818842),(656,931034281038656337069283672151),(657,134155586650226),(659,124258908258418),(664,1121496924475826326),(665,102266997989527),(667,12322861938232738897934),(668,227),(670,139104933027954),(671,136905641074802),(673,139104664330354),(674,1139534962821079154),(676,139104932823221),(678,80273610948638),(680,100616656593031),(683,139103321718941),(684,1693419988130267169),(687,114859759901061978576609312),(688,1693419988130259005),(689,846779546565034098),(691,10551929453568162258958),(693,1245208),(699,1017933926738837618),(702,1139534415481421978),(703,136904768413849),(709,183624683593798),(710,1751918947952836614),(711,13651153631026661179442),(716,1841990940500246534),(717,224856839192610),(718,3449143),(720,3514655),(721,3547451),(723,53332220182560),(724,819734302857355287),(725,1139534415480955025),(726,465525387689586834457206067663668479442959),(729,1117015865104793657),(733,1769969634775760968),(735,138553498501153),(736,139104932528242),(738,15436800195),(739,14942407690241203429452),(740,3219787),(743,247615514018863101733507317766),(745,1116992767172804638),(746,76171514150199426742018163),(749,126458267320520),(751,85771570913311),(754,1139531116342124698),(758,136905574105288),(759,3547457),(760,842266599142613106),(762,118209782112370),(766,1837523629186318408),(774,1022419930287661190),(776,123709823754443),(777,3514703),(778,7158178972145177116786),(783,29319845736439718850330655),(785,64986625821844686924595315),(786,3514711),(787,1017928977057505394),(789,436899196801646618),(790,70730278001254219290083443),(792,9298276030116244635762),(797,228704928890912),(799,842273746773524594),(801,10551929453568162258970),(805,1139539363686424690),(807,6936818044912748806259),(808,1058466323049701515),(809,9335169523761758765171),(813,193528878342176),(814,103371644061172647422779414),(816,3449203),(818,136903225057464),(820,981902930495455347),(822,86446239720617418101612566),(823,20605062415814132859450301927041261596),(824,11437373169657520209951),(826,708171223601909577270332014624),(827,183624952004622),(831,124259646742642),(832,58639839069350577686233202),(833,124259109585010),(836,6510280736),(837,409860003831472150),(838,202318528970829),(842,120410953269362),(843,12618036865013211652127),(844,37783396425433544525307938),(847,8117553798412569755763),(848,981902930294153331),(852,8338914727845095194738),(853,1017933926738862194),(860,8633639236378512916532),(862,139104932520117),(863,123707273224246),(869,15705309217),(870,623996740100554288130782445682),(874,9335174021861613166706),(878,1441184320109928477),(879,8634062633022300176498),(882,1139547610090455154),(884,1098984973653106802),(887,120410952753266),(888,1099002568590942322),(894,1504320483108716558),(895,1585320401255899168),(898,76473708666594335116320883),(900,7896026202250874249246),(901,1139547610627408053),(907,10551803340134145040398),(910,8080516178031825715357),(911,846779546565165170),(915,707150362641645626),(916,842274297670320242),(918,990912328974418034),(922,1008886590141939808),(928,9298001285247925452954),(931,123709756252305),(932,15089702383366206349318),(933,1139513521673158810),(936,1139547609687883890),(938,14942272545964605792262),(939,1441184319908610073),(940,102816485294234),(941,1139531114798727325),(942,8338910223695174844530),(943,990912327095312498),(944,990912328974811250),(948,963870386016215063),(966,851280397144834163),(967,842273747041992818),(968,1139531114798792861),(971,1053962721878532243),(972,58639802162356030840946826),(976,4026990624),(977,5111635216467800335646038409986182),(980,626468390340871114055342456947),(982,1139547610090717298),(983,517964540790104090),(984,183632469254214),(986,12765664862997775466522),(987,842273747646120104),(1003,6899906535768945041562),(1004,6899902032168378056819),(1006,12618090917005437362198),(1008,369),(1013,1139547607003398258),(1016,136355147202665),(1020,120960977551507),(1022,47834259308566),(1023,1017931725836279922),(1027,63779392602162),(1028,950359589014364275),(1029,1008908577018429472),(1032,1139534413803233425),(1037,86441553801710807428620317),(1038,68723436617760),(1039,1135009372893020214),(1040,563003285842821152),(1041,7896026202246511779890),(1042,139103053250593),(1044,8043618185727237677083),(1045,1013416579323601041),(1046,15052993577442018517068),(1048,3481959),(1049,563003285104230429),(1050,56630755123222),(1051,100617260548153),(1052,8043591158639566749851),(1053,128108541436114),(1055,3547423),(1056,98967590625448),(1058,1013431426891710658),(1060,101167352135703),(1061,1135035759427559515),(1062,12618090908207934595091),(1063,15033565217),(1064,1013416579524960401),(1066,118211527385238),(1067,128653329702943),(1069,1139513522008596634),(1070,3514721),(1071,3481935),(1073,297135835857889432578000748568),(1076,2332724719933038543577842652012570),(1077,11807033199946923212832),(1079,13087359110),(1080,8338914727844826472562),(1082,1139531115805499549),(1089,120410953146515),(1090,7932924192900087103622),(1091,14430126215),(1096,103371791689225059288408086),(1098,174),(1099,138550948626493),(1109,136349642858526),(1110,1135030266030686301),(1111,12282306727),(1114,136355145785399),(1119,136351656124446),(1120,13873068562588792979486),(1125,1540287703315832914),(1130,3449191),(1133,1139514622124163105),(1135,30),(1136,136905573720217),(1139,15101173920),(1141,11437499272096421175334),(1145,1139544861244612796),(1146,120410617782426),(1147,851278746333962378),(1148,10551929440923711389721),(1153,6715263409007521685530),(1156,1441220603993653277),(1163,13872514559911175979064),(1168,222108060123170),(1173,1135043461982617789),(1175,235),(1176,1612355193965133894),(1182,193520556802080),(1196,7158165463545855164550),(1202,98967590600734),(1203,824256600088977543),(1211,995415378779332754),(1213,130307833036971),(1216,1053963273782313164),(1222,6826115058623392628870),(1223,1053962723422060682),(1224,968374537145409671),(1227,51989713904173907562283144),(1230,788223404419457159),(1232,1058466873409249419),(1234,1139547610761617589),(1237,1117015863091470423),(1238,1117015867252736089),(1239,8486466127797655748697),(1240,14295900304),(1245,1121514518809747640),(1247,123709756276893),(1254,1035946125218201734),(1257,981870491076845706),(1259,968375087236792473),(1260,1139540463198101692),(1265,12215246902),(1268,990912328102273181),(1273,968375087236792467),(1278,1139513522210095258),(1279,7158178974346951868550),(1280,128654941454504),(1287,963872585039691799),(1290,1441184869798633497),(1291,7932973744041330139274),(1292,128658296201287),(1293,119857236893723),(1304,1753174),(1308,14362001441),(1311,96218677100583),(1314,309514329630138465305336471574),(1315,968376736571383955),(1317,13209463093723271061542),(1320,950361788171845811),(1322,139103322202272),(1325,123709823328401),(1326,1441218405239021600),(1328,136902688047273),(1331,9187239741167089385617),(1337,16712007737),(1343,8043744286519219970071),(1345,119857237680263),(1353,1135035763588341853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7425385610219 0x101433c866b0152 0x44409d814f0286 0x762348003011e) (w 0x1a6421983a7004d 0x101432c81290d1a 0x20443e280278992 0x1cbc3dd86a50d92)) (q (w 0x743bf87c30f26 0xc0ae815902aa 0x156200ec13b0222 0x3451c83430a1a) (w 0x116431284050cd6 0x10341ca8160811f 0x6dc18e869f0ff2 0x268404780b9028a))) (q (q (w 0x55c07f81510f96 0x5740aa80af109e 0x115c46a89310992 0x3451c851905ea) (w 0x171c32382cc811f 0xc741aa83610153 0x20d41a18373081a 0x24c422c86250c26)) (q (w 0x28e417a845711aa 0x2a429040d7801a 0x35c0a2847306c2 0xbd44988493011e) (w 0x184c202866b1472 0x115c46a84590c4a 0x1f1c0428519001a 0x5740aa80af08d2)))) (q (q (q (w 0xc2df801d0006 0x14640aa8026811f 0x23c0ae87c70e66 0xfdc0ae8781010a) (w 0x9e00e800308d2 0x514239835d0345 0x4e00983a2811f 0x4c356879b01f1)) (q (w 0x11a400e8003004e 0x68c3d8840c8153 0x23c21e834306e6 0x3451c815105ea) (w 0x2a422c86250c26 0x7400180270026 0x1db41b483508007 0x1e0439987c70f72))) (q (q (w 0x18d419a8434803b 0xf341d38147004f 0x1eec2d3844b06a2 0x20a4085810f0e5e) (w 0x1f84251408f870a 0x1dfc410878a8153 0x35e184847e815f 0xeba075c5c90b76)) (q (w 0x99c0fc40f980e6 0x4a623d855e8223 0x24f4522885d00d1 0x1a614e841d06ce) (w 0x34c2cc87d507e5 0x1c439d80bd0116 0xbe42d080b90036 0x8bc1dd84590d16))))) (q (q (q (q (w 0x24bc44a84490f0e 0x20b434440d388d2 0x12c00d80c90b32 0x89434582f90c56) (w 0x3544978787021e 0x115c27b8661056e 0x34c518837b08b2 0x34e49787c08097)) (q (w 0xb5c344404b8096 0x1d0c1b384590d16 0x187c20d849d0fbe 0x39403487ee8277) (w 0x1a60008787021e 0x187c20b80e50275 0x24bc3c380691462 0x12e069804b0006))) (q (q (w 0x12c034c92f0f95 0x8dc0de8a3e8097 0x22540f6886904fe 0x1bc01687790fbe) (w 0x115c2ce82f9021e 0xe62016c4550b46 0xf3c4318021060a 0x28c405c80c10277)) (q (w 0x190c1d380af0956 0xd9c0f886ff127a 0x1c943bf87631016 0x101431c85530f06) (w 0x2be22c86130b42 0x35404583050b9d 0xdcc1cf839906aa 0x841e883cf05d6)))) (q (q (q (w 0xbec20c83670152 0x198422c84f70c26 0xc016810f08ae 0x1a2c17c801b0172) (w 0xd8c047814a805b 0x1eec1b3876b01f2 0x11642d081b50e5e 0x32406a8318811f)) (q (w 0xdec3da868907aa 0xb400d8a31056e 0x23c34582f9021e 0x115c27b8661015e) (w 0x12c234800308b2 0x112c1ac878a805b 0x23e3bf83671042 0x5c00d81a90ef1))) (q (q (w 0x394087868b05f2 0x3940f340178002 0x187c22c84170b42 0x23c00b8a31093a) (w 0x29fc1b186fc802f 0xd4406686130172 0x1eec1b3876b08b2 0xb404780170e5e)) (q (w 0x12c00e804b0006 0x6e1c385da802f 0xa7419281470935 0x235423787d10fd2) (w 0x20b409c401d88ae 0x6c40cf81e0805b 0x194209813f00c2 0x9ac0c5404b8232)))))) (q (q (q (q (q (w 0x12e025816e80c3 0x14a41c184470de9 0x94c3d08279100e 0xf3c311800f06e6) (w 0x52c38b80b9110a 0x11642d08883078e 0x19627d80610892 0x23e20286390cb5)) (q (w 0x3c357804b0085 0x8405a818d09f6 0x1e4032806f011e 0xbfc44186bd041a) (w 0x184224801708d2 0xfbc238400f8006 0x1cec36887ef0eae 0x179c34484a30166))) (q (q (w 0x13ec03184050cb2 0x5c17f8883001e 0xf1a007c8950006 0x10e22c86130a6e) (w 0x15b431682df09ad 0x10c00e84fb0042 0x24f41bc841704da 0x12e20286390d12)) (q (w 0xd9c25180510cdd 0xbd420286590c72 0x874086802c80c7 0x1c42cc8063053a) (w 0xbd4426804300e6 0x189420286790c72 0x184025406388b2 0x23542378063112a)))) (q (q (q (w 0xbfc0078a3108ae 0x11a400b83f70006 0x12e07a87ac801f 0x105c031c6ef05e1) (w 0x26ea032c39108d6 0x13ec12d85770a66 0x117447a84610846 0xe4402581eb0822)) (q (w 0x2e41b380648097 0x96c07e8391079e 0xc2fa804b09f6 0x12e00b8469001e) (w 0x15420b825b00c5 0x20b202ac391127a 0x18e2c580c90906 0xbd404a81c10d11))) (q (q (w 0x18e43c1878506ce 0x11bc22c8613080a 0x252032c45711aa 0x39400e82f500c6) (w 0x1a2449e84a3082e 0x11bc032804306ce 0x184c46a804b1462 0x116422b86390cb2)) (q (w 0x3c23483f7080a 0x1e7a007c003002e 0x3e44a800f09f6 0xe4429e883b0ac9) (w 0x3e0078068803b 0x142021c0ad0955 0x16b42cc82cb06be 0xf6c42687fd00e2))))) (q (q (q (q (w 0x3442b3864301f2 0x1e143b1813705ea 0x101431c87830e4a 0x12e22c86250b42) (w 0x199c0ce84a10645 0x19c4029810704aa 0x7b4068864300ba 0x19842ce84590b42)) (q (w 0x434192405188ae 0x19e40688051053a 0x113c2cc4051880a 0x20b442680cf0e92) (w 0x4dc17a821d064a 0x1443b9876f0ef2 0x1684202863908de 0x115c46a84590c4a))) (q (q (w 0xd8c3a4814a80a3 0x14e22c85a101f2 0x29ca02ec9e31129 0x1cdc47584b7098e) (w 0x23542ce817102ee 0xe9c013406388ae 0x1a2449e836300a6 0xeac20286390152)) (q (w 0x9e22c85a101f2 0xbfc031856f07ee 0x11a4007801700ba 0x1d0c01340538006) (w 0xc9410e82ce804f 0x1c843bc830d06ce 0x101431c876f0ec6 0x10a02ec4590c26)))) (q (q (q (w 0x1e2c280821d031e 0x101431c87830e4a 0x3f416c404381a2 0xfd40f4830508ce) (w 0x18a412e877504c6 0x3ac37084170bb2 0x1404262821d0852 0xc3440f8367053a)) (q (w 0x1dbc3b187210ef2 0x101431c83f70aa6 0x18e1dd84590c26 0x1961d3811510c5) (w 0x194182801b0451 0x1e2c405821d127a 0x18e42a987830e4a 0x6e03183bb080a))) (q (q (w 0x6c054813d004d 0x12a00dc06307ee 0x11a400d8a3100a2 0x5c001855300a6) (w 0x105c090401b801e 0x3f4393809d08d6 0x8d429f82fd11ea 0x1bbc34a80b9097a)) (q (w 0x1aa41c883f708ba 0x128c1b1402786ce 0x168407c84810e76 0xe4420284590cb2) (w 0x22435480270932 0xc00d800f002e 0x1b8412986dc804f 0x172025c4470b82))))))) (q (q (q (q (q (q (w 0x14651882d5012e 0x128c1b181730751 0x3441e380730086 0xf0404b84050cb2) (w 0x9c518805101a2 0x3c00b82d507ee 0x822013c0030036 0x12c3d686e5072e)) (q (w 0x4a402f40438ec6 0x1de410e8091105a 0x1d8c3b783f70086 0x179c0448a310e42) (w 0x184c20286790c72 0x25410a825b08b2 0x1c840448a3105ea 0x19da021c3f70ee6))) (q (q (w 0x12e038814b009e 0x13e3c287dd0efd 0x1e4c373843d081d 0xb4c07e810f0202) (w 0xf4c518405185a2 0x168425586430172 0x14e3bd805108b2 0x24f417a84a30591)) (q (w 0x1761ed83d506ce 0x17e3728a510f59 0x2252031c1df1129 0x263444a407183ba) (w 0x23e0d0889480f3 0x2252048c9671129 0x264444a40978dd2 0x2b60f988948153)))) (q (q (q (w 0x2252057c0df1129 0x1e8c44a40b38f32 0x3261328894816b 0x2252066c3f11129) (w 0xa7c44a40df838a 0x3d61a5889481d7 0x2252083c6811129 0x267444a40b18162)) (q (w 0x1860308894821f 0x21ba01fc03f1129 0x28e208ac00b0022 0xa641154119801a) (w 0x96420287a10cd6 0x4a640e871a8243 0x1b642a181690d25 0xffc14b829b11e6))) (q (q (w 0x122a09bc43b0e0e 0x4e60a88557104a 0x4f625384a10a25 0x1f209fc4ff0ad5) (w 0x36c3f4407d86da 0x115c46a846f0e36 0x95c2768a148287 0x10142f3871b0dae)) (q (w 0x5660f3871a829f 0x1c6438683dd035d 0x182c06b85fc82c3 0x58e1cb852681af) (w 0x5ce49780030e29 0x1f2a065c2e10195 0x6e49788df0036 0x1f8a0bbc92f0d96))))) (q (q (q (q (w 0x18e43e587ed08ca 0xf920bdc4050cb2 0xd4437a86af1056 0x1c1a0c5c7150756) (w 0x1cec0c5418f80a6 0x19840f6813d031e 0x24bc0bb82ff08ae 0x215c42886ae827b)) (q (w 0x62e0a887150f3e 0x4f6497813d02ee 0x1b9402f821f0e15 0x17e09e892f045e) (w 0x132409041778a72 0x1c4c38c86fb0e1e 0xc09e856f05fe 0x21445f84d08243))) (q (q (w 0x21608c870d0e26 0x484001818f845e 0x1c6a090c17708d2 0x10142f388b5061e) (w 0x24bc09082ff02ef 0x11a4001818f0006 0x1aa40a18a30831f 0x4f4117801707ee)) (q (w 0x50e497825b0242 0x1f8c0cc82f30971 0x11140f286b90a06 0x1cec26283a10852) (w 0x115c46a84550b46 0x95433c829d021a 0x64620285e7061e 0xa7418782330216)))) (q (q (q (w 0x154c17f813d0286 0x24bc20285e7031e 0x42c090871a8217 0x1f8c1188a4a8217) (w 0x166c02685030c92 0x168c39d81910742 0x43422b88d508aa 0xc3c12a8679053a)) (q (w 0x4f408584050bce 0x63c2a9892f05fe 0x136090871b004e 0x10b428280d70b4d) (w 0xe842cd8429083a 0x184c2a9873b098a 0x101433c810d08b2 0x4f43d08255053a))) (q (q (w 0x13414e818f125e 0x1b2c49787cb05fe 0xa6c36c404d925e 0x1a4c2e9870702d2) (w 0x4f432582ff0006 0x42e026822f125e 0x42c02f846904b5 0xc0bb405f925e)) (q (w 0x42e497805f05fe 0x10f42af81591461 0x123c24584170a16 0x14c1d586f502ce) (w 0x13417f813d045e 0x101433c85e70216 0x24bc02f8455107e 0x53c05586d080a7)))))) (q (q (q (q (q (w 0xbfc02f871500a6 0x62c0264053925e 0x32a026c92f00a6 0x84413d405385ca) (w 0x40414d84670f42 0x2ae4bb80e480bf 0xc00b80270085 0x3c02687010eda)) (q (w 0x1972007c8df0036 0x9a417a8093135e 0x40414d8058802f 0x1dbc38086bf0dc2) (w 0x6e02687630e42 0x1f5438a805f0de9 0x1abc2e283d9004f 0x10e007892f05fe))) (q (q (w 0x15f42c584d30f15 0xf8c1b982cb0b1a 0x1ff407e804700e6 0x1b0425583c7106a) (w 0x1a7442681d3141e 0x1e0c3bd870305ea 0x116c42f8a310e4a 0x101433c84550bde)) (q (w 0x9a023c4590c4a 0x11c357892f0e8e 0x9e007892f0086 0x1e6c3a381d30ce9) (w 0x3c01380478d5a 0x9e0218455107e 0x204429885d5049d 0x2e4507869d04da)))) (q (q (q (w 0x1894518877b009e 0x15fc362404f88b2 0xb6c02884d711f2 0xa6c40886b480a3) (w 0x286c061849b112e 0x3c02883d90cda 0x237c028c455107e 0x28c4007801b00c2)) (q (w 0x16601381730086 0x13c02c892f0d5d 0x5cc021800f0036 0x74c3b4401b804e) (w 0x28c408080951206 0x1c0435f80890dc2 0xfdc02687630e42 0x4dc0944027824e))) (q (q (w 0x1c6422e80dd1156 0x14840e980308087 0x10c51881250926 0x20c433586250d26) (w 0x1c0c22d840508b2 0x9c09380030e32 0x15b2018c01b001e 0xe442bb883b0482)) (q (w 0x252021c53908ba 0x13e5188703141e 0x1bd202cc43b0245 0x16444b87150976) (w 0xf640e9846f009e 0x20c4013812707ee 0x1abc007845b1462 0xc449785390086))))) (q (q (q (q (w 0x9e007801b004e 0x10c22a883f008d 0x9c3b987130006 0xe007801b009a) (w 0x9e17380010951 0x1c0435f805f0dc1 0x3c02687630ede 0x171401386ae8063)) (q (w 0xc00d800f125e 0x9ac05c803e8087 0x6c028866d0312 0x115441f80310006) (w 0xc3cf83d88007 0x10c51887870e2a 0x1abc0078173125e 0x84c2434003925e))) (q (q (w 0x11a4001400f8722 0x93a00dc0750007 0x102a018c0d9034e 0x57c4708a5b076a) (w 0x5cc0a8801b10a2 0x6e0268003025a 0x26c433288e705d1 0x213c257848f04da)) (q (w 0xc096817302a2 0xe08a801b009a 0x6e36487dd0d9d 0x5ea01fc2770005) (w 0x137c1a240438ade 0x21d43c884470bca 0x11e001811b0562 0x55a026c92f0085)))) (q (q (q (w 0x10a027c04d008e 0x13c001875b02ae 0x22d448b404f925e 0x1dd43f687ef0fe2) (w 0x13c028c4050cd6 0x20244c7404f925e 0xc3ac8295007a 0x17e0fb800280b3)) (q (w 0xa030c1fd0005 0xaac001407383fe 0x226154800280eb 0xa049c1c90005) (w 0x47c00140958c2a 0x32e08e80028187 0xa06cc11b0005 0xa1400141018512))) (q (q (w 0x43608b80028217 0xa089c1130005 0xa440014115851a 0x46e1478002822f) (w 0xa08ec2b10005 0xa2c001411f852a 0x48e10180028243 0xa035c06b0005)) (q (w 0x81c0014125838e 0x4a61008002824f 0xa096c2830005 0xab40014137855e) (w 0x50e1438002827b 0xa0a7c6270005 0x17c400141598c7e 0x5a636a800282bf)))))))) (q (q (q (q (q (q (q (w 0xa0b9c31b0005 0xf400141778372 0x6264d28002807b 0xa0c7c75b0005) (w 0x1f5c00141918f6e 0x66e32880028333 0xa0cec71f0005 0x27f4001419f8e52)) (q (w 0x68e3af80028343 0xa0d2ca470005 0x1b3400141a9874a 0x2b605680028357) (w 0xa0d7c4cb0005 0x20400141b18c1a 0x6d63a080028103 0xa0dbc9e90005))) (q (q (w 0x1e3c00141b98436 0x2ce0598002837b 0xa0dfc64f0005 0x1c7400141c18f2e) (w 0x3260648002838b 0xa0e3c5630005 0x12b4001407f80fe 0x76627880028393)) (q (w 0xa066c0cd0005 0xfc15041dd8f22 0x786260800283bf 0xa014c0290005) (w 0x1f6400141e58a3e 0xae015800283cf 0xa011c0230005 0x1ffc00141e991b6)))) (q (q (q (w 0x37e06f800283d7 0xa050c0a10005 0x3d400140eb81d6 0x41e083800281eb) (w 0xa0f6c9ff0005 0x2c4001402f805e 0x5e60bc80028163 0xa01fc03f0715)) (q (w 0x2400141ef8e96 0x73e0e780028013 0x299a001c85b0005 0x2dc4cb816f142e) (w 0x88c42081dd006a 0xe1c03b806b0a92 0x4940ec818d110e 0x6dc177851682df))) (q (q (w 0x20cc10e86f500ca 0x105c357816f0fde 0x1a2449e83670f66 0x1c543f187d5035a) (w 0xfdc3ba87cb0e76 0x116c42f84050c72 0x154c49784590c4a 0x13e49786cb009e)) (q (w 0x10bc063859901ad 0x3e402584ab074e 0x3f4344893d06ce 0x1c543ea86f500b2) (w 0xfdc3ba87cb0e76 0x115441f84050c72 0x1bd2025c45b10be 0x12a032c7ef0a02))))) (q (q (q (q (w 0x24bc027805901b2 0x28c2025c92f0d96 0x1bb429481df0de2 0x13e3b685b3083e) (w 0x31e07a809502c5 0x35e2bb81010dbd 0x34402783cb0585 0x11540c081610cd6)) (q (w 0x13e51883f7080a 0x12c09280d7008e 0xb02023c92f04b6 0x34401f83cb02e2) (w 0x6438a845507ee 0x24f420b81a3031a 0x190a0b0c4050c72 0x1f1c39987cf011a))) (q (q (w 0x584046c70d0f92 0x28c422a8181107e 0x11c12d812501ae 0xd22023c92f0096) (w 0x58629e86e5025a 0x344084805d0fc5 0x101432c863907ee 0x1dd438a845b10be)) (q (w 0x174046876c80bb 0x35c5188455107e 0x96c0358161024a 0x11e025892f008e) (w 0x21c4355888702fd 0x15420f405d8722 0x14a420286390cd6 0x96c43886f1003a)))) (q (q (q (w 0x1fac1cd81ee803b 0x13c0bb87ad01ca 0x12c497825b003a 0x1d4200ec047031e) (w 0x109a027c10b0812 0x19fc23e405580de 0x1bc41c8805d0a36 0xc5407d405d8d56)) (q (w 0x4f4099869500f6 0x38c09a849f05d2 0x117439688f5000a 0x1ee1c881170dbe) (w 0x1ec06186ef0129 0x15dc355805d01e6 0x12c497825b10e2 0x8f203dc01d008e))) (q (q (w 0x20fc068856700aa 0x1c543ba80558772 0x1b82046c11f03c6 0x1c843b787790256) (w 0x38c32182be81c7 0x28c404680fd01b2 0x36a046c455107e 0x1db438687c90e66)) (q (w 0x1ec51883f7011a 0x12c4978047003a 0x1fb200ec92f0d96 0x2a41b9817b089a) (w 0x1c092839d131e 0x11e22b8661008a 0x10c02380d900c9 0x2444d685a6808f)))))) (q (q (q (q (q (w 0x48c06b804b86ce 0x49412d8045008e 0x11e00e892f0f96 0x93a004c1370011) (w 0xe7414b815301e2 0x1a4a032c431022e 0x20fc03780770296 0x3f403dc2b508aa)) (q (w 0x1400381a700ca 0x112032c7cb008a 0x2444d540458096 0x1f2439a87ab1196) (w 0xdcc22c8625008a 0xe040a780cd0aee 0x96c02380650246 0x782022c92f003a))) (q (q (w 0x15a2023c26b115e 0x2b44208267045a 0x1ac01780f50196 0x12e00e8045008e) (w 0x1962a6827512b1 0x2408781db07bd 0x1940d380a90122 0x3340658297008e)) (q (w 0x11c0e28115023e 0x2600e80450096 0x94c032c5d503c1 0x45c0f782970f42) (w 0x1ea046c0470322 0x30c0f6807b834e 0x24025808d01fa 0x24bc3e5801d008a)))) (q (q (q (w 0x69c01582b48013 0x13bc06682bb030a 0x48c0b48381033a 0x11c02581c50012) (w 0x74497825b008a 0x1fba004c92f0d96 0x69200ec7ed0a56 0x1372015c1b903ca)) (q (w 0x212022c12d00c2 0xa5c08b404b82ba 0x4b4495809680c3 0x1dac4108778810b) (w 0xbb41a4408d86ce 0x2b60b98115012f 0x2343f680410f81 0x24497804d0396))) (q (q (w 0x1361bd80d28083 0x106034804b0081 0x7a025c5a9078d 0xd9c344893d0e76) (w 0x101431c8455107e 0x196425184590c26 0x24bc3e0801f880a 0x1a2420c813a811b)) (q (w 0x116427b855305f6 0x52405c814b0776 0x128c3158455107e 0x2ea069c4050cb2) (w 0x5243e080d30182 0x115441f892f011a 0x2ee0d987be811b 0x2ec1bd80d503e1))))) (q (q (q (q (w 0x28c415b868904e2 0x18944188661011a 0x115c41f86390c26 0x1154202845908b6) (w 0x4072408d925e 0x1b943d681270156 0x1c54497825b011a 0x1060048041125e)) (q (w 0x2361e780210565 0xfac3e083671041 0x24020892f0157 0x1040ae88de8083) (w 0x2a4c49e404180d2 0x1b2c20286390086 0x24bc3e5892f0012 0x12ac05c808c8087))) (q (q (w 0x280400f806b03de 0x24bc02387150f82 0xbc07a401f8d7a 0x3f408f402f80d6) (w 0xa605c80290956 0x1f7401683530905 0x1ecc1b386ff05ea 0x20fc39d87e30f82)) (q (w 0x1894309863908aa 0x1964251845909ee 0x1c54497801f080a 0x24bc00480ab125e) (w 0x1b2c3e580410086 0xcfc31d401f925e 0x6f40bc80fd115a 0x53c2fa8373005e)))) (q (q (q (w 0x24bc12d86e50142 0x10c00f81230012 0x2c2016c0690082 0x55c05080910362) (w 0x48c016800d01fe 0x1040218047003e 0x1ac0b040098012 0x22409e8840803f)) (q (w 0x130c196402d838a 0x3d41c9898e8083 0x24bc02c40438126 0x24601e804300d3) (w 0x10ec3d484d90ca5 0x3d44c7838f00a2 0x24048803d0126 0x1c14209406980d2))) (q (q (w 0xe1c02880918876 0x24c1ce898f0012 0x1a4003803d03ce 0x10dc1c6841080d3) (w 0x96c0cd80de8157 0xe442be88870c62 0x31a058c0090156 0x6bc27140bb824a)) (q (w 0x208a060c43b0afa 0x1afc4df8167042e 0x3040f180b1016a 0x2ec08f815f02fa) (w 0x1a4083892f04b6 0x12c34940c18012 0x28c4060806f07f6 0x47c0af817d0162))))))) (q (q (q (q (q (q (w 0x1a4497825b0176 0x104c308832e8097 0x148a063c43b0183 0x19c34d40d39256) (w 0x28c434984550772 0xdb404140d58d62 0x2114036803b01aa 0x2ac060843d0872)) (q (w 0x20408d81e3000a 0x1ac063808500c6 0x1405880090156 0xee034892f0096) (w 0x10ec2c081650825 0x3540e982728097 0x47c08b81e3052e 0x2403480b10076))) (q (q (w 0x1a609684dc8077 0x206435815b0589 0x10142f3811b052e 0x24bc07a80450107) (w 0x25a022c06b0012 0x11400380830f1a 0x1440358009125e 0x179c0404045925e)) (q (w 0x20e14b8081880a 0x1440048045022e 0x20c0834045925e 0x161c26c897a812f) (w 0x1ac2055c0010106 0x11541dc869b00ce 0x19c405f40679462 0x19c4088217018a)))) (q (q (q (w 0x2ac518875d03c6 0x25c00384550772 0x2401d809304b6 0x43844097808a) (w 0x130c3d0824d1022 0x19ac38987190d26 0xec0048097080a 0x3e401f4097808a)) (q (w 0x1a0c042403f81a2 0x2160928107012a 0x1aba055c12d01a5 0xf9420140d594b6) (w 0x24c00480d5042e 0x2ac08d81e30eea 0x21400088870712 0x114049825b012e))) (q (q (w 0xdbc26a40d58076 0xd412982170376 0x1cc03386711082 0xfc0cb875d03c6) (w 0x11642d0825b00d6 0x1c04984550772 0x21406a87751462 0x25c12d80450012)) (q (w 0x24c38a80930076 0x29fc0818238806b 0x28c41e3814b0ace 0x1dd201dc4590b42) (w 0xa5c20285e714ba 0xd4218892f022e 0xfe26c81c8806b 0x5ac11383b3110d))))) (q (q (q (q (w 0x2e41f286af0066 0x1c543218a310956 0xce22c85a10eea 0x2406c80cb01ea) (w 0x116049803501fa 0xf641b78a831399 0x9c451886af00cf 0xf9405c84590b42)) (q (w 0x1c5407e84ab0eea 0xd40048093008a 0xa5c0408008810b 0x10ec11181150103) (w 0xd404280cb0012 0xa5c52e86b08127 0x1dd41f281d3012f 0x6fc019818681ab))) (q (q (w 0x3f400484ab01aa 0x10142f380cb0186 0xd406c8085125e 0x10602087188067) (w 0x101433580930066 0x3ac04080ac8067 0x20649780850012 0x25c0b9848d079d)) (q (w 0x28c405c83e500ce 0x2413887750956 0x179c042803501fa 0x24bc22c85a1080a) (w 0x19ac04080410066 0x16ac0624033880a 0x10651889030956 0x161c3b083411301)))) (q (q (q (w 0x15dc02e88f70876 0x17606180d90722 0x161c28e84eb1301 0x30c06c88f711e6) (w 0x130c1ff40678876 0x10414b87130e32 0x3f421d8067022a 0x12ac0e980c48083)) (q (w 0x28c407e80679206 0x19e0338a308103 0x24bc12d805d0101 0x20600480350066) (w 0x1c6c36c82a50f41 0x10404087190986 0x96c02e80d9008a 0x2401a8033125e))) (q (q (w 0x11642d082708083 0x17638a80459462 0xf3a040c0830229 0x20408585850a3a) (w 0x3f425580b90002 0x20e06981148103 0x2dc181807901ed 0x20c03982bd1506)) (q (w 0x1dd41f283d1020a 0x52c05c806f0102 0x11642d080090956 0x4042803501fa) (w 0x24bc12d81eb0082 0x17449787150066 0xce01a80fd125e 0x5444df807d091d)))))) (q (q (q (q (q (w 0x2409c8050806b 0x7a2020c92f0066 0x3640094025804a 0xf640eb848a8027) (w 0xcc004845f02a2 0xe4404340338082 0x12ac1f2869a8083 0x1b9402787ac80a3)) (q (w 0x1140138050809f 0x1460c98042804f 0x14451886970d59 0x74c06088450eea) (w 0x263c1b984590c4a 0x244978059007a 0x1ce0e8804280a3 0x1cc5188a190685))) (q (q (w 0x53403786af06da 0x21142d0805107ca 0x10f40368775086e 0x30421c805900d6) (w 0x1164312898f06e6 0x1c54004892f007a 0x14c1934051925e 0x24019892f0876)) (q (w 0x121c171822880a7 0x2e41e78409070e 0x1c5407e80670956 0xcc004892f00a6) (w 0xe64109405180a2 0x9bc23140538d42 0xc54228856d00da 0x121c24782df0626)))) (q (q (q (w 0x18c334805301da 0xd2202cc0eb0042 0x1a92031c11b0386 0x6c24488111036) (w 0x18c14b811d09fe 0x1c5402c8a3101a2 0x18942d080330eea 0x3ac028892f08b2)) (q (w 0x2fa00dc03d0012 0x11401d814700aa 0x29c1e78a310e2a 0x79c08f81e3013e) (w 0x24bc22a80090036 0xec42f6401b80a2 0xf6350821300a6 0xb8418083130cd1))) (q (q (w 0x14e01e80ed090e 0x18943ba80d11121 0x6c0298a3108b2 0x14449780090066) (w 0xc2a00dc92f0e2a 0x82c4dd896500fe 0x3b40c484ab073e 0xfc01080b9013a)) (q (w 0x3ac07e808d007a 0x24bc019800900ba 0x8600d80fd00a2 0x3f4010805300b9) (w 0xcc004892f0036 0x13c025401b80a2 0x8629c892f0a7a 0x142c24780ef0655))))) (q (q (q (q (w 0xe4422e85770082 0x1474074403d801e 0x30419e80cd06e2 0xfe49784110826) (w 0x49402d80b5020d 0x147420a898f000a 0x21140da83170aca 0x24bc1b6803f087a)) (q (w 0x8429c80f302ee 0x210403684da800b 0x14e403581250176 0xaec01b81d4807f) (w 0x6d401f8117016a 0xfec03b8094806f 0x210201bc1b5006e 0xfe035826f14c2))) (q (q (w 0x78c22a80550d35 0xdc0b6803f0e2a 0x10f421c8845036a 0x24bc0028487091e) (w 0xf4518802102ee 0x24019801b0a72 0xdb44818692800b 0x3e00784871462)) (q (w 0x149c04a86ef00cd 0x3cc07e800f0812 0x6c00280c30a72 0x24bc38a80090066) (w 0x3940af83b6800b 0x24bc00f87ad0c96 0x59c09f400f8a72 0x7e08d81b5052e)))) (q (q (q (w 0x1afa010c0e90bd9 0x8428e81b5003e 0x424584870426 0x861ec86ae803f) (w 0x2fc04d881b0dea 0x11422c81470b42 0x5dc00f8a310076 0x14007892f0a72)) (q (w 0x1c5400480330036 0x2a0c181400f925e 0x121c1e8885502ce 0x12ac00080b90916) (w 0x1c5407e8045004e 0x6c4978005001e 0xd2000c0090066 0x160a8848b086e))) (q (q (w 0x24000892f0315 0x3e42587ae8003 0x94c13089d70ad5 0x6e09082970f42) (w 0xdcc0f1801d100d 0x10c048898f0152 0x2c40988009024a 0xb404c401d8002)) (q (w 0x93c18188af062a 0x15ac01880dd07a2 0xa5c3d0825304c2 0x4c400e8431022e) (w 0x2200ec001001a 0x1aba00fc125018e 0x794128402783a6 0x3d40f681c1048e))))))))) (q (q (q (q (q (q (w 0x4944c7806b0002 0xe740d4402d925e 0x49400f802d000e 0x24bc00e825b0002) (w 0x98401386d0800f 0x45c14b80050f42 0x24bc00480070862 0x17c0348122800b)) (q (w 0x7612487a0800f 0x740f488110bbd 0xa5c42088af0e2a 0x1c08d81a10006) (w 0x1ac49780010012 0x242401080568007 0x3843f780b304a6 0x11542f7800d0012))) (q (q (w 0x3d2003c001125e 0x49403580070056 0x2aa003c0010006 0x1c09181c70d06) (w 0xc497825b0002 0x1fbc0248376800f 0x11b41e280e706ca 0xdec0a28141019e)) (q (w 0x13dc31281191122 0xadc3e0873b08b2 0x7200fc4570cc2 0x96c050801f00e2) (w 0x69c00e4021852e 0x22c1a980f50232 0x2408d82970042 0x13dc31285a10f82)))) (q (q (q (w 0x1a8a010c00108b2 0x5c3d9402785ba 0x1e8412980b30172 0x1164312825b0142) (w 0x1d5412240178002 0x1fbc00b82a31242 0x1cec22c85a10e2a 0x28422b8661056e)) (q (w 0x5e497825b0002 0x1f0408c8353003d 0x116427b86250b42 0x1c0108714803f) (w 0x8649780050006 0x7b400c8551002d 0x1f0400f80210322 0xc00380a10e2a))) (q (q (w 0x96c004806b024a 0xe0028001125e 0x534003c06f0569 0x94c12780b90e2a) (w 0xa5c22a883f0f42 0x4740128008802f 0x64445780170033 0x240118117023e)) (q (w 0x5e49780010006 0x15ac01880dd0179 0x1e82010c25304c2 0x4a4010802580c2) (w 0x6f4218800d0036 0x6641ab87ee801b 0x45c14b81bd115e 0x1dc1fd81ec8037))))) (q (q (q (q (w 0x78c013801b056a 0x5c00687c1023e 0x6f421884570cc2 0x449780050006) (w 0x189444887b28007 0x92c22c80b90192 0x6440e782670222 0x24bc035802f1082)) (q (w 0x47a002c001008e 0x22006c0230322 0x9200bc92f0316 0x5c08f806504a6) (w 0x11c00281bd001a 0xe00080090006 0x24bc4ec84d909e9 0x24001814300d6))) (q (q (w 0x2a44f98958801b 0x274c0ba84aa8037 0x942010c0fd0172 0x49438a802100e2) (w 0xc49780010202 0x942006c00d0012 0x69c00984ab0172 0x3f400480cb01ea)) (q (w 0x438a80030202 0x2941e74021925e 0x2bc00d80f50486 0x40409280010152) (w 0xa941ab401b8006 0x69c128402580ae 0x1fbc012811301ea 0x6c00f84ab0172)))) (q (q (q (w 0x1c5401087c10fda 0xc08080fd0012 0x6e006892f0002 0x6c0d480a30355) (w 0x24bc12d8001001a 0x2562006c003024a 0xa5c1628253039a 0x11542f7800d022a)) (q (w 0xc06180cb0002 0x17c08584dc8037 0x29540a8801a803f 0xc0048023003e) (w 0x7200dc001125e 0x6c41c88af0032 0x45414b8075023a 0x24bc0068003003e))) (q (q (w 0x6600480010046 0x94c05c84ab1181 0x1014335819f02b2 0x6c45781948037) (w 0x5e42a2852908be 0x8c00c81230a46 0xc07e825b0012 0x664978001001a)) (q (w 0x94c38a88490955 0x6e22a85ef058a 0x3f400d82970229 0x4497800d0006) (w 0x23c01c84ae8037 0x22409e8a010306 0x5444978001025e 0x454001810d0226)))))) (q (q (q (w 0x6c46f815500ae 0x52a00dc019001a 0x1e22c85a1000e 0x2f43e0800f0f65) (w 0x1ec0f680c3021a 0x3407e84ab0172 0x6c38a80030252 0x3e000892f0032)) (q (w 0x134073858f0fdd 0x1c5400781190026 0x115c330801b03c6 0x24bc00180fd0012) (w 0x1a0c041400f8032 0x400c800f0246 0x36006892f04b6 0xa441b4005800a))) (q (q (w 0x1414b87150f42 0x4544978001001a 0x1a007c017000a 0x19411f8715002e) (w 0x3c09181910046 0xc07e892f000a 0x400680470012 0xe005800188d2)) (w 0x2002c0110001 0x14001818d002a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h31 h32 h39 h53 h55 h56 h59 h61 h79 h95 h108 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1273,(R Z2299 u61 61),Z3651⟩,⟨Z401,(R (R Z1473 u31 31) u61 61),(R Z2458 u64 64),Z3880⟩,⟨Z621,Z1792,(R u56 Z2871 56),(R Z3964 u79 79)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2083,(R (R Z3224 u125 125) u128 128),Z4056⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1322 82),Z2335,Z3718⟩,⟨(R u65 Z447 65),(R u32 Z1512 32),(R u34 (R u18 Z2551 18) 34),(R Z3905 u8 8)⟩,⟨(R Z665 u79 79),(R u39 Z1867 39),(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨Z949,Z2117,Z3337,Z4098⟩⟩,⟨⟨(R Z190 u66 66),Z1370,Z2362,Z3763⟩,⟨Z518,(R u32 (R u24 Z1620 24) 32),Z2630,Z3924⟩,⟨Z725,(R u98 Z1937 98),Z2995,Z4014⟩,⟨Z1051,Z2179,Z3496,(R Z4128 u53 53)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1413 32),Z2381,Z3837⟩,⟨Z558,(R u98 Z1736 98),(R u119 Z2739 119),Z3944⟩,⟨(R u32 Z793 32),(R u56 (R u39 Z2014 39) 56),(R (R Z3096 u59 59) u64 64),(R Z4033 u23 23)⟩,⟨(R (R Z1176 u88 88) u95 95),Z2231,Z3596,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1282,Z2309,Z3668⟩,⟨(R Z405 u88 88),Z1490,(R (R Z2483 u108 108) u111 111),Z3884⟩,⟨Z631,(R u34 Z1801 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3970 u79 79)⟩,⟨(R u82 Z906 82),Z2093,(R Z3228 u125 125),Z4063⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1329 82),Z2341,Z3726⟩,⟨Z455,Z1532,(R u98 (R u82 Z2577 82) 98),(R Z3910 u8 8)⟩,⟨Z671,Z1898,Z2965,Z3992⟩,⟨Z961,(R u34 Z2131 34),Z3445,Z4114⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1389 u95 95) u123 123),Z2367,Z3774⟩,⟨Z525,(R u34 (R u1 Z1666 1) 34),(R u56 Z2652 56),Z3930⟩,⟨(R Z747 u31 31),(R u98 Z1948 98),Z3004,(R Z4018 u23 23)⟩,⟨Z1064,(R Z2196 u59 59),Z3517,Z4135⟩⟩,⟨⟨Z287,Z1428,(R u63 (R u39 Z2390 39) 63),Z3854⟩,⟨Z571,(R u98 (R Z1745 u66 66) 98),(R (R Z2778 u22 22) u53 53),Z3950⟩,⟨Z818,(R u56 Z2025 56),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4039⟩,⟨Z1242,Z2236,Z3616,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3684⟩,⟨(R u1 Z421 1),(R (R Z1497 u95 95) u125 125),(R (R Z2487 u108 108) u128 128),(R Z3896 u8 8)⟩,⟨Z643,(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61),(R Z3974 u79 79)⟩,⟨(R u82 Z912 82),Z2102,Z3319,Z4083⟩⟩,⟨⟨(R u65 Z129 65),Z1343,Z2345,Z3741⟩,⟨Z497,Z1536,Z2597,(R Z3916 u8 8)⟩,⟨Z707,Z1905,Z2971,Z3998⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3463,Z4118⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1393 u95 95) u123 123),Z2371,Z3791⟩,⟨Z531,(R u98 (R u65 Z1692 65) 98),Z2682,(R Z3935 u53 53)⟩,⟨Z777,(R u39 Z1965 39),Z3017,(R Z4024 u23 23)⟩,⟨(R u82 Z1107 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3559,Z4141⟩⟩,⟨⟨(R u39 Z315 39),Z1440,(R u63 Z2398 63),Z3861⟩,⟨Z612,Z1754,Z2799,Z3954⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2060 u103 103) u120 120),Z3194,Z4043⟩,⟨Z1254,Z2242,Z3620,Z4165⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1303 18),Z2330,Z3703⟩,⟨(R u65 Z440 65),(R u32 Z1501 32),Z2525,(R (R Z3900 u8 8) u23 23)⟩,⟨Z653,(R u98 Z1838 98),Z2946,(R Z3979 u79 79)⟩,⟨Z937,Z2111,Z3327,Z4091⟩⟩,⟨⟨Z175,(R (R Z1364 u31 31) u59 59),Z2357,Z3758⟩,⟨Z512,(R Z1548 u96 96),(R (R Z2619 u55 55) u59 59),Z3920⟩,⟨Z719,(R u34 Z1918 34),Z2990,Z4006⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),Z3489,Z4124⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1401 32),Z2377,Z3826⟩,⟨Z546,(R u34 (R Z1729 u2 2) 34),(R u119 Z2727 119),(R Z3940 u79 79)⟩,⟨(R u32 Z783 32),(R (R u39 Z1983 39) u55 55),Z3091,(R Z4028 u23 23)⟩,⟨(R u82 Z1121 82),Z2227,Z3582,Z4147⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1453,Z2435,Z3873⟩,⟨(R Z616 u108 108),(R u39 Z1765 39),(R u127 (R u119 Z2843 119) 127),Z3960⟩,⟨(R u82 (R u65 Z859 65) 82),Z2070,(R (R Z3199 u61 61) u64 64),Z4049⟩,⟨Z1264,Z2281,Z3637,Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1274,(R Z2300 u61 61),Z3661⟩,⟨(R Z402 u88 88),Z1478,(R Z2459 u64 64),Z3881⟩,⟨Z622,(R Z1795 u103 103),(R u56 (R u24 Z2872 24) 56),(R Z3965 u79 79)⟩,⟨(R u82 Z901 82),Z2086,(R (R Z3225 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1323 82),Z2336,Z3719⟩,⟨(R u65 Z449 65),(R u32 Z1513 32),(R u34 (R u18 Z2557 18) 34),(R Z3907 u8 8)⟩,⟨(R Z666 u79 79),(R Z1877 u53 53),(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨Z951,(R u34 Z2119 34),Z3339,Z4099⟩⟩,⟨⟨(R Z191 u66 66),Z1375,Z2363,Z3769⟩,⟨Z519,(R u32 (R u24 Z1623 24) 32),(R u119 Z2633 119),Z3926⟩,⟨Z726,(R u98 Z1942 98),Z2997,Z4015⟩,⟨Z1057,(R Z2191 u59 59),Z3500,Z4131⟩⟩,⟨⟨Z244,(R Z1418 u20 20),(R u39 Z2384 39),Z3847⟩,⟨(R Z559 u79 79),(R u98 Z1737 98),(R Z2751 u125 125),Z3945⟩,⟨(R u32 Z796 32),(R u39 Z2016 39),Z3112,Z4034⟩,⟨Z1235,Z2232,Z3602,(R Z4153 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1285,Z2311,Z3670⟩,⟨Z406,(R Z1494 u95 95),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3885⟩,⟨Z632,(R u34 Z1810 34),Z2912,(R Z3971 u79 79)⟩,⟨(R u82 Z907 82),Z2094,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4064⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1331 82),Z2342,Z3733⟩,⟨Z486,Z1533,(R u98 (R u82 Z2583 82) 98),(R Z3911 u8 8)⟩,⟨Z694,(R Z1899 u103 103),Z2966,Z3995⟩,⟨Z963,(R u34 Z2132 34),Z3456,Z4115⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1390 u95 95) u123 123),Z2368,Z3784⟩,⟨Z528,(R u34 (R u1 Z1668 1) 34),(R u56 Z2653 56),Z3931⟩,⟨(R Z748 u31 31),(R u98 Z1949 98),Z3013,(R Z4020 u23 23)⟩,⟨Z1069,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3521,(R Z4136 u53 53)⟩⟩,⟨⟨Z288,Z1429,(R u63 Z2392 63),Z3858⟩,⟨Z593,Z1746,Z2787,Z3951⟩,⟨Z821,(R u56 Z2028 56),(R (R Z3121 u108 108) u123 123),Z4040⟩,⟨Z1247,Z2239,Z3617,(R Z4159 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3686⟩,⟨(R u1 Z423 1),(R Z1498 u125 125),Z2488,(R (R Z3897 u8 8) u79 79)⟩,⟨Z650,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),(R Z3975 u79 79)⟩,⟨(R u82 Z914 82),Z2103,Z3321,Z4084⟩⟩,⟨⟨Z172,Z1344,Z2351,Z3745⟩,⟨Z498,Z1545,Z2598,(R Z3917 u8 8)⟩,⟨Z713,(R u34 Z1906 34),Z2977,Z3999⟩,⟨(R u82 Z1000 82),(R u98 Z2152 98),Z3465,(R Z4119 u53 53)⟩⟩,⟨⟨(R u65 Z226 65),Z1394,Z2374,Z3810⟩,⟨Z536,(R u98 (R u65 Z1694 65) 98),Z2693,Z3937⟩,⟨Z778,(R u39 Z1971 39),Z3071,(R Z4025 u23 23)⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3560,Z4142⟩⟩,⟨⟨(R u39 Z318 39),(R Z1441 u96 96),(R u63 (R u39 Z2399 39) 63),Z3863⟩,⟨(R Z613 u108 108),Z1756,(R Z2800 u120 120),Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,Z3195,Z4044⟩,⟨Z1259,Z2243,Z3632,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1306 18),Z2331,Z3704⟩,⟨(R u65 Z441 65),(R u32 Z1503 32),Z2537,(R Z3901 u8 8)⟩,⟨Z654,(R u98 Z1841 98),Z2947,(R Z3980 u79 79)⟩,⟨(R (R Z938 u20 20) u23 23),Z2112,Z3328,Z4092⟩⟩,⟨⟨Z177,(R (R Z1366 u31 31) u59 59),Z2358,Z3759⟩,⟨Z513,(R Z1552 u96 96),(R (R Z2620 u55 55) u59 59),Z3921⟩,⟨Z720,(R u34 Z1922 34),Z2991,(R Z4007 u53 53)⟩,⟨(R Z1021 u88 88),Z2170,Z3491,Z4125⟩⟩,⟨⟨(R u65 Z233 65),Z1404,Z2378,Z3829⟩,⟨Z547,(R u98 Z1730 98),(R u119 Z2730 119),Z3941⟩,⟨Z784,(R (R u39 Z1984 39) u55 55),(R (R Z3092 u59 59) u64 64),(R (R Z4029 u23 23) u53 53)⟩,⟨(R Z1126 u88 88),Z2228,Z3589,Z4149⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1469 u31 31) u61 61),Z2446,Z3874⟩,⟨(R Z617 u108 108),Z1770,(R u127 (R u119 Z2847 119) 127),(R Z3961 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2076,(R (R Z3200 u61 61) u64 64),Z4052⟩,⟨Z1265,Z2285,Z3639,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1277,(R Z2302 u61 61),Z3663⟩,⟨(R Z403 u88 88),Z1479,(R Z2460 u64 64),Z3882⟩,⟨Z628,Z1799,(R u56 (R u24 Z2875 24) 56),(R Z3967 u79 79)⟩,⟨(R u82 Z902 82),Z2089,(R (R Z3226 u125 125) u128 128),Z4059⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1325 82),Z2337,Z3722⟩,⟨(R u65 Z450 65),(R u32 Z1516 32),(R u34 (R u18 Z2560 18) 34),(R Z3908 u8 8)⟩,⟨(R Z667 u79 79),Z1886,(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨Z952,(R u34 Z2125 34),Z3341,Z4100⟩⟩,⟨⟨Z194,Z1381,Z2364,Z3771⟩,⟨Z522,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2644 u123 123),Z3927⟩,⟨Z729,(R u98 Z1943 98),Z2998,Z4016⟩,⟨Z1058,(R Z2193 u59 59),Z3501,Z4132⟩⟩,⟨⟨Z275,Z1423,(R u63 Z2385 63),Z3848⟩,⟨(R Z560 u79 79),(R u98 Z1739 98),Z2753,Z3947⟩,⟨Z814,(R u56 (R u39 Z2017 39) 56),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4036⟩,⟨Z1236,Z2233,Z3613,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1286,(R (R Z2323 u111 111) u125 125),Z3680⟩,⟨(R u1 Z417 1),(R (R Z1495 u95 95) u125 125),(R (R Z2485 u111 111) u128 128),Z3886⟩,⟨Z633,(R u34 Z1811 34),Z2920,(R Z3972 u79 79)⟩,⟨(R u82 Z909 82),Z2096,Z3317,Z4081⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1332 82),Z2343,Z3735⟩,⟨Z488,Z1534,(R u98 (R u82 Z2586 82) 98),(R Z3912 u8 8)⟩,⟨Z695,(R Z1900 u103 103),Z2968,Z3996⟩,⟨Z966,(R u34 Z2134 34),Z3460,Z4116⟩⟩,⟨⟨(R u1 Z211 1),(R Z1391 u123 123),Z2369,Z3787⟩,⟨Z529,(R u34 (R u1 Z1669 1) 34),(R u56 Z2664 56),Z3932⟩,⟨(R Z749 u31 31),(R u98 Z1950 98),Z3015,(R Z4021 u23 23)⟩,⟨Z1070,(R (R Z2218 u108 108) u111 111),Z3524,Z4139⟩⟩,⟨⟨(R Z298 u66 66),Z1430,(R u63 Z2394 63),Z3859⟩,⟨Z594,(R u39 Z1751 39),Z2788,Z3952⟩,⟨(R (R Z824 u79 79) u96 96),Z2052,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4041⟩,⟨Z1248,Z2240,Z3618,(R Z4160 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1299 18),(R (R Z2328 u111 111) u125 125),Z3688⟩,⟨(R u1 Z424 1),(R (R Z1499 u95 95) u125 125),(R Z2511 u53 53),(R Z3898 u8 8)⟩,⟨Z651,(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61),(R (R Z3976 u53 53) u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2106,Z3324,Z4086⟩⟩,⟨⟨Z173,Z1355,Z2354,Z3749⟩,⟨(R Z509 u66 66),Z1546,(R (R Z2615 u55 55) u59 59),Z3918⟩,⟨Z716,(R u34 Z1910 34),Z2978,Z4000⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3467,Z4122⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1395 32),Z2375,Z3813⟩,⟨Z541,(R u98 (R u65 Z1695 65) 98),(R Z2694 u120 120),Z3938⟩,⟨(R u32 Z780 32),(R (R u39 Z1979 39) u55 55),Z3085,(R Z4026 u23 23)⟩,⟨(R u82 Z1119 82),Z2224,Z3575,(R Z4143 u53 53)⟩⟩,⟨⟨Z329,(R Z1446 u96 96),(R u63 Z2401 63),Z3866⟩,⟨(R Z614 u108 108),(R u39 Z1763 39),(R Z2802 u120 120),(R Z3956 u53 53)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2065,Z3197,(R Z4045 u53 53)⟩,⟨Z1260,Z2247,Z3633,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1316 82),Z2332,Z3706⟩,⟨(R u65 Z443 65),(R u32 Z1504 32),Z2538,(R Z3902 u8 8)⟩,⟨Z663,Z1852,Z2948,(R Z3981 u23 23)⟩,⟨(R (R Z940 u20 20) u23 23),Z2114,Z3333,(R Z4093 u53 53)⟩⟩,⟨⟨Z184,(R (R Z1367 u31 31) u59 59),Z2359,Z3760⟩,⟨Z516,(R u32 (R u24 Z1617 24) 32),Z2623,(R Z3922 u23 23)⟩,⟨Z721,(R u98 Z1932 98),Z2992,(R Z4008 u53 53)⟩,⟨Z1023,Z2172,Z3493,Z4126⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1406 32),Z2379,Z3830⟩,⟨Z548,(R u98 Z1732 98),Z2732,Z3942⟩,⟨(R u32 Z787 32),Z2011,(R (R Z3093 u59 59) u64 64),(R Z4031 u23 23)⟩,⟨(R u119 Z1168 119),Z2229,Z3591,Z4150⟩⟩,⟨⟨Z388,(R (R Z1470 u31 31) u61 61),Z2448,Z3875⟩,⟨Z618,Z1780,(R u127 (R u119 Z2850 119) 127),(R Z3962 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2077,(R (R Z3201 u61 61) u64 64),Z4054⟩,⟨Z1267,Z2294,Z3641,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1280,Z2307,Z3665⟩,⟨(R Z404 u88 88),Z1481,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3883⟩,⟨Z630,(R u34 Z1800 34),(R u56 (R u24 Z2878 24) 56),(R Z3968 u79 79)⟩,⟨(R u82 Z903 82),Z2091,(R (R Z3227 u125 125) u128 128),(R Z4060 u53 53)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1328 82),Z2339,Z3724⟩,⟨(R u65 Z452 65),(R Z1525 u22 22),(R u34 (R u18 Z2561 18) 34),(R Z3909 u8 8)⟩,⟨(R Z668 u79 79),Z1887,(R (R Z2964 u123 123) u125 125),Z3986⟩,⟨Z960,(R u34 Z2128 34),Z3424,Z4102⟩⟩,⟨⟨(R u1 Z205 1),(R Z1388 u95 95),Z2365,Z3773⟩,⟨Z524,(R u34 (R u1 Z1663 1) 34),Z2647,Z3929⟩,⟨Z735,(R u98 Z1944 98),Z3003,(R Z4017 u23 23)⟩,⟨Z1063,(R Z2195 u59 59),Z3505,Z4133⟩⟩,⟨⟨Z276,Z1424,(R u63 Z2388 63),Z3849⟩,⟨Z565,(R u98 Z1742 98),(R u56 Z2767 56),Z3948⟩,⟨Z816,(R u56 (R u39 Z2019 39) 56),(R (R Z3119 u123 123) u128 128),Z4037⟩,⟨Z1239,Z2235,Z3614,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1288,(R Z2324 u111 111),Z3683⟩,⟨(R u1 Z420 1),(R (R Z1496 u95 95) u125 125),(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z3895 u8 8)⟩,⟨Z634,(R u34 Z1813 34),Z2922,(R Z3973 u79 79)⟩,⟨(R u82 Z910 82),Z2097,Z3318,Z4082⟩⟩,⟨⟨(R u65 Z128 65),Z1341,Z2344,Z3739⟩,⟨Z489,Z1535,(R u98 (R u82 Z2587 82) 98),(R (R Z3913 u8 8) u53 53)⟩,⟨Z703,(R Z1901 u103 103),Z2969,Z3997⟩,⟨Z967,(R u98 Z2148 98),Z3462,Z4117⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1392 u95 95) u123 123),Z2370,Z3789⟩,⟨Z530,(R u98 (R u65 Z1689 65) 98),Z2681,Z3934⟩,⟨(R Z750 u31 31),(R u39 Z1962 39),Z3016,(R Z4023 u23 23)⟩,⟨Z1072,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3553,Z4140⟩⟩,⟨⟨Z300,Z1436,(R u63 (R u39 Z2396 39) 63),Z3860⟩,⟨Z597,(R u39 Z1752 39),Z2789,Z3953⟩,⟨(R (R Z826 u79 79) u96 96),Z2055,Z3177,Z4042⟩,⟨Z1251,Z2241,Z3619,(R Z4161 u53 53)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z1302 18),Z2329,Z3697⟩,⟨(R u1 Z426 1),Z1500,(R Z2513 u53 53),(R Z3899 u8 8)⟩,⟨Z652,(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),(R Z3978 u79 79)⟩,⟨Z917,Z2109,Z3325,Z4090⟩⟩,⟨⟨Z174,(R (R Z1363 u31 31) u59 59),Z2356,Z3756⟩,⟨(R Z510 u66 66),(R Z1547 u96 96),(R (R Z2616 u55 55) u59 59),(R Z3919 u79 79)⟩,⟨Z718,(R u34 Z1916 34),Z2989,Z4005⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3488,Z4123⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1400 32),Z2376,Z3823⟩,⟨Z542,(R u34 Z1719 34),(R Z2696 u120 120),Z3939⟩,⟨Z781,(R (R u39 Z1982 39) u55 55),Z3087,(R Z4027 u23 23)⟩,⟨(R u82 Z1120 82),Z2226,Z3579,(R Z4144 u53 53)⟩⟩,⟨⟨Z332,Z1447,(R u63 (R u39 Z2402 39) 63),Z3868⟩,⟨(R Z615 u108 108),(R u39 Z1764 39),(R Z2805 u120 120),Z3959⟩,⟨(R u18 (R u1 Z840 1) 18),Z2067,(R (R Z3198 u61 61) u64 64),Z4048⟩,⟨Z1262,Z2276,Z3635,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1319 82),Z2333,Z3716⟩,⟨(R u65 Z446 65),Z1510,Z2539,(R Z3904 u8 8)⟩,⟨Z664,(R u39 Z1854 39),Z2958,(R Z3982 u23 23)⟩,⟨Z948,Z2115,Z3335,(R Z4094 u53 53)⟩⟩,⟨⟨Z185,Z1369,Z2361,Z3762⟩,⟨Z517,(R u32 Z1618 32),(R u119 Z2626 119),Z3923⟩,⟨Z722,(R u98 Z1936 98),Z2994,Z4013⟩,⟨(R (R (R Z1046 u22 22) u23 23) u53 53),Z2174,Z3495,Z4127⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1407 32),Z2380,Z3835⟩,⟨Z554,(R u98 Z1735 98),Z2736,(R Z3943 u23 23)⟩,⟨(R u32 Z789 32),(R u39 Z2013 39),(R (R Z3094 u59 59) u64 64),(R Z4032 u23 23)⟩,⟨(R u119 Z1171 119),Z2230,Z3595,Z4151⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z1471 u31 31) u61 61),(R Z2456 u64 64),Z3879⟩,⟨Z620,Z1781,(R (R u119 (R Z2855 u103 103) 119) u120 120),(R (R Z3963 u23 23) u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2080,Z3222,Z4055⟩,⟨Z1268,(R Z2297 u61 61),Z3644,Z1268⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
