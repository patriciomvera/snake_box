import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2451796 : Store4 := (node (node (node (node (node (lf 155655) (lf 7315234859) (lf 9076798002144061571222) (lf 3162419)) (node (lf 95667176464522) (lf 66524816023593) (lf 139103053766813) (lf 3506547)) (node (lf 1269787) (lf 680003) (lf 129758144512202) (lf 12214255646)) (node (lf 106113677893777) (lf 5302214671) (lf 1693419988130267192) (lf 133053792796736))) (node (node (lf 2617434119) (lf 62126769446953) (lf 119311441764505) (lf 3350935)) (node (lf 3422773267) (lf 1531963) (lf 53332555800609) (lf 3383707)) (node (lf 120409073868947) (lf 14430052551) (lf 876623) (lf 12483584058)) (node (lf 10773348927599370633250) (lf 1728595) (lf 139104597410012) (lf 14362214486))) (node (node (lf 1138699) (lf 1089973376418857106) (lf 1558296054712647706) (lf 3162451)) (node (lf 117108257235091) (lf 33539064504349) (lf 1859683) (lf 85772107743256)) (node (lf 8117288054694580748428) (lf 14564270217) (lf 134706483716275) (lf 1425520)) (node (lf 11745419399) (lf 133605361344659) (lf 3514795) (lf 15705350250))) (node (node (lf 13624500363) (lf 828762948696850582) (lf 53332555817045) (lf 3408225)) (node (lf 118209782145171) (lf 864795044787617948) (lf 135255501324486) (lf 138548666662936)) (node (lf 53328528793625) (lf 5436448781) (lf 1117027414004498644) (lf 117660227125306)) (node (lf 1400875) (lf 14832836821) (lf 3440927) (lf 136355683172466)))) (node (node (node (lf 1335431) (lf 11611234445) (lf 53332287348821) (lf 3424567)) (node (lf 88520417992841) (lf 136902151184567) (lf 123709890863261) (lf 3252619)) (node (lf 50029859676187) (lf 1679561) (lf 129207784521898) (lf 14362001438)) (node (lf 123705863905425) (lf 53331750412365) (lf 1121531563521933528) (lf 917571))) (node (node (lf 13355835527) (lf 63225610018867) (lf 136903762043081) (lf 3506497)) (node (lf 10403094675) (lf 1414163272302936090) (lf 1585320401054597152) (lf 10939924496)) (node (lf 981886983818403978) (lf 5436416071) (lf 7584161873) (lf 14630469667)) (node (lf 1876141) (lf 63228026216531) (lf 1139544861982818492) (lf 15369715802))) (node (node (lf 5033287691) (lf 7852204085) (lf 122610379350219) (lf 3408215)) (node (lf 17044108140563) (lf 68723839311901) (lf 827491) (lf 100065759117336)) (node (lf 8117414157133615890572) (lf 58829979639883) (lf 1099011914909499570) (lf 117659958689846)) (node (lf 3288670247) (lf 1089990970954113170) (lf 3178773) (lf 16242221170))) (node (node (lf 918828891648401546) (lf 1107986125593821334) (lf 68725718605901) (lf 3539297)) (node (lf 1253401) (lf 1441187618913452080) (lf 1908841) (lf 102265050841116)) (node (lf 18143888220177) (lf 15906480331) (lf 2040055) (lf 15369453626)) (node (lf 129204361732267) (lf 16443416725) (lf 3195173) (lf 129204361732267)))) (node (node (node (lf 89070240874630) (lf 15906218125) (lf 53332287348761) (lf 3211577)) (node (lf 7674566190327676371080) (lf 106115288604825) (lf 9298167940976811344076) (lf 3506553)) (node (lf 50029859659787) (lf 1876173) (lf 139104127639757) (lf 15704342558)) (node (lf 352291) (lf 62127843434513) (lf 2072701) (lf 827470))) (node (node (lf 84122371432583) (lf 92487031301390908245950482) (lf 123709622493337) (lf 3227973)) (node (lf 12013723795) (lf 103366643826842) (lf 123710025179345) (lf 9664315408)) (node (lf 85837127537679366701088780) (lf 14027399367) (lf 1990771) (lf 15704809578)) (node (lf 100617059377319) (lf 102158438020455122562727954) (lf 3187075) (lf 136354072559706))) (node (node (lf 10403029131) (lf 1396146674501828630) (lf 122610245066907) (lf 3359067)) (node (lf 30238650327059) (lf 139101174472891) (lf 1876195) (lf 117657945423896)) (node (lf 1288046537603203086) (lf 129206375243915) (lf 68727329415253) (lf 15369420854)) (node (lf 7046832169) (lf 6241853525) (lf 3522841) (lf 16913309820))) (node (node (lf 17043571204103) (lf 35737953558569) (lf 68725987057693) (lf 3309929)) (node (lf 84628054252200188107210760) (lf 106115557171361) (lf 136904835670185) (lf 123155772080156)) (node (lf 53328528777233) (lf 15906611405) (lf 16577880279) (lf 136351925076026)) (node (lf 129205167055019) (lf 1540279456911474710) (lf 3162407) (lf 129205167055019)))) (node (node (node (lf 4764803079) (lf 96218677297294) (lf 66526963769417) (lf 3391803)) (node (lf 1204243) (lf 864792845495894168) (lf 15101321431) (lf 3375485)) (node (lf 120407060603027) (lf 47834058006599) (lf 1067481769849749676) (lf 16912449566)) (node (lf 1400995) (lf 123709085556881) (lf 1711436585126035516) (lf 16241279054))) (node (node (lf 110512261177481) (lf 133603213598867) (lf 136904298930329) (lf 3211591)) (node (lf 14161436819) (lf 35738222026805) (lf 1013431976714764448) (lf 128652524994576)) (node (lf 121506572230805) (lf 14564335817) (lf 1666395641519685682) (lf 16241680498)) (node (lf 12282306727) (lf 120410819158163) (lf 3293443) (lf 15033303136))) (node (node (lf 11476787339) (lf 101717107957911) (lf 999920078253801626) (lf 3539291)) (node (lf 100615582834835) (lf 106115557073053) (lf 15638225063) (lf 128653061865496)) (node (lf 35736342749213) (lf 1679437) (lf 139104933028083) (lf 136351656640566)) (node (lf 12416524425) (lf 14564368595) (lf 3490077) (lf 138554169589866))) (node (node (lf 9961593089371192508422) (lf 66524279136281) (lf 139103322218715) (lf 3285391)) (node (lf 7969822190145161576596) (lf 12953551008) (lf 7181459499) (lf 133051376877596)) (node (lf 53330676293649) (lf 5436465223) (lf 16577650871) (lf 123158187999296)) (node (lf 8633913990596238000266) (lf 122610110881991) (lf 3244331) (lf 8633913990596238000266))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094042157) (lf 9076798002144061472918) (lf 3326259)) (node (lf 95667176464518) (lf 66524816023577) (lf 139103322218709) (lf 3539315)) (node (lf 17044376608787) (lf 811075) (lf 129758144512170) (lf 12482723870)) (node (lf 123705863938193) (lf 5302181903) (lf 1693419988130136120) (lf 136352327729216))) (node (node (lf 4765048839) (lf 62126769446929) (lf 123709622509769) (lf 3375425)) (node (lf 5570256915) (lf 33539064487979) (lf 1585320401323098192) (lf 83572547584016)) (node (lf 120409073868939) (lf 14430036103) (lf 7584194665) (lf 12886237248)) (node (lf 1417379) (lf 50033618231379) (lf 139104597409980) (lf 136353804124246))) (node (node (lf 1006739467) (lf 7852171315) (lf 1558296054712582170) (lf 3277139)) (node (lf 117108525703317) (lf 33539064438813) (lf 13060772240729089523746) (lf 10200793112)) (node (lf 8117414157133615939732) (lf 15638012041) (lf 1108019665061036242) (lf 102266795671606)) (node (lf 12282290311) (lf 981902380739747986) (lf 3547567) (lf 917605))) (node (node (lf 15944059559947) (lf 1107986675685277862) (lf 53332555817037) (lf 3440993)) (node (lf 118209782145159) (lf 1135012671898730668) (lf 135255501324454) (lf 10469228572)) (node (lf 35736342749201) (lf 7315496973) (lf 1135041812513980628) (lf 119859250413626)) (node (lf 10994736873683535806474) (lf 16443449557) (lf 3490079) (lf 10994736873683535806474)))) (node (node (node (lf 1204363) (lf 15906218155) (lf 48934106603545) (lf 3506487)) (node (lf 114908697059465) (lf 101717107875993) (lf 139103322218653) (lf 3375481)) (node (lf 50031738724379) (lf 1745097) (lf 1941613) (lf 14630469662)) (node (lf 123708011454617) (lf 53331750412361) (lf 1121531563521933496) (lf 14362001486))) (node (node (lf 11208417415) (lf 63225878454323) (lf 119311441666201) (lf 3522881)) (node (lf 12013707411) (lf 1414162721943142426) (lf 123710025212121) (lf 100065222246416)) (node (lf 981886983751221386) (lf 5973286983) (lf 7584161841) (lf 14631067738)) (node (lf 125355869667490) (lf 50033618214931) (lf 2023647) (lf 128657491050586))) (node (node (lf 2885902347) (lf 4094074901) (lf 121510733439179) (lf 3424599)) (node (lf 30238650343447) (lf 68723570745373) (lf 860261) (lf 102264782405656)) (node (lf 1288047087694594070) (lf 50033081278475) (lf 1108019114164240562) (lf 119858981978166)) (node (lf 3825541159) (lf 5973385299) (lf 3277077) (lf 16643981413))) (node (node (lf 918828892453707914) (lf 1515577) (lf 68725718605853) (lf 3162467)) (node (lf 31338296188951) (lf 1441187618913452064) (lf 13282160193960214593576) (lf 105563585773596)) (node (lf 35736342732825) (lf 14832771277) (lf 16712130775) (lf 128655343566906)) (node (lf 102815948431499) (lf 9003002018649834406036) (lf 3227941) (lf 102815948431499)))) (node (node (node (lf 1105927) (lf 11745444006) (lf 48934106505241) (lf 3309881)) (node (lf 936836693155233932) (lf 136902151184553) (lf 8265136760400524181660) (lf 3539321)) (node (lf 50031738740763) (lf 1876181) (lf 139104127639725) (lf 917534)) (node (lf 417827) (lf 53331750395921) (lf 1711436585663037532) (lf 1876046))) (node (node (lf 110511187370119) (lf 102816619585683) (lf 136903762026649) (lf 3260741)) (node (lf 14161207443) (lf 103366643761306) (lf 123710025179297) (lf 119856431841296)) (node (lf 85837127663781805736280084) (lf 14564270279) (lf 64329148424243) (lf 917539)) (node (lf 96218610196615) (lf 120410953392339) (lf 3195139) (lf 138553095848026))) (node (node (lf 11476770955) (lf 1396146674501730326) (lf 122610245001371) (lf 3391835)) (node (lf 47830836371475) (lf 103916399599773) (lf 1908965) (lf 119856968712216)) (node (lf 1318945) (lf 129207314768011) (lf 112434528969722038816768052) (lf 128655075131446)) (node (lf 7046897705) (lf 7852466261) (lf 3244315) (lf 15704391786))) (node (node (lf 43432789811215) (lf 35737953558553) (lf 105181121531399715324264476) (lf 3342697)) (node (lf 119309428007049) (lf 106115490054304) (lf 1117020815994978472) (lf 15369207836)) (node (lf 53330676293661) (lf 15906480269) (lf 16577880247) (lf 138550948364346)) (node (lf 129204361715851) (lf 1540279456911376406) (lf 3211559) (lf 129204361715851)))) (node (node (node (lf 1543626759) (lf 35737416605713) (lf 66526963769369) (lf 3440955)) (node (lf 1543675923) (lf 1116998273120780456) (lf 14967070935) (lf 3391869)) (node (lf 102814874558603) (lf 43435608825863) (lf 1135037413527748780) (lf 12214255651)) (node (lf 1466531) (lf 123709085524113) (lf 139104664527069) (lf 16643981390))) (node (node (lf 110512261243017) (lf 837769598262853778) (lf 136903761928345) (lf 3162443)) (node (lf 1220629) (lf 35738222026797) (lf 1013431976714698912) (lf 9664593936)) (node (lf 121508719763613) (lf 15638077641) (lf 1666395090623021106) (lf 16912449571)) (node (lf 11342766215) (lf 133605361377491) (lf 3326211) (lf 136354475212896))) (node (node (lf 13624270987) (lf 135802102669491) (lf 990912328639266970) (lf 3244381)) (node (lf 118207768879251) (lf 139101174472877) (lf 15637995687) (lf 10201464856)) (node (lf 53328528793629) (lf 5436448843) (lf 136905641320661) (lf 138550679928886)) (node (lf 15637881001) (lf 14832804051) (lf 3522845) (lf 16241279088))) (node (node (lf 96216999387275) (lf 35737953542169) (lf 123709890977949) (lf 3359091)) (node (lf 7969822186296669536392) (lf 12953518240) (lf 7181262891) (lf 136349911810076)) (node (lf 88521223381137) (lf 44535523106831) (lf 2039929) (lf 15369502784)) (node (lf 1417261) (lf 122609976631495) (lf 3326251) (lf 1417261))))) (node (node (node (node (lf 1138823) (lf 7315267629) (lf 9076798001593970114710) (lf 3359031)) (node (lf 44533509398543) (lf 94300641436780481642561560) (lf 123709890928797) (lf 3309941)) (node (lf 17044376608779) (lf 696393) (lf 129758144315562) (lf 12885426206)) (node (lf 123708011454621) (lf 12322785372643846045710) (lf 1693419987324829752) (lf 138551351017536))) (node (node (lf 10134610055) (lf 11216124826914660876304) (lf 136904298930391) (lf 3408193)) (node (lf 5570453523) (lf 1414163272303001642) (lf 1585320401323098144) (lf 85771570872336)) (node (lf 981870491076804746) (lf 117661167575174) (lf 7584194641) (lf 639011)) (node (lf 1417385) (lf 63227757764691) (lf 139104597278908) (lf 123159932829786))) (node (node (lf 1812062219) (lf 4094107701) (lf 1558295504352788506) (lf 3342675)) (node (lf 116558702747794) (lf 68723570860061) (lf 16309379299) (lf 10939990040)) (node (lf 8117414157133615939724) (lf 1663051) (lf 1108019665061036210) (lf 105565330604086)) (node (lf 6715398561535624495238) (lf 1089988771796639890) (lf 3383707) (lf 1876080))) (node (node (lf 95118293082253) (lf 1107986675685277846) (lf 68725987057755) (lf 3490145)) (node (lf 963853893275631750) (lf 1135011022429847708) (lf 135255501095078) (lf 10940022812)) (node (lf 53328528793617) (lf 14027432139) (lf 1135043461982748884) (lf 123157785346106)) (node (lf 102816082665643) (lf 16443482325) (lf 3522847) (lf 102816082665643)))) (node (node (node (lf 1335435) (lf 12684992653) (lf 53332287348809) (lf 3522871)) (node (lf 114908697043081) (lf 136901614297257) (lf 139103053717661) (lf 3424633)) (node (lf 32437673615379) (lf 1876169) (lf 68727060930667) (lf 15033171998)) (node (lf 123708011454609) (lf 62128917192783) (lf 1121531563521802424) (lf 14630469710))) (node (node (lf 13355901063) (lf 63225878470707) (lf 136903762043033) (lf 3547567)) (node (lf 14161191059) (lf 103916399648939) (lf 123710025212113) (lf 102264245534736)) (node (lf 1286173) (lf 5973352521) (lf 7583965233) (lf 15033720928)) (node (lf 1368103) (lf 63227757748243) (lf 2015454) (lf 14630649946))) (node (node (lf 5033517067) (lf 1499191) (lf 121510733439131) (lf 3490135)) (node (lf 47830836387863) (lf 106115557187757) (lf 893029) (lf 105563317338136)) (node (lf 1288047087694594062) (lf 99740291179273090748661770) (lf 2007157) (lf 123157516910646)) (node (lf 3825606697) (lf 6241820755) (lf 3326229) (lf 16644874360))) (node (node (lf 1171471) (lf 35737953558581) (lf 68725987057749) (lf 3309923)) (node (lf 48932092911641) (lf 1441187618913386528) (lf 16712016073) (lf 10469621788)) (node (lf 53328528777241) (lf 15906513101) (lf 16712130743) (lf 12483166266)) (node (lf 129205167038635) (lf 1761367) (lf 3309861) (lf 129205167038635)))) (node (node (node (lf 1006706695) (lf 11745443982) (lf 66526426882073) (lf 3326265)) (node (lf 936836693155233928) (lf 136902151184537) (lf 9298154428528259072156) (lf 3187075)) (node (lf 85232590957988797898440714) (lf 125358554317000) (lf 130307900154029) (lf 16241279006)) (node (lf 811043) (lf 62128917192777) (lf 1711436585663037500) (lf 15704342606))) (node (node (lf 92919001391241) (lf 133603213631667) (lf 136904298930377) (lf 3293509)) (node (lf 12013756563) (lf 102816283967642) (lf 123710025113761) (lf 123154966773776)) (node (lf 85837127663781805736280076) (lf 15638012103) (lf 1666395641519816786) (lf 1335408)) (node (lf 11745435815) (lf 133605092925651) (lf 3227907) (lf 15369764960))) (node (node (lf 13624254603) (lf 1396146124410372118) (lf 999920078253867210) (lf 3440987)) (node (lf 30238650327047) (lf 139100906021037) (lf 1941733) (lf 123155503644696)) (node (lf 18144022470681) (lf 119860459298954) (lf 112434676543674628493180980) (lf 12214730806)) (node (lf 12416524455) (lf 6241820693) (lf 3375389) (lf 133056611369066))) (node (node (lf 43432789794827) (lf 66524816023607) (lf 123709890978005) (lf 3244397)) (node (lf 6789122479188201341064) (lf 12953551032) (lf 1925227) (lf 128653330300956)) (node (lf 53328528744465) (lf 8707854109071898132620) (lf 2023639) (lf 12885540928)) (node (lf 6862972516324592599178) (lf 1540278906820018198) (lf 3309863) (lf 6862972516324592599178)))) (node (node (node (lf 2617368583) (lf 62126769446957) (lf 123709622509781) (lf 3506491)) (node (lf 1812111379) (lf 1116994424628641944) (lf 123160269373654) (lf 3416479)) (node (lf 120407060603019) (lf 47834057990151) (lf 925803) (lf 12215148598)) (node (lf 1859747) (lf 123159329734856) (lf 139104664527037) (lf 16912449614))) (node (node (lf 900812294115631238) (lf 1089973376620322978) (lf 8265118743802991411352) (lf 3342667)) (node (lf 10182981059645284720658) (lf 35738222026781) (lf 1013431976446263456) (lf 133050571571216)) (node (lf 121506572181645) (lf 14027399305) (lf 135806129692883) (lf 16912769148)) (node (lf 100617059360903) (lf 120410953375891) (lf 3350935) (lf 138553498501216))) (node (node (lf 11476885643) (lf 101717107859607) (lf 999919527894007962) (lf 3318163)) (node (lf 100615582834823) (lf 139101174472861) (lf 16577749159) (lf 133051108442136)) (node (lf 18144022437905) (lf 6241755211) (lf 139104664576213) (lf 105565599039546)) (node (lf 15637749897) (lf 16443416787) (lf 3359007) (lf 16643981424))) (node (node (lf 96216999387271) (lf 66524816023605) (lf 121510733455517) (lf 3391859)) (node (lf 7969822190145161576584) (lf 581699) (lf 58830516477995) (lf 138548935098396)) (node (lf 106113677893785) (lf 5436465167) (lf 66528305946681) (lf 128655746220096)) (node (lf 3288703019) (lf 122609976533143) (lf 3178801) (lf 3288703019))))) (node (node (node (node (lf 1204359) (lf 12684992683) (lf 1777753) (lf 3408183)) (node (lf 114908697059469) (lf 106115288719529) (lf 139103322218701) (lf 3342709)) (node (lf 32437673631771) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 639006)) (node (lf 106113677861009) (lf 1712209) (lf 136905641238713) (lf 639043))) (node (node (lf 11208351879) (lf 1466419) (lf 123709622509721) (lf 3440961)) (node (lf 10134659219) (lf 1414163272303001626) (lf 1585320401323032608) (lf 9663922192)) (node (lf 981886983818403986) (lf 1646665) (lf 7584194609) (lf 1335374)) (node (lf 1876137) (lf 63228026200147) (lf 139104060407996) (lf 14630559834))) (node (node (lf 2885804043) (lf 3825639445) (lf 122610379350227) (lf 3359063)) (node (lf 1237015) (lf 68723839311925) (lf 1089999767986790562) (lf 11678187544)) (node (lf 8117414155484147122316) (lf 50033081294923) (lf 1108019665060905138) (lf 12214452278)) (node (lf 1384489) (lf 1089990970819895442) (lf 3244303) (lf 16241279077))) (node (node (lf 112710479126669) (lf 1107986675685179542) (lf 53332555816989) (lf 3514795)) (node (lf 963870385950048390) (lf 1581121) (lf 135255098441894) (lf 100066027552796)) (node (lf 53330676293663) (lf 14832738507) (lf 16712130803) (lf 12483076154)) (node (lf 96218878664843) (lf 14832803989) (lf 3178789) (lf 96218878664843)))) (node (node (node (lf 1335443) (lf 15906349229) (lf 66526963769431) (lf 3178809)) (node (lf 720655664502898824) (lf 136901614297241) (lf 139103053652125) (lf 3449251)) (node (lf 32437673615371) (lf 1745101) (lf 110016382146554406048989228) (lf 1875998)) (node (lf 319523) (lf 53331750412305) (lf 1121531562716496056) (lf 15033172046))) (node (node (lf 13356032135) (lf 63225610002451) (lf 136904298930389) (lf 3178821)) (node (lf 10403111059) (lf 103366643826858) (lf 123710025212065) (lf 105562780467216)) (node (lf 51129237069845) (lf 5436416009) (lf 62129722695729) (lf 15704342563)) (node (lf 1324080283297005574) (lf 102157552558725185994768402) (lf 3162371) (lf 133055537627226))) (node (node (lf 9597722763) (lf 1396146674501828646) (lf 122610245066955) (lf 3539287)) (node (lf 47832447000599) (lf 106115557187741) (lf 958565) (lf 10201186328)) (node (lf 1288047087694561294) (lf 129207314784459) (lf 68727597867123) (lf 12214640694)) (node (lf 3288670217) (lf 7852433491) (lf 3490073) (lf 16912449637))) (node (node (lf 17043571204107) (lf 66524279136309) (lf 68725987057741) (lf 3342691)) (node (lf 84628054252200188107210772) (lf 1441187618644951072) (lf 16712016041) (lf 119857237147676)) (node (lf 35736342732817) (lf 14027432077) (lf 2023667) (lf 133053390143546)) (node (lf 102816082649227) (lf 1540279456911474758) (lf 3326245) (lf 102816082649227)))) (node (node (node (lf 2617319431) (lf 11745411214) (lf 66526963769429) (lf 3359035)) (node (lf 936836693155217544) (lf 136901614182553) (lf 15101321435) (lf 3219847)) (node (lf 102814874558611) (lf 1630279) (lf 1135037413930598604) (lf 16643981342)) (node (lf 1368227) (lf 62128917192721) (lf 1711436585662906428) (lf 917582))) (node (node (lf 110511187435657) (lf 133602945163411) (lf 123709622395033) (lf 3342661)) (node (lf 14161240211) (lf 1548349) (lf 1013431976714764496) (lf 15369109520)) (node (lf 85837127663781805736230924) (lf 13490512009) (lf 1666395641519816754) (lf 16241279011)) (node (lf 100616656707719) (lf 118211795902611) (lf 3260675) (lf 128657893703776))) (node (node (lf 10403045515) (lf 101717107957927) (lf 999920078253867162) (lf 3490139)) (node (lf 47832447049751) (lf 139100906021021) (lf 2007269) (lf 15369175064)) (node (lf 18144022470673) (lf 128656552321162) (lf 112434676557187076642734132) (lf 133053121708086)) (node (lf 15637749927) (lf 7852433429) (lf 3391773) (lf 136355146301546))) (node (node (lf 43432789794823) (lf 66524279136297) (lf 123709890977997) (lf 3309933)) (node (lf 7969714099905612644488) (lf 106115490054304) (lf 7181459531) (lf 10469900316)) (node (lf 53330676293657) (lf 5436465227) (lf 2023607) (lf 119859653066816)) (node (lf 8633859947400709554314) (lf 122610110882003) (lf 3326247) (lf 8633859947400709554314)))) (node (node (node (lf 4764852231) (lf 35737416572945) (lf 136903762043093) (lf 3522875)) (node (lf 3422740499) (lf 1116998273120665752) (lf 1843297) (lf 3506557)) (node (lf 120409073885339) (lf 12027628456416746422278) (lf 925775) (lf 12482723875)) (node (lf 434217) (lf 114912656949392) (lf 139104664395965) (lf 128657222615126))) (node (node (lf 900812294652502150) (lf 1089971177395601554) (lf 1794139) (lf 3359055)) (node (lf 86321931657363) (lf 68723839311931) (lf 1013430876934635680) (lf 138548129792016)) (node (lf 6936696433977169445004) (lf 15638143177) (lf 135806129692851) (lf 1425486)) (node (lf 12282355879) (lf 133605092909203) (lf 3449251) (lf 15704342629))) (node (node (lf 13624369291) (lf 100617327796375) (lf 1810525) (lf 3375457)) (node (lf 118209782161559) (lf 139100905906333) (lf 15235342503) (lf 136349643374616)) (node (lf 35736342749209) (lf 6241787981) (lf 139104933028053) (lf 12482887738)) (node (lf 1044936279962468488) (lf 14295916693) (lf 3408159) (lf 16912449648))) (node (node (lf 79174434898054) (lf 35737953443865) (lf 121510733389981) (lf 3424627)) (node (lf 7969822190145161560200) (lf 614467) (lf 130307900334251) (lf 1335326)) (node (lf 123705863938201) (lf 5302214727) (lf 1693419988130267224) (lf 12885819456)) (node (lf 4094009387) (lf 9076798002144061571270) (lf 3211569) (lf 4094009387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17723f1c3390629 0x1f9e31187e58d42 0x106c36d47e98296 0x52a3f5c7dd0f72) (w 0x170c31547ed8226 0xbbc2e086288c57 0x1a3c34647ef8bc6 0x13823f9c6270fe3)) (q (w 0x10ac18a47f5898a 0x1fde34786628857 0x59c254468d8d1a 0x1fee3f2865e8ff3) (w 0x185a3fec6a10d15 0x19742f646178d42 0x1ffe18381a10c6a 0x9923fec7fd0c09))) (q (q (w 0x75c279480184d6 0x1f8e1b287e29007 0x1792348c5c10d21 0x7c410c45e58b86) (w 0x201e11a82ae900b 0x20263d684670ded 0x1bda405c0d70fd9 0xaf4377480d857a)) (q (w 0x364132480f85d6 0x204e089814c9023 0x20560b381630d69 0x8e60cd82390021) (w 0x8c42f386950c01 0x9d412746018342 0x85402d8504902f 0x584065814e9033)))) (q (q (q (w 0x207630b86229037 0x59c15f82eb054a 0x12ec1ec87e2903f 0x125c22c84570972) (w 0x196c34486309043 0x6fc2714631860e 0x208e2ac85468cb7 0x3fa412c5750b59)) (q (w 0x171434c482784d6 0x20a633386648b8b 0x20b6253882b8c52 0x17722dfc5bf0c11) (w 0x1fec25345c58b8a 0x1a6c34e86248bbb 0x194635086508c13 0x1862417c5c10c39))) (q (q (w 0x20c62ef86198d3a 0x42417c82f0cad 0x194434c472b8e56 0x1c8e39180109067) (w 0x42396c72d0021 0x120c18a47218e42 0xb6c17c4835890e 0x10ae210842a906f)) (q (w 0xbb241cc1bf0425 0x2c093483b9056 0x1a8430241278252 0x181634885828253) (w 0x188a348c7f30b05 0x1704305483d8252 0x21062f18253107f 0x210e26a84d70b41))))) (q (q (q (q (w 0x1784422c68f0c95 0x191a424c3f3108f 0x212e34586478d42 0x952426c5bf0bc1) (w 0x8b4427c5e3107e 0x214e05780e690a3 0x193238ec71d0021 0x6fc13446058c0a)) (q (w 0x215e323865e90ab 0x178a34dc69d0d35 0x1a5c2f445c18b82 0xc1a2f1c1a10c22) (w 0x135c2d146118c5e 0x1cf40d5485989aa 0x147c383473d8fa2 0x147c3ba47d18e26))) (q (q (w 0x16f42f7485b8efe 0x15c10c45bd8342 0xabc05a82570022 0x16322f7c1e50566) (w 0x12642d6485d8ab2 0x218616682f490bf 0xaba431c4d70a89 0x84a432c2b100ba)) (q (w 0x7c4282486783e2 0x21ae30c860690d3 0x140a436c5590a89 0x1a8431f486f898a) (w 0x21c634e86528c7f 0x21ce2b385590b11 0x53a43ac18b05f5 0x147438848779092)))) (q (q (q (w 0x6fc27248798e26 0x21f60df821890f7 0x21fe15f82bd0df9 0x220637c82bd0edd) (w 0x2a41f381390189 0x1c9e39380108273 0x220e26884d70a85 0xede21083b70801)) (q (w 0x162a442c1b1042d 0x1e92443c4d309ae 0x1e9637887bd08d6 0x2226103820f0a09) (w 0x222e26a836d0a35 0x19fa14ec1a50539 0x1a3e30d867f8d1e 0x14e0298059011d))) (q (q (w 0xa6a33dc6a10cf5 0xd9c1ab46a1834a 0xbaa1abc45708ba 0x181a446c5970c12) (w 0x224633e888f8d3a 0x224e175881d054d 0x179c44ac6950b5d 0x19f244bc1a10006)) (q (w 0x224412a467d8d3a 0x15a42ba87a29133 0x98611382608f47 0x16be2d885af0005) (w 0x16c612987fd0b09 0x1ff613982750dbd 0x165a2e1c5c30c3d 0x185c34c461f8a9e)))))) (q (q (q (q (q (w 0x8b415a87649137 0x17c284489d844e 0x16c284489f80ba 0x7c410a48a180b2) (w 0x153415b85a49147 0x229e435824e914b 0x1692454c3e30ac1 0x48422b48ab8a9a)) (q (w 0x22be1038214915b 0x1902458c22d054d 0x15342c146418d2a 0x18ee34a863a9167) (w 0x161245ac54f0f39 0xb442d248b789d2 0x22ee13c87829173 0x1baa45ec4770629))) (q (q (w 0xf8418a48bf858a 0x230e23b84549183 0x231620e84230629 0x194a463c4350629) (w 0x69414f488f911e 0x23262b18588853f 0x160a465c4751179 0x83c17c48cd882a)) (q (w 0x1b1400848cf9116 0xc44a862e8d8b 0x167c2b2462f860e 0xb441678494912b) (w 0x10041ed84b8892b 0x162426b88c891a3 0x235611a82b491a7 0x235e25d83390971)))) (q (q (q (w 0xc5246cc3e30b41 0xc9201cc1a70072 0x20ec25248db8666 0x23761cb84a89077) (w 0x237e11a857304d1 0x150a470c5710b59 0x159c42e48e387ca 0x16240ed858c90bb)) (q (w 0x52c3fd84a491cb 0x11741b3845691cf 0x23a6066814a88bb 0x177a475c2350a95) (w 0xe6425d48ed8d3a 0x223c12848ef831a 0x223e1d4822d0882 0x23c619d833109c9))) (q (q (w 0x23a4479c8310551 0x109420048f5820e 0x944426814e91ef 0x23ee16482ea91f3) (w 0xe7a348c69105d5 0xc2c25b84b90306 0x215c25448fd861e 0x5f417b48ff87e6)) (q (w 0x194e47686529203 0x23b608984430fda 0xeae1d583a30c5d 0xc52481c5690b15) (w 0x231a482c4370862 0x1fec254442f885e 0xe3c483c14d118f 0x41c0a5490980e6))))) (q (q (q (q (w 0xc541d983549217 0x1a8c0ab86c08767 0x16ec310863c921b 0x1d02487c003069a) (w 0x244e39f89118a3e 0x94241fc83f0c99 0x245e0a58915909a 0x192e32587f70949)) (q (w 0x1fde1f88847029d 0x52a463c8c70295 0x246606b88499092 0x99a48dc38b0951) (w 0xc1a0dbc1b70516 0xb7448046378c6e 0x18263048598923b 0x12f2326c6670c99))) (q (q (w 0x18b4306491f8312 0x248616282a68c1b 0x1994333869f0b31 0x1a7e30682548ccb) (w 0x1fee25387fb0299 0x12da491c0d70295 0xfc225bc37106da 0x7542c74925908a)) (q (w 0x138a493c4ef09c6 0xbc19249298372 0x24b6270892b89c6 0x200e270880309cd) (w 0x230a497c5590b41 0x44c22148c3869e 0x18d631a83069263 0x195a499c5650a85)))) (q (q (q (w 0x35c12846578cce 0x14040308354926b 0x1fcc17549378a06 0x24ee15b82f49273) (w 0x16b249ec2cf0561 0x15bc2d6493f892e 0x250e039814c9283 0x2516132802b04c5)) (q (w 0x9024a3c0ab0189 0x65c0e242418336 0x158626b8560838b 0x131a2b1c4d70ac5) (w 0x66c11f44c7833a 0x7d60cc81f4847f 0x7da0fcc19903f1 0x66c11e41f78332))) (q (q (w 0x8ee0cd823a847b 0x14622b2c4d70ac9 0x134c279451989aa 0x146e26a851a89e7) (w 0x21ea28bc4d50a2d 0x135c454487b8aee 0x23ae2b988ea9153 0x78a44ac3e51129)) (q (w 0x132c27541e38322 0x1556267855489d7 0x155a1a6c2ff0699 0x133c2a94557899e) (w 0x8c60c982308aa7 0xec2287c4cd0a1d 0xc041d743b18602 0x6be0c781ae875f))))))) (q (q (q (q (q (q (w 0x130a17ec2fd063d 0x36c1db4195832a 0x6de06e81b6863f 0x18021dbc569124d) (w 0x121447e41938326 0x180617f890e8987 0x17ba1d5c3010755 0x16e400145ef8346)) (q (w 0x16ee2dd80028b73 0xa2d9c5b30005 0x16dc00145b58b6a 0x16de2f381a08007) (w 0x6822f3c5e90341 0x17b40d045e98bd6 0xc1e31983068343 0x173a2ebc69d0bad))) (q (q (w 0x199c2ec45cf8cce 0x174631685d08bb3 0x19aa2edc62d0bb5 0x1a542f845eb8d2a) (w 0x16ce34b85b28bdb 0x16d22f3c6970bcd 0x1a242f445b58d12 0xe33c80028bd3)) (q (w 0x16e2183c679060d 0x197431a45b98cba 0x173631085cc8be3 0x17ea2fbc6210bed) (w 0x188430145fb8c42 0x185631086148c07 0x422ddc6210b75 0x6740084197832e)))) (q (q (q (w 0x6660cc8010833b 0x420cdc19b0021 0x1bfc00841a38346 0x18b639c80108c43) (w 0x42319c7350021 0x1cc400846358dca 0x4635480108cbb 0x6aa004c0090355)) (q (w 0x3c0d5400d801a 0x13241818194801f 0x6ae26884c6832b 0x23d2181c4d71129) (w 0x59448444c782aa 0x19ae08589208ccf 0x19e600680090335 0x1512344c2bd05d5))) (q (q (w 0x7da34ac3c30172 0x81c0fb469780ba 0x2c05b82b50562 0x1a76329814c83ef) (w 0x1aa62c1884b07e1 0x238a372c1091245 0xf742a546ff87b6 0xb6417c43dd8a8a)) (q (w 0xe640c184ba8e63 0x17140a647358912 0x1fcc2c245c58b32 0xe842a3473985de) (w 0x225608488e88fe7 0x2492400c2271001 0x24ea471c5e1082a 0x20cc22048f584d6))))) (q (q (q (q (w 0x1aa606786a891fb 0x1102484c5690b59 0x15ac2d6490f8ca6 0x42c47e85969243) (w 0x8b448b48fd858a 0x238e06688e2924b 0x1aa2493c027032d 0x5743fb46a984f2)) (q (w 0x14d249dc415019a 0x15dc2d649498cfa 0x253624c88249297 0x19de28785f10ced) (w 0x253e12885330b05 0x23f24a8c15d11d1 0x11ac22048fd88d6 0x15842d049538212))) (q (q (w 0x74e0e984ea92ab 0x255e246848f0629 0x23664aa83e111b1 0x100c1ff80b3078d) (w 0x143e33a850e92b3 0x138233ac2dd05f1 0x1314280495b8642 0x1614124855492bb)) (q (w 0x15741da85428aab 0x15542bf43b58ae2 0x257e19084e48aab 0x74e2bf81d30b05) (w 0xeba4b0c18105f1 0x29629b8535014a 0x15c41d7c49b0b59 0x139c19a84e292c7)))) (q (q (q (w 0x25741b3893692cb 0xc8c2014967898a 0x8fc15a49698aea 0x25b62ee814a92d7) (w 0xf124b7c11b0565 0x230c1e2c459016e 0x125c1878477069e 0x7de05c81f69187)) (q (w 0x146a3fac56f0fe9 0x25c6284850103da 0x25ce16681ed0565 0xc2c2ba832112b1) (w 0x3fc05380c492b3 0x11f418a40a781fa 0x17e40f1447d88fe 0x199425345f98bd2))) (q (q (w 0x138401781c48ccb 0x904134402f89c6 0x10a420f831492eb 0x15a4276895a883f) (w 0x1384199892c92b7 0x10ec219831492ef 0x25e614a82fa8867 0x169a1e2c3c508a9)) (q (w 0xc5222ac5131112 0xa542c7497b8a22 0x25fe15f82ea92fb 0x169a4c0c2bf05d9) (w 0x8fa4c1c51305aa 0x261615782b3016a 0x261e0b080cd11fd 0x23221d7c56b075d)))))) (q (q (q (q (q (w 0x169a464c30b0676 0x236a4c4c51305be 0xedc01748db805a 0x262e10785a4805f) (w 0xac24c6c0cb0295 0xfdc2d6498f846a 0x168c16b849287ef 0x150a4c8c559125e)) (q (w 0x13144ad46958d2a 0x8942f385fe92b7 0x184431d834c8bff 0x163c147802e8c77) (w 0x264e23e8458805f 0x255618a851112a9 0x14ae2c2852b05dd 0x16f2346c68d0949))) (q (q (w 0xaba4cac21d0442 0x35c0a7499785a2 0x266e2ad85429333 0x1a1234ec69d0881) (w 0x9ac45946858be2 0x267620784a89167 0x163a4cfc64d0d01 0x26862b484ef052e)) (q (w 0xfba4d1c3a907e1 0x153c34843ef8752 0x3341d487f68d23 0x20be41782a8934b) (w 0x20d24aac83512a9 0x269e25e84bb086a 0x23e24d4c5110b41 0x252432449ab8196)))) (q (q (q (w 0x26b6067888e9293 0x158a4d7c2930b1d 0x15b42d649b187c6 0x26d608584409367) (w 0x65a401c4c51005 0x1d624dbc02b0166 0x7c415a49b98506 0x26f626285089377)) (q (w 0x16ea304c6091301 0x165a4dfc10d021e 0xb1c17582498492 0x12242428314858f) (w 0xae413d82ea9383 0x3c006871c9387 0x147c3aa471d8ea2 0x1c724e3c747138b))) (q (q (w 0x1cc3a3471d8012 0xf8c1ec85429393 0x272e03e821687b3 0x8524e6c1130ccd) (w 0x7c415949cf83e6 0x15bc26283d893a3 0x215e42b87f893a7 0x84a45ec3e11179)) (q (w 0x33443b49d583f2 0x275e0a982f890ef 0xd524ecc1b509c5 0x276e284850306d2) (w 0x1c722aac6850aa9 0xa4417d46858ea2 0x51405481488e3b 0x1d460da82128153))))) (q (q (q (q (w 0x277615980b5055d 0x5040a1820d00d1 0x2786084814c93bf 0x94a0b8c1710dc5) (w 0x153413585351122 0x16c2448c5890b1e 0x138427384e9035a 0xc541f084568b63)) (q (w 0x278e058819a87c3 0x25aa4f2c23b0a95 0x11741f049e783de 0x27a60df826687c3) (w 0x27ae0cc81970431 0x138427381d70389 0xaf40b782ec93db 0x229e45382a693df))) (q (q (w 0x89c11682b50ebd 0x27ce116853893e3 0x93a3e6c8870f99 0xcd42014887845a) (w 0xbc414c4335867e 0x158a178c58d11ca 0xa427344038b3e 0xc841f049f5804e)) (q (w 0x8ea1f0c4050802 0x168c1b38507055a 0x141a4fbc5110b42 0x16842d1844b055a) (w 0x27e622785ac8897 0xab42d684470b49 0x1a5411d89f90a12 0x150c05c89f7083e)))) (q (q (q (w 0x159c1ec85590a8a 0x26442138298883f 0x168c22582d10d2a 0x69c26a87cd0476) (w 0x27dc2bd83d9083e 0x159c2a285430172 0xb542d1441f8ab2 0x8ec26986790a26)) (q (w 0x2e420f88e50b12 0x159c2ac85450a86 0x140c1b48508883f 0x111e0f8891286d3) (w 0x15142a180b90476 0x35c1f8444b8ace 0x1c140b286ae8f9b 0x112c1b449918ef2))) (q (q (w 0xf64269833f062a 0x159c49f444b8ace 0x14540f68506927f 0xd3c21e82970cf2) (w 0x25c221ec3090622 0xeec49f843d13f2 0x162c11d83d9083e 0x15142a180b90896)) (q (w 0xfdc34a43bb8ace 0x159c1ec85430776 0x1c1c08386ec8777 0x41c37b43d98ebe) (w 0x1e3a1fbc76d0e26 0x129221ec7b90a3e 0x854489444b88e2 0x17c0cd89f50a0f)))))))) (q (q (q (q (q (q (q (w 0x140c10785090566 0x8ec472867903da 0x162426985450172 0xeee2b385430776) (w 0xd54002832513d9 0x27b606b88f8927f 0x1f2400680090c59 0x27de387800e8c5b)) (q (w 0x3400481990425 0x27e60068009032e 0x1da400680090e41 0x3400486208e43) (w 0x249a4fbc9f70e1e 0x249e10a821300ae 0xacc0f289dd03ca 0x3c39049fb83ca))) (q (q (w 0x27f60f781988e43 0x27e24ffc9dd124d 0x27fc15949f9801e 0x168c1f2856093ff) (w 0x3400787228b47 0x9a2391c77b0012 0x159206ec1bd01ba 0x160a500c54507ba)) (q (w 0x15dc273468d8d1a 0x28164b283249407 0x260a503c1d50425 0x168e16a85130b46) (w 0x26124c1c31709cd 0x262c2d04a0985aa 0x282e28985029317 0xe5c3cb4a0d83d2)))) (q (q (q (w 0x119c37e4a0f871e 0x6f410c4a1188ca 0x15e40de82689427 0x1bbc23887b2942b) (w 0x22d43cc4a119422 0x192e32589a2916b 0xd2e1a583470755 0x1fca1d5c1f113b5)) (q (w 0x134c49647f38a9a 0x12ea50bc4d1061a 0x28443d24a1986de 0x28460f88a068f4b) (w 0xf0a50dc29305f5 0x85a50ec4970932 0x272a50fc9f50382 0xe6c18a41b38366))) (q (q (w 0xac10b4a218732 0x288e4f1802b804a 0x28962d5826704c6 0x289e1a9811d08b1) (w 0x7e2514c20b0425 0x281c515c21700b2 0x3da516c1d5034a 0x13641094a2f806e)) (q (w 0x28ce1a484429463 0x13ca51ac11f08ad 0xccc3fa4a37867e 0x13bc271433f867e) (w 0xf8624d83e09473 0x4aa354c4150d51 0xcec2794a3b80be 0x103c20a86d4947b))))) (q (q (q (q (w 0x1b7c20887ba947f 0xc3c1cf4a3f947e 0x10443c54a418616 0xb6c17a4a438d9e) (w 0x291e02c8212948b 0x99c13180b10481 0x292616c89f68483 0x85a40cc1f31031)) (q (w 0xdcc0344a47948e 0x50c0a485a700a2 0x293614989f69497 0xea44d1899f0a75) (w 0x29460eb8216949f 0x2632529c5670a95 0x6d44fc498d82aa 0x17ec31e4a5589a2))) (q (q (w 0xa5416782f68bf7 0x1a9c0bc870c8c7b 0x11ec4104815902a 0x296646284bc94af) (w 0x100a211c4231179 0x20544c843e587ca 0x20560c3871c8807 0x18f2436c56710d9)) (q (w 0x3c33c463d82fa 0x22f60f482148cf3 0x22524c8c0e31429 0x220c499489582aa) (w 0x24ce20889869107 0xba17fc2ff0c75 0x15bc401402f8ad2 0x20400280828c77)))) (q (q (q (w 0x20e00589e68103 0x1e2401c20b0a31 0x1bf203cc5b50b8e 0x1c822e3c7bd02b6) (w 0xb2444646fd8ed2 0xfbc2a786048e43 0x15bc262892a87df 0xa7417a46058fea)) (q (w 0x291c10581f89257 0xd941aa41f98426 0x279e26a8936930f 0x285626883118622) (w 0x13ca02ec05d124d 0x7d2279c4e312ca 0x186281850100c2 0x7d635a83910f1d))) (q (q (w 0xbda1c8c57713d1 0xb1430f49e99492 0x140c1b4851a8c3f 0x296e00789ea9493) (w 0x1112502ca0509cd 0x7c44ff4a5d8692 0x29860f4821294bf 0x20ce4a988330b2d)) (q (w 0x27e2531c37300d5 0x2bc1584a65859a 0x1a5e34b82b094cf 0x682534c4891189) (w 0x7c428142cb8596 0x34007819c94d7 0x13ca536c4d10012 0x65a537c577037e)))))) (q (q (q (q (q (w 0x153c3ed4a71801e 0xa4c17a4a738fbe 0xacc02f812494eb 0x12644904a7793ba) (w 0x29e60a982fa9243 0x230203ec07d0431 0xcce20084050666 0x27da202c4151345)) (q (w 0xce42c74a7b85aa 0x267c29c433b8676 0x267e45088048a73 0x15dc53ec1bf04c5) (w 0x2a060dc8a0494ff 0x1fce22087f30b2d 0x163a541c121124d 0x15a427789031362))) (q (q (w 0x7c43a849038526 0x2a1e1488874950b 0x29b2544c22d04a1 0xa345364a8b940e) (w 0x3400786c4951b 0x1b1636b80090dae 0x197236bc5ab143d 0x1f04007800d0012)) (q (w 0xa2c0d882668cbb 0x7944ee47c18b56 0x3c004819893bb 0x2a3e24d878c943f) (w 0x3c00680090e4d 0x41c3774a918f26 0x2a5633f85e09527 0x2a5e2b385590b15)))) (q (q (q (w 0x84a549c1131525 0x1b4254cc1ad03c2 0x1cb2368c0d70196 0x2a6e006800f0012) (w 0x2a7608581130dc5 0x1d8254fc1090dd1 0x2a863658703019a 0x1b4436480cd0e91)) (q (w 0x5740b086b48e93 0x2a9600680109547 0x2a6a553c41b0945 0x3c31647b58f6a) (w 0x2a6e06b82528c5b 0x282a554c1071319 0x57c1754a0b83da 0xdcc28d4aab84e6))) (q (q (w 0x26be27789ae955b 0x2abe3db851d0f71 0x254a53ec5ab14f9 0xea44f94ab18ca6) (w 0x154c301868693e7 0x1622118c2430462 0x8ea121c4d709a6 0x11ac41944d38016)) (q (w 0xa5c54845538592 0x20be41784428c07 0x20ce3cf851d0f41 0x1422236c46d0be1) (w 0x106448d4ab386a6 0x11b6237846c9237 0x6ba55ac5310481 0x840d74ab78392))))) (q (q (q (q (w 0x138c52884f28043 0x9dc13785bc9573 0x2aee4b2831484df 0x281255ec8a1139d) (w 0x147c3c54abf93ea 0x10e42c64ac18f42 0x13140da8a389587 0x143e2f4850e9473)) (q (w 0x17a6203845f097d 0x12f425c84851441 0x2b1639a8905090b 0xf762a583dd0785) (w 0xbe2563c1ad04a9 0x21c43f94ac982fa 0x1b410b47f38d36 0x28ae51587509597))) (q (q (w 0xaa4566c83102a1 0x2b4606a85ae959f 0x26c00d832d0c5d 0x165c1b0804307ae) (w 0x5340a584a5094e 0x20a434c81350266 0x187430b85d90b82 0xb140838471054e)) (q (w 0x44c232896c8087 0xe5c41682ee8137 0x7e60da81f8865b 0x26d21b0c36d1209) (w 0xf3c2ab439788ce 0xf5e2f685b6879f 0x12fa2abc49708ad 0x10c451045d99442)))) (q (q (q (w 0xb82416c4b90976 0x15642d24ad3840e 0x188c30b88b095ab 0x2b460688ad095af) (w 0x65429b83cf0a75 0x16f42f583cf8d0e 0x131420f46878b6e 0x8ee05c823a883f)) (q (w 0x2aea1e7c66f079d 0x2aee2b784c50aba 0x236256cc7490e11 0x11e425d84b906c2) (w 0x23662628a0486c3 0xe441318a471445 0x291c5124a23837e 0x275256dc1b1144b))) (q (q (w 0x76c49449d5948e 0x144455d49298aee 0x2b760df82169577 0x20d256fc1b10481) (w 0x6244164ae18736 0x1f5c290879a905b 0x2b9613a82ea95c7 0x2b9e3ba85210ef9)) (q (w 0x25ba574c1bd1449 0xc5c272496f83de 0x2bb64268a9a95d7 0x4562da85d30229) (w 0x16d6107820b0565 0x244a2e9c2171225 0x84c4894aef924e 0x2bce10f82ee95e3))))))) (q (q (q (q (q (q (w 0x245606b89151245 0xda257ac4650b2d 0x14542824af7898a 0x2be654189128a2b) (w 0x2b1a03ec1f100f9 0x1292563c5e10b7e 0x14743cb4afb881e 0xe3435d451d8a42)) (q (w 0x1bda1c6ca0f0d62 0x4244734afd8a3e 0x2bfe0f2821491cf 0x26e63fe89b90d91) (w 0x1ff63fe88bb0d99 0xfb43a480cf0d85 0x25162d589449177 0x90a50fc00d143d))) (q (q (w 0x340924b018b56 0x119c4734b03801e 0x2c16423899891cf 0x18b234bc697055d) (w 0xd4c282462d8f92 0x2c1e0cb82628f93 0x1f7a584c3e9128d 0x1eb2585c6f70592)) (q (w 0xad2586c6f70212 0x902581ca1f1606 0x132c2bf42418372 0x1a7c32744cb899e) (w 0x1a7e0328144899f 0x16d62da81ed0a05 0x4fa581c6791605 0x4fe16982b30412)))) (q (q (q (w 0x2a96004800f1549 0x208a587c7e51331 0x1c09548238b56 0x19c0a04b11800a) (w 0x1a7e16f869e9627 0x28ee1ba80a91475 0x20462d580b51021 0x1c9a58ac0c30281)) (q (w 0x2c1a08ec11d0232 0x13145404b078336 0x7542714a818b56 0x51258bc5ab03b6) (w 0x16ac55f4a3b9476 0x1e542868796957f 0x1d1c13a879a8a1b 0x2c6e06180fe9633))) (q (q (w 0x34004800f0c69 0x2400786328c6b 0xea429d4b1d801a 0x1e243ff4b1f845a) (w 0x1eaa3ffc7330f86 0x502590c7d908ca 0x1512106c2e3041a 0x8ee2d585430476)) (q (w 0x140a0dbc1b71501 0x178c1424a81841e 0x2c8e11382548bc7 0x18ea592c3a108b5) (w 0x6b44c1463b8612 0x2c9e0ad86e89307 0x2ca633c800f07b9 0x1a92595c2db14d9))))) (q (q (q (q (w 0xf72596c15b02ca 0x171c38c4b2f8cf2 0x2cc60c382fa8b8f 0x5c659681710d4d) (w 0x242a596c51f0ed9 0xb3c5644b3382b6 0x276c1888a1e966b 0x55c378431194da)) (q (w 0xac443281248de3 0x59c0b086cc824b 0x59c0bb86c290cb 0x3c5368b2e82ef) (w 0x34004872a965f 0x56c360472b801e 0x5b43714b3782c2 0x2c720b6cb370d86))) (q (q (w 0x106c3cd4b1d8f8a 0x1ea4395441b8d9e 0x19e450f89968e57 0x1adc55247a990b2) (w 0x26f4105895c8d6f 0x2a96547878a932f 0x2cde36783d911d1 0x2ce637684710f39)) (q (w 0x2cee3ef84710ded 0x1b0a59ec1811435 0x1a8a0bac16502ea 0x5d60ba86a702c2) (w 0x2cac436c67910d9 0x2cfe2ac8ad51316 0x2d064d188470fd9 0x90246fc02511bd)))) (q (q (q (w 0x44c3d942418aee 0x6043984b438ee6 0x340048a708303 0x2d160b286b694e3) (w 0x2d1e37481090ec5 0x1bba5a4c2d905ed 0x18d25a5c90b0fda 0x10443d046358de6)) (q (w 0xcf401f4b4d8db6 0x298a01fc08f0126 0x844556408f8422 0x26be2b489ae8127) (w 0x28e245dc24d1175 0x2c45334a398ad2 0x232618688c894c7 0x143a33bc4cd0ced))) (q (q (w 0x135c55d44cd899a 0x299e0bd8ac48a1f 0x10a1f0c57507c1 0x125c1b0404382b6) (w 0x1556265855486c3 0x2ab6262856f0a85 0x288a32dc5770cb5 0xce44644a238aee)) (q (w 0x23260ad88e68673 0x1f743d08a731199 0x82c50f48e78db6 0x2b1623c86949577) (w 0x131a5a7c0cd1215 0x5743694b51858a 0x1a925a9c70b0d66 0x55c4f04b5582ba)))))) (q (q (q (q (q (w 0x243648686c296af 0x2d6638981550ded 0x12f25adc1551215 0x11d423b8a21120a) (w 0x5545aa4475905a 0x65c5024477921a 0x29b4004800d001e 0xc4c562884296ab)) (q (w 0x8cc0cd431389ae 0x1d842078764958b 0x1c4c5a786f68ec3 0x288c4894b4f8db6) (w 0x1ad4378870c96bb 0x2d3c3b646f182e2 0x2d6436d4b4f8f42 0x2d8608382a696bf))) (q (q (w 0x55437c4b63858a 0x23144684b658dba 0x187a468c3991442 0x5a4353461f88d6) (w 0x5a623b890d0dc6 0x11de15b81e10549 0x1ee2486cb370e0d 0x2d9e3ee87a1081e)) (q (w 0x1c2a3b0c7610ee1 0x23725b4ca9d1526 0x1ec4e74b6b82ca 0x854104803e939f) (w 0x21940bb8704807f 0x21960b3871282ef 0x2db613480b912e9 0xacc15882330331)))) (q (q (q (w 0x2b042bc84008567 0x2aca5b7c407081e 0x1fc42954ab383e6 0x14ae33486630c56) (w 0x12a429685290e71 0x59c383452b8a56 0x120422b47398eea 0xace16b82b296e3)) (q (w 0x152a140c28115e5 0x1c1a579c0b5016e 0x12425b9c7111466 0x200415344918dfe) (w 0x1bfe314861d05d6 0x1b3a400c1850ce9 0x14342ca4b7582be 0x2de60f782b496ef))) (q (q (w 0x1c1c3768b630ebd 0x24a6494824096f7 0x140a347c68f1161 0x22ec56c4b7d888e) (w 0x29de53b850895b3 0x2dfe164854f1119 0x2b525c0c4270971 0x151a178c55905e2)) (q (w 0x31407b4b838ade 0x2e1e3fe8744970b 0x2e2628e851f0fa5 0x2e2e0b181590d49) (w 0x194c5c6c1130881 0x2a8c3864b8f8fda 0x1e3a0bac1750daa 0x59c3be47398e72))))) (q (q (q (q (w 0x1bba3bec7110f6e 0x1c123dbc70b02b2 0x2a8e37586cd02aa 0x217a5c8c15f0d81) (w 0x194c498485f8ae2 0x32c3f44b939026 0x13444f347e99556 0x1eac290878c93cf)) (q (w 0x28ce3298a329557 0x259c26283710921 0x2e5651289128923 0x2e5e3ce85210fb1) (w 0x2e6628e8b890f29 0x15c45cc885f0921 0x1eb428f878c8923 0x1cf640a873c90bf))) (q (q (w 0x1e745cdc51f0fbd 0x2e460ac8b90973b 0x5f4398871d14d9 0x247e1cd891e973f) (w 0x1dd438381630d61 0x2106420814a9743 0x2e8e05f80db01ed 0x13141b883b50925)) (q (w 0x1ee21dac49112ce 0x126421e44938a3e 0x16da470c8e1174b 0x127c1da4ba784fa) (w 0x2ea628f87ac876b 0x1fd42a281d70cf1 0xc84289859b12ca 0xc542b88967098a)))) (q (q (q (w 0xed424789e7091a 0xed62488b9911c2 0x123641b881513f1 0xa9a247c59b0a8d) (w 0x20343bf4491953a 0x203628f87c48feb 0x2e44361816b0dc5 0x554367416b9546)) (q (w 0x4244c648e18dda 0x1d7c290876a93cf 0x2e461698a909547 0x19724e5c1c11395) (w 0x2eb65488bab8a42 0x139a519ca330299 0x1c9a5d7c3230382 0x27fa5d8c11b022e))) (q (q (w 0x21a25d9c2eb056e 0x1a9a1b8c37106ce 0x297a0b7c6e302de 0xb4452f4bb585ae) (w 0x21b6536886c976f 0x5ba596cb2d0ebd 0x22d43cd416f9716 0x187c44d866a916b)) (q (w 0x270453489588c3f 0xe041bb87fa8cd7 0x5341be84a686ef 0x196432885e50cbe) (w 0x6621bbc3770886 0x15e4134899101c2 0x9ac11388928ff7 0x224e0df839104d2))))))))) (q (q (q (q (q (q (q (q (w 0x141a44dc0251425 0x10e44be450780da 0x1d2456c870092fb 0x1d262b38b288e03) (w 0x1c1a423c84707e9 0x26463c5874713da 0x85a509c1850e61 0x2d443af4ad980fe)) (q (w 0x1e7437687070d9e 0x16ac259858c9653 0x2e2e14989f896a3 0x2a7e0a587ed153d) (w 0x53a5dcc2cd1309 0x7c453b4bbb80e6 0x19ae23d866a94ef 0x2ef640987e712fd))) (q (q (w 0x84c50281e90355 0x1f9c0a64bbf9396 0x51a5e0c10713de 0x41c0a64bc38422) (w 0x1400580e4978b 0xf5404e862e800b 0x3bc04e814a87ab 0x147c3cc409d8192)) (q (w 0x83c0a440c98fb6 0x172049c51b0126 0x241425f405d8016 0x23325e3c1890c5f) (w 0x212e202854f1096 0x2332501c1bf1405 0x48424e4bc98a9e 0xeac4b78a769797)))) (q (q (q (w 0x260c1fa496f892e 0x16ac2df884504aa 0x29de2d58aea9307 0x8b45e6c1071229) (w 0x2f4641f83f2979f 0x27ca5e9c3a90889 0x194c222468f8d1e 0xd9e1b3835497ab)) (q (w 0x296a5ebc8a31225 0x22f452dc00d0012 0x2f6e116876c97b3 0x104e209863108e5) (w 0x11ce0848bd50dc9 0xc92318c1bf1225 0x26e45c34bdd800e 0x229e11688a69373))) (q (q (w 0x1de22dec21b0b79 0x1d8a5c3c17702be 0x24da54fcb4b153e 0x1fa25a5c50106ca) (w 0xa3456d47e982be 0x13944e5832495b7 0x16ac0ed81d50e7e 0x2f7e24c8a410616)) (q (w 0x29040ef808b0ba5 0x2c6c37641df97be 0x2c6e0af81590d9e 0x77e0ef81b51225) (w 0x1dd40eb8b951631 0x12d45ef81df05f6 0x1b3c06080fe972b 0x17843f88585082a))))) (q (q (q (q (w 0x1c9c03687471332 0x291c10b89cb144a 0x1dd458d8b950e7e 0x13a40eb81dd05f6) (w 0x12c425a8bdf03be 0x1e6c52087070f16 0x7c45d941d78932 0x44c311875f03bf)) (q (w 0x35c54d88410252 0x2e640df87471632 0x2f744ba4b1b835a 0x1d1c0df887b11e2) (w 0x2e563c580c701ae 0x2f76496833109c1 0xcc419280291009 0x2ee4548402989be))) (q (q (w 0x30c09f8a909773 0x288436786ed1762 0x2c6c5d0815f02b2 0x21ec0e08bb90eea) (w 0x1e4c0f8802909ca 0x1c1c3c584970f1a 0x2f74262873f096a 0x2e642d58499147a)) (q (w 0x2c7c11688988053 0x139443d81ad0e8e 0x2c7c3a3413f8f32 0xb432489750cfa) (w 0xcc419283f5000e 0x2e5409f831709be 0x1e641d480290ebe 0x28f45ee84c1098a)))) (q (q (q (w 0x1e2c24b878d0b56 0x1cfc5cc84990e0e 0xafc5cf87748053 0x170c4a882a90d9e) (w 0x23f434186ed0bca 0xea43ce88b50a6a 0x1e644aa81e10226 0x257428284c10ebe)) (q (w 0xdb41b28b4b10d2 0x288447886b1073e 0x1cfc01481d7036a 0x1e343c985ab1732) (w 0x1264383878b092e 0xb60f48a1e8053 0x6fc3a38b191535 0x2a6c3a3413f835a))) (q (q (w 0x12fa0ebc1ad037e 0x25c01b80f31382 0x166c34a406580ca 0x125c2d589670906) (w 0x1dd2079c4c50932 0x3341f843319632 0x6d400644df882a 0x25bc02d899f115e)) (q (w 0x125c26289bd13b6 0x2e44376459b83e2 0x29943ba8b1b02b2 0x2e640f8879313fe) (w 0x1e34433873f036a 0x1264383878b092e 0x17a244cc73f1732 0x52c4d18b8d02a6)))))) (q (q (q (q (q (w 0x44c2e0864d0cae 0x2afc10c48fd8752 0x14ec0d681e10982 0x187434082550556) (w 0xea411688fd0c16 0x35c24b878d0226 0x254638384990f16 0x1b3a4b3cabf042d)) (q (w 0x1dd4135827910ea 0x1e2c3cd813f03ae 0x2e3209fc7070932 0x276a2f4c3f10bd2) (w 0x89c00582ab03c2 0x17a41d0854b13ca 0x195c30c814b02a6 0x182c30385c10c9a))) (q (q (w 0x1e642628967027e 0x16ac3a380d712a2 0x2e6401484990f16 0x22643af81130e7e) (w 0x4fe24b878d0e0e 0x115427f8a071521 0x111422f83450b42 0xb22d0c113171a)) (q (w 0x1b4367887d0516 0x1794422815109be 0x29f42d086590caa 0x14ec2a688b5044e) (w 0x1e4c47e86810a6a 0x130438381130f36 0x1e2c26287990752 0xb624b878d0932)))) (q (q (q (w 0xa2c33c8bbf15b1 0x25d436780070016 0x31c066839104d2 0x6fc4b384c5005a) (w 0x1cfc44c875f027e 0x1e4c2d580291732 0xa638384990f16 0xd741a685fb03c5)) (q (w 0x2e3422281ff009a 0x170c32b82ab054e 0x44c29d86830d02 0x86444d807e805b) (w 0xa3c0f48bbf000a 0x16ac1348a7d151a 0x8b43a3413f8356 0x13d40168227027e))) (q (q (w 0xea438384c10356 0x1e344b3878b0f32 0x12643af84970052 0xd7427e82fe827f) (w 0x2c7c02383d10656 0xfd45c684450556 0x186433e81510f9a 0x181c2e0864d0cae)) (q (w 0x35c11682550c16 0x4fc0d681bf0e8e 0x1c1c3af81130f22 0x12643c587990752) (w 0x11e48984970f1a 0x2e6209fc4c51731 0xbe410782070a06 0x11ac3f941e3827e))))) (q (q (q (q (w 0x177c113879d058a 0x248c48a82f10dda 0x54c25784b3030a 0xa2414a874703c6) (w 0xa424c878b0b56 0x1e34383875f0226 0x78e023826b092e 0xadc10ccad50f39)) (q (w 0x1b3a144c2eb12fe 0x248c4748747051e 0x1e7424586ec858b 0xbac4bf8289057a) (w 0x9ac16287e50c46 0x7a4514886e8513 0x2a6c5cc81ad0e7e 0x1cfa162c5e10b7e))) (q (q (w 0x5440368b99117a 0xa3c3a380d7058a 0x1dd4144815f0d9e 0xa424c878b03c6) (w 0x1e34383875f0226 0x78e023826b092e 0x2a42144c15f0511 0x1b3c14487750526)) (q (w 0x12643c581e30c06 0x1c1c3af81130052 0x78e02384970f1a 0x12cc0c282f105c9) (w 0x29d456d82fb095e 0xa454889130b56 0xa2607481e3008e 0xa4e2ac8b51106d)))) (q (q (q (w 0x1fca172c1851691 0x18645bd82270546 0x11ac383875f0226 0x177c59b42a38dda) (w 0xb9459482a311c2 0x3a414482930f3a 0x12643c5878d0b56 0x11c24b80290e0e)) (q (w 0x78c43a86cf03c6 0x131415f8b768513 0x2a5c4bb854d0f3a 0x2a42149c58f0b16) (w 0x177c34d829309de 0x1e2c2d5815f11d2 0x1d7c08980290932 0x11c24b878d0e0e))) (q (q (w 0xa4e144877503c6 0x1b3c21c89a11521 0x1d1a149c0290526 0x1432151c7e916ba) (w 0x2e62172c50b10de 0x28ea178c1e115ee 0x824376836502fe 0x117c235895d040e)) (q (w 0x165c285850d05ca 0xaa430b86990b2a 0xafc15186cf05e2 0x15642ad879d062a) (w 0x1d7c08987930a9a 0x11c24b878d0e0e 0xa4c144877503c6 0x862149c02909da))))))) (q (q (q (q (q (q (w 0x1b3c15182b7057e 0xa4c2c68ac30956 0x1d7c08980290b56 0x11c24b878d0e0e) (w 0x866144877503c6 0x1e7436782bf0545 0x8642c78a970872 0x11c0f182890eea)) (q (w 0x1e342d5875f0226 0x11e0148707092e 0xbe20f1c15f11d1 0x1bb40c28219859e) (w 0x1e2c24b878d112a 0xa2602387070932 0x16ac144897d0d9d 0x33436742898052))) (q (q (w 0xa4e20384391346 0x139426081ad1121 0x138a151c5ab09c2 0x2a6c29a81ad0982) (w 0x193c324860d0cfa 0x35c151831707ea 0xa3c2c487470a9a 0x9ac38385ab0872)) (q (w 0x12643c587990752 0x2e62151c4970f1a 0xc2c54885631416 0xb962d5892d162e) (w 0x1cfc1fa81d715d5 0x1a0c340860d0c9a 0x153417284c10a6a 0x1e2c3cc826b0b56)))) (q (q (q (w 0x26ec08081e283af 0xa2411387750e7e 0x6ac2f2867d0a76 0x25dc32786490982) (w 0x3340eb85890526 0x1e641d482a30d9e 0x1e2c24b878d0b56 0x11c01487070932)) (q (w 0xa8e3028b9883af 0x75c0148499086a 0xbc609f81d685cb 0xbc17fc59b1731) (w 0x75c01480470f26 0xa62017c2f105ca 0x1e2c12682c50512 0x2a4413587070932))) (q (q (w 0xbc0eb82f1162e 0x2dc2da81f6805f 0x8d432d88eb07ba 0x2c5c548802f0e8e) (w 0x125c2d581d705e2 0xa4a017c0470932 0x1e620ebc3a91292 0x153426081d70546)) (q (w 0x163c2c5843512ee 0x125c3c685ab005e 0xa438384990f16 0x12ac4d4842e805f) (w 0xda20ebc5ab0b1a 0x13c418a81f7888e 0x282c0eb855f1522 0x2df45cc41d78f26))))) (q (q (q (q (w 0x7dc5cc4289808e 0x227c2da41f7808e 0x7dc4b8851b06aa 0x125c5cc81d70512) (w 0xa60148047005e 0x2e6402388670e7d 0xa6014802f09b2 0x1dd41a2815908e5)) (q (w 0xb4c16688890dda 0xea441c8747130a 0x7b439f859b0f32 0x125c3c687931522) (w 0x11c38384990f16 0x2e64017802903b6 0x259412b858e8053 0x2a02017c5ab09da))) (q (q (w 0x3345dd404783d2 0xb3c4b041d78d82 0x99c46d858e83ef 0xbe438e8a648513) (w 0xa8e2448b128527 0x532162c4650949 0x2fc0a042e58fde 0xcae1f380c485e3)) (q (w 0xd360f282cd13fd 0x247a1e8c20f14bd 0x20b441a83e7886e 0x14441a7886889c3) (w 0x116e08f845a89c7 0xf6c22680b70785 0xf6e16989f88787 0x1d1c3a983a914b9)))) (q (q (q (w 0x27ca226c7570e96 0x35c3e68a890afa 0x19fc42286590c1a 0x1dda278c3a90caa) (w 0x103431b44fd901e 0x92c44b450b8812 0x3bc0e780150406 0x53c07882ef013a)) (q (w 0x86c10f8ba6839f 0x276a10dc2ed05d6 0x7dc3bf424b898a 0x56c0b386bb0dee) (w 0x21520fbc7b902ca 0x564344450d8aee 0x1bdc0ac87128b43 0x45c08d86328b6b))) (q (q (w 0x17a60f88b988237 0xa2c58e45fb9072 0x73e0e782ea8c07 0x38607080e30c65) (w 0x238a071c5210fa5 0xafc417465b8752 0x1cfe3db87768d83 0x1db227ec76309fa)) (q (w 0x244a3dbc7ad0226 0xc0c22b47ef9376 0x16ac29f853d0562 0x2ac44f343038ace) (w 0x14fe4188b628a7b 0x1ac23f9c22d1552 0x20fc544480f8a3e 0x20fe067882f87e6)))))) (q (q (q (q (q (w 0x41c5664855882a 0x20f44bf487596c6 0xf2c1d8483d9512 0xfca1e5c3f307ea) (w 0x714272487d8706 0x25c027806a838b 0x5ec5174891812a 0xe76261839c912f)) (q (w 0x2266245817f0975 0x226e139815f1355 0x3d407c83411181 0x3ec04480f881eb) (w 0x16e02d89868113 0xd06218843712a9 0x10c606b88471331 0x2b1221bc53907e1))) (q (q (w 0x2d2a29cc25915d2 0x14e4489488b9116 0x1b545c3870c8a73 0x1044351417782ee) (w 0x14e629c89b29183 0x84a3a0c5fb0e81 0x97c29c891303de 0x14e65a687b884bf)) (q (w 0x236e3bf8b0b05d9 0x1ee21a8c3510a09 0x244a0fac38d03ea 0x258c1da48fd8bf6) (w 0x6c41438a24876b 0xa1e28f875e8363 0x247e3ee851f0f35 0x20364fc880d1521)))) (q (q (q (w 0x20e20d8c9130362 0x7a45cc492d83d2 0x6c40df82131293 0x103c22541b19226) (w 0x25760ea8a1e92a3 0x85a4b0c50d1225 0x258e0df8a0513ea 0xbea4b7c86f0fa5)) (q (w 0x33c1f94971831a 0x10bc2c7497d8822 0x14fe29f890a933f 0xa9c5c6853315e9) (w 0x177c30c88710d36 0x14ce23288130226 0x99a0d8c1b11295 0xac489425f84be))) (q (q (w 0x237e01388de84cf 0x218a4d4cb750e0d 0x2354103895d14da 0x218e0ea82350ae6) (w 0x263a4d9c9dd1225 0x15cc132826910c6 0x282428c4573846a 0x7044b248039006)) (q (w 0x15b412f826290c7 0x259624b84e084bf 0xbca26ac4d51575 0x55c35742f38522) (w 0x5be0b786eb0e0a 0xbca375c575175d 0x60c15142f3830e 0xc4e26883128547))))) (q (q (q (q (w 0x2d3a1e8c3d114d5 0x6442fc498f96be 0x17e624c8a588323 0x21524ddc1591781) (w 0x10e41a0485584f2 0x258e2bb89628683 0x234228bc8030a2d 0xc2c1ce48038932)) (q (w 0xfe0d2803e873b 0x192144c56d0511 0xc3c1ce40658352 0x1960bd80648353) (w 0x26621cec5771125 0x1522449c115008a 0x2e0a181c54b0606 0xb4415888b90786))) (q (q (w 0x1526207868c8787 0x2de245cc2d514d9 0x20ac57d41238246 0x23464b189129057) (w 0x1b44eec8bd1225 0x1adc03989f693ff 0x22be45782f88d6f 0x2433c80e504d1)) (q (w 0x1ea2134c00f14e2 0x285400647a985a2 0x18c412f43118622 0x18c6084837684bf) (w 0xc5418881e906d1 0x28544ad84c51472 0x228a1b4c55b0936 0x8524adc3ab1142)))) (q (q (q (w 0x2af40cd48a19142 0x13141df85450dd6 0x26aa0cdc571155a 0x89c36d816104f2) (w 0x1fc2a580ab0112 0xff41fc83fb0c66 0x139c523806d0eaa 0x6d458b8a51144a)) (q (w 0x1bac3e8857113b2 0x28022a2c51f1226 0xf44506824b09a6 0x13141888a6f03d2) (w 0x134c2a287b889a7 0x126c2b884c50fba 0x1516489851f0932 0x244c2a283690335))) (q (q (w 0x146c49b43699732 0x28e4441830f0a37 0x1c9c0f48a1f077e 0x1e4c24d85710496) (w 0x2e6426286eb06d2 0xefe5cc84c5157a 0x2ac06580fb0d9d 0x279415b81e1159e)) (q (w 0x21bc03687470a96 0xff41fc83fb0b4e 0x29440ee8a230226 0x2c5c3af84e70a1e) (w 0xc444ad81b513b2 0xed42b883bf141a 0x126c1b4878d0fa2 0x244c5cc819b098a)))))))) (q (q (q (q (q (q (q (w 0x49c028814881f7 0x8340a140518256 0x1b2c1418770824f 0x7760be87308337) (w 0x1c1c3c681130ebd 0x92e0f4824a841b 0xda60f488a113b5 0x1fa02bc0570255)) (q (w 0x1c4a095c0070016 0x37c3e041f783ee 0x9d43ee43b59226 0x1f721dfc7550efe) (w 0xf8c2b243f98a3e 0xfee0a9873087c7 0xff656a820f125d 0x1a9a2a2c27512fd))) (q (q (w 0x77a2b8c7130446 0x11943ce46eb8c46 0x69452a8a2a8e63 0x1ba416487729107) (w 0x1440a142c990fe 0x1cc6398878c80a3 0xb2a304c2bf0c11 0x135428442cb848a)) (q (w 0x89c28644d58a02 0x29a280c4c10a76 0x10b420045098076 0x13141db84d48ee7) (w 0x54c38e840290ff 0x1b0c14187168807 0x1b8c15e84909143 0xd860c58360925f)))) (q (q (q (w 0x2882201c40302e9 0x1cd42fc88c50352 0x1cd654e888e8353 0x1aa230fc22d0c3d) (w 0xa3c56149378752 0xcec25f495b8ada 0x194c44a433b886a 0x25c03d806a886b)) (q (w 0x1b1451081d9012a 0x122c4b88837091a 0x20d2246c4870906 0x69c14889050a12) (w 0x142624384830916 0x25fe3a58bcf0e15 0x217a4ecc18b106d 0x123c28249db892e))) (q (q (w 0x89c1a2871503c2 0xe841d48b730552 0x42c15e892f0886 0x1b8c3818705136a) (w 0x123e328861708be 0x122c38acafd0dd9 0xea41c08798925f 0x564220844313c2)) (q (w 0x194632887e50212 0x24ba500c5210de9 0x1bb2328c45f0ca2 0x492500c48b1402) (w 0x14145cc412594c6 0x1ac0478209144b 0x122c24b804f06ce 0x147c3ed404f890e))))) (q (q (q (q (w 0x12b4027809680d7 0x12bc2568095095e 0x1ee03d8912809f 0x27ba047ca171069) (w 0x1b8c381848f0c46 0x4e415840958e0a 0x39a04bc0f7128e 0x298c092825904ce)) (q (w 0x174a04bc0a7012e 0x29c04b8a7b03aa 0xbac05d8826812f 0xaf431185d50266) (w 0x25c381848f0216 0x16ac38486e30e0a 0x120c22f84970932 0x5bc4ed84ab095e))) (q (q (w 0x29a04bc48b009e 0x122c25584af0906 0x7544a48a708177 0x2b4c42c8217042a) (w 0x2ec2458913042a 0x278435b8a908177 0x228c0b787e51402 0x8540f2821703aa)) (q (w 0x12bc25580a71226 0x25c05d848b0906 0x257204bc9db009e 0x1c8a085c0a710b2) (w 0x188c08582b705d6 0x8540ea81e5012e 0x29c1358913042e 0x12ac25784830176)))) (q (q (q (w 0x25e245804f02de 0x29fa053c3111759 0x39c04080ff128e 0x25c0958b85004a) (w 0x120c25784ab009e 0x84a05dc4990916 0x1fc02c80bb04ba 0x4ac5c2802501ce)) (q (w 0x126402780970102 0x12ac25784830916 0x1663118688809f 0x1b8c3828703091e) (w 0x25e43d89128103 0x1ba205dcb010535 0x1d12085c109153a 0x196406b862b0d12))) (q (q (w 0xa6a092c9b5171e 0x20d41a1813990e6 0x82625581d90176 0x1dbc03983a90d39) (w 0x16212cc75f0d5a 0xea43c080598ca2 0x1cd2092c45f024a 0x49437386f901ae)) (q (w 0x204085820904b2 0x122c22f85ab02de 0x20613584991582 0x2ec04080371069) (w 0x13c0ec89db0956 0x2ee3bd88348103 0x49624586f31069 0x16ac02c83131069)))))) (q (q (q (q (q (w 0x16609287d10932 0x162104c7691069 0x2ec092820902b2 0x16624c8ac10fa2) (w 0x1641a18337012d 0x13c4ed826b0102 0xa0413e85bc80b3 0x1f7434489bb0c6e)) (q (w 0xd1c37b87c30e66 0x188c18083a31262 0x1f9434e88710a3e 0xc9c4a180730bbe) (w 0xea407986bc8103 0x117c519869d0d72 0x1aaa04bc48b153a 0x195c06380d70dfe))) (q (q (w 0xe042d5844311da 0x20435282bd012e 0x122c4ed8a9d08be 0x206014804f006e) (w 0x20435385710129 0x16ac1a180370b1e 0x13c4ed84ab0916 0x2cb402c84991582)) (q (w 0x216c24c85ab011e 0x2ec0ac812480b3 0x122c0b780370fa2 0x12642d58a168103) (w 0x68c581408f906a 0x2c0c16a89b2812b 0xc3401d8033012a 0x13c0408059011e)))) (q (q (q (w 0x2e6204ac4970916 0x163c07388070b46 0xd0c25585ab01ea 0x2c0c0f582d50656) (w 0x121c25780330016 0x122c01d84970932 0x20402c808f061a 0x17bc4894097809e)) (q (w 0x125c58182d50066 0x23c186848b0076 0xce027808100b2 0x25c01981391411) (w 0x125c04a8b0303d6 0x20402c84ab0916 0x23c1a1803b061a 0x20dc1884033809e))) (q (q (w 0xcc2578509092e 0x2a4c5a340339732 0x5a424686c68077 0x1794422814b09be) (w 0x117c22086590caa 0x1f440d887011582 0x126424584af0066 0x110c18c834a809f)) (q (w 0x177c48c8871063a 0x1d5c36e8923082a 0x2d943cc87c70e6e 0x2b0422f804f0752) (w 0x122c01987d10362 0x5545c7404f8932 0x1bec36f877100b3 0xe844718a9e8103))))) (q (q (q (q (w 0x23e56085470786 0x25fc5e687af044e 0x167c24a82790ec6 0x286c0aa82f90f62) (w 0x1bbc3a5872b0da6 0x2560d887011582 0x12443a182791269 0x178411386190b7e)) (q (w 0x2b0454f808f0bbe 0xe4448408f8362 0x25e28f86da8073 0x5a40d88701011e) (w 0x1254014803907f2 0x286c17c82b70b3e 0x1f4404a8313165e 0x12bc0198837095a))) (q (q (w 0x125c2458483090e 0x20201cc5ab0932 0x42c02787e10752 0x69c50d82f9092a) (w 0x6c43808ac108be 0xcc41b87d1012a 0x122c2418487095e 0xe42d58499092e)) (q (w 0x1bf41d48058809f 0x1ea436286350c5a 0x1f4404a8039009e 0x6c45608701106e) (w 0x117c24b84990b56 0x12bc24384830916 0x243c0a540398066 0x16604b86ce809f)))) (q (q (q (w 0xea40274081819a 0x1e8436d87db019a 0x24bc01481090a3e 0xe40b5845f0932) (w 0x1f444ed848b0066 0xe62ac88e48067 0xce5cc80f30065 0x64c4a28099160d)) (q (w 0x12440fe8005044e 0xaf426386ff05da 0x66c3e587b10df6 0x18642e085ab1372) (w 0x23a43f286230bbe 0x9ac0b5803b1582 0xa0c13f827b04e6 0x208c3e38192811f))) (q (q (w 0x98c07289b70132 0x7f40028227128a 0x131c37f82ed0922 0x18642e085ab057a) (w 0x23a43f286230bbe 0xb8456a40059582 0xcc3b7809587fa 0x1404a86f88177)) (q (w 0x5ac01d80330176 0x23c13f827b04e6 0x161358499092e 0x271c00280950f5d) (w 0x12640198273011e 0x16843b84005892e 0x2b542a688cd0df6 0xbac15b88810b4a))))))) (q (q (q (q (q (q (w 0x17843f88033000a 0x2b0447487e50c46 0x5ac24b803b0932 0xfd41bf8028800b) (w 0x1d2a047c3a9088a 0x9ac13989131446 0x334002808f09fa 0x178442285df10e2)) (q (w 0x2b0447487e50c46 0x5ac24b803b0932 0x21c4066808e800b 0x23a42f088450bbe) (w 0x216a04ac4991582 0x902002c059000a 0x1f6c34787550516 0x125c28f8b1d0f5a))) (q (q (w 0x16942a684991582 0x1dd205dc0290066 0x1fd2072c6ed057a 0xec05d80e50a3e) (w 0x165968005092e 0x1405dc5131731 0xb82002c0330b4e 0x1b92073c1bf14c2)) (q (w 0x39c3aa88b11062 0x1bdc3d687db02b2 0xa428f89131732 0x125c01d84991582) (w 0x216c5968005056e 0x131450682e0800b 0x39e5cc80051226 0x169a079ca21178d)))) (q (q (q (w 0x2ee01980e70176 0x146448981b50a1d 0x126424b85ab165e 0x2e62085c0331086) (w 0x2ec2d3810b0a22 0x1401980e70b4a 0x220c48940058fa2 0x244c51682f48177)) (q (w 0x6c44ec892a81cf 0x75428780e68217 0x42c59785a705ea 0x126424b85ab0ab2) (w 0x39e01980051086 0x184085c1b512cd 0x16745978b99098a 0x126442180e705b6))) (q (q (w 0xcc00285ab092e 0x8ec26280ba80c3 0x1844c58b2f0362 0x210c24c84970b56) (w 0x22c2030c033000a 0x177c30c8a8911ea 0x1d6205dc5e10b7e 0x6c405d874b080a)) (q (w 0x252073c5e1108a 0x1d8c3b786e902aa 0x125c3e8803b0d96 0x4960028a8700c2) (w 0x4e650d84b3135d 0x4e4073851f131d 0x1c0424b803b1582 0x25c24c81b1150e))))) (q (q (q (q (w 0x2a1c014812500d6 0x39e03087d1000a 0x210c2d589d916a9 0x39c00284990066) (w 0x4e62908028824b 0x8b41d489830bc1 0x1f5437a87ab131a 0x1f4401d81390db2)) (q (w 0x6c43808ac1092e 0x6ac0928499000a 0x10d4226413980c2 0x4e4364874b0dce) (w 0x140d884991582 0x18424b87d10076 0x11541884139824a 0x177c4388445068a))) (q (q (w 0x1d2c37388950752 0x27ca0b4c6c90eae 0x19f430c88b1114a 0x66e2ef806b0327) (w 0xec0a8806d0ba5 0x169c2898310834f 0x66c3d788b1056e 0x2b04019813902d2)) (q (w 0x186407380610076 0x1c0401481a70bbe 0x1f4409284990362 0x1daa09cc497000a) (w 0xd141a486fd08aa 0x1d0c0aa83a908e6 0x1b2c3b1876f0dd2 0x1f4456080330272)))) (q (q (q (w 0x6c4073849700c2 0x4940148499000a 0x1dac22a8a708273 0xea423983450692) (w 0x1dbc374874302aa 0xcc42186cb0ec6 0x2b0403084970fa2 0x126400281b101ce)) (q (w 0x66e09c81250052 0x8b40c9860704a9 0x1f4401d803300d6 0x1c045608061092e) (w 0xa424c80050362 0x66c09c81ad024a 0x1ebc4288b5a80d7 0x125c03586ef0da6))) (q (q (w 0x49438080610fa2 0x6b424c80050362 0x1132035c19b0272 0x1b9c0b48b5b0ca6) (w 0x1c040cd806b0d92 0xec03080e7024a 0x125c00281b10fa2 0x1624c8ac10066)) (q (w 0x125c064808f10bd 0x177c43884991582 0x1eda030c5e1108a 0x125c030820d0a3e) (w 0x221434f872a80c3 0x244c359806d0306 0x1ddc0af8bbb029e 0x834089874b0362)))))) (q (q (q (q (q (w 0x1401984970202 0x1c8c0d8868480d7 0x20dc4c48ae6811f 0x1d14442891281cf) (w 0x39c047867500da 0x78c0a5815102a6 0x2b04019806100d6 0xfa030c0050932)) (q (w 0x2214362869f1622 0x58c03686a31226 0x44c3f6815102a6 0xfe0d886cd0da6) (w 0x1114035c37f07e9 0x177c2f08871108a 0x1b7408983a9007e 0x18436786d30d92))) (q (q (w 0x2b0424b80050066 0x126456080810932 0x1314085403f8fa2 0x1865cc84991226) (w 0x2cbc040c9891731 0x16ac01f808f80c2 0xcc42184970932 0x184597403f800a)) (q (w 0x125c2d5808e80c3 0x126400280331086 0x39e0af877e811f 0x44c54481930c0d) (w 0x1ec2085c6d30dba 0x26ac089838310aa 0x39c3ed822d122a 0x252073c4970a3e)))) (q (q (q (w 0x1dd4106879902be 0xcc08580e70f1a 0x2b0445d808f0ffa 0x1f4424b803f0932) (w 0x2afa047c0051002 0x28b4503821709fe 0x93414c81d51226 0x157c421897a812b)) (q (w 0x2e6401985a7011e 0xc24276899e81cf 0x16ac2d3809501ce 0xfc24c80331086) (w 0x23e04780051002 0x1dfc36d87b70fd1 0x125c01487d10a3e 0xfc0478095856e))) (q (q (w 0x1692047c0051002 0x2004019808f012a 0xfe596803f000a 0x1a407b8035001d) (w 0x52400580af0422 0xc3c06180510286 0x2bba034c5611152 0x84410581450152)) (q (w 0x169c002803f02fe 0x7e4489408f8066 0x279204ac0330b4e 0x2542d584c5036e) (w 0x292c05f8a1d0932 0x1574002803f02fe 0x23c59780330b4a 0x169403484990b56))))) (q (q (q (q (w 0x1401f817f0b4e 0x25624b80331086 0x2440a280a900ad 0xd4079836d06e6) (w 0x15740478b2f012a 0x16ac2d385a500d2 0x12640198843092e 0x15e002803f02fe)) (q (w 0x210c24b85ab00c1 0x15c16f84990066 0x58c3594061800a 0xc445d540698eee) (w 0xc940ed84e4811f 0x290401a81b301fe 0x12fc47889550186 0x29c4898341036a))) (q (q (w 0x125c24c85ab1732 0xfc0bf80331086 0x184002805705be 0x146414b831080af) (w 0x125c2d583150676 0x12fc2d3836d1086 0x1401f817f0872 0x15c01985a50abe)) (q (w 0x18600280330102 0x125c5cc89a10621 0xb7c01f80570872 0x10c2002c00500c2) (w 0x564239806d06fe 0x261416b86f71146 0x7c41d487550efe 0x1eb43ed85fb176e)))) (q (q (q (w 0x244c5cc87d10f42 0x1424c80290a3e 0xbfc489403f892e 0xfc00280331086) (w 0xce4d48774800b 0x21141f983790ff1 0xfe3f2865f0bc2 0xe601c824310d9)) (q (w 0xf5202bc4c515e5 0xf9c4654061865e 0xe61fe80388103 0x1dfc35d81630e25) (w 0xea42788b8c8123 0x274c19f8314812b 0xea4089844481cf 0x1a6034870a81e7))) (q (q (w 0x1c4c3db81e30db5 0x1c645a188e88217 0x56437941258dc2 0x138209cc77b0e1e) (w 0x14843764149800a 0x27d40e08ab882c7 0xba4297859482d3 0x66e28f86ec8327)) (q (w 0x69e0f883d11491 0x6de293852d0cc9 0x3a0f1c0cb0fd9 0x60c0d441eb85b2) (w 0x7e60be82fa8353 0x82625c88ef085d 0x94a105c11f1279 0x15b4132420d84f2)))))))))) (q (q (q (q (q (w 0xafc1544241851e 0x9661f48bc28487 0x2ef212ec17d0e39 0x70403e426580e6) (w 0x99e32283ca80fb 0x2eea13ec1b110b5 0x224c0a5428182ba 0xaa623286c08537)) (q (w 0xb6e23084630c21 0xb7e59e81810d89 0xb461688a5f1731 0x244a170c9c90d55) (w 0x33c3aa42d185a2 0x250406442e98db6 0xc3626b86788603 0x322189c4790aad))) (q (q (w 0x2ec0a5431d8a96 0xcae52980c8864f 0x6344d38ae10411 0x8ac1534209800a) (w 0x2a540a8422b8582 0xb0606b8113163e 0x1b42197c84f1331 0x41c37d4337929a)) (q (w 0x54c24b84748677 0x4e60b5816f0272 0x216c0ac819b0b69 0x21f44cc41598fa2) (w 0x19a432f85e50c8e 0x3ec468416b81ae 0x1b5a0b7cb99098a 0x6d4269419b898a)))) (q (q (q (w 0xcfe07d85ab11b2 0xcfc1dd83690619 0x16ac46c81b5098a 0xc2428d433f81f6) (w 0x125c00280fb0c0a 0x18ec28d4343898a 0xd0c26d84c5142a 0xf74005824b0e92)) (q (w 0x66c46c81b5067e 0x1407d85ab1226 0x5bc2628497142a 0x2b1c4cc416f9732) (w 0x66e06b806d157e 0x85c4578a1b14e1 0x58452689e88497 0x5d41fd8b3d05be))) (q (q (w 0x5b624f815302da 0x100c1fd8b4513ed 0x288402f8b1482eb 0x1561cc835500aa) (w 0x79c029803514b5 0x2c0425a8913042a 0x158a01ac07b0962 0x142d58ac302de)) (q (w 0x29840d540539482 0x2448986d70382 0x12c402982971602 0x79c1a88b9880bf) (w 0x79e4a4821480f7 0x244c4fc807b00fe 0xce41cf836d00be 0x12c458080050b56))))) (q (q (q (w 0x1a5202fc053052e 0x16ac2c3807b827e 0x2f7216fc499092e 0x16ac02f82df027e) (w 0x14e02984991482 0xc445e83250389 0xe6c24c85ab0116 0x1d542da884080bf)) (q (w 0x1f4428f803b0efe 0x278c0438141056a 0x273c45e8853035a 0x244c0f4802b177e) (w 0x29b402f80f7018e 0x16ac2c38bdd0356 0xa425a84ad092e 0x9ac25889a100a6))) (w 0xae24c828f052a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(2,16980386015),(4,125355869667463),(6,125355869667467),(7,125355869667475),(8,657604719695413264),(16,161630893957143),(20,15101321294),(21,5050926655076829897833428794155156),(22,2332739577330310856690096788619295),(23,75263971203753460492591283),(25,105563317452833),(26,75263934310261461561254027),(28,9335174032860487844056),(31,710606902247952746125117874198),(33,2535548817783202240660741470543901),(35,1058470169931014317),(39,27808651527870649867649046),(40,544759510679549847462585991314),(41,9187491981233088569488),(42,37887561966790435457993549101581672593),(43,1108019114767769747),(44,1245208),(45,119860794843279),(46,11745321099),(48,136128400686889749762659555718424179056646),(50,68009752032118603607384209),(52,981890281547448353),(53,12617964804670193491990),(60,193138594659002634868287946758),(61,9076897096179472056532),(62,1058448728514502791),(64,68917073752787660265693329),(65,8929066404873044705419),(68,65288783350142316842197135),(71,119858311528527),(72,105562780860449),(73,76171071383316655280201876),(74,299616249518986732075724759071),(75,10201194520),(77,309514329630138465305336471574),(78,708186330525489717430808944659),(82,916177787583101432530488442964),(83,14631141544),(84,8117414157133615882380),(93,86747548518508491603918870),(100,1982578),(110,9076622340865188372615),(112,968374535333167216),(113,15704391759),(114,864776895597092923),(115,1094503917369893068),(121,104576326557677776622018591),(122,564567458592767445992035500180),(125,16309280983),(133,86446239720615224447524929),(138,1825580289944514897476308764278790),(141,842259452384034928),(142,986374640459890766),(145,986391134678147211),(146,708177872841491408119566884896),(147,623988277804297944960393756820),(148,3383607),(149,9866182799),(156,1013430325567782945),(159,1990883),(164,1139536065151049873),(172,12886179873),(177,10469859356),(180,1117027962686136455),(181,106690950599804599530684447),(182,1121502420288675873),(183,16309297375),(184,85771571437601),(186,8265010626071288881185),(187,123158188458017),(192,106114483200145),(200,32040223802813787805122570),(201,7708107968795989421022639869624376),(202,23757406307),(203,91819019944070),(204,94018043199622),(205,4584376756365606305445833085288479),(206,124804368777350),(208,14905419600110310195234),(209,95117554827398),(211,1135036313881764015),(212,8412728729587934273681),(213,16242262243),(215,161630893957126),(216,1581239),(217,96218610016391),(219,37783101264017565484982304),(231,239478555724302879372056982676053456799775627191435274),(233,113652309244507547402698824),(235,5801155429879026014521381324292113),(238,106114483200153),(239,96722736381154319414001696),(241,86441553675610017862246425),(243,11745468558),(245,8412584596254762442899),(250,15033565265),(251,123157852586017),(252,106115221397657),(260,9335174022963675013265),(261,986394433817034909),(262,11437526291493953937430),(268,106115422748829),(269,7870367244415686452791706793541649),(277,11585073224685896048666),(280,36272091640008663909163026),(284,1094477525801844870),(285,9003105606939492958390),(286,133053390700723),(287,133053122240658),(288,1121496924475826326),(289,11585118263981107396634),(292,14020088496554242416693),(293,9187505475537014620302),(300,606662256222175263997708968090),(302,106114214764697),(303,136901748523191),(304,828762947891413043),(306,2535526529422292022065112981692433),(307,1010262439420710375717817466898),(308,74357350585468242915295384),(311,123617129618052973334986786),(318,1499200),(320,10551893411576533925905),(323,12483174458),(324,75264192524140601371189414),(329,8412584595155720601753),(333,26125345419253054536899987026500122338348176130054),(334,1116994424628682904),(335,1116998273120706712),(337,8301958157414907936913),(340,309514329630111447007919161370),(345,76471457997153916479946886),(352,284755831075917288663582760974),(354,12987070831177367224352),(355,114859759342597481028821024),(356,1135009371148263485),(357,1000293334364073784938147889181),(360,16980123835),(365,117269494288334069109948482),(368,819734300642762767),(370,19647110820264355939172366),(372,819738702582046743),(376,66496823744058005826723980),(377,869298093518168209),(382,1468216364308684806),(383,8966144564247907492015),(384,1818738),(385,73450582456313818746601626),(387,14794739153262386675778),(390,134702188298408),(392,129207247405224),(393,1139534415481421978),(398,1108009767241400434),(399,9076798001594171072659),(403,477879613958434222971333853206),(405,1121520566123511922),(406,279803768724115271212572344337),(407,215418191410521430734661664782),(408,1116998272918601785),(409,609135416291474911569611686038),(410,9076847545038497456278),(411,1013393482733314071),(412,9298280544713001541833),(413,9150287688076464742427),(416,76473487373228242582053017),(422,106115422871725),(427,8634076146023963771018),(432,626472622208469602208008642713),(436,1058470171877171373),(440,1058467422225785007),(443,29319845736435318991872026),(454,9664471121),(456,101167352111254),(459,12765583798204147130397),(462,453138950417373309717425946650),(469,8670987648018593210506),(471,16711901399),(472,12470512453668838203410),(473,68916704768357243251392650),(474,1004420926685913241),(475,136904366031017),(477,9187577560622870315190),(479,1116998272918880313),(482,73148203431966121018425546),(487,1010270902270517682980631511090),(488,1058470169796796589),(491,10884029392041627942946),(492,102265051004955),(493,8412566580757211185309),(496,8412701704141543784598),(497,138555110105305),(498,134706416558269),(503,309521584070549424160954171448),(507,102265051283483),(508,16643981391),(509,106114483200033),(521,168796671290074395025922142542957067337753),(525,1116976276981882958),(527,1139547611231772854),(529,8412728729038447386839),(533,1026940026482163865),(537,1121521666105114777),(539,35063091916325800731099158),(542,1835104),(547,15772115115),(549,12987070831177165439005),(557,8117553796212875288733),(558,999919527894032538),(566,122408351372412926619615298),(571,1414234198319259698),(574,1026942225773822109),(578,68917073752784907527233681),(585,15033172047),(603,1067476821644869837),(609,1013431976446304413),(613,206716307021912),(614,277331515939561726010775109666),(615,1544764912113598486),(618,129207784521896),(623,12618117929806504124441),(625,9335110967619747274927),(629,1621357445551554600),(633,1117027962686079142),(640,111834013960417611940257874),(643,1392655),(645,123314123386405015691821122),(646,100617260753046),(650,1058458625931321514),(651,8929291613443661979830),(652,130307833036972),(654,107),(661,36574175444400737622622240),(665,2535585955985303143781221217329166),(668,1008923974476628057),(670,37782289539703984942719001),(671,37781108803955435071840278),(674,96718677800160054364004384),(676,36574286124867380379582496),(681,37783211917454912755327005),(682,62476231120297846563851675032787419202),(683,1013430877135978650),(688,136355885498580),(689,138554908754132),(690,138555110105300),(697,1094477526070411414),(717,73450914538247790918066351),(720,11806208973589243486237),(727,14351864145614343323654),(728,609134810942670958924904456214),(729,14499438098204019736582),(730,85769423691809),(731,14315123789751604543522),(732,14942159955973048975366),(733,15089733908562725388294),(735,3449143),(736,3514655),(737,3547451),(738,309517654212945806846964482062),(739,1135030261869674529),(742,3350805),(743,3514649),(744,3547417),(747,3416349),(748,68917073743777711762178193),(749,3547421),(750,1292586425543950368),(753,2434136759790973803798492227059736),(754,3547423),(755,14499591230488700059682),(756,12550791339),(757,3187043),(758,3186983),(760,14942313105852063088706),(763,3350823),(764,8412728725739174199456),(765,12550856879),(767,277328793864097631546246447120),(768,262466865186225991416331452422),(769,833266547921461360),(772,37782916774043986778521632),(774,3547447),(776,14315123807345938333762),(778,3350841),(779,3383611),(780,3416379),(783,37783396492986988307603485),(784,80273610948638),(789,3547457),(791,68917073743773313178796185),(792,29319845736435318991872029),(793,80273610948720),(794,94569275555868),(795,15052993570294320398402),(798,1121502422637977753),(799,3383631),(800,3187027),(803,3383639),(805,284755528881373903497283764246),(806,3514711),(811,3514715),(813,86744892187379471762055193),(814,128654404550762),(819,3579064710499651502097),(821,73148424815414653407125661),(827,277331515939597768003812868140),(828,125356339462312),(829,3383667),(830,3416435),(831,3449203),(835,503638508511097502809284319162434658304034),(838,36574286124867380446691360),(839,287236849089221411937397956634),(840,309521584070535900715876286496),(843,8633923006042299809964),(845,3416445),(848,1116998273120780461),(852,4464634531228745654297),(875,124259780649095),(885,124528030232290790432243744),(888,123155772473377),(894,102266125484090),(895,8681480432176133911903036615426074),(896,117659959230487),(906,1277980),(910,106114214789273),(912,37783211921949165929889821),(915,80273610948686),(918,1008886590141939808),(920,1135026959375114318),(924,123158187851809),(926,9298028302445965353084),(927,981890282352754721),(928,12550856816),(936,11745444009),(944,9150593984536695742522),(953,75264709069012260095205526),(958,1053965470992777249),(977,16576872534),(978,1135030266030686301),(986,123156846411872),(987,981886980864598043),(992,8228072111824878903446),(996,1062978719373934731),(998,12617969311018801094687),(1000,30),(1009,1026940026280878283),(1010,3383583),(1011,2629919),(1012,2398346975798534291481),(1013,1117015863091658841),(1014,10551947470165694996502),(1015,129205167079578),(1016,3449209),(1017,37783174879836731571675161),(1018,864776897878794299),(1019,26599578134303431016497166),(1020,12986944725439260139551),(1021,64986515114354248252702858),(1023,33853022344527157685223464),(1025,609135416402128351112214003857),(1026,1058448728514674830),(1028,981870488190722141),(1029,86441553801713007995387935),(1030,11745460392),(1031,9664602128),(1032,8228076619821613260947),(1033,10551947470165694996494),(1034,106114214731921),(1035,11437526296992653131814),(1036,129758144094347),(1037,10551974489564368805902),(1038,2629947),(1039,309514328670813196232205615135),(1040,8412728728488691105946),(1042,1818839),(1044,3514721),(1045,11843354684208932642848),(1046,8412728729588269785233),(1047,284752808613717738307371589654),(1048,2580767),(1049,15705227350),(1051,139101174341792),(1052,12282355882),(1053,29319845722916825407553568),(1054,309519768837001462063827255318),(1055,284752808613717738307371589657),(1058,3449175),(1059,1292580927314640918),(1060,26599578080260235488083990),(1061,309521584070549423609117614102),(1062,2547999),(1066,36574249186331140179812377),(1067,12654903332112488210463),(1069,1572928),(1070,1139547611231617208),(1071,1785946),(1072,106115422945453),(1073,1108009766637396103),(1074,61579161247777),(1075,129205167055014),(1076,1062978718233223343),(1077,2580791),(1079,133606502391978),(1080,3416411),(1082,37781108803954885181751310),(1083,26599578080260235488075790),(1084,1916958),(1087,1121529913650381002),(1091,11437499272096421175334),(1092,129206173802669),(1093,9298217483321491464364),(1094,37783211921949166198521888),(1095,2332704912893443004169322554933270),(1099,65289410557456870878118033),(1100,9335065933272942092441),(1101,2398324455051618361358),(1102,67706118485021866007650355),(1103,129207784136843),(1104,1116976274834137118),(1105,129205167054990),(1107,34758831188952601950732314),(1109,139102986403957),(1110,8191345281055680061587),(1111,869290946961080462),(1112,11585073225236054728730),(1113,1693488162481840216),(1114,1135043461780512846),(1115,1693481561116835896),(1116,1139535512979595432),(1118,129204361732238),(1119,7084252354570109820987),(1120,5608458770086332391440),(1121,8929282601297611768013),(1122,1026944424662982860),(1123,29319698112917294823981078),(1124,3579078226246335963158),(1127,1135037412252590240),(1128,15168356535),(1129,76171514222288910174322900),(1130,1094477526070542490),(1131,1013431976714641568),(1132,9076892588181529346182),(1133,96723363592960381469196320),(1134,12987016787981636993041),(1135,1094477526070321287),(1136,702645109988270111),(1139,931007081019916737689854804024),(1140,10551929440923711389721),(1141,1094498968359362743),(1145,1292566082363932698),(1147,75264709082526907604025494),(1148,16926990841650492131688462),(1149,11806479192865420607517),(1150,1532087),(1151,29319698144468883111936022),(1152,869298094524833945),(1153,1135044011536949417),(1154,1026944424662892697),(1155,29319698112917294823981070),(1156,2040030),(1157,10551803340134145040406),(1158,86445058993886516537311264),(1160,1425487),(1161,174),(1162,26296202859679909463449626),(1163,16926990841650492131721238),(1164,26599578080272879938953242),(1165,12987052816778052313120),(1166,1139516820946133145),(1167,2031736),(1168,16711950551),(1169,10551929453568162258970),(1170,284744042757759830836367278102),(1171,96218677207186),(1172,1089995367121346729),(1174,129204898619565),(1176,12765561280205473407007),(1177,3579060207452397232153),(1178,11437373169657520209951),(1179,36574286205931623916429337),(1180,1697892797673570336),(1181,36573216146123571549315086),(1183,4990032377290421210482053767151790),(1185,10551893412126692425745),(1189,1818807),(1190,1843415),(1191,7626953570371634206016490371997718),(1192,106390084357094681826557981),(1193,12765709898993713274909),(1194,626472622208501129055070486728),(1195,1139536064882999453),(1196,8929224050653963935945),(1197,1121530462734835865),(1199,1108013066112016550),(1200,12282380438),(1201,124259176734895),(1202,9335079445721829810321),(1203,1017936125694959782),(1204,999917878961684615),(1205,8929066404872709161106),(1206,29319845686869884500394006),(1207,1094504463232532586),(1208,123708011643025),(1209,1058452027854921882),(1210,74357866968201516813566098),(1211,1108013066850345174),(1212,136902150979737),(1214,12618009843414642122777),(1216,11806479192865622065184),(1218,1089974476467519658),(1219,119860794843274),(1220,1139539913106366621),(1221,139104597278893),(1224,64684246315537051739750414),(1225,68916963058801972490772634),(1226,123616834470152191827386402),(1227,133606435012781),(1228,10551929453568162258958),(1229,9187586567821520969938),(1230,12987052816778589241376),(1232,136903694557337),(1233,12618090910408166268950),(1234,284753715345052483775252078606),(1237,16926990841650492131713038),(1238,2332704912893443004169322554933273),(1239,136903694753961),(1240,138554908754137),(1241,103366643785875),(1244,1116998272919207993),(1246,133606435012778),(1247,123615100291544634567647238),(1248,1026944424931295389),(1249,11806208973589042167833),(1250,12214460470),(1251,1490998),(1253,11745239175),(1254,29319808829436374502596625),(1255,129204361502859),(1256,1058449279075868826),(1258,1053944579131539622),(1259,12953550881),(1262,15772000398),(1263,544755278406032920444406988938),(1265,98416425255046),(1267,10551947467966604615705),(1269,788210208669253766),(1270,26296202859679909463449614),(1272,6272586602631016144947),(1273,111829918476942290041921591),(1275,11544100894),(1276,125356071026856),(1277,103366643802285),(1278,842269349062525062),(1279,15772000271),(1281,124258102993071),(1282,1108009767509737606),(1284,9335142475223409205418),(1285,1139539913509134509),(1286,1139539913509036205),(1287,6510223377),(1288,1058448729185837225),(1289,123708011552925),(1291,16510656726),(1292,8302034753246612160653),(1293,136902151053472),(1295,125355869692072),(1296,1026944424327389329),(1297,12349530287),(1298,15839346858),(1299,8670969634721742692491),(1304,128108339781802),(1306,8191345281055680061597),(1307,136355079987368),(1308,1121529913650045097),(1311,1117015863091470423),(1312,14295900304),(1313,963853889651286094),(1314,139101174431917),(1319,34760233285634986286137366),(1323,8412728727934975844506),(1325,1026916933852004494),(1327,129205234262191),(1330,8412584596256037658792),(1331,8412728729584041926801),(1332,8412728729038313152669),(1334,15235121320),(1335,1117016964684177576),(1336,125355869667495),(1337,1135040155125457008),(1339,127558315458631),(1340,12953518113),(1343,101167352135855),(1345,986391134476779675),(1346,129205167055017),(1348,11437499272096421175318),(1349,1022418831984132266),(1351,122609975640142),(1352,11544100942),(1356,11744403495),(1357,11437373169657520111647),(1360,963872585039691799),(1361,15704997946),(1362,122601586999374),(1363,12987052816778924785689),(1365,15705260122),(1367,15705309280),(1369,1058470171944280203),(1370,9076635854963142344819),(1371,161631497936902),(1375,1017936125694886031),(1376,1753174),(1377,9187586568371209437337),(1378,842273747645841542),(1380,106115489833113),(1381,11745411087),(1384,117570471175457090184601610),(1386,1139547611231649980),(1387,11843327642267988451354),(1389,1121518915044106409),(1390,12282355854),(1391,74357866968202067710435497),(1393,16644915320),(1394,11806461178467179749408),(1395,15705047104),(1398,10588822942266880737311),(1400,1392806),(1404,120409073991835),(1405,12987052816778924843040),(1407,102816082665614),(1408,136904567415000),(1410,12654858277971051143182),(1412,134702188167317),(1413,1134992875521056829),(1414,981870488190181403),(1415,15237402448290388369422),(1417,66498483964537087903039633),(1419,124259780731049),(1422,11544100976),(1423,111829881506892948957519927),(1424,9298212975316300472413),(1425,1396214294466838550),(1426,990912328102002771),(1427,6862891410292029530143),(1429,1139535513248047272),(1430,1523770),(1432,106115221364881),(1433,10551974491763392094230),(1434,106115422724249),(1436,1134992874514653262),(1437,1134992875521319005),(1438,1121502421430018193),(1439,76473745663674071198998696),(1440,284753715345052498618726211606),(1445,1062978719844090065),(1446,963853890657984601),(1449,981868291314892833),(1450,1108010867021414568),(1451,10551947454772330766350),(1452,85769423429657),(1455,85772108431393),(1456,11584825526706189361181),(1457,11585118260681968443421),(1459,1117015867252408409),(1460,119857236893723),(1461,12987016787981636984849),(1462,74357867080793157906251926),(1463,67103131445364080509722713),(1464,9335052420824926757018),(1471,309521584070553915114117136413),(1472,8302034753247283249305),(1476,1917007),(1477,9187505475537685831852),(1479,27808651527885493341773846),(1481,27808651491856696322809870),(1483,16913350780),(1484,234),(1485,16912449615),(1486,2064508),(1487,124807523049625),(1488,105562780581921),(1489,65289927079803932852248712),(1490,14967038048),(1492,14630469711),(1497,96720965439677298989531168),(1498,1139539910891790493),(1501,10551893412126692392977),(1503,74357867094297908803322001),(1505,71636972226331059042861204),(1506,10551803340134145040398),(1507,68917073743773313178738833),(1508,113643639274792352479641625),(1509,8265145765399077544083),(1511,284752505349182113926925770781),(1512,1400667868462891030),(1513,12765664862997775466522),(1514,1292583126337929242),(1515,15772115086),(1516,1058471268503060622),(1517,837732760126152755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451796,get4 s2451796 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451796 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc04581e71225 0xfac1e480b3001e 0x2c0425a84ad0056 0x12c44d0849700a6) (w 0x1b5c0d1402b8932 0x6ac01a891313f2 0x268418a802b0182 0xe6c1cc84b11602)) (q (w 0x273c49f403580a6 0x12642d584d5130e 0xee24b83990736 0xec26c8bbf1225) (w 0xfa42c480350622 0x16ac14783150056 0xe6c5808499092e 0x12c44d080530732))) (q (q (w 0x125c4ee83108057 0xfa407f808b1342 0x16ac56180050ac6 0x12d4029802b0962) (w 0x1dfa015c16f1732 0x16ac5aa40358216 0x1264468403b8932 0x14540f4891280a7)) (q (w 0xd9401d80530356 0x234c0ed8299073e 0xce401584b11602 0x17e0b780050b56) (w 0x12642d582690531 0x17e520805e810f 0x2892045c20705f1 0x83c489824b00b6)))) (q (q (q (w 0x125c580808b05f2 0x29c02f84b1096a 0x12d424b805f1436 0x23e24b808e80bf) (w 0x2224489805b0495 0x2c0425a84971732 0x286c04782f90962 0x244a047c029096a)) (q (w 0x69414c8b99125a 0x244a060c08f0056 0x16ac27283251396 0x21c0ed81d50932) (w 0xce402f808f0182 0x2c0400285ab02de 0x1bda02fc02b0962 0x1b6c3d687550a7a))) (q (q (w 0x97a043c7130fbe 0xf44445408f80be 0x1424b8b991222 0x22244c240c18052) (w 0x20140f8831100b6 0x13bc26c8913092e 0x163c04780c10356 0x16e2d584b100be)) (q (w 0x270c13f82050999 0x11a4175859505da 0x13c15f869b0c46 0x57c1d485df0fca) (w 0xd43db876d019a 0x1dfc36d87ad0e66 0x147428f87d10fbe 0x1424c805b1582))))) (q (q (q (q (w 0x17c2c6854d0056 0x32401485ab0962 0x17c25a82fb092e 0x147c014402b82de) (w 0x9ac51183be80b7 0x24435d82651226 0x1f7c3bf87ad0eda 0x125c014851f0e26)) (q (w 0x1ea02fc0050056 0x159424c84970b56 0xb0203dc0050056 0x1aec3aa84c100e6) (w 0x147c5a587ad0eda 0x126456084971732 0x17c46780290362 0x1ec0648005096a))) (q (q (w 0x1ac5e9405f8fa2 0x177c2f08871108a 0x17e520805e80d7 0x1ee358851f0d75) (w 0x2d5c0488b350ded 0x14d434185e51332 0x166c26080c914e6 0x17c3aa81a70db6)) (q (w 0x2b0449d85ab142e 0x2e64002807b0932 0x244c28f807b00e6 0xea417f80c880f7) (w 0x285c560805f00f6 0x1f7448984990b56 0x2ea203dc02b0a3e 0xa43e8807b092e)))) (q (q (q (w 0x188c0368b0e80f7 0x1d02047cbb31146 0x17c014807b0a3e 0x3063f286ea80bf) (w 0x2e6448983691115 0x90a07fc005092e 0x21a40f0876d0f6e 0x2e7c049877f0a0a)) (q (w 0x1b6c37b80550186 0x193432b84df12a6 0x14d434186810b86 0x244c0648a730752) (w 0x1e843d687df0fba 0x288428f813f1732 0x1f4407f84c109a2 0xac02f83990052))) (q (q (w 0x126424b84ad096a 0xdf447f402b800a 0x104401f814f0706 0x17745dd4055819a) (w 0x21bc064405f871e 0x3fe43582aa8127 0x42e45a8b390d19 0x3220e2c5670191)) (q (w 0x131406441d58a86 0x90e298856083cf 0x322125c5310ac5 0x14c40d542398472) (w 0x97e2a080c88357 0xf1a11fc531047d 0x156406442658a62 0xad61e080c884d3)))))) (q (q (q (q (q (w 0x322160c56f0191 0x14c411e4235846a 0xb7e2ad80c8847b 0x234a11bc2370191) (w 0x23ac06442ff8a62 0xce62988958864b 0x230a19fc5310789 0x14c44aa43438a62)) (q (w 0xd262988974868f 0x20a1a5c3bb0191 0x14c41f240838a62 0xd562988a7286a3) (w 0x26c21b2c5311205 0x2b5406443678a62 0xe6642e80c886d3 0x3221cdc41f0191))) (q (q (w 0x28e406443a3937a 0xf0629889848777 0x32211dc23b0191 0x14c447343c3932e) (w 0xf1e59f80c8878b 0x2db21e4c53115bd 0x14c449443cb8a62 0xf5629888b487a3)) (q (w 0x2efa1eec8d50191 0x14c428b43e58a62 0xfae4b780c887cf 0x25aa1fec5730191) (w 0x14c41a044038a62 0xc0e18180c88683 0x2822202c8df0191 0x266c064441f8a62)))) (q (q (q (w 0xd862988360885f 0x322218c87f0191 0x15c06440fb81f6 0x39e07380c880af) (w 0x19aa01cc0390191 0x236406444358a62 0x5be0b780c88883 0x42a064c13f0191)) (q (w 0x204416410b8a62 0x12e403d84be8103 0x4fe0fe82ec80f7 0x2dfa221c7f50ed9) (w 0x56c388444d84ea 0x196c47444558dea 0xc8c0dd84e488d3 0xc2421283468377))) (q (q (w 0xac4164473861e 0xa8c4824475978e 0x30c09e85d88547 0x19c046862e8187) (w 0x3da01bc0371382 0x23603389050186 0x1652061c1830909 0x5fc5c040f78d36)) (q (w 0x22641b685a6827b 0x69a241c00505ae 0x404592448583ce 0x123649c8580890f) (w 0x123e198879b0eea 0x93a246c2750919 0x42010c2510042 0xc72008c72d02ca))))) (q (q (q (q (w 0xfa458480c5015a 0x50c055823e815b 0x22c50f40c58562 0x8fe2a786a88117) (w 0x6aa085c10b0f35 0x85c1098abf03d2 0x12460df89f907d3 0x7c40d5428b8516)) (q (w 0x133a24acb170ea2 0x101c4e389a3045a 0x12be521878e895b 0x1242258c8c10d69) (w 0x2afa248c5ab142e 0x84c10b81f10356 0x1f40ce83aa8967 0xc2c27682fe80fb))) (q (q (w 0xb2445f8784896b 0x131e28f8792898b 0x1f12267c82b15c9 0x11ec51a44c7898e) (w 0x103c29544d1892e 0x131c0a444d384ea 0x1fb40898bd48293 0x1314164875c89af)) (q (w 0xe60e280388593 0x1882262c85707e1 0x131c0d440118022 0x131c0ee89f88353) (w 0xc3c1a7833e89b7 0xc562638314867f 0x10aa26fc4c70fc5 0x131c410442b898e)))) (q (q (q (w 0x13c626388c489c3 0x24121d9c4c70765 0x131c00744fd898e 0x36263800c801f) (w 0x11f2004c4c70011 0x131c1a3447d898e 0x10ce2638432868f 0x19e227fc4c712ad)) (q (w 0x131c1f04509898e 0x143e2638a6487c3 0x299a199c4c70665 0x131c50f4515898e) (w 0x146e26388028a2f 0xf1a293c4c71325 0x131c53443c7898e 0x14be26389c08a5b))) (q (q (w 0x296a298c4c717b1 0x131c5c5453d898e 0x11d626384748a83 0x17e21edc4c707b5) (w 0x131c52b4543898e 0x3d626380f48a8f 0x25922a5c4c714e1 0x131c1a04559898e)) (q (w 0xd8626383608683 0xa4a073c4c701cd 0x131c0f54293898e 0x826263820883d7) (w 0xea040c4c70101 0x131c21a403b898e 0x11ce2638472886b 0xda151c4c70545))))))) (q (q (q (q (q (q (w 0x131c0464037898e 0x30e26380c2811b 0x22a211c4c70845 0x131c145408b898e) (w 0x836067820c8517 0xd7c077806101e1 0x64e0c9858080c3 0x136a263c71d09b5)) (q (w 0xf6c52f425d84ba 0x14c6036853089b7 0x282c3a8854b09e5 0xb0424281f10736) (w 0x147c3c3448583ce 0x117c25144f38f12 0x157600285ac8ab7 0x115a15ec2bd16c1))) (q (q (w 0x53a1d9c34f0766 0x1de22afc5e51596 0x12ea2b0c7bd05a2 0x235c0a48483073e) (w 0xc02241c48b000a 0x16ec133416f82de 0x1d403b818f0142 0x24d406b83d90706)) (q (w 0x1f4449189991536 0x102411840a189e6 0x11c4390890b013e 0x1d3437380430896) (w 0x1d3c38d875b0e86 0x20a427987d10142 0x18a43f281290c8e 0x216c0ac82eb0c46)))) (q (q (q (w 0x271a04fcac10592 0x61c03f40a18362 0x83c1a981c105f2 0x24c1d18213042a) (w 0x6c414e891303d2 0x1d4088814c80ff 0x24e07d849c80eb 0x5660a587e705d5)) (q (w 0x1f42118c5fb0ed9 0x6041f586f70fe6 0x1f7c36d820f040e 0x82417c89790a82) (w 0x6c43aa86bb12e2 0x8240c686ba8413 0x1cc05d8150831b 0x1edc3aa818d01ae))) (q (q (w 0x5bc3e88ac10a3e 0x6c424b84990052 0x5b20c6c2a109ea 0x27aa104c15312f2) (w 0x2cf44e789cb001e 0xfdc35d806d13fe 0x147c0a58bbb029e 0xbd423b821284cf)) (q (w 0x2a2412a826b035a 0x177c2f086190b7e 0x1d5411682a104ce 0xdda14ec1b10a3e) (w 0x1edc3d6817d1012 0x2b0436d83af12f2 0x147c3aa80d70196 0x2c8c19542c98362))))) (q (q (q (q (w 0x1354220844f035a 0xeec07d85bf0dae 0xa742f080c90126 0x1d5410482c904ce) (w 0xa840d8851f0f72 0x66a0c6c7d1031a 0xcac10a8209844e 0x2a44560844f03d2)) (q (w 0x24c1dd80fb09aa 0xcba133c7470192 0xfa410a81ad00da 0xd94548429d83d2) (w 0xb262a082f505ba 0x44c547829d1549 0x8b419383d90592 0x6c40c6874704ce))) (q (q (w 0x52a0c6c5ab0542 0x57c385426791e6 0x1392164c7770da6 0x16ac14681b90512) (w 0x44c13341b989de 0xa260b7809284cf 0x164a197c1e7076d 0x5e419643538d36)) (q (w 0x117c01c8b2082f3 0x140c5e1809e8073 0x7a4023826b0156 0xc342c782390346) (w 0xc5419584ed10c6 0x1124227845305be 0x10c41a58ab3069e 0x3ec2d5839b03ce)))) (q (q (q (w 0x3ee24b843c813f 0x126c2d5828b0791 0x199c35d41a39226 0x2d9a145c51f07ee) (w 0xa2e3e8828b0a3e 0x6c413e80e50435 0x34c31585af0e8e 0x19a4038806f01ae)) (q (w 0x103c46e8907118e 0xf64358879b0f2e 0xa2c3c887250ebe 0x1bc424d8ac10fa2) (w 0x13cc24b81f501f6 0x89c15e877481a7 0x31c3a382410362 0x17942e18b331246))) (q (q (w 0x70409581968437 0x144c3e48213042a 0x2a445cc828b83d2 0x129c2038b391342) (w 0x86c33481f50952 0x1c1c3af86ed07b2 0x244c378849b1582 0x86e06980fb092e)) (q (w 0x147c4d0828b1639 0x2cea145c9131712 0x129c203828b0a3e 0x125c37881f50952) (w 0xa2e10d80d301f6 0x90435782270579 0x248c06382e10362 0x1a940838b33178a)))))) (q (q (q (q (q (w 0xe42120c6ad0d4e 0x31c3a1828f851e 0x1cc5dd8999178a 0x90410d89130fa2) (w 0xa2c33485e50b86 0x125c37880fb01a6 0x1b9a16fc49b1582 0x2eec4cc80c7051e)) (q (w 0x90416f86e300e6 0xa2c33485e50b86 0x244c07d80d30436 0x125c378849b1582) (w 0x3ee0eb86e281a7 0x1cc5dd8bc51541 0x2b0448680fb0fa2 0x125c06986f10936))) (q (q (w 0x75e20884a881f7 0x124a10dcac10926 0x1f9432f821b071e 0x12a428f8b4c8437) (w 0x197c10d86d5071e 0x1bc406980fb0fca 0x75a10dc4970936 0x86c3c786cf071a)) (q (w 0x125c378849b1582 0x3ec3f2865f01a6 0x2b041bc884881f7 0x1a9408380cd118e) (w 0x12c435186ad0d4e 0x34c07d86b50d62 0x126c56084970de2 0x21141bc897c81f7)))) (q (q (q (w 0x5ac3e8421b8bc2 0x61c4bc42418952 0xeac44f80828517 0xa3e03688a28107) (w 0xcd44af42df9332 0x76407c42e18aea 0x2fc213817f1746 0xb4c0f683c083b3)) (q (w 0x16d458585c483db 0x1332169c7df0e26 0xb4c09a82c706c6 0x1a6c2eb8b0b0e66) (w 0x1f7c47d81cd0bbe 0x1f9431188db0dee 0x8141738713029a 0x1f9431188db05a6))) (q (q (w 0x4d638982e7029a 0x11ac09a806d17ad 0x1eb437b84f50fbe 0x15e1608056826b) (w 0x55c3dc85590d75 0x1bdc3898b5f02b6 0x1dfc22187e8839b 0x1c4c5ac80cb064e)) (q (w 0x34c2d642058eda 0x2c72163c5690516 0x3ec0c38815106e 0xb4e06b832681f7) (w 0x73407d88250f42 0x81436d876d0e26 0x250c3cb40fb8202 0x20435d8157061b))))) (q (q (q (q (w 0x1ee430e84970b82 0x3ec3ef804316c6 0x1bdc38987c30e66 0x81436d876d045a) (w 0x13cc08081210232 0x1e8c24d877281f7 0x168457287a1077e 0x185c2e086231246)) (q (w 0x110c2da82bd0c3a 0x81436d80fb0efe 0x1c4c05b80af0202 0x1db411681190dee) (w 0x20207dc7550242 0x1ee435d8081892e 0x1c4c5af815b02ae 0x143407d432b8dee))) (q (q (w 0x2d648980b5015e 0x15e05a80571731 0x1ee413c81610d19 0x101c21484230fba) (w 0x32418140b588be 0x15c00580070472 0x32418e40fb856a 0x8e618085ab056a)) (q (w 0x11240a382110a05 0x2c7426a804703d2 0x1bdc4898b890776 0x97c13487df0086) (w 0x1e5c02b87c30e66 0xc0438984970f72 0x2ac11380fb0eda 0x7520a3c4f30472)))) (q (q (q (w 0x16ac15a81470192 0x19cc27541478602 0x15fc137831904ee 0x1a2c0fd83f30b06) (w 0x182c0948b1d0c9a 0x6b44898255036a 0x32411d8a050a9a 0x35c0a387dd16ce)) (q (w 0x8e411382370eaa 0x16ac3e18733000e 0x126c3d08797092e 0x3ee07d83010e26) (w 0x8f44308a851639 0x51e48980fb0356 0x244c16881a71731 0x9ac1df8147047a))) (q (q (w 0x50a0a3c24d01f6 0x73422f877f1656 0x128c3fc81b502a6 0xe0c1bc89131332) (w 0xd5427485b109ca 0xfcc2c18585062e 0x170432688290d16 0x51c49a860b0252)) (q (w 0x3ec02b87dd16ce 0x1e5c2d580ab044e 0x1c4c06b84970f72 0x75a0a3c49b0f42) (w 0x5b440d897d06f6 0x19342e087130db6 0x207c3b6416d9052 0x2e2429088a3079e)))))))) (q (q (q (q (q (q (q (w 0x7842fe8225033e 0x244c28385af0b76 0x80c022806d00ee 0x24544f68bbb05d6) (w 0x1ccc04c816705de 0x125c3dc879701f6 0x19f430585c101ae 0x24d409486230c0e)) (q (w 0x13cc24d87a10e26 0x1aec0b28bba833f 0x67c3bf816d0516 0x1e5c49a860b0b82) (w 0x1c4c06b84970f72 0x5b62bd849b0f42 0x125c07d81f70479 0xf9426c819a833f))) (q (q (w 0x7d42778b1d15fe 0x244c3d085ab0482 0x1e5c24b87b90e26 0x89c0a380fb0936) (w 0x162c203819f047a 0x51c0b6826b0b1a 0x16ac11380fb049a 0x1e8402a86da828f)) (q (w 0x12420cfc7b902ce 0x7360cf89130f82 0x51c3aa81b10efe 0x126c24b87970e26) (w 0x1c00589e301f6 0x110c1fb839c828f 0x6c43bf876d0656 0x95c1f2860283ab)))) (q (q (q (w 0x49c23f80f504b6 0x278c05580fb02f6 0x2dc40d880070016 0x2b72101c0b900ae) (w 0x278c0ea82030256 0x80e48980070016 0x89637b832b0a7d 0x80c11bc23d01f5)) (q (w 0xf1418987b88407 0x4a4414868b154e 0x215412883790c16 0x117c48487dd04f2) (w 0x1e843cb876d08ae 0x15c3aa82e90db6 0x1e8407d80b9044e 0x252a11cc1470406))) (q (q (w 0xf8211cc239028e 0x2e4003800b13c6 0x8e2128c057047b 0x1c4a11cc057047a) (w 0x13443dc4225844a 0x95e389832b02ce 0x25cc58e8a851225 0x15c05c800b06ae)) (q (w 0x97e48487dc84b7 0x1d5422f86f7089a 0x1c4a134c77f0fbe 0x4ec54580f5033e) (w 0x69c13484d103da 0x1dfc12b845d13a2 0x22b405580fb1226 0x96c1ab87970466))))) (q (q (q (q (w 0x2e40a3823904a2 0x15c003800b13c6 0x2e40058357088e 0x2ae11c814700ae) (w 0x274415b84cf04bd 0x1ee43bf81731226 0x2dc418982d10dee 0x1d54456845f0156)) (q (w 0x2e400583570466 0x1e8411c814700ae 0x1fbc5c440ab84a2 0x1f7209dc79701eb) (w 0x1c740f5414786aa 0x5620b9c17d1202 0x31c058826304d6 0x36c19941eb837e))) (q (q (w 0x244c4e88b988467 0x15c09d425780ae 0x14dc260819a8277 0x177c5cc867d1146) (w 0x1c4c48985071332 0x115c2ab81f70f42 0x15341a8823d0eaa 0x2e40558ac5055a)) (q (w 0x1c12b813b044e 0x2ae07d80570016 0x3ec3cb84970399 0x1c00589e30e26) (w 0x8dc0d8877f04a2 0xd9c261413b8156 0x244c0ea8b710496 0x1dfc09d8203033e)))) (q (q (q (w 0x8e411b81b104a2 0x2c00389e30172 0x3ec055879700ae 0xdc046413b8e26) (w 0xdc50c89de806f 0x2fc0bf847b0282 0x62c3bf408d8016 0x11e430c84e1057a)) (q (w 0x89448587df0bbe 0x50638986f70656 0x11ec04680b308ad 0x2ac3b680570282) (w 0x1aec039889a811b 0x151c0c281830efe 0x2ce3aa822d0f2e 0x2cc0a0c3f70409))) (q (q (w 0x8b406b808d0db6 0x1db402b894b0eaa 0x1e8438980fb0156 0x86c1be881a811b) (w 0x6c43aa80b38482 0x67c29c81610efe 0x1e8438987970db6 0xee418a419b8f72)) (q (w 0x67e23e8457067e 0x73624089891639 0x67c18584ed05fe 0x15a45cc80fb00ae) (w 0x2ccc41882bc833f 0x67e4d0819e83ab 0x9020fbc90916cd 0x59c101c14f06fa)))))) (q (q (q (q (q (w 0xfca102c0d7007e 0x86e1bc837d160a 0x2c7211bc0d70482 0x7e419542398522) (w 0x8dc10981e90472 0x6b40fb82050efe 0x1ee43d087130f2e 0x244c5cc808d0336)) (q (w 0xde42ad845683ef 0x7e61f883f30742 0x7e4203819f16cd 0x19344148b330dee) (w 0x7dc12a860b0b82 0x1e5c02b822d01ae 0x1ee43d087130eda 0x3ec055808d0336))) (q (q (w 0x1d5406c8960833f 0x2340cd819f03ef 0x51c05a408d8276 0x11f419083ff0852) (w 0x1b6c3aa814116e2 0x11741f0823301c2 0x2341de857508ae 0x2ac07d80570016)) (q (w 0x8e40b9408d8e26 0x81411b877f07f6 0x1ee43d087130f2e 0x23424d84970336) (w 0x5062d584b4816b 0x1aec0d0846d00bd 0x49c58e817b03f6 0x1ccc3ef814108fa)))) (q (q (q (w 0x1dfc0b389a10f86 0x73427984970f72 0x5cc3bf827104da 0x2684206816d04d6) (w 0x2fc05a840716ce 0x66c3dc879700ae 0x1db41168b99092e 0x1e8406b80fb0156)) (q (w 0x15e389808d0936 0x8dc3bf82c716cd 0x15c37b832b03aa 0x1db43cb822d01ae) (w 0x66c3dc87a10e26 0x3ec055849b092e 0x66c09d81f7011a 0x15e046849b092e))) (q (q (w 0x1edc0d4830d0d75 0x1bfc2e080570e26 0x1dfc00580e10af2 0x15c38987b70362) (w 0xe74489408d8eda 0x15c38987b70157 0x6c43bf876d057e 0x188c09f8190816b)) (q (w 0x13427d827f04f6 0x56426b86db0fca 0x31c06c814b04ce 0x2343d083a9016a) (w 0x1edc15f816f0f86 0x6c43bf876d0e26 0x2d2026c0570f5a 0x244c02685ab03d6))))) (q (q (q (q (w 0x1c4c3b687b7057e 0x1d040d8877f00ae 0x1c08b82b2809b 0x15e42ae408d8016) (w 0x104a05ac04d0fbe 0x21141ae83f10816 0x3342f08b8f09ae 0x1eb43e183a9006a)) (q (w 0x13cc36d876d0e26 0xd405a87a0806b 0x5bc096849f00ae 0x1343ef808d0362) (w 0x1e5c1a080e2806b 0x1401a817f0972 0x5bc02687df0916 0x1b6c28a8090806b))) (q (q (w 0x1dfc389803502be 0x225c297404d8362 0x194171408d897e 0xa8c054811b1022) (w 0x134015808d0956 0x2fc06c8149006e 0x54c048815f0db6 0x1c0d8877f006a)) (q (w 0x19f44f940358e26 0x19241aa876d006f 0xa8c3e687dd0236 0x1c4c00384070872) (w 0x52405f80350eaa 0x15c3d6816f0752 0x25407a876c809b 0x2c405781410fba)))) (q (q (q (w 0x12fc046845f0a5e 0xa401587a1009a 0x15c38987ad0932 0x2fc0b780350eaa) (w 0x13628a814902fe 0x1cc03784f70c01 0x2c7c0a88bd300e2 0x1eb4399876d0f6e)) (q (w 0xefc2c1406581ae 0x120c0a18355059e 0x19f43458065022e 0x192432385e510e2) (w 0x12241d487cd0c9e 0x13f43d087dd06b2 0x26420384270872 0x1d5438980570f5a))) (q (q (w 0x5fc05f816f006a 0x2f5a032c04d0d76 0x2363cb80e30256 0x9ac0b94099809a) (w 0x117c5c7888f0122 0x1eb40b783a9009a 0x1db401a875501ae 0x15c38980990f6e)) (q (w 0x1340bf803500f6 0xcf42a1409980ca 0x2e8c0ec803d0612 0x19404c87a101b6) (w 0xf6003817f009a 0x1f4c11688690ed9 0x1cc29089ab1226 0x9e426f836d0f2e))))))) (q (q (q (q (q (q (w 0x107429687dd0976 0x12640ae842509e2 0x13421a807a809b 0xd43aa816f0932) (w 0x1c4c01e86db0d76 0x2e3c046876c809b 0xd43aa833708be 0xf436d86bb02ba)) (q (w 0x1343d083a90e26 0x19602b87ad02de 0x101c4d280730f2d 0x1343d0806500f6) (w 0x15c3d686bb02ba 0x1c4c01e86db02de 0xb7c489404d806a 0x23a43db87131732))) (q (q (w 0x8643db40658e26 0x1e5a03dc71300ae 0x1ec0a88bd30702 0x21c4032815f0efe) (w 0x268c32786490bca 0x1d543898337080e 0x5bc01e86db006a 0x1f72032c0570f5a)) (q (w 0x1f7c297823f0282 0x30c0158005097e 0x15c3d683a900ca 0x1b6c01a875502de) (w 0x6a2032c04d007a 0x13403287a10932 0x274425b83e6809b 0x122c08b82d70b4e)))) (q (q (q (w 0x1db43db892480cb 0x17942e881ce80f7 0x2694327806f0c56 0x1e5a046c4f31346) (w 0x139a04cc7130502 0x6b418b81ab0ad2 0x188c54d83f503be 0x17843f285bf108a)) (q (w 0x244c42587dd0132 0x1aec13983a900f6 0x54c0c2877f0306 0xd43aa8337009a) (w 0x15c3d6871302de 0x25343d0803d0db6 0x1f7c00280648133 0x1e840468099080e))) (q (q (w 0x9cc489807b129a 0x6140c1877f0d76 0x1b6c19b804d02a6 0x5bc01a8755007a) (w 0x15c3d687c30e66 0xdfc3cb40358e26 0xea401ecbd307ea 0x21142ef88710f5a)) (q (w 0xd4586814b0bc2 0x1e82026c71300ae 0x1db2026c04d129a 0xa2c14987dd0c3e) (w 0x1aec0a487df1226 0x16d45af81570efe 0x1bdc3d6804d02a6 0x13602b8713006a))))) (q (q (q (q (w 0x126425e85750a35 0xcdc0638189084e 0x1c4c02680d70f42 0x1f7c490834680cb) (w 0xc7c20083a112a6 0x177c19c857510e2 0x1aec0ab89431732 0x1bdc3d6879700ca)) (q (w 0x31c02b8035161a 0x35c3d084270932 0x136389804d066e 0x16d43898b0d0155) (w 0x15c0d8877f1616 0x1d043b6800b01c2 0x1960268755006a 0xd5436d895b0fb9))) (q (q (w 0x13c2a980cd0a9a 0x11ac03287a10752 0x2c3437b87ad0fbe 0x1dfc2da80570e26) (w 0xd402687550362 0x1db422180aa80cb 0x1d540d8877f0b6a 0x15c01a8b0d009a)) (q (w 0x1d543a08713018e 0x211401e408d809a 0x52c2ef85e110e2 0x2c343d683a9011a) (w 0x1dfc2da80570e26 0xd402687550362 0x13c42398b98806b 0xf601a87a100ca)))) (q (q (q (w 0x38420080b912c1 0xd43d085790016 0x194002804d0eaa 0xa01ac16f007a) (w 0x13cc2dc400389e6 0x13627985ba807b 0x17c2032c4f3060d 0x13cc308408d89e6)) (q (w 0x2a627986368133 0x16ca055c4f30b5d 0x13cc4df40af89e6 0x2e62798554816b) (w 0x11b2061c4f30ced 0x13cc02140e189e6 0x38e2798ad08087 0x73a07ac4f30229))) (q (q (w 0x13cc28540fb89e6 0x1e62798078822b 0xb6a08bc4f30535 0x13cc030411b89e6) (w 0x49e2428b9880c3 0x4ae3898b0d0269 0x23da09ac8650efd 0x226209dc56b0932)) (q (w 0x714217413f800a 0x17e0b2805e8287 0x11020acc15b0c61 0x58402a416d8582) (w 0x35c423892280ab 0x1e141fd873c82e7 0x59c2e386bf0dc2 0x1ef438c816502c2)))))) (q (q (q (q (q (w 0x62613c8060830b 0x253a04cc0ab0131 0x17dc0d7419f84ea 0xd240b741a18152) (w 0x16ac0038025004e 0x244c0de8216800f 0x12cc4894007800e 0x960e180070932)) (q (w 0x1c0e18405042d 0x982003c913004a 0x188c17582a704d6 0x5342ef87e50c32) (w 0xa9402582a6804b 0x1ee428a86da8097 0x16d4048816702be 0x18ca0d4c77f0e26))) (q (q (w 0x3e407e80bf0062 0x174201403182f6 0x7cc00585fb090a 0x17656b82ec8017) (w 0x1dfc22183f70b6a 0x32c03d40f98eda 0x4ec21e40fd84e6 0x11141e783a10552)) (q (w 0x8b403a8381009a 0x344063814d0036 0x1ccc0fe87970296 0x186c33f86570f5a) (w 0xefc4918ac115ca 0xbac13682e7049a 0x18742e086170c46 0x1edc3b6805d1162)))) (q (q (q (w 0x17fc03780e28037 0x9c4136801b0b6e 0x188c0a6814b05d6 0x17430e86170b82) (w 0x1db439987c31162 0xc435d401b8f6e 0x38c216804100de 0x248c0a58ac1018e)) (q (w 0x1a1a018c733029a 0x16dc01885df0cfa 0x9ac13883bf04ea 0x8b412687330f86) (w 0xae407e86db0f6e 0xafc17384430576 0x6e3b684f50036 0x2741f98019022d))) (q (q (w 0x173c2e0864d01e2 0x6606589350c16 0x3c404e801501e9 0x5843e84015808a) (w 0x1c9c28f86328063 0x5c424f81748083 0xf5428f8146813b 0x45e5ed875481eb)) (q (w 0x89c11687fb0e8d 0x4ee24c849b0126 0x16442c783670b15 0x16ac24c849b0126) (w 0x44c1bb8774828f 0x297c596814b857e 0x244c5cc82b705ea 0x20c26c886682e3))))) (q (q (q (q (w 0x2cb4298853282eb 0x51c277817102ea 0x24c5cc89131446 0x217c3e884990936) (w 0x2ed43db41478936 0x5641bb87df0dee 0x2ed437641718a3e 0x1b3c0f189e7165a)) (q (w 0x271c25286690bca 0x2e643e88407085a 0x5d624d885f1226 0x2a440f48a311419) (w 0x1e740ba858f09de 0x51c3e885ab02e2 0x217c4898a231732 0x4ec44d41478936))) (q (q (w 0x1b43a387750d9e 0x7cc10b8b2d02e2 0xa5c3a881b51422 0x2e643e88147051a) (w 0x5c6489849b10be 0x29a065c0cb122d 0x51c489854102e2 0x2e4c59641718936)) (q (w 0x144c2828345083e 0x20e410a806d173a 0x24c3e8817103d2 0x126c42f8b990932) (w 0x136c3db41719226 0x147c0ac83770dee 0x6dc08482e482b3 0xd3415b86ed0eea)))) (q (q (q (w 0x8540368a5f03da 0x2134443417583d2 0x1d1c0ba8b2d1026 0x6b403681590f2e) (w 0x7a41098839042a 0x244c42f8b99034a 0x1b40a5853282eb 0x6d45088217165a)) (q (w 0x5c40ba8541014e 0x9ac5cc885f1226 0x126424d8093028e 0x147c09d41478fa2) (w 0x177c30c82ab022e 0x85c56d806d1026 0x1d440da81e103e6 0x44c5cc84990126))) (q (q (w 0x1f4424d885f165a 0x2e64053875103e2 0x2e6c398413b8936 0x1c520a5c85f08ca) (w 0x217c233814b1312 0x117c489813b1732 0x126421e849b028e 0x8b413c80ca8277)) (q (w 0xa0c29587968197 0x1dd43cd86cf0836 0x7a428441478362 0xed45cc89611072) (w 0x244c0a3817181be 0x244a0a3c13b174a 0x27342ff417182e2 0x1f0c39982b90576))))))))) (q (q (q (q (q (q (q (q (w 0x94172885f0fd6 0x71c0ed81bb13c6 0x85c28b87fb00da 0x9f4135829f03e6) (w 0x5c45118839037e 0x16ac0a3851f1732 0x1f4409d8ba51226 0x960d8849b0932)) (q (w 0x940a3c11310bd 0x2b92012c49b0fa2 0x2b220b8c8b1103a 0x1b6c0a5880905ba) (w 0x38c08d414b8efe 0x20a403a891b01c7 0x119439d87cf0b82 0x205c54c82aa8237))) (q (q (w 0x38a0bac60b0c3a 0x1d448d87c30e66 0x245c0ba85c11052 0x8b4065814b04ea) (w 0x51c42f83770a3e 0x126404987d11226 0x1d543ee8ba50936 0x1d609d80250a3e)) (q (w 0x6b40f080ff110d 0x5340368217042a 0xcc43ba81750b82 0x3fe3a3822d0f36) (w 0x1241d384190131 0xe5c25284a706b6 0x195c414814d1262 0x93a04cc4670b82)))) (q (q (q (w 0xbd4109826b035a 0x22c415582b703c2 0x52e116860b0c3a 0x5f40ee871d0a79) (w 0x2640a686ed00da 0x354068814b0b82 0x32c36780ff064e 0x1e44392879b0e8e)) (q (w 0x940a38075154a 0x126c04983ed1226 0x2e9409d87d10932 0x6d40f280a6804b) (w 0x5340368217042a 0x1d7c3e8849b0b82 0x17a43a84075804a 0xcc45d987748133))) (q (q (w 0x18a405381e5069a 0x1d7c04c813b00ea 0x1d6126849b004a 0x1bb41ed89fb014d) (w 0x2641f68aa50212 0x14243fd40d18936 0x20e40df81e503de 0x34403a874701ab)) (q (w 0x943af87d10132 0x56448940759226 0x1ddc22687b281a3 0x1e94068874b0dde) (w 0x136c041850f1172 0x244c04c8a5f123e 0x4ec3e880d51732 0x1d44898099174a))))) (q (q (q (q (w 0x2cb424d84990126 0x44c3ae4025804a 0x147c09a40758eee 0x2e944eb80838e72) (w 0x1c0a04cc499004a 0x2da445340d1964e 0x81c10981ad01a2 0xbec406826b05b2)) (q (w 0x54c38e82b70526 0x20c48981b1138e 0x126424d80930132 0x16204ccba5004a) (w 0x9404c8ba502c2 0x34401886c281a3 0x960128ba50132 0x16b204cc157101d))) (q (q (w 0x244a068c575004a 0x203448940d584ba 0x27dc0ad87b481ff 0x56c0b141358c6a) (w 0x2400680108277 0x4628f8090801b 0xdac1b782f104c9 0x2dc1324147861e)) (q (w 0x72c2f14147828e 0xc5405b8b12829b 0x36c05f831f0802 0x147c39c40b7804a) (w 0x147c01a8040817f 0x55e40a865c81b7 0x55a0acc49f0ef9 0x19720abc15905b2)))) (q (q (q (w 0x5640ab82f30302 0x1b640b0871082af 0x594388415782ae 0x55e22a81570d72) (w 0x1eac4648b350de9 0x1d4c068879f01ae 0x74a0acc7110362 0x1f5c2a680b90a52)) (q (w 0xb7433883690b4a 0x117c5908463011a 0xfc425282c5079a 0x1fc4422865f0652) (w 0x17843f288c71232 0x5643b5880b0226 0x55c3df88c90dea 0x1d4c068879f01ae))) (q (q (w 0x2e63d587110362 0x26c2ef852506a5 0x1daa04dc0d71016 0x1f4c3ec809b10c2) (w 0x26bc1cc854d0cba 0x1f5c14a858d0072 0xb0405c8407081e 0x1c440d8875302ae)) (q (w 0xe63d580d10f3e 0x4243eb863d0de9 0x2c84325804f081e 0x1d4c06b815705a2) (w 0xe41d487110362 0x13e068879f0f56 0x119c135891d0de9 0x44c5c789151642)))))) (q (q (q (q (q (w 0xea4027876b045a 0x35c0ab87ab0072 0x6c43a980d10f3e 0x55c16940398e22) (w 0x1dac38880d10f3e 0x1462027c1b10ea6 0x5142d3821106e6 0x41c37a817d05ba)) (q (w 0x1dac388804f0202 0x2bec161814c809f 0x197c458822b04aa 0x17843f286190b7e) (w 0x41c5998bcf0bbe 0x13c22f84810dea 0xb9c0ab87bf0e5e 0x3443cf80d701d2))) (q (q (w 0x1dac11680390e22 0x10da027c1b10ea6 0x26e1d285510812 0x1bd205cc28b0d71) (w 0x1c4402180d581aa 0x1dac11687bf0e5e 0x13c3ec81b10ea6 0x31422f8afa8087)) (q (w 0x18f4167811f0fae 0x1e7c0d8815702fa 0x13e01c804301a2 0xa1412382450265) (w 0x35c48a82550396 0x17842df85df0bae 0x61c35c41079246 0x4c415b806305ee)))) (q (q (q (w 0x8a402680bd0266 0x173430a8107045e 0x175c07482e70e5e 0x6c43a989230bbe) (w 0x1ae2031c7d7052a 0x27f2084c3931662 0xac415786970242 0x218405e8133056e)) (q (w 0x4c00082270452 0x184c2e58063020e 0x4240468065022a 0x1f5c4b68409052a) (w 0x112c4a88471081a 0x175c32f804f0dea 0x1efc49185df0fca 0x35c07482e702ae))) (q (q (w 0x1c440d887530f3e 0x10c16887d90072 0x268432e400181a2 0x952027c7d710c2) (w 0x1f940948999003a 0xb2c124406381ae 0x24d412a81cb050a 0x1c405c406581ae)) (q (w 0x101c207804e80e3 0x13e06880430f3e 0x1141d6801f0099 0x191c4cc87cd07e6) (w 0x1294334865f0bca 0xa543eb404d81ae 0x1cbc026840f009e 0x1c440d8875302ae))))) (q (q (q (q (w 0x13600080d10f3e 0xa543eb854f0a91 0x1f643cf815704d6 0x13e068804305a2) (w 0x2bec046c16b0f29 0x6c43a98157081e 0x2e6068879f0e22 0x1d4c0ab808d0949)) (q (w 0x1c44068879f0362 0x4dc1b18598811b 0x8a415880bd056e 0x17243078065044e) (w 0x266403880ab007a 0x17942ed860d0d36 0x42425386690cc2 0x40c0468409022a))) (q (q (w 0x1f5c31e86f5020a 0x1cbc026804f0172 0x1d4c17381570f7e 0x1e7c38880e90362) (w 0x34402182d10fb2 0x312026c0010202 0x11c437a817d059e 0x4080804d08be)) (q (w 0x6c402182d10fb2 0x10e23880d48003 0x5f441b871d0cb9 0x22ca026c0430fb2) (w 0x1f5c522898b081e 0x117c00083c70cba 0x1bd459985e10fe2 0x1f64168876b009a)))) (q (q (q (w 0x3443cf80d70086 0x13e38881b10ea6 0xa4459880d30601 0x13401c8001009e) (w 0x10e02187d905a2 0xa2c35c805f0f29 0xbf2026c40f0fae 0xc1405786390706)) (q (w 0x11400186430762 0xfcc4cc801f0e5e 0x179449180a30002 0xfc401c843f0cd2) (w 0x55c252865f0c8e 0x6c43a980d70086 0x134068879f0e22 0x3443cf80d70086))) (q (q (w 0x60d887530e22 0xd34287854105e9 0xe611682548007 0x1272021c34d1225) (w 0x147c29c4045804a 0x5ca026c025095e 0xea408984d706fe 0x247a027c7b10f36)) (q (w 0x94560405f882a 0x247c20a805880cb 0x1ac474407180ca 0xea4066851f0f6e) (w 0x125c42f84970052 0x1343e888fd00d7 0x7b4043408d80ca 0x125c5cc84ef0622))))))) (q (q (q (q (q (q (w 0xc14c40a3800a 0xea4051858f092a 0x16ac28f891310be 0x23424b87d100d6) (w 0x101c026807100ca 0x1ae02c804d0052 0x117c3db89ad0ed9 0x23650986ee80e3)) (q (w 0x23403882cd0781 0x286c4e3808b014e 0x57c0aa877f0362 0x125c076805f0fa2) (w 0x54c25f80251582 0x16c203802b00d6 0x13402d86db009a 0x17c0b7804c80bf))) (q (q (w 0x17942e880fa809b 0x231c334810f0c56 0x15438b405f83ae 0x66a02ac7830f36) (w 0x94141806b8a56 0x6c4026806500aa 0x16142748a7680ab 0x157c327869307e6)) (q (w 0x3341418913037e 0x9f402a870d0f76 0x11a202ac04d00ca 0x1e6a038c77700ea) (w 0x1d63ac87170166 0x2b0403a8279138d 0x22e026802500aa 0x2363a180b30ebd)))) (q (q (q (w 0x7c0eb80610949 0x23e408785cf1052 0x32c3c887250c16 0x2cc41f8a89045a) (w 0x1d4380808d138e 0x13401280551582 0x1ac03a40618116 0x13401280551582)) (q (w 0x89c00c406b8116 0xb44085812d0416 0x271c05987250eea 0x13403082a100d6) (w 0x10fc01280551582 0x663e8808b008a 0x20fc116838311f1 0x2f240ef856080c3))) (q (q (w 0x17843f287f10c46 0x244c030876505be 0x1d34557878f04f2 0x1c0400c870d0f76) (w 0x9402680551582 0x186018843c8033 0x1ae04980198032 0x22e01281e712cd)) (q (w 0x1560d8817700a9 0x622046c1e70b61 0x3c412984a5002e 0x43c2e8860d0cbe) (w 0x2464499864f0c8e 0x16ac046401792fa 0x1292046c279062e 0x197c0778015025e))))) (q (q (q (q (w 0x193c32385e50ba2 0x25f448c8877002e 0x2345cc401584f2 0x2cc3c88725002a) (w 0x1343e88075138e 0x1c0421f8ac10032 0x10f402a802500d6 0x1c1200ac43d0062)) (q (w 0x9f44dc401780e2 0x2f243d940198506 0xc632786931346 0xafc02ac84b0ec5) (w 0x5e00b82eb024a 0x5c48981df04f9 0x64018862b0bca 0x125c032891f000a))) (q (q (w 0x5e0d8804d002a 0x244c31581df0e05 0x2f243488693057e 0x33438c87051142) (w 0x247c4e381b1002e 0x13400a8065000a 0x49200bc01502de 0x8340d6886700aa)) (q (w 0xc42f2860d1512 0x125c48f891304f2 0x19400b80cf000a 0x540b7804d002a) (w 0x5402d87dc802f 0x1e140af87188063 0x6600c884a80ab 0x244c33d85011405)))) (q (q (q (w 0x2f241f7868b062e 0x15400c80c701d6 0x1340d882c90752 0x125c0128ac1000a) (w 0x217a02ac031002a 0x1544e380f5126e 0x5400284970062 0x5c0b780251582)) (q (w 0x944194017802a 0x2aac00c8b968063 0x33443c401995c6 0x9e442540198032) (w 0x1c044e38aab172e 0x9457180190362 0x5c0188005092e 0x5bc00a4017802a))) (q (q (w 0xfc1014015802e 0x21140cf83f0802f 0x25a00cc7f10b7e 0x5600a86cf002a) (w 0xcba017c02f0629 0x16ac27781e712ee 0x2d041184031804a 0x16c489804d10be)) (q (w 0x9456080cd008a 0x44407d403f8512 0x17942e8827311d2 0x1d7438f87670c56) (w 0x268c5a0864f0e86 0x188c07d4055819a 0x4a408785cf0b82 0x8b454489170c16)))))) (q (q (q (q (q (w 0x1ddc3a5876304e6 0x33402a87290f4e 0x94560803f0512 0xa3c4d2403f809a) (w 0x2b0401f804d10be 0xa244898b99004a 0x283c00f8078807f 0x17c41f810f021a)) (q (w 0x1e3c44d8273122a 0x8b43c887250eea 0x66c4e38b2d0a3e 0x124202acac1019a) (w 0x15402fc0250372 0xfc24b8015009a 0x23a02ac913004a 0x1dd441c874704e6))) (q (q (w 0x2e6428f81f10f16 0x15424b80250336 0x27a02ac913007e 0x39c0a1831d005e) (w 0x79c26a834f089e 0x10fc2bd85ab0062 0x54017cb99092e 0x1f4402a803f1226)) (q (w 0x1f4202ac177007f 0x15402d877f02be 0x634489403f807e 0xd9416887d1165a) (w 0x9438080151732 0xc3af40558362 0x66c489851f031a 0x5402a8b990fa2)))) (q (q (q (w 0xfc0d880250e02 0xc60188b988007 0x7a410a82090639 0x271c1e18913089e) (w 0xc407f8b990192 0x16ac02280030fa2 0xfc0d88ac1002a 0x25c435d4003804a)) (q (w 0xa442f89a500e6 0x9401f8ac1009a 0xc24b805b0fa2 0x1d54021807a8063) (w 0x1f44018826b0076 0x1424b801506ca 0x94001870100b6 0xc0b7803f0362))) (q (q (w 0xea018c0610007 0x1c2c0aa86ef0302 0x125c001803f16a6 0x21c0c086ba8087) (w 0x16c3e8815d0076 0x541b280430752 0xfc0d88ac10006 0xc40028497004a)) (q (w 0xe02c803102de 0x560f88507029d 0xc60d7803d0be9 0x2a8c0d1892d0df9) (w 0xc4898025093a 0x10e207891e807f 0x6fc01284b3007d 0x68c248403f9226))))) (q (q (q (q (w 0x13600180250542 0x9424e8913007e 0x1d7202ac9c7007f 0x35c3b0875f002e) (w 0x1e6c269879680b3 0x9456080d7002e 0x21141bc83f280c3 0x540b585e1133a)) (q (w 0x1843c1877515ce 0x15406b89130086 0x2b02030c0251582 0x1e2021c0250086) (w 0x43c177899d010a 0x189c331801f021a 0x264400c882f122e 0x5c392879b0662))) (q (q (w 0x661168ac101ae 0x1dd40b5821b1339 0x16402180190f06 0x2b0402a80d700c2) (w 0x5200cc025007e 0x6421e40158182 0x15c49384028033 0xfe28f8b8903e2)) (q (w 0x3fc54189f10539 0x26840128ac103e2 0x2e6401f87470006 0x1bb41d0845a8087) (w 0x211432f844b07e2 0xd3c2f087e5173a 0x2e6416f84e306e2 0x101c4e380170866)))) (q (q (q (w 0x9456080030086 0xfe01f874680ab 0x15420382370ee9 0x2cb401f80d70086) (w 0xfe012805f1582 0x9424e804d1225 0x268414e80fe8087 0x9456080d70006)) (q (w 0x2e2401f804d845a 0x15628f84070eaa 0x1d5406b80170efd 0x94560851f00aa) (w 0x1360268b98802f 0x121c2624055880e 0x18c05a4059918e 0x26544c0805d0c46))) (q (q (w 0x9b405482bf045a 0x14445ce883d0136 0x7d41ca806706ea 0xd3c3cb8059070e) (w 0x11f402a87250f22 0x8b40ea86ed0876 0x10cc1ac8ac101ae 0x244c012849d009a)) (q (w 0x1dd43a38b990006 0x244c01f8043002e 0x10f400c8025093a 0xf4453740178fa2) (w 0x1ee404180168033 0x5e00b87390a3e 0x2d0201cc0d70071 0x6ac029403f81ae)))))))) (q (q (q (q (q (w 0x50429784be8087 0x1401580030872 0x244c0f988388057 0x5c003802901b6) (w 0x35c0278770800f 0x125c00a807a809b 0x1d5406b89130efe 0x56032801700b6)) (q (w 0x6c095817f0055 0x1dfc3aa8015077e 0x1424b8003000e 0x565cc801700b6) (w 0x6e02d80050fbd 0x1e00b80070085 0x1a3a005c00b00f9 0x1edc3b68043857e))) (q (q (w 0x16d401580f50016 0x125c01a80910efe 0x54c032805b000a 0x5400d8007138e) (w 0x217c4898b99002e 0x163e88017092e 0x1c544e38bcf1659 0x34c0c382fb04d6)) (q (w 0x140d88ac10006 0x152c5024007804a 0x2e7c38e80098012 0x942d581dd02fa) (w 0x2a14536400b8006 0x1c16881a7069a 0x1e00280450016 0x1bc40ee800f0019)))) (q (q (q (w 0x3600181530e3a 0x56c3b2889d10e9 0x61438a806d08a6 0x20dc0f488bd1112) (w 0x114149880d03ba 0x271c38e80d705f2 0x2b04001800702a6 0x1e01280050362)) (q (w 0x9c107881901b5 0x7a4457821305f2 0xc0c5871d0076 0x1600380050052) (w 0x1e01285ab0011 0x1f4448980051731 0xc740588088800b 0x283405683e3032e))) (q (q (w 0x5a422788bd0d42 0x258c11d8ab312ce 0x16ac0f384d5000e 0x34c4898005004a) (w 0x1a004c0450006 0x245cc400794da 0x1140028913005e 0x6cc0b689d48013)) (q (w 0x1401281a5036a 0xc06980091226 0x9642b24009808a 0x283428184530892) (w 0x7a44b1823b008e 0x1401281e709aa 0x2e6402280071226 0xbc48940078012))))) (q (q (q (q (w 0x1e0038045000a 0x244c0da80050115 0xf72003c0071732 0x6740cc832508a2) (w 0x2f2c1fe4009800a 0x48c06e800901b2 0x1401285ab046a 0x2602280031226)) (q (w 0x244898005024d 0xf5c0104007800e 0x1f4457689988013 0x1b410980a1035a) (w 0x203413588af040e 0x20540c382f905f6 0x114001891301a6 0x49c00380251582))) (q (q (w 0x6c4489800b000a 0x4ec3e84015800e 0x4d403f8aaf0002 0x1c74145800b05f6) (w 0x1c00a8153001a 0x60028003008a 0x6000800502dd 0x252a001c4cb0f95)) (q (w 0x418040058002 0x37c1e58b6e800f 0x221c0e480088017 0x46c314860b05de) (w 0x5c448b82bb0572 0x1f3c3ad822d04ea 0x44c1bb84650e76 0x3615f81708013)))) (q (q (q (w 0x44c00487bd0e9a 0x1d1c2a2879c8013 0x563ba875f0f36 0x43cd800b0835) (w 0x5e00085ac8017 0xb9420c821f0ffd 0x14200dc0730cce 0xce405b826507be)) (q (w 0x40bd85750802 0x144412185a8804b 0x1aec012842b0842 0x117c23084630036) (w 0xae40638ac106ee 0x1b6c15b87f50576 0x5c45cc807b122a 0x1d541df811701fa))) (w 0x2428f83f90226 0x987f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,223),(1,206724829847640),(2,183),(3,114),(4,185596095355693955988561725376661437540317935096299551),(5,41211057874465329066523900100022575182),(6,309521584070432314625576140826),(7,11544101011),(8,105562780590113),(10,792357796619728951528634564640),(11,246),(12,9150602976342587072627),(16,11438305414780385902632),(18,299484708734843832237336226205416935268467),(22,2332739577330310856690096788619295),(24,1475915184975137292294),(25,105563317452833),(27,126034796857414182844719159),(28,93695994163116321102151711),(30,1823976541990764550),(31,284753715345052498620269723679),(32,9799024774),(33,2535588437305548024408092587778074),(37,1414163272303001611),(38,5030577379782221039558510847983647),(43,14698045552),(46,284745856294081232413839851546),(52,981890281547448353),(60,23575307942155871548686342),(61,4422025842051427950707680817176598),(64,123709756219537),(74,299616249518986732075724759071),(75,10201194520),(76,648580470963167261),(78,106112536551457),(80,1581110),(82,916177787583101432530488442964),(87,1769933346462318598),(90,15089702383366206349318),(93,86747548518508491603918870),(95,123158188138529),(97,33853944816845430664527916),(101,299616248301339463385859964953),(104,215),(109,123704320245839),(112,14942425704640249831496),(113,16617317571327355649384538369299767306),(114,864776895597092923),(121,104576326557677776622018591),(123,1878069771875745852),(124,58035302232922391644135472),(126,4422025842051427991240077463511065),(139,837769593967476787),(142,986374640459890766),(148,3383607),(156,1013430325567782945),(158,8302034753247283224729),(159,1139534414742790297),(163,4422090243951269800677452645867635),(164,139103321661585),(165,129362183930170934248792090),(184,299616248522722925113529073690),(188,34155733486830477442940945),(200,32040223802813787805122570),(201,63145956778113885530151118148204986424),(202,23757406307),(208,30226244885683269355757574),(211,1135036313881764015),(212,122058676502561),(215,161630893957126),(216,1581239),(217,96218610016391),(250,15033565265),(274,66194444571063474727567382),(283,29319698144468332349489183),(302,106114617417881),(323,12483174458),(350,11584848044704326213661),(368,999917328266477718),(370,19647110820264355939172366),(384,1818738),(403,477879613958434222971333853206),(405,120406993141793),(408,1116998272918601785),(412,8191336272207493537907),(413,9150287688076464742427),(416,9335110970919087186035),(417,8670983144970533838963),(432,76473708689116180872634483),(469,8670987648018593210506),(473,4766915968734585979564082393727114),(479,1116998272918880313),(490,1135043453391888462),(492,102265051004955),(507,102265051283483),(508,16643981391),(513,6899902032168378056819),(542,1835104),(547,15772115115),(570,1013430876128878737),(582,36574286156377732552253472),(583,614076294640027436117242904608),(585,15033172047),(598,537320987417808517285672173590),(611,869290946088640665),(617,36574175444400187866800160),(629,1621357445551554600),(639,139103053611165),(650,1013431972486389905),(654,107),(659,8191340768109532520602),(661,36574175444400737622622240),(671,37781108803955435071840278),(675,1013430323420307610),(731,14315123789751604543522),(735,3449143),(737,3547451),(754,3547423),(755,14499591230488700059682),(757,3187043),(758,3186983),(772,37782916774043986778521632),(774,3547447),(779,3383611),(780,3416379),(789,3547457),(793,80273610948720),(799,3383631),(800,3187027),(806,3514711),(819,3579064710499651502097),(829,3383667),(830,3416435),(840,309521584070535900715876286496),(845,3416445),(906,1277980),(910,106114214789273),(924,123158187851809),(927,981890282352754721),(936,11745444009),(944,9150593984536695742522),(998,12617969311018801094687),(1000,30),(1010,3383583),(1016,3449209),(1018,864776897878794299),(1019,26599578134303431016497166),(1029,86441553801713007995387935),(1030,11745460392),(1035,11437526296992653131814),(1042,1818839),(1044,3514721),(1047,284752808613717738307371589654),(1051,139101174341792),(1053,29319845722916825407553568),(1054,309519768837001462063827255318),(1058,3449175),(1066,36574249186331140179812377),(1069,1572928),(1071,1785946),(1080,3416411),(1091,11437499272096421175334),(1094,37783211921949166198521888),(1095,2332704912893443004169322554933270),(1103,129207784136843),(1109,139102986403957),(1112,11585073225236054728730),(1115,1693481561116835896),(1123,29319698112917294823981078),(1131,1013431976714641568),(1136,702645109988270111),(1148,16926990841650492131688462),(1156,2040030),(1161,174),(1162,26296202859679909463449626),(1163,16926990841650492131721238),(1167,2031736),(1169,10551929453568162258970),(1178,11437373169657520209951),(1190,1843415),(1204,999917878961684615),(1216,11806479192865622065184),(1228,10551929453568162258958),(1233,12618090910408166268950),(1241,103366643785875),(1250,12214460470),(1251,1490998),(1253,11745239175),(1255,129204361502859),(1299,8670969634721742692491),(1307,136355079987368),(1311,1117015863091470423),(1312,14295900304),(1319,34760233285634986286137366),(1340,12953518113),(1343,101167352135855),(1348,11437499272096421175318),(1370,9076635854963142344819),(1371,161631497936902),(1376,1753174),(1394,11806461178467179749408),(1400,1392806),(1404,120409073991835),(1430,1523770),(1432,106115221364881),(1461,12987016787981636984849),(1464,9335052420824926757018),(1484,234),(1485,16912449615),(1488,105562780581921),(1511,284752505349182113926925770781),(1512,1400667868462891030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451796 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xb940bc806f01c5 0x13fc01286b10446 0x101c20c80c70672 0xadc0728ac10f3a) (w 0x3429589170d9e 0x8b4065817109a6 0x1c943cd87470662 0x44c00487970f22)) (q (w 0x10f40008005165a 0x29040a3400990be 0x15d419c8401073e 0x4fc1a0817f0292) (w 0x1fd43ef80c71582 0x2e6403d89150db6 0x45c07e8171001a 0x2cb40898755077e))) (q (q (w 0x147c0008009000a 0x122c09e401b87f2 0x394367879d1582 0x5c4065800d122a) (w 0x1e6c3a38331045a 0x1459681130036 0x2642f80010012 0x22006c0010352)) (q (w 0x64a00dc00d017e 0x18ac345869904d6 0x89c341867b14fe 0x1e740168535057e) (w 0x640a484c107aa 0x244c3cd80331742 0xea4143851f0a3a 0x3400480d11582)))) (q (q (q (w 0x145436940198036 0x57c00c873f00d2 0x66000801b0012 0x5241ea80430f39) (w 0x44c28f80331742 0x217c0688ac1050e 0x3400d8019138e 0x15f401b40098012)) (q (w 0xfc40589150bbe 0x1c004885a801b 0xe2423784a68013 0x13ac07086708033) (w 0x2234246841903a2 0xe1200dc54f0d22 0x38403b838b0636 0x14ec0ca866d007a))) (q (q (w 0x115c22c83a1068a 0x9600084f508be 0xf4c100838b0185 0x20ec2cb8609094e) (w 0x20a41528019004a 0x185c31f867b0d36 0x18a4080810f021a 0x260402e86230c4a)) (q (w 0x6615f822d09ea 0x451383b30a4d 0x101c45b84e4804b 0x2b044b485750646) (w 0x7045448935018e 0x18cc48981290fe2 0x120451386230c4e 0x402b80f905de))))) (q (q (q (q (w 0x183455b8816804f 0x17d40ca853b0d06 0x4c05a803d0cde 0x120451383a10c66) (w 0x43c08683f716e2 0x15c39984f50202 0x6cc35d40138002 0x13942038a370cce)) (q (w 0x18cc0e0832312d2 0x31c2408a270aea 0x245c48987f51582 0x9c0098171122a) (w 0x15c08b8755077e 0x147c00083f90012 0x2ad2014cb2d000a 0x2c560402b84d6))) (q (q (w 0x14aa005c79b081e 0x1e5c0df800b0056 0x92005c5770f36 0x25a41708481023a) (w 0xaf40d680c70dda 0x4a430b88871512 0x292012c001045a 0x84303867d1156)) (q (w 0x17ac2f68641032a 0xae407285b70902 0x2b9410e8221056e 0x105c012862305de) (w 0x134c2958ac1080e 0x2c3a38331045a 0x1e44392879b1226 0x13d421f80290f2e)))) (q (q (q (w 0x6a010cb2d0012 0xefc3ef8019057e 0xfe439987c30eaa 0x2cb400480050a3e) (w 0x148c07b40198042 0x2c00a848f0c4a 0xf543ce82bf1226 0x2cb401080190f2e)) (q (w 0x20f2005c007087a 0x2c42d401581ae 0x6641e8b9a8017 0x9a00dc94d0015) (w 0x8b448a851f0026 0x2b0459689c504ea 0x24002891f0036 0x60c11186b08027))) (q (q (w 0x404311854705de 0x2a2448a86ed0252 0xcc406b822d179e 0x2cb400987970e8e) (w 0x2c002801b1582 0x9d400c400b8012 0x1e72009c9c701ae 0x4c3a38331002a)) (q (w 0x6c5608b2d0016 0x216c0038005123e 0x1ce40b384928017 0x11ec23a40138016) (w 0x460088ba0802b 0x4400a80970065 0x3441a1813902be 0x1c00980090016)))))) (q (q (q (q (q (w 0x4484400990b6 0x72c0c780308017 0x1c7441b880c8023 0x20945604013830e) (w 0x4340088254802b 0x682008c22d1512 0xe94194802306be 0xc1f984a9094a)) (q (w 0x197c01c81cb0fee 0x1f943f885bf108a 0x35c4cc88f90bc2 0x20a45b54019845a) (w 0x43c00880790c16 0x2f4412a401b821a 0x15fa00ec01d003e 0x14a43f8801307aa))) (q (q (w 0x231c2f086cf03ea 0x1e5c00d89230196 0x244c24f82370e4a 0x35c1168019003a) (w 0xcec1934013923e 0x4c51f840f04ba 0x2b0448980a101ae 0x1d8411b4013893e)) (q (w 0x127c009875f0e86 0x179a009cac10362 0x12c155824503fe 0x6bc2f980af021e) (w 0xfcc0c780230396 0x16fc42280030072 0x17841d686190fe2 0x26643fb88f90bbe)))) (q (q (q (w 0xf62001c22d01ae 0xe841c1845708f6 0x182c32687cd07e6 0x74080810f0022) (w 0x4600080d7045a 0x35c00880bb1245 0x9ac59840118006 0x215441786b50daa)) (q (w 0x1e3c3dd838300e6 0xe06b80030022 0x12e43ef847b0449 0x105436d818b06c2) (w 0x4600084070fba 0x1e7423d853f0dd9 0x1b3c0c583610972 0x4428f879b082a))) (q (q (w 0xc0008407087a 0x2b0405080d7045a 0x1c4128013165a 0x3402640038002) (w 0x217c00a8113045a 0x40d889c70006 0x44848007165a 0x3608c85468007)) (q (w 0x642008c153098d 0x72c12281ff09f2 0x22c415580f30092 0x170c43881511512) (w 0x192426485e50c1a 0x12b44d18a4f0c9e 0x34456080d7080e 0x4e08989c7045a))))) (q (q (q (q (w 0x147c37680110d9d 0x272c4e7804100ae 0x2e6404e815b02c2 0x464898003087a) (w 0x193444784a11345 0x2b0453c814b04d6 0x44c0d889c701a2 0x2b040d889c701ae)) (q (w 0x2cb421e885f01a2 0x4600180111226 0x10406d800d11c1 0x54c04089cb139e) (w 0x235c1cf400d9732 0x1c5200ac0010976 0x5423d832b0132 0x3440a98343001a))) (q (q (w 0xc00889131732 0x117c04a891e801b 0x3442f80130972 0x271c0688ac102a6) (w 0x400180110362 0xc0459680011212 0x244a000c7d10002 0xeac48940038ea2)) (q (w 0x460d38912801b 0x2c00080090fa1 0x2622380019732 0x2005c2d50001) (w 0x26cc000400d801a 0x5657c80008027 0x200cc4030001 0x227c00640018022)))) (q (q (w 0x3c0058012801b 0x260048b988017 0x2400c80030015 0x2bc426e80168007) (w 0x2400180010017 0x54000c0071732 0x2c00640038012 0x2e6400080090006)) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h55 h59 h61 h79 h88 h90 h95 h97 h103 h115 h119 h120 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2451796 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1083 18),Z2219,Z3553⟩,⟨(R (R Z350 u79 79) u103 103),Z1412,Z2365,Z3840⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),(R Z3964 u79 79)⟩,⟨Z817,(R u55 Z1974 55),(R (R Z3093 u59 59) u64 64),Z4076⟩⟩,⟨⟨(R u1 Z102 1),Z1200,Z2253,Z3613⟩,⟨(R u1 Z423 1),Z1447,Z2448,Z3881⟩,⟨Z663,(R u115 Z1780 115),(R u63 (R u55 Z2820 55) 63),Z3986⟩,⟨(R u18 (R Z900 u2 2) 18),Z2064,(R (R Z3224 u125 125) u128 128),(R Z4120 u120 120)⟩⟩,⟨⟨Z194,(R Z1286 u90 90),(R (R Z2299 u47 47) u61 61),Z3697⟩,⟨Z489,Z1506,Z2488,Z3918⟩,⟨Z719,(R u98 Z1840 98),Z2947,(R (R Z4030 u23 23) u120 120)⟩,⟨(R u115 Z962 115),Z2109,Z3337,Z4144⟩⟩,⟨⟨(R u65 Z239 65),(R Z1388 u95 95),Z2330,Z3759⟩,⟨Z554,(R Z1547 u90 90),(R (R u115 Z2641 115) u119 119),Z3939⟩,⟨Z784,(R u34 Z1918 34),(R Z3015 u90 90),Z4054⟩,⟨Z1023,(R u98 Z2154 98),Z3463,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1108 82),Z2224,Z3575⟩,⟨Z384,Z1427,Z2370,Z3854⟩,⟨Z622,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),(R Z3970 u79 79)⟩,⟨Z821,Z2013,(R Z3118 u128 128),(R Z4095 u120 120)⟩⟩,⟨⟨(R u65 Z127 65),Z1239,Z2257,Z3618⟩,⟨(R u65 Z437 65),(R (R Z1471 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3899⟩,⟨(R Z668 u79 79),(R u34 Z1800 34),(R u55 Z2865 55),Z3997⟩,⟨(R u82 Z912 82),Z2076,(R Z3228 u125 125),Z4126⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1303 18),Z2304,Z3718⟩,⟨Z513,Z1516,(R u34 (R u18 Z2551 18) 34),Z3923⟩,⟨Z723,Z1866,(R Z2963 u125 125),Z4039⟩,⟨(R u18 Z971 18),(R Z2116 u97 97),Z3412,Z4148⟩⟩,⟨⟨(R Z296 u66 66),(R Z1393 u95 95),Z2337,Z3764⟩,⟨Z565,(R (R Z1628 u31 31) u64 64),Z2647,Z3945⟩,⟨Z788,(R u98 Z1937 98),(R u127 (R u115 Z3049 115) 127),Z4058⟩,⟨Z1053,(R u98 Z2163 98),Z3489,Z1053⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1121 82),Z2230,Z3582⟩,⟨Z401,Z1437,Z2376,Z3863⟩,⟨Z633,(R u98 Z1740 98),Z2787,(R Z3976 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2021,Z3177,(R Z4106 u103 103)⟩⟩,⟨⟨Z172,Z1259,Z2262,Z3635⟩,⟨(R u65 Z446 65),(R (R Z1496 u95 95) u125 125),Z2466,(R Z3906 u103 103)⟩,⟨Z693,(R u98 Z1826 98),Z2912,Z4008⟩,⟨Z948,Z2089,Z3318,Z4131⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1364 u31 31) u59 59),Z2315,Z3733⟩,⟨Z524,Z1530,(R u98 (R u82 Z2577 82) 98),Z3929⟩,⟨(R (R Z750 u31 31) u47 47),Z1888,Z2971,Z4043⟩,⟨(R u18 Z983 18),(R u34 Z2128 34),Z3439,Z4152⟩⟩,⟨⟨Z305,Z1399,Z2345,Z3799⟩,⟨Z590,Z1644,Z2693,Z3952⟩,⟨Z792,(R u98 Z1948 98),(R u127 Z3056 127),Z4063⟩,⟨Z1064,(R (R Z2193 u47 47) u59 59),Z3498,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1181 u95 95) u119 119),Z2240,Z3591⟩,⟨Z406,(R Z1441 u90 90),(R u127 Z2414 127),Z3873⟩,⟨Z651,Z1751,(R Z2802 u120 120),(R Z3980 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2052,(R (R Z3201 u61 61) u64 64),(R Z4111 u103 103)⟩⟩,⟨⟨Z186,Z1280,Z2268,Z3644⟩,⟨(R u65 Z452 65),Z1501,(R Z2484 u128 128),Z3913⟩,⟨Z704,(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),Z4012⟩,⟨(R u115 Z952 115),Z2097,Z3325,(R Z4137 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z1370,(R Z2326 u125 125),Z3741⟩,⟨Z541,Z1540,(R u115 Z2624 115),Z3935⟩,⟨Z780,Z1905,Z2992,Z4048⟩,⟨(R u82 Z1010 82),(R u98 Z2145 98),Z3456,Z4161⟩⟩,⟨⟨(R Z323 u23 23),Z1404,Z2358,Z3823⟩,⟨Z614,(R (R (R Z1656 u88 88) u95 95) u128 128),(R u55 Z2713 55),Z3958⟩,⟨Z797,(R u55 Z1964 55),(R u127 Z3063 127),Z4070⟩,⟨Z1074,Z2201,Z3521,Z1074⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1087 18),Z2221,Z3561⟩,⟨(R (R Z351 u79 79) u103 103),Z1413,Z2367,Z3841⟩,⟨Z619,(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),(R Z3965 u79 79)⟩,⟨Z818,(R u55 Z1977 55),(R (R Z3094 u59 59) u64 64),Z4077⟩⟩,⟨⟨(R u1 Z104 1),Z1202,Z2254,Z3614⟩,⟨(R u1 Z424 1),Z1452,(R (R Z2456 u47 47) u64 64),Z3895⟩,⟨Z664,(R u115 Z1792 115),(R u55 Z2860 55),Z3988⟩,⟨(R u82 Z902 82),Z2065,(R (R Z3225 u125 125) u128 128),Z4122⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1297 18),(R (R Z2300 u47 47) u61 61),Z3703⟩,⟨Z498,Z1508,(R Z2511 u51 51),(R Z3919 u79 79)⟩,⟨Z720,(R u98 Z1841 98),(R Z2959 u125 125),Z4034⟩,⟨(R u115 Z963 115),(R Z2112 u97 97),Z3339,(R Z4145 u120 120)⟩⟩,⟨⟨Z249,(R Z1389 u95 95),Z2331,Z3760⟩,⟨Z558,(R Z1548 u90 90),(R (R u115 Z2642 115) u119 119),(R Z3940 u79 79)⟩,⟨Z785,(R u34 Z1924 34),(R Z3016 u90 90),Z4055⟩,⟨(R Z1046 u23 23),(R u98 Z2157 98),Z3465,(R Z1046 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),Z2227,Z3578⟩,⟨Z386,Z1428,Z2371,Z3858⟩,⟨Z628,(R u98 Z1736 98),Z2753,(R Z3971 u79 79)⟩,⟨Z822,Z2016,(R Z3119 u128 128),(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),Z1242,Z2258,Z3619⟩,⟨(R u65 Z440 65),(R (R Z1473 u31 31) u61 61),Z2462,Z3901⟩,⟨(R Z670 u79 79),(R u34 Z1801 34),(R u55 Z2866 55),Z3998⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2077,(R u127 Z3258 127),Z4128⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1305 18),Z2307,Z3719⟩,⟨Z518,Z1520,(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨(R (R Z747 u31 31) u47 47),Z1867,(R Z2964 u125 125),Z4040⟩,⟨(R u18 Z972 18),(R u34 Z2119 34),Z3417,Z4149⟩⟩,⟨⟨(R Z298 u66 66),Z1394,Z2339,Z3765⟩,⟨Z571,(R (R Z1629 u31 31) u64 64),(R Z2670 u51 51),Z3946⟩,⟨Z789,(R u98 Z1942 98),(R u127 Z3050 127),Z4060⟩,⟨Z1057,Z2166,Z3491,Z1057⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2232,Z3586⟩,⟨(R Z403 u88 88),Z1438,Z2377,Z3864⟩,⟨Z634,(R u98 Z1742 98),Z2788,(R (R Z3977 u79 79) u120 120)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2026,(R (R Z3198 u61 61) u64 64),(R Z4107 u103 103)⟩⟩,⟨⟨Z176,Z1273,Z2265,Z3637⟩,⟨(R u65 Z447 65),(R (R Z1497 u95 95) u125 125),Z2468,Z3908⟩,⟨Z694,(R u98 Z1827 98),Z2922,(R Z4009 u120 120)⟩,⟨Z949,Z2091,Z3319,Z4132⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1366 u31 31) u59 59),Z2317,Z3735⟩,⟨Z525,Z1534,(R u98 (R u82 Z2583 82) 98),Z3930⟩,⟨Z777,Z1898,Z2989,Z4045⟩,⟨(R u18 Z985 18),(R u34 Z2131 34),Z3445,(R Z4158 u120 120)⟩⟩,⟨⟨Z309,Z1400,Z2355,Z3800⟩,⟨Z611,(R (R Z1653 u88 88) u95 95),(R Z2699 u120 120),Z3954⟩,⟨Z793,(R u98 Z1950 98),(R u127 Z3057 127),Z4064⟩,⟨Z1065,(R (R Z2195 u47 47) u59 59),Z3500,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1196,Z2242,Z3593⟩,⟨(R u1 Z408 1),(R Z1442 u90 90),(R u127 Z2420 127),Z3874⟩,⟨Z652,Z1753,(R Z2805 u120 120),Z3983⟩,⟨(R u82 (R u65 Z864 65) 82),Z2055,Z3220,(R Z4112 u103 103)⟩⟩,⟨⟨Z187,(R Z1282 u90 90),Z2269,Z3661⟩,⟨Z459,Z1502,(R Z2485 u128 128),(R Z3914 u120 120)⟩,⟨Z713,(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),Z4015⟩,⟨(R u115 Z953 115),Z2102,Z3327,Z4139⟩⟩,⟨⟨(R u65 Z233 65),Z1371,(R Z2327 u125 125),Z3745⟩,⟨Z542,Z1541,(R u115 Z2630 115),(R Z3936 u120 120)⟩,⟨Z781,(R u34 Z1906 34),Z2994,Z4049⟩,⟨(R u82 Z1011 82),(R u98 Z2148 98),Z3458,(R Z4162 u120 120)⟩⟩,⟨⟨Z329,Z1406,Z2359,Z3833⟩,⟨Z615,(R (R (R Z1657 u88 88) u95 95) u128 128),(R u55 Z2716 55),Z3959⟩,⟨Z814,Z1965,Z3071,Z4072⟩,⟨Z1076,Z2207,Z3525,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1089 18),Z2222,Z3572⟩,⟨Z363,Z1420,Z2368,Z3848⟩,⟨Z620,(R u34 Z1720 34),(R (R Z2750 u119 119) u125 125),(R Z3966 u79 79)⟩,⟨Z819,(R Z1980 u47 47),(R (R Z3096 u59 59) u64 64),Z4078⟩⟩,⟨⟨(R u65 Z125 65),(R Z1205 u23 23),Z2255,Z3615⟩,⟨(R u1 Z426 1),(R (R Z1469 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3896⟩,⟨(R Z666 u79 79),(R (R Z1794 u97 97) u103 103),(R u55 Z2862 55),(R Z3993 u103 103)⟩,⟨(R u82 Z906 82),Z2067,(R (R Z3226 u125 125) u128 128),Z4124⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1299 18),(R (R Z2302 u47 47) u61 61),Z3706⟩,⟨(R (R Z510 u66 66) u90 90),Z1510,(R u115 Z2525 115),Z3921⟩,⟨Z721,Z1852,(R Z2960 u125 125),Z4035⟩,⟨Z964,(R Z2114 u97 97),Z3341,(R Z4146 u120 120)⟩⟩,⟨⟨Z287,(R Z1390 u95 95),Z2332,Z3762⟩,⟨(R Z560 u79 79),(R Z1551 u90 90),(R (R u115 Z2645 115) u119 119),Z3942⟩,⟨Z786,(R u98 Z1932 98),(R Z3017 u90 90),Z4056⟩,⟨Z1051,(R u98 Z2160 98),Z3467,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1119 82),Z2228,Z3579⟩,⟨Z392,Z1429,Z2374,Z3860⟩,⟨Z630,(R u98 Z1737 98),Z2755,(R Z3972 u79 79)⟩,⟨Z823,Z2019,(R Z3120 u128 128),(R Z4104 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),Z1248,Z2259,Z3620⟩,⟨(R u65 Z441 65),Z1478,Z2463,Z3902⟩,⟨Z671,(R u34 Z1810 34),(R u55 Z2869 55),Z4000⟩,⟨Z917,Z2080,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R Z4129 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z1341,Z2309,Z3722⟩,⟨Z519,Z1528,(R u34 (R u18 Z2560 18) 34),Z3925⟩,⟨(R (R Z748 u31 31) u47 47),Z1875,Z2965,Z4041⟩,⟨(R u18 Z981 18),(R u34 Z2122 34),Z3420,Z4150⟩⟩,⟨⟨Z300,Z1395,Z2341,Z3773⟩,⟨Z584,(R (R Z1630 u31 31) u64 64),(R u115 Z2681 115),(R Z3949 u103 103)⟩,⟨Z790,(R u98 Z1943 98),(R u127 Z3051 127),(R Z4061 u120 120)⟩,⟨Z1058,Z2170,Z3495,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2233,Z3587⟩,⟨(R Z404 u88 88),Z1439,Z2380,Z3866⟩,⟨Z643,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2789,(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2028,(R (R Z3199 u61 61) u64 64),(R Z4109 u103 103)⟩⟩,⟨⟨Z184,Z1274,Z2266,Z3639⟩,⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),Z2470,Z3909⟩,⟨Z695,(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),(R Z4010 u120 120)⟩,⟨(R u115 Z950 115),Z2093,Z3321,Z4134⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1367 u31 31) u59 59),(R Z2323 u125 125),Z3737⟩,⟨Z529,Z1535,(R u98 (R u82 Z2586 82) 98),Z3931⟩,⟨Z778,(R (R Z1900 u97 97) u103 103),Z2990,(R Z4046 u120 120)⟩,⟨(R u82 Z998 82),(R u34 Z2135 34),Z3451,Z4159⟩⟩,⟨⟨Z315,Z1401,Z2356,Z3813⟩,⟨Z612,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2700,Z3956⟩,⟨Z795,Z1955,(R u127 (R u115 Z3061 115) 127),(R Z4067 u103 103)⟩,⟨Z1070,(R (R Z2196 u47 47) u59 59),Z3505,Z1070⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1197,Z2250,Z3595⟩,⟨(R u1 Z411 1),(R Z1444 u90 90),(R (R Z2430 u79 79) u103 103),Z3875⟩,⟨Z653,Z1764,(R u63 (R u55 Z2808 55) 63),Z3984⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2058 u103 103) u120 120),Z3221,(R Z4113 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1283 u90 90),Z2271,Z3670⟩,⟨(R Z483 u2 2),Z1503,(R Z2486 u128 128),Z3915⟩,⟨Z715,(R u98 Z1838 98),Z2941,Z4016⟩,⟨Z960,Z2103,Z3328,Z4140⟩⟩,⟨⟨(R u65 Z237 65),Z1375,(R Z2328 u125 125),Z3756⟩,⟨Z546,Z1542,(R u115 Z2635 115),Z3937⟩,⟨Z782,(R u34 Z1910 34),Z2997,Z4050⟩,⟨(R u82 Z1012 82),(R u98 Z2151 98),Z3460,(R Z4163 u120 120)⟩⟩,⟨⟨Z332,Z1407,Z2362,Z3835⟩,⟨Z616,(R u34 (R u1 Z1663 1) 34),Z2719,Z3960⟩,⟨Z815,(R u55 Z1968 55),Z3087,Z4074⟩,⟨(R u18 Z1077 18),Z2214,Z3545,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1107 82),Z2223,Z3574⟩,⟨Z383,Z1425,Z2369,Z3849⟩,⟨Z621,(R u34 (R Z1729 u2 2) 34),(R Z2751 u125 125),(R (R Z3969 u79 79) u103 103)⟩,⟨Z820,Z2011,Z3112,(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),Z1235,Z2256,Z3616⟩,⟨(R u65 Z434 65),(R (R Z1470 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),(R Z3897 u79 79)⟩,⟨(R Z667 u79 79),Z1799,(R u55 Z2863 55),(R Z3994 u103 103)⟩,⟨(R u82 Z909 82),Z2070,(R (R Z3227 u125 125) u128 128),Z4125⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1302 18),Z2303,Z3716⟩,⟨Z512,Z1513,(R Z2539 u97 97),(R Z3922 u23 23)⟩,⟨Z722,Z1854,(R Z2961 u125 125),(R Z4038 u103 103)⟩,⟨Z970,(R Z2115 u97 97),Z3385,Z4147⟩⟩,⟨⟨Z288,(R Z1392 u95 95),Z2333,Z3763⟩,⟨(R Z564 u79 79),Z1606,(R (R u115 Z2646 115) u119 119),Z3944⟩,⟨Z787,(R u98 Z1936 98),(R u127 Z3045 127),Z4057⟩,⟨Z1052,(R u98 Z2161 98),Z3488,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1120 82),Z2229,Z3581⟩,⟨(R Z400 u88 88),Z1430,Z2375,Z3861⟩,⟨Z632,(R u98 Z1739 98),Z2776,(R Z3974 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2020,(R Z3122 u128 128),(R Z4105 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),Z1251,Z2261,Z3632⟩,⟨(R u65 Z443 65),(R (R Z1495 u95 95) u125 125),Z2465,Z3903⟩,⟨Z678,(R u34 Z1812 34),Z2872,Z4007⟩,⟨(R (R Z940 u23 23) u51 51),Z2086,Z3317,Z4130⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1363 u31 31) u59 59),Z2313,Z3724⟩,⟨Z522,Z1529,(R u34 (R u18 Z2561 18) 34),(R Z3928 u103 103)⟩,⟨(R (R Z749 u31 31) u47 47),Z1886,Z2966,Z4042⟩,⟨(R u18 Z982 18),(R u34 Z2125 34),Z3437,Z4151⟩⟩,⟨⟨Z302,Z1398,Z2343,Z3774⟩,⟨Z588,(R (R Z1631 u31 31) u64 64),(R u115 Z2682 115),Z3951⟩,⟨Z791,(R u98 Z1944 98),(R u127 (R u115 Z3055 115) 127),Z4062⟩,⟨Z1063,(R (R Z2191 u47 47) u59 59),Z3496,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2235,Z3589⟩,⟨(R Z405 u88 88),Z1440,(R u127 Z2411 127),Z3868⟩,⟨Z650,Z1746,(R Z2800 u120 120),(R Z3979 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,(R (R Z3200 u61 61) u64 64),(R (R Z4110 u103 103) u120 120)⟩⟩,⟨⟨Z185,Z1277,Z2267,Z3641⟩,⟨(R u65 Z450 65),Z1500,(R Z2482 u128 128),Z3911⟩,⟨Z697,(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z4011⟩,⟨Z951,Z2094,Z3323,Z4136⟩⟩,⟨⟨(R u65 Z231 65),Z1369,(R Z2325 u125 125),Z3739⟩,⟨Z531,Z1536,(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨Z779,(R (R Z1901 u97 97) u103 103),Z2991,Z4047⟩,⟨(R u82 Z1000 82),(R u34 Z2137 34),Z3452,Z4160⟩⟩,⟨⟨Z318,Z1403,Z2357,Z3816⟩,⟨Z613,(R (R Z1655 u95 95) u128 128),(R u55 Z2712 55),(R Z3957 u120 120)⟩,⟨Z796,(R u55 Z1961 55),(R u127 (R u115 Z3062 115) 127),Z4069⟩,⟨Z1072,Z2197,Z3506,Z1072⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1199,Z2252,Z3596⟩,⟨(R u1 Z420 1),(R Z1446 u90 90),Z2435,Z3878⟩,⟨Z654,(R Z1769 u51 51),(R u63 (R u55 Z2814 55) 63),Z3985⟩,⟨(R u18 Z891 18),(R (R Z2060 u103 103) u120 120),Z3222,Z4119⟩⟩,⟨⟨(R Z191 u66 66),(R Z1285 u90 90),Z2276,Z3680⟩,⟨Z486,Z1504,(R Z2487 u128 128),Z3917⟩,⟨Z718,(R u98 Z1839 98),Z2942,(R (R Z4022 u23 23) u103 103)⟩,⟨(R u115 Z961 115),Z2106,Z3333,Z4143⟩⟩,⟨⟨(R u65 Z238 65),Z1381,Z2329,Z3758⟩,⟨Z548,Z1546,(R u115 Z2636 115),Z3938⟩,⟨Z783,(R u34 Z1916 34),Z3003,(R Z4053 u103 103)⟩,⟨(R Z1021 u88 88),(R u98 Z2152 98),Z3462,(R Z4164 u120 120)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1411,Z2364,Z3837⟩,⟨Z617,(R u34 (R u1 Z1666 1) 34),Z2733,(R Z3962 u79 79)⟩,⟨Z816,(R u55 Z1970 55),(R (R Z3092 u59 59) u64 64),(R Z4075 u120 120)⟩,⟨(R u18 Z1081 18),Z2217,Z3546,(R u18 Z1081 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
