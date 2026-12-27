import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2457317 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117657945423896) (lf 90119) (lf 90119)) (lf 7315234859) (lf 1080987069898621072) (lf 1666395641519816786)) (node (node (lf 9731956875) (lf 131953610063926) (lf 9731956875) (lf 9731956875)) (lf 16443154611) (lf 66526426767385) (lf 139104127525053)) (node (node (lf 14429905047) (lf 136354475212896) (lf 14429905047) (lf 14429905047)) (lf 68723570810909) (lf 9298154428528259072156) (lf 3391803)) (node (lf 53328528777233) (lf 15638012041) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 4765048839) (lf 10469621788) (lf 4765048839) (lf 4765048839)) (lf 11476983951) (lf 133605361377491) (lf 68727329415253)) (node (node (lf 114910844559497) (lf 138550948364346) (lf 114910844559497) (lf 114910844559497)) (lf 101717107957927) (lf 9150562459341049888920) (lf 8657969249)) (node (node (lf 50029725442067) (lf 133056342933606) (lf 50029725442067) (lf 50029725442067)) (lf 9298010295745849426076) (lf 106390194929471083827036192) (lf 3375433)) (node (lf 1876137) (lf 5436448843) (lf 130307900137643) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 639011) (lf 110512261177481) (lf 110512261177481)) (lf 1974449) (lf 14832836821) (lf 2040039)) (node (node (lf 12013723795) (lf 1876046) (lf 12013723795) (lf 12013723795)) (lf 12416639157) (lf 120410617757850) (lf 3490065)) (node (lf 14698111123) (lf 1876169) (lf 827491) (lf 3424599)) (node (lf 1384489) (lf 44535523139599) (lf 110016382146554406048989228) (lf 3539325))) (node (node (node (lf 11476885643) (lf 16241279011) (lf 11476885643) (lf 11476885643)) (lf 102816485367955) (lf 14564384919) (lf 13872528070709319761976)) (node (node (lf 954862087250813074) (lf 138552827412566) (lf 954862087250813074) (lf 954862087250813074)) (lf 11584825526706189451290) (lf 123709890978005) (lf 3260709)) (node (lf 121508719730843) (lf 126457260597382) (lf 128108608643239) (lf 3514795)) (node (lf 15637881001) (lf 62127843434513) (lf 13577380161132188991568) (lf 119856431841296)))) (node (node (node (node (lf 1335431) (lf 15369175064) (lf 1335431) (lf 1335431)) (lf 7315234829) (lf 47834460741651) (lf 16443662563)) (node (node (lf 1187983) (lf 12482797626) (lf 1187983) (lf 1187983)) (lf 12685058197) (lf 123709622509769) (lf 139104060407996)) (node (node (lf 48932092911641) (lf 15704342629) (lf 48932092911641) (lf 48932092911641)) (lf 12685107373) (lf 6510338127) (lf 3522875)) (node (lf 417827) (lf 58829174317131) (lf 9150666052579048063144) (lf 3457393))) (node (node (node (lf 10134610055) (lf 10469810204) (lf 10134610055) (lf 10134610055)) (lf 11812520078) (lf 1089988771796639890) (lf 112434528969722038816768052)) (node (node (lf 936845489248256140) (lf 15033172035) (lf 936845489248256140) (lf 936845489248256140)) (lf 12282290327) (lf 12765570287955625001034) (lf 3260675)) (node (node (lf 50031738707987) (lf 133056611369066) (lf 50031738707987) (lf 50031738707987)) (lf 12617973936) (lf 15101296856) (lf 3375437)) (node (lf 1026919682631073954) (lf 7315529805) (lf 1062978719843958954) (lf 3449251))) (node (node (node (lf 5033271307) (lf 14630469667) (lf 5033271307) (lf 5033271307)) (lf 11879653521) (lf 14832803989) (lf 1990871)) (node (node (lf 14161436819) (lf 16241279054) (lf 14161436819) (lf 14161436819)) (lf 12416622745) (lf 68725987057755) (lf 3277079)) (node (lf 120409073868947) (lf 125358554317000) (lf 1876195) (lf 3178841)) (node (lf 3825606697) (lf 12322785372643846045710) (lf 132507057873069) (lf 3441023))) (node (node (node (lf 24740152582155) (lf 16912449571) (lf 24740152582155) (lf 24740152582155)) (lf 6863008549520194945170) (lf 53332287348821) (lf 136905641107641)) (node (node (lf 47832447000599) (lf 126458467762266) (lf 47832447000599) (lf 47832447000599)) (lf 103916399583387) (lf 139103053766869) (lf 3211559)) (node (lf 990895282651873428) (lf 5973352521) (lf 66528037642343) (lf 3342691)) (node (lf 58827831861259) (lf 62127843385361) (lf 132507057856721) (lf 128652524994576)))) (node (node (node (node (lf 89070240874630) (lf 133051108442136) (lf 89070240874630) (lf 89070240874630)) (lf 15906218155) (lf 50033618214931) (lf 16309313747)) (node (node (lf 9346855575561) (lf 123157785346106) (lf 9346855575561) (lf 9346855575561)) (lf 34638441930803) (lf 136904298930389) (lf 1056831)) (node (node (lf 101715094462601) (lf 16241279077) (lf 101715094462601) (lf 101715094462601)) (lf 139100906021037) (lf 1843297) (lf 3178821)) (node (lf 1466531) (lf 99740291179273090748661770) (lf 1925227) (lf 3359091))) (node (node (node (lf 13355901063) (lf 131951865233436) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 7852433491) (lf 139104664576181)) (node (node (lf 5570207763) (lf 16107044931) (lf 5570207763) (lf 5570207763)) (lf 66524279136309) (lf 121510733439131) (lf 3416479)) (node (node (lf 12550643867) (lf 136355548954736) (lf 12550643867) (lf 12550643867)) (lf 12617973936) (lf 63229100089443) (lf 3457359)) (node (lf 10847144904496058220550) (lf 14832738507) (lf 68727060930667) (lf 3187075))) (node (node (node (lf 2885902347) (lf 1876003) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 52232775720983) (lf 1761463)) (node (node (lf 46731190542357) (lf 123159664394326) (lf 46731190542357) (lf 46731190542357)) (lf 16711622809) (lf 68725718605901) (lf 3490073)) (node (lf 85835946946058649289785356) (lf 56630687899719) (lf 1892455) (lf 3490139)) (node (lf 11879653543) (lf 1712209) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 86321394720907) (lf 12214452278) (lf 86321394720907) (lf 86321394720907)) (lf 1482805) (lf 66526963769431) (lf 68727329366077)) (node (node (lf 10268893331) (lf 136354072559706) (lf 10268893331) (lf 10268893331)) (lf 103366643826842) (lf 123709890928797) (lf 3162419)) (node (lf 10335993998) (lf 14027399367) (lf 66527500754985) (lf 3457383)) (node (lf 11611234443) (lf 132505178579089) (lf 132506990739664) (lf 138548129792016)))) (node (node (node (node (lf 2617368583) (lf 10940022812) (lf 2617368583) (lf 2617368583)) (lf 12684992653) (lf 102158438002440724053245970) (lf 2007157)) (node (node (lf 82209907429036952849055752) (lf 128655343566906) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11437260579666835947558) (lf 136904298930329) (lf 8658067569)) (node (node (lf 972878684850667668) (lf 16912449637) (lf 972878684850667668) (lf 972878684850667668)) (lf 12684992669) (lf 53332287299617) (lf 3293509)) (node (lf 1417379) (lf 119860459298954) (lf 1630362445917274154) (lf 3539315))) (node (node (node (lf 40133852274697) (lf 12214255651) (lf 40133852274697) (lf 40133852274697)) (lf 1450153) (lf 7852499029) (lf 9150688575524852891828)) (node (node (lf 5570453523) (lf 14362001486) (lf 5570453523) (lf 5570453523)) (lf 66524279119897) (lf 990912328639266970) (lf 3547567)) (node (node (lf 102814874558603) (lf 138555109113976) (lf 102814874558603) (lf 102814874558603)) (lf 811075) (lf 1053968771944571042) (lf 3195219)) (node (lf 12282290311) (lf 14027432077) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 10403029131) (lf 15704342563) (lf 10403029131) (lf 10403029131)) (lf 63225878470707) (lf 12617996333166656897046) (lf 66528306077753)) (node (node (lf 99516071190675) (lf 128657222615126) (lf 99516071190675) (lf 99516071190675)) (lf 33539064422427) (lf 68725987057741) (lf 3522845)) (node (lf 103914386186389) (lf 98530627489893313900199942) (lf 1612345848116297798) (lf 3408225)) (node (lf 12416589993) (lf 53331750412361) (lf 9298240007367613317292) (lf 102264245534736))) (node (node (node (lf 918828892453707914) (lf 12214640694) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094107701) (lf 66526963769429) (lf 14020102025498824900668)) (node (node (lf 12282159251) (lf 126458870415456) (lf 12282159251) (lf 12282159251)) (lf 68723570860085) (lf 139103053717661) (lf 3424567)) (node (lf 1228942) (lf 15638077641) (lf 108807456308923179341512744) (lf 3391851)) (node (lf 15771984011) (lf 132506252353681) (lf 1085497268139327664) (lf 100065759117336))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119856968712216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 1728595) (lf 1666395641519816754)) (node (node (lf 9731956875) (lf 133053121708086) (lf 9731956875) (lf 9731956875)) (lf 12685090997) (lf 103972048137830297449857048) (lf 139104597410012)) (node (node (lf 7896026202252887867526) (lf 138553498501216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 68723570745373) (lf 9298167940976408625308) (lf 3440955)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 136905372803273) (lf 3375473))) (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (lf 96768433111182) (lf 120410953375891) (lf 68727329415221)) (node (node (lf 792713258540826760) (lf 639043) (lf 792713258540826760) (lf 792713258540826760)) (lf 12416639143) (lf 9150593986187843141784) (lf 3162371)) (node (node (lf 32437539397643) (lf 136354877866086) (lf 32437539397643) (lf 32437539397643)) (lf 4228341815) (lf 106390194929469984315408416) (lf 3490121)) (node (lf 1482925) (lf 6241755211) (lf 129207851638955) (lf 3375481))) (node (node (node (lf 900812294115631238) (lf 1335374) (lf 900812294115631238) (lf 900812294115631238)) (lf 16174686353) (lf 16443449557) (lf 2040023)) (node (node (lf 14161207443) (lf 15435874382) (lf 14161207443) (lf 14161207443)) (lf 12416639145) (lf 1810525) (lf 3522833)) (node (lf 12550627467) (lf 1745101) (lf 860261) (lf 3473751)) (node (lf 3288670247) (lf 44535523106831) (lf 110016824868412175078228012) (lf 3359103))) (node (node (node (lf 13624369291) (lf 16241680498) (lf 13624369291) (lf 13624369291)) (lf 133603213615283) (lf 14430134423) (lf 16712114393)) (node (node (lf 954862087519248530) (lf 123159932829786) (lf 954862087519248530) (lf 954862087519248530)) (lf 11584834533905444192282) (lf 123709890977997) (lf 3309861)) (node (lf 121508719730837) (lf 1646665) (lf 15504007335) (lf 3539297)) (node (lf 15637749897) (lf 62128917192781) (lf 13577380161132188991536) (lf 123154966773776)))) (node (node (node (node (lf 1204363) (lf 126454038577176) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 63228026200147) (lf 16443662547)) (node (node (lf 1171595) (lf 12482887738) (lf 1171595) (lf 1171595)) (lf 16443220149) (lf 136904298930391) (lf 1139544861982818492)) (node (node (lf 84628054144109948558278664) (lf 15705350250) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12685107357) (lf 6376087639) (lf 3326269)) (node (lf 811043) (lf 58829979639883) (lf 8855486620552901755048) (lf 3482023))) (node (node (node (lf 11208351879) (lf 15369207836) (lf 11208351879) (lf 11208351879)) (lf 11409866894) (lf 1089990970819895442) (lf 112434676543674628493180980)) (node (node (lf 936845489248256136) (lf 1876035) (lf 936845489248256136) (lf 936845489248256136)) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3293443)) (node (node (lf 50031738707979) (lf 136355146301546) (lf 50031738707979) (lf 50031738707979)) (lf 1540280) (lf 15101296848) (lf 3359055)) (node (lf 1368103) (lf 7315628109) (lf 129758144315562) (lf 3473785))) (node (node (node (lf 1812062219) (lf 14631067738) (lf 1812062219) (lf 1812062219)) (lf 16174686377) (lf 1761367) (lf 1990839)) (node (node (lf 1220629) (lf 16643981390) (lf 1220629) (lf 1220629)) (lf 16711622837) (lf 53332555816989) (lf 3375385)) (node (lf 120409073868939) (lf 1630279) (lf 1908965) (lf 3359067)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 139104127639757) (lf 3473791))) (node (node (node (lf 24740957888523) (lf 16912769148) (lf 24740957888523) (lf 24740957888523)) (lf 8929043885775664726162) (lf 66526426882133) (lf 1121530463204868280)) (node (node (lf 47832446984211) (lf 128657491050586) (lf 47832446984211) (lf 47832446984211)) (lf 102816351084699) (lf 139103053766861) (lf 3162411)) (node (lf 990895282651873420) (lf 7047094345) (lf 62129454243913) (lf 3359079)) (node (lf 10994520700901422022666) (lf 62128917192721) (lf 132507057856689) (lf 131951059927056)))) (node (node (node (node (lf 1105927) (lf 136349643374616) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 63227757748243) (lf 16309313715)) (node (node (lf 26940249612303) (lf 12483076154) (lf 26940249612303) (lf 26940249612303)) (lf 31339772796951) (lf 123709622493337) (lf 778303)) (node (node (lf 119309428007063) (lf 16242221170) (lf 119309428007063) (lf 119309428007063)) (lf 139100906021021) (lf 53332555800657) (lf 3195205)) (node (lf 1859747) (lf 99740291233316286277107722) (lf 59930564976683) (lf 3391859))) (node (node (node (lf 1122313) (lf 133051376877596) (lf 1122313) (lf 1122313)) (lf 1450157) (lf 5704933397) (lf 139104933028053)) (node (node (lf 3422740499) (lf 16241279043) (lf 3422740499) (lf 3422740499)) (lf 31339772715033) (lf 121510733373595) (lf 3449251)) (node (node (lf 14698127515) (lf 138554572243056) (lf 14698127515) (lf 14698127515)) (lf 581699) (lf 106993846205060452603936802) (lf 3490127)) (node (lf 12282306727) (lf 15906480331) (lf 62129722712141) (lf 3219847))) (node (node (node (lf 5033385995) (lf 1876131) (lf 5033385995) (lf 5033385995)) (lf 63225610018867) (lf 48934106488855) (lf 1117025763931635894)) (node (node (lf 10182981059645284720658) (lf 14362124374) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 9150418326558640242840) (lf 51133398229021) (lf 3522841)) (node (lf 85837127537679366701088780) (lf 56630687948871) (lf 57731273482311) (lf 3539291)) (node (lf 12416524455) (lf 53331750412365) (lf 139104127393965) (lf 85771570872336))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 3825639475) (lf 53332287348761) (lf 68727329235005)) (node (node (lf 10268893319) (lf 138553095848026) (lf 10268893319) (lf 10268893319)) (lf 103366643761306) (lf 139103322218701) (lf 3309875)) (node (lf 10335993998) (lf 14564270279) (lf 66528037642313) (lf 3506535)) (node (lf 15772000427) (lf 132506252353737) (lf 132506990739632) (lf 85772107743256)))) (node (node (node (node (lf 4764852231) (lf 100066027552796) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 102158438020455122562727954) (lf 68727597867123)) (node (node (lf 114908697059469) (lf 131953878499386) (lf 114908697059469) (lf 114908697059469)) (lf 11437260579666835947542) (lf 9150593986187843240136) (lf 8658067553)) (node (node (lf 972878684850667656) (lf 16913309820) (lf 972878684850667656) (lf 972878684850667656)) (lf 16980091053) (lf 106390194929471084095537232) (lf 3342661)) (node (lf 1482915) (lf 128656552321162) (lf 1630361895557480490) (lf 3178869))) (node (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 11879653521) (lf 14564368595) (lf 9298262528114529304756)) (node (node (lf 10134659219) (lf 14630469710) (lf 10134659219) (lf 10134659219)) (lf 66524279021593) (lf 120960977617050) (lf 3383707)) (node (lf 120407060603019) (lf 11953940565911115726914) (lf 1089997568963535010) (lf 3277139)) (node (lf 15503646887) (lf 15906611405) (lf 68727060930605) (lf 3441021))) (node (node (node (lf 10403045515) (lf 15704809578) (lf 10403045515) (lf 10403045515)) (lf 92484965266054652776169490) (lf 12617996333166656798742) (lf 13872528070710125199448)) (node (node (lf 99516339626131) (lf 131955757547606) (lf 99516339626131) (lf 99516339626131)) (lf 11584834534455804051498) (lf 68725987057693) (lf 3178789)) (node (lf 121506572230805) (lf 98531217785703672605851654) (lf 1612345848116297766) (lf 3440993)) (node (lf 11879653513) (lf 44535523123217) (lf 1974385) (lf 9664225296))) (node (node (node (lf 1171471) (lf 15369420854) (lf 1171471) (lf 1171471)) (lf 7852204085) (lf 66526426865689) (lf 14020102025498824769596)) (node (node (lf 14429642899) (lf 128657893703776) (lf 14429642899) (lf 14429642899)) (lf 33539064438813) (lf 139103053652125) (lf 3522871)) (node (lf 10335993998) (lf 14027399305) (lf 108807751456828358694338600) (lf 3457387)) (node (lf 129205167022219) (lf 1008921229187940496) (lf 1990771) (lf 102264782405656))))) (node (node (node (node (node (lf 1138823) (lf 123155503644696) (lf 1138823) (lf 1138823)) (lf 7315267629) (lf 50033618231379) (lf 1666395641519685682)) (node (node (lf 9731956871) (lf 136351656640566) (lf 9731956871) (lf 9731956871)) (lf 12416622741) (lf 123709622509781) (lf 139104597409980)) (node (node (lf 1253401) (lf 15435874405) (lf 1253401) (lf 1253401)) (lf 11658617006051033448476) (lf 6510338139) (lf 3473723)) (node (lf 319523) (lf 1663051) (lf 136905372803241) (lf 3408241))) (node (node (node (lf 10134560903) (lf 119857237147676) (lf 10134560903) (lf 10134560903)) (lf 11812552870) (lf 133605361344659) (lf 68727597867093)) (node (node (lf 936828446616682632) (lf 14362001475) (lf 936828446616682632) (lf 936828446616682632)) (lf 12416639127) (lf 1794139) (lf 3187075)) (node (node (lf 50029725442059) (lf 138553901154406) (lf 50029725442059) (lf 50029725442059)) (lf 12685090993) (lf 123709890961617) (lf 3162443)) (node (lf 1876141) (lf 7315497035) (lf 129758144512202) (lf 3408249))) (node (node (node (lf 900812294652502150) (lf 14362001443) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686289) (lf 14564368533) (lf 2039991)) (node (node (lf 12013756563) (lf 15704342606) (lf 12013756563) (lf 12013756563)) (lf 12416639129) (lf 53332555817045) (lf 3178773)) (node (lf 14698111115) (lf 1876173) (lf 893029) (lf 3490135)) (node (lf 3825541159) (lf 43435743043599) (lf 139104396091627) (lf 3383707))) (node (node (node (lf 13624500363) (lf 16643981347) (lf 13624500363) (lf 13624500363)) (lf 102816619585683) (lf 972895731106496662) (lf 16712114361)) (node (node (lf 1237015) (lf 14630559834) (lf 1237015) (lf 1237015)) (lf 103916399648939) (lf 139103322218715) (lf 3326245)) (node (lf 846763051944411276) (lf 5436416071) (lf 1044962122311188646) (lf 3162467)) (node (lf 1400875) (lf 62127843418129) (lf 13577380161132188794928) (lf 15369109520)))) (node (node (node (node (lf 1335435) (lf 128653061865496) (lf 1335435) (lf 1335435)) (lf 12684992683) (lf 63227623530515) (lf 134706483716307)) (node (node (lf 1171591) (lf 117660227125306) (lf 1171591) (lf 1171591)) (lf 9002857885867424759956) (lf 123709622509721) (lf 1139544861982818492)) (node (node (lf 84628054252200188107210772) (lf 16107044965) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16980091067) (lf 6376087631) (lf 3350935)) (node (lf 1368227) (lf 50033081278475) (lf 9150634525732254580904) (lf 3506545))) (node (node (node (lf 13355835527) (lf 126454307012636) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 1744981) (lf 139104933028083)) (node (node (lf 936845489248239752) (lf 15435874371) (lf 936845489248239752) (lf 936845489248239752)) (lf 1515577) (lf 12765570287955624935450) (lf 3326211)) (node (node (lf 10537361555) (lf 138554169589866) (lf 10537361555) (lf 10537361555)) (lf 1540272) (lf 15101264080) (lf 3408207)) (node (lf 56628540153895) (lf 100344827939109294114947084) (lf 129207784521898) (lf 3506553))) (node (node (node (lf 2885804043) (lf 15033172003) (lf 2885804043) (lf 2885804043)) (lf 16174686353) (lf 52232775721043) (lf 1892567)) (node (node (lf 15944596496403) (lf 16912449614) (lf 15944596496403) (lf 15944596496403)) (lf 12416524441) (lf 68725718605909) (lf 3408153)) (node (lf 8043618171440365453450) (lf 47834058006599) (lf 1941733) (lf 3391835)) (node (lf 7046897705) (lf 12322848423588720590862) (lf 139104127639725) (lf 3506559))) (node (node (node (lf 24740957921293) (lf 102266795671606) (lf 24740957921293) (lf 24740957921293)) (lf 8929061900174174208146) (lf 48934106603545) (lf 2072701)) (node (node (lf 47832446984199) (lf 131956025983066) (lf 47832446984199) (lf 47832446984199)) (lf 846779546229620890) (lf 139103053766813) (lf 3244331)) (node (lf 990895282651824268) (lf 7047159881) (lf 62129454243881) (lf 3408231)) (node (lf 10994736873683535806474) (lf 132506252353741) (lf 132507057660081) (lf 133050571571216)))) (node (node (node (node (lf 2617319431) (lf 138548666662936) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 63228026183699) (lf 16309182643)) (node (node (lf 82209907429036952849072140) (lf 15369453626) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 34638441930775) (lf 136904298930377) (lf 210015311609918)) (node (node (lf 828746454143238280) (lf 16643981413) (lf 828746454143238280) (lf 828746454143238280)) (lf 12685058205) (lf 53332555800609) (lf 3227973)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 1630362445917470794) (lf 3424627))) (node (node (node (lf 13745036271623) (lf 136349911810076) (lf 13745036271623) (lf 13745036271623)) (lf 11879686289) (lf 6241853525) (lf 139104933028021)) (node (node (lf 5570224147) (lf 16643981379) (lf 5570224147) (lf 5570224147)) (lf 66524279136297) (lf 120410684874907) (lf 3482023)) (node (node (lf 102814874558611) (lf 136355683172466) (lf 102814874558611) (lf 102814874558611)) (lf 614467) (lf 106994141370980030466244642) (lf 3539279)) (node (lf 11342766215) (lf 14832771277) (lf 62129722712109) (lf 3375485))) (node (node (node (lf 5033517067) (lf 15435874339) (lf 5033517067) (lf 5033517067)) (lf 63225878454323) (lf 52232641470487) (lf 2039929)) (node (node (lf 10182981059645553156114) (lf 15369683030) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1531963) (lf 68725718605853) (lf 3391773)) (node (lf 85837127663781805736280084) (lf 47834057990151) (lf 57731273482279) (lf 3318163)) (node (lf 11342766217) (lf 62127843434573) (lf 8855504637150434525356) (lf 10939924496))) (node (node (node (lf 112710479126669) (lf 119858981978166) (lf 112710479126669) (lf 112710479126669)) (lf 4094074931) (lf 66526426882121) (lf 68726792364093)) (node (node (lf 12282175639) (lf 15033213024) (lf 12282175639) (lf 12282175639)) (lf 102816283967642) (lf 123709890863261) (lf 3359031)) (node (lf 1261718) (lf 13490512009) (lf 66528037642281) (lf 3309929)) (node (lf 12550758539) (lf 123709085524113) (lf 132506990543024) (lf 10200834072)))) (node (node (node (node (lf 2617434119) (lf 102265050841116) (lf 2617434119) (lf 2617434119)) (lf 11879669903) (lf 120410953392339) (lf 66528306159701)) (node (node (lf 97316511015049) (lf 133053390143546) (lf 97316511015049) (lf 97316511015049)) (lf 11437260579666835849238) (lf 8265118743802991411352) (lf 8658034801)) (node (node (lf 972878684850651272) (lf 128658296356966) (lf 972878684850651272) (lf 972878684850651272)) (lf 16980091037) (lf 106390194929471084095537184) (lf 3162439)) (node (lf 1417385) (lf 1053962173263995018) (lf 130307900334283) (lf 3277173))) (node (node (node (lf 92919001325703) (lf 12482723875) (lf 92919001325703) (lf 92919001325703)) (lf 16174686377) (lf 14832804051) (lf 9298276040562678857908)) (node (node (lf 10403094675) (lf 15033172046) (lf 10403094675) (lf 10403094675)) (lf 11511025036863824265240) (lf 120960977551514) (lf 3375377)) (node (lf 120409073885339) (lf 1679561) (lf 1089999767986790562) (lf 3359063)) (node (lf 15503515783) (lf 14832738445) (lf 62129722466349) (lf 3473789))) (node (node (node (lf 11476787339) (lf 16107044899) (lf 11476787339) (lf 11476787339)) (lf 92487031319405306755432466) (lf 12617996332616565440534) (lf 13872528070710125199416)) (node (node (lf 117108525670547) (lf 133055269191766) (lf 117108525670547) (lf 117108525670547)) (lf 11584834534455804051482) (lf 68725718556701) (lf 3195173)) (node (lf 103914386186381) (lf 118210990497927) (lf 1612345848116068390) (lf 3473761)) (node (lf 15637815465) (lf 62128917192783) (lf 62129722695761) (lf 9664315408))) (node (node (node (lf 43431850270731) (lf 126456051843126) (lf 43431850270731) (lf 43431850270731)) (lf 12416622771) (lf 66526963769417) (lf 14020102025498287898684)) (node (node (lf 12282159239) (lf 131956428636256) (lf 12282159239) (lf 12282159239)) (lf 68723570860077) (lf 9298167940976811344076) (lf 3211577)) (node (lf 18143888220177) (lf 15638143177) (lf 136905372803303) (lf 3244397)) (node (lf 8633913990596238000266) (lf 1080978823225868432) (lf 64329148555347) (lf 10201096216))))) (node (node (node (node (node (lf 1204359) (lf 10201374744) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 63227757764691) (lf 1666395090623021106)) (node (node (lf 9731956871) (lf 138550679928886) (lf 9731956871) (lf 9731956871)) (lf 16443187381) (lf 119311441764505) (lf 139104597278908)) (node (node (lf 48930482233367) (lf 15436914790) (lf 48930482233367) (lf 48930482233367)) (lf 12685107381) (lf 6510338135) (lf 3506491)) (node (lf 352291) (lf 50033081294923) (lf 132506789159081) (lf 3441009))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 11812552846) (lf 981902380739747986) (lf 68727597867061)) (node (node (lf 7674638247921714299016) (lf 14630469699) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282388647) (lf 51133398278219) (lf 3195139)) (node (node (lf 50031738724379) (lf 131957099724906) (lf 50031738724379) (lf 50031738724379)) (lf 12617973936) (lf 123709823844560) (lf 3342667)) (node (lf 1876149) (lf 6241787981) (lf 129758144512170) (lf 3424633))) (node (node (node (lf 1138699) (lf 14362632278) (lf 1138699) (lf 1138699)) (lf 16174686381) (lf 16443482325) (lf 1990887)) (node (node (lf 14161240211) (lf 16107044942) (lf 14161240211) (lf 14161240211)) (lf 16711622839) (lf 53332555817037) (lf 3277077)) (node (lf 14698373275) (lf 1876181) (lf 958565) (lf 3539287)) (node (lf 7046766631) (lf 12322848423588720623686) (lf 132507057873101) (lf 3408255))) (node (node (node (lf 15944059559947) (lf 16644333688) (lf 15944059559947) (lf 15944059559947)) (lf 133603213598867) (lf 1777753) (lf 16711884985)) (node (node (lf 30238247673863) (lf 15369715802) (lf 30238247673863) (lf 30238247673863)) (lf 103916399648923) (lf 123709890977949) (lf 3162407)) (node (lf 990878240020267148) (lf 7047028807) (lf 1908841) (lf 3309923)) (node (lf 58827831877675) (lf 62128917192777) (lf 13577380161131920359472) (lf 126453501706256)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 11611234445) (lf 63228026216531) (lf 134706483716275)) (node (node (lf 1187857) (lf 119859250413626) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 119311441666201) (lf 1056863)) (node (node (lf 84628054252200188107210760) (lf 16108003440) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916399599773) (lf 6376054863) (lf 3547567)) (node (lf 1400995) (lf 58829174300683) (lf 9150666052578913616040) (lf 3539313))) (node (node (node (lf 11208417415) (lf 128653330300956) (lf 11208417415) (lf 11208417415)) (lf 62125695672337) (lf 5973385299) (lf 139104664576213)) (node (node (lf 1204243) (lf 15704342595) (lf 1204243) (lf 1204243)) (lf 31339772813337) (lf 12765570287405265141786) (lf 3350935)) (node (node (lf 10537361547) (lf 133057014022256) (lf 10537361547) (lf 10537361547)) (lf 1507504) (lf 1859683) (lf 3440975)) (node (lf 56628540137479) (lf 14027432139) (lf 1941613) (lf 3539321))) (node (node (node (lf 5033287691) (lf 15033720928) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 48934106587159) (lf 1892535)) (node (node (lf 29139004497941) (lf 119861129461846) (lf 29139004497941) (lf 29139004497941)) (lf 16711622825) (lf 51133398294557) (lf 3473689)) (node (lf 33537319477275) (lf 56630151028807) (lf 2007269) (lf 3440987)) (node (lf 7046766601) (lf 12322848423038629232654) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 42333143965709) (lf 12214362166) (lf 42333143965709) (lf 42333143965709)) (lf 8929061901273685835922) (lf 53332287348809) (lf 68727329366109)) (node (node (lf 10256632912558071889926) (lf 133055537627226) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 103366643826858) (lf 139103322218709) (lf 3309867)) (node (lf 10403111055) (lf 99135754527527676485877768) (lf 66527500755017) (lf 3424615)) (node (lf 12550774955) (lf 123709085556881) (lf 132506789224625) (lf 136349106503696)))) (node (node (node (node (lf 1543626759) (lf 10469269532) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 102157552558725185994768402) (lf 1099011914909499570)) (node (node (lf 82209907429036952849072136) (lf 126456320278586) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 34638307581975) (lf 123709622395033) (lf 8658067577)) (node (node (lf 972861642219094152) (lf 16644874360) (lf 972861642219094152) (lf 972861642219094152)) (lf 16980091061) (lf 53332555735073) (lf 3260741)) (node (lf 1384611) (lf 129207314768011) (lf 1630362445917470762) (lf 3506547))) (node (node (node (lf 22541666230281) (lf 138548935098396) (lf 22541666230281) (lf 22541666230281)) (lf 16174686381) (lf 7852466261) (lf 9298276040563618513076)) (node (node (lf 3422773267) (lf 16912449603) (lf 3422773267) (lf 3422773267)) (lf 66524279136281) (lf 120960977617098) (lf 3514795)) (node (node (lf 120407060603027) (lf 138554706460786) (lf 120407060603027) (lf 120407060603027)) (lf 680003) (lf 133606435250403) (lf 3162451)) (node (lf 15503532199) (lf 15906513101) (lf 68726792478765) (lf 3391869))) (node (node (node (lf 9597722763) (lf 15436374118) (lf 9597722763) (lf 9597722763)) (lf 32439284424723) (lf 12617996333166656897094) (lf 66528306077785)) (node (node (lf 86321931657363) (lf 126458199326806) (lf 86321931657363) (lf 86321931657363)) (lf 33539064487963) (lf 68725987057749) (lf 3490077)) (node (lf 85837127663781805736280076) (lf 56630151012359) (lf 57731273252903) (lf 3375457)) (node (lf 15637749927) (lf 44535523155985) (lf 9298226494919463764140) (lf 100065222246416))) (node (node (node (lf 918828891648401546) (lf 123157516910646) (lf 918828891648401546) (lf 918828891648401546)) (lf 7852171315) (lf 66526426882073) (lf 14020102025498824900700)) (node (node (lf 14429659287) (lf 15369764960) (lf 14429659287) (lf 14429659287)) (lf 1548349) (lf 139103322218653) (lf 3408183)) (node (lf 1261710) (lf 14564335817) (lf 62129453998121) (lf 3359083)) (node (lf 15772115115) (lf 132505178546321) (lf 132506722107568) (lf 10939990040)))) (node (node (node (node (lf 4764917767) (lf 10469531676) (lf 4764917767) (lf 4764917767)) (lf 11879637135) (lf 133605361361107) (lf 66528306159669)) (node (node (lf 114908697059465) (lf 136351925076026) (lf 114908697059465) (lf 114908697059465)) (lf 11437260579116744491030) (lf 9150593986187843240088) (lf 8658034785)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 139100905971869) (lf 106390194929471084095471648) (lf 3211591)) (node (lf 1482921) (lf 1679437) (lf 130307900334251) (lf 3309941))) (node (node (node (lf 110511187370119) (lf 12483584058) (lf 110511187370119) (lf 110511187370119)) (lf 1450129) (lf 16443416787) (lf 2040051)) (node (node (lf 10403111059) (lf 827470) (lf 10403111059) (lf 10403111059)) (lf 11511308765289750364200) (lf 990912328639266970) (lf 3457297)) (node (lf 12550627475) (lf 1745097) (lf 1876069) (lf 3408215)) (node (lf 8486322021408760414342) (lf 44535523139655) (lf 68726792233005) (lf 3506557))) (node (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (lf 102816619602099) (lf 14564384979) (lf 13872528070710125068344)) (node (node (lf 99516339658901) (lf 136353804124246) (lf 99516339658901) (lf 99516339658901)) (lf 11584834534455803985946) (lf 68725718491165) (lf 3227941)) (node (lf 121506572230797) (lf 117661167575174) (lf 1612345298024710182) (lf 3490145)) (node (lf 12416524425) (lf 53331750412305) (lf 62129722695729) (lf 117657408552976))) (node (node (node (lf 43431850270727) (lf 128655075131446) (lf 43431850270727) (lf 43431850270727)) (lf 12685058227) (lf 66526963769369) (lf 139104664395965)) (node (node (lf 14429642887) (lf 133055940280416) (lf 14429642887) (lf 14429642887)) (lf 68723570860061) (lf 8265136760400524181660) (lf 3359035)) (node (lf 53328528777241) (lf 14564270217) (lf 132506789404873) (lf 3309933)) (node (lf 1417261) (lf 1080987069898653840) (lf 64329148424243) (lf 10201186328))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ee1ee8509078d 0x1daa49ec3770691 0x15a4480476b8f8a 0x11fc407493f91f2) (w 0x1e9a4a0c93111fa 0x1ea43c349438f52 0x251e2f389458f4e 0x1d6a4a4c48f0691)) (q (w 0x25363d3894b8f52 0x254632f894f8a42 0x1a524a9c5690cb5 0x1e8a4aac6bb0f86) (w 0x1f143ab49578f8a 0x256e3e287c292b3 0x14844aec6950eae 0x25863e286fe92bf))) (q (q (w 0x258e48f83eb0fcd 0x65438c87550dc5 0x1ad43b849658676 0x1e8a4b3c55f0ee3) (w 0x25a634a895b92b6 0x1e8c32e496b92a6 0x255e4ab86f492db 0x1e0a4b7c3af1279)) (q (w 0x25ce3e189718f8a 0x1df24bac6b70f59 0xcec2e187150f42 0x1b063b086c08b87) (w 0x20c238ac1f70455 0x1a523bec8ed0996 0x1ae43e749778f9a 0x2fc0bb49798d2a)))) (q (q (q (w 0x5e24bec17912f7 0x60c290497f81e6 0x141c467498187d6 0x142c47149838a0a) (w 0x424c1c98311a2 0x1bc24c2c19104ce 0xa1c31e46f18f62 0x26260138044930f)) (q (w 0x15a433089450bc5 0x9a24c5c6970b62 0x844342498d84fa 0x17142f8498f841a) (w 0x264e2be85f29323 0x25ba4cac31d02d5 0x12ec294852b0876 0xb240d44997897a))) (q (q (w 0x266e24c811c9333 0xcba4cec4970a59 0x1e0438b499f8482 0x1ee43ac49a18d8e) (w 0x3dc0bc49a38f6e 0x269e07b8174934b 0x5d407a80f710e5 0x26ae42380109353)) (q (w 0x26b624680f7022d 0x20ec4d7c08b0021 0x26be43589ae9363 0x1d7a4d9c6bb0f69) (w 0x1e2c39849b58ec2 0x26e6125832e936f 0x1cca4ddc3f30a59 0x1acc37c47338ec2))))) (q (q (q (q (w 0x1d2e3e2874a8df3 0xc740b649bd8eae 0x1adc38349bf89ee 0x27063dc87008d6f) (w 0x4235bc6b70ea1 0x1d2c3da484b9096 0x271643580109387 0x424e3c84f0021)) (q (w 0x4b409789c9907e 0xcec4d080d29397 0xcbc10983209343 0x1f2434a49cd8656) (w 0x25e64bc86fa8f93 0x273e27984ef0691 0x1a244e8c2170659 0xb344cc49d38636))) (q (q (w 0x121e24389489333 0x233a4a4c1bb0449 0x265a4eac50d0a1e 0x141c45c49d789ca) (w 0x143c46849d9917a 0x27764ec89db8a12 0x424efc17501ee 0x27861a4885390a6)) (q (w 0x5044f1c1450021 0x14342878847119e 0x23dc28288e693cb 0x27a63e286f493cf) (w 0x1a0a4bac9750cbd 0x25bc4f5c54d0a9e 0x27b6272852b096e 0x1cf24f7c7a90e81)))) (q (q (q (w 0x27ce3d189f18f8a 0x4524fac83b0021 0x1d124fbc2c501ea 0x27bc397497592ea) (w 0x27ee119832c93f3 0x13ac1a449fd8636 0x21cc238888493ff 0x27c43ab4a0190ee)) (q (w 0x28163dc87b69407 0x211c18382390351 0x281e109888d11aa 0xc3448d886b1331) (w 0x8cc0d44a098612 0x283648d886b1417 0x21ec41d83091331 0x8cc4cc483b90da))) (q (q (w 0x2832507c83f112a 0x211c0d44a0d8472 0x1c4419d4a1191aa 0x63c0c882ee9427) (w 0x15342a78684942b 0x266650a8999142f 0x21ae48d886b0351 0x266616482cd1332)) (q (w 0x6a450ac31b0659 0x20fc44a8a0f1142 0x1b9241fc2c9059a 0x5da357c1950d5e) (w 0x3c40ba46e58116 0x282a50dc13f1433 0xc341784a0b8472 0x287e186832a943b)))))) (q (q (q (q (q (w 0x212a510c14702f5 0x288e0a38143027e 0x5ea512c1f70449 0x28a60a18a278116) (w 0xca2515c1f70b55 0x270437b4a2d8482 0x28c614f82dd145f 0x1caa519c9a30a45)) (q (w 0x5040ba4a359366 0x28e60a08010946f 0x1d5c51dc7c50e55 0x1d3251fc3cd147b) (w 0x290e39f8a418f72 0xb444cd4a458956 0x1a6c34b89009337 0x1a743508900948f))) (q (q (w 0x6a45058a149493 0x282e42788f71206 0x116c2ae87710e85 0x292e123832c942b) (w 0x1a644074a4d8636 0x58c0714a4f902a 0x2ec0b1c2890892 0x47408d852914a3)) (q (w 0x2f40ac80e294a7 0x5d4222828914ab 0xcac07a89f714a6 0x103c4744a53858a) (w 0x29662b4855c94af 0x2f4224815b01c5 0x296e421801082b7 0x163252ec53111f5)))) (q (q (q (w 0x297e2fa85f306f2 0x24c23e6c7610f99 0x292652488fd0d3e 0x2986183825f05dd) (w 0x298e1bb837d0bed 0x238a35ac6b50f11 0x1e26413890309aa 0x2996106821b0b55)) (q (w 0x299e2a683b70bb1 0x199416981d90659 0x1f143bb4665850e 0x25164a2866094d3) (w 0x68c1694a6b8bc2 0x1ea43ca4a6d833a 0x175a538c70314df 0x17cc11283b70422))) (q (q (w 0x24fc0d588fd0bee 0x1bdc32e82990ace 0x1e4c35d86b10f46 0x1a4c34786030f22) (w 0x23ec47c853111ee 0x29ce48089030c36 0x197449f824111f9 0x29cc3c886bb0f46)) (q (w 0x23e4298868f0c06 0x2404481861b11f6 0x1dde4b8877694e7 0x175a53ac7c50f21) (w 0x7842fb85f3076e 0xec41cd4a778342 0x22ec53cc4bb0982 0x142428288ba94f7))))) (q (q (q (q (w 0x29fe0468a5a94fb 0x5d2540c50913b1 0x1ee437b4a8381f6 0x1e42543c793150b) (w 0x180c4d9c67b1366 0x2a26347825905fe 0x5d2291c94d0a45 0xa0c1904a8b825a)) (q (w 0x2a3e3d18660951b 0x1dde2f287770b31 0x1e9c33d86b30f75 0x3fc07d80108f4f) (w 0x2a4e2fa892e9523 0x248254ac54d0bad 0x237254bc64d0c92 0x2a5e54b88d70c8e))) (q (q (w 0x1a3c2d8856914d5 0x2fc07f89e294d7 0xbc24f1c17902ee 0x1e9254cc27d0506) (w 0x197433b8a9b940a 0x5dc07f8a22953b 0x3ec51b4a9f82f2 0x2a8e07281789543)) (q (w 0x238a552c1d91421 0x1a8a553c8bd0a1a 0xc36d8aa98f62 0x187432f4aab832a) (w 0x2abe23f865e955b 0x29e2558c7b90f25 0x271c0a08ab38846 0x276c045808d11c6)))) (q (q (q (w 0x29ea55ac8bd0a1a 0x23452d81410846 0x14244ec808b1176 0xa6a4eccab50a0a) (w 0x29ee3498603150e 0x1bdc32f84510535 0x1e4c35d86b10f46 0x1146349868f0f22)) (q (w 0x113414d89570cbd 0x1a3c228860508aa 0xadc402444d8d26 0x115604e811488a3) (w 0x10a3c8c44501c5 0x277c3ff479386fe 0x2a1e014817493bf 0x2ad6491864d11bd))) (q (q (w 0x2ad4320864311ad 0x2ade30d88cc956b 0x190c46e4ab99196 0x237a55ec63f1577) (w 0x2afe55e89350c92 0x2b06439864b11b9 0x2b0432886491105 0x1a9435180029583)) (q (w 0x1a9609981768d47 0xcaa561ca050f09 0x186c3024ac585ee 0x2b260a089c6958f) (w 0x2b2e14e89570cc1 0x5e2566c20b03f9 0x276c45e4acf805e 0x8ac566822895a3))))))) (q (q (q (q (q (q (w 0x440bc802f15a7 0x211c0a281470282 0x260c4ec8ad10a0e 0x8aa423c9d902ee) (w 0x2b4c4c1c18d031e 0x92c190832895a7 0x278a56ac19d033e 0x14244644ad78012)) (q (w 0x14244384ad991fe 0x14244654adb90ee 0x14244814add9202 0x51c25d4adf919a) (w 0x2b8e42789e295c3 0x13040d580650455 0x3ec231829d14b6 0x5ec37a80e501fe))) (q (q (w 0x222c3d181470d76 0xadc23f8a890cbe 0x20843ff853109b6 0x1a3c28488c51186) (w 0x1bd630d864d0d26 0x271c572c0650981 0x5ec07f80fb08c6 0x964448814705ea)) (q (w 0x201415b8a73049e 0x2b7c35289a50dea 0x276456c8adb15ba 0x192432686430ca2) (w 0x29f455346f5908e 0x197a37ac6f5108f 0x1146233848708a2 0x121e349825905c5)))) (q (q (q (w 0x19ea35cc6b90e11 0xbfc56e87098c36 0x2b7c410864309b6 0x142434781331172) (w 0x19ea539c8470a0e 0x29f634784db05fe 0x29ca553c0ff02f1 0x5dc37f86bb0f6a)) (q (w 0x232c15b89de94e7 0x5d24efc6430a12 0x277c14d8ad981ca 0x1ac437b82590d26) (w 0x23400847018e02 0x1c0456ec14113bf 0x29cc45d805d031e 0x2aba380c5050a12))) (q (q (w 0x269c3ff8a73856e 0x1c063808a80955f 0x5d401480fb14b5 0x42540c50900ba) (w 0x3fc07d846315ca 0x63c540ca8102f6 0x121c08f88b9108e 0x79428385090e02)) (q (w 0x2b9606181748e03 0x2b9e28385091171 0x222a540c18f1502 0x1c042848a81028e) (w 0x11fc2918a729503 0x2a040fb888e8a47 0x1c0628286f50e02 0x1c0445c865110e1))))) (q (q (q (q (w 0x2322380c5070a12 0x2a062848ae70c92 0x152429d47018e02 0x1e945574ae98326) (w 0x130c33b87b70d62 0x16bc34784230976 0x186c3288adb0b4e 0x2b7c28486431196)) (q (w 0x17ec573864d15d2 0x277c54086f50e02 0x16b42848843072e 0x17ec573864d15d2) (w 0x5ec54086f50e02 0xe5c28488431522 0x17ec3268ae90b5a 0x2b9c37a87011502))) (q (q (w 0x1c064b087b48d63 0x96417f8a7d05ba 0x51c099888b1042 0x232c30d86b1023e) (w 0x19443218adb15be 0x2a04284869315ce 0x258626d86768d63 0x16b2358c6b1108d)) (q (w 0x278a4efc06100c6 0x24042288465005a 0xe5445e89db0c86 0x18142618403096e) (w 0x1e8c3da87950cf6 0x1bfc38186bb0d66 0x1a4c347825905ba 0x240c47b884f0dea)))) (q (q (q (w 0xb7a228c8470d62 0x16bc33c46b383ca 0x23fc3248ad08d77 0x2b42228c6b108a2) (w 0x2b4237fc6b10ca2 0x5040a289c701fe 0x23fa3cac6b1108e 0x190c32489010c36)) (q (w 0x21dc3ca845115a2 0x209c4e382ff0dfe 0x50409981451122 0x211c3588903028e) (w 0x2344e34451823e 0x17d41bc83fa8dff 0x2a440ba47958be6 0x114453ec84f13b7))) (q (q (w 0x17c2d64a818d62 0x2ba45408aaf80ba 0x2a0637a864d0c92 0x113612c861b0899) (w 0x2a063588a8115a1 0x1ac40bd846315a1 0x211c22884c11502 0xe5c5488ad095b7)) (q (w 0x1144540817b15b6 0x1bd4358884f108e 0x1ac62b4866088a3 0xe5c284884313b5) (w 0x17142d346f593ba 0x1cae4b8872a93b7 0x1bd44ee839714f9 0x50437f46f5908e)))))) (q (q (q (q (q (w 0x1a0a37fc6f500c6 0x1bfc4f149718c32 0x89a37fc9dd109e 0x1bfc423484f83ee) (w 0x5e456e88468dff 0x1bfc28488431522 0x1bd64ee86f500c6 0x1bfe30c82f70d0d)) (q (w 0x1a0a421c9450bcd 0xe0433549458b8a 0x1914321887294fb 0x2a4456e81749503) (w 0x16b40c789e300ba 0x278e324864d15d2 0x14ea548c2590c0d 0x14ea568c6410c7e))) (q (q (w 0x27fa56dc64b0c9e 0x278c4ee49ff89d2 0x18e237ac8470dea 0x52425d49e38886) (w 0x1dee3c5877a95bb 0x2b7e1068213044d 0x6fa573c1d1044d 0x89c11581d1005e)) (q (w 0x2bae030822a83a3 0xa2c31c4aed95a6 0x2bbe1d986890d06 0xe6c46084b30686) (w 0x190c37a8451108e 0x2bba578c0630c92 0x279c1ce83430762 0x192432186f508a2)))) (q (q (q (w 0x11464c18010873b 0x2bc24f3c25905b9 0x18c1ce8ae30a12 0x4403281d0873b) (w 0x3fc07d864d0ca2 0x1de21cec39d02f6 0x260c1ce47798f72 0x5ec23184c0873b)) (q (w 0x271c2848a5a95c7 0x2b8c0a2814115ae 0x12da1cec39d108e 0xca2423c4e9083e) (w 0x9240514ad78586 0x2bbe2f685d495c7 0x1a221cec39d13b9 0x1ec439b49dd888e))) (q (q (w 0x2762578c7110e6f 0x1c921cec39d0dea 0x28e447846f58f62 0x22ec0a08a7e8e4b) (w 0x27660bc817500b6 0x1a1a51cc37f0159 0x1a3c3584a7f861a 0x2bce0d5829c8d63)) (q (w 0x1a3257ac5b10cf9 0x16c42f24af7850e 0x1dbe3d4876e95f3 0x14a23d4c4e30691) (w 0x11041a44afb890a 0x2bfe030822695fb 0x17c42fa81dd0b19 0x121424483489603))))) (q (q (q (q (w 0x2c1624a83489607 0x11923a6ca850e99 0x13843d44a859606 0x2c2623b865e960f) (w 0x8aa585c14502ed 0x1dec2cc4b0d83f2 0x299c10d89d0961f 0x1fde3fb801093a3)) (q (w 0x299e460850d11cd 0xcbc588c2830659 0x2c563da867c9627 0x1c4258bc7830bc9) (w 0x2aa619d80031552 0x3440668039006a 0x2c660be810d021e 0x2634134827f0655))) (q (q (w 0x19fc145863c9637 0x232c28688f08c7b 0xc341858500963b 0x65e0cb8010963f) (w 0x2c86425850d14b5 0xcb419581d905a5 0x2c961f983489647 0x21c2593c08102ed)) (q (w 0x200a594c8750a1a 0x14a2595c7ff0a1a 0x1284596c52d076a 0x22e2597c33d0686) (w 0x2cc64ea88bb0a16 0x2cce46a850f1181 0x2cd652d850f1355 0xcaa59bc08b14b5)))) (q (q (q (w 0x14a259cc32f0426 0x139459dc52b06ee 0x2cfe2218682967b 0x2d06462850f11b1) (w 0x2d0e46d850f118d 0x208a5a2c3790a59 0x14e25a3c8cf024e 0x1041a445398a92)) (q (w 0xdcc1af40418342 0x2d261f5852086e7 0x1a1a5a5c7610f19 0x8fc1134b4d89ca) (w 0x2d461f7852a969f 0x256e34a895b0cbd 0x257428e4b538c36 0x2d5e52087c696ab))) (q (q (w 0x43a5acc6950952 0x14ea5adc0370576 0xa6a29dc6490c9a 0x103c12c84ab0e9a) (w 0xe34554474d8646 0x18c1cd4b5d870e 0x175a5afc4bb096e 0x51c17845d78776)) (q (w 0x2d8e12585f296c3 0xf741e58a3d0a35 0x2d9e2d8859496cb 0x2da622d8a030a41) (w 0x2dae20884051551 0x2db624b84930691 0x2c125b7c5670bed 0xfb45924b058922)))))))) (q (q (q (q (q (q (q (w 0x440f881a8964b 0x16a25b8c1bd036e 0xddc4b78349076e 0x11fc4a7866096e7) (w 0x1125bac569129f 0x2dde05680a90046 0x1472573cae70455 0x1e5a5bcc4ab137a)) (q (w 0x2dee3a886010ec2 0xe44356870d0e4d 0x172c2d243918006 0x2d2e5a5875e8e4f) (w 0x1a524bcc9790535 0x1cc43c587cb8f96 0x252c28e4731879e 0xf742f047418e82))) (q (q (w 0x2df61ec85209297 0x1d125bfc31d0655 0x1a523e6c6950f9a 0x13245aa4b818f8e) (w 0x2e16185832a9707 0x1a543db87b90f8d 0xcea3e3c6770f6f 0xa5c22d471b8e36)) (q (w 0x1f143b9873d0abe 0xa5e3af87570ec2 0x146a39ec1110145 0x1d123e1c7c312b2) (w 0x1ae43e747458ec2 0x256634a82e30f8b 0x5da5c3c0c102e9 0x1c3c37d4b8980be)))) (q (q (q (w 0x3a415b89788df7 0x2e364e785289717 0x5d25c7c2ff05b9 0xab41974b9181e6) (w 0x2e560f0832e9727 0x19f25cbc24b0bee 0x1d7e3af87610f7e 0x147a3dfc4670a51)) (q (w 0xedc29349bd937a 0x25cc34a4b998776 0x1d943d8871092e7 0x15a42ac47118676) (w 0x1d6c4f784589737 0x2e7e3168682973b 0x2e861ca84e3096d 0x146a5d1c3d10a55))) (q (q (w 0xcea5d2c45b1406 0x8142e147198e32 0x1f0e3e186948b87 0x2e9e1e58a3d0a3d) (w 0x1482578caf10675 0x1d843a84a3f947e 0x2ea60a584c08ea3 0x1a0a3e2c7c50d29)) (q (w 0x1941cc4bab89d2 0xb725d6c5a70b4a 0x13bc34147c58f8a 0x147a5d8c62f175f) (w 0x2d5c255495d92ba 0x11042964b578d2a 0xc2c1784bb38a56 0x2e525dbc131176b))))) (q (q (q (q (w 0x1a0a5dccb630496 0xd4c1e34bbb939e 0x24ee1a9893a977b 0x2efe0ba805b02f1) (w 0x14e20eac1d51311 0x64413645398326 0x18e62a7863884db 0x14f231dc54f0c75)) (q (w 0x644135453d8326 0x7f60c781fc84d7 0x9ba0dfc18d037d 0x153c31b426f8322) (w 0x9a60c882688c6f 0x17524c3c54f130d 0x152c2c445d58a9a 0x162e2a5858a8b13))) (q (q (w 0x17622c7c54b0b1d 0x152c2c645d98a9a 0x26260c8898c8b1b 0x2b424c6c54f13c5) (w 0x63c56649e38326 0x2b460c98ada959b 0x14ea31ec4470c79 0x61c0f6453b8326)) (q (w 0x254e34e895283db 0x18aa2bcc5430af1 0xcd41c9462b8a8e 0x15ee2a1857a8727) (w 0x972314c5470c51 0x62412d425d8312 0x17062a285c084b7 0x105a20dc3370835)))) (q (q (q (w 0xcdc20c4417866e 0x7ae0c381ea8833 0xd6a0d8c1850361 0xccc1ac435b8666) (w 0x14ce0c5853286b3 0x20ea29ac18b0a69 0x1a7c539483b858a 0x2b6e2a68aee94e7)) (q (w 0x2602577c08b1619 0x28244cc49818d42 0x7464c181d09333 0x2c6a392c8670e49) (w 0x1a845a449838322 0x2c363508b649413 0xe4258dc18f16e1 0xc8c5184391866a))) (q (q (w 0x148e34f85229463 0x2d725a4c50716d1 0x14145c14b5d866a 0x2da619b8b6a96cb) (w 0x2de25b5c5071749 0x1a7c5ba4b718a0a 0xa5e349829696eb 0xa355c6ab0005)) (q (w 0x1a9c00146ad8d5a 0xe35480028d4f 0x652354c6db0329 0x1b7c0ca46db8dba) (w 0x1b7e37081948dbb 0xcea0cac6e30329 0x1c5c19d46e18e26 0x1b8e391836e8677)))))) (q (q (q (q (q (w 0xeb21b7c72106dd 0x1f3c34a43ad8e52 0x1b563dc86d48d2b 0x1b4235fc78b0d7d) (w 0x1d8436b46d18ec2 0x1b8e3b086e28daf 0x1b4a361c70f0d85 0x1c3c36c46d38e1e)) (q (w 0x1c3e3d887648db3 0x1b9a389c7b10e39 0x1ec437546e78f62 0x1c5e3d987388dd7) (w 0x1b6a353c7b30d4d 0x1ecc37046db8f66 0x1b763d086dc8dc3 0x1b7a001c7810005))) (q (q (w 0x1e0419d46df8f02 0x1aae3aa86aa8677 0x1c2a38cc7550e31 0x1c34356470b8e1a) (w 0x6360c680108d5b 0x420cdc19b0021 0x63c00841938326 0x6460c88010831f)) (q (w 0x420ccc1990021 0x218c008470d90ae 0x1c8642f80108e3b 0x42391c8190021) (w 0x216c008472990ce 0x463ea80108e73 0x6a2004c0090351 0x3c0d4400d801a)))) (q (q (q (w 0x6a619c8532801f 0x6a2299c3390a69 0x150429941a98a82 0x14d62a4853c8a67) (w 0x2b6a29ec54f0c79 0x1424586463d876e 0x1d8634d8b648eab 0x1c623a6c50b0e99)) (q (w 0x14ca3b2c47508d6 0xe2c5de47818ece 0x1e86520872c8f17 0x6743d8c58d0bed) (w 0x1ece5808a95042e 0x6423dcc127171d 0x2e023e7c00d0012 0xe2c5ac47d59482))) (q (q (w 0x215e1dd85f49033 0x2c0242dc36912c9 0x15c44b2485f8b9e 0xa408148638ade) (w 0x2b6e4b985e490cf 0x1162379c6ab0de5 0x5da586c65f13e6 0x85c54a4b59823e)) (q (w 0x17525b2c5f10bee 0x2e0e3438b798436 0xd345544b8f975e 0x15c0b34ba586aa) (w 0xcb25d7c12f02ee 0x25cc2f04bbd8632 0x2f06061842692e7 0x5ac05d828901c1))))) (q (q (q (q (w 0x2d425e1c17502ce 0x2b0c33c4bc589ea 0x5325e4c5e5178f 0x1ec0bc4bcb800e) (w 0x2f3e2d88ada979b 0x2f4608f84030975 0xcb25e9c3af096d 0x19ea5eac22d05ee)) (q (w 0x16bc5d64bd7940a 0x1fc1ab83cc97b3 0x2f7620a8b5c97b7 0x1db25efc7a10951) (w 0x270c255476d940a 0x12ac52184589387 0x2f8e072845c97c3 0x9aa586c0e91619))) (q (q (w 0x2f9617982ef027e 0x1dca5f3c7510f19 0xd4c2ac84a90ea2 0x16bc2fa47738716) (w 0x49c4e1867a97d3 0x17fc2554beb85fe 0xcaa5f6c67b0f72 0x8442ec4bef9332)) (q (w 0x11625f9c5ad17e3 0x16bc2f04bf581d2 0x2fe6015818c97ef 0x197a586c2b71619) (w 0xd345ae47a78f4e 0x1c643ba4bfb86aa 0x2ffe2e28bac97fb 0x81c2e087190efd)))) (q (q (q (w 0x1dfe04281788b83 0x25925f5c4d517d5 0x179a600c5bb0b72 0xab432c832f045a) (w 0x196c3c187a30cc2 0x47c56c4c038f46 0x301e5028678980b 0x91c604c3090659)) (q (w 0x30362d885e09817 0x18cc5c1cb830d05 0x303e2e485f28c67 0x2fb626a812717d9) (w 0x18e2608c28b0d11 0x93c1784c138516 0x2dec2544c15823e 0x305e162832a96f7))) (q (q (w 0x304e3418c130d11 0x106260cc3b10b49 0xf743e1441995e2 0x15e60e685788f87) (w 0x13e627c84fb0691 0x304c27dc441167d 0x2cfe156832a95e3 0x15d42f381c90cb9)) (q (w 0x30762d886769837 0x2c0260fc31d0659 0x9341964c218c9a 0x17d41bc85f29847) (w 0x116c00b83ce984b 0x14dc2d24c2786aa 0x198413d862a9853 0xab4562427b8cb6))))))) (q (q (q (q (q (q (w 0xe9c1d183c69857 0x13c00b86ac985b 0x106a00bc3cd078e 0x30be22b845b016a) (w 0x12f2618c3b30735 0x4cc25d4c33872e 0x196c2bc865e986b 0x30de1568b7e8af3)) (q (w 0x180c30080b9082d 0x171c1ca85a49873 0x30f6126832e9877 0xf341e3804f0725) (w 0x179c1d585c2809f 0x170e2b483938bc2 0x30fe1d583a30b29 0x268e33d89a30a39))) (q (q (w 0xbca60ec61b1839 0x2e7428e4c41861a 0x310e13f826a973b 0x2642622c2f505e6) (w 0x10a24c8c37706fa 0x2e84623c4bd018e 0x31261a184e3072a 0x14aa625c4670a59)) (q (w 0xd4c22b4c4d964a 0x46c528811c989f 0x16e42f04a518656 0x3132629c3d518a3) (w 0x2ba45d64afb95f6 0xcf42bf8b6498ab 0x31664c889ba98af 0x12f25fbcbf71759)))) (q (q (q (w 0x2c0638c5b8736 0x2f8a62ecb5f0852 0x2f8e25d81750806 0x16942d683bb17e1) (w 0x1b7437681ec97e3 0x13c37a8a128dbb 0x317e1688a508ddb 0x147a5fecbfd0af5)) (q (w 0x1d7e26d82ff0ebe 0x146a630c07b02ed 0xcba631c4d708d2 0xed449e4c6585a2) (w 0x171c2f8493d8882 0x311e62384b698cf 0x1c9a09bc1370975 0x3141354c69872a))) (q (q (w 0x1bac0f54c6b85e6 0x139429441eb8d52 0x1f24537860098db 0x311c4b7852a98df) (w 0x18ee145863a98e3 0x313a5eec40b17b9 0x2c946334c4f881e 0x31ce08f817498cf)) (q (w 0x1a123e6c7cd189d 0xecc25b4c758b5e 0x130c33e4c778776 0x30361ee8c0c98f3) (w 0x14ca198c22d0661 0x174434247118e22 0x31f6184832898f7 0x2fb263fc3710a59))))) (q (q (q (q (w 0x3ec5454bed85fe 0x32062e686849517 0xd225fac47317e9 0x60428f46338c66) (w 0x18643354c8387d6 0x321e5a585e4990b 0x116422b801f06b5 0xd242e58c129913)) (q (w 0x25364a6851c9917 0x13fa646c6e10e3d 0xc345f74c8f867e 0x15c40d6855a97df) (w 0x32462ff829a8ae3 0xcaa649c2c70655 0xec457e4c9585a2 0x264427d834895fb))) (q (q (w 0xd0c24d49918b8a 0xc54195449b867a 0x326613f8268992f 0x91c2fa821b0659) (w 0x32762c08b629937 0x198264fc26705e9 0x1c643cf496992d2 0x328e23885209943)) (q (w 0x5d2652c09d0085 0x7a42cd4ca781f2 0x4de21281369953 0x1e5a655c7a30cb5) (w 0x173c6094cad8e8a 0xedc5bc4caf8686 0x17525bcc6870d06 0x2d2c2f34cb18686)))) (q (q (q (w 0x32ce20784589697 0x115a0b9c12d02e5 0x103c5864cb5881e 0x1adc16f4cb78c36) (w 0x32ee271852a9973 0x311a65ec5010a55 0x32fe582848b09c6 0x322a660c9cf0a55)) (q (w 0x12546604c8b939e 0x330e272852a9983 0x1a12662c6350d0d 0x33042964cc78c6a) (w 0x332631886869983 0xb7a665c6310d09 0x3a43a64ccd8d72 0x3346143832a999f))) (q (q (w 0x1a12669c2170d09 0x321c5044cd5850e 0xe1449d4c8787d6 0x136c0c089a299af) (w 0x2f263488bc89347 0x96a66cc5330ab1 0x1804301840d0522 0x1aa43b486f10352)) (q (w 0x1e9a12dcc010d5e 0x163a206c6910c36 0x3002378c37d03ba 0x96a3d3c6270c4a) (w 0xc0417f85750ae6 0x197c32d89530606 0x186c33d8c1d0cee 0x28143ab8a750d22)))))) (q (q (q (q (q (w 0x96e3ad89430eb2 0x1a442ba82bb0cc1 0x336e09384aa8603 0x132c44383131035) (w 0x4b44fa4cdd8992 0x252670c05b19bf 0x3dc3fc406980d2 0x33960c0881a99c7)) (q (w 0x63a673c1f705e9 0x11fc6714ce980c2 0x338e28888851402 0x19f2675c23f0451) (w 0x15d46004ced85fe 0x4bc66f4cef8ae6 0x137c2dc867c99bf 0x33ce0fd82f499e3))) (q (q (w 0x33d627a84f10691 0xbcc67bc27f05e9 0x3c00689f499f3 0x186c3004cfb90f6) (w 0x33fe1ef87d699fb 0x892680c13d05e5 0x132c5b84d038482 0x341e0048cfa9a0b)) (q (w 0x8a2684c0870451 0x2c441694d0b8112 0x343612182269623 0x89a687c1f705e5) (w 0x10ec2134d11846e 0x2b9c0df822a9a27 0x1a1a68bc1f91a2b 0x103c5224d1984fe)))) (q (q (q (w 0x50425d4a45996a 0x1ea622087a89a37 0x347625e80c7096d 0x8a268fc1fd0449) (w 0x4c40bb4d218486 0x5dc04487d69a47 0x2f0621d8bc09a4b 0x349e29c86170ca5)) (q (w 0x5d2547c9f1151d 0x290c22b4d29827e 0x98c1774d2b895e 0x50c09f89f49a5b) (w 0x169c1d983989a5f 0xcfc2514d318b5a 0x328413d449f893e 0x128e43d8d0684f7))) (q (q (w 0x924650c2cd065d 0xc6418a8cfa9a0f 0x34d6164832a9a67 0x9145de4d37862a) (w 0x34e613382f0977b 0x11fc2398a811109 0xc6418a84a29a77 0x34fe0eb81be9a7b)) (q (w 0x2fca6a0c94312a5 0x19da29bcc290a6e 0x6dc1124bf38cae 0xbcc06282ee9853) (w 0x35161dd8b009a87 0x33fe438808919fd 0x59c0b4821900ed 0x22041f087d69a8f))))) (q (q (q (q (w 0x352e37581ec9a93 0x353616482cd0945 0x2bd26a7c1ab0455 0x642519c3eb1466) (w 0x297a6a8c0c10052 0x29ea6a9c19d046e 0x121a53dc61b056e 0x3fc4e3448783ca)) (q (w 0x355e06081909aab 0x31126acc5b70cf1 0x2a341964d5b83ea 0x35764e885c90bda) (w 0x1fda564c1451591 0x18126afc80101f6 0x16bc2d54d6184b2 0xd626b2c3851ac7))) (q (q (w 0x18121acc333191a 0x96414c4c8d9562 0x18ee33f863a9acf 0xfac33fc3e11179) (w 0x35ae1f5892e9ad3 0x26aa6b6c5f51135 0x40a6b7c0fd01f2 0x19e26b8c0050016)) (q (w 0x10f42144d739536 0x35de07989c69aeb 0xb6a5b7c3d116dd 0x35e6191825105f2) (w 0x23ca6bdc64711dd 0x9b26bec8ef0c36 0x1b4555426d84fe 0x14c4301406780ce)))) (q (q (q (w 0x84427985d49aff 0x3606342868705de 0x17540d1898f18d5 0x16b2635c6851b02) (w 0xf321d9c5a70766 0xf842f34d8386a6 0xe5427184bc9b0b 0x362609881749b0f)) (q (w 0x169a6c5c4db0a39 0xf741e54d8d8b92 0x247c1a983ce9b1f 0x1a844a54d91918e) (w 0x132c4de84ac9297 0x1fb24dec6930d22 0x2438e4d93847e 0x226cac913001a))) (q (q (w 0x36526cbc2390466 0x22526ccc2390466 0x31ca6cdc00f1436 0x135429484ad0226) (w 0xd141a3882b163e 0x367618584a50d26 0x34004818f0449 0x367e0068009031a)) (q (w 0xb2419689991b3a 0x244e44d9d859a 0x185a6d0c895001a 0x44c489817505ce) (w 0x14a4384848d1a26 0x245c4158b1f09aa 0x15242a78345068e 0x36743a587b51b3e))))))))) (q (q (q (q (q (q (q (q (w 0xbdc1688691094a 0x366c6d0830b1332 0xb3416284a30646 0x214a173c32d0592) (w 0x5d40bb80f30116 0xbd24ccc8e7028e 0x63c4258d13828e 0x266400687cf0012)) (q (w 0xc8c6cd8da105ce 0xb3416482c50946 0x367619189c885cf 0x3cc6d1c08b1362) (w 0x5e26d2c17502ee 0x36a60798da7811a 0x21d26cecd9d13e9 0x36726d5c88f0646))) (q (q (w 0x36b66d28da9028a 0x36b46d7c1411431 0x22026d9c2c51b63 0x36d61e883e10bea) (w 0x1a4c25687a10795 0x36e6532887e9b6f 0x36d46db83850716 0x834113807b0436)) (q (w 0x21c43eb84d5024e 0xc6441d881b110e 0x83411380890636 0x35b241dc32d058a) (w 0x22626b6c3d107c2 0x36dc1c2838b14ca 0x5d426a811f1ada 0x20fc40e888b0fb2)))) (q (q (q (w 0x20ec6ce832301e2 0x89c03d808b0112 0x86c6d98dab1b52 0xb141848319041a) (w 0x3439c4a65865a 0x64a6b6c90b1b52 0x89c2a6802b001a 0x7dc51585ad044a)) (q (w 0x26641c588c09b67 0xe146d98d6d1b3e 0x7d404582269333 0x366c4cc8da09adb) (w 0x299425182e70646 0xb9e16682c9058a 0xcb40b882e9044d 0x367a4ccc08d01e6))) (q (q (w 0x286c4cc8d6d10a6 0x29962388b709333 0x89c112805b17f1 0xb24604899896e3) (w 0x2344d84999859a 0x2dc2604ca1915be 0xcb46a68c09041a 0x20ec6d54d9b858a)) (q (w 0x35346048d9b0282 0x20ee1628999065a 0x191c50287091139 0x147c1128759037e) (w 0x222c3ec83df0302 0x1a4400382270112 0x1d665b884db0d26 0x2b7c112808b17f1))))) (q (q (q (q (w 0x20743ac8a19041a 0xcb417b8319041a 0x2fe60078da08eb3 0x224441f889f0eb2) (w 0x266441d8323112a 0xb4416482c505ce 0x8cc6a642e7859a 0xbb23acc2c50646)) (q (w 0x5dc10e808b0322 0xbba41dca1b1b52 0x20fe0a1818f0322 0x20fa4ccc38b1379) (w 0xc9450d883b1b52 0xb9e1738759141e 0x2dc23acc1f5031d 0x3c6cf483b9a86))) (q (q (w 0x20ee41d82f2907f 0x10f42154a0f83de 0x1cac1e54c098962 0xf841c58af91a9b) (w 0x2a526cdc6930d22 0x367e2f985f7076e 0x5ea6d9c08d15bd 0x36f60788dbb827e)) (q (w 0x26f61c583df1379 0x36fe045808d0335 0x63a6e0c0f502e9 0x8a40f88dc3811a) (w 0x197a6e2c237044a 0xe2c5d3494d929a 0x2e9e349869107be 0x8926e3c28305dd)))) (q (q (q (w 0x372e0ec8dc983a6 0x2996348840f14c9 0x109a6e6c31117c9 0x277431c4427887a) (w 0x8ac0f98ad293bb 0x24b42658ba69b9f 0x37464798837119a 0x169a6e9c5d11aa5)) (q (w 0xbca6eac1f30b9a 0x371a6ebc1ef15be 0x74c1114dc784fa 0x277431b4dd983b2) (w 0xf7c1f588c68c6f 0x1324265883693bb 0x50c09f89c69bb7 0x15bc3884ddd9122))) (q (q (w 0x15742af840f080a 0x1cbc520876f0956 0x36dc1e683870e5a 0x3a388c3530d26) (w 0x8a26efc13f112a 0x5fc40e4de1811a 0x1a446824de38ff6 0x20d423f87f29a0b)) (q (w 0x23c423f88029bcb 0x37a61f08b749bcf 0x19a6f5cb250bed 0xf7c51f4ded806e) (w 0x2dd251fc6930d22 0x37c60c18def87d6 0x37ce0458aeb02f5 0x128a6d1c08d1b45)))))) (q (q (q (q (q (w 0x1f5a6d0cda10646 0x21fc4388877174e 0x2244265881c9beb 0x8cc106832c9bef) (w 0x128c19188949bf3 0x37e41124dfb801e 0x8ac32681be9bfb 0x3fc6ce80611bb2)) (q (w 0x19440bc817701f6 0x179c1c58d4c9bff 0x14ec698856910fe 0x21ec349869110fa) (w 0x22041f0864d00f6 0xcb41168241043a 0x22c32188850506 0x26c45508dab10e2))) (q (q (w 0x37fc04487d7011a 0x2a126a6c6510646 0xe141a585a50b96 0x380634983cb079a) (w 0x12042ff83930955 0x300c170865d08f6 0x1ae452089430f06 0x1cd4396872f1476)) (q (w 0x15a46f488771c02 0x21e443786930d22 0x21ec29d85910cda 0x193443e844b1582) (w 0x17142f942e18646 0x22041f082e08727 0xc8c0f281fd0726 0xc846e4832d05ee)))) (q (q (q (w 0xb4c11c81e1065a 0x31c40d817d1a9a 0x5d46d5811f19c2 0x21c407d8aa10fae) (w 0x2344d880890116 0x29b41568dff00f6 0x190c44282e70ff2 0x6fa170c3230ca2)) (q (w 0x89c112808d03a6 0x159c1c988a099c3 0x250c53986610c36 0x7f41ef85210eb6) (w 0x1a4c348808b1116 0x74c5884d4d88fe 0x226c6708d4d0452 0x193444e88971bde))) (q (q (w 0x29b415686930c92 0x190c44f865110da 0x353617382e10ff6 0x225a073c0e71631) (w 0x226c6f78dc98c9a 0xab43498d4d0482 0xb843fd8643113e 0x192444e4d4d85ce)) (q (w 0x227c156865f0c36 0x37a6348864305c2 0x90457d84ef1bd5 0x225c2b4889b1bff) (w 0x37a44508e038c9a 0xab434886610ace 0xb84321889f112a 0x38162b48dc89bd3))))) (q (q (q (q (w 0x227c44a85671c05 0x381e1c583c69c07 0xf2a704caed02ed 0x222c1f08e0b8716) (w 0x156c0d58e0900f6 0x28ec34988990a62 0x31c7004e0d8ed6 0x222c07d83e102ea)) (q (w 0x380644a807b1b46 0x3674707c06103a1 0x5e40bb80fb01fe 0x2a847068daa9c23) (w 0x2ba47088da31c02 0x226c3268897113a 0x380651d88951bfe 0xcb4120864d0b11))) (q (q (w 0x38040f082d30506 0x190c1738e030c92 0x2d122c4c65105c2 0xcb4120858f0de2) (w 0x1bc60f082d30506 0xcb41168e050bcd 0x2a0a5a2c6910506 0x8a41908da302c2)) (q (w 0xb4c11c81d3065a 0x14a429683d1168a 0x190c44f82e714da 0x368a0b0c2e10ca2) (w 0xcb411483211516 0x29b4169823903a6 0x2d1632882e70c86 0x15d42dd80351555)))) (q (q (q (w 0x179c2f28097071a 0x2a841f083cb1b56 0x1ec6d1888b015e 0x224c44486930d22) (w 0x2c6440e4e01907a 0x3fc4e48047025e 0x5e40bb80e501f6 0x584581839f1c02)) (q (w 0x224c44a8889055a 0x227c17387fb107a 0x1ebc36986c30c86 0x22843d586b51476) (w 0xa0c196822d04e2 0x37a43d18589168a 0x19441708d4d1122 0x3804120889a9c03))) (q (q (w 0x16245a28283065a 0x35344488de90f46 0xcfc1fe4de985c2 0x51409785011c03) (w 0x5dc07d80ff1392 0x2d746d54e0582f2 0x2bc55080350796 0x1ec6d180971116)) (q (w 0x1e0c3618a3b1c0a 0x90444d81610f1e 0x2d14141832d045a 0x23c41e88930d26) (w 0x190c44f848108f6 0x2cb429482e70ff6 0x37a4233852d07a2 0xb846a688910ca2))))))) (q (q (q (q (q (q (w 0x33845d681fc82c3 0x1784045822d0b5e 0x226c5748e110bce 0x37fc272864d0f06) (w 0x58470186490b12 0x14a4596852d07a2 0x22443788de908ce 0x190c53686911a9a)) (q (w 0x1944170889505ce 0x14a4233866082c3 0x380c2c484f70f46 0x190c44f82ad0d22) (w 0x60c448817d103a 0xb8417387fb02c2 0x14ac1dc816c8b13 0x4b40b24d4d89ea))) (q (q (w 0x22c6d180771bd3 0x2c0c294852d1c0a 0xa0c19682411a9a 0x20742c48b45050a) (w 0x5840c1817d1122 0x1fec44a864314da 0x23c32882e105ce 0x376403081fc82c3)) (q (w 0x2bfc4e4458982ee 0x5e40bb80fb01fe 0x5843ec823f0112 0x4fc541416185c2) (w 0x224045801085c3 0xf744cc4a83811a 0x2bfe0e982289333 0x2d1607f808d02f5)))) (q (q (q (w 0x51c5a28ab3031d 0xf2a559c1f703ea 0x249a5a2ca3b16ba 0x24ac40688fb1bde) (w 0x136c6fa4d4d923a 0x206c43a888710ee 0xf7c26d85229bb3 0x20ac4de88f68a47)) (q (w 0xb2c16780089bdf 0x37fe26488869beb 0x370e0fa82e11b85 0x370c0bc80ff031d) (w 0x370e0b081f505c2 0x1934169823919c1 0xb9c6e18dc70c86 0xbd26e1c1610ca2))) (q (q (w 0x2f7c1e74e039aae 0x1940c74bdf8d26 0x209426d88f29c0b 0x26f43f74e0d9bb6) (w 0x384e46588351256 0x1fb270acab71191 0x23ba70bc7f10c36 0x1a444a64e198c36)) (q (w 0x1741794e1b8d26 0x140270ec14302ee 0x32da70fc529165a 0x32de23b86930d22) (w 0xbc25f0c69317c1 0x334a710c1771aa2 0x1d046594e238c5a 0xf3451d836e8e83))))) (q (q (q (q (w 0x1a4c1ed80390ade 0x2ac1dc80789c4b 0x11dc2064e278146 0x1a445ce4e29856e) (w 0x38747104e2b8d26 0xf341b385e69c3b 0x1af43608a3b0f1a 0x1a4c3488039012e)) (q (w 0x1e4408a46c187c2 0xf6079803d0236 0x1e4619682e90445 0xb9c710c3070655) (w 0x8cc407890f0012 0x2da2716c2410472 0x1792717c38d070e 0x16c41f084ad17ce))) (q (q (w 0x20343ff8be78716 0x38b43e8822b03ee 0x13543c8822d047e 0x200c3f98815005e) (w 0x36a40bc811f028e 0x234349869102ee 0x38c61dd85d49c5b 0x38ce343868503ee)) (q (w 0x365c71ac2871b8e 0x1e4419582410466 0x5e4404802f061a 0x38b404681771b52) (w 0x38b60ed81148f23 0x114471bc14302ed 0x64417a4e399b7a 0xcbc71dc08b043a)))) (q (q (q (w 0x366c50f89ae9c7b 0x8743908d310e72 0x288c197822d0482 0x64c52d8e3d028e) (w 0x22c03d82e71506 0xbb250fce391436 0x8e4007830704c2 0x2e9a71cc21d0466)) (q (w 0x28d41e54e3f8302 0x203c51ac3e115ea 0x20145978a950be6 0x200c26a838b1c7e) (w 0x1a4c34880c314f2 0x203440a87ff00f6 0xb3c17a81f702ea 0xc24186800f03c2))) (q (q (w 0x22c19682f70506 0x4fc71c832f05c2 0x38fe04487d11012 0xb940078c2919c1) (w 0x38fc13e832d0612 0x1fdc09f8e39065e 0x287c3f988090116 0x4fc0bb42e58f22)) (q (w 0x287c71b87f69c7f 0xb9471f82e50f22 0x1fdc71c832c85cb 0xc2c0bb808d0116) (w 0x1e4617288090262 0xc2c1934a1f9436 0x4c40468a1f1c76 0x287e3c882e705ca)))))) (q (q (q (q (q (w 0x5940b483bd00ed 0x38dc0798450877b 0x287c0988dbd02e2 0xc9a0b8c2e50f22) (w 0xbca172c08d1c76 0x5d23c8c32d043a 0x2341728dc30206 0x414098830b02ee)) (q (w 0x7dc69842e582e2 0x40c6e18e3c943f 0x5c4082808d02ea 0x2b3c38a4e3b82ee) (w 0x39060fb85ac9c7b 0x38f2721c02f0e29 0x64c6984e3d811a 0x38f60fb8e3d1c8b))) (q (q (w 0x24a2723c08d0455 0x132c5328d4d0c8e 0x299649586930a22 0x100c6a6c6471a4d) (w 0x135465b8be11252 0x299447d8d81125a 0xab46fa892b08ee 0x21fc082832b0cca)) (q (w 0x5c40be88d91216 0x8a411f82410fd2 0x391c0f782e905d6 0x5e407280ff005e) (w 0x20bc39c88eb011a 0x50c08f82e51c7a 0x2f9a175ce3b028e 0x23f43f189030f12)))) (q (q (q (w 0x29963498691117a 0x23ca5f3c17f1379 0x38f62d785b10d0a 0x2c403383c50129) (w 0x2d6c22d84590b32 0x1b4c4f88a69021a 0x17943c787830d86 0x5f41f084771c7a)) (q (w 0x23b447888cf1176 0x212445388e50fc2 0xf843bb43c5904a 0x15923bbc6910716) (w 0x230c71ec6470a6a 0x1bc46c088cd1316 0x321c3bb88bd1196 0x5c408286930d22))) (q (q (w 0xab4120822d0b22 0x15943294e498656 0xd4c6954e4b8a6a 0x191c69389250806) (w 0x26f448186f11c96 0x20dc47088cd0716 0x39242d785b10d0a 0x16440b881050d26)) (q (w 0x380470f49bd8656 0x34ae6c08b2f0a5a 0x35326c0c47f1c25 0x1bc46958e4b1782) (w 0x90411f8171020a 0x2f9c47e4bc18656 0x26f25f3c831118e 0x16440b881831b02))))) (q (q (q (q (w 0x16bc3bb49bd847e 0x26f453288bd0d0a 0x8fc116817117ce 0x5fc4cc49bd8482) (w 0x1f4c3f187dd0fd6 0x7941e28bc1137a 0x394018802f1c8e 0x5c4349869102f2)) (q (w 0x38ec0a3811f05ca 0x23400982eb0b22 0x9c4120823f045a 0x8cc6fa8dc3055a) (w 0xc1c195828704fa 0x2c7c19540319b2e 0xf161a383450a52 0x26663f28def1181))) (q (q (w 0x41416984a10789 0x69c71d814702e2 0x32f21e2c3470682 0x18fc1fe82e918d6) (w 0x3fc01783c50456 0x239c0be899902f2 0xd141a3882b0fca 0x8e401883410a9e)) (q (w 0xb940b8823f0482 0x164471d8147023e 0xcb2018c08d05d6 0x38ec0188b7105d2) (w 0x1a1c332832a8063 0x26bc261830d05cb 0xe2c1f08d9b1b6e 0x1c84228807b14b6)))) (q (q (q (w 0x8b411f82410022 0xbac08f8171020a 0x50c0a380311096 0x372c41f42eb9c76) (w 0xba41e2c309060e 0x50c429832f065a 0xc671d803105d6 0x198c25042eb9c7e)) (q (w 0x29e2331c68309f6 0x198a4ccc00b15ca 0x1402331c5291676 0xcb24d7c33d067e) (w 0xc3462089bd843a 0x1e4609f879094cb 0x28d23c4ce0d0f11 0x23f43f189030716))) (q (q (w 0x28d603d88bd11f6 0xd4c7148d7b11d1 0x11cc1678b4911e2 0x5f400783df01d2) (w 0x23cc3f08875119e 0x1a4441288e71176 0x28cc6cf88c695cb 0x22e4007847303c2)) (q (w 0x60c3488ba71182 0xd341aa8b449467 0x147451f84050eae 0x3a423983df1c56) (w 0x236446288591212 0x60c6e88dd91466 0x144405786930d22 0x7846cf87ea9467)))))))) (q (q (q (q (q (q (q (w 0xe2c00784730eaa 0x1fa43f287dd0fbe 0x2cea3aacae51466 0xff45d949af935e) (w 0x2a542f989af0692 0x367c51a4a33965e 0x3c0f082cf1466 0x2c7c3338528946b)) (q (w 0xd141a388f705a6 0xc1c0b881050342 0x4fc0fb89990f22 0xbac10e832f0062) (w 0xb3c51988e2947f 0x28fc0078a3503c2 0x41434986910eaa 0x22403d82e102e2))) (q (q (w 0xc2c18482f714ca 0x7dc4cc8791060e 0x8741978031027e 0xb3c519475585d6) (w 0x1e2451f800f03c2 0x266419787551c1a 0x5c408281f7043a 0x4fc532808905c2)) (q (w 0x1e44183830b0612 0xbd20b8c03105d6 0xc409f8171170e 0x5c6167832e8063) (w 0x26043128cef1695 0x5f41f589a3190e 0x7dc323853885d7 0x34e40638d430c2e)))) (q (q (q (w 0x1a1471886868eab 0x220a519c2870f23 0x130c3df4a358c8e 0x8940fb8d9e947f) (w 0x2c7e1e88c4a95cb 0x2d161838e350655 0x185c32484b1084d 0x2d2e0de8228884f)) (q (w 0xd22043c0870445 0x8a2111c3ef07ea 0x13fa5d3c029005e 0x13e41da89cf13fe) (w 0x7cc6c644f9888e 0x9e41d3885a9783 0x19dc2f082030392 0x72634c85e30cf2))) (q (q (w 0xffe1ff833d0801 0x147a200c34307f5 0x1740fe485b87ba 0x6746e58be78452) (w 0x178a635c1d903a6 0x27e41e34cbd8ad2 0xc341944d2b88ae 0x171460889449af7)) (q (w 0x1a1427c86889823 0x25dc39983ca89f3 0x89a6c0c50d0716 0x29bc3034d8d80f6) (w 0x37661678d7a9ba3 0x1a0a6f7c5c50d09 0xe2c2564e018c6a 0xfde1fb83489c27))))) (q (q (q (q (w 0x25ce34c85b112e5 0x163a18fc31f0d0d 0x11dc586437d86fa 0xe401b8964961b) (w 0xcbc2be8a6c9c53 0x1a7c49c457d8be6 0x1f2a523ca471206 0x4624b3c53112ce)) (q (w 0x11dc3fd4e3185ce 0x1e842554e35913e 0x232c2078353079a 0x1c942618923126a) (w 0x23404583d1023e 0x14a4327864b00f6 0x22140bc852d02ea 0x119c23984771202))) (q (q (w 0x103c3d08cda8e4b 0x130c40187f3079a 0x504096835307a2 0x1fdc3ff852d0a52) (w 0x2344058811100a 0x192c238805b00f6 0x204c0ba81790c9e 0xc8c23387250ff2)) (q (w 0x1fe432888008e4b 0xcb43408d5c9c77 0x16b4110821d0556 0x36dc1c588d9175a) (w 0x5040968399119e 0x47c4d588b9018a 0x5d403d808d0116 0x130c1e8865102f2)))) (q (q (q (w 0x2bbc0458e089abb 0x35741548d6f1c93 0x2344596852d0a52 0x193c46f8ae908fe) (w 0x26ba6aec4670ca2 0x34f400783fd062e 0x8e412082131542 0xcac1978da30112)) (q (w 0x21dc596852d1c22 0x21cc69d864d02c2 0x17ec71d8d5d10f6 0x1fe20b0c4671582) (w 0x1ca26aec88508ee 0x3e407e82a91c92 0x357434984770e4a 0x38ee19182d502c2))) (q (q (w 0x3f41548e490fed 0x357471d872501f2 0xc8c34982d502c2 0x5342598bf082c3) (w 0x9041958d3d062e 0x8a46fa82391b2e 0x11440178dcf1c12 0x5e40bb8d71017e)) (q (w 0x18fc3208ae90c86 0x33ea392c64510f6 0x7cc33581710596 0x19ec2d38619043a) (w 0x274440d837905fe 0x139c1a48b25110e 0x36ac27084e514f2 0x5bc061845d081e)))))) (q (q (q (q (q (w 0x2cb443d869101ca 0x22c04685290986 0x27bc3968a051b46 0x21c403d83cd0e5e) (w 0x1a4c1e882d50646 0x38ee2078cda99f7 0x4b40a0881b10ea 0x1cb45208cfb02ea)) (q (w 0x368c4388353079a 0xf44261872500f6 0x220c43b852d0a52 0x2ba443e87f91a76) (w 0x1904322863f1502 0x1a4c16a846702c2 0x2241fe41618646 0x163e1bc858e8e4b))) (q (q (w 0x33ee23884771009 0x33ec40984731201 0x234423f880099f7 0x3936161832e9c93) (w 0xd0c1fe4e4f8472 0x5140c64e51867e 0x392446f4e538282 0xe2c4964e4999f6)) (q (w 0x1ffc23988b89cab 0x39663c185e09caf 0x20323b6c76d0ab5 0x23fa72dc8fb08e6) (w 0xca272ec81108e6 0x20fa72fc2330636 0x1741124e618436 0x8940dd8a5e9cc7)))) (q (q (q (w 0x39960ce820d0436 0x4746718a7d0085 0x128c144828b1c62 0x29f6173846710ee) (w 0x2f40ac833f01c5 0x46c0ba82890086 0x36a453e80f51c62 0xcbc11c8233047e)) (q (w 0xb9c19184670656 0xdec0214a7d82c2 0x294411c823f19c7 0x36a42968529065e) (w 0x119c53e8e3185ce 0x398c114416182c2 0xcf45b689ba94fb 0x7740eb82289cc7))) (q (q (w 0x16162c28d9e9ccf 0x37d4006800f0e71 0x39a616782cb1216 0x9940bd822105e9) (w 0x50c0bd4e6b81f2 0x355a6ddcdbb031a 0x39b617882f303ea 0x150c199834d17f9)) (q (w 0x39be1688b8497fb 0x39c612582470945 0x14b2739c4e7132d 0x12243d44e759606) (w 0x143c59488731cef 0x27d273cc39d10f6 0x278a73dc0f101e6 0x152456849e38a92))))) (q (q (q (q (w 0x14ee2a4853a95a3 0x18ea31ec2170c79 0x31c6044447888e 0x175e2a685d68c77) (w 0x39ea604c1011add 0x18bc5d54d6f81ea 0x2be634c8af89757 0x1c223e7c00f0f9d)) (q (w 0x1a6457a47098d2e 0x32ce2858cb29cf7 0x374a73ec0f30efd 0x37ec6d04dd3834a) (w 0x1e2e286878a9b43 0x313a631c50718c5 0x1a8442d4c4f8a1a 0x106619b841890b7))) (q (q (w 0x3032610c6431841 0x14343e64c0d8d42 0x2d160d18b448f9b 0x266201ec19f0079) (w 0x6742c249998282 0x2ff61a98bfc8b0b 0x2d4a4b5c69d12d5 0x143c6134b538d2e)) (q (w 0x1f0e35087c2984f 0x300260dc69d1835 0x1a846434c018a8a 0x33be2a18cee990f) (w 0x1e9a4d1c69b1345 0x1a6467847a78a8a 0x218e2a1886299e3 0x148a695c50f1a55)))) (q (q (q (w 0xd3c712452382fa 0x32fe2488cbe9bf7 0x300a3b9c50f0ee5 0x1a6c6314c038d3a) (w 0x314e34c8c5298c7 0x32d25fac50717e9 0x14246c74cb58a16 0x216e284885a9b1f)) (q (w 0x3072133c2670ea9 0x6946a947558d3a 0x354e0058d5a983b 0x1f0a01ec0070079) (w 0x143440c47c38a12 0x1d7e34d875e9033 0x3842522c50b1489 0x12046fd4d5b8c9a))) (q (q (w 0x170e34e85c29bf7 0x25d25fcc89517f1 0x34724baccb50c36 0x2d744438dab09ca) (w 0x1a4432f8aad0c36 0x21c443c883902c2 0xe141918da3015e 0x36ac0a084c09a3b)) (q (w 0x1a4c22c8cb30806 0x17946b18e4a9c23 0xcbc116821d043e 0x300c2b38d1d055a) (w 0xd5443e8641110a 0x1a442258353069a 0xd2c191887102c2 0x17ec3d18783070a))))))) (q (q (q (q (q (q (w 0x38962b48c029ac7 0x2a04326888510fa 0x392e191816110e6 0xd4c6b18a3510f9) (w 0x28d619188711c96 0x2da43648dfb01dd 0x129c388801d0006 0x21d41c683870716)) (q (w 0x20e4437811f0282 0x116c057832310f2 0xf3439789ef08ae 0x5d4349816106a6) (w 0x116c072863f110a 0xd4c1e6872f13de 0x584441864710fa 0xe1918ac10d26))) (q (q (w 0x1fe401982e70229 0x5846fd856f06de 0x7f4670401d8646 0x9041c98033865e) (w 0x9ec2b385691102 0x134c44389d3003a 0x36dc20284c309aa 0x2f40a0881b10ea)) (q (w 0x3940ba811f19be 0xd4c4f78d2b08b6 0xf2c43e88850e5e 0x2b0400186470c7e) (w 0x58434986911106 0x1ec3d1887910de 0x22c0468da310e2 0x7619180890fae)))) (q (q (q (w 0x116c6d580e5146d 0xf3439789ef196a 0xab44cf40ef8d26 0x28d468e888106df) (w 0x22141aa834d0f46 0x3bc1a9887d0c82 0x58403d8da3003a 0x221a253c32310e2)) (q (w 0x20fc30d8c6b0726 0x1bc453682830cbe 0xcbc19682ad05ce 0x21ec0b086910482) (w 0x1c622b7c6550646 0x198c0ca84c3075a 0x2542cf822f0bbe 0x30a40be80670aca))) (q (q (w 0x20fc40d8c6b03a6 0x21ec1968283063a 0x1af443c883910de 0x1792331c7f90ace) (w 0x198c116832518ea 0x186430d861f110e 0xb9c536865f155a 0x2bc3c18691055a)) (q (w 0x300c2ba80890fae 0x129c3d1856f1102 0x19542fd844b0ca6 0x3bc1aa834d0696) (w 0x58403d8da3003a 0x3002253c32310e2 0x206c443870909ba 0x34f41388663862e))))) (q (q (q (q (w 0x8e417b85e5001e 0xcbc195822d0466 0x1a44077834d094e 0x1e0c41c886f10f6) (w 0x368c438807b0f6a 0x15bc4408c030aea 0x58419187a3003a 0xc8c2b788811c96)) (q (w 0x3ba253c01d0f46 0x1904540887d06a6 0x58400e84a7110a 0xc8c6d1887100f6) (w 0xcac11c8d32803b 0x1fe440d82e7065e 0x1a4429081830302 0x1f5c04681610d26))) (q (q (w 0x21da077c3230112 0x1d5c19180ef003a 0x3894440401d85aa 0x367401782290482) (w 0x21f40e8888500c2 0xc8c0b086470c7e 0xb540bc8177017e 0xc5433144a7803a)) (q (w 0x9c441c886f05ee 0x1a1430d88868adf 0xcac15682870cbe 0x1a442b985750ade) (w 0x15be2d7832302c2 0x5343358c491609 0x325c0308acd0516 0x190416581d10656)))) (q (q (q (w 0x36842b3856f110a 0x8cc11c85e70bca 0x1e0c43d8691045a 0x5dc05f87b50f46) (w 0x356c253888302f2 0x129e16a8323003a 0x8a4173802f0205 0x129c440456f865e)) (q (w 0xc8c6ad856f0482 0xb540bc8177017e 0x370c2b744a7803a 0x5e40bb80bf065e) (w 0x21d418e8dfe8adf 0x206c11f86a5065a 0x198e0c1817f0fae 0x8e43eb8d3d19c9))) (q (q (w 0xb9c197832b047e 0x146c29086630ff2 0x1d5c00e84a710ee 0xc8c0b086930d22) (w 0xcec2bb86de803b 0x2c421880d30d8e 0x5840938d0502aa 0x220443c883910de)) (q (w 0x8e46d082710482 0x8fc3eb81810466 0x36aa058c32305aa 0x1ad42f380b11b62) (w 0x14843b1875d0db2 0x1d7c26d85bb0b72 0x206c44389a30302 0xcac17b8d3d062e)))))) (q (q (q (q (q (w 0x1a4c348810505ce 0x8fc3eb822d02c2 0x8e46d082411102 0x2c616a83230466) (w 0x21f42d28cd710e1 0x21fc32089e31502 0x221c17585b1110a 0xbdc69e83171036)) (q (w 0x21e441c886f0d22 0x8cc11c8da104e2 0x1fe40c18c870b5e 0x1f5c3498161045a) (w 0xb541208881047e 0x1a1444340d38646 0x15cc2ba865f0f4e 0xab414382cb110a))) (q (q (w 0x250c2f380d30656 0x1d743ad85af0d6a 0x1fe40c18981190e 0x1f5c4408da10162) (w 0x8fc12082330472 0x5843498691045a 0xc8c16a883910de 0x3682069c01d1476)) (q (w 0xcb41418aff15be 0x34e16a80d3065e 0x1a0c6d5838313fd 0x2d8c4438b5d07fe) (w 0x167c30c861b155a 0x127c2b2865f0006 0x77c6148c6b110a 0x1a440f082cf03a6)))) (q (q (q (w 0x21e441c887b02c2 0xd2c3eb80af0796 0xd541a682e7055a 0x370c439835310fa) (w 0x28ec34983cd05aa 0x3412175c323003a 0x16c46dc4383881e 0x15f444388810ebe)) (q (w 0x34f410d831b1036 0xd4c43e82eb1b42 0xa0c3fc88730306 0xcbc19682e71b86) (w 0x2243eb83cd1b46 0x1a4c03d83cb070a 0xb54438801d1476 0x34c077875b1286))) (q (q (w 0x2aaa175c32310ee 0xd40e780490412 0x9c40c18097012a 0x36843fc85e50bce) (w 0x8cc11c80b11102 0x1ad4175822d0482 0x1f5c3b1875d0d86 0x22407783cb015e)) (q (w 0x34c03d88711b46 0xb54349869110ee 0xc8c43c883910de 0x16aa024c01d1476) (w 0x1a4c1e58385043a 0x2c62d7801d1476 0xc5406d812d0779 0x384400140d38016))))) (q (q (q (q (w 0xf2c1c289f102c2 0x39400e8a3b0d26 0xc8c16a80fb10e6 0x25c6f680948007) (w 0x8fc00187d681b7 0xd46f640ef8646 0x1e3c3618097012a 0xe2c43f80b10bca)) (q (w 0x3bc0ba814110ea 0x21bc34986910796 0x7451d88791072 0x9c41208881045a) (w 0x206c0be897d015e 0x8cc11c8da101a6 0xc8c16a823f0fae 0xff2058c97d00f6))) (q (q (w 0x2cec2958a13073e 0x54401c84c301a2 0x1b0c36c809902ae 0x335419540ef82fa) (w 0x16bc2dd8887062e 0xbec077878f0bca 0x21bc34886a900ce 0x1f5c11688791072)) (q (w 0x9c41208881047e 0x47c11982391b42 0xc8c0588da302ee 0x21f2077c2d50092) (w 0xbae44282098c82 0x1ebc2f383010ada 0x8b40b086910f1e 0xbee19182411102)))) (q (q (w 0x1e34371834d1501 0x22140688d851426 0x2d6c085806f039a 0x1b0c3698099021e) (w 0x1a8c077803705f6 0x20e443781610d22 0x904440822d10f2 0x2c46d1817901ca)) (w 0x1f5c0be807d00fe 0x34619182d5047e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3691772450187443907709844106387470),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,67963555842068352477073370509482319890),(14,1855583107403997243),(24,12550848575),(25,70730646787499311175663754),(30,828755250638954631),(32,954875282531164297),(36,1008906377458343995),(39,6775141880085588885621298107613254),(51,16616688715103144019930474951534026758),(52,673463561658729272781293338635),(67,792727004046827655),(88,450663674691099456479997419545),(104,30243527088700967349380363804930621455),(105,815246101091344528),(109,203543699298603833271004403441911579062160335296380934),(115,25577393810342749760629556947743772732714110763015),(155,1094495670428213395),(173,121508115734677),(176,5973205051),(177,121508719665298),(184,16711549097),(185,86321730314382),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(212,194620672491619),(216,1324114368224616454),(223,1035927981128999046),(228,34714767393885933500583382057903757640672481845282),(232,1035927981263085710),(234,109962371203209),(245,247605539200120032794440384522),(246,1342130966025822218),(254,1053944578930204810),(260,136901412306998),(273,1026944424327389329),(301,3936251688831021646868733900778557884997058589),(302,11289920815357093109778),(307,1099011912359174291),(308,837769598330101906),(309,1089971177462849682),(310,1089975026156200082),(311,1089973376620322962),(317,4192714342501109059612010883309064809450373186),(331,874016801191291753827765051447),(368,14429937811),(370,1139531664621748376),(371,12416393279),(373,100063612026934),(381,1069635206597868747842239406105),(399,1139544860908757149),(408,12617973809),(413,14794739153262386675778),(428,247614002861602096447494873094),(429,12027736546106405347334),(439,1974329),(441,119311374540934),(446,1117024664621359272),(449,2332717292293872877564855278870554),(456,262466865186225991416331452422),(457,1139543212648366256),(462,1835103),(470,124523344331401877609070604),(473,129207784546474),(482,8412566580757882339498),(507,8892357580805304320145),(512,1008923428546740368),(518,309521584070553927758970847288),(523,12470404365078758055954),(524,282280555275775397087943393298),(525,12470512453668838203410),(531,73753441132047226266411154),(547,134706416558269),(550,309521584070567438007828676663),(552,80273879416966),(554,55617118538808251510825103),(579,94906986144187786790887450),(589,1117015867454570701),(593,819754099772031030),(636,9335115476167445512380),(637,139104060383445),(657,2535600817008393658009086796701713),(665,194621209395299),(666,16242262243),(667,76171292834334579537576138),(668,15705358563),(669,1859799),(670,136355885326525),(695,100067370451007),(696,13208413748962376736809),(700,7627077366491404415415201427030088),(701,13282196222757367775272),(706,9298280541963685331113),(708,8633913997743130747022),(709,1080992019110232232),(710,1117020816129196200),(711,1117024664621293736),(736,2271899778577775247328590166507581),(737,4103505916690493054526937070523963172245274690),(746,1080994218401956012),(747,1135037413930541228),(748,1135039063399170220),(788,13724918087124272185396),(789,13724936101522781667380),(793,626472924366164552817562976456),(795,9150688575525389566132),(796,1117027414004367540),(797,133055739748507),(798,130307833077937),(818,1103485275215413400),(831,1008868445381074961),(842,237503102304318),(849,14351864145614343323654),(850,14698127502),(851,14499438098204019736582),(852,14315123789751604543522),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,113643491664804369251631160),(857,11585325427914766245914),(858,3481969),(859,2842939),(860,3547451),(861,14020592919508079771708),(863,3481873),(864,2292107901804066561900119276527630),(865,3547409),(872,3514649),(873,3547417),(874,3416349),(875,3514653),(876,3547421),(877,14499591230488700059682),(878,262473513392650549699564290058),(879,14794739135668052885538),(880,14499591248083033849922),(882,1261707),(883,3186983),(885,3186987),(886,3724368744495445259213762556098501381221564482),(889,11326598117525976858630),(890,3187019),(892,3449143),(893,3547447),(895,139102985822269),(896,3121467),(900,14020088512500852293692),(901,3350845),(902,1035908187906162790),(903,3187043),(905,3187015),(906,129205166981262),(907,3219795),(908,14942313105852063088706),(909,15052993570294320398402),(910,1089951383434608754),(912,1080944184179867760),(913,702641815480746012),(914,1080978823225868431),(915,1139539913509281994),(916,1116972981198831736),(917,3023183),(920,38689094571379048176926734),(921,3514703),(923,3187027),(924,1053922586415644778),(926,55919313100224310939861132),(928,21269980649851854681295169527417667606),(930,3514711),(933,3383643),(934,2332704912893443004169322554933270),(936,3514715),(938,114852565094406983399596124),(940,102815814008966),(944,4612122917624927993888),(946,122408203798455938494070850),(949,3383655),(950,1715928639545819174),(951,3449191),(952,3481959),(953,2170475350252355925755882562535503),(955,2292179712603247737977171568050193),(956,3416427),(957,3481963),(958,8855419025868775497821),(959,10067517575),(960,222109000089699),(964,1135030266030686301),(965,100949254004974105169363023),(968,9335151511563211866284),(969,977373487780929670),(970,8892393616199057277072),(976,2842959),(979,2535600817311215543840439949131810),(980,8412728729038447386824),(984,74962293182692813763379368),(985,5111781311226121239412233716990152),(987,209465555796030),(988,94905288935628472513347613),(991,15101296729),(993,4169401060405654708286),(994,38689094494810157191938074),(995,38690238436163497690366014),(996,230906032537662),(997,233105055793214),(998,316947410474810426097557692478),(999,1026919683100868776),(1002,190773858123838),(1019,684627416971264024),(1036,38689574245281106435366974),(1053,103366643810474),(1055,1026919682899542184),(1057,316949224232533276310196650032),(1059,1139544311086096586),(1061,981864992377716826),(1063,129205167063182),(1065,125903880405126),(1067,1085489020191482032),(1069,12987016787981905813536),(1071,626472622171585122908373622984),(1073,2454431560583041301546289728946210),(1075,7896026202252887867535),(1077,1135006073687965820),(1181,100949475365906288218857546),(1182,125359158403281),(1183,9150621011627119288416),(1184,9150666047626010296409),(1185,3449209),(1186,1139544862318485724),(1187,13909421554458692288560),(1188,127005875372202),(1189,13577312604388730871887),(1190,2596448045819348736855267885908000),(1191,2596448042192571278004781144342553),(1192,2596448045819348736853068325781536),(1193,13872496542763753201752),(1194,227057741840446),(1195,3088695),(1196,38689094494809606832078874),(1197,38690090862203211029659704),(1198,38689205319407381120532512),(1199,38689205319405182097276960),(1200,114852675792886373586575389),(1201,8855473062466563088465),(1202,2028448957264014187371642338213922),(1203,316947410622438425180156444710),(1204,38690090808160015501213752),(1205,36574286196931022201487422),(1206,15200693644017212915768),(1207,1026940026280878283),(1208,139104060407925),(1209,37783101309060161110409278),(1210,2596457950851484363689409118781496),(1211,235304079048766),(1212,38689094494807957900247062),(1213,10134642830),(1214,1204366),(1215,10268819591),(1217,102266796662930),(1218,1094477525801844870),(1219,1135043461982617785),(1220,837771247731761298),(1221,309521583996834513706558095408),(1222,1117027414004408500),(1223,139104596893867),(1224,9335137998015148269772),(1225,1121528814205984944),(1226,1139531662541144204),(1227,1026944424864342170),(1228,15705268371),(1229,1121520012542247048),(1230,123709018415257),(1231,1974456),(1232,2028448957264014187371640995880978),(1234,14429659278),(1235,14429667481),(1236,84672663699510),(1237,963850593868234838),(1238,1013428123927216264),(1239,1135030815786868892),(1240,819735406127923254),(1241,13688060632172052840508),(1242,3514721),(1243,3481935),(1244,16174743721),(1245,132506252411081),(1246,12617867407),(1247,1139534411320164492),(1248,3416379),(1249,14056842373115293614106),(1250,1134987379708313724),(1251,1008886590141939808),(1252,837749804301860922),(1253,837755852756664378),(1254,1135009373028253852),(1255,1139536065151606984),(1256,138554573168849),(1257,16980345005),(1258,119861129502799),(1259,1139536065151590554),(1260,10067066958),(1261,1139543212648317098),(1262,131947905556497),(1263,129207784136843),(1264,7822338331537795268742),(1265,2040035),(1266,963855541401804879),(1267,94904919870141509616984090),(1268,3383607),(1269,16980418780),(1270,9335065931624279081170),(1271,3449175),(1272,3383639),(1273,3088727),(1274,819735405792378934),(1275,100615582810248),(1276,2810191),(1277,1540269),(1278,2072749),(1279,1139536064883155144),(1280,9150593984536427307062),(1281,2892119),(1282,3416445),(1283,963874235985084474),(1284,106389641527148872540094481),(1285,1008905283852796000),(1286,138550546145404),(1287,103366643810477),(1288,963869287847886934),(1289,14315123807345938333762),(1290,257522661479598424338324570134),(1291,16980418748),(1292,10336018579),(1293,12550611091),(1294,139100771729562),(1295,1058470171877269642),(1296,120409073827982),(1297,102814740168794),(1298,129205167063206),(1299,10335993995),(1300,12550586507),(1301,129758144315579),(1302,16174776504),(1303,2580791),(1304,18136064257745605194104854),(1305,76473413581726355199271084),(1307,14698070163),(1308,8006823787225169404044),(1309,3383631),(1310,2892111),(1311,15100256345),(1312,3416411),(1313,2842967),(1314,34760011924706101771681818),(1315,138555109933185),(1316,136355549806721),(1317,16174776493),(1318,16980517037),(1319,1135039057694302232),(1320,995414277253963912),(1321,123707340300424),(1322,954867036932235413),(1323,8486484121853924925523),(1324,13208413754460270542886),(1325,80273610948686),(1326,8634085096041432768608),(1327,74962293209726508034556072),(1328,102816619602090),(1329,132505715417264),(1330,139100771532943),(1331,15369715807),(1332,3383659),(1333,2535600816102068336287974356025400),(1334,1116994424628682904),(1335,3449203),(1336,3039547),(1337,13872496542762679066649),(1338,3383667),(1339,76171219020309195453202601),(1340,1053962723422060682),(1341,2535600816706199168651172369342486),(1342,11812520075),(1343,139104597278907),(1344,16710811702),(1345,9799065616),(1346,68917073721256414553882774),(1347,10335936647),(1348,2535588437305806314868764947439645),(1349,14429692051),(1350,9298010295746184970396),(1351,12655042961844489355320),(1352,13651108582383788974135),(1353,8929287095548503801968),(1354,1135037413930401964),(1355,7651246166),(1356,102816753819802),(1357,3121529),(1358,316950433453554850310979813432),(1359,118210050506842),(1360,14698602643),(1361,1163287),(1362,7896039728446677811286),(1363,14429569159),(1364,2028448957264014187361744988487686),(1367,129207784038539),(1368,3416435),(1369,120410953179307),(1370,8053899350),(1371,1134973634403524686),(1372,1135043453391888462),(1373,136905438937174),(1374,16711041110),(1375,8053997654),(1376,7651115062),(1377,3121521),(1378,1507389),(1379,13651153631026661179442),(1380,1008926723457204320),(1381,2596448042192239092483072089964566),(1382,1053944579265749130),(1383,11208343687),(1384,1859767),(1385,1053944578527314058),(1386,9298244482926741102748),(1387,103366375375017),(1388,1261591),(1389,38689795678269234120998960),(1390,990912328639144083),(1391,12684992654),(1392,120960977617083),(1393,761188061149233288),(1394,76171219011303095710089382),(1395,11409891470),(1396,16242229475),(1397,91269868142731),(1398,1053944578527420558),(1399,15771943051),(1400,9335169527061367455961),(1401,11437733460926311882774),(1402,114852675792884724251983932),(1403,9335115471767989592245),(1404,13577366650333239574576),(1405,1085492869623152855),(1406,1026942225639629000),(1408,74962293209726508034818248),(1409,1026944424662982860),(1410,1121521666642092236),(1411,1026944424931451080),(1412,113643749955257344492765209),(1413,14698004619),(1414,316949224343168704206558650393),(1415,1914089222441615402),(1416,9150418326558371807384),(1417,1482928),(1418,15200693646215699202108),(1419,15200693639618629337136),(1420,3122240455364105195389349438561857214248787978),(1421,8523422681736376803474),(1422,136354072559711),(1423,15100223569),(1424,981864992377716831),(1425,1116996073896181912),(1426,1085492869623087313),(1427,10335953035),(1428,119858982019126),(1429,119856968753176),(1430,15101264077),(1431,1117016417008984216),(1432,14631485535),(1433,15369683039),(1434,963850593868234847),(1435,80273946493006),(1436,1507501),(1437,15101296841),(1438,139103322202313),(1439,1540153),(1440,128657222615135),(1441,131955757547615),(1442,139104328573109),(1443,8043744272225300602907),(1444,316941969755201819257287737366),(1445,127005405331591),(1446,1139544861244612796),(1447,11409694862),(1448,123709823754385),(1449,37783396492988639521259576),(1450,38689205319407381657403424),(1451,38689094629935189986885658),(1452,1163291),(1453,693282995252667918627511648273),(1454,2028466290842674116885172300431366),(1455,1053963273782313164),(1456,120409141239986),(1457,132506990739625),(1458,9298244509318241714380),(1459,13356005721448725102666),(1460,2028466291749516060052333485178886),(1461,316941969902780279295553617942),(1462,1026944424662892697),(1463,132502963167313),(1464,96768433021074),(1465,71032804635589902595661994),(1466,2454451367624149564049094705676313),(1467,62871522110316104501043340),(1468,9335151511563212128465),(1469,287236849347507371761057022026),(1470,871548476862227118711013711904),(1471,16980050077),(1472,228707009282110),(1473,9335151511563212128460),(1474,12550865053),(1475,12013748371),(1476,13624361099),(1477,316949223531480426020239458329),(1478,1139536065151566024),(1479,626471413208890032881827225804),(1480,10336018567),(1481,1441849),(1482,15637807273),(1483,16174940329),(1484,130307229155533),(1485,13208413754460270772294),(1486,2596388618048186536256528225402902),(1487,1139547611231781084),(1488,1058469622188753101),(1489,15101296721),(1490,16617114724944771795730637837180223498),(1491,11812397191),(1492,986403780672577675),(1493,1139544312226996437),(1494,1062978719844090060),(1495,120956816359563),(1496,1139544312227045589),(1497,15101239504),(1498,102816283861146),(1499,12550815901),(1500,16175169705),(1501,9335151509363786260680),(1502,11611119761),(1503,1228939),(1504,132506923581613),(1505,8117522241875204046988),(1506,123708816728209),(1507,13614273655877214765116),(1508,309520072839564486373655674928),(1509,8043618171440365387911),(1510,1228815),(1511,316950433158366405036788400176),(1512,120960976576539),(1513,990912328639324365),(1514,499761),(1515,15385161086953331589180),(1516,1058470171877408877),(1517,100949106390483070995275783),(1518,2332724719933924086383570313297926),(1519,227808473316528056540720521230),(1520,227808473537925018619830550550),(1521,103371275130816213738512454),(1522,8929070911221921120426),(1523,8633913992795328438438),(1524,132505111232621),(1525,316950433268988321034756644893),(1526,517286693199637728055689100903967705489437),(1527,1139513521605910652),(1528,9298240006267967611082),(1529,940873120095347690419899826265),(1530,12618009843415447429145),(1531,7464508634274631352189177108955216),(1532,837768498281513018),(1533,2028466291749552967052931537059858),(1534,297137346941367964621597106216),(1535,9335137998015014060236),(1536,2535581007851665260734022372622370),(1537,15200662114420969373776),(1538,221207),(1539,15385161086953331720252),(1540,100615448510550),(1541,16174768301),(1542,111225787599529900205940815),(1543,1085496718383251629),(1544,1139543212648267957),(1545,9335169527061367455956),(1546,103366642786331),(1547,12617965721),(1548,1062978719844114637),(1549,113652604392412726822567977),(1550,1117025214578606253),(1551,16979984541),(1552,8892393618398818992328),(1553,16174776465),(1554,132506990485680),(1555,103375480398456633684475911),(1556,127005405561001),(1557,499769),(1558,12322848430735546228806),(1559,6937420966373282454330931436748870),(1560,130307833028746),(1561,1058466873409224843),(1562,120960977617053),(1563,16979828793),(1564,916177787583101432530488442964),(1565,1085496717980950733),(1566,16174743697),(1567,1630361895557636173),(1568,139100771664026),(1569,1089975025887764626),(1570,8929066404872709161106),(1571,8929215044004330766538),(1572,8929282601297611768013),(1573,15101198425),(1574,1085492869623152852),(1575,103367400792108542938767439),(1576,111225898334040836526440525),(1577,13577366650333038239821),(1578,8929287110395535507660),(1579,9298244509318174605513),(1580,1139543212648308937),(1581,8634067138824306376842),(1582,73148646153823890047664332),(1583,1121517817746890888),(1584,1261583),(1585,12987070831177098764368),(1586,16711549081),(1587,72846451646456524242059469),(1588,1139539913509396685),(1589,128655344214185),(1590,139103322202328),(1591,38689906390261073732845630),(1592,599231896087867832412541731028),(1593,1228827),(1595,130306826453197),(1596,14020520861914041778236),(1597,1139544862318100653),(1598,102816686669997),(1599,123709555286215),(1600,1139544861915447469),(1601,871548477452536443168008413201),(1602,1121523865061097589),(1604,6937391252185562137352696987500616),(1605,626472622208501129055070486728),(1606,1878064824006098994),(1607,8265136760399987286172),(1608,767558189680284468151704805398),(1609,16711647415),(1610,16711647385),(1611,12349513885),(1612,851282596369686674),(1613,16174940333),(1614,132506990731433),(1615,1094477525197996179),(1616,11812544665),(1617,871548477747684348347026112544),(1618,7379494858986439647366),(1619,12282183827),(1620,13355924648406880313355),(1621,15200693644017212915800),(1622,3039575),(1623,9335169527061703000269),(1624,1080994218402029740),(1625,12618090910408166268950),(1626,12618090910408166268998),(1627,309521584070549423609587621913),(1628,12802319643320634392602),(1629,123709756670157),(1630,111225898316026438285582384),(1631,75264561522086766345658570),(1632,1139547610225058000),(1633,139103322202320),(1634,1139547609687883957),(1635,1139547610761625781),(1636,1139544311153000629),(1637,1139544312226742453),(1638,15975159623998677270554),(1639,2332704912893443004169322554933273),(1640,16443211957),(1641,1139544858761240749),(1644,108211921663782136115421254),(1645,104575551798932480008347677),(1646,57128644878783260614418486),(1647,819741454247182390),(1648,1035929631336038570),(1649,941344690761965702),(1651,129205167079578),(1652,94018647244934),(1653,11141259406),(1654,114852675792881974466011165),(1655,2535600816102142132265419658395682),(1656,14020088508100255383581),(1657,1058448728715903115),(1658,1026944424931295389),(1659,851283146058317978),(1660,102816485294234),(1661,1117015863091470423),(1662,13651153631026661310546),(1663,819733753773039670),(1664,986391685037899933),(1665,16174629030),(1667,11342651537),(1668,96768164503687),(1669,11812520081),(1670,132502560841870),(1671,129205234262170),(1672,132502762373262),(1673,120409074057386),(1674,1035927981263011974),(1675,8671005642622873198726),(1676,1139544860908757171),(1677,120960977617043),(1679,8633913992795328397450),(1680,132502292406414),(1681,12550643854),(1682,100065893335056),(1683,614092012594657280801826586802),(1684,12550586515),(1686,1094478076094881962),(1687,842273196279382070),(1688,1058470171877130378),(1690,12617949337),(1691,12147990681),(1692,1094478076094660755),(1693,819708464468508697),(1695,1049465169229701254),(1696,15532703509397612847192),(1697,103366643761299),(1698,614091105752709613889171071176),(1699,66498447057536491931697290),(1700,8855256889683039871030),(1701,1751958532116537354),(1702,614092012926716688527107997874),(1703,11409670183),(1704,98416425296010),(1705,1089973926375932043),(1706,8265109701964690702432),(1707,98416425255046),(1708,114852675792886373519163437),(1709,968376186681016383),(1710,9150404799260976144438),(1711,5608490317826732245016),(1712,13651113095329265180727),(1714,129204025663563),(1715,93695994050526330485137446),(1716,123152886276113),(1717,8929305058264664907793),(1718,12550799499),(1719,84122774093878),(1720,963870386017198219),(1721,13909421561056567590972),(1722,1089992620221554834),(1723,8264830478787793731680),(1724,11585118260682304167978),(1725,139100771778736),(1726,9298249004114326233178),(1727,13651113095330943262770),(1728,38689574240771459292577806),(1729,100949106390486919353589774),(1730,111225898279992691517685777),(1731,1058469622188712090),(1732,12550643862),(1733,871548477895258300936769241117),(1734,11812552719),(1735,12322934001327489499150),(1736,827016490277817630130642173966),(1737,133052786163728),(1738,8929034874177625145458),(1739,125356406612103),(1740,1089970077749624946),(1741,2535581007247460636867287574519822),(1742,6863008530825745580095),(1743,9298244509318241452204),(1744,6863008549519725232191),(1745,837769596048105535),(1746,6863008535224798822463),(1747,1228935),(1748,1253511),(1749,981886985562701887),(1750,8080511673881301499967),(1751,14698094739),(1753,12684992647),(1754,71333338764784021524627473),(1757,842264949606695046),(1758,102814606057614),(1759,12147900559),(1760,12282183833),(1761,14429921343),(1762,132502762340498),(1763,102816753819818),(1764,118209983070266),(1765,12416532649),(1766,76473487157030168680571050),(1767,837764649587949706),(1768,1896078671618916402),(1769,1139547061341700269),(1770,139103993348269),(1771,102815948292238),(1772,1139547607473193129),(1773,1134992874514653275),(1774,1008891537675518010),(1775,6641602578040726118458),(1776,11812520071),(1777,6862891440531216744481),(1778,9150287705671201398812),(1779,9150566928848098377817),(1780,846763051541749900),(1781,8892375604000980631728),(1783,1139544862318485692),(1784,299615645461932319828600889361),(1785,11141300363),(1786,1121521663957368967),(1787,8264979100320718872634),(1788,1417387),(1790,11812577446),(1792,1139547610761887925),(1793,6899847980176555196550),(1794,111611907031174),(1795,100949253964441708053258310),(1796,128655344058510),(1797,100949253964441708053258254),(1798,1135026963334570077),(1799,8486322014260860928139),(1801,104576031423286146071388186),(1802,1135040155125456974),(1803,9298248963432396005392),(1804,8929205985121787617370),(1805,299616551934913580619765579808),(1806,103366643630231),(1807,9298172442927037055132),(1808,12550865077),(1809,9335174031207529062573),(1811,53199082445646305766228104),(1812,16617053857904990317674203731435069449),(1813,240188176162233725026115518486),(1814,6789199049178161004692),(1815,2028466291749516073564784185065478),(1816,123709554892863),(1817,76473561182700542774050987),(1818,9150422813659485626426),(1819,12550520971),(1820,8412557568058988847247),(1821,856689267271199337875698573341),(1822,1053969871657287846),(1823,12550561934),(1824,129207784521915),(1825,1058448726903865479),(1826,8670951592830543413382),(1827,11409866887),(1828,1117015867252736089),(1830,12282364073),(1831,1499305),(1832,131955691233424),(1833,120407731691654),(1834,9298212923638247186507),(1835,963853889651286094),(1836,15200693639618629533776),(1837,8634085116382599127127),(1838,8929233021562488823895),(1839,16980050093),(1840,8744783615569297801384),(1841,1085492869622997145),(1842,74962293173675168007323821),(1843,15637749902),(1844,1121524962492252266),(1845,842273746840666259),(1846,846779544618852486),(1847,136901748301977),(1848,1085467577835462710),(1849,1026944424796725402),(1850,1026944424528707788),(1851,8412728729038447386839),(1852,8154438261760695328822),(1853,14020088508102268911676),(1854,10268844167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457317,get4 s2457317 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457317 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc17d86d30215 0xc8c11f87d702c2 0xab45628150806f 0x1b64085810d0122) (w 0xafa077c17d0da6 0x137437e867b0f4e 0x221c2dd8c010db6 0xab419582f7062e)) (q (w 0x21e441c886f0d22 0x368413882411102 0xb5419182330472 0xcac57b8886857f) (w 0x54426182f705fe 0x43436686d502a6 0x368401c8091057e 0x1f040be82330472))) (q (q (w 0xc8c11f87d701de 0xe62d7816105aa 0x11642b984090e31 0x370c1658873110a) (w 0x21e443781610d26 0x8e46d082411102 0x24616a83230466 0x137402783670e35)) (q (w 0x5544438af909aa 0x24419582f7062e 0x1aa40ca86af0dea 0x1b5404c806f00da) (w 0x42c36786cd0d7e 0x1e3c2f285e70072 0x344066803701de 0x584349869102fa)))) (q (q (q (w 0x28ec43c883910de 0x1f5c116801d13e2 0x9c41208881047e 0x39411982391b42) (w 0x368c0bb811f02f2 0xde16a83230162 0x220c4df853710f9 0x1dc1cc835315a6)) (q (w 0x21cc597845b1966 0x3fc0178df5050a 0x337c09788750656 0x58434986a5062a) (w 0x3684120823f10f6 0x5dc19182330472 0xe616a817901ca 0x130c44182ff0819))) (q (q (w 0x2d3425b8537110e 0x5342018ad310fa 0x2cbc22c8353005e 0x21cc0818d71110a) (w 0xab46e182870596 0x9040b086930656 0x5dc11982391b42 0xe440d817901ca)) (q (w 0x13e19182d51b46 0x10345e482bb1801 0x220c261861b080e 0x5345698537096e) (w 0x2cbc201887d005e 0x11641a981031ae2 0x20e443781610896 0x5e4072817704e2))))) (q (q (q (q (w 0x8fc3eb817d0d82 0xbdc1208881045a 0xe140278317110e 0x206c01b83cd0796) (w 0x28ec3498da30072 0x27c402487f90162 0x8cc11c8da1003a 0x13e191888505aa)) (q (w 0x368c0278d5b10e5 0xc8c16a87f90162 0x2a041a98208809f 0x206c01b83cd009e) (w 0x1a4c0588da30072 0x12400e89f11476 0x21c419187f905aa 0x2fec25640378646))) (q (q (w 0x101420884d510e2 0x36b46d28875023e 0x394078845908b6 0x21cc40d8115110e) (w 0x10c18a8289062e 0x36a4195848d092e 0x368401b82e71c62 0x1a4c11f82330472)) (q (w 0xc8c43c883902c2 0x12400e874b13e2 0x10145ae403785aa 0x1f5c0018da28073) (w 0x15bc438807b0112 0xe19182d5006e 0x2d7401c84cf19b5 0x4b40a0881b10ea)))) (q (q (q (w 0xd54057800302ea 0x21cc1e683cb069a 0x370c03d88711b46 0x1a4c01b832f0ade) (w 0xc8c16a88791072 0xe00e874b1476 0x156a00ec4c30975 0x145e540378a62)) (q (w 0xca2024c17b0073 0x9046a4404f94da 0xc2b7806d847e 0x1be19188710646) (w 0x17d42fb81e11cc1 0x2204197832d1626 0x22403687d707c2 0xc1e8806f10e2))) (q (q (w 0xca2001c32310f6 0xf7c3f8406f862e 0xf7c4104091919a 0xb0441f40998fa6) (w 0xcf454a40b18586 0x3be582852c81a3 0x329a085c3af0731 0x15342f941518282)) (q (w 0xd4c49241538a96 0x6cc52f4209919a 0x192c13641bb8376 0x9b600380290556) (w 0x329a068c0d10b19 0x1845b842bb825a 0xbee3498a14857f 0xc06058808d10a5)))))) (q (q (q (q (q (w 0x302422d835314b5 0x2eb2191c0e501f2 0xc041a2854d0282 0x5d410680b103fa) (w 0x2b4419782a5065a 0xb54114822514fa 0x2a3c22d43018006 0x1a4c34883530ad2)) (q (w 0x1b6c37e82bc877b 0xffe2618ba2857b 0x102649285691271 0x22c24fc12f02ed) (w 0xc04151832e894f 0x2240bc43018006 0x10f41fe85268a6f 0x25a2b7c33f0686))) (q (q (w 0x193c001409780fe 0x3e407e84508aef 0x8fc3ee457d82f2 0x198e18083eb07ba) (w 0x5e44be80fd0021 0x25f407e8a5a8d7f 0x19fc3f146c182f2 0x5dc1548aea8cff)) (q (w 0x1b1e001808b02f2 0x1afe35f83e10d81 0xd4c08f8a450fc1 0x1f9c3f68ca70282) (w 0x1b061f080110fbe 0x3c06282c10555 0x1b2607c80c5994e 0x87c36088c114b6)))) (q (q (q (w 0x14ac26186bf011a 0x192c32783d102c2 0x8fc36380030ca2 0x19fc18082390466) (w 0x198e3318301047e 0xcaa35fc2ff0e11 0x7e42be46c1862e 0xecc2ec457d843a)) (q (w 0x2b442be86c78b4e 0x5e41548e088d9b 0x24842b489348d9f 0x24742b4892a8dab) (w 0x102457c86cd0dc7 0xc0411686910bce 0x191432786630bb6 0xc8c15546f18006))) (q (q (w 0x1a4c045808d043e 0xc8e180800302c2 0xaaa366c6cd0d9d 0x87c191870d01f2) (w 0x27c4366808b011a 0xc5c13f86f10f06 0x176c18082d50656 0x1b360d180030c9e)) (q (w 0x34367c00f08a1 0x1bc611982391b2e 0xc8c2b489f11805 0x3c378870d0e52) (w 0x5846cb800d0f9e 0xc322864f0cc6 0xc0411c82330d9a 0x139471d88e68647))))) (q (q (q (q (w 0x130c415851b11ee 0x186c50689eb16fe 0x1e1c4da894312a6 0x300c2f3874b0f1a) (w 0x241c48989170ad2 0x8cc11c8a110646 0x8b40b086930d22 0x192c32786630602)) (q (w 0x1b3400186510c8a 0x34007870c8647 0x1b3611c82331b2e 0x1c3439485691085) (w 0xc0411681610d22 0xab4322864f0cc6 0xc8c15182a51be6 0xc8c1528da70006))) (q (q (w 0x1a4442142a38006 0x198c180822d02c2 0x241c16086cc854b 0xab42b482a48cc7) (w 0xc0432783230cc6 0xb0400742a58006 0xa8c15289170466 0xc322832303b2)) (q (w 0x3c39442a38602 0xa9648b8009001a 0x76411982c1058e 0x1bd60458b0a8647) (w 0x19ec37ec7a70cf9 0x237430d88e08e23 0x1d761c5859a8eb7 0x23410f86c90e41)))) (q (q (q (w 0x8cc00186e502ee 0xc04120890f0472 0x31439046c98546 0x8cc046821f02de) (w 0x316120890f0472 0x31439080f902f1 0xc0415182410d92 0x15f4569416f8006)) (q (w 0x3140b781b90456 0xa8c180800305aa 0x5be5df80c58d92 0x12b432c83a51631) (w 0x24c426a867b0cfa 0xbdc18b86451266 0x1b4c5208a050656 0x116c17d87470e7e))) (q (q (w 0x40440788db06a6 0x6ac0b780e501ea 0xb0411588ed1062 0x340308145025e) (w 0x47c06280470116 0x243448f88c70d92 0x1fac42e88b1121e 0x8fc12082330472)) (q (w 0x58434986910aee 0xe15183010006 0x253a062c1f71075 0x406349869107be) (w 0x5861848307107d 0x18020b7c24b15ad 0x18dc63d421f881e 0x136c70d42a38ba2))))))) (q (q (q (q (q (q (w 0x13d458142fb88fe 0x14c43b686788603 0x179a1d2c6910b62 0x1524058457787fe) (w 0x244c30d891a8163 0x186c6ca4601922e 0x340078729138a 0x169a300c6010012)) (q (w 0x3c0c946c983ee 0x1d7e2a48009001a 0x63212fc25f0f9d 0x8cc63e476d801e) (w 0x1fb41f088c88f0f 0x24cc30d892e8f1b 0x20d426a88f09073 0x20cc26a88ee9087))) (q (q (w 0x253e036887090f3 0x260616782390651 0x19724d1cd5d10e5 0x33c03349bf8ad2) (w 0x3360ab8155019a 0x55e34986911905 0x2be250ac3971751 0x291673d8a359586)) (q (w 0x1a12519c1a31465 0x11dc6594a8f8c6e 0x2a3c6588638952b 0x270c3844aab8f22) (w 0x103c4e1c69309aa 0x2b0e1f08a44955b 0xe9630d85690749 0x2aae5558217151d)))) (q (q (q (w 0x2b1636382170b4d 0x367a3b9c40f0ee5 0x100c00e40d181a2 0x2b5e23b896a803b) (w 0x2bae34b87b70e11 0x2dc257bc2391851 0x76c5284aff8292 0x2bda58cc32f0a52)) (q (w 0x188c6004ba383ee 0x2ea634c867b0cfa 0xadc23b80e91595 0x2f2e12c829a9597) (w 0x31d66e38dcb0ebd 0x31ee00180310ff5 0x130263ec52d0739 0x3fc6af81451712))) (q (q (w 0x2a164008809150a 0x2a14258846302e9 0x138c270834906e2 0x2004595839d1012) (w 0x2c0c63e87ff0a1e 0xe744048b2b09c6 0x2a163ff850f1002 0x2e2622580ff1abd)) (q (w 0x2024006800f0fed 0x1ce2641c8090012 0x242c007800d0012 0x3c004818e990f) (w 0x340048a5a994f 0x1dca658c8c1001e 0x63c68147738a62 0x9040a94cd5831a))))) (q (q (q (q (w 0xc6c18b800919af 0x14941fd4ce58656 0x27ac33585f1049a 0xd142a5854d02a6) (w 0x335400683410a9e 0x3394195831b062e 0x335466b800e99ab 0x335619583170636)) (q (w 0x339645e838b11c5 0x3354682c24b02e1 0x347618682ee99ab 0x904695c153107d) (w 0x335666a82cf0596 0x34ce0cc81bf14f9 0x6ac69ec1e50449 0x33565268cd49a93))) (q (q (w 0x212a6adc69f12b9 0x357639189c70996 0x357e006800f0012 0x340078009138d) (w 0x1c8c0c080109ac7 0x6040bf87d09b4b 0x5a402c80769b5b 0x1a7c4af416982da)) (q (w 0x359e0018d669b63 0x36de43f8e0b10e1 0x358a6dcc00d0021 0x243864d6391ee) (w 0x37b6483800d001e 0x1f2a6cac00f1b29 0x1f126f9c0030d32 0x1440f647c58006)))) (q (q (q (w 0x7b600182db05ba 0x10a6b0c40f1ac1 0x45c04fc37b013e 0x3c40bc8175017a) (w 0xd4c1c5891c9bf7 0xcb26ffc3cd0796 0xc44454e0b847e 0x110c2504e118006)) (q (w 0x34360448d0c9c37 0x2f3a712c2450659 0x12b2718c69907c2 0x1e9c5eb4cb99972) (w 0x236c1a483631702 0x351c5b184c309e2 0x35c44d580bb0112 0x22940ba81770052))) (q (q (w 0x16bc001884511aa 0x1c625ebc6970382 0x4bc4d54e3b89ae 0x38740ba4e4b82ee) (w 0x3142730c1311c3b 0x86c41d4c5187c6 0x136426b871a9cff 0x3a0e1cb85ac9d03)) (q (w 0x38ea5bec47d16f9 0x2fcc28d4e3b89b2 0xad415886ae97e7 0x4d609a89aa9d0b) (w 0x19662f186590cf1 0x5da743c12d1431 0x1b9c0d84e898112 0x3a2e0fc82268dcf)))))) (q (q (q (q (q (w 0x147a746c77b0b2d 0x3a1438d4e8f8992 0x39ec26d88229d23 0x2c9a749c2f70616) (w 0x2344d54b27825e 0x185c2d184c09d2b 0x333434a45a3884a 0x8f411b8a10999b)) (q (w 0x14a427882229d2f 0x2f145b6852d1d33 0x19e03380949d37 0x47c359409586ae) (w 0xc0bc817703a2 0x3a7603089aa8d67 0x26aa0b9c0f102e5 0x3a7e046808b1b5e))) (q (q (w 0x2fc1138ba71d39 0x6ac551829c9d3b 0x19f42c984ac9547 0x3a8618c8a108b27) (w 0xcbc18c82cd1421 0x30a2751cd37065a 0x5a25f3c1b717ce 0xc5464b8b2f050a)) (q (w 0x1e9a752c4e71a6e 0xa742f18481035a 0x1bdc3c286b10cba 0x1bde2b4868f0f4a) (w 0x2a323c2c1ab0449 0xcb4751832f15be 0x8e41198a109d4f 0x3a82754cea31a6e)))) (q (q (q (w 0x8343c24ea1862a 0xcbc1568a8d0532 0x136c4ae4299865a 0x3aae1ce88d107d6) (w 0x37cc35a8d851171 0x3a7c0bb4ead8d32 0x3ac608f8b471d5f 0x36fc4d58aef1c11)) (q (w 0x15a47568b311b5e 0x36a446b8abf037e 0x17ec3ef822d0c8e 0x8fc120888d11b6) (w 0x3ace11c82331422 0x36c275ac3e11171 0x23441ce88df1c92 0x23441f5863f1d6f))) (q (q (w 0x1bde4e086f69d73 0x15a40728ead0d66 0xb2c6df88df02f2 0x229464b80d3055a) (w 0x8b44398003108a 0x8cc508823f0fbe 0x235c12088db0472 0x15c404a4ebb8c8e)) (q (w 0x1b0c51d876b0792 0x1e3c3c183850a5e 0xf846c285ab0d8e 0x36fc45c80af1332) (w 0x234c452807b043a 0x15a4138822d108a 0x1bda04ac8d711b6 0x2540bc86b301ca))))) (q (q (q (q (w 0x15a42ec8ead1662 0x18fc55f8b2f056e 0x19b44398845114a 0x235c2fd8699045a) (w 0x3ae475d88230c8e 0x1f7c11c82331422 0xc12088db047e 0x2564468eb31002)) (q (w 0x2cc46c286b51be5 0x15a435283c99172 0xb2c06988df1b7e 0xbdc17f832b1046) (w 0x223432388d7012a 0x284411f87df045a 0x236c34c82390466 0xbc56940958482))) (q (q (w 0x1a641f58e8e8ae3 0x1bde34c8eaa8d67 0x36a44ea89e51d5d 0xbfc75887c51172) (w 0x1a644468d371046 0x27961658c968ed7 0x1bdc1f588231d6e 0x2cc44bc4e8f91a2)) (q (w 0x36fc0bc86a501ca 0x21cc64b80d3055a 0xd8c5d44eab9422 0x19ec1a482b30c42) (w 0x130c27184e112f2 0x1ed40ba899701ca 0x1f144aa811f168e 0xc42288d5114a)))) (q (q (q (w 0x208c17f82590d32 0x39453d88de9753 0x1b1c0ba852f13c6 0x8746df89990282) (w 0x8cc50882410cda 0x2c143354a7b8472 0xcac46f85670516 0x22e415682b71b0a)) (q (w 0x1ad437c8c491796 0xbc38287031c12 0x39408f810305ba 0x29ec0bc817712fa) (w 0x208c17f8ba91662 0x1dac4008e8f1d56 0x1f7c116800311aa 0x8e41198a11047e))) (q (q (w 0x96412088db0d32 0x2234439809511ba 0x8343238ce0812b 0xcb4197876b8642) (w 0x2c4c3368a7b9d46 0xf7c75b4ba9812a 0x2f5c58a4e0991a2 0x130c2738b3112aa)) (q (w 0x5d403b80bb02ce 0x4b47048b15965e 0x1a5c3ef88b91356 0x8a446f8089011a) (w 0x74c16781e114fa 0xcbc0018ea10632 0x1dac5ebc32d05ee 0xcbc1968b130cda)))))))) (q (q (q (q (q (q (q (w 0x1dae04a888d1752 0x1bec74f8b310d29 0x19b40018ea70532 0x3a8c44688dd04b2) (w 0x2ea663288df0d2e 0x834536864119c1 0x22343368bd70642 0x2ea4589832f065a)) (q (w 0x25643980950ed6 0x2afc75285690791 0x234464b82cb152e 0x20040be81831046) (w 0x8b404a888d1d66 0x8cc508823f0fbe 0x90446d86990472 0x2d1c3e243c98bf6))) (q (q (w 0x36fc45c8daf13aa 0x28c40308d4e8ed7 0x25f408f80e51356 0x36a43b5817702f2) (w 0x1dae69b882305fe 0x20040be8eab1045 0x237412c876b0fbe 0x236c50886990792)) (q (w 0x90411c823f0466 0x25444688730006 0x1dae5898a7a8793 0x60c0968b1511a1) (w 0x23434b87df1356 0x29f411488df0112 0xc640e982cf03c2 0xbdc19780031d42)))) (q (q (q (w 0x1f7a518c801065a 0xc840be8adf0112 0x28c64008a311046 0xcb4336888d0ed6) (w 0x1dae04a83c91626 0x26ac34a8daf13a9 0x22c37d86971172 0x3a9c14c88df011a)) (q (w 0x19b40018ea318ca 0xcb43368a31111a 0x96404a83c91626 0x2234439876b11ba) (w 0x8cc13e8a10812b 0xa66196832b0472 0x1f7a1e4c20d044d 0xe4a3b5c8b91c12))) (q (q (w 0xc4aa49d58b02 0xe041bd85f69463 0x454013879294f7 0x2c5614182890232) (w 0x34fa5d4cc2513fd 0xedc5b64bd78056 0x160e2c18dea9a7f 0x382662684910a51)) (q (w 0x3a3e0bc8e9d02ed 0x279a74ec52b0739 0x124c11149e78006 0x1f1274fc5290a56) (w 0x33443434ea384b2 0x60c6ad4ea5862e 0xfac0018ea91002 0x356a753c4c30fbe))))) (q (q (q (q (w 0x130c41181810006 0x236c3ef83eb073a 0x23447528ea711a2 0x8cc11c8a11073a) (w 0x237c12088db047e 0x16bc75a8ada9d4b 0x2cc400188db0d0a 0x3a941958287169a)) (q (w 0x28443ef869d062e 0x8e411f823311b6 0x2384446822d0482 0x31aa56dc8df012a) (w 0xcbc752c1e10726 0xb34044876a9d4f 0x2844001832f1d1e 0x20040bf888d0636))) (q (q (w 0x2c4c18d8a111942 0x238418e882315b6 0x2b6c19688d1012a 0x3a3e34e89be8ed7) (w 0x3a9459787250451 0xc6c5088ca103a6 0xcbc1968b3b0a56 0x254470876b1626)) (q (w 0x7946664eab95b6 0xcbc17b80031b96 0x3a9446d869d1662 0xc5c18d8a11065e) (w 0x13945a38adb11be 0x23843b584f7111a 0x2b6c1968eab012a 0x2b6e165832a8ed7)))) (q (q (q (w 0x8e41198a11062e 0xc265895c968f 0xc6c0b88a109d57 0x1dac5a3832d062e) (w 0x284204ac09511c2 0xeec1a4476b8636 0x157a5a3c5f514c6 0x2c144dd4ead8a66)) (q (w 0x14b427a8b049d5f 0xc5c3b544f58a56 0x6a430f86028ed7 0x17d230fc767032a) (w 0xfe42954eb18b8a 0x2d1e2208b469d67 0x2bc275ac24711b5 0x139429585291a7e))) (q (q (w 0x82c10b85aa9a7f 0xfc61f883f69d6f 0x3a921fbc2830d09 0xa1c1fb4ea5847a) (w 0x3ae6298860687ef 0x166a68fca7d1a3d 0x3aee2988b810ef2 0x3af65758a3f12d5)) (q (w 0x3afe2e285cb07f9 0x2d7a2c3c5870691 0x2c14294443f887e 0x3b0e29583ef1d83) (w 0x330476183f5139d 0x3b1e09989969d8b 0xaaa764c3f51339 0x2c5613f819f162a)))))) (q (q (q (q (q (w 0xb0c508876b1c49 0x1daa765c0950582 0x3b2c195832f0492 0x20cc30d88369d97) (w 0x976379825c9d9b 0x1bce49c84c911e1 0x1812767c1ef1b3d 0xf7c4654605881e)) (q (w 0x3b4628e851f08e2 0x11725f4cbe91261 0x8a2769c333066e 0x3b56116807b0356) (w 0x2de0c480b704b9 0x264a0c4c4c90cf5 0x1fba12ec21b0426 0x264e768851d08e2))) (q (q (w 0x3b4641a80991945 0x136c49c80911945 0x10a4c9c9931da2 0xf743f543818702) (w 0x32c24eec9dd0fba 0x96c0ab4ca386a6 0x1a6447e415789b6 0x13241ef88ba84b7)) (q (w 0x89a768c51d0a42 0x3b660f78ed7846a 0x3652653c00d194d 0x16846184d959226) (w 0x13243f0406580ca 0x150c32d4c318fe2 0xea42e04edb8a8e 0x4d22e0c6770cf6)))) (q (q (q (w 0x3c6dc41358272 0x2f7425541398012 0x112408b4bdd895a 0xd4c2af44418882) (w 0x23142d888c69b73 0x3b7e49e81669dbb 0x34004800f0e45 0x2400787209dc3)) (q (w 0x103c3034ee3801a 0x4bc39c4ee584b2 0x17cc10d8d9e9dcf 0x24b426488ea9dd3) (w 0xe1426184be9dd7 0x3bb62038aa8897f 0x1a443038a7105c5 0x29c610d85f285c7))) (q (q (w 0x774777c20b194d 0x3bce18d82a29de3 0x24b44938cd51255 0x249c4df892a9deb) (w 0xc5c3af4ef7923a 0xc5c3c84ef98636 0x1a6c4994efb8346 0xc5c69a4efd8d42)) (q (w 0xb8e29882e29dff 0x212a780c3091c49 0x3c0e007800d0012 0x247a771c90f1dc5) (w 0x11fc4654f0586a6 0x239c7814f078ffe 0x3c2623f889e9e07 0xf7c3f7847f0fa1))))) (q (q (q (q (w 0x3c2e28e851f1e0e 0x97c786cca71a39 0x60c3ef4f0f942e 0x1f9409c4f119002) (w 0x1fcc0c187d28273 0x5fc7704dad9b5a 0xc6c7124f139906 0x205423f89389c4b)) (q (w 0x3c2678487fa9e2b 0x233278bc4db1069 0x24278cc82109b6 0x3c6e290851d0992) (w 0x3c7649984db1061 0x3c5678584c91e29 0x3c7e40a847311c1 0x3c6a78bcf171271))) (q (q (w 0x9240b84f159e2a 0x3c1c1ee89409e37 0x3c86288851d0a3e 0x20824dcc2c31371) (w 0x2052791c7ff02fe 0x30c40c188030992 0x3c9e5a98d949e4b 0x3ca6407817f1061)) (q (w 0x3c4c641817f1055 0x231c6f888c29e27 0x1f763ff88cb0fba 0x238446f875b0cf5) (w 0x5ac22480e09e57 0x91419340e182ca 0x9ee21c827a82d7 0x257a779c1a31de5)))) (q (q (q (w 0x379c7684f2d87ba 0x3c2c78a8c3111e6 0x5ae18c816a9bcf 0x3b464358f270549) (w 0x1fb209dc13b0971 0x24ba785c8c907be 0x3c56498893316a6 0x258c3f58e1712a5)) (q (w 0x1ad46c249638fde 0x34004876c9e4f 0x334e66987908edb 0x25a2640c31b1901) (w 0x174c21f4f2f8ad2 0x10fe34386890c72 0xc6c2e686371901 0x18de6fb888e8ba7))) (q (q (w 0x1f0c4aa866f1cb1 0x32061ee856912d6 0x92c6fbc5811b3d 0xf9c13d4e59833a) (w 0x2d544b587a307c6 0x9ee2b489551b62 0x36c669b83191dc5 0x3cc669b8319190d)) (q (w 0x24bc49388391afd 0x3cd61248ee09e67 0x3b8279bc5b10f8d 0xfac78e4ee19056) (w 0x1e8c5aa895f12c6 0x1bdc470496392aa 0x11c43ef88db1046 0x1bde32a851112c6))))))) (q (q (q (q (q (q (w 0xd0c1ca8bf1188d 0xc1c1848f3492c7 0x2e14415832b065e 0x24426d8098970b) (w 0x203c23988da8123 0x1f4c1f588308133 0x396e72d88d88fa7 0x3cd63fd84731119)) (q (w 0x3ce63f984731045 0x25aa79dc0811615 0x1f0c7914f3d8c36 0x3d065aa8f3f9e52) (w 0x29c61238a710659 0x1127a1c05b0299 0x11605180a906f6 0x2a62b4800312d1))) (q (q (w 0x1c3439489c90e42 0x207430d82fa9e8b 0x1fec450889d113e 0xc645254f478006) (w 0xc6f18f469497 0x27e011809e9bc7 0xb725c4c0f71711 0xc16f42dd8006)) (q (w 0xb6e00182da85bf 0x1b323dcc0030f71 0x143c6c146cd920e 0x28ce1418a32920f) (w 0x3bca6c1c50d1c0d 0x68c2e94e0799aa 0x319e1a28c668ba7 0x34a136c02b04d9)))) (q (q (q (w 0xb3458c40d38346 0x314634c8c509633 0x2582284c50916f9 0x1a7465e49618d36) (w 0x1ace28286b296fb 0x2e3a52fc15314bd 0x68c1514b8f89de 0x15be21d856e8547)) (q (w 0x39aa0c3c18703d5 0x5fc17d41eb827e 0x4060c1810085f7 0x37ea65cc0031971) (w 0xa0c58a4cbd800e 0x160e19f8582962b 0x25424acc00312b1 0x142c6ff49518d3e))) (q (q (w 0x33360018ccc8a17 0x2fb2282c5050e81 0x6742c447418006 0x2fb60ce8d328b13) (w 0x264a398c50d0e61 0x1a7c5f945078a0e 0x3360be80cc9327 0x2f2a5f9c3411cc5)) (q (w 0x1a7c2844bcb8006 0x62634d81888a13 0x2e3a699c50d1c25 0x1a5c4ba4b8f8c5e) (w 0x2f3e34c8bce92eb 0x258a5a3c153168d 0x14345ee49639876 0x30ee1ef83ca97bb))))) (q (q (q (q (w 0x169c177854d0f9d 0xcfc2004a6194c2 0x3b842d889608803 0x321c771886b0c02) (w 0x230c70a895292c3 0x3ccc48f4dfb918e 0xd0c62d4dff9262 0x10a653c8429087a)) (q (w 0x316e391817f0fed 0x3c32709c211194d 0x60c3fd4e638f9e 0x9247264e6b8fb2) (w 0x3bce16086c09c9b 0x19e2786c5b111f5 0x281426e865b19de 0x2e0457582b91286))) (q (q (w 0xc17f8b530f92 0x1cac48342b98c36 0x2c9c4e34f339b0a 0x3d261608e209e8f) (w 0xff42968bb30941 0x28d43aa4f4b965e 0x3d3671a888c946b 0xcba7a7c0030fa9)) (q (w 0xb145298179013a 0x135440e409d81ea 0x3d3c66d4f51911e 0x23c4421889f081e) (w 0xc23b895a9e9f 0x320c30082a51422 0x2740214f5397f2 0x2fcc52981790046)))) (q (q (q (w 0x24e204ec9b901ea 0x5e27a7c8351e9e 0x12e27aac0fd04da 0x66c0a2817700be) (w 0x3d5e29484a10876 0x10264b48b530811 0x23fc481878915d5 0xb0c7a94f599202)) (q (w 0xc1c1524f5b855a 0xc1c6ca4f5d8612 0xc2c6804f5f8612 0x3d865b6852c9a03) (w 0x3d8e29484931899 0x32cc7b2c35311d1 0x97c68e4f6788b6 0x2a3c55585cd1c26))) (q (q (w 0x26343434aab942e 0xf84483498d8a52 0x3cce1f08f329ed3 0x2dda7b5ced31149) (w 0x1b1a51cc52d1472 0x49c4744b778436 0x35cc4a94f6d905a 0x320c17d8ee09ae7)) (q (w 0x298217dc60110d6 0x3cf447c4a6183ee 0x3cf648188ff11fa 0x3dbe44684711121) (w 0x10264b484090da9 0x3dc646b84771015 0x298653082330189 0x1fcc40886bf1029)))))) (q (q (q (q (q (w 0x208c17f8f2a9ee7 0x130c7b9847711c2 0x1ed42f383d10a4e 0xc2b489550f06) (w 0x55c40e4f7588ce 0x222441e88910fb2 0x228444e889b1126 0x7dc36341578006)) (q (w 0x216c4654f778612 0x25543ab89311e2e 0x37b27bcc89f0006 0x19e43dd894312a6) (w 0x3b8c64185b108ee 0x321c508860110d6 0x3dee17b83070612 0x16c471a861b1ae5))) (q (q (w 0x228444e889b112e 0x22426b9c899111a 0x297a6f1c0031bc6 0x29ec02140d181a2) (w 0x19e426a8ecc94f7 0x386633c8e190cfa 0xc8c76882fb1ac5 0x8e419582ad0582)) (q (w 0x3dec7ae4ecd8466 0x8e47668f7d9eee 0x3b42766ce4915d2 0xb0c6b182a505f6) (w 0xcb41978309055a 0xbee7248ecd1626 0x1b343dd84711a81 0x358c4b082a50c02)))) (q (q (q (w 0xc1c7bb8a071dc6 0xcbc19587870472 0xb5457482fb058a 0x3b8c4c58c8685f7) (w 0x198c7248a0d14c2 0x764191822d0466 0xcb460b82ad0582 0x2ba417d830b0656)) (q (w 0xb047a942fb8c9e 0x1e1e1198239055a 0x55c79e8dad0ded 0x24046d68f7882af) (w 0x55e724823f02ae 0xc8437bc0f51629 0x55c162832b0f77 0x55e11f82330c9e))) (q (q (w 0x24e44958f1715e9 0x3c543da84091202 0xbdc57485a712aa 0x39246f1820d0436) (w 0xab4162820d1292 0x2c4c196832f0642 0xc4b5415782ae 0x3b8c15286010d9a)) (q (w 0x1e1c195831517f2 0x8cc11c81571c92 0x11c44b549498c9e 0xa9430086cd0006) (w 0x34dc6d88bf91ac6 0x193c4a48c171d52 0x25260ab82390466 0xc644b0c2c51eb5))))) (q (q (q (q (w 0x2524589832d065e 0x262a0abc2fb02ae 0x320c7718a1108ee 0xc8c3318c87141a) (w 0xcac53082ad0582 0x3df41198239045a 0xbee3278ae90472 0x321c2d88bc716f9)) (q (w 0x8b457486cd1eee 0xc1c11c8ee305ee 0x3d74300864f0426 0x84c1838a0d0472) (w 0xbee17d82c50656 0xa943278f771ef5 0xc2416282c30162 0xbec589832d065e))) (q (q (w 0x15a46c28dfa8163 0x1c2217dc7a30f06 0x14a449789330986 0x1c22191c4671eea) (w 0x1eac50286b50aee 0x186c2b489530f4a 0x227444d88971c6a 0x15de001888d1142)) (q (w 0x25544b582fb1c2d 0x2cec0a88f5685f7 0x1c243a084c311da 0x24bc49988311136) (w 0x1ed44e08a4105f6 0xc8411f89551702 0x8b417b85770466 0x193c3c3832b1eaa)))) (q (q (q (w 0x225a17dc0b102ae 0x247c405882d0572 0x215445689251242 0xae6058864f05f6) (w 0x130c1918e351e55 0x3dc43db84670a52 0x8b40ab85770572 0x193c3c3832b05ee)) (q (w 0x36fc58542b98162 0x3d3c0a88f550e52 0xc8415c893511be 0x2c43c3832b0466) (w 0x18040018ad68573 0x1b346418ee3054a 0xae418a8ea117f2 0x8cc11c87870656))) (q (q (w 0x47215cc0b10c9e 0x1eea17dc52d19c6 0xb141958233047e 0x36540018ebc8647) (w 0x28345fc86cd0c02 0x55c19183151b62 0x2c432782330472 0xae4162832b05ee)) (q (w 0xc8c37b82a48647 0x8cc15c82c50656 0x35ca15cc239047e 0xc8e57480030b4e) (w 0x3dca204c4091e29 0x1edc7958e3508ee 0x102423385290986 0xbdc10d820d0646))))))))) (q (q (q (q (q (q (q (q (w 0x1c9456f43238642 0x130c597852b1676 0x1ed42d3892b1cf6 0x24c444f800312aa) (w 0xc6410683231272 0x55c57489610436 0xcb417b8b130162 0xae419782c5055a)) (q (w 0x2c4c69540b18c9e 0xcb20abc9b90482 0x55c0d282471cca 0x1c62058c0b10573) (w 0x11c4470432387d2 0xffc2f043e99206 0x281435a82f71cf6 0x8b43d287ab065a))) (q (q (w 0x15a42d8898b0cc2 0x198e18c89fa8aef 0x2c20ebc1d71a3d 0x841ac40b18c96) (w 0x15a46f643598ab6 0x1bde77186010cba 0x61a058c6510161 0x188c4b2405580aa)) (q (w 0x33b433c8c3f0872 0x1e142ad418785fe 0x1e1e1f58c308f0b 0x137631284dd0ced) (w 0xc8e0ca83e50645 0xca21f2c3fd0a59 0x7223dbc3190466 0x2cb41f241c99802)))) (q (q (q (w 0x1eee1608c9687cb 0x2aaa35fc4d50d7d 0xcb47a4832b0586 0x223632580b1061a) (w 0x5bc1518ef31e1d 0x2c4446864b061a 0x1dbc6518b9a82df 0xa9429880030f92)) (q (w 0x28446438bf91dc6 0xcbc36682391b2a 0x2c472f816f1de6 0x16bc2be85a68547) (w 0xc3e586b516fa 0x8e45fc8ee3054a 0x3bcc19786cd045a 0x397c0b78ae90546))) (q (q (w 0x79416d42a38162 0x192c151457d85ee 0x37b423b80a88547 0x28445fc8ee3054a) (w 0xb1416189fd1906 0x2c415182ad0582 0x11c46b140a982de 0x23f20b7ca11054a)) (q (w 0xa8e49888db08e2 0xcba446cf6f113d 0x132c47849498472 0x2a632880a892a7) (w 0x3b8a4b0c1271a65 0x55a4b2c9fd1c9e 0x2a605880a91ba6 0x55e27b831d1319))))) (q (q (q (q (w 0x14ac196863d0d11 0x2a24c5c4f7063a 0x36fc24f40a98c9e 0x20e0418e8a931b) (w 0x112530c18f0d8d 0x241a107c227041e 0x22c71b4aab87ba 0x3e40f582aa95af)) (q (w 0x28a439041eb84ca 0x9e460041eb83d6 0x141626585048557 0x2bd609f81310e45) (w 0x12f420184c31739 0x7e47414b158982 0x4643c98114973b 0x4fc0a187288f27))) (q (q (w 0x30fe5938728978f 0xd22651c40f1d71 0xec41cc485f90be 0x17262e48c1c99c7) (w 0x34625d4c6811751 0x18f43414c1d8502 0x35062098eec9a33 0x230a6b9c0fd1b4d)) (q (w 0x2eea6d8c8e90a1a 0x231a5ddc33d0b96 0x35f26f1c8ed0a1a 0x10fa6bece150a1a) (w 0x304c2ea81a30436 0xe742728b5f083a 0x237c28788ca887f 0x5445858b348bab)))) (q (q (q (w 0x54459a808b1ae6 0x2cc26b9c6511ae6 0x217a6b9cd730ca2 0x1eca42fc4850912) (w 0x17c23d9cb650a96 0x35fa6fdc54b0a9a 0xbcc12782f71366 0x223a4d9c68f05ea)) (q (w 0x233270ac88b0a1a 0x2b7271bc8f30a1a 0x143441244238846 0xedc5784e659042) (w 0x14a4741c48b1606 0x3aa6294839c9d17 0x10fa5e9cbd316bd 0x2c941ce8c131732))) (q (q (w 0x2c0c22f8ba0887f 0x304e17b89e69733 0x122c24489170691 0x1bdc54d87549d73) (w 0x246c48989171216 0x69c0d081a5121e 0xadc5288a848def 0xd241bd8525055a)) (q (w 0x246e1ce84e109c6 0x2db432f82b71509 0x2a6e1ce868f08ce 0x2a724abc9571795) (w 0x40734a9d8d1e 0x39e0a38e1c8003 0x2f0a3bfc0ff0efd 0x10845d04ebd825a)))))) (q (q (q (q (q (w 0x12144f58c8b1606 0x35cc73c88709d9b 0x1ecc37b87a89cf3 0x138c27284c30d1e) (w 0x8743d846f7873a 0x1bdc5f885ad172e 0x11840bc81750966 0xadc29d86490c9a)) (q (w 0x121427284e31d72 0x1bde1ce848d150a 0x1ea6462850d11d5 0x16946d88de30aee) (w 0xeec29d864d1842 0xadc4e78b031c6e 0x1bdc5338b1d15fa 0x123474e8a851cf2))) (q (q (w 0x15de1ce868f08ce 0x31f237bcab305e9 0x2a8442945778aee 0x1ece07b85368f63) (w 0x2d7a559c63b02e9 0x14aa57ec343083e 0x2ccc5988c21960e 0x30822bbc39d0aee)) (q (w 0x143c4664c219666 0x3ae623b87fe9d3b 0x2982768c0ff08c9 0x355c0ba4a618332) (w 0x2c841ae8ed09ddb 0x2cc4244833f0856 0x1434477435d873a 0x1224296450d9192)))) (q (q (q (w 0xe742bb8b311da3 0x15dc768839c9e1f 0x29860c98a609da3 0x1302619c1451865) (w 0x3c561cb8aaf0c22 0x208274ece9d11c1 0x1e2795c8230a1e 0x85605280ab042a)) (q (w 0x3cf646e850f1191 0xd0419e8a9b1cf1 0x168e2d18c9e9537 0xa40818d571332) (w 0x5dc0ba853d1ae2 0x38766b981471c3a 0x31f47a4c241168d 0x6b450287109e9f))) (q (q (w 0x15a43588acb0f4a 0x222c17f8f4f1686 0x143c45188411186 0x1a3c3238e1d012a) (w 0x119c1b18d730d26 0x267454282b70986 0x3cac2ea8c7d1cf2 0xe742bb8b3b09ce)) (q (w 0x222a349ced11e1e 0xbfc07380950a1e 0x1e94502867b05ee 0x1a4c79e861b1536) (w 0x2cec26184e71e56 0x35cc1ce868f18fa 0x3a742ea8f0f0aee 0x15dc1ce8b3d1da2))))) (q (q (q (q (w 0x74c19745779e1e 0x43c0678e288d27 0x143c43840cf821a 0x200254dcd7310e6) (w 0x2cc263ec7ff0a1e 0x15dc1ce852d0916 0x12542458c209c53 0x38a41ce85770a5a)) (q (w 0x4640ef809e8aef 0x149407b89a5135a 0x1192610c577073a 0x38a607f8179005a) (w 0x50c0bb805d1365 0x38541708e291642 0x35f4732843d1512 0x273c67a83491c6e))) (q (q (w 0x130c6b98b2914ce 0x15dc1da839d0a4a 0x19242868531163a 0x2cc43268db10f52) (w 0x149455984649367 0x1b92559c577073a 0x383e6b9808b1c1e 0xdc455980fb06ba)) (q (w 0x2cc4324864d1366 0xd7659886430aee 0x20fa4d9c48d0a51 0x119c5354e799626) (w 0xadc57d85291bc6 0x2cc42bb83d1073a 0x2c746b98b2914ce 0x26cc1ce4ed19c6e)))) (q (q (q (w 0x3ec07f8b209367 0x3a2c7684f0f9662 0x19346d889b31656 0x2cc42bb839d0c92) (w 0x1ea61ae8a670f52 0x1ea4768c48b0a51 0xd761ae8b31073a 0x1ea609f81430e41)) (q (w 0x3d3e4be810302f1 0xe741f98b0715f5 0x39c44a4f538aee 0x3d5e7a989329eab) (w 0x1c827adc45f17a5 0x226c07f81471aa6 0x20c41b88a891566 0x15dc26184e7160e))) (q (q (w 0x14c46b988811542 0x1924497864d123e 0xd741ce8f53124e 0x3d6e7ad8ea89513) (w 0x3d4c49888391512 0x3d5c1ae86490aee 0x335c4874a8986ba 0xe72544ca891ea7)) (q (w 0x1c727abc35d132e 0xd7455086490dea 0xcb45368a8c9ebb 0x255c77b4f73865e) (w 0x8b451a887f1132 0xf446b9868f1ee6 0x3bde30d85db0aee 0x2a7c260805f14f1))))))) (q (q (q (q (q (q (w 0x2a7e1ae84a5028e 0x3bdc48d8a3510fd 0x8b4261857707a2 0xe741ae84e71ee6) (w 0x383c3944ef79ae6 0x118c7ae8a9f1dee 0x2acc07280ff01ee 0x2a242bb8b0706e2)) (q (w 0x19341ae839d1542 0xd742bb8f5b0c92 0x3fc70789c488c7 0xe7458383711566) (w 0x2a8432686490aee 0xd742bb84631eb6 0x3cec3bf87b088c7 0x118c1a0834507fa))) (q (q (w 0xd742bb8a890bb6 0x1074741843e88c7 0x13944f58bd30842 0xd742bb839d08c6) (w 0x29ac461441d8c86 0x387404a850f08ee 0x2d0c48d8d73150a 0x139474e84e1164a)) (q (w 0x2a6c1ce83d11682 0x191c1ae85771666 0x39a210c41d0baa 0x35cc4c487cf0612) (w 0x109c3728b34887f 0x38c08b843f01e6 0x2c6452889870592 0x149432385390842)))) (q (q (q (w 0x2ccc4cc8b0706f6 0x139c20e84e509c2 0x10862bb839d06ba 0x89c0de808b1669) (w 0x28d41168b131636 0x14d479e86530aca 0xdc45a189990842 0x3a745838b2506f2)) (q (w 0x35cc5a085d51666 0x15dc261841d07a2 0xd741ce84e109ca 0x10fe226888a8843) (w 0x10ec25080f313b1 0x2cd42878ea91676 0x51c0a08145012a 0x35cc1ce8bd31eae))) (q (q (w 0x10841ae84a50aee 0x2fb2210c41d1666 0x5c44ec8cb1174e 0x266411686411626) (w 0x3cac5a182ff148a 0x130c27084e7164a 0x12942bb83d11ae6 0x2d041ce842106ba)) (q (w 0x3382226c41d1666 0x18fc6384463841a 0x222c22685290922 0x10841ae8b331d3a) (w 0x35cc20e80950a1e 0x2664433444d873a 0x10746b9817702ea 0x1136226835d028e))))) (q (q (q (q (w 0x2c1465f83b7173d 0x2f4c4cb8529096a 0x139421089eb0aee 0x11361ae839d089a) (w 0x2ccc1a4837b18bd 0x1384596841d0aee 0x113421084990a52 0x2cc21aec35d073a)) (q (w 0x30144f3441d8c92 0x1f0437d86b91796 0x107417f850d0e12 0x2ca471b84c31cca) (w 0x14ec5d644219ae6 0x108467a83f313a2 0x2ca458e8e15056e 0xd746b98b3114ce))) (q (q (w 0x10862bb83b5073a 0x1ac2226c0ff1c09 0x2d0c4618569128e 0x2c9428782b708ee) (w 0x2a6c59980950baa 0xe7434786490c8e 0x12d62bb83d11ae6 0x2acc2d3844d17e1)) (q (w 0x11361ae8aa10a76 0x3cf428782b7087d 0x2a6c74e80950baa 0x2744226443f9ae6) (w 0x15dc5838b2506e2 0x2732226c39d09c2 0x1ac60d381a105a6 0x8b425a843f089a)))) (q (q (q (w 0x108427084e71ee6 0x1086542839d1ae6 0x20fa226c6431661 0x1ec658984b582e2) (w 0x5dc2d3821d03e6 0x278c5f884b313a2 0x13843218b33164a 0x15dc1ce8421089a)) (q (w 0x47c243442186ba 0x394297817516e6 0x1ae453a8bcb0c06 0x197c3d787a30df6) (w 0x9647548467090a 0xadc20e850d1afa 0x15dc1ce868f163a 0x2cc4595842106ba))) (q (q (w 0x38546b98b2914ce 0x10841ce8b311da2 0x2ccc763839c890f 0x90411f83fc8a1b) (w 0xe747b98b2f1676 0x121c324850d0aee 0x1ac2286cd730842 0x3aa45cc845f186a)) (q (w 0xd746b9839d087e 0x10fe2868421090e 0x31f44048b991d51 0x121c1ae839d087e) (w 0x117e31f843f8842 0x3b02286ced10739 0xd74286868f9892 0x190c599450d873a)))))) (q (q (q (q (q (w 0x121c21f845f0a1a 0x26142d144218842 0xa43248d710206 0x39c0ba81770a7a) (w 0x10fe1ae81471ae6 0x2ccc20f896f1d51 0x10fc32484bb097a 0x10842bb841d028e)) (q (w 0x277c5578176887f 0x10f47148b2108bf 0x2a742b48de3164a 0x14ec6d88bad0b5e) (w 0x14941da82e10c9a 0xd742bb839d0986 0x2ca415b8a671662 0xedc515443d9ae6))) (q (q (w 0xe742428b0312de 0x299c598835d0aee 0x2c746be843d1d52 0x10fc2108e371656) (w 0xbd40fd818e887b 0x7ee1ae8d731886 0xa40fd80c119cd 0x51c073817502ee)) (q (w 0x10fc21e848786ba 0x10fe31f843d8842 0x10f421f84870899 0x37d419544218842) (w 0x2bec2248c20887b 0x10fe1ce8577164a 0x26cc596839917e1 0x5e40ba805b0a76)))) (q (q (q (w 0x3dc1ce848d06ba 0x10845988a67087e 0x11364d98420887f 0x11940ad802d0335) (w 0x5d402d84b11842 0x123407b8daf02f2 0x1136210844d073a 0x1082243c6f5087d)) (q (w 0x121c52d44b19b52 0x113404a850f0962 0x10fc2108daf1ae6 0x51478a8176890f) (w 0xa1407144b186ba 0x2cd2071c1170236 0x5d407981fb0962 0x121c0a380e71436))) (q (q (w 0x39e210843f089a 0x39c1ce8e8b0aed 0x2acc22f8f0e8237 0x46c4e7853b06e2) (w 0x39c2bb839d083a 0x7ee5338b3106ba 0x15dc4a2862f1649 0x39c1ae84e513d6)) (q (w 0x326430b441d873a 0x107c423859d169a 0x18fc2508bb10c5e 0x14a44cb81470282) (w 0x27ac6b986491676 0x39c1ae81fb09ca 0x27ac08d441f873a 0x107c1ce80e709ca))))) (q (q (q (q (w 0x28bc4f3411b83f6 0x3a417b888b1796 0x2545a682b70a1e 0x47c0a384430baa) (w 0x14a44cb8349160a 0x31f479e8c491676 0x27ac6b9811b1536 0x39c1ae81fb09ca)) (q (w 0x1c9a08dc41f073a 0x27b44b78bbb0c1a 0x2cec2948e5107fa 0x15dc20e841f1d3e) (w 0xd740fd84e513d6 0x34fa20ec39d01ce 0x107408d89b30d1e 0xe740fd84e513d6))) (q (q (w 0x2dc2073c35d01ce 0x1a5c499411b847e 0x34cc47941fb8d3a 0x24c21aec92d119a) (w 0x39ea1cec6970d32 0x39c3ea441d97aa 0x32e2210cd33083f 0x10fe073812705fe)) (q (w 0x166469982d91cf5 0x25543bd87510f6a 0x1a640018df312ee 0xb661c580e70b62) (w 0x33d220ec41d15f1 0xcfc27e444d9376 0xed442b4487867a 0xed61da8d448963)))) (q (q (q (w 0xa7227ec3f50a59 0x1ce2286c2b5035a 0x2c9c39c450f8102 0x15de0738a308a7b) (w 0x25722d1c1fb1271 0x3c3447e45d581ce 0x1a3e11c81708c5f 0x1ac645d83dd11d9)) (q (w 0x1d7c393c2cd1291 0x2d9a3e0cd370cc6 0x171461247d58716 0x215e19e8c8e908f) (w 0x246e465869d118d 0x251e478869d11d9 0x25766b1869f0549 0x261e491869d123d))) (q (q (w 0x262634e83e10fdd 0x168a4d9c489139d 0x6746fb439d873a 0x28ae0de8d088b47) (w 0x249a517c30b1cc1 0x3b742cb4a3187ba 0x28c251ac8cd118a 0x39c1e783cd0716)) (q (w 0x18be31789029463 0x96e77e825b1205 0x1f7607387dd1179 0x2d5a4aac0e712a9) (w 0x25543ab4a6781ce 0x98c11c87ce94d7 0x285c0fb8d1d1076 0x1c043dc4a85861a)))))))) (q (q (q (q (q (q (q (w 0x39c4a647018d7e 0x115e0738456929b 0x1472290c0e70a41 0x39c256451d81ce) (w 0x12ae07384aa895b 0x147a254c0e70951 0x39c28d451f81ce 0x116e073845a8a37)) (q (w 0x116222ec0e708b9 0x39c257445981ce 0xf2e07383ca895f 0xf1a1e6c0e70799) (w 0x39c1e743c781ce 0x2a260738b54879f 0x2d4a504c0e71411 0x39c5ba4a9b81ce))) (q (q (w 0x25e60738978953b 0x2faa54fc0e71715 0x39c4ad4ab381ce 0x1a56073869492b7) (w 0x2e023e4c0e70f91 0x39c4bb4b1b81ce 0x1f2e07387ca92ef 0x2c3258ec0e716f5)) (q (w 0x39c00b4b0d81ce 0x25660738958802f 0x1d02590c0e7185d 0x39c5ed474181ce) (w 0x2cae0738c2c9653 0x1bb2598c0e717c5 0x39c64446ed81ce 0x2cd60738d909667)))) (q (q (q (w 0x336a4afc0e712bd 0x39c4b94b4181ce 0x259e073896692e7 0x25425a1c0e718dd) (w 0x39c6f8495181ce 0x25ae073896a96a7 0x1f1a5aac0e71b6d 0x39c57547c781ce)) (q (w 0x1f1607387c495d7 0x38c25abc0e71971 0x39c6ad4b7381ce 0x2dee0738df296eb) (w 0x2f3a2c9c0e70b25 0x39c4c94b8181ce 0x2e2e0738eaa9327 0x33325ccc0e71d75))) (q (q (w 0x39c7694bb181ce 0x2f4e0738f20979f 0x9ea5eac0e71d45 0x39c204427b81ce) (w 0x2f6e0738f2e8813 0x32025f1c0e71e6d 0x39c7ac4beb81ce 0x30860738f6697db)) (q (w 0x3d12612c0e71875 0x39c6c54c2d81ce 0x30d60738de6985f 0x3d024b4c0e712d1) (w 0x39c7b54c3b81ce 0x2a607380a898bf 0x3cb2058c0e70161 0x39c58a4c6f81ce))))) (q (q (q (q (w 0x1f403f8b6881cf 0xe2c3c583cf07ae 0x49405b4b1586a6 0x24bc66a8936816f) (w 0x12b263ec6a10d36 0x3d242954c819482 0x27946ca4c898a5a 0x340a647cd051496)) (q (w 0x17cc2b3855d0356 0xd4c123821b041a 0x2c4c6828d948abb 0x1cbc3b7855d0482) (w 0x2afc3208921120e 0x32241e888c90caa 0x3226120832c8abb 0x2b7c6ca455d8aba))) (q (q (w 0x9045898d05065a 0x116a2aec55d00f6 0x135421f4c998e8a 0x157631f855c887f) (w 0x225a5abc12716ad 0x6fa65cc82d05fe 0x241a666c2270056 0x17a45d64cdb80f6)) (q (w 0xb2c41f45e987da 0x2f5c1134d09859e 0x142c46c4bd7844a 0x1a64435450b8716) (w 0xb3c1658d459dc6 0xc341658be49ab7 0x7bc5084d739af6 0x35ec6ec8d730596)))) (q (q (q (w 0x3ec38e4d7391c2 0x35f624f817901fe 0x132441986a511dd 0x3ec0bc4d8b89b6) (w 0x36c657789289b23 0x324c19782131b29 0x14b26dbc2c71c9a 0xeac2f24dd9968e)) (q (w 0xf8c3ab87830a3e 0x5d4096871c8757 0x214040871c87c7 0x379e4da851a9bc7) (w 0x37c634f847112ee 0x37ce07980f10e39 0x37d459182870d0d 0x24dc5bf8e25063a))) (q (q (w 0x1fb448984c31b16 0x23226c5c8110306 0x3974611892f0f86 0xc2888d7d11ba) (w 0x37de0bb8131113a 0xc540ae8ae31b29 0x362c6fb8ae38632 0x1c740bb80fd004a)) (q (w 0x20440c187ed1bc6 0x3a226c5c4a71be6 0x60c3f68d8b017e 0x362e2538df31022) (w 0x1cf6126873d1879 0x2040bb8061169d 0x20443f68df3169f 0x362c419817f0302)))))) (q (q (q (q (q (w 0x37de1648d949b17 0x383e1978e05859a 0x2b270acd8b02e9 0x1c7270ec117127a) (w 0x5e402d812d011a 0x60429b87ec9c53 0x362c70a8e291066 0x4b46f181789b17)) (q (w 0x2b8c7054de382ea 0x5dc4be871d004a 0x2b8e5938de30112 0x1bf26f1cb470a55) (w 0x1bf64aa895b0f6a 0xcbc18c82391b29 0x1bf270acc970656 0xb4c44e81c10006))) (q (q (w 0x22cc17b83150616 0x204444182b710c2 0x38bc25646fd926a 0xc4bb8a670ea2) (w 0x1c7408f889d0026 0x263446481771a46 0x1bf459180d31b7e 0x385447788611222)) (q (w 0x33d41b184e70152 0x13dc49b85db03f6 0x130c48984f5126a 0x362c47f8ae30a56) (w 0x244c295830111ba 0x1bf62338d8b11fe 0x198c4f2868f1b29 0xdde1bb8f4a931b)))) (q (q (q (w 0x2341dc8ebd0e39 0x35f458184850116 0x362c47f898d06ee 0x1bf449e85db15c6) (w 0x74c6f043779226 0x365438e824b065e 0x5a46a38315025a 0x31345978445175e)) (q (w 0x323c525891315f6 0x362c47f8377125e 0x92c5a3416995c6 0x36541208b128dfb) (w 0x292c0b485250dfa 0x362c47f8377125e 0x193458488dc82d3 0x36142ba86d50f4e))) (q (q (w 0xd8c43088b30bca 0x24dc34c891319ea 0x1c421bbc93509ee 0x8b4118832d05ee) (w 0x2a444182b706ee 0x1e8c3da898d126a 0x218445989550f06 0x33d41b184c30fda)) (q (w 0x13dc49b86991226 0xdde4648d8b11fe 0xc4388c6450151 0x1a641bb8003113a) (w 0x11341e88937125e 0x5a4294852d09ee 0x362c47f891315c6 0xc444e41699022))))) (q (q (q (q (w 0x352c3cd43778006 0x9dc2dd8629071a 0x33b433d84ad1762 0x18a617f81270f72) (w 0x1074494864118a9 0xddc4aa87830f6a 0x27441f783d10c8a 0x1384261866d0bb6)) (q (w 0x5f43f682230a52 0x244c40881691066 0x1e9a1f7cd8b11fe 0x178408384810a1a) (w 0x248436a84090cba 0x19b42ed88611166 0x1a5437d8935056e 0x12064aa87a30f06))) (q (q (w 0x38bc70c814f0959 0x9dc1a6835519de 0x2c2422d8c0308b2 0x244423b80e9153e) (w 0x19b441988611166 0x1d443a282b711de 0x25543da87a312ee 0xddc2408551152e)) (q (w 0xfbc49a80a91106 0x232429484c309c2 0x1fb4111842d07a2 0x20440b4883302fa) (w 0xfbe4898d8b11fe 0x3dcc17b8ae11c31 0x30042f2822d065a 0x1ed42ba85730c4e)))) (q (q (q (w 0x25544b4895b0f06 0x19b40b488611166 0x2a444182b706ee 0x124421d89351022) (w 0x10b41f78467127a 0x23fc48983d10446 0x20cc0be87ed1b16 0x17921f7c81102d2)) (q (w 0x654116871907aa 0x19f417b8303065a 0x15cc31386251802 0x256c3c187b50aea) (w 0xddc15b895512d2 0x244449a80a91106 0x18a21eac8611166 0x1d4435c87b5080a))) (q (q (w 0x25dc34a895514ce 0x227400182d9024e 0x1954165832b060e 0x2da409284ac8903) (w 0x11641a683551c5e 0x25dc3a2875108b6 0x36dc441837701d2 0xe7c27188ef0902)) (q (w 0xf542458b0511ba 0x14b429584670986 0x2184488891307de 0x5f43f68d8b11fe) (w 0x23240b488111066 0x12b409380b6824b 0x116c22c83551c5e 0x256c3a2875104ee))))))) (q (q (q (w 0xadc0748a9f12ee 0x2374477888306ee 0x139449a80a906c6 0x119c26189cf1366) (w 0x244c296852b1982 0x23fc43088b31222 0x5a441988111b16 0x134c2de83ac816f)) (q (w 0xcec20d806b071a 0x2e439b86a30dbe 0x11643cd879d06aa 0x15cc13b862b08b6) (w 0x25a44ad87450aea 0x3a454f897712aa 0x23744418377056e 0x124424289350152))) (q (q (w 0x10b4277852908ce 0x244c05b83d10446 0x23fc43088b31222 0x20cc0be87ed1b16) (w 0x49449b881102d2 0x3b1449b406b9192 0x244c34e8699126a 0x1fb40358d8b11fe)) (q (w 0x20440b4883302fa 0x365410c8a3880d7 0x308c589852d0dfa 0x24bc12683f91d66) (w 0x20cc0be87ed00d6 0x362c47f881102d2 0xd7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(1,516155),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,8296332496021207130562548075782162),(14,120406858768467),(24,12550848575),(25,70730646787499311175663754),(27,13208386729564038815782),(28,981886983818403975),(30,828755250638954631),(32,954875282531164297),(34,53198934853679317580349574),(36,8043618171440029876359),(39,9150431837357253959832),(42,30225912763214154443350056),(50,15906463915),(51,203543699298603833271004418297796624095009789440016390),(52,673463561658729272781293338635),(53,133051108442145),(54,819752444396953654),(55,139100570427568),(65,129204428611723),(67,792727004046827655),(72,9297861653862831333457),(74,117660227911766),(75,673463562802440916150167601159),(76,8855401009271242760281),(78,132506252140697),(79,114910240563337),(84,16644497536),(88,138555109597312),(98,129205234262192),(102,3166841946425577600608726120151796729356886022),(103,209530010094338696736556621852831749666599765115322385),(104,623996742093032377854448730280),(105,99516339609744),(109,203543699298603833271004403441911579062160335296380934),(112,56826155056903920744022156),(113,65289816381322892860866696),(115,4442347877523953975019148354519062),(119,1121521666642018508),(128,299612925157396176192720281617),(133,119860794843274),(141,93468891431057),(154,7896048723000072126550),(155,1094495670428213395),(156,810742502202146832),(157,8117553796212875042955),(168,14698340499),(169,16175112368),(171,9335169527060628930717),(173,121508115734677),(176,1026924631440097448),(177,121508719665298),(181,101166680875153),(183,74961665921321318558793817),(184,16711549097),(185,86321931640974),(195,19084608424911073897227272737965378333444705984738815713230877),(196,14020088509750865256508),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(212,194620672491619),(216,1324114368224616454),(221,74962293209725405503029415),(223,1035927981128999046),(228,2329668603827925542803029412029136331589442111276283396130),(232,1035927981263085710),(234,109962371203209),(235,8634125667475641434281),(245,72542449087924264672215152),(246,94911671576630870917136428),(253,138554572284025),(254,1053944578930204810),(260,1135033558256771143),(263,53199119393181497205833862),(266,62871669594184056575180936),(271,13651113095330339184727),(273,1026944424327389329),(301,138554573062273),(302,1121528813870096557),(303,8412557571359201657000),(307,1099011912359174291),(308,837769598330101906),(309,1089971177462849682),(310,6973707030560253272199),(311,1089973376620322962),(317,1427416492866838577283415079489924183959781408),(331,874016801191291753827765051447),(332,117660362104918),(337,9150666047630171045977),(338,1116991675178483832),(341,20771479616320841815933116225465679906),(348,16644972727),(349,12282208403),(350,247605237042488134778759692312),(351,96767426314379),(364,37783101309053563839307835),(365,1414163272303001642),(366,1414163272303001626),(367,1414163272302936090),(368,14429937811),(369,2616715597422667195450545198678042),(370,1139531664621748376),(371,12416393279),(373,100063612026934),(381,557138306461838821665126088838),(384,8412728729038313152669),(399,1139544860908757149),(401,18777373889420711654804180977653661713),(408,12617973809),(413,14794739153262386675778),(428,487301631484064890391735115939970007236679),(429,12027736546106405347334),(430,104581381609640741120475162),(439,1974329),(441,119311374540934),(443,133053121708095),(446,1117024664621359272),(448,1049431081818857606),(449,2332717292293872877564855278870554),(456,262466865186225991416331452422),(457,1139543212648366256),(462,138555110064257),(466,2535600816706752625042968336105510),(469,124524082295749764014538784),(473,129207784546474),(474,74962293182703810289180872),(478,2454451367623817491130021256298518),(482,8412566580757882339498),(483,1504246261309063238),(484,103915661402254),(485,1504246261309063182),(486,1504246261309030414),(487,1504245711217672206),(497,8928931279289554354290),(498,1080987620124197008),(500,9298167937122211668057),(504,1085492868750647441),(507,139104060121269),(511,15100256337),(512,123159598211216),(516,41875712504042078660114793303865016376),(518,309521584070553927758970847288),(523,12470404365078758055954),(524,282280555275775397087943393298),(525,12470512453668838203410),(526,114861530230040104836759632),(527,23287824446),(528,38689574245281106233901082),(529,990912328974688403),(531,73753441132047226266411154),(532,73148646149317537614151818),(542,1121521664158695559),(543,4612095886679368613917),(544,995412625906122888),(547,134706416558269),(550,8892357587952935305373),(552,80273879416966),(554,55617118538808251510825103),(555,1540279456911474758),(556,1540279456911474710),(557,1540279456911376406),(558,1540278906820018198),(559,15772434571),(561,8486353555953007591597),(579,1135030266232520905),(589,1117015867454570701),(591,10537255051),(593,819754099772031030),(595,1286283),(596,1558296054712647754),(597,1558296054712647706),(598,1558296054712582170),(599,1558295504352788506),(600,132505983885488),(602,1121521663621857452),(607,986403777450582091),(622,114852675792889122365546525),(634,1121521666642018461),(636,9335115476167445512380),(637,139104060383445),(638,123709555286161),(642,2596433184796258281169245700333590),(643,7140032177224344669734709418975264),(644,12987052816778052313120),(645,6774904233079173723743311811403790),(646,93696215596104448922165270),(647,8633733831765856927850),(653,12987084341976316444752),(654,12987084341976316444704),(655,12987084341976316379168),(656,12987084341976047943712),(657,2535600817008393658009086796701713),(665,194621209395299),(666,16242262243),(667,1228945),(668,15705358563),(669,1859799),(670,8633783371911648034922),(686,136905372737650),(695,1080987619922960528),(696,8633913979049419554951),(699,27717009467),(700,7627077366491404415415201427030088),(701,13282196222757367775272),(702,1414234198319259698),(705,9187564041576979701936),(706,9298280541963685331113),(707,8892380107599735521449),(708,1053944579802603662),(709,1080992019110232232),(710,1117020816129196200),(711,1117024664621293736),(713,63145347830456800377835441619514777626),(721,9298244509318174343337),(736,4237315833064222388369022851401518292576829506),(737,4103505916690493054526937070523963172245274690),(740,1117025214511497389),(745,1139547061408850093),(746,4722803382616404246560),(747,1135037413930541228),(748,1135039063399170220),(756,72846451650959024357851345),(768,76171477310752275358351477),(770,13651113095329869389874),(783,549957784193497929607120731413282958934050),(789,13724936101522781667380),(791,9298240005718076661856),(793,626472924366164552817562976456),(795,8265123232005697019962),(796,1117027414004367540),(797,133055739748507),(798,130307833077937),(812,63145794043468081231188187460934246448),(817,1417373),(818,1103485275215413400),(831,1008885488952279121),(839,2039977),(841,11812544679),(842,28992077886),(849,14351864145614343323654),(850,14698127502),(851,14499438098204019736582),(852,14315123789751604543522),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,1080983763846643793),(857,106390084321065885076029457),(858,3481969),(859,2842939),(860,3547451),(861,14020592919508079771708),(863,114852565094406981922807837),(864,16980050101),(865,3547409),(867,9298240006267967209642),(868,129758144512187),(870,126455918239846),(871,68915413320611902811881606),(872,3514649),(873,3547417),(874,9150675058121249792105),(875,3514653),(876,3547421),(877,14499591230488700059682),(878,262473513392650549699564290058),(880,14499591248083033849922),(881,9150639029324163661929),(882,1261707),(883,1751956332824813574),(885,3186987),(886,454634856505781752285016908601761049657410),(888,125356406612110),(889,9298276025712023183453),(890,1794187),(891,986406528444940442),(892,3449143),(893,3547447),(894,1085489020795486377),(895,139102985822269),(896,37783396492986988307562525),(900,14020088512500852293692),(901,3350845),(902,1035908187906162790),(903,3187043),(904,1499264),(905,3187015),(906,129205166981262),(907,3219795),(908,14942313105852063088706),(909,15052993570294320398402),(910,1089951383434608754),(912,1080944184179867760),(913,702641815480746012),(914,1080978823225868431),(915,1384601),(916,1116972981198831736),(917,3023183),(920,38688983890914605919617038),(921,3514703),(923,3187027),(924,1053922586415644778),(926,8892019777293851410572),(928,7708172398800220013494626989596701),(930,3514711),(933,3383643),(934,2332704912893443004169322554933270),(936,3514715),(938,114852565094406983399596124),(940,102815814008966),(941,9298249001915302977622),(942,13355924648408021327914),(943,124806650757288),(944,4612122917624927993888),(946,122408203798455938494070850),(949,1139528366153859158),(950,1026919682631073959),(951,3449191),(952,3481959),(953,284758551638698843234070356047),(955,2292179712603247737977171568050193),(956,3416427),(957,3481963),(958,8855419025868775497821),(959,14429593735),(960,222109000089699),(962,13208661483775924691042),(963,76170370064718250629636177),(964,1135030266030686301),(965,100949254004974105169363023),(966,1089950282312196177),(968,9335151511563211866284),(969,55616786497414924738887814),(970,8892393616199057277072),(976,2842959),(979,2535600817311215543840439949131810),(980,1080966725309087856),(984,136904499921068),(985,14429659281),(987,12349448349),(988,11585118278274758623261),(989,12282405021),(991,15101296729),(992,15234998425),(993,4169401060405654708286),(994,576493741612089370),(995,4722929496601989447742),(996,28186771518),(997,28455206974),(998,316947410474810426097557692478),(999,1026919683100868776),(1001,8855139796093801996316),(1002,109412398870107956041179215),(1006,614090803521236657895920746552),(1019,684627416971264024),(1036,38689574245281106435366974),(1052,9298249016208954138736),(1053,103366643810474),(1055,1026919682899542184),(1057,9150566931049000927325),(1059,1139543212648112304),(1061,981864992377716826),(1063,129205167063182),(1065,125903880405126),(1067,1008927827197239452),(1069,12987016787981905813536),(1071,5132063720829625326874743373750480),(1073,2454431560583041301546289728946210),(1075,7896026202252887867535),(1077,1135006073687965820),(1084,8929206002164486258781),(1094,9150593984536695742522),(1155,12322888959833724805134),(1165,136355549028430),(1181,100949475365906288218857546),(1182,125359158403281),(1183,9150621011627119288416),(1184,9150666047626010296409),(1185,3449209),(1186,1139544862318485724),(1187,1117024663614005338),(1188,1507497),(1189,13577312604388730871887),(1190,316949224343182217754622492704),(1191,100067437060150),(1192,36574286124865180886564896),(1193,9150566911255912357917),(1194,27717009470),(1195,13909362977973501091862),(1196,576493191252230170),(1197,4722911482202137542712),(1198,9150593965844059193473),(1199,4722803380417380991008),(1200,104576031414278396255363101),(1201,76171255918323485374070989),(1202,1139542659402465392),(1203,38689869460746876463071270),(1204,4722911475605067776056),(1205,4464634545523806371902),(1206,15200693644017212915768),(1207,1026940026280878283),(1208,139104060407925),(1209,4612194984016132833342),(1210,309521584070549424160954171448),(1211,28723642430),(1212,4722645736836559159318),(1213,10134642830),(1214,1204366),(1215,10268819591),(1216,16711647401),(1217,102266796662930),(1218,1094477525801844870),(1219,1117024664419311718),(1220,9150233649832362909775),(1221,139103926231197),(1223,139104596893867),(1224,9335137998015148269772),(1225,7708187196958688130282974519984208),(1226,1139531662541144204),(1227,1026944424864342170),(1228,15705268371),(1229,1121520012542247048),(1230,123709018415257),(1231,1974456),(1232,2028448957264014187371640995880978),(1233,9150548930945954291766),(1234,14429659278),(1235,14429667481),(1236,84672663699510),(1237,963850593868234838),(1238,1013428123927216264),(1239,1135030815786868892),(1240,819735406127923254),(1241,9335079445721964552407),(1242,3514721),(1243,3481935),(1244,16174735529),(1245,132506252411081),(1246,12617867407),(1247,113643749955257346237980728),(1248,3416379),(1249,2535600816705940855691743997435930),(1250,1134987379708313724),(1251,1008886590141939808),(1252,837749804301860922),(1253,837755852756664378),(1254,1135009373028253852),(1255,1139536065151606984),(1256,138554573168849),(1257,16980345005),(1258,9335137998015349260457),(1259,1139536065151590554),(1260,10067066958),(1261,1139543212648317098),(1262,131951059804241),(1263,129207784136843),(1264,7822338331537795268742),(1265,2040035),(1266,16711590045),(1267,11585073225236054728730),(1268,3383607),(1269,16980418780),(1270,9335065931624279081170),(1271,3449175),(1272,3383639),(1273,3088727),(1274,819735405792378934),(1275,100615582810248),(1276,2810191),(1277,1540269),(1278,2072749),(1279,1139536064883155144),(1280,9150593984536427307062),(1281,2892119),(1282,3416445),(1283,963874235985084474),(1284,12987016787981636993041),(1285,1008905283852796000),(1286,138550546145404),(1287,103366643810477),(1288,963869287847886934),(1289,14315123807345938333762),(1290,1058466323049701515),(1291,16980418748),(1292,10336018579),(1293,12550611091),(1294,139100771729562),(1295,1058470171877269642),(1296,120409073827982),(1297,102814740168794),(1298,129205167063206),(1299,10335993995),(1300,12550586507),(1301,127005405356167),(1302,16174776504),(1303,1532061),(1304,827016490425324027076103684110),(1305,1139542662825058485),(1306,109417084915129649931599914),(1307,14698070163),(1309,3383631),(1310,2892111),(1311,15100256345),(1312,3416411),(1313,2842967),(1314,37783101309053563100954672),(1315,138555109933185),(1316,136355549806721),(1317,16174653597),(1318,16980517037),(1319,1135039057694302232),(1320,995414277253963912),(1321,123707340300424),(1322,954867036932235413),(1323,8486484121853924925523),(1324,13208413754460270542886),(1325,80273610948686),(1326,8634085096041432768608),(1327,9150670557827942449320),(1328,9298240006262598221958),(1329,132505715417264),(1330,139100771532943),(1331,4722780864068645797914),(1332,3383659),(1333,23690477630),(1334,1116994424628682904),(1335,3449203),(1336,16175136941),(1337,13872496542762679066649),(1338,3383667),(1339,76171219020309195453202601),(1340,1053962723422060682),(1341,8892123369431062618246),(1342,11812520075),(1343,139104597278907),(1344,16710811702),(1345,9799065616),(1346,1139544312159625388),(1347,10335936647),(1348,4722803382616941117472),(1349,14429692051),(1350,9298010295746184970396),(1351,9335169527061367193780),(1352,13651108582383788974135),(1353,8929287095548503801968),(1354,103367622207080622914215958),(1355,7651246166),(1356,102816753819802),(1357,4612231017210124419128),(1358,299615645461932312132019552281),(1359,38690090731581227435180057),(1360,14698602643),(1361,11437733504907179655223),(1362,7896039728446677811286),(1363,14429569159),(1364,2028448957264014187361744988487686),(1365,100949475365906288218857486),(1366,2535600816705940878209742134288410),(1367,129207784038539),(1368,3416435),(1369,38690238436154151035953181),(1370,8053899350),(1371,1134973634403524686),(1372,1135043453391888462),(1373,136905438937174),(1374,16711041110),(1375,8053997654),(1376,7651115062),(1377,309519165923766788373264859153),(1378,9298240006267967250602),(1379,13651153631026661179442),(1380,1008926723457204320),(1381,316949223900415307494430392345),(1382,1053944579265749130),(1383,11208343687),(1384,1859767),(1385,1053944578527314058),(1386,9298244482926741102748),(1387,1532043),(1388,1261591),(1389,16711647413),(1390,990912328639144083),(1391,12684992654),(1394,76171219011303095710089382),(1395,11409891470),(1396,16242229475),(1397,4612231017210392854588),(1398,1053944578527420558),(1399,15771943051),(1400,9335169527061367455961),(1401,11437733460926311882774),(1402,842258351731556380),(1403,15503540393),(1404,13577366650333239574576),(1405,1085492869623152855),(1406,1094503367077224661),(1407,986391134543888539),(1408,74962293209726508034818248),(1409,1026944424662982860),(1410,1121521666642092236),(1411,1026944424931451080),(1412,113643749955257344492765209),(1413,14698004619),(1414,38690090862199362336251929),(1415,1914089222441615402),(1416,9150418326558371807384),(1417,1482928),(1418,454635022720153215127120197213664087130129),(1419,15200693639618629337136),(1420,123709555024025),(1421,27918336062),(1422,35063091961364546388115530),(1423,15100223569),(1424,846853145309220565352855535686),(1425,1116996073896181912),(1426,1085492869623087313),(1427,10537279627),(1428,12322888955985366491143),(1429,1504253408134668358),(1430,15101264077),(1431,1117016417008984216),(1432,12618563858742213533766),(1433,846849518089030855946956030024),(1434,100954161410866409458188302),(1435,80273946493006),(1436,1507501),(1437,15101296841),(1438,139103322202313),(1439,1540153),(1440,12765561280206010277917),(1441,4722888963654916128830),(1442,139104328573109),(1443,1085489020795486384),(1444,316941969755201819257287737366),(1445,127005405331591),(1446,1139544861244612796),(1447,1187979),(1448,123709823754385),(1449,36574175471427282584936465),(1450,100953939833753197487767566),(1451,27808651491857247890653213),(1452,1163291),(1453,693282995252667918627511648273),(1454,2028466290842674116885172300431366),(1455,1053963273782313164),(1456,120409141239986),(1457,132506990739625),(1458,9298244509318241714380),(1459,13356005721448725102666),(1460,2028466291749516060052333485178886),(1461,316941969902780279295553617942),(1462,1026944424662892697),(1463,132502963167313),(1464,96768433021074),(1465,37783101309046415067316241),(1466,4464548965584470523936),(1467,76171182140359338062487722),(1468,9335151511563212128465),(1469,233104854622267),(1470,13577348635934797389872),(1471,16980050077),(1472,4612194984014522073136),(1473,9335151511563212128460),(1474,102816686415900),(1475,12013748371),(1476,118207634554904),(1477,38689205305889983759122461),(1478,1139536065151566024),(1479,76473524289237686672859340),(1480,10336018567),(1481,1441849),(1482,15637807273),(1483,16174940329),(1484,38689869460746876731506730),(1485,13208413754460270772294),(1486,129207784661131),(1487,1139547611231781084),(1488,1058469622188753101),(1489,129208119943337),(1490,16617114724944771795730637837180223498),(1491,11812397191),(1492,76473450448211049077776560),(1493,1139544312226996437),(1494,1062978719844090060),(1496,576493741612023834),(1497,15101239504),(1498,102816283861146),(1499,12550815901),(1500,16175169705),(1501,9335151508814030446797),(1502,11611119761),(1503,1228939),(1504,132506923581613),(1505,8117522241875204046988),(1506,123708816728209),(1507,1116995522328051832),(1508,309520072839564486373655674928),(1509,11437499272096421175318),(1510,1228815),(1511,188022327369750),(1512,120960976576539),(1513,871584749912845593437014818848),(1514,4722884429816101527578),(1515,1049465169229775018),(1516,1058470171877408877),(1517,38690090848697359949873208),(1518,57491443542417847953778846112267059206),(1519,227808473316528056540720521230),(1520,227808473537925018619830550550),(1521,38690238436166247341850686),(1522,8929070911221921120426),(1523,8634116660276386693289),(1524,9150521906047507890285),(1525,2596457950851410630761257678528574),(1526,5111781311527983705351631355232316),(1527,1139513521605910652),(1528,9298240006267967611082),(1529,132506252288153),(1530,12618009843415447429145),(1531,7464508634274631352189177108955216),(1532,837768498281513018),(1533,2028466291749552967052931537059858),(1534,297137346941367964621597106216),(1535,9335137998015014060236),(1536,2535581007851665260734022372622370),(1537,15200662114420969373776),(1538,221207),(1539,15385161086953331720252),(1540,100615448510550),(1541,16174768301),(1542,111225787599529900205940815),(1543,1085496718383251629),(1544,1139543212648267957),(1545,11585406521845049909274),(1546,103366642786331),(1547,12617965721),(1548,1062978719844114637),(1549,113652604392412726822567977),(1550,139102986346675),(1551,16979984541),(1552,846820508149126327687409426454),(1553,16174776465),(1554,12322861933837510909966),(1555,103375480398456633684475911),(1556,127005405561001),(1557,499769),(1558,41210936217145906969877612866856222776),(1559,106390195055573522660458525),(1560,9298140877039728304144),(1561,129207382007947),(1562,7140032177226632102037444595818528),(1563,16979828793),(1564,916177787583101432530488442964),(1565,594258372572334214981888966718),(1566,16174743697),(1567,9150292205975515480184),(1568,139100771664026),(1569,1089975025887764626),(1570,8929066404872709161106),(1571,8929215044004330766538),(1572,8929282601297611768013),(1573,15101198425),(1574,1085492869623152852),(1575,103367400792108542938767439),(1576,13577366650333038387277),(1577,13577366650333038239821),(1579,9298244509318174605513),(1580,1139543212648308937),(1581,47153715432770366409023521),(1582,73148646153823890047664332),(1583,188030850195478),(1584,1261583),(1585,12987070831177098764368),(1586,16711549081),(1587,8892389116998885998797),(1588,1139539913509396685),(1589,128655344214185),(1590,139103322202328),(1591,38689795628726339617931296),(1592,599231896087867832412541731028),(1593,1228827),(1594,1022419932166848682),(1595,130306826453197),(1596,14020520861914041778236),(1597,100065759191064),(1598,1121529356780191841),(1599,123709555286215),(1600,1878051628255887386),(1601,810742502202212376),(1602,1121523865061097589),(1603,1053941280395296874),(1604,1974460),(1605,626472622208501129055070486728),(1606,1878064824006098994),(1608,767558189680284468151704805398),(1609,16711647415),(1610,16711647385),(1611,12349513885),(1612,1932092624492609558),(1613,16174940333),(1614,132506990731433),(1615,1094477525197996179),(1616,11812544665),(1617,111829881547431942942285874),(1618,7379494858986439647366),(1619,1026919682631098536),(1620,13355924648406880313355),(1621,15200693644017212915800),(1622,3039575),(1623,9335169527061703000269),(1624,98967590600782),(1625,12618090910408166268950),(1626,12618090910408166268998),(1627,309521584070549423609587621913),(1628,8486340029207381065789),(1629,123709756670157),(1630,972892429752672403),(1631,75264561522086766345658570),(1632,1139547610225058000),(1633,139103322202320),(1634,1139547609687883957),(1635,1139547610761625781),(1636,1139544311153000629),(1637,1139544312226742453),(1638,8486322025807008301223),(1639,2332704912893443004169322554933273),(1640,16443211957),(1641,9335151511563211866289),(1642,16980582641),(1643,1974501),(1644,108211921663782136115421254),(1645,12323069112615382417487),(1646,57128644878783260614418486),(1647,819741454247182390),(1648,1035929631336038570),(1649,121510666264714),(1650,1008926170479853643),(1651,129205167079578),(1652,94018647244934),(1653,11141259406),(1654,114852675792881974466011165),(1655,2535600816102142132265419658395682),(1656,14020088508100255383581),(1657,1058448728715903115),(1658,1026944424931295389),(1659,851283146058317978),(1660,102816485294234),(1661,1117015863091470423),(1662,13651153631026661310546),(1663,819733753773039670),(1664,120409073991837),(1665,16174629030),(1666,16712081577),(1667,11342651537),(1668,1121521663957401772),(1669,11812520081),(1670,16174629009),(1671,129205234262170),(1672,132502762373262),(1673,120409074057386),(1674,1035927981263011974),(1675,8671005642622873198726),(1676,9335151508263737630897),(1677,120960977617043),(1678,139100771729578),(1679,1053944579198648486),(1680,132502292406414),(1681,12550643854),(1682,100065893335056),(1683,614092012594657280801826586802),(1684,12550586515),(1685,1085466478055358632),(1686,1094478076094881962),(1687,842273196279382070),(1688,1058470171877130378),(1689,12765628834750780792858),(1690,12617949337),(1691,12147990681),(1692,1094478076094660755),(1693,819708464468508697),(1694,11812519979),(1695,76473708765682324488282265),(1696,19109680895795185690677187267669344262),(1697,103366643761299),(1698,9298239976027773534337),(1699,66498447057536491931697290),(1700,11811512359),(1702,614092012926716688527107997874),(1703,11409670183),(1704,98416425296010),(1705,1089973926375932043),(1706,8265109701964690702432),(1707,98416425255046),(1708,114852675792886373519163437),(1709,9298280541410641150081),(1710,67707889381477186628796509),(1711,564568365803622983227350941789),(1712,111829918476942290041921591),(1713,1008905284121591904),(1714,129204025663563),(1715,11437499272096421175334),(1716,123152886276113),(1717,8929305058264664907793),(1718,12550799499),(1719,84122774093878),(1720,963870386017198219),(1721,616567287472254798710210265174),(1722,1089992620221554834),(1723,8264830478787793731680),(1724,11585118260682304167978),(1725,139100771778736),(1727,13651113095330943262770),(1728,38689574240771459292577806),(1729,12322906976431257542726),(1730,111225898279992691517685777),(1731,1058469622188712090),(1732,12550643862),(1733,133048558166049),(1734,11812552719),(1735,12322934001327489499150),(1736,14429610126),(1737,133052786163728),(1738,1089970077414260850),(1739,125356406612103),(1740,1089970077749624946),(1741,2535581007247460636867287574519822),(1742,6863008530825745580095),(1743,9298244509318241452204),(1744,6863008549519725232191),(1745,837769596048105535),(1746,47153494062834282639663137),(1747,1228935),(1748,1253511),(1749,981886985562701887),(1750,702645114417979425),(1751,14698094739),(1752,1089962378617831530),(1753,12684992647),(1754,71333338764784021524627473),(1756,13208332681419566997542),(1757,842264949606695046),(1758,102814606057614),(1759,12147900559),(1760,12282183833),(1761,14429921343),(1762,132502762340498),(1763,102816753819818),(1764,118209983070266),(1765,12416532649),(1766,76473487157030168680571050),(1767,837764649587949706),(1768,1896078671618916402),(1769,1139547061341700269),(1770,139103993348269),(1771,102815948292238),(1772,1085491220087177392),(1773,1134992874514653275),(1774,1008891537675518010),(1775,6641602578040726118458),(1777,1085491219818741936),(1778,9150287705671201398812),(1779,15827882929327587393616),(1780,846763051541749900),(1781,8892375604000980631728),(1782,1035926881885814886),(1783,1139544862318485692),(1784,4464548965584940433470),(1785,1089955232597753970),(1786,1121521663957368967),(1787,8929057392175762055282),(1788,1417387),(1789,16175112400),(1790,11812577446),(1791,7505115550093248009750285254524978),(1792,1139547610761887925),(1793,6899847980176555196550),(1794,1089972826193207410),(1795,139104463233197),(1796,1121528813669064924),(1797,1540241),(1798,1135026963334570077),(1799,1089967878390882418),(1800,12214452287),(1801,1067478468093370536),(1803,9298248963432396005392),(1804,63143441566232495411131400889119375420),(1805,9150688561780017922200),(1806,4624936612328326437093035213947016),(1807,9298172442927037055132),(1808,12550865077),(1809,9335174031207529062573),(1810,16979959953),(1811,53199082445646305766228104),(1813,240188176162233725026115518486),(1814,6789199049178161004692),(1815,2028466291749516073564784185065478),(1817,76473561182700542774050987),(1818,9150422813659485626426),(1820,8412557568058988847247),(1821,122408351372412926619615298),(1822,1053969871657287846),(1823,12550561934),(1824,129207784521915),(1825,1058448726903865479),(1826,8670951592830543413382),(1827,11409866887),(1828,1117015867252736089),(1829,7895913608963064643670),(1831,1499305),(1832,131955691233424),(1833,120407731691654),(1834,9298212923638247186507),(1835,963853889651286094),(1836,1135039612953878697),(1837,8634085150470546735193),(1838,8929233021562488823895),(1839,16980050093),(1840,12617998493),(1841,9335079424828491792552),(1843,15637749902),(1844,1121524962492252266),(1845,6862873421734660751393),(1846,846779544618852486),(1847,136901748301977),(1848,1085467577835462710),(1849,1026944424796725402),(1850,1026944424528707788),(1851,8412728729038447386839),(1852,125356138135720),(1853,14020088508102268911676),(1854,10268844167),(1855,1067455927836582058),(1856,123315045737123898500644930),(1857,626470808303217832652583919825),(1858,123617129618052973334986786),(1859,10537345171),(1860,1261713),(1862,1914089222441812010),(1863,13872496542763753201720),(1864,20106601885204116591857456178595725346),(1865,7707845544853093525944491200749654),(1866,963850594203811926),(1867,1085485170021507158),(1868,8412728726288996737169),(1869,1026944420635943057),(1871,1026944424863801489),(1872,963874235381686358),(1874,1139543209359646889),(1875,1139543209359573161),(1878,108211921663782136048042022),(1879,9187564041576979726537),(1880,1139543212648169648),(1881,132506252443793),(1882,963867638647095382),(1883,129206173704365),(1884,684613669787197518),(1887,9335119983615363580048),(1888,1121521666642116812),(1889,1121521666642116753),(1890,1139547610225057937),(1892,123708548259985),(1893,1139528365952344150),(1894,5132063719016052093979966962327752),(1895,76171219020335034714685611),(1898,3288653839),(1899,95119165497486),(1900,102815948218510),(1901,1693423836756484184),(1902,1080992561818869838),(1903,68916778546300497022845068),(1904,810742502202245148),(1905,1080962878159519856),(1906,111829881506892948957519927),(1907,8633783376859517468778),(1908,9298244509318241558704),(1909,9298212975316300472413),(1910,98416626581638),(1911,1026919682966642856),(1912,1049464069583937707),(1913,16980041909),(1914,1053910490579599466),(1916,139103456174248),(1917,1139544862251368629),(1918,138554572284001),(1919,16980025497),(1920,12550774929),(1921,981883686357368922),(1922,8855473044873370263623),(1923,1116976276981882958),(1924,9150422813660022513722),(1925,1089950282312065105),(1928,7895891089862395871265),(1929,54408008319310178454085665),(1931,9298275991627162722397),(1932,1134992874514653262),(1933,16711491729),(1934,9298239962829606887517),(1935,9298122867041077305433),(1937,702645111263707169),(1938,76170370100764090078830625),(1939,128453091209501157257248785),(1940,8855139800492855271457),(1944,8633927499195157258346),(1945,2596428235152164041323519588573198),(1946,7896044216647773003834),(1948,7895909108658951888924),(1949,14698029195),(1951,594258372572194600644392763425),(1953,8043618171440365453455),(1955,8264848490437457002592),(1957,74962256266689966742110352),(1958,9150548933144977547322),(1959,963870386017124486),(1960,8043618171438351753274),(1961,1876080),(1962,125908779761722),(1967,1089975026223218802),(1968,1026944424058912921),(1969,1085492869623152793),(1970,8486484108109022879815),(1972,100949475365900790123339790),(1974,8486484144393913065499),(1975,8265105217604838694970),(1976,8486466127797655748697),(1977,76171477058551796005568664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457317 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2db41dd82410be9 0x23fc489852d0a56 0xbea05bc06b1b16 0x344205cc11901e6) (w 0x5a66f981258116 0x5a40bc809f022d 0x3814123832d041a 0x14a42248b190172)) (q (w 0x2dc1fc8b250926 0x1ac6c588ff1226 0x10c46778968816f 0x135425584670cf6) (w 0x22cc4778e1f1c32 0xab46c588ff10c2 0x25dc3a889371066 0x24d434e89550f6a))) (q (q (w 0xb9c05b892f05a2 0x36a438e411780d6 0x1f1412881171b5e 0x1a7416288831ca2) (w 0x24bc03582d1126a 0x5d402d811f016e 0x227418c82f702f2 0x5a618d819d1ebe)) (q (w 0x220c3e28251022d 0xb4449a869d058a 0x2c1c05b892f00d6 0x244c5d9899d0a56) (w 0x45e0358d8b11fe 0x3a7c11184491c39 0x227408b809f02d2 0x84c7af82190636)))) (q (q (q (w 0x1ac48982f70632 0x362c47f8179033a 0x45e4fd8175023e 0x27f449b841d1b61) (w 0x1e0c3da829d0356 0xf4434a89550df6 0x44c294852d0986 0x1a7408b80e51be6)) (q (w 0xb141688883126a 0x362c47f82ad05ce 0x2ce405b892f00d6 0x45e0a18cf28227) (w 0x19f40b4c9550f69 0xa7415a86dd0402 0xb74128822b0356 0x244437d86b905be))) (q (q (w 0xddc44180e510c2 0x24bc34e804701ea 0x1ac6f98937016e 0x23bc26a86950b22) (w 0x4bc03081451066 0x2274372811f00b6 0x310c1bb82f7022e 0x44c702832b01e2)) (q (w 0x2dc497869d01ea 0x11e0358df3126e 0xf443da8c790a55 0x45e5c085b112aa) (w 0x8b449b80471252 0x381419582f7065e 0xddc6c588ff0226 0x24bc34e806b01ea))))) (q (q (q (q (w 0xc5c6cc4047816e 0xcac1978935008e 0x1ac07881131c0a 0x58c05080b8808f) (w 0x14a42968b1914a2 0xcbc07880470932 0x1ac0898e050656 0x2942023cd8b11fe)) (q (w 0x14a42968b19013e 0x4540118ca48143 0x45205bcd950512 0x2dc0cf81db14aa) (w 0x5d405084970926 0xcbc195804702f2 0x362c47f81131c0a 0x2c15f404780d6))) (q (q (w 0x2864aa8b1680d7 0xd8205bc1f715cd 0x2c207ac4650c9a 0x31f449a41138c8a) (w 0x80c35741638d3e 0x8663d083ca8403 0x30c53c42bf895e 0x27cc58441498292)) (q (w 0x3452162ca950c36 0x375c00642dd83ee 0x12a217dc1f515ce 0x30921b0c73f1482) (w 0xeb61ef851f147a 0x27e462743d58d22 0x6f46dd43ef920e 0x112630d8b08885b)))) (q (q (q (w 0x12ba240c40f14cd 0xa0c3434491881e 0x16f60f48b6889c3 0x18a600680090d9d) (w 0x2f92367c76f0f09 0x333411246dd9b8e 0x1e1612c889a8dbf 0x35323cdc7511a65)) (q (w 0x14aa3cec61715a2 0x13cc65747a189e6 0x27ce27b8528931b 0x19aa4fcc4fd1719) (w 0x26ec5c64a3986f2 0x2b4602586a294ab 0x2b4a570c40f0955 0x103c22e4ae380f6))) (q (q (w 0x13e62e284f8962f 0x2e362d283af1759 0x1e0a507c237141d 0x15625d7c5e712aa) (w 0x23321a8c53306a2 0x7cc76b4bb38d32 0x31e63a2845c98ab 0xf2a63ec1690cf1)) (q (w 0x323458d450b8a16 0xcba647c40f191b 0x7dc120883b078a 0x32be09f8e94878b) (w 0x30a42b08c0f1421 0x15860fb8e97044a 0x303e0be8d351001 0x2c2666cca102c1)))))) (q (q (q (q (q (w 0xcbc16388df0d2e 0x254765824d11c2 0x3acc37e852c8163 0x20040bf88d107f2) (w 0xc2c5088823059a 0x3c046118b13065e 0x3aca058c0b1049a 0x2a2163c3f91bb2)) (q (w 0xa3c47086991502 0x236c04a8ecb0dfb 0x8fc58940b18162 0x26ac04280a299e7) (w 0x3a240a1813f00f2 0x20040bf88d1165e 0xc2c16681df1046 0x9240b8832d065e))) (q (q (w 0x2c47808cf31422 0x2c3e58787ca8163 0x60441181731c95 0x2c44688f110fbe) (w 0x25418582f282e7 0x26ac02d805d1b82 0x6044118e8702e6 0x2c44688f110fbe)) (q (w 0x27dc0ac8c1680bb 0x5e40988023012a 0x208c02e80f302ea 0x1f7c46881811e22) (w 0x2a1c691405d8162 0x1a7475a41738262 0x27de46f80a91422 0xcb41958c930586)))) (q (q (q (w 0x208c0b980950f76 0x1f7c6d4880102fa 0xb0c13647bb8162 0x30240bc87bb1d42) (w 0x5f44118173012a 0x1f7c0028da91002 0xc7437e41738162 0x294c400817d1046)) (q (w 0x236c02e80b10fbe 0xb0c19781db1372 0x19141ce811284db 0x208c0be8801013a) (w 0x1f7c1368ea10ed6 0x27da02ec05d0162 0xcac64982c30582 0x2f9202ec05d065a))) (q (q (w 0xb2c5088eef1c46 0x1a7434c88df11c2 0x2760ec809511aa 0x5f4411813105e5) (w 0xb4416588011dde 0x25405887df11aa 0xcb419581d900ba 0x26ac0a182f28227)) (q (w 0x3bbc04a81731436 0x76402e88d51646 0x44e089832d0656 0x4d40ba80d30205) (w 0x44c1648c0f1046 0x5cc05887df0656 0x3282089c05d012a 0x28440be8801140e))))) (q (q (q (q (w 0xc2c18383091046 0x17404a82d50226 0x3d8a02ec0b10fbe 0x1472058cbf319ea) (w 0x26c76f41138992 0x4d62c085f68137 0x7bc18482331075 0xb6016835e82e7)) (q (w 0x9b618383091421 0x31f2160c77b0f95 0x312161c5b10d32 0x9aa37ec21b042e) (w 0xfac28f426b8192 0x3a7c76489ce8ed7 0x20061ee85208f77 0x14da4dcc4cb0959))) (q (q (w 0xc345b049f781ca 0x136c26588e1119e 0x5e4657817494a7 0x25414e80e51452) (w 0x21ce3e486f910e6 0x25416a8a070655 0x21ce43982ad065e 0xc346b9809d0655)) (q (w 0x1a6434e88e111be 0xc404a409d812a 0x27401888729813 0x175204ec0950bf6) (w 0x1a8402e829914a6 0x27f45a28aa490e7 0x21ca529c32b065a 0x28bc411487387d6)))) (q (q (q (w 0x25470587df10e6 0x5a474948739812 0x1a84439830d11c2 0x5a660488d9012a) (w 0x2d4457e8b3b0691 0x237c2b4897290e7 0x130c295817107a2 0x1a644aa87b51cf6)) (q (w 0x281c186826d11c2 0x235c46c82d505ee 0x302404a88dd0c8e 0x2a960b488d1013a) (w 0xf4413384270a55 0x23847778b81050e 0xbc417781d9045a 0xa64195832d14a6))) (q (q (w 0x30240b488d1154a 0x27446e86470a72 0x2542ed88d511b2 0xbbc503832e813b) (w 0x2a14363861318ea 0x5cc0fb85db05aa 0x2ba20b4c095013a 0xc3413686c71746)) (q (w 0xbba133c17303ee 0x7dc0b482670532 0x27604a85db013a 0x281c5088d431b7d) (w 0x1c540b982250472 0x6ac04a82d503ee 0x2dcc45c409d813a 0x294c3ef822d11c2))))))) (q (q (q (q (q (q (w 0x23642ed8e0b065a 0x5a604a809d1812 0x9b416a8a0702e1 0xc8a133c09502d2) (w 0x15a45be8973045e 0x191c43988d70fbe 0x13543ad8627119e 0x19e426e88d10986)) (q (w 0x1ad43da8e931cf6 0x237c60487cb12aa 0x70434c85b104ce 0xc2c13688e11046) (w 0x23640b482f7061a 0x229442288d3013a 0x35fa04ec09511aa 0x18d43c841698c32))) (q (q (w 0x4fc67341c18346 0xa660fb89da84cf 0xcb2178c3f7151d 0x236c1208323861a) (w 0x37aa213c095013a 0x13764e784ef0afe 0x8a42b283710059 0xb62c081b7026a)) (q (w 0x17ac29cc26d1075 0x184e04e88db012a 0x339c06384b315b9 0x2abc13f89ab0732) (w 0x213c512883b0056 0x169c1d985ad0bda 0x90446d427f83ee 0x9fc2fb4635813a)))) (q (q (q (w 0x18d46148a110c26 0x2545e081f70b4e 0x367a13fc09d11b6 0x2dc2309c5f31cfe) (w 0x9b4196475b827e 0x236c1208c29012a 0x25544b647df813a 0x168c5898a10908b)) (q (w 0x9fc3ef81ef0c6a 0x109c04e88db012a 0x9fc32a865284ff 0x238639989768fbf) (w 0x1614684826d0651 0x90446a81f703de 0x25b40b886de92db 0x2543ef88df0482))) (q (q (w 0x9fc213809d11b6 0x67c31a853884ff 0x27446d8ae90ac2 0x25413f853503ee) (w 0x14e61c58b0e84ff 0xb545038b9504d9 0x191c068426d812a 0x20ec0f08d0903ee)) (q (w 0x23541208a2d141e 0x25413f809d11b6 0x1752136c26d084e 0x3b3c30945618992) (w 0x339c6b689848c27 0x894113802b0eb6 0x109c136861303ee 0x18d404e88db04fe))))) (q (q (q (q (w 0xe2c2574095812a 0x21d4438887f081e 0x3224440409d9106 0x3a9a136c8850d3a) (w 0xc6c251827f861a 0x221c13683171ce2 0x221434e86971102 0xc018886c84db)) (q (w 0x11a4237871a884f 0xba45d8886c8c6b 0x1d6e08f82f703ca 0x3bba3efc8e10f15) (w 0x25b6196832b03b2 0xc540826d1511 0x354c32381d09357 0x280c65949db83ea))) (q (q (w 0x1752503c4730a42 0x26e2507c69b09b6 0x107c04e49b9824e 0x19344ef826d012a) (w 0x7442b186470c82 0x47c0a280610456 0x21b4001817702f2 0x28a220fc97d13ea)) (q (w 0x27d420f8d2f13b6 0x2e04443441f92fa 0x109c38a8b4510fe 0x1a645d849db9102) (w 0xb92512c11f05fe 0x2894443831709ca 0x22044ed886d029a 0x7946cb8241129e)))) (q (q (q (w 0xbc5d3822b045a 0x1c002887b01e6 0x5e440d8177083e 0xb2c360888685cb) (w 0x179220fc26d0d32 0x1e0c5aa83cb1aca 0x107c4bb89550e66 0x253c11984a31102)) (q (w 0x8b410e82390482 0x50443a807b10e2 0x109c046808b13ea 0x1d04441441f85ca) (w 0x338418d8647110e 0x2c4c3ad8dcb107e 0x1ed435c832d065e 0x25dc4aa86950ea2))) (q (q (w 0x21b440d842710f6 0x27d409f814110ea 0x107c172808d0116 0x19042318d088d83) (w 0x21ec136832d065e 0x1d6e30d8ab288c7 0x14ac59d8ebf15e1 0x2745a084c30a52)) (q (w 0x27643a8883081e 0x107e20f84630d81 0x220c04e8a431529 0x27609384a5110a) (w 0xd4c360cc9912ed 0x103c3ad8886929f 0x21f43238883013a 0x22142138871129e)))))) (q (q (q (q (q (w 0x2bac441409d84da 0xbfc4a7887d0c8e 0x265c26184e5110e 0x21c443d809d10ea) (w 0x22140ba80e5084e 0x1ccc5aa409d84da 0x14e42d789771b6a 0x87443f899910ea)) (q (w 0x21b417a8ce703ca 0x21c413689a3013a 0x2243eb807b1036 0x35bc3fc8d57084e) (w 0x107c0ba80fb012a 0xb94046808b13ea 0x21d41c58b98813b 0x87443f899908c6))) (q (q (w 0x21c417a8ce703ca 0x27d40ba8d57084e 0x1d6e441808d0116 0x25dc483806d08c5) (w 0x109c3a18745136e 0x26dc5bd406d90e2 0xfcc44383cd1102 0x21d42728b0707a2)) (q (w 0x119c20785290a5a 0x21b4036845b08ba 0x220c43e83530eb6 0x25404e863f0c82) (w 0x21ec0ba80e501f6 0x22c4fa807b10e2 0x1b620f82e5011a 0x5d204ec42514f1)))) (q (q (q (w 0xb1444242e59aa2 0x118c1978171055a 0x198c06984a30472 0x39474484f7110e) (w 0x3ec04a8d6f0ff2 0x23437289f502ea 0x1b4739887502ee 0xee40b3441f90f6)) (q (w 0x253a3adcd470a56 0x18fc43e826d1346 0x107c44189a38c8e 0x3ec05d80950eb6) (w 0x2344fa80e51ade 0x5dc3728e8902ea 0x107e036842710e2 0xbaa4d1c9a30129))) (q (q (w 0x103c22e8a9506a6 0x1f2421e826c85d7 0x27bc35c82df05ee 0x268c44182eb0e8e) (w 0x2541158dcf03ca 0x1fe407280ff005e 0x2346d4887502f2 0x47c0978cdf0266)) (q (w 0x21c443d886d083e 0x1b4517806d084e 0x118c120888080db 0x1b443b841f8d42) (w 0xbac3a2842712ee 0x2202175c8710ff2 0x2e9c69d824318de 0x206c4fa87f902fe))))) (q (q (q (q (w 0x5e435280bf1ade 0x21c40448e891e76 0x109c0368877083e 0x109c20f895e887b) (w 0x21c421e87d707be 0x1a92231c06d10ee 0x206c6d78da91362 0x21dc0c181810ff2)) (q (w 0x2c2c4fa49a380da 0x1fe46d78da91362 0x1f5c4d184631a76 0x118e0368877087a) (w 0x337c40d84cb0901 0x35bc0ba49db823e 0x107c6d489db0dca 0x21d4213806d10ee))) (q (q (w 0x2344ed4a2588c6 0xbac072817902ea 0x107c2318875144a 0xbae213806d10ee) (w 0x6040a08b8b10e9 0x33fc4d887d710da 0x5e429b8d2f1036 0x26a407b8da919be)) (q (w 0x2540368877083e 0x21d421e87d6884f 0x26ac29084cb07be 0x34ec20f887102fe) (w 0x1b443b84270ff2 0x5d407d89b0884f 0x1d5c213443d82ee 0x34bc40d886d0aee)))) (q (q (q (w 0x21dc20f843d19be 0x109e175809500da 0x109c21ec08d154d 0x146a175c2eb012a) (w 0x5da213c78b147a 0x21d466e842719fe 0x34e40fb887f013a 0x107c005813f193e)) (q (w 0x192431f8a0110ee 0x220c323887d00da 0x109e1758ac110e2 0x29c6c4833d00f1) (w 0x6d4013802f0b1a 0x7d411485f713ea 0x220476c8d0d0486 0x33fc1ef83dd0fae))) (q (q (w 0x1b443b887107a2 0xbac441863f0c8e 0x369c4fa4027884e 0x398440d40a7884e) (w 0x107c5b584cb19ba 0x29e51480a6884f 0x21dc43a842701ca 0x1b4324863f1402)) (q (w 0x220c323887d06a6 0x9c1758ac110e2 0x2d244d18d24884f 0x109c0a380a701ca) (w 0x280443b841f004e 0xd4c03686490c7e 0x21c4441864710fa 0x21c2013c2eb1582)))))))) (q (q (q (q (q (q (q (w 0x2b0443b841f129e 0x18fc500864710fa 0x1b417588830c92 0x29e013886d0006) (w 0x1b443b8cff02f1 0x29a213c0a701ca 0xc4af446393ee 0x206c0468cde8b1b)) (q (w 0x16340c0817502f2 0x39421384630fae 0x2804013886d014e 0xbac44186490c7e) (w 0x9e0368877083e 0x115a036c61b0f8d 0x27bc22d40a796d2 0x122c25688db0e9e))) (q (q (w 0x273c583839d11da 0xbae23384c3121e 0x139439f8c81128d 0x125446d839d08b6) (w 0xf0c1e082eb0912 0x47c2618467118e 0x5dc295852d01ca 0xbae03d83d102f2)) (q (w 0x1aac1b5876719b1 0x10441c5838d1c5e 0x13dc27a839c86d7 0xe721e0c52b121e) (w 0x243c2728b07092a 0x122c4d9839c8787 0x107e295852d121e 0x1a3c77186671671)))) (q (q (q (w 0x18fc49744278a5a 0x3a4093874d08c7 0x3341aa845a8b1b 0x1d4c3a786d913de) (w 0x12ac2078462819b 0x1fac2c682b3019a 0x2174458823f118e 0x49c23384c3121a)) (q (w 0x203c07483c311da 0x2c4c20f88db0932 0xcac183889b05ee 0x14b429584270596) (w 0x2202066c3c11062 0x2592066c0cd0c8a 0x326438344279de6 0x7945ab82df077e))) (q (q (w 0x226c19781271b96 0x3b8c17b830d0472 0x203c44080e91646 0x12aa231c39d13fa) (w 0x29040008b3506d6 0x1cfc36989b70ee2 0xd4c22d87470e86 0x1d344978647123e)) (q (w 0x226c3f5812707ae 0x118c5898b45047e 0x243442e88b1118e 0x3a449882b7073a) (w 0x2db4213880f1102 0x23b4066839d09e6 0x130c1e184671062 0x236c295852d0782))))) (q (q (q (q (w 0xbac1e8890f083e 0x1224766400191fa 0x3b8c14181ea819b 0xbd2175c1b90366) (w 0xc2417542a7854e 0xbb415081ea85d7 0x7ae17581b903de 0x97c176822102f5)) (q (w 0xbac0d9890f03d6 0xd820d9c1b90f52 0x166a0dcccb5081e 0x1a042eb41eb8582) (w 0x11d4748425f8436 0x18644b5865d08d6 0x166431785b30d0a 0x25543e587a30ef6))) (q (q (w 0x297c47e8a49127e 0x794106820b0422 0x213445481ff033a 0x21dc31f890111ea) (w 0x23e432488d10c96 0x82e47d80030c8e 0x29242e8824714bd 0x191c31f819d148e)) (q (w 0xb0632286de8543 0x292449f86cf0f91 0x14c41608a5f11fa 0xa7a160c00311f2) (w 0x47c11281ab15b2 0xc34a8bd50df6 0x381c52442eb84b2 0x84436f42ed948e)))) (q (q (q (w 0x193c175887686c3 0x23ec0ce82ed0582 0x86c17b85fb0466 0x1b7a160c9fb041a) (w 0xb0432282eb8c82 0x8cc0ce89fb041a 0xbb60f786de8583 0xdae0ce86450c82)) (q (w 0x6cc57f83a517d9 0xaa415381bb1206 0x86c18783110356 0x20ec11286df05ee) (w 0x17ec0d2819d11f2 0xb04448836b1202 0x2f920d9c8fb0466 0x68c0d9864f0612))) (q (q (w 0x7bc16088910bf6 0x29620d9c2c11122 0x6b428681bb88a6 0x1bec3b28d79032a) (w 0xe843b88bdb1382 0x2cfc58d869512e6 0x2244001820b16f6 0x7fc0f2820d03de)) (q (w 0xa8447a884d1152 0x234432588771202 0x24fc47d88f90c92 0x6cc47f86470c7e) (w 0x192c119819d0dbe 0x82e0d988ff0c8e 0x22440018b3f1089 0x8344c781ef0c32)))))) (q (q (q (q (q (w 0x24fc10589030dbe 0x24041508233033a 0x23fc323864b0c7e 0xd8452f420b8366) (w 0x191c325820b11fa 0x6740d988ff0c7e 0x9644ac41b38466 0x1f4415b87ee8417)) (q (w 0xa9e11e8c288543 0xbc436e81d91c25 0xc34196832b168a 0x22740748a068553) (w 0xb0644788910ff6 0xcd419c8595115d 0x24bc2ae893485e3 0x1e2187c6990d2e))) (q (q (w 0x2ae05580ad00ae 0xcac0ec82871b29 0x11fc55f40ad865a 0xdae54c896c86c3) (w 0x4c418982f316fe 0x42e02f810a8627 0xe9624984971915 0x2d1a1e0c3dd1539)) (q (w 0x8dc3e743c3927a 0x109e1ee8b80883f 0x23144618ca31171 0x23e2231c8bb1192) (w 0x11cc3e8449394ba 0x2a2400e84588abb 0x3b0200ec7c913de 0x2c5a2c6ccf5178a)))) (q (q (q (w 0x26447e459b86a6 0x17461a186328133 0x18ce4ee867f11f9 0x1812333c69f1299) (w 0xf841e646058c36 0x1b3e11f832e8d3f 0x30a42b2859f1c79 0x160664e81b70b02)) (q (w 0x11cc36cc0e908b5 0x1f3e14780308e9f 0x1c4670886910e21 0xa92316c62d19a5) (w 0x231a3ebcee30d3a 0x1a5c43548459766 0xc3c49b48d1854a 0x1bde0a386f6861f))) (q (q (w 0x37aa4a6c1a31b99 0x11c428e45878b0e 0x2596238852092b3 0x3f604680fd02f5) (w 0x330c2218e8318e1 0x11c449544438a52 0x268e2a68e12931f 0x26a612482cd064d)) (q (w 0x39f44d5cf3b0e71 0xd0c63349b19b5e 0x28060a18af493b7 0x160a503c343171d) (w 0x1a6c61745838682 0x28a627b852a944b 0x1daa092c1f10249 0x1a6c08941f18d42))))) (q (q (q (q (w 0x1dae35088008227 0x1c42400cbdf0e21 0xd145dd41018202 0x112634b8448947b) (w 0x5221d5c6a10755 0xf5438841498016 0x276005809c87ab 0xf0a37ec6fd0d91)) (q (w 0x37ec58043c382a6 0x1dde3bb871094a7 0x1c4252ecd9b0e21 0x31a44b143bd877a) (w 0xed619e83b492c7 0xe92162c6970589 0x1a645f143a58932 0x3d607b80f49503))) (q (q (w 0xb217dc14305f5 0xcdc6a0402d847a 0x2a3e3508bea950b 0x1022107c19d041d) (w 0x5f406741fb83f6 0x10266ad839c819f 0xed254cc69d17b5 0x1a5c03643b5868a)) (q (w 0x2a763508c6e80db 0xbea066c48b0199 0x8d410742fb8116 0x14962928e82841f) (w 0x220fdc65503f5 0x5d2552c2cd0592 0x11c43334aaf8266 0x2ace17e8d588ccf)))) (q (q (q (w 0x297a56cc127104d 0x26240004add8422 0x1fbc34e87ea9313 0x10ec4c88b5e95eb) (w 0x330c4f58c4d07da 0x134c267871895fb 0xf347b288ce89a7 0xc5c664450b8a16)) (q (w 0x8cc56f832c95ff 0x86610c84ac95bf 0x2c061868a171cc5 0x23a2070c05701c1) (w 0x233c3f088ed1ed2 0x20d434e88309617 0x226c34e889e961f 0x393c4fe87d6962f))) (q (q (w 0xae4054839d1de6 0x20dc34c88308153 0x2a632280a88573 0x257c78f8a0f1e71) (w 0x2d1e4708f68966b 0x2464af80911511 0x11cc78f84c91005 0x2d5622585210a3e)) (q (w 0x89a5afc5d91759 0x3bc42f84b7d958a 0xecc2e38b8d0bea 0x29ae5358bd28767) (w 0x1b7a5c7c2b712b5 0x39544794b9583e6 0x23ec31785389733 0x18be12d88e3117a))))))) (q (q (q (q (q (q (w 0x2ffa20cc42f0831 0xdc41fd43b38766 0x240454e89309767 0x363c33f4bbb9196) (w 0x1324466467f8796 0xf0615b83c097b7 0x22ea18fc631063d 0x8f420f4bdb97b6)) (q (w 0x107e1a98456847b 0x12f625e8d750981 0xe8402983bf0721 0x12ac56380b3003e) (w 0x1d2c53a84590952 0x11c4264840f13e2 0x16944d185ac803f 0x11f4155818880a7))) (q (q (w 0x122429340b388f2 0x21e449b418994a6 0xe4678288c68557 0x1be11f82cb00dd) (w 0x202a43cc0a90129 0x107c22c887d01d2 0x29d620184589347 0x5e25efc3dd1135)) (q (w 0x1bb2011c0f30046 0xf1c1d1c3a3066a 0x3cc0a2819a97c7 0x16325f5c17902ee) (w 0x3a622c6c4f507ea 0x2f165e28e751606 0x1c025f6c4f10b0d 0x103c586470184b2)))) (q (q (q (w 0xde42f7858a9813 0xe2c1e543798a5a 0xd4c2988b9a8bdf 0x305e02f8ce2981f) (w 0x30be27b882b139d 0x2aa633c895139d 0x4d2020c2490082 0x1bfc6b040ab8496)) (q (w 0x4d655889c113ce 0x1bfe054831d1645 0xcf419f86391705 0x22ec64788c88c73) (w 0x25ac41648b99172 0x247a637c831106a 0x24bc47689271946 0x303c4744c7191b6))) (q (q (w 0x233e47888eb119e 0x103c2408c151919 0xdf42c7852c982b 0x163e054803086fb) (w 0x35606a86e70d89 0x206a1acc3590ab1 0x1382362c2b70152 0x290c5a04287850e)) (q (w 0x253a270c40f1966 0x1b143f946e781d2 0x31d61658e208d8b 0x27c44f48c9108b1) (w 0x31b65b68c6c93d3 0x31f61d083a90b29 0x7160e681c50ab5 0x16b2640c47112bd))))) (q (q (q (q (w 0x33d42954c8f8a76 0x36a40788ce89923 0x324e29b8e891a1a 0x3d2a64cc733079d) (w 0x31b459d85291322 0x33264c28ce6995f 0x2ffa66ccec9160d 0x2aa25ffc5c51832)) (q (w 0x102c3ae805106ae 0xf3c63e8365082a 0x17bc40c85311a66 0x1f2c3bd89b70716) (w 0x34b2028c9770ea2 0x78c1c04357860e 0xe0630d8d6083c7 0x2d2a20ac4c91be1))) (q (q (w 0x60c4af4b4b811a 0x2a1c3524c1987be 0x87c4694a878266 0x151c2a088e51222) (w 0x1fbc30287f0843f 0x259447c45418fc2 0x1162302c8d71246 0x30c0c748d38e8a)) (q (w 0x239674289be91af 0x1d5c28d85dd00d9 0xbf440e496592aa 0x19e413c86af170a) (w 0x205c41487d30bba 0x1f4e0e682ad0bb6 0x19e42f282790401 0x33bc139861e8403)))) (q (q (q (w 0x1f4c10085b10b76 0x7342b98e811c76 0x205c414896b0cb6 0x1e0c26b861b103e) (w 0x29bc4aa87b50f46 0x206a139c69d0f92 0x16ec3e9c0a91d0a 0x144c7408c1b0402)) (q (w 0x1e8c3da827308fa 0x205c41489550f06 0x80630d869d103e 0x20a440e82fd0fa5) (w 0x2a6c41a4273902e 0xa6c05a84168fa7 0x2a413a881b158e 0xb0c5c082030d5e))) (q (q (w 0x1bec5378c390352 0x26fc2ba86950f92 0x1cdc4aa87a30cba 0x3a0471d8a130ece) (w 0x1f4c238847d0a26 0x376c26b84d90402 0x1a7440f88171052 0x209c41a861b0cda)) (q (w 0x33bc13a861e816b 0x1a7432e89bf0aea 0xc12100c5bb0c36 0x80413c827305aa) (w 0x16e438d87190e16 0x2bac0368a6f0b76 0x207c40b88290f92 0x80630d8a810d3a)))))) (q (q (q (q (q (w 0x11e423e89550f46 0x2d441388350d3a 0x25544b28caa84e7 0x1a7441380b504e6) (w 0x208a05ac8350c36 0x6a45a184070c9a 0x16ec67786af0ed2 0x20a4575806d04f2)) (q (w 0x2a0434e881f102e 0x197c32d81cd0c36 0x9ce30d896b0d3a 0x31bc13989550f45) (w 0x20d430d869d0bb6 0x179c156833084e7 0x15cc1b4865d04f3 0x26fa182c2f70d3a))) (q (q (w 0x1c3c0d4856904f2 0x14b41e88c1b0d52 0x9d434e88171052 0x8042178c8d1686) (w 0x1e8c17b85bb060a 0x2554575806d0f06 0x1a74540827308ce 0x80605a88350c36)) (q (w 0x20bc2668c491049 0x207c40b85b119de 0x179417b833084e7 0xab415882730cf2) (w 0x12341e88a9b0cb6 0x14a4295846716da 0x1e0c26185fb1056 0x1a744aa87b50f46)))) (q (q (q (w 0x2d4054881b0c36 0x2a6a139c8350402 0x20d413986c50f7e 0x2d610084c3016a) (w 0x1b1a100cb770b4d 0x12aa139c1f70dfa 0x6ec4b442759486 0x15a415a850d035a)) (q (w 0x6ee34e86950df6 0x9e607f80fb0e51 0x39b417d81f519ed 0x2e240c18010860b) (w 0x3a198c0fb01fe 0x272220bc3150632 0x10be0bb86e5011a 0x122266ca03189d))) (q (q (w 0x38aa024c08d01e6 0x14360bf847301d2 0x1c2411f8c65113d 0x6040a78a050fb2) (w 0x32cc2828be10e7e 0x103c28687fb0d22 0xc26480a910da 0x6046398382829f)) (q (w 0x53c07286cf0fb2 0x103c28687fb05ce 0xc26480a910da 0x53c320888c829f) (w 0x112c2888003113a 0x53e05486470062 0xc0a78031112d 0x163c6e4414f8152))))) (q (q (q (q (w 0x2a4001814f012a 0x32cc6568ac6829f 0xa4620782950522 0x1e8c3d6801f1bcd) (w 0x186c148865f12ea 0x1444348889f111a 0x21b441e80950992 0x190400fc0030152)) (q (w 0x225c3238003113a 0xa462c880030b1e 0x4bc0bc80ff1b39 0x2074545842f1b46) (w 0xc0a782910b1e 0x7e44e4414f8152 0xc6d18aa71a2a 0x31cc5ee42918152))) (q (q (w 0x1d2c59483cd069e 0x60428f87571476 0x224c41e84c90d22 0xa5638883df0006) (w 0x227414a8a8b1039 0x1ec04487d90c92 0xc14880fb1b22 0x117214ac14f0aa2)) (q (w 0x11bc4f78b5d01da 0x241c1f7872f08d2 0x20043ec83df069f 0x224c41e807b0112) (w 0x103c38883530006 0xd4c1a788008707 0x2d721a7c40f0e22 0x29043ab84a918c6)))) (q (q (q (w 0xfbe264872d1476 0x2d7431a84cd18c5 0xd4c1f783c7070e 0x146a1f7c40f0e22) (w 0xfbc2378c4f1406 0xd3c03f807d0d5a 0x1324388869107be 0x1f6411f87b080fb)) (q (w 0xe0c68a81f300fa 0x15442648591003e 0x2224449883d029e 0x254001886d112a) (w 0x2bc00380a9052a 0x8a434981be803f 0x1c054823f0112 0x3cd40748b6a869f))) (q (q (w 0xe0e34880030ff6 0x14cc51d80170ed1 0x146c14b8b6b0eae 0xa5e38883530d22) (w 0xf7c14b863f1119 0x7c44e834f0fb2 0x13242888591015e 0x21b4444883d0aa2)) (q (w 0x2a414a80950006 0x19aa00fc711029e 0xa2c024811d03c6 0xcac37889e50512) (w 0x2254233888d18ca 0x3ac03e82968093 0xe0c173804916d6 0x1a44252808f07be))))))))) (q (q (q (q (q (q (q (q (w 0x20f426485110b22 0xc43688891126 0x53c14a809506a6 0x2a400f8da30e22) (w 0x6d45898bf88093 0x315404182291b3a 0x368c02487d9047e 0x7e0548003003e)) (q (w 0x1bc45be835715d1 0x1260fb884f0482 0x7e0548031003d 0xcac69a8dc31ae1) (w 0x266c44f407d8152 0x2a404a8103155a 0x26bc021881d023e 0x8fc0fc8ae7025e))) (q (q (w 0x5e403e828905ee 0x25f44e4806b0de2 0x163c44a889102ee 0xc33684a5003e) (w 0x102c6778f2680fb 0x1c244e18bc90f7a 0x222441e86910c36 0x23e38883e10006)) (q (w 0x191c44e864d00f9 0xb120a7c58f0006 0x325c3fd889f055a 0x36a404a829593ca) (w 0x2e9c5538d970072 0x2a4323889d029e 0x5e40728177112a 0x53e00184a50b1e)))) (q (q (q (w 0x365c01c8da90529 0x5dc44a807d174e 0xa4404a817901ca 0xc2c7897d029e) (w 0x226a01cc0a9094a 0x90471a82ad077a 0x2e9c6cb8da9192e 0x7440fc818f029a)) (q (w 0xe444e863f113e 0x53c44b8291012a 0x5dc0bc897d01ca 0x12942c788950152) (w 0x15a479940398006 0x1f611682411136 0x2ec44d8bed02cd 0x3a403b8175077a))) (q (q (w 0x1fec71a8b2f025a 0xb9c536832105a6 0xcbc1968b13055a 0x225c324809500fa) (w 0x1a4431f8647113e 0x2a443688950e22 0x1fea0a7c0030fb2 0x370c1738095196e)) (q (w 0x368c0a7889d10da 0x1ec044808b0152 0x163c00188910072 0x3d2a0e8c66d003e) (w 0x47c0ba80fb01e2 0x20747a889af011e 0x226c5fc841704e2 0x90411c823305ee))))) (q (q (q (q (w 0x744197832b045a 0x22743ec8895113e 0x22c0548da3029e 0x224401c807b0112) (w 0x129400f858f0006 0x2ba4698408f8cda 0x22c252821d0c82 0x34240f982ea83a3)) (q (w 0x23c0e8832f02e2 0x2240458da3029e 0x2254448803900f6 0x19b4001801f0b1e) (w 0x834175401f8152 0xb2c6d08233065a 0x23e0548039859e 0x53e106825d17ad))) (q (q (w 0x19b40d187b71399 0x25246d041d1811e 0x2b0c3ec425d8152 0xcac116823f05ee) (w 0x9744f28f51065e 0x23c4cf889b03a2 0x7c44c8711094a 0x2d64256408f8006)) (q (w 0x1e0c3a58c971ea2 0xf8452e8af900f6 0x8cc11f8bf90fb2 0x1294197822d0472) (w 0xc00f88990716 0x267c44d41d18e22 0x39e20e8c00303a2 0x97644a824118d6)))) (q (q (q (w 0xb9c00f8c6b1621 0xa460e8808f0152 0x25f411581bd0205 0x1ddc03d81e502f2) (w 0x8b411f87d914ba 0x16c41de88970522 0x1fec074825d1136 0xb9c53680951e9a)) (q (w 0x227c0e882ad1b86 0xc4368899011e 0x25a00fc01f0152 0xc400f408f806a) (w 0x333419640978152 0x302c0f0883e83a3 0x9760a9832f1626 0x108445e42918c26))) (q (q (w 0x1a6c2b0429591f6 0xb1656e8bd6852f 0xe0e06784330219 0x23bc18782ab0841) (w 0x102e0de8e4687df 0xbcc20581430325 0x7dc5d18f5f1a86 0xdda210c27315d2)) (q (w 0x22c38e43778152 0x11c451244cd811a 0x143632089208a0b 0x5922b0cadb12d9) (w 0x4f45da4285850a 0x184e24c8b18827b 0x3bfc18d8b191b29 0x3d8a30fcc950932)))))) (q (q (q (q (q (w 0x2c1a349cbf3160e 0x1b1670484e31d5e 0x1bf654b84711269 0x116a385cdd90a55) (w 0xf8a3a5c35308e2 0x27f46fb43e39be6 0x1dde17b87270656 0x2823d6c2f71c15)) (q (w 0x16bc49a869d0f1a 0x8b46ca86850596 0xcb44fe81d90cca 0xbdc1bb80a90656) (w 0x2863bb87ad125e 0x158c6b889df144d 0x140548d150c9a 0x7e604581f915de))) (q (q (w 0xf8e6d484a707c5 0x99e38e8d5704cd 0x99c332c08d1c85 0x23bc2658a8884cf) (w 0xddc09881471066 0x237472e817702c6 0x1444023808d01fe 0x3a243f647779be6)) (q (w 0x237472e88c91832 0x1ddc38e813f01f6 0x14441bb8df31022 0xc123bbcad702c6) (w 0xc1613386651226 0x277c38a856315d1 0x99e133830500b6 0x2b5c38e80bf1c05)))) (q (q (q (w 0xf443c68a92860b 0x14e439985af0bde 0x2324494837712ee 0x1eb4532830e8f5b) (w 0x2fc3bb88ff1d12 0x99c0a488ef03ca 0x87403d8ad70e3a 0x2b5c38e897b060a)) (q (w 0x2b41208cd2860b 0x1c7618689fd065a 0xfbc46447ad861e 0x5dc38e811f028e) (w 0xa449483771a46 0x1ddc47f830504ce 0xc165c9829c84cf 0x2e3a38ec2b70539))) (q (q (w 0x1014533447b88f6 0xf8c46e88ef0556 0x11ec40889a517d6 0x1e9c4be8177023e) (w 0x17942ba857319de 0x1bc41f08d8504e2 0x244c45988611b26 0x2a44418377126e)) (q (w 0x8a40d5830488f7 0x394054888308f6 0x1bec49b8b7b0d6a 0xddc133889d0d2a) (w 0x3941bb830488f7 0x1dde0548882860b 0x8b411481ab060a 0xddc34a86fb08f6))))) (q (q (q (q (w 0x11ee38b86e8860b 0x18940d88e2f0836 0xd5414e8b5b08b2 0x11dc7b48b09069a) (w 0x1a7c1e58883056e 0x2bc07c881111ba 0x37cc07d87ed0f1a 0x1ec044808b099a)) (q (w 0x1d1437d88c9060a 0x1a544db86cb0f46 0x24dc5bd895512ee 0x11c1bb891110c2) (w 0x24d4133889d01ca 0x1a9c117806881f3 0x15440d886e90db6 0x2d6c08780350ca6))) (q (q (w 0x22cc43086c30da6 0x237423b80471222 0x1e3434a8035926a 0x3941bb80890fda) (w 0x3ec03d80af1022 0xa6c128829d051e 0x24d440882b701ca 0x25ec133889d06ee)) (q (w 0x8be37d869480d3 0x8ba034c37700d2 0x6c2117c69d06ee 0x2ec20d8c41b08f6) (w 0x28411581e516b2 0x176c133889d099a 0xa740d580690d3a 0x39434e80f9045e)))) (q (q (q (w 0xddc49a8811056e 0x58c18788fe80d3 0xa6e2b18bc0845f 0x1b62182c3dd141d) (w 0x2ea44a2447b88ee 0x19b41178bb08d4f 0x1b6626681788d97 0x2a444180d300d2)) (q (w 0x24bc6ca82cb01a7 0x8cc12082391c0a 0xcb41958e0b1066 0x1b2e36582f705fe) (w 0xc840ce820d0dbd 0x1ba6054832d1626 0x13e238bcea71b29 0xf8c40844f9908e))) (q (q (w 0x75a3d8c93508fe 0x381c38b41d7833a 0x244c42389ff1822 0x1ede36a85e68e2f) (w 0x1ef66c982411ad5 0x7940fb86cb1139 0x204472e83608fa7 0x257c1f183618a22)) (q (w 0xddc2ea84cb1066 0x2392400c163008e 0x16cc341871b0c32 0x178456085af0b6a) (w 0x24d436a847108fa 0x250c48888b310c2 0x130c4aa87830f92 0xddc4af85d5086a))))))) (q (q (q (q (q (q (w 0x16d6490804702c6 0x1bf62a886410df9 0xe14623833f0ba1 0x2af432188c91276) (w 0x244c37e89210b6a 0x130c4af87cb136e 0x58c02383770baa 0x24a440088ef0bb6)) (q (w 0x2af41f18e5c8b6b 0x58c2e8c95f0a22 0x11c1bb8a0f1066 0x1ec42da89371003) (w 0x16d449b8a0f1066 0x58c023837712be 0x65417c889c8b6b 0x19e417b8203018a))) (q (q (w 0x244443081cb0bbe 0x15b42868934818b 0x7b412886af19de 0x2a42108883113a) (w 0x21842f286750b76 0x25543c189111166 0x176c1bb8b1b1382 0x24d22b6c9370b22)) (q (w 0x15b406286571002 0x257c21a89550f6a 0x38ec3778e810b6a 0x11c1bb85d51166) (w 0x31649b891102c6 0x220c44e825103d9 0x27042c880a90842 0x14320f6c3771636)))) (q (q (q (w 0x306c0e189350ab6 0x81433781ed0d5e 0x3142f085e70cea 0x3a043b386ef0a66) (w 0x244445988611c76 0x1e0c3e4876f1286 0x11c1bb85d512aa 0x16d42c885db02c6)) (q (w 0x2aec49a40c5926e 0x257c062847d08de 0x3160b1804706ee 0x70e23e846f157d) (w 0x2af449a85c3152d 0x25543c189111166 0x7b6336859106ee 0x7b42388c651269))) (q (q (w 0x16d406283610386 0xddc4af85d5086a 0x24ba062c04702c6 0x374c70280c5133e) (w 0x2044062892f0dfa 0xddc4af893508fe 0x24bc66a804702c6 0x174441940c5818a)) (q (w 0xddc0628937141e 0x20cc3d88163008e 0x257c0628937141e 0x3160b1804706ee) (w 0x90449786fd0f6d 0xddc4af89550f06 0x314116804702c6 0x15b457c89288387))))) (q (q (q (q (w 0x1c6c70086eb126e 0xeac1b685af1426 0x24bc6ca85e70bca 0x22cc12082330472) (w 0x130c4aa87831222 0xddc4af85d5086a 0x314116804702c6 0x86c6ca40c58386)) (q (w 0x17d47858b131846 0x1ef446483dd125e 0x399a0b1c0c507a2 0x24bc2fb81630112) (w 0xf444648f0b07ba 0x3ac2062c0c50f7a 0x4fc36c416389f2 0x7b62cf802c8387))) (q (q (w 0x2322102c29b0449 0x193446e429b96e6 0x9dc2028cee86c3 0x1ee45338ced0cf6) (w 0xaac08f8c0305fe 0xf8c0ba878d1066 0x25544e08a050a6e 0x1a7449b80f91636)) (q (w 0x218449a8c8b0942 0x22741bb89131166 0x31244778343067a 0xd8422580c511fe) (w 0xf44648427788ce 0x12b402682ab0796 0x2d745b4812b0d96 0xd541a684050822)))) (q (q (q (w 0x218407486c108b2 0x31447f89131222 0x1f244f7893711de 0x2c6c52087cb136e) (w 0x9da026c22f06ee 0x2cb447f42778c82 0x26ba13bc277018a 0x158c11540d381a6)) (q (w 0x2d6456f87d30d8e 0x1a40ba42ab926e 0x7cc08f8e0506db 0xaac08585ab0fa6) (w 0x220c49b8641125e 0x14b44e884a50152 0x387a155c0c511fe 0x8e46ca83151ca2))) (q (q (w 0xcbc19586cf0466 0x31447f852d0556 0x26bc7a542ab894a 0x8e46ca83150757) (w 0xcbc19586cf0466 0x23fc4898b6d094a 0x34c7a544a1818a 0x372c6ca8b13047e)) (q (w 0x29b425289370fa6 0x19041b0844b0942 0x9dc48982ab16da 0x2a406288ff125e) (w 0x34c08f836c81a7 0x23fc48982ab16da 0x19044978277018a 0xa72069c0a91106)))))) (q (q (q (q (q (w 0x95c2ba84590362 0x1d1437d862506aa 0x256c360897912d2 0x3a415b89770d2a) (w 0x119c5b688111192 0x31447f83771226 0x6c634e83610aa2 0x33bc3d382311b09)) (q (w 0x19ec67686250c4e 0x2dec58d86b5140a 0xfd441987ed05fe 0x2c1c27388c906c6) (w 0x6c4294852d0986 0x2a444180d311de 0xddc48988b310c2 0x9dc44e80c511fe))) (q (q (w 0x24bc32089350d3a 0x2cec7a540d3926e 0x3a2441984f707c6 0x31447f811f024e) (w 0x1a439281788363 0x13dc1f18a291676 0x8c606288ff125e 0x1ec3f6878d0069)) (q (w 0xadc0bc8537053a 0xddc408806901d2 0x1bec44189350896 0xe1c20289a0806b) (w 0xd8c25684ab02aa 0x14b429483fd0986 0xd408287bb074a 0x11c48989111166)))) (q (q (q (w 0x1b5c34a80c511fe 0x1a7446489770ea2 0x20cc1bb892f126a 0x95c12888830462) (w 0xd8422581b10f8a 0x24d434e8277113a 0x220c050892f0c82 0x32ba01ac0d30c9e)) (q (w 0x244c63680690a6e 0x31447f84e50896 0x193c441803511de 0xd8413b864101a6) (w 0x11e1868035925e 0xa0460e8b4d19c5 0x343c1778be500c6 0x23fc32781f7008e))) (q (q (w 0x1332023c035018a 0x1c5418681f71a86 0xd40238e410ac6 0x70a01ac0350842) (w 0x8f4102404784ce 0x11c6738cf91b2a 0xd448981f7054e 0x18e11b8204808f)) (q (w 0x1a64c6899114a9 0xcbc6e581ed1939 0x112c52583151b2a 0x28601a824106c2) (w 0x11c19089d51b29 0x11e05080350482 0x11c031c1f300c5 0xcb401a82411626))))) (q (q (q (q (w 0x1a63208068808f 0xd601a8241008d 0x34a2023c3c30899 0x133410681fd04ce) (w 0xd4114822514fa 0x394c1f740a1865a 0xa740728175023e 0x8bc46486950df6)) (q (w 0x6f46ca831913fa 0xab405081ab036e 0xddc196832f1626 0x31447f80351252) (w 0x24da050c0a91106 0xddc19583170536 0x364c11680351252 0x8cc6ca8241125e))) (q (q (w 0xab4069c0a10472 0x1bec579856482ab 0x1a7436086950696 0x24d41be80e908ee) (w 0x34c70282cb1022 0x220c4978d9502aa 0x2a412082390466 0xd8406288ff06ee)) (q (w 0xd605080350a6a 0xc5c4e780ad0d19 0x24bc6ca8b81126e 0x18f412082390466) (w 0x23fc1bb8913045a 0x2861e88929018a 0x119c49a8a99125d 0x365429481711d4a)))) (q (q (q (w 0x244c4fe89cf061a 0xcb401a892106ee 0x23fc19782ad1626 0x159c77440ad818a) (w 0x2322069c96903f6 0x20440aac8dd0dce 0x34c49a8c650916 0xd4490837708ce)) (q (w 0x23fc19782ad065a 0x1ba2069c22f018a 0x39ec49785f304ba 0x14a42618cf504be) (w 0x8bc4aa87b501a6 0xcb417b80ad126e 0x31447f83771226 0x2860508929006a))) (q (q (w 0x9040628de311fd 0x273c2eb40d38142 0x2f5c10880d30a4e 0x244c12085f70bea) (w 0xa3c01a80c511fe 0x14b447f40d38142 0x1e3420e41b1818a 0x1ed473d82f71c16)) (q (w 0x24dc11789550f06 0xddc48984c3139e 0x24bc49480c511fe 0x31447f852b01a6) (w 0xb1406840a18142 0x9045b285830b0e 0x34619f833d164a 0xddc15b8c4b1531)))))))) (q (q (q (q (q (w 0xd449080c511fe 0xa3c068892f126a 0xcf47b08811006a 0x244c06288ff0142) (w 0x34c58281b081a7 0x31447f80a1067a 0x130c20e40d39226 0xf1c4778385188e)) (q (w 0x2af432183530fbe 0xf444b988c90daa 0x24dc068892f01a6 0x248406288ff1226) (w 0xcfc494828f006a 0x25543da87830142 0x3461bb89770e66 0x2484477878b157d))) (q (q (w 0x195459e80d3806a 0xddc4bb87331252 0x28446483d101a2 0x23fa0d8c0c511fe) (w 0x10620e1c0c51676 0x1e2c69988190242 0x130c27288ef1806 0x16cc60f88330386)) (q (w 0x1b543db85e1045a 0x24bc46481b1126a 0x23fc48883d107e6 0x24a401a8921018a) (w 0x25543c180a106c6 0xddc4bb87510e66 0x119c0aa40d181a2 0x24841bb852d1cea)))) (q (q (q (w 0xcf47b08811006a 0x34448980c511fe 0x90453140d18142 0x24d434e892f0243) (w 0xc3c489852d1982 0x22720aac0c511fe 0x29043d68d33024e 0x20cc47780d30e5a)) (q (w 0x2cec26184f709ca 0xfcc49788c90d3a 0x344187815507a2 0x31447f89290142) (w 0x2eb434085608143 0x7e459d84e51a62 0xc3c34e89350c3e 0xcf401a8ae91226))) (q (q (w 0x31447f83f3125e 0x38bc08f8a6681a3 0x1ec03f83c702ee 0x25dc1a98b470e66) (w 0x244443088ef157e 0xd8c01a892106ee 0x12cc6308b4680ff 0x1fc2728bf1157a)) (q (w 0x2ba44908377126a 0xfcc49783d1006a 0x3441fa87ed1192 0x31447f8b3b0986) (w 0x3e4259817480ff 0x31447f84e517e2 0x34e497803515d2 0x34c4aa878317ed))))) (q (q (q (q (w 0xddc03f86550ad2 0xcf401a8ae91242 0x3441f9892f07a2 0x28406288ff1676) (w 0x23fc09089ba80ff 0xadc54c40d1818a 0x3d84296881108ce 0x34449780ef126a)) (q (w 0xddc489833d00fe 0xd449080c511fe 0x9cc11686e880ff 0xf444e78cf50bce) (w 0x2ba4489852d0a52 0x31447f85db006a 0x119c3c1807f0142 0x1a742b48a9912aa))) (q (q (w 0x34601a892106ee 0x3dcc67a8afb0ca5 0xa3c4898e0f078a 0x31447f85c900fe) (w 0x34e12080a1006a 0x3ac41c987170bd1 0x2ba406288ff0532 0x24bc0698241006a)) (q (w 0x34632a80a101a2 0x2dec35a878d0f6d 0xc5c44e869d126e 0x8cc6ca8f5f125e) (w 0x1c9c195822d0482 0xadc40886cf065e 0x34432a8035055a 0x365418b8cc481a3)))) (q (q (q (w 0x37544e780ad0472 0x23fc01a8ae91226 0x13446440ad818a 0x12641cf8c491022) (w 0x190c3358467160a 0xb2c195828b157e 0x10842c58d95113a 0x244c12082390466)) (q (w 0x24d403f80a1006a 0x13606288ff01a2 0xcbc36f81f31a11 0x1340b880351226) (w 0x1fc050828f015a 0x2f5a01ac0d1126a 0x173c529404d8bd6 0xd43bb407f867a))) (q (w 0x2860708176806b 0x1fec40181471b0d 0x186c4b58003012e 0x202401a8c8b102a) (w 0x122423386491026 0x202c24288091606 0xad8916 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1080934836585889873),(1,516155),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,8296332496021207130562548075782162),(14,4442229027421021012352150330933270),(15,102262970736703),(17,10268778631),(19,1490998),(22,1085494518957654185),(24,12550848575),(25,70730646787499311175663754),(26,1982578),(27,13208386729564038815782),(28,1121498574213267519),(30,828755250638954631),(32,64080743203938902759145617),(34,53198934853679317580349574),(35,8892357587952934977693),(36,9298217485521185628302),(38,8892398124748231852202),(39,9150431837357253959832),(40,1427404240375257292179721552501433272480579598),(41,1058470170803470504),(42,30225912763214154443350056),(46,14362001441),(49,132506923622573),(50,15906463915),(51,203543699298603833271004418297796624095009789440016390),(52,76473487400253689039716577),(53,11812429963),(54,4612231017211466842174),(55,139104932503697),(62,30908141205448364254200381508056915982),(63,9335169526511208890573),(65,129204428611723),(67,792727004046827655),(71,673463562802440916150704545799),(72,623968933220035436399846473760),(74,14362787926),(75,8389353535),(76,8855446079355061403737),(77,564566249851293671611146838159),(78,1094503367009583251),(79,114910240563337),(80,56826155056903920744022155),(83,465522895143708307142464802077541291606022),(84,183),(85,132506654998697),(86,581901340000768802876273074200),(88,1085492869622636697),(89,34712057847899794159139143816845982177566975655970),(90,74959156763271189135605788),(91,129205167005838),(92,68010047175517434285293712),(102,76473229073770815925461207),(103,25577393810344079191474197003519500690074068238353),(106,2069013769216581897300658759024646),(109,203543699298603833271004403441911579062160335296380934),(113,65289816381322892860866696),(115,4442347877523953975019148354519062),(119,1121521666642018508),(122,7969961829224554897542),(126,12282183815),(128,36573843402993666351112209),(133,119860794843279),(137,12987070831177367224352),(139,557111707916843775851510595632),(141,93468891431057),(146,16174653579),(154,8458391268877788209022059355234330),(155,1094495670428213395),(156,810742502202146832),(157,8117553796212875042955),(158,120409074057373),(164,1053962721878532243),(167,75264524651096823370743981),(168,14698340499),(169,16175112368),(171,9335169527060628930717),(173,121508115734677),(176,1026924631440097448),(177,9335137998015148032176),(180,13651694059682874056754),(181,101166680875153),(183,74961665921321318558793817),(184,16711549097),(185,1532077),(195,19084608424911073897227272737965378333444705984738815713230877),(196,614091105974079552172769075408),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(212,194620672491619),(217,128657894252640),(220,34760011924706101771714630),(221,886401642303803698613202640937),(223,1035927981128999046),(224,9335174029561348718773),(226,1612345298024603689),(228,2329668603827925542803029412029136331589442111276283396130),(232,125356876365977),(234,109962371203209),(235,1053970418393022633),(241,128102769434758),(245,4722848421910810181674),(248,12987016787981905428497),(252,15771828363),(253,623994928667391393435467890744),(254,1053944578930204810),(256,9298240006267967348906),(260,1135033558256771143),(261,4722884429266077171738),(263,779206308150755462),(266,62871669594184056575180936),(268,27808651518889292021841934),(271,1666464917665529957),(273,1026944424327389329),(286,1085492866602918065),(301,138554573062273),(308,837769598330101906),(309,1089987120515678387),(310,136351656714294),(311,1089973376620322962),(313,1135039063265132731),(314,1544785255830536218),(316,1117010915222438008),(317,1427416492866838577283415079489924183959781408),(319,1139543209560899753),(322,6936809037162194616460),(323,139102986379445),(328,1135039612953518256),(330,579423642954255266904088756250),(331,4612122917624391122976),(336,9150269686871960772624),(337,9150666047630171045977),(338,1116991675178483832),(339,132506654687401),(340,76473708765688921759113398),(348,1135039057962737692),(349,12282208403),(350,247605237042488134778759692312),(351,27506088022592307956236302),(352,329430553985376263511570144170332956057632),(353,4612208498113751007292),(354,614091105863399064088058634408),(355,132506252083345),(364,37783101309053563839307835),(365,1414163272303001642),(366,8671005645374336647302),(367,1414163272302936090),(368,14429937811),(369,2616715597422667195450545198678042),(370,98416626622602),(371,12416393279),(373,1121496374585933992),(374,8486344547104082731176),(376,199027308986435),(381,125356876398731),(384,8412728729038313152669),(386,37783101264010418793480221),(393,139103523266717),(399,1139544311152943261),(401,16980074672),(408,7932780074412939157537),(413,14794739153262386675778),(423,15436243089),(424,886472062269703259057531052105),(427,133603213615274),(428,59485062437019639940397353020015870024),(429,12027736546106405347334),(430,104581381609640741120475162),(437,8412562077158254928026),(439,1974329),(441,119311374540934),(444,8597218689972501356712),(446,1117024664621424808),(448,916113412467674390415538610231),(449,209530010094337335607088938098977896168170038042476561),(456,1080990361923018823),(462,138555110064257),(465,454634856505789181738788928763192979030086),(466,76473487373228242582053017),(469,5111781310923557689064354051457168),(470,316941969902739739748860043278),(473,76473450479740095230066868),(474,1117025214175879373),(478,299615645461891783584133873686),(480,299615645461932311582196629529),(481,132505983983792),(482,132506923598011),(483,1504246261309063238),(484,103915661402254),(485,1504246261309063182),(486,1504246261309030414),(487,1504245711217672206),(490,29319845659865329233436686),(498,1080987620124197008),(500,9298167937122211668057),(504,1085492868750647441),(507,139104060121269),(511,15100256337),(512,123159598211216),(516,1135039059909247105),(517,15503540359),(518,309521584070553927758970847288),(522,37783396411922196894187582),(523,1026924630164873363),(525,12470512453668838203410),(526,114861530230040104836759632),(527,12618036865563303231567),(529,990912328974688403),(531,37783101309056311812931632),(532,73148646149317537614151818),(534,1040434329468190862),(535,102264917344314),(542,1761415),(543,4612095886679368613917),(544,995412625906122888),(545,76473598085217882230980827),(547,134706416558269),(548,113643639274792352479641625),(550,8892357587952935305373),(552,80273879416966),(554,55617118538808251510825103),(555,1540279456911474758),(556,1540279456911474710),(557,1540279456911376406),(558,1540278906820018198),(559,15772434571),(561,916148777717380262761916383282),(573,12618117929805699014681),(576,38689869393186286123597850),(579,1135030266232520905),(584,12765664862997775466522),(585,8634112177563386011744),(589,1117015867454570701),(591,10537255051),(593,819754099772031030),(595,1286283),(596,1558296054712647754),(598,1558296054712582170),(599,1558295504352788506),(600,132505983885488),(602,1121521663621857452),(606,8929210537655118545042),(607,986403777450582091),(617,122407429003680743806222365),(622,76473450461725696653500592),(624,284754017687192385712879280150),(634,1121521666642018461),(637,139104060383445),(638,123709555286161),(642,106390084357094681826557981),(643,7140032177224344669734709418975264),(644,12987052816778052313120),(645,827014676889565655717609332750),(647,8633733831765856927850),(653,12987084341976316444752),(654,12987084341976316444704),(655,12987084341976316379168),(656,12987084341976047943712),(657,2535600817008393658009086796701713),(658,76473487341701395386130641),(665,194621209395299),(666,16242262243),(667,1228945),(668,38689611206323248063561770),(669,1859799),(670,8633783371911648034922),(672,7505115550092362133623752429551632),(686,5608458770086332391440),(688,136904500019371),(695,1080987619922960528),(696,8633913979049419554951),(699,27717009467),(700,7627077366491404415415201427030088),(701,13282196222757367775272),(702,1414234198319259698),(704,1085494517078294697),(706,9298280541963685331113),(708,1053944579802603662),(709,1080992019110232232),(710,1121521666641600657),(711,1531967),(713,63145347830456800377835441619514777626),(717,103367400792108542871592982),(721,9298244509318174343337),(734,145657470238023674397888280710453490106374),(736,4237315833064222388369022851401518292576829506),(737,4103505916690493054526937070523963172245274690),(740,1117025214511497389),(745,1139547061408850093),(746,4722803382616404246560),(748,1135039063399170220),(759,12322906976431257542670),(768,76171477310752275358351477),(770,7140022268266373270872677690245152),(777,136904298537113),(788,1026919682631073934),(789,13724936101522781667380),(790,76473745663680669208248497),(791,623994323983093688965452513322),(793,131956428898385),(794,123314123386405015691821122),(795,8265123232005697019962),(796,626472622208523650351406588084),(797,133055739748507),(798,130307833077937),(812,63145794043468081231188187460934246448),(817,1417373),(818,129205166858375),(819,36574286124867380379582496),(831,100953570727747032017616910),(839,2039977),(841,1085492869623144601),(842,28992077886),(847,12322933991431280402446),(849,14351864145614343323654),(850,14698127502),(851,626471413245788026278073835696),(852,14315123789751604543522),(853,14942159955973048975366),(854,15089733908562725388294),(856,1080983763846643793),(857,106390084321065885076029457),(858,3481969),(859,2842939),(860,3547451),(861,14020592919508079771708),(863,114852565094406981922807837),(865,3547409),(866,1121528813669064923),(867,9298240006267967209642),(868,129758144512187),(870,126455918239846),(871,1507473),(872,3514649),(873,3547417),(877,14499591230488700059682),(878,8929070911222122463402),(879,1035927981665894568),(880,14499591248083033849922),(881,9150639029324163661929),(882,1261707),(886,454634856505781752285016908601761049657410),(888,125356406612110),(889,9298276025712023183453),(890,1794187),(891,120410953179314),(892,3449143),(893,3547447),(895,1139547057247461528),(896,37783396492986988307603485),(900,14020088512500852293692),(901,132506252345520),(902,1035908187906162790),(903,3187043),(904,639039),(905,3187015),(906,129205166981262),(908,14942313105852063088706),(909,15052993570294320398402),(910,93696215411453014768295958),(912,1080944184179867760),(913,702641815480746012),(914,1080978823225868431),(915,1384601),(916,1116972981198831736),(917,3023183),(920,38688983890914605919617038),(921,3514703),(923,3187027),(924,1053922586415644778),(926,8892019777293851410572),(928,7708172398800220013494626989596701),(930,3514711),(933,103367622153040725921095702),(934,2332704912893443004169322554933270),(935,12618009843414642122777),(936,3514715),(938,114852565094406983399596124),(940,102815814008966),(941,68010194627865137105731722),(942,13355924648408021327914),(943,124806650757288),(944,4612122917624927993888),(946,122408203798455938494070850),(949,12987016787981637378080),(950,1026919682631073959),(951,3449191),(952,3481959),(953,284758551638698843234070356047),(956,3416427),(957,3481963),(958,8855419025868775497821),(959,14429593735),(960,222109000089699),(962,8855274888140710928435),(963,76170370064718250629636177),(964,1135030266030686301),(968,9335151511563211866284),(969,55616786497414924738887814),(970,8892393616199057277072),(973,15827788350986566361114),(974,74962403921718345767469234),(976,139103322112205),(979,2535600817311215543840439949131810),(980,1080966725309087856),(985,14429659281),(988,11585118278274758623261),(989,1139536065151049873),(991,15101296729),(992,15234998425),(993,4169401060405654708286),(994,576493741612089370),(995,4722929496601989447742),(996,28186771518),(997,28455206974),(998,316947410474810426097557692478),(999,12549873719),(1002,109412398870107956041179215),(1003,9150666023438097121409),(1006,614090803521236657895920746552),(1007,316944992623171196288982704190),(1019,684627416971264024),(1036,38689574245281106435366974),(1052,9298249016208954138736),(1053,103366643810474),(1055,1026919682899542184),(1057,9150566931049000927325),(1058,138554572283982),(1061,981864992377716826),(1065,125903880405126),(1067,1008927827197239452),(1069,12987016787981905813536),(1071,5132063720829625326874743373750480),(1073,2454431560583041301546289728946210),(1075,7896026202252887867535),(1077,1135006073687965820),(1081,73450877644759643297898641),(1084,1753174),(1094,9150593984536695742522),(1116,599228873367076038418098536498),(1127,59487983428382150590640564383324520527),(1128,9298276004824792498305),(1129,1932092624492707862),(1131,950353539753918598),(1136,22482518078),(1155,12322888959833724805134),(1165,136355549028430),(1181,100949475365906288218857546),(1182,125359158403281),(1183,9150621011627119288416),(1184,9150666047626010296409),(1185,3449209),(1187,1117024663614005338),(1188,1507497),(1189,13577312604388730871887),(1190,9335142475223409205418),(1191,38689426653311919024750614),(1192,36574286124865180886564896),(1193,9150566911255912357917),(1194,27717009470),(1195,13909362977973501091862),(1196,106390195037559124419862560),(1197,4722911482202137542712),(1198,9150593965844059193473),(1199,4722803380417380991008),(1200,104576031414278396255363101),(1201,8929282601847367581901),(1202,21270183533375360719076945436978380862),(1203,38689869460746876463071270),(1204,4722911475605067776056),(1205,4464634545523806371902),(1207,1026940026280878283),(1208,139104060407925),(1209,4612194984016132833342),(1211,28723642430),(1212,4722645736836559159318),(1214,1204366),(1215,10268819591),(1216,16711647401),(1217,102266796662930),(1218,1094477525801844870),(1219,1117024664419311718),(1220,74962255901851660701016143),(1221,139103926231197),(1223,9150638961153368858711),(1224,9335137998015148269772),(1225,7708187196958688130282974519984208),(1226,1139531662541144204),(1227,1026944424864342170),(1228,15705268371),(1230,123709018415257),(1231,1974456),(1233,846820506821127387566534443087),(1234,14429659278),(1235,14429667481),(1236,103365435662481),(1237,8634062595088545005674),(1238,1013428123927216264),(1239,1135030815786868892),(1240,1053962719596781674),(1241,9335079445721964552407),(1242,3514721),(1243,3481935),(1244,12765583798203610259485),(1245,132506252411081),(1246,12617867407),(1250,1134987379708313724),(1251,1008886590141939808),(1252,837749804301860922),(1253,837755852756664378),(1254,1135009373028253852),(1255,1139536065151606984),(1256,138554573168849),(1257,16980345005),(1259,1139536065151590554),(1260,10067066958),(1261,1085496718383653069),(1262,131951059804241),(1263,129207784136843),(1264,7822338331537795268742),(1265,2040035),(1266,16711590045),(1267,11585073225236054728730),(1268,8376924879037196996799359030321174),(1269,16980418780),(1270,9335065931624279081170),(1271,3449175),(1272,3383639),(1273,139103322177693),(1274,819735405792378934),(1275,1187863),(1276,1139536065151565969),(1277,1540269),(1278,2072749),(1279,1139536064883155144),(1280,102814740168732),(1282,3416445),(1283,9335147007963584798933),(1284,12987016787981636993041),(1285,1008905283852796000),(1286,138550546145404),(1287,4612122911575868964893),(1288,963869287847886934),(1289,14315123807345938333762),(1290,1058466323049701515),(1291,16980418748),(1292,10336018579),(1293,12550611091),(1294,139100771729562),(1295,1058470171877269642),(1296,120409073827982),(1297,102814740168794),(1301,127005405356167),(1302,16174776504),(1303,1532061),(1304,827016490425324027076103684110),(1305,1139542662825058485),(1306,109417084915129649931599914),(1307,14698070163),(1308,9187577545777718304952),(1309,3383631),(1310,1139544861915750605),(1311,15100256345),(1312,3416411),(1314,37783101309053563100954672),(1315,138555109933185),(1316,136355549806721),(1317,16174653597),(1318,16980517037),(1319,1135039057694302232),(1320,995414277253963912),(1321,9150670557827942711496),(1322,1139543212178546904),(1323,8486484121853924925523),(1324,13208413754460270542886),(1325,80273610948686),(1327,9150670557827942449320),(1328,9298240006262598221958),(1331,4722780864068645797914),(1332,3383659),(1333,614090800643112206592943570976),(1335,3449203),(1336,16175136941),(1337,13872496542762679066649),(1338,1540347076943732758),(1339,76171219020309195453202601),(1340,1053962723422060682),(1341,8892123369431062618246),(1342,11812520075),(1343,139104597278907),(1344,4612208498113751253054),(1345,9799065616),(1346,2332724718724998253256490438705158),(1347,14698127495),(1348,4722803382616941117472),(1349,14429692051),(1350,9298010295746184970396),(1351,309521583996816496009513918526),(1352,13651108582383788974135),(1354,103367622207080622914215958),(1356,4464621029226359275576),(1357,4612231017210124419128),(1358,4169401058206027333664),(1359,38690090731581227435180057),(1360,14698602643),(1361,11437733504907179655223),(1362,1026922431410020487),(1363,14429569159),(1364,2028448957264014187361744988487686),(1365,100949475365906288218857486),(1367,14698127510),(1368,3416435),(1369,114852675792886373519155245),(1370,8053899350),(1371,1134973634403524686),(1372,1135043453391888462),(1378,9298240006267967250602),(1379,13651153631026661179442),(1380,1008926723457204320),(1381,316949223900415307494430392345),(1382,1053944579265749130),(1383,11208343687),(1384,117570471080877648846643206),(1385,1053944578527314058),(1386,9298244482926741102748),(1387,1532043),(1388,8264843959346414444571),(1391,1417358),(1392,12765664863547799822362),(1393,1053944578527281167),(1394,76171219011303095710089382),(1395,11409891470),(1396,16242229475),(1397,4612231017210392854588),(1398,1053944578527420558),(1399,15771943051),(1400,9335169527061367455961),(1402,1117024658647949328),(1403,15503540393),(1404,13577366650333239574576),(1405,1085492869623152855),(1406,9335137992517053276377),(1407,139104530170037),(1408,1139513522142937256),(1409,1026944424662982860),(1410,1121521666642092236),(1411,1026944424931451080),(1413,6774919088359793276237139554197518),(1414,38690090862199362336251929),(1415,1117024659453255708),(1417,1482928),(1418,454635022720153215127120197213664087130129),(1419,1117024661466521658),(1420,123709555024025),(1421,27918336062),(1422,35063091961364546388115530),(1423,15100223569),(1424,846853145309220565352855535686),(1425,1116996073896181912),(1426,1085492869623087313),(1427,10537279627),(1429,1504253408134668358),(1430,15101264077),(1431,1117016417008984216),(1432,12618563858742213533766),(1433,846849518089030855946956030024),(1434,5111697105610750441275393653063712),(1435,80273946493006),(1436,1507501),(1437,15101296841),(1439,1540153),(1440,12765561280206010277917),(1441,4722888963654916128830),(1442,139104328573109),(1443,316946806011882599434980302862),(1444,316941969755201819257287737366),(1445,15503589511),(1446,1139544861244612796),(1447,1187979),(1448,123709823754385),(1449,36574175471427282584936465),(1450,7140032168157253376597763792961568),(1451,27808651491857247890653213),(1453,693282995252667918627511648273),(1454,2028466290842674116885172300431366),(1455,76171182131347190468673708),(1456,120409141239986),(1457,132506990739625),(1459,13356005721448725102666),(1460,2028466291749516060052333485178886),(1462,1026944424662892697),(1463,132502963167313),(1464,96768433021074),(1465,37783101309046415067316241),(1466,4464548965584470523936),(1468,9335151511563212128465),(1471,16980050077),(1472,4612194984014522073136),(1473,9335151511563212128460),(1475,12013748371),(1476,118207634554904),(1477,38689205305889983759122461),(1478,1062978719844090065),(1479,38690090862199910749888537),(1480,10336018567),(1481,1441849),(1482,8671005642625155178664),(1483,16174940329),(1484,9298212975317508284491),(1485,13208413754460270772294),(1486,129207784661131),(1487,1139547611231781084),(1488,1058469622188753101),(1489,129208119943337),(1490,16617114724944771795730637837180223498),(1491,11812397191),(1492,76473450448211049077776560),(1493,1139544312226996437),(1494,1062978719844090060),(1495,4722875446807511941168),(1497,1008921229187932304),(1498,102816283861146),(1499,12550815901),(1500,16175169705),(1501,74962256262134682551304224),(1502,11611119761),(1503,1228939),(1505,8117522241875204046988),(1506,1026944424528289937),(1507,1116995522328051832),(1508,309520072839564486373655674928),(1509,11437499272096421175318),(1510,1228815),(1511,188022327369750),(1512,120960976576539),(1513,871584749912845593437014818848),(1514,4722884429816101527578),(1516,1058470171877408877),(1517,1135026959375114318),(1519,8855274878243026100282),(1521,55497419007054343473973257905663180870),(1522,8929070911221921120426),(1523,8634116660276386693289),(1524,9150521906047507890285),(1527,1139513521605910652),(1528,9298240006267967611082),(1530,12618009843415447429145),(1532,837768498281513018),(1533,2028466291749552967052931537059858),(1534,297137346941367964621597106216),(1535,9335137998015014084826),(1536,2535581007851665260734022372622370),(1537,15200662114420969373776),(1538,221207),(1539,15385161086953331720252),(1540,316949224343263281998092230681),(1542,111225787599529900205940815),(1543,886401642377635721902182555727),(1544,1139543212648267957),(1545,11585406521845049909274),(1546,3813556033751113162182670510907454),(1547,121510666264719),(1548,38689205292378635322466321),(1552,846820508149126327687409426454),(1553,16174776465),(1554,12322861933837510909966),(1555,103375480398456633684475911),(1556,127005405561001),(1557,499769),(1558,41210936217145906969877612866856222776),(1559,1139534415615557660),(1560,9298140877039728304144),(1561,129207382007947),(1562,7140032177226632102037444595818528),(1563,16979828793),(1564,916177787583101432530488442964),(1565,594258372572334214981888966718),(1566,16174743697),(1567,9150292205975515480184),(1568,139100771664026),(1569,1089975025887764626),(1570,8929066404872709161106),(1571,8929215044004330766538),(1572,8929282601297611768013),(1573,15101198425),(1574,1085492869623152852),(1576,13577366650333038387277),(1577,13577366650333038239821),(1579,9298244509318174605513),(1580,1139543212648308937),(1581,47153715432770366409023521),(1582,73148646153823890047664332),(1583,188030850195478),(1586,16711549081),(1587,9335065932722649645114),(1588,1139539913509396685),(1589,128655344214185),(1592,7505090788874315469965556129333298),(1594,16711639221),(1595,130306826453197),(1596,1932092074401251350),(1597,100065759191064),(1599,123709555286215),(1600,38690090776630969282052128),(1601,810742502202212376),(1602,1121523865061097589),(1603,1053941280395296874),(1604,1974460),(1605,626472622208501129055070486728),(1606,4722888963653842223154),(1607,129207046324394),(1608,1026944424058880157),(1609,16174489745),(1610,16711647385),(1611,12349513885),(1612,1932087675817869326),(1613,16174940333),(1615,1094477525197996179),(1616,11812544665),(1617,111829881547431942942285874),(1618,7379494858986439647366),(1619,1026919682631098536),(1620,13355924648406880313355),(1624,98967590600782),(1625,12618090910408166268950),(1626,12618090910408166268998),(1628,8486340029207381065789),(1629,123709756670157),(1630,972892429752672403),(1631,75264561522086766345658570),(1632,1139547610225058000),(1633,139103322202320),(1635,1139547610761625781),(1636,8966176068549947244678),(1637,1139544312226742453),(1639,2332704912893443004169322554933273),(1640,16443211957),(1642,16980582641),(1643,1974501),(1644,8412728729038446862481),(1645,12323069112615382417487),(1648,1035929631336038570),(1649,121510666264714),(1650,1008926170479853643),(1651,129205167079578),(1653,11141259406),(1654,114852675792881974466011165),(1655,2535600816102142132265419658395682),(1656,14020088508100255383581),(1658,1026944424931295389),(1660,102816485294234),(1661,1117015863091470423),(1662,13651153631026661310546),(1664,120409073991837),(1665,16174629030),(1666,16712081577),(1667,11342651537),(1668,1121521663957401772),(1669,11812520081),(1673,120409074057386),(1674,1035927981263011974),(1675,8671005642622873198726),(1676,9335151508263737630897),(1677,120960977617043),(1678,139100771729578),(1679,1053944579198648486),(1680,132502292406414),(1683,614092012594657280801826586802),(1685,1085466478055358632),(1688,1058470171877130378),(1689,12765628834750780792858),(1690,12617949337),(1691,12147990681),(1692,1094478076094660755),(1694,11812519979),(1695,76473708765682324488282265),(1697,103366643761299),(1698,9298239976027773534337),(1699,66498447057536491931697290),(1700,11811512359),(1703,11409670183),(1705,1089973926375932043),(1706,8265109701964690702432),(1707,98416425255046),(1710,67707889381477186628796509),(1711,564568365803622983227350941789),(1712,111829918476942290041921591),(1713,1008905284121591904),(1715,11437499272096421175334),(1716,123152886276113),(1720,963870386017198219),(1723,8264830478787793731680),(1724,11585118260682304167978),(1725,139100771778736),(1727,13651113095330943262770),(1728,38689574240771459292577806),(1729,12322906976431257542726),(1730,111225898279992691517685777),(1732,12550643862),(1734,11812552719),(1739,125356406612103),(1743,9298244509318241452204),(1744,6863008549519725232191),(1745,837769596048105535),(1746,47153494062834282639663137),(1747,1228935),(1748,1253511),(1749,981886985562701887),(1750,702645114417979425),(1751,14698094739),(1753,12684992647),(1756,13208332681419566997542),(1758,102814606057614),(1759,12147900559),(1761,14429921343),(1762,132502762340498),(1765,12416532649),(1768,1896078671618916402),(1770,139103993348269),(1771,102815948292238),(1773,1134992874514653275),(1774,1008891537675518010),(1775,6641602578040726118458),(1778,9150287705671201398812),(1780,846763051541749900),(1781,8892375604000980631728),(1782,1035926881885814886),(1783,1139544862318485692),(1784,4464548965584940433470),(1786,1121521663957368967),(1788,1417387),(1789,16175112400),(1790,11812577446),(1791,7505115550093248009750285254524978),(1797,1540241),(1798,1135026963334570077),(1803,9298248963432396005392),(1805,9150688561780017922200),(1810,16979959953),(1811,53199082445646305766228104),(1814,6789199049178161004692),(1815,2028466291749516073564784185065478),(1817,76473561182700542774050987),(1818,9150422813659485626426),(1820,8412557568058988847247),(1821,122408351372412926619615298),(1822,1053969871657287846),(1823,12550561934),(1824,129207784521915),(1826,8670951592830543413382),(1828,1117015867252736089),(1832,131955691233424),(1833,120407731691654),(1835,963853889651286094),(1836,1135039612953878697),(1837,8634085150470546735193),(1839,16980050093),(1840,12617998493),(1844,1121524962492252266),(1845,6862873421734660751393),(1847,136901748301977),(1849,1026944424796725402),(1850,1026944424528707788),(1851,8412728729038447386839),(1853,14020088508102268911676),(1854,10268844167),(1856,123315045737123898500644930),(1858,123617129618052973334986786),(1859,10537345171),(1860,1261713),(1862,1914089222441812010),(1863,13872496542763753201720),(1869,1026944420635943057),(1871,1026944424863801489),(1874,1139543209359646889),(1875,1139543209359573161),(1878,108211921663782136048042022),(1883,129206173704365),(1884,684613669787197518),(1889,1121521666642116753),(1890,1139547610225057937),(1898,3288653839),(1901,1693423836756484184),(1902,1080992561818869838),(1904,810742502202245148),(1905,1080962878159519856),(1906,111829881506892948957519927),(1907,8633783376859517468778),(1908,9298244509318241558704),(1909,9298212975316300472413),(1910,98416626581638),(1911,1026919682966642856),(1914,1053910490579599466),(1916,139103456174248),(1917,1139544862251368629),(1918,138554572284001),(1919,16980025497),(1920,12550774929),(1921,981883686357368922),(1923,1116976276981882958),(1924,9150422813660022513722),(1929,54408008319310178454085665),(1931,9298275991627162722397),(1932,1134992874514653262),(1933,16711491729),(1934,9298239962829606887517),(1937,702645111263707169),(1938,76170370100764090078830625),(1940,8855139800492855271457),(1944,8633927499195157258346),(1946,7896044216647773003834),(1948,7895909108658951888924),(1949,14698029195),(1951,594258372572194600644392763425),(1953,8043618171440365453455),(1955,8264848490437457002592),(1957,74962256266689966742110352),(1958,9150548933144977547322),(1959,963870386017124486),(1961,1876080),(1962,125908779761722),(1968,1026944424058912921),(1969,1085492869623152793),(1972,100949475365900790123339790),(1974,8486484144393913065499),(1975,8265105217604838694970),(1976,8486466127797655748697),(1977,76171477058551796005568664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457317 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c941da85c70311 0x2c0c24580ad101e 0x2b632684851012 0xb0a062c2ff15d5) (w 0x163c3fd40d18c36 0x149429540d38006 0x25ac30d8815139e 0x2024244846701a6)) (q (w 0xd42458813101e 0x386326880b0c92 0x180c12c82550579 0x1dbc5378ab3038a) (w 0x186c4aa87c90f6a 0x1fc40a86971536 0x201c3fa80350a62 0x192400188131016))) (q (q (w 0x3842428b250ff6 0x2c0c056880d0c9a 0x1fe233848b1012 0x2c94245864d10bd) (w 0x2b6404848501c2 0xca42fc82f70d75 0xab432d85670482 0x25544ad87a30f6a)) (q (w 0x38459284670b1e 0x1a5c03f8809090a 0x122c40980ad102a 0x386324803480ff) (w 0x205403f80f98c36 0x1fe2458813015a 0x367a056c0f91025 0x2a41208ee9009e)))) (q (q (q (w 0xdbc32e8567009f 0x1a5c06989550f46 0x2b640a80ad1026 0x20ea090c44d0fe5) (w 0x130c17b85270bda 0x16bc3da87c70cf2 0xd4364861b12aa 0x1fc0fb86490a76)) (q (w 0x204c06988150d2e 0xbfc09040ad815a 0x1fc40484c30cf6 0x1fc4aa87b50a52) (w 0xc40988150d2e 0x205407c80ad0ff6 0x360a056c6431026 0x295405640f991c2))) (q (q (w 0x14da056c07f1012 0x14c43ea41219712 0x1934574827282ab 0xd430d8a81101a) (w 0x2b43248815101e 0x204c29484c301a6 0x2d14591418980fe 0x2a40568189061a)) (q (w 0xbfc3e241898c86 0x74c69e41b18d32 0x2c4c17b82d305b6 0x1ae412c832d065e) (w 0x2a43fc80d30d2a 0x15dc3c185e7045a 0x6243fd8649006a 0x193440583d10ad2))))) (q (q (q (q (w 0x203c32188130d3a 0x1fe03f852d015a 0x2b66b38d4905b5 0x62612c86fb0d72) (w 0x63a0e1ce2f08b9 0x284a0e2c12f025a 0x4820f6c4c5098e 0x13b44ca4121894e)) (q (w 0x82c5e88c8c83e7 0x33bc4c9420584b2 0x197428c851508f2 0x1e8c3ab861b1536) (w 0x84634d89550f6a 0x2a8409986e50fed 0x2a843fb422f950e 0x8bc6d68f3b0efe))) (q (q (w 0x18408d422f900a 0x1dfc3fb808102ee 0x46e07d853680c3 0x18c4719406180c2) (w 0x8e41198b0106ae 0x8c618683230482 0x90411c8b451601 0x253212ac30d065a)) (q (w 0x2a4118825503de 0x203c074888083df 0x200c23b88f08463 0x95622d845d081e) (w 0x97652a89b315f5 0x97e2728afd14a9 0x99e0d381a111a1 0xcbc22383790cd5)))) (q (q (q (w 0x1a643f542778656 0x1a6444042818fe2 0x246214cc0a9110e 0x221214dc90d0d32) (w 0xaae05488810d3a 0x10215ec6470069 0xb0e111852b09e6 0x2572187c4e50975)) (q (w 0x249a191c31b062e 0x23b2194c92d0d32 0xe2c5cc83578d32 0x1a846b143298652) (w 0x275c4a343619dc6 0xdb6524811f024e 0x5c4196831b06c1 0x18fc01a436f84b6))) (q (q (w 0x6840d287d686ef 0x18c477d4379834e 0xc6c18b87d68727 0x6840d28d44873f) (w 0x190413b43b5834e 0x25f40a6817684ef 0x226c34c88a087c7 0xd5e1ab88f287df)) (q (w 0x1a0a000c3e10001 0x153c2a683b509ca 0x39444b78cbe8833 0x13946618ec50a52) (w 0x2ce2210c4190c7e 0x113605488d105a6 0x4d2250c69d101d 0x128440944ab8986)))))) (q (q (q (q (q (w 0x99e0d282668943 0xd82266c24b1941 0x292227cc2cf0596 0x2d143eb450d9912) (w 0xcb412082330472 0x1f5c519832a8a33 0xcb412082330472 0x8e466887d68a4f)) (q (w 0x156e19682410466 0x15640c2854316d1 0x1dbc047829d1682 0x1cbc36186fb1482) (w 0x241c1a987350e5a 0x1d3401a8647130e 0x2541c6838701d2 0x2624647852f0432))) (q (q (w 0x87448d83991a62 0xab40fc83e300f6 0xd8c0be81270656 0x13cc27b89cf161e) (w 0x2d3434389470986 0x144405485270ab6 0x2bd41bc82ab045a 0x1f5c77f84a1047e)) (q (w 0x2c5c28682330472 0x1a4419682410a32 0x70666a81c08943 0x26040e089f31dc1) (w 0x13e4195450d8942 0x14662508cd513fa 0x3c0c26184e1185d 0x2545a6868701d2)))) (q (q (q (w 0x119c24584950cd2 0x190c04a45278946 0x13947818127199e 0x149c28685290986) (w 0x320c58084a317f2 0x18b415682cb006a 0x32544fe832d0656 0x33544c080a90a32)) (q (w 0x1084085450d8942 0x1bc465385ad1982 0xb2c68484f90ebe 0x285c2508cd51302) (w 0x42e4fe832b0a1a 0x42c5d484e51491 0x12840d0895c8943 0x42c18b831b09ca))) (q (q (w 0x49c66780948943 0x3c0c6418643006a 0x18fc77084a317f2 0x5c463284f90842) (w 0xc7418d80a919aa 0x42c261830d062e 0x261a27cc32f055a 0xd44c489070c8e)) (q (w 0x29bc04a8ee51236 0x1c0c297853b136e 0xb7c03d85a50e0a 0xdb411481e5182e) (w 0x251c0e98dcb0586 0xbdc1bc839f161e 0x1284197831d0636 0x13bc288810b0d02))))) (q (q (q (q (w 0xb0e05484f904da 0x54c75284dd14bd 0xdb60858681061a 0xc341b682c3162d) (w 0xb0e27c832f0216 0xb0c4ae8ea51491 0xc5c18d832f09f2 0xd2161c10b061a)) (q (w 0x3a9c524436d8c12 0xb0c4f5883f061a 0xde608583170636 0xb0c4f5827f107d) (w 0x9fe08583170636 0x39447a586491915 0x14ac0e982290112 0x328413f832f1676))) (q (q (w 0xb0c4f5883f06f2 0x9fe08583170636 0xc6c16189eb0969 0x9fe13f810b062e) (w 0x49c4f386b70921 0x3c0c01a8385012a 0x108431f80530c86 0x3b842518bf906c2)) (q (w 0x90411c839f1df2 0xc6c17b80a904fe 0x42c1868317063a 0x330c2728d1884ff) (w 0x328c3018f030c32 0x190404a86cd0a62 0x9fc64380a90c86 0xd841cf863f006a)))) (q (q (q (w 0xc5c18d82410472 0x10644cb42c38216 0x47c0938f0309ca 0xb0c3cc86b913ce) (w 0xbdc31f803504b2 0xd8418e8ee1073e 0xc5c18d82410472 0x49c17142c38216)) (q (w 0x3c0c6f681e5081e 0x106432082eb012a 0x3b8466a80a90c86 0x20fc13f8c87063a) (w 0xd408583170636 0x18fc01a82590c7e 0xb8e16181710586 0xe7a1b0c2c3065d))) (q (q (w 0x42c18b831b1a56 0xc34635836086f3 0xb8c1bc827f0216 0x3a9c191427f8586) (w 0x292408582c3061a 0x33541b742e384fe 0x42c18b827f05c6 0x3354136427f8586)) (q (w 0x5c4155426d8152 0x9fc251823904da 0x42c18b831b0152 0xc6c3478bf884db) (w 0x42c186826d062e 0x9fc7538b1684ff 0xc341368bf90472 0x42e085831b062e))))))) (q (q (q (q (q (q (w 0x9b6085899f0739 0x71402380dd02cd 0x2a40468f73031e 0x2b941338deb1b96) (w 0x13c4ed80770452 0x74c53e819d1942 0x9b40f085f707f2 0x42c523839d0482)) (q (w 0x904589844c808f 0x376023810b073a 0x110411280f10319 0x140453d820d024a) (w 0x36a446886930962 0x3747b182c70162 0x904023832d1626 0x42c523839d04ce))) (q (q (w 0x2e206ecc65008f 0x351424c8c950512 0x8e4119823f04b6 0x42c16880dd0482) (w 0x9dc29440b9808e 0x206ec0470c7e 0x90411f82811dfa 0x23c06d40018216)) (q (w 0x1cd419b88690d86 0x8641e582bf09aa 0x16aa06dc17d0216 0x96c261852b13a2) (w 0xdda10cc3850216 0x36c194821909c2 0x119c14d84a5024e 0x96c245809501d2)))) (q (q (q (w 0x42c14c80a9008e 0xebc06184b881b7 0x2c1c0a0852b02ea 0x2bc00080db06ae) (w 0x8b403d8dbf108a 0xae4138823f0502 0xcac18383ef192e 0x37424a83b5160a)) (q (w 0x8e41198d450812 0x11c085824104b6 0x3d3c017822a8003 0x374245800102f2) (w 0x8cc12d8a4f0812 0x42c05482410472 0xbaa000c0b9008e 0x402380a902e2))) (q (q (w 0xcbc11c80dc8003 0x96c000820d0812 0x42c1da85610216 0x342205cc001008e) (w 0x11c197832d041a 0x36e12081530002 0x83420440b98172 0x42c06d832d065e)) (q (w 0x35c41f140db8002 0x2a418a830702f2 0x11c05c825b0932 0x18fc02340dd8216) (w 0x312437a8acc8433 0x87410c832b01ba 0x10240008239194e 0x122c1da8b050466))))) (q (q (q (q (w 0x90402380b904b6 0x158205cc10b01b6 0xed465380b9060e 0x36c12082390466) (w 0x608580470002 0x3b8c1398117190d 0xbdc183886b0ebe 0x8e411680a90062)) (q (w 0x32c2023c0010466 0x4e41398c8716e6 0xc4435875f1dc6 0x2d841d540b98152) (w 0xcac05c82cb04fa 0x8e4119823f008e 0x245c17d4047845a 0x360447840b999f2))) (q (q (w 0xa9206dc0011256 0x26140468db315ce 0xbd467c82f30172 0x2e407e8c428173) (w 0x1ca206ec2f3000e 0x363207ec0dd1a86 0x19bc4988051047a 0x219448a88b502aa)) (q (w 0x1f245378603122e 0x14c41c58595049e 0x42e00087cb0ef6 0x232c0858c411271) (w 0x248c06e872904c2 0x23c2085c0b9006a 0x324495810b14f2 0x24e2085c0dd0e52)))) (q (q (q (w 0x108c26186810cfa 0x1ec1e7835311be 0x16bc10d82a5016e 0x390450f86c9070a) (w 0x255439987b50216 0x2ba449188cb12ee 0x37439482610172 0xc400080fd05ee)) (q (w 0x2e606e872904ca 0x245c05c8cf905f5 0x39ec25f8b668173 0x2e605c82f481bb) (w 0x33e417983110549 0x23c42078ab481fb 0xa92085c0b90aa2 0x7dc67c80b71bae))) (q (q (w 0x45c17282f4822f 0x45e08b808b03ee 0x45c10cc08d178d 0xf441f08be8822f) (w 0x24ac47880db0a72 0x5240ba423d8002 0x1ec0f2821d047a 0x45c46582190b1e)) (q (w 0x1fbc045808d0e52 0x324689423d8112 0x324442140c994f2 0xa9c07e893918ae) (w 0xf841ef89311202 0x42c06d881907a2 0x327c01a80c911e2 0x245c03d823d0172)))))) (q (q (q (q (q (w 0x232c10c858f1256 0x22c0468729022e 0x3f600080890fde 0x2282085c1830fed) (w 0xc6d5801f803e 0x86611f8c64822f 0x17bc2d88c070e59 0x44bb423d8002)) (q (w 0x9860008bae84b7 0x249a12ac34b04a9 0x186c5a142658dc6 0x1f1a133c001081e) (w 0x9b600084d10b72 0x3c8a138cbfb0795 0x192c01a427793ca 0x98e131803484fb))) (q (q (w 0xd213fc6170069 0x17ec29a4281930a 0xa6e30780348533 0xd2153c6110069) (w 0x17ec21542ab8c1a 0xafe00085208573 0x197a161c0010a39 0x433042c78002)) (q (w 0xb96000865a85c7 0xd2175c0010cb9 0x185401a42f3884a 0xc8e00085e48623) (w 0x19da194c0010bc1 0x433e43578002 0xdbe00085e286c3 0x147a1bcc0010cf1)))) (q (q (q (w 0x428d439d8002 0xeae000867a873f 0xd21dac5fb0ca5 0x17ec13743ef8c16) (w 0x102600085e684df 0x2d2220cc5fb15d1 0x454444218002 0x109600089788847)) (q (w 0x2a7a215cb9f0069 0x281c01a44418002 0x12860008954889b 0x15e2251c00112b5) (w 0x434a44b18002 0x12fe00087c8896b 0x1f2a26ec0011635 0x440c44f98002))) (q (q (w 0x14660008b0c8a1b 0x1d0228dcbab0069 0x17ec62e451d8002 0x14862fd8c468a3f) (w 0x1f32293c5fb1891 0x17ec64545358002 0x156e2fd8af08a73 0xd22b1c0010aed)) (q (w 0x44af4137826e 0x15de2fd8c448adb 0x111a2bcc5fb1aa5 0x17ec31d44478bf6) (w 0x161e0008d808b07 0xd22cac00112cd 0x45a145b59a72 0x17460008d848b9f))))) (q (q (q (q (w 0x17522ebc5fb1c2d 0x17ec41c45d58002 0x17862fd86008bbf 0x1f122f1c0011595) (w 0x439845e58002 0x17a62fd8d3e8bcf 0x2e2a2c9c0010b25 0x476d45eb8002)) (q (w 0x170600085c08bdb 0x2f4a283c0010a0d 0x45ea45f98002 0x9ee000827a8c03) (w 0x61a0fdc5fb03f5 0x17ec2e941878002 0x18260008c2c8ba7 0x37fa305c0011869))) (q (q (w 0x44b4460d8bf6 0x18460008cec8c1f 0x258a30ac0011875 0x407346178bf6) (w 0x14962fd852481cf 0x299a0abc5fb02ad 0x4240461f8002 0x10a62fd84288903)) (q (w 0x2f92316c5fb0db9 0x1e7401a46318bf6 0x18fe43980348c77 0x82a154c5fb0551) (w 0x17ec160420b8002 0x27401a42c18002 0x191e000894e813b 0x1f7a0f5c00103d5)))) (q (q (q (w 0x44ac46498002 0x76000801c8c97 0x118a329c00116a9 0x459a44638bf6) (w 0x110e2fd84428cb7 0x2421d2c5fb0749 0x464640918002 0x197e0008b468cbb)) (q (w 0x31c225ec5fb0979 0x453546618bf6 0x19d657f80348cd3 0x2e3a18fc31f0069) (w 0x17ec45c46778002 0x460446798002 0x18e62fd86388cf7 0x1f233ec0011829))) (q (q (w 0x414a407d8002 0x18160008604852b 0x142343c00112c9 0x41d640518002) (w 0x87e2fd821e875b 0x9aa346ccc90069 0x460c426b8bf6 0x1a62fd80688d23)) (q (w 0x3e22fdc0011901 0x432c40f98002 0x600082048cb3 0xd2102cccb0069) (w 0x336474f40358726 0xae62b782b88727 0x1d722b7c9531201 0x347413946958a62)))))))) (q (q (q (q (q (q (q (w 0x2dc40c881930482 0x6460fb813f0286 0xbec5d184190d19 0x33e40b985490ebe) (w 0xf120b9c1f70322 0x5cc36482730a9a 0x10f40fb81911882 0xa46120829085f7)) (q (w 0xa4234bc19d14ed 0xdac6bd469985f6 0x54c34c8c41061a 0x1bdc425436b8482) (w 0xf84399824f0bde 0x296c390825b084a 0x27d415b80110e72 0xc417080e51712))) (q (q (w 0x5d403d808b01fa 0x2a421e81771d12 0xdae321836b05f6 0x96a34cc4a10f69) (w 0x25e04b84d50f36 0xc34054818f0c61 0x47c04b89c50336 0xbec39c8a231402)) (q (w 0x4fc21e814314b6 0x240a17dc0e106d6 0x23345cc87f1184a 0xbfc2c982de86d7) (w 0x345a16fc12709aa 0x10922c9c0050116 0x14c4746463184b2 0x11c4478469b89f2)))) (q (q (q (w 0x7c447469d91c6 0x7740eb401f8006 0x1a863bf8f4683af 0x1abe44886370845) (w 0x226c4488a9d1115 0x10c16481148d6f 0x18ec30c84a28d77 0x11942c180e08c77)) (q (w 0x126e279849a8d83 0xde2365c1270901 0x28b42f982f70b5e 0x13ac29046cd8482) (w 0x2f0a1cac343072a 0x351a1dcc3490772 0x12142228d710136 0x5dc0ba83b90686))) (q (q (w 0x4cc2738b3b0a56 0x32cc4f784be8137 0x148634382e48773 0x8ee0db823b1a15) (w 0xe7a343c31d1c15 0x27c4bf46d58eae 0x14b4528837b0086 0x10e309849905a2)) (q (w 0x13e204fc1331ce5 0x172c5b6437b936e 0x14a44c58b230d12 0x1752309c4f7063a) (w 0xf441cf46898cde 0x1b6608f86008daf 0x1aba36ec40f0cb9 0x20d2357c89f1ede))))) (q (q (q (q (w 0x15be2ea85fb0ade 0x238a176c19d05d9 0x49c47846e395b2 0x9040b146e7906a) (w 0xc0f7889682c7 0xbf42df83608dd3 0xd6c38f86e10db6 0x860e383670042)) (q (w 0xee552803b0239 0x10920e3c4711531 0x31ec4018481180a 0xab43fd82590152) (w 0xc4c0548b7f004e 0x96444742fd9012 0x2242189c4250772 0xc705835b9cd6))) (q (q (w 0x2f2c239889086cf 0x12d437d8c370626 0x7bc01380e906ce 0x17417e80a9063a) (w 0xbf626184f709da 0x28ca189c1090771 0x90410e83679a62 0x271a2dfc0a91646)) (q (w 0xcc655381790662 0xc7429d86430b7d 0xc7419684f70662 0x1a1c5bf84ed1516) (w 0xa1405045bf85fa 0x16fc097849f00ae 0xc7417e8a8b16fe 0x28607d8d5480af)))) (q (q (q (w 0x14dc0448d710429 0x27e4111837f1606 0x2a402b8215939e 0x1382111c4f309de) (w 0x49c0748ccf0212 0x179417b86848213 0x2c045fc812704b2 0x6842a7854d1056)) (q (w 0x2a40138057034e 0x852111c2231c4a 0x2a402b822311ce 0x85627984e509de) (w 0x1f84412817d1005 0x7bc08487d88447 0x5f4054802700ba 0x2a6408384248213))) (q (q (w 0x1f64083c00304b2 0x1f9c15087ef0552 0x97432686430fd6 0x130c0be87e50212) (w 0x139411180a9004e 0x41c40e410980ae 0x20b441a82a9056e 0x97432686431062)) (q (w 0x15c41580a9004e 0xc4c21241078212 0xc12c825d81d2 0x41c02e81ef103a) (w 0x88c05480270212 0x41e02b84e5042a 0x1740f786cb0ff5 0x41c069807f0fe6)))))) (q (q (q (q (q (w 0x15c26182150446 0xc5c70540d389ca 0x1041f88f3e820f 0x207400181071e26) (w 0x5fc41581ef1e72 0x1c8a084c33f067a 0x3cec084877f1542 0x34c71284c310ae)) (q (w 0xcba084c17f00ae 0x3c4c12480a303be 0x2040bb8059020e 0x38943bf811b0e46) (w 0x9245c9411b82fe 0x41c37d8f131796 0x3a440e8cb30e8e 0x46c02e81ef1e72))) (q (q (w 0x20ac08489ff104a 0x3894054802702fe 0xab4212410980ae 0x358a08dc249065e) (w 0xc12c811b020e 0x1740f780e91122 0x42471280a9004e 0x28429b410781a6)) (q (w 0x4240838b4f0237 0x1ae4609410781a6 0x2d0409387531c16 0x392436b4109881e) (w 0x9240b88041136a 0xc5c4f38f130e0e 0x77e054802705ee 0x382c0ef811f1d11)))) (q (q (q (w 0x42440184e909d6 0x18402e81ef0ff6 0x389408388050fe6 0x34c05480270986) (w 0x5f4413410780ae 0x4266d687e3100a 0x15e02b80d3020e 0x5d40bb805f1aed)) (q (w 0x2b22069cdaf097a 0x238a069c0d31b52 0x224400180d30d96 0x15c261805d03de) (w 0xb2450540d3904e 0x38b2083c66d059a 0xc6c18b8d6302b6 0x5d4083832b065e))) (q (q (w 0x34e02b80d301ee 0x41e09c81811dc1 0xcac18d83170e4e 0x1f620adc0d300ae) (w 0x41a0efc81d0302 0x56c16682c913fa 0x3d2069c05701a6 0x5d429686c106e2)) (q (w 0x17420180f7091a 0x368409386cb0c3e 0x36a47818ee117f2 0x3bfc4fe84c30e4e) (w 0x15c06984e50152 0x15c33689fd17de 0x103c13a8cb281a7 0x85618b8d6282b7))))) (q (q (q (q (w 0x173a124c7750961 0x2cca13ac4070872 0x36f40c64285881e 0x1fec30d8522831b) (w 0x207444588910fb2 0x1462150c89f1142 0xc400f42a98c36 0x226c0ef830485fb)) (q (w 0xc16450881d1116 0x3c0c5fc8d5f0d95 0x3a45e543139dc2 0xdfe43b8891067f) (w 0x2b221cca6f097d 0xf4432940ad84b2 0x240de8dc4893f 0x15743f14009800e))) (q (q (w 0x1e419e81d48963 0x8a410780451c4e 0x1bcc48040459456 0x1ce41c58a5a80f3) (w 0x47c09f8a230922 0x75452084dc83ab 0x1e24724839e83ab 0x11c320862f0c66)) (q (w 0x102c6d4875703ca 0x25456b81d50942 0x2a40188241047e 0x11e0bb81470262) (w 0x5e402386650321 0x40a023c1ef02ee 0x8a40de842d1c7e 0x8a40de818d0152)))) (q (q (q (w 0x3962023c04715ae 0x54c64481611746 0x95471e41538482 0x40c0f089ef0292) (w 0x5d419784bf01ca 0x30a41748ca10062 0x2543208ba3036e 0x239a0a4c08d0152)) (q (w 0x1784110823d0192 0x190409f8c871c7a 0x214c13983e106be 0x4e477183410a96) (w 0x20fc658875f10d6 0x23403d8ad70292 0xc1c17b81530112 0xf845c08c868193))) (q (q (w 0x4e4771803104e6 0x8e45068cb10ebe 0x2a418380c9045a 0x7bc02381530112) (w 0x2a4316832a8193 0x11e02380c9137a 0xf2c0be83d70705 0x3a2403d87d90606)) (q (w 0x2224449871102ee 0x1f62064c003107a 0x1ec4488e6b07aa 0x207435284e71d12) (w 0x130c1c287090192 0x13043698a3b140a 0x1ebc3d187a50976 0x38d415484490806))))))) (q (q (q (q (q (q (w 0x227c3fd80e9056e 0x36bc21740c98006 0xe141d688908293 0x130418784c301a6) (w 0x1dc06181f30976 0x5d4217807b0fb2 0xe540fc81771d12 0x21e40a480c91142)) (q (w 0xafa069c0030e22 0x1c44448835b07be 0x9c20a9c0030fb2 0x1a444d869f07c2) (w 0x18744db875702a6 0x2a5433d874313e2 0x2bc07887fb1c6a 0x10bc03d87d901ca))) (q (q (w 0x1c440bb8e8902ea 0x227c41e8893112a 0x34c6d5801f0006 0x1904001886d10f2) (w 0xfdc14640d3808e 0x1bc42b2859f062e 0x5e45d381bd0816 0x272413782a10196)) (q (w 0xd2c30c810d1b46 0x1b4c0a081450266 0xb0421089510ace 0x54c1ef81010ec6) (w 0x1c4444a87d906b6 0x1fec15b80e91c6a 0xc448886d113e 0x89c0e280448197)))) (q (q (q (w 0x22411d8a2b0106 0x16e41ab4045847e 0xc0c3698a05019e 0x103420387af0f4a) (w 0x228430d82a90892 0x36ac09984e5103a 0x3d2c59d84c302b6 0x20f444488931136)) (q (w 0x21e40748e35023e 0x21b444f87fb056e 0x3dca067c0030fb2 0x90403481170266) (w 0x21e402280cb019e 0x2722034c003112a 0x3682065c141028a 0x7c393832b062e))) (q (q (w 0x1a41738da90196 0x11c001864101a6 0xcac14589cc819f 0x40626a8ae081a7) (w 0x180424086730cb9 0x39ea0a9c259081e 0x191c6f6415b8d32 0x69c47b864108e6)) (q (w 0x63640481a50342 0x23045d686491215 0x239c2a683450a92 0x14b417e83d10323) (w 0x6946f680a909ee 0x1b2a0dbc1a70342 0x14040f78c671b42 0x2a447381b71056))))) (q (q (q (q (w 0x6940d08341034e 0x6de2618347068a 0x2d9c18180550d35 0x13743bc815b0b62) (w 0x1b244858f530a62 0x1bec129829d035a 0x18c444a84b5084a 0x14fc2a484e71056)) (q (w 0x69c4358ded0a9a 0x15626181a50342 0x93c12c813d1129 0xd1402a8503084a) (w 0xddc1568641068e 0x19ac168880901d2 0x230202ac54f0a96 0x3a402a8529031a))) (q (q (w 0x152c33582d11012 0x6dc29440558a9e 0x190c04a864100aa 0x4f61bb864510f6) (w 0x6840d3858f1b41 0x7bc44a415b834a 0x130c27288e70d96 0xd0409e89eb185e)) (q (w 0x56c321809506ee 0xee4473413d8c8a 0x6de27289ea831b 0x202407486471181) (w 0x56c09e84670932 0x19146f6809510f6 0x6840d386410c86 0x3147aa413d834a)))) (q (q (q (w 0x2bac17b84e71056 0x756261813d122e 0x19f456382d71129 0x754473840f0902) (w 0x2bac25f82f714de 0x21ac09e89170bc2 0x130c0d381a50342 0x218c1d4819083ab)) (q (w 0xab416382eb08d6 0x22ac42882f90656 0x81c17b813d122e 0x64473088948323) (w 0x37b41a383450a02 0x12fc4a181d5057a 0x1374502835705ee 0x69c0d281a110d6))) (q (q (w 0xbfc7aa41918986 0x21ac0c884e71056 0xbdc0d381a1034a 0x7e6120890e8323) (w 0x14b419683d10652 0x245c23386570d6a 0x19c417b84f9027a 0xab454c81f8840f)) (q (w 0x4f448b832b065a 0x69c0d081a51bda 0x21ac17b8191040e 0x69c0d081a5057a) (w 0x1da41a8419183aa 0x6ec2dd8e851802 0x243c54c85b119de 0x22ac428853f19ae)))))) (q (q (q (q (q (w 0x6840d282bd1bda 0x1dbc13e887b034e 0x18943138361097e 0x137450284c30756) (w 0x1e9a0fcc13d122e 0x3d4c45588510376 0xd841d581f908ea 0x13743b78a050322)) (q (w 0x21ac09e8917097e 0x69415e8ded0986 0x9f443d81a70342 0x2cfc747419183aa) (w 0x250c7a9813d122e 0x178457584bf05ee 0x235432680e11bda 0x21ac09e89170322))) (q (q (w 0x130c0d381a50342 0x358402388948323 0x4f422583b5034a 0x444a41d5851e) (w 0x147c2d386c903ca 0xd142a481d511ce 0x17840c8854d068e 0x6840d384bf14de)) (q (w 0x75609e844b034a 0x19346f687bf12d5 0x69c2f081d511aa 0x4f448b81a50342) (w 0xac40e441d58322 0x25ac747846b08ea 0x15a445588510a7e 0x1ad426e8a051286)))) (q (q (q (w 0x12fc3b781bb09f2 0x14ac1e88c028377 0x4f448b85690f7e 0x75415e8ded0942) (w 0x6440d381a50342 0x644054887a8323 0xbec44a41919ea6 0x756054815a8393)) (q (w 0x195c58e41918322 0x103c298838b0372 0x284448583530ee6 0x193c3288bad1bda) (w 0x69c388815b04fa 0xd140d281a10a92 0x130c09e89170a9a 0x6440db88e713d6))) (q (q (w 0x34cc09381c8827b 0x13742078a4111aa 0x130c1a08c2f0a1a 0x6dc09e88e713d6) (w 0x56e460890b0322 0x7945ab86c91129 0x56c02985a7070a 0x30bc0d08549034e)) (q (w 0x153c34282f70682 0x239c4f584c30a9a 0x9fa0adc191036e 0x49c20185e5049e) (w 0x29040f788951682 0x239c09e815b09ba 0x30bc0db82f70986 0x15240c8868513d6))))) (q (q (q (q (w 0x4f62a6854f0682 0x36bc79d8e7d10a5 0x6840d38f13020e 0xc7427f88f7034a) (w 0x4f42a6854f0d0a 0x56e1a2834713d6 0x37ec487885b1181 0x158c2ea875707a2)) (q (w 0x27ac261813d11ee 0x684580889502b6 0x239a0adc1a5034e 0x15b414b846700aa) (w 0x56c435813d11ee 0x69c0d286431422 0x646322887b0342 0x23dc48783dd1181))) (q (q (w 0xf446fd81b7827a 0x28420c8c1910373 0x69c32681c98bf6 0x4f447b81a50342) (w 0xbaa0fcc191122e 0x22542a9830b167e 0x7944608001078e 0x242c02985a7070a)) (q (w 0xcec39d8c390a62 0x29bc4db882b08fa 0x130c26b84d91286 0x13e42fd8a0f0ada) (w 0x15242f08b75097e 0x245c455854d0a7e 0x239c054887b0322 0x21ac09e88f7052e)))) (q (q (q (w 0x6e40fc8ded02b6 0x60d381a1034a 0x6e400080e10391 0x6940d0813d11ee) (w 0x60c88917034e 0x135c67786cd121d 0xb9417b870906f2 0x281415682b1167e)) (q (w 0x12fc26e84a31286 0x19342f0887b02de 0x21442a582bd0c9e 0x21ac09e88f71156) (w 0x69c0d281a102b6 0x12846014191922e 0x4f447b87e507d6 0x2a1c59389e08373))) (q (q (w 0xd1c1a283411d0e 0x6e666b890f0372 0x2cfc60082f706c1 0x28143138625056a) (w 0x13740dd860f07ce 0x22ac42884c9082a 0x5bc0ad886b11ee 0x15a4054887b027a)) (q (w 0x37b45088cd7121e 0x69c0d081a50322 0xadc0e341bb922e 0x5bc47b81b91012) (w 0x15a4054887b027a 0x37b45088cd7121e 0x69c0d081a50322 0x6460dd88e7122e))))))))) (q (q (q (q (q (q (q (q (w 0x36bc73e8f3b13c1 0x239c0c88f13020e 0x6841a081a70376 0x23dc1a38345034a) (w 0x20220c8c001027a 0x12fc4a18a731b52 0x23dc48b865110f6 0x64407085e1027a)) (q (w 0x6840d281a702b6 0x6e402d89e08373 0xd0454589a5134e 0x29cc4048347068a) (w 0x194443d84bf1286 0x178409e88f7122e 0x6940d3815b01c2 0x214a0dcc1910342))) (q (q (w 0x5d473e80811bbe 0x136c06289a501ee 0x20240dc882b020e 0x178425f894314e6) (w 0x64432880e110f6 0x21ac09e88f7122e 0x69c0d281a102b6 0x6dc1cf41918002)) (q (w 0x20ac08384db187a 0x4435813d11ee 0x69c0ad84a10eae 0x19ac23381a50342) (w 0x153c2a5819105a2 0x90406e890e8003 0x328c30388e70806 0x7942d3890b0a62)))) (q (q (q (w 0x96430082db023e 0xbdc0008e6f112a 0x15241688c650656 0x19046f6886b0a9a) (w 0x191443d86431422 0x12fc53784b50d72 0xddc26e8a050ef2 0x6840d3815b0322)) (q (w 0x1540c64001834a 0x202424e80e908e6 0x1914508887b0002 0x56c0c883770c86) (w 0x6940d08341034e 0x75409e88f7068e 0xab417b80ac8003 0x2b603d89a480ab))) (q (q (w 0x96a06ec0010f75 0xfa449c413d98f2 0x12fc12c8dd082b7 0x1ce438689c90a62) (w 0x64612c8ac6831b 0x20fa0d0c0011789 0x2d8a0d2c0010cc6 0x78412586970b8e)) (q (w 0x6de0008348834f 0x273a0dcc00112dd 0x44cb41bb8002 0x7260008b02838f) (w 0x2c120eac0011649 0x45b641f98002 0x3e000800e840f 0x2642006c0010019))))) (q (q (q (q (w 0x457d420f8002 0x8f60008c4c8443 0x14e2125c0011279 0x4660424f8002) (w 0x9560008d9684a7 0x38e2137c0011be9 0x441f42738002 0xa2e00086f084fb)) (q (w 0x17a20b0c00102c1 0x427a428d8002 0xb060008e9a8543 0x149216bc001194d) (w 0x44d942e98002 0xc0e0008b0685fb 0x33d2180c0010601 0x41f843078002))) (q (q (w 0xc3e00086288617 0x27e21a0c0011a11 0x452a43458002 0x2c600080b0868f) (w 0x18fa1a4c0011ce9 0x41e243518002 0xe0e0008eee86af 0x39ca1d4c0010ed9)) (q (w 0x422143ad8002 0xe9600083a4878b 0x16321e5c0011549 0x41d943d58002) (w 0x74600081d08767 0x32421ebc001082d 0x434943e98002 0x126000804887e3)))) (q (q (q (w 0x1b121fbc0010d4d 0x42b0440d8002 0x10860008ec2882f 0x3b12216c0011ec5) (w 0x41c944438002 0x97e000825e8727 0x3d82077c00101dd 0x404d44498002)) (q (w 0x27e000809e8137 0x58a24ec0010c25 0x401d41638002 0x13860008e768077) (w 0x22189c0010625 0xc1c11e40018002 0x358a004c343067a 0x9045898ca10366))) (q (q (w 0x8f6074871c8367 0x2c4c1978c6b04f9 0xb4a1a1ca4b067b 0x358c538814f0366) (w 0x31ac0548b13065a 0x6ce120832f0482 0x271c274c99919c9 0x22c04680890cfe)) (q (w 0x23ec12d873300f6 0x13ae45e88910006 0x12fc37c8aa315d9 0x2a443b88910006) (w 0x238c3c4829489df 0xc40f78131028e 0x23f214ac11f0152 0x6cc27784eb89d6)))))) (q (q (q (q (q (w 0x6cc2754295852a 0x1ccc274867e89d7 0x7bc148825b11fa 0x2244e384eb0062) (w 0x23ec03d808b011a 0xa540bb88bd0152 0xcac11c8214852b 0xab410ace5f065e)) (q (w 0xbdc32c44e9852a 0xab4197832b045a 0x13a414881b289d7 0xc018889089df) (w 0x8fc3198b8089e7 0x23f4279832f045a 0xab4274890309de 0xa5605488fb052a))) (q (q (w 0x904196830d0521 0xefc076845a8523 0xf6430f84ad1c5e 0x96c3a887450a2e) (w 0x9c613883cc861b 0xefe19b833919f9 0xf3a274c5910521 0x7ac39981e51b1a)) (q (w 0x90445181eb84b6 0xccc27488890006 0x7aa274c339066a 0x7ae19c83350666) (w 0x9043938d370349 0xcdc19c8a90834b 0x229c2618b4089df 0x2c41f88529103e)))) (q (q (q (w 0x190445a40b1866e 0x1ff405888a908e2 0x115c5e7846701d2 0x1d443a283370666) (w 0x2c615e84ef0f2e 0x2c6058864d1149 0x1714107849b0ab5 0x1cfc55883bf116e)) (q (w 0xcdc199846708ae 0x222224dc8a5116a 0x229a058c0b103de 0x14a426183f10952) (w 0x1d4422b84711152 0xaa43cb87fd0e8a 0x126c05888b7077e 0x190432688b5114a))) (q (q (w 0x22bc19b83350666 0x4f2058c2bd09d2 0xcde45283370666 0x5e403d837b079d) (w 0xf1a1dfc333066a 0x3941df437b86f6 0xcde07088a3066e 0xcdc1dfc43909dd)) (q (w 0x13412085f68873 0x10e444481f70d92 0x2c419b8419051e 0xccc1bd88a2809b) (w 0x13602683d1066a 0x13400183571111 0x7aa058c291009b 0x90405888890006))))) (q (q (q (q (w 0x136451804d115e 0xddc4568b9b1169 0x2c619c8333057a 0x2c6058876f097d) (w 0x317a0f5c003077d 0xc058433793ee 0x222402688b103d6 0x177438a82f08163)) (q (w 0xf3c1e381ab00f6 0x26dc3bd85590abe 0xccc25f84f90ede 0x22c44568339066a) (w 0x1f3c05888a3009a 0x1f3c44440b18162 0xcda0f5c25b0006 0xf1c1f087db0c9a))) (q (q (w 0x22c419a83331146 0x1d1439980b1009a 0x1ec352404d83d6 0x134054886e8163) (w 0x7ae18585f4809b 0xc3a043c235010d 0x7dc05b8dd719f2 0x177c3e18ab6846b)) (q (w 0x9a178c47f0cee 0xbc6178830b8152 0x84415a80b30a41 0x1b405482f9004e) (w 0x1fd4407861b15d6 0xbc43fd8803102a 0x13425087a30f6a 0x2a2c3bf8c3e8167)))) (q (q (q (w 0x96412e88790423 0x60c3f780a9004e 0x2cc478889f1026 0x97610682d68167) (w 0x24ca178c19d1729 0xafc3b084230f0e 0x72217cc4a10eae 0x132c358433396a2)) (q (w 0x267a19ac4230ada 0x3a946d0433785ce 0x9045268b13065e 0x27c7b943398152) (w 0xd5e12080a9081a 0x224032835b01cd 0xc8411485f30266 0x6740e981e11b96))) (q (q (w 0x22446e18f35003e 0x53c53840658006 0x3a40328da105a6 0x2c4c1978dc3012a) (w 0x2a44368241065a 0xce400f83570ff6 0x2a401883370006 0x1961748528803f)) (q (w 0x3682073c4e51986 0xcbc18b814f8472 0xcde72f80a90656 0x368a19cc2fb1b86) (w 0xd5e05489a51b5e 0x8b411f85d10fb1 0x7c001889b0e22 0x1eac35a832f06f7))))))) (q (q (q (q (q (q (w 0x186c2b482b705d6 0x21b400f889b113e 0xc44b87fb0152 0x22846e1864d0c86) (w 0xbec1ab80030672 0x370c19b81168673 0x2a401883390152 0xf1c39583228673)) (q (w 0x16b42d383850b5e 0xc5c20b43578e22 0x11ec77f87fa877f 0x1e0c4f883bf113e) (w 0x1f641f0835710da 0x1ba41a9822d047e 0x33c20c8711012a 0x7c001889b0346))) (q (q (w 0xd5e054833903de 0x15a42d78cc7113d 0xf841ab837b0646 0x1c44116823f0fb2) (w 0xc5c00f80031136 0x7bc0d180cf0dd2 0xc5c19680a90672 0xadc07483bc8347)) (q (w 0x8e465087fb1e9a 0x174c0678da10dd2 0x7c44d8095113e 0xc19c81ef10da) (w 0x3682067c1a30152 0x2a40f782f102e2 0xd5c6ea814e86af 0x68c06786410832)))) (q (q (q (w 0x53a067c0a903de 0x36820a7c0a90466 0x53c054817113fa 0xb9c169417183de) (w 0x68e054819d1cbe 0x3a41de8be70dd1 0x32843fd8f4d056e 0x5c444f81a31b42)) (q (w 0x7c44d8095029e 0xc19c81ef10da 0x28ca0b8c0cf0152 0xcdc00f8171019e) (w 0xb9c19b40cf83de 0x2d9c1c78a8482e3 0x116422d85fd069a 0x2244047852908ce))) (q (q (w 0x136c36189f114d2 0x1e3c3c184c309be 0x16c457c8a451792 0x33c4508893107a) (w 0x21b419c809501d2 0x226c38883e10152 0x68e0be801f0006 0x1d3c22d87bf1121)) (q (w 0x12cc1e3872f13de 0x8742d28177070a 0x185c10083530bb2 0x22643208419112e) (w 0x325c1f0881d0346 0x8cc11f814f0fb2 0xcac19782f7045a 0x45c00f889b0e22))))) (q (q (q (q (w 0x2543fd80e9019e 0x2a4001886d0672 0x228403480c88347 0xef444b80cf022e) (w 0xadc00f889b1e9a 0x2543fd80e9113e 0xc054886d0672 0x368c0de8aec80d3)) (q (w 0x32400181410196 0xef444b80690193 0x68c44f8f4d056e 0x45c450801f1136) (w 0x2543fd80e9019e 0x2a4001886d0672 0xef406488968347 0x7c44d889f1e9a))) (q (q (w 0x3a406781171142 0x21b419c80950ff6 0xc0d182ad0152 0xe60d180a90072) (w 0xb3c0a782f11b41 0xe403486410596 0x32a01cc0a90346 0x45c01c81491b52)) (q (w 0xc406780a90006 0xe615e80318152 0x234002857102f1 0x266421740698b1e) (w 0x1a4065858f0006 0xc2c780a9022e 0x1ec03e809480d3 0xeb40bb8aa11ee6)))) (q (q (q (w 0x1f6415b8b531122 0x29840a4834f0ff6 0x7c44d87110196 0xe42c9889710da) (w 0x45c0348377113e 0xc2c780310152 0x1f67a683bc80d3 0x39407f82b7012a)) (q (w 0x226c6d481790ff6 0xe444b886d003e 0xc0188377113e 0x2a42c78069011a) (w 0x226c03e889e8073 0x25407482ad003e 0x1fec43683371b86 0xaf4374800302e2))) (q (q (w 0xe4054858f0062 0xb2c1678da08007 0xe44fe83370006 0x3042001c0a90b1e) (w 0x15a4171401f97fe 0x12c5958aa88063 0x2d742f384a9095e 0x134207847508d6)) (q (w 0x2b443a440398006 0x2d7424183cf095e 0x36e442a404b809a 0x12c2034c1850316) (w 0xc32d809107be 0xc2fd88ca80fb 0x326001825a8123 0xeca067c0030969)))))) (q (q (q (q (q (w 0x1345d2401f803e 0x191c15e891e81ff 0x203c23b8003118e 0x39449888db1b5e) (w 0xddc070814102ea 0x1c6ab8a36822f 0x339c53c41498016 0x1a420a7c1410016)) (q (w 0x5c640788fd0132 0x5240a780c3146d 0x53e17b82da8293 0x62e16682c91dc5) (w 0xab4195894907ad 0x5040ba80e5084a 0x226c0a8888104b2 0x68e00181170292))) (q (q (w 0x236c463807d11f9 0x134047806680fb 0xf4465d80ee80cf 0x3b8c18b807d00ce) (w 0xcbc11682390466 0xacc15789310656 0x1fac2128441055a 0x3a24072807b11b6)) (q (w 0x2bc0ba81771542 0x231c0a0890d10ba 0x36bc40785630d7a 0x226c0a8888104b2) (w 0x68c41881170292 0x3a243f540678006 0x68c418806702fa 0x19e6d7880f0282)))) (q (q (q (w 0xc12d873304e1 0xf4446d8bcd00fb 0x231c294852b091a 0x130c3be84cf11fa) (w 0x23b4486885d015e 0x4b4418806701e2 0xdd4232408f9432 0x45e24689ad01ea)) (q (w 0x38bc38781af1d59 0x2f3448383db1426 0xaf448f85370fd6 0x34cc1c6838701fe) (w 0x1ccc3a88771095a 0x187c12d84f9080a 0x231c08b88db0d96 0x23b4486885d015e))) (q (q (w 0x31c05e811f01e2 0x19c00387a91136 0x220450c812d1062 0xc026808f0152) (w 0xa8c1688118818f 0xc240411788ce 0x128418686d48293 0x21742258117066a)) (q (w 0x20c408f88ed121a 0x45e00188c711fa 0xcb42d582170315 0x34cc1c289270656) (w 0x1d4417b81e51372 0xc12d86010416 0x23b408b88db01c2 0x226c05e811f01e2))))) (q (q (q (q (w 0x20c403380070f52 0x2a44408a19025a 0x231c06388fd011e 0x31e0968e88811f) (w 0xe4208bc00302e1 0x1d14659845b057a 0x54600188ed04b6 0x24c403e83d10541)) (q (w 0x1ec0a8847708da 0x31c3f5811702ee 0x2bc54588db0462 0x23c407890d10ba) (w 0x4b4463806711da 0xaec44040c7851e 0xd9c59140c7818e 0xbdc0f289330656))) (q (q (w 0x14ec300820b0a3a 0x1ae43a880e10c86 0x128425a825b0f6a 0x20c4093808f0016) (w 0x220403388ed018e 0x1f208bc0030152 0x119c236852d07a2 0x8c41f1807b02a2)) (q (w 0x2bc005811711b6 0x23c407890d10ba 0x23b406388c705aa 0xcd203ec0a900ce) (w 0x45e00188fd0132 0x1df430a86431281 0x3ca408b800311fa 0x31c418807d11fa)))) (q (q (q (w 0x226a03ec08f00ce 0x108a063c07d05f6 0xa045da877d1e52 0x26405482310772) (w 0x1c47e80c711b6 0x23c03388ed0016 0xc03e889b027e 0xaf40b98d26811f)) (q (w 0xeac30c827f06ee 0x2a400385b505ee 0x24cc0ba80c305c2 0x1f444d813f143a) (w 0x14b459687248133 0x1d1404c8cb308ce 0x1354250825b0f6a 0xb84072893311b6))) (q (q (w 0x5dc0ba8a1d135e 0x226c09f806711da 0xc418808f00fa 0x4fc00580071dda) (w 0x2ed2047c07d1136 0x4fc0478d890182 0xd2203ec07d1136 0x8cc178408f8f42)) (q (w 0x306001829c8133 0x108a063c003053d 0xc54d41178006 0x5c6001876082a3) (w 0x11020b9c0030849 0xc25041a38006 0x85e00184a28403 0x12fa118c0030f85)))))))) (q (q (q (q (q (q (w 0xc26e425b8006 0xa7600184f8851f 0x1d9214fc0030a19 0x13435542bb809a) (w 0xb3e02686ac8597 0xcea171c04d0b85 0x13438c42e7809a 0xc360268a1285e3)) (q (w 0x1a8a19ac04d0e35 0x13400b4337809a 0xce602686ec802f 0x14d219dc04d1801) (w 0x13467743498006 0xd9e02687a686af 0x161a1bac0030ad9 0xc4b9437b8006))) (q (q (w 0xeb60018594870f 0x178a1d9c0030ba9 0x13471d43bd8006 0xf3e0018aea877f) (w 0x2dca1edc04d1d01 0xc5c0440d8006 0x109602685c08847 0x9ee026800304f5)) (q (w 0x2a620fdc00303f5 0x1340c344398006 0x11060018a8e830f 0x185222bc0030c1d) (w 0xc54e44598006 0x11ae0018df088b7 0x191a036c00300d9 0x13431a446d8006)))) (q (q (q (w 0x11de0018a0e88eb 0x72240c0030c91 0x134269401d8006 0x126e001865c8907) (w 0x2eea250c0030cbd 0xc33444a38006 0x12be00189e88953 0x19e2258c0030ced)) (q (w 0x13402844b38006 0xc20a40518006 0x2d600180b4882b 0x9b2213c003084d) (w 0xc130426d8006 0x7b602681ec84c3 0x3e206dc00301b5 0xc13340f98006))) (q (q (w 0x12d600185fa84cf 0x15ba068c00301a1 0xc18944bf8006 0xc1600183048627) (w 0x632062c0030189 0xc09e418d8006 0xee600183b8827b 0xa5a267c0030d6d)) (q (w 0xc36542978006 0x1356001863a89a7 0x1aba010c04d0041 0xc344404d8006) (w 0x54e001815289bb 0x8f213ac00304e9 0xc059423d8006 0xbe600182f88167))))) (q (q (q (q (w 0x702001c0030db9 0x2a459141c1862e 0x33627080cc89d3 0x3d3a277c0a91305) (w 0x67402044f38152 0x13d60548f728083 0xa7227cc69715a9 0x11d201bc0370ee2)) (q (w 0x3ac22980171656 0x15ec178877488a7 0x102419181cd0b66 0x3242ff88d2839b) (w 0xadc07484b102e6 0x13fe562822488eb 0x8aa280c38f1951 0x60c405450380f6))) (q (q (w 0x42c008450d8fce 0x232c15b87fe8217 0x17dc0f082d28a3f 0x1aa20f0c32f1626) (w 0x9340f04337866e 0xe7c1e883df0fa2 0x8c440780c9136a 0x148640a88030992)) (q (w 0x29820f0c24103c1 0x3c429b4523805e 0x14d604484508a4b 0x322029c75f00a5) (w 0x29a29cc3531932 0xbdc4de40a781da 0x96408f82db02ee 0x11ea29fc1e50416)))) (q (q (q (w 0x19d22a4c80f0722 0x1e14440454b89ca 0xdc76a80508a9b 0x28c435883cc806f) (w 0x2714264884a80a3 0x2a2c6188b270efe 0xa1e14386fe8a9f 0x157602b855b96fe)) (q (w 0x1fbc2eb847f0961 0x11fc30d84b08ac3 0x1dfc5938211138a 0x9c545855d0ac2) (w 0x84607081830152 0x29fc40e89f71795 0x20dc37d861900ae 0xadc0a880cf042e))) (q (q (w 0x8446d68de5106a 0x2a4013817f01c2 0x180461581728423 0x190c108421784b2) (w 0x158611f83268423 0x2ca030c0611b59 0x203a059c5db145e 0xf3c17b80b31912)) (q (w 0x204c2ae88151e4a 0x484288822f0c86 0x186070821100c2 0x1a8203fc07f1009) (w 0x23419840b39516 0x2cc545812f138e 0x129c05040b380c2 0x2ce03080b302ea)))))) (q (q (q (q (q (w 0x1f8c11f80830529 0x1fc059882702fa 0x5f43f1811b00c2 0x18403f80b3104e) (w 0xd1417e83328107 0x1f640be881c8167 0x1fac0be88308237 0x84615b84388243)) (q (w 0x8be3f8817d106d 0xbf641a817d0fdd 0x321c197822d0819 0x16a437f82d310d6) (w 0x296c0cd81970022 0x10f43908193031e 0xfa400483b7075e 0x2a4244848b0392))) (q (q (w 0x2633184a71516 0x27143da87550e71 0x1c841008bf10e52 0x75420c843d0c86) (w 0x13c432684e70732 0x14b44f984c301c2 0x129c0048529165a 0x31405a40099516)) (q (w 0xbf427a82410242 0x38402b822f0c86 0x1fc17d80090236 0x20c29484c300c2) (w 0x88c38080b48663 0x8bc270812101c2 0x46c047852b03c2 0x2424582fd05f6)))) (q (q (q (w 0x18403f80a9004e 0x5e208dc0830662 0x12c2111c33108c2 0x20ba1a2c46712e2) (w 0x108c2d587e902fa 0x8bc27a822d043a 0xedc0908223068a 0xf441f6824b0372)) (q (w 0x122c0e482fd0236 0x9c0048331090a 0x20c030807f0152 0xf24546406185f6) (w 0x8fc04481a10166 0xbec03086cf1c16 0x190c27a40618106 0x13f2041c1a1047e))) (q (q (w 0xccc294411b8912 0x20dc05a88308243 0x6865c98bca816b 0xb3408a81db064d) (w 0x7261df81948373 0x3c65082cd1c59 0xe142d641db817a 0x1ccc1bd867f0e72)) (q (w 0x62c06481571ad2 0x2dfc0d28f0305a2 0xb5c3af807b155e 0x3bfc4fe87270272) (w 0x39c564421d94b6 0x76c10e814d1b4a 0x38417d89fd1b52 0x269c4d2805b01ee))))) (q (q (w 0x3dc29b80611dfe 0x5643c940e780c2 0x8c652421d8656 0xa2408c8115091e) (w 0x3dc4d28b130656 0x8e03082c9033e 0x3a1c05e83210371 0x3dc0ce819705c2)) (q (w 0x2f64d389a500b6 0x115208ac2fb0641 0x2f408a821d02b2 0xcac1978213134a) (w 0x89205ec9a701ee 0x8ac18f064a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1085494515870269575),(1,522480784801194034),(4,1013428124195684496),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,1012735900393213761052850970642),(14,66194370657973198062354454),(15,1139543212648317146),(16,34712057826119396263493039814116397036814297522210),(17,14429888545),(19,1490998),(22,1085494518957654185),(24,13872496541113814548536),(25,70730646787499311175663754),(26,1139542662825025650),(27,19109822914758418102704958668393553954),(28,31608697296444705490859237808514012121835503763462),(29,7969768143101006848135),(30,828755250638954631),(32,7822356348136871657617),(33,1121520017105690768),(34,1058472916428193937),(35,1040449174217523315),(36,1135036314150199438),(37,17377065107396725235215872413134773559489896203139951542550534),(38,614085967375191324306421792800),(39,9298276038364058419352),(40,827016490425868965929550397454),(41,1058456975187476648),(42,777520043395941468955705040951),(43,1139532211961094177),(46,14362001441),(48,14429650977),(49,132506923622573),(50,9335065932173900652659),(51,131956093378672),(52,1612415116274950179),(53,11812429963),(54,563016481593196636),(55,139104932503697),(60,9298276029017134923869),(62,16107331696),(63,118207701319704),(65,9298172441275755856017),(67,779216205164716167),(71,139103322169552),(72,9150021957557917696032),(74,14362787926),(75,4612167953620597448730),(76,129208052793517),(77,8302021240796919079064),(78,1053962719663906930),(79,15101288605),(80,1008924524165546080),(83,3813563557017258452111071658619229807319375882),(84,183),(85,132506654998697),(86,14429659151),(88,14698127375),(89,139103322169489),(90,9298276037809067155484),(91,129205167005838),(92,9150620991289979781240),(94,9298127388236649275526),(96,1396146674501730326),(98,4612231017210392829981),(99,1396146124410372118),(100,428),(101,986390583378493498),(102,9335110970919221928151),(103,432),(104,4612231017211802509372),(105,1135041808755523740),(106,2069013769216581897300658759024646),(109,74962034874184199735730190),(110,139103321661585),(112,1761394),(113,65289816381322892860866696),(115,16980303905),(119,136904298856652),(122,7969961829224554897542),(124,481935193277063238),(126,136351992373368),(127,2028456387322359838346022978994186),(128,104576695600647841765367834),(131,54408008319310177917214753),(132,1008892088639684641),(133,45944568243219653464956961),(137,12987070831177367224352),(138,6973702517062538182790),(139,53332488683552),(141,123709488177297),(144,123709823836305),(146,16174653579),(154,8458391268877788209022059355234330),(155,990912325082046578),(156,810742502202146832),(157,8117553796212875042955),(158,47834259308566),(164,517964540790104090),(167,1414234190802993194),(168,563016481593032760),(169,37783175023969513712836634),(170,896306371617738378730550288463),(171,9335169517711760007283),(173,9298276029016866521177),(176,103916399624360),(177,139104396075196),(180,13651694059682874056754),(181,101166680875153),(183,74961665921321318558793817),(184,563003285842886688),(185,30790016974870),(195,284382826427598206187929266003379983757773406944378909),(196,130872713745144500380434487),(197,1080965626938466416),(198,4746653355892999837050313785360439),(199,94018043199622),(200,111830250545370408382062647),(201,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(208,11437774022460217679894),(209,544983387359035417),(210,16174522521),(211,1135039611007344809),(212,194620672491619),(216,4612194957624229470234),(217,1085496168090648672),(219,14228750536),(221,139103322218696),(223,1035927981128999046),(224,139104932937909),(225,465522895143705828844497698599585724940294),(226,94018781536390),(227,123709823869082),(228,2535548817784198423388617124937762),(230,500915584819735427168524935864474682204208),(232,12550799513),(234,132506252378321),(235,128658498338985),(237,6641602570893766344851),(239,6862891436133170233377),(240,1117025212699164824),(241,128102769434758),(245,1085497266796888209),(246,14315123814493904920648),(247,2072763),(248,12987016787981905428497),(249,1139531112785330316),(252,136904298930380),(253,76171182108771461058199608),(254,1053944578930204810),(256,413),(258,1139540460714762354),(259,123709622419609),(260,1135033558256771143),(261,517946396431958042),(263,1139543212648243404),(264,4464621029226359218201),(266,139103254806624),(267,517946396431826966),(268,16711360657),(271,1666451723256750181),(272,132506252443863),(280,508960090381549647),(282,129205166882958),(285,15503532177),(286,11437526309087280939033),(292,1000369195234265582234898202696),(295,76473708734155476956676211),(297,139104932864208),(298,12081045639),(301,420),(302,103915929821352),(303,139104395993307),(304,62129386946608),(305,102816485367922),(306,9150666053128802877545),(307,4612231017210795745367),(308,837769598330101906),(309,950359589014364275),(310,563013732679770189),(311,136901614207111),(312,55497297290311987246705503494408912910),(313,842270447433310351),(314,517967839459205205),(315,9187293783809304674337),(316,1117010915222438008),(317,2515318406800869481699318296150048),(318,98967859069096),(319,1099002567986659442),(320,842271545871089778),(322,6937391256114866212516770131591240),(323,9335169514963316482200),(325,12081045646),(326,9335169517714377220211),(327,416),(328,16175153339),(330,15705309280),(331,563003285842821152),(332,15705333875),(333,134705409581170),(334,424),(335,481935743771099215),(336,136904298856605),(337,9150666047630171045977),(338,1116991675178483832),(339,15235440754),(340,37783396492984790827851801),(341,134705409843314),(348,72543851193611646823170163),(349,14942407690241203429452),(350,1892466),(351,1585320401054597152),(352,123705595469969),(353,1585320401323098144),(354,614091105863399064088058634408),(355,1693419988130136120),(357,1823976541990764550),(359,1841990940500246534),(363,98967590625448),(364,37783101309053563839307835),(365,1414163272303001642),(366,8671005645374336647302),(367,940939013525403961419945697309),(369,500916249596007452945182747866694723174472),(370,1693419988130267224),(371,1805998431794724936),(372,9335065930524633210995),(373,1693419988130267192),(374,1035930730847666349),(376,1824012830304206920),(377,120410684416114),(380,623994323392437524115768410144),(381,1761467),(384,1013431426757615773),(385,123709890977992),(386,76171181910632320853614650),(387,123709890822301),(389,54),(390,1747451636638908488),(391,98967590600846),(392,14161436786),(393,4543799549296794815422337723031639),(399,1139531664151781490),(401,1657386792527724592),(404,1657386792527921232),(410,1837523629186318408),(411,247603725516224686323537100806),(412,55497419007053436558229603100800909382),(413,309519165997517732022256468002),(414,128655344140460),(415,93695994163116321169399833),(416,136901614239916),(417,1085496165540429981),(419,139104395993304),(420,4243215057748501389391),(423,15436243089),(424,8634089657373205602418),(427,309521583996843522005055995938),(428,59485062437019639940397353020015870024),(429,8264979098125117898785),(430,104581381609640741120475162),(432,1711436585126035516),(435,309521584144435491191459741730),(437,827020117203354897939654737934),(438,16443531378),(439,1657386792527921200),(441,119311374540934),(442,53332220182560),(443,2039922),(444,1711436585663037500),(446,1117024664621424808),(447,6288101630491383426676629151612953),(448,916113412467674390415538610231),(449,98967926169768),(451,563012083009781840),(456,1080990361923018823),(457,123709756219537),(458,9335110967620351402099),(462,1585320401323032608),(463,1585320401323098192),(465,454634856505789181738788928763192979030086),(466,9335110970919087186035),(468,98967590600871),(469,1711436585662906428),(470,517972787932479526),(473,53332488618016),(474,1117019165787865203),(476,517963990832963606),(478,4464580488031405129753),(479,14942425704640249831496),(480,299615645461932311582196629529),(481,132505983983792),(482,9335156006915562758259),(483,1504246261309063238),(485,101716369547399),(486,1504246261309030414),(487,563016481593065532),(490,136904298438801),(491,103915124400275),(493,15053106169082507141192),(497,981886983818297482),(498,1080987620124197008),(503,16443400306),(504,132506252435609),(507,76473561187229983072297136),(511,15100256337),(512,123159598211216),(516,1657386792259289136),(517,15503540359),(518,4612194984014454849553),(522,4612231007314721300560),(523,16711647403),(524,15436898419),(525,12470512453668838203410),(526,114861530230040104836759632),(527,12618036865563303231567),(528,136904298954897),(530,63140865388219903370051416335550390344),(531,4612194984015663063088),(532,70730241085215083955568755),(533,1139547610761887858),(534,132506252443801),(535,102264917344314),(540,544997684231733304),(542,1761415),(543,4612095886679368613917),(544,37783396483986388673036367),(545,139104932864145),(547,134705007009907),(548,123709018439833),(550,9335133493865563725938),(552,80273879416966),(553,454633859523945113938808465196839636058135),(555,66527433523256),(556,8855139800491848597592),(557,508960090113040416),(558,1540278906820018198),(559,15772434571),(561,916146359718113035512695078962),(565,544988887400505424),(566,463919145969901590),(570,4464630028179209642009),(571,563003285104230429),(573,12618117929805699014681),(576,3948067152569081397327),(577,14942313110800872046621),(579,1135030266232520905),(584,12765664862997775466522),(585,8634112177563386011744),(589,63779392602162),(590,9335169517711894413469),(591,871585958027265187195868864544),(592,4169428079254035374094),(593,9150666047623862616096),(595,1286283),(596,9150666008039900545056),(597,8458391237142673787398800298926106),(598,1558296054712582170),(599,1022573837773095336522956595222),(600,544999332492271641),(601,8043744250237014360114),(602,544988887064903712),(606,8080637785666051260531),(607,614085967374930066595136536608),(614,16174620825),(615,8855446063957603205152),(617,4243165518152532975645),(618,5030617002329279606708451744088120),(622,4612212999513684181024),(628,136352059785368),(629,114861530230044503286054969),(631,12483715218),(633,117657945882758),(634,9298276008123595718808),(636,76171219020309745208991900),(637,139104060383445),(638,123709555286161),(639,9298240006267967193254),(640,13355924648407215857675),(641,11409866767),(642,106390084357094681826557981),(643,871585959133831136440144814112),(644,12987052816778052313120),(645,827014676889565655717609332750),(646,8486186900221437157409),(647,8633733831765856927850),(652,4464634531228745654297),(653,1139540462795399282),(654,940939013525403965817992208413),(655,1116976275706552375),(656,5111781304272878963891653168455704),(657,76171182131314750378885258),(658,10268860561),(659,8670983144970533838963),(665,194621209395299),(666,80274080743558),(667,1228945),(668,463918595677175822),(669,1859799),(670,8633783371911648034922),(671,1414224298956513335),(672,7505115550092362133623752429551632),(676,846823530906563873359207784503),(677,1139534415481184370),(678,8855274924974552252467),(679,76170370384498013428752400),(685,1139547059931816088),(686,9335169480326485270561),(688,12617973905),(689,3383355),(699,6899902032168378056819),(700,842273196212314227),(702,1414234198319259698),(704,1085494517078294697),(705,121510196109427),(706,9298280541963685331113),(708,1053944579802603662),(709,1080992019110232232),(713,129208052793483),(717,103367400792108542871592982),(721,9298244509318174343337),(734,145657470238023674397888280710453490106374),(740,1117025214511497389),(744,13577312602188029493265),(745,1139547060938580083),(748,1135039063399170220),(757,3579078221850168524829),(758,206716307021912),(759,12322906976431257542670),(764,106394622792095407274688544),(770,871584749544235018415329902624),(772,5030631862444568721908888289083448),(773,871585959134110364018242494496),(774,7505115550093174195750185911320626),(776,14020088505352482938909),(789,13724936101522781667380),(793,131956428898385),(795,8265123232005697019962),(796,626472622134709644760947523699),(798,130307833077937),(805,12987052816778924843040),(809,871585958027008451779867836448),(816,7505085835300621971024521898885170),(817,1417373),(818,129205166858375),(819,36574286124867380379582496),(826,139102986346610),(829,36574286205931623916429337),(838,8670811972445465002098),(839,2039977),(842,109412029908202684592807978),(846,9150593986729276547159),(850,14698127502),(856,1080983763846643793),(857,106390084321065885076029457),(860,3547451),(861,495230725806284813912507547782),(863,114852565094406981922807837),(864,8154433776309922652310),(867,9298240006267967209642),(871,1507473),(872,3514649),(876,698121168188039223),(879,1035927981665894568),(881,8265123215508995792923),(882,1261707),(883,9150566931048664883227),(890,1794187),(893,3547447),(896,37783396492986988307603485),(901,132506252345520),(902,1035908187906162790),(905,3187015),(912,1080944184179867760),(915,1384601),(916,1116972981198831736),(921,3514703),(923,3187027),(924,1053922586415644778),(926,8892019777293851410572),(930,3514711),(933,103367622153040725921095702),(935,12618009843414642122777),(936,3514715),(940,102815814008966),(941,68010194627865137105731722),(943,124806650757288),(949,12987016787981637378080),(951,3449191),(956,3416427),(957,3481963),(959,14429593735),(960,222109000089699),(964,1135030266030686301),(968,9335151511563211866284),(970,8892393616199057277072),(985,14429659281),(988,11585118278274758623261),(992,15234998425),(1002,109412398870107956041179215),(1006,614090803521236657895920746552),(1019,684627416971264024),(1061,981864992377716826),(1069,12987016787981905813536),(1075,7896026202252887867535),(1077,1135006073687965820),(1084,1753174),(1094,9150593984536695742522),(1127,59487983428382150590640564383324520527),(1131,950353539753918598),(1155,12322888959833724805134),(1181,100949475365906288218857546),(1183,9150621011627119288416),(1189,13577312604388730871887),(1195,13909362977973501091862),(1200,104576031414278396255363101),(1221,139103926231197),(1223,9150638961153368858711),(1228,15705268371),(1230,123709018415257),(1231,1974456),(1233,846820506821127387566534443087),(1234,14429659278),(1235,14429667481),(1236,103365435662481),(1237,8634062595088545005674),(1239,1135030815786868892),(1240,1053962719596781674),(1242,3514721),(1243,3481935),(1245,132506252411081),(1250,1134987379708313724),(1251,1008886590141939808),(1252,837749804301860922),(1253,837755852756664378),(1256,138554573168849),(1257,16980345005),(1260,10067066958),(1262,131951059804241),(1263,129207784136843),(1265,2040035),(1266,16711590045),(1270,9335065931624279081170),(1271,3449175),(1273,139103322177693),(1275,1187863),(1277,1540269),(1278,2072749),(1280,102814740168732),(1282,3416445),(1284,12987016787981636993041),(1285,1008905283852796000),(1290,1058466323049701515),(1293,12550611091),(1295,1058470171877269642),(1296,120409073827982),(1297,102814740168794),(1302,16174776504),(1303,1532061),(1306,109417084915129649931599914),(1308,9187577545777718304952),(1310,1139544861915750605),(1311,15100256345),(1312,3416411),(1317,16174653597),(1318,16980517037),(1321,9150670557827942711496),(1323,8486484121853924925523),(1324,13208413754460270542886),(1325,80273610948686),(1328,9298240006262598221958),(1335,3449203),(1337,13872496542762679066649),(1338,1540347076943732758),(1340,1053962723422060682),(1343,139104597278907),(1345,9799065616),(1346,2332724718724998253256490438705158),(1347,14698127495),(1349,14429692051),(1350,9298010295746184970396),(1360,14698602643),(1365,100949475365906288218857486),(1367,14698127510),(1368,3416435),(1371,1134973634403524686),(1372,1135043453391888462),(1379,13651153631026661179442),(1380,1008926723457204320),(1383,11208343687),(1385,1053944578527314058),(1387,1532043),(1391,1417358),(1392,12765664863547799822362),(1393,1053944578527281167),(1398,1053944578527420558),(1399,15771943051),(1403,15503540393),(1404,13577366650333239574576),(1413,6774919088359793276237139554197518),(1417,1482928),(1418,454635022720153215127120197213664087130129),(1420,123709555024025),(1423,15100223569),(1424,846853145309220565352855535686),(1427,10537279627),(1429,1504253408134668358),(1430,15101264077),(1431,1117016417008984216),(1432,12618563858742213533766),(1435,80273946493006),(1437,15101296841),(1440,12765561280206010277917),(1445,15503589511),(1453,693282995252667918627511648273),(1455,76171182131347190468673708),(1463,132502963167313),(1464,96768433021074),(1468,9335151511563212128465),(1471,16980050077),(1473,9335151511563212128460),(1475,12013748371),(1476,118207634554904),(1478,1062978719844090065),(1480,10336018567),(1483,16174940329),(1485,13208413754460270772294),(1486,129207784661131),(1488,1058469622188753101),(1497,1008921229187932304),(1499,12550815901),(1500,16175169705),(1502,11611119761),(1503,1228939),(1505,8117522241875204046988),(1509,11437499272096421175318),(1516,1058470171877408877),(1517,1135026959375114318),(1519,8855274878243026100282),(1521,55497419007054343473973257905663180870),(1530,12618009843415447429145),(1532,837768498281513018),(1534,297137346941367964621597106216),(1537,15200662114420969373776),(1538,221207),(1542,111225787599529900205940815),(1543,886401642377635721902182555727),(1552,846820508149126327687409426454),(1553,16174776465),(1555,103375480398456633684475911),(1561,129207382007947),(1566,16174743697),(1573,15101198425),(1576,13577366650333038387277),(1577,13577366650333038239821),(1580,1139543212648308937),(1581,47153715432770366409023521),(1586,16711549081),(1588,1139539913509396685),(1594,16711639221),(1595,130306826453197),(1599,123709555286215),(1601,810742502202212376),(1602,1121523865061097589),(1603,1053941280395296874),(1609,16174489745),(1613,16174940333),(1617,111829881547431942942285874),(1624,98967590600782),(1625,12618090910408166268950),(1626,12618090910408166268998),(1628,8486340029207381065789),(1630,972892429752672403),(1633,139103322202320),(1642,16980582641),(1645,12323069112615382417487),(1648,1035929631336038570),(1649,121510666264714),(1651,129205167079578),(1653,11141259406),(1656,14020088508100255383581),(1660,102816485294234),(1661,1117015863091470423),(1664,120409073991837),(1665,16174629030),(1666,16712081577),(1667,11342651537),(1673,120409074057386),(1674,1035927981263011974),(1677,120960977617043),(1679,1053944579198648486),(1680,132502292406414),(1688,1058470171877130378),(1689,12765628834750780792858),(1690,12617949337),(1691,12147990681),(1703,11409670183),(1710,67707889381477186628796509),(1712,111829918476942290041921591),(1713,1008905284121591904),(1715,11437499272096421175334),(1720,963870386017198219),(1724,11585118260682304167978),(1727,13651113095330943262770),(1746,47153494062834282639663137),(1747,1228935),(1748,1253511),(1750,702645114417979425),(1751,14698094739),(1759,12147900559),(1773,1134992874514653275),(1774,1008891537675518010),(1780,846763051541749900),(1782,1035926881885814886),(1783,1139544862318485692),(1788,1417387),(1790,11812577446),(1797,1540241),(1798,1135026963334570077),(1805,9150688561780017922200),(1810,16979959953),(1811,53199082445646305766228104),(1815,2028466291749516073564784185065478),(1822,1053969871657287846),(1826,8670951592830543413382),(1828,1117015867252736089),(1832,131955691233424),(1833,120407731691654),(1835,963853889651286094),(1836,1135039612953878697),(1837,8634085150470546735193),(1844,1121524962492252266),(1854,10268844167),(1858,123617129618052973334986786),(1859,10537345171),(1860,1261713),(1874,1139543209359646889),(1883,129206173704365),(1884,684613669787197518),(1902,1080992561818869838),(1905,1080962878159519856),(1906,111829881506892948957519927),(1907,8633783376859517468778),(1908,9298244509318241558704),(1909,9298212975316300472413),(1914,1053910490579599466),(1916,139103456174248),(1919,16980025497),(1920,12550774929),(1921,981883686357368922),(1923,1116976276981882958),(1924,9150422813660022513722),(1931,9298275991627162722397),(1932,1134992874514653262),(1933,16711491729),(1934,9298239962829606887517),(1938,76170370100764090078830625),(1944,8633927499195157258346),(1949,14698029195),(1953,8043618171440365453455),(1957,74962256266689966742110352),(1958,9150548933144977547322),(1972,100949475365900790123339790),(1974,8486484144393913065499),(1976,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457317 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x296c0c5840d190d 0x8cc1208a8309fe 0x271408a832d045a 0x2a416681bf031e) (w 0xc941068224822b 0x6fc08a800f13f6 0x269402d864d0a76 0x8c05e82cd134e)) (q (w 0x23403080a901ce 0xe0a011c061134a 0x16e114822b03b2 0x186273809b0a51) (w 0x82a04dc07d0e41 0x2c9c29a40bd823e 0x10aa073c77f1516 0x80c1b041158b96))) (q (q (w 0xca41b781950a2e 0x1894628836705e2 0x11ac337832882b3 0xac4172815907ce) (w 0x28143c187a3056a 0x11c4147820108ae 0x62e6838c8682b3 0x14f20caca871355)) (q (w 0x1ce20cec17501e2 0x39f40ce812f025a 0xa6014850e833b 0x62e18c83150315) (w 0x1cc64382c90ac1 0x3b9a0cfc18b1352 0x231201dc16b0076 0xec23381b98462)))) (q (q (q (w 0x249c0b2816d0986 0xc9c643824d01be 0x67c0c589a902d6 0xb245de8c868077) (w 0xee0c589a90076 0x67c01d80d71bd1 0x2ec0ba403b8316 0x249c11884c302ce)) (q (w 0x14440118e5b187a 0x35e01d812d118a 0x130c2d18231124d 0x59c18e83d7064a) (w 0x35c0ba80bb02ca 0x4b4462846d123a 0x17407485111cb6 0x2034054887f0046))) (q (q (w 0xa40bb40bb8076 0x814775402982ea 0xf4431e8c87073e 0x2940ec8245064a) (w 0x940bc40a58146 0x4bc39c8085014a 0xee406489b50052 0x3a405d819511d6)) (q (w 0x396c02e80a910fe 0xec40685110046 0x35e0dc8926814b 0x37e5bf8c3d1dd6) (w 0x396c05d8195014a 0x296011803b0a22 0x8c2888e5b01bd 0x8205dc03b032a))))) (q (q (q (q (w 0x3bac12885570462 0x226422b8927125a 0x4c44958c230ab6 0x5cc060815d02be) (w 0x2ec15680291cd2 0x21640ca88eb080a 0x3a42888e5b1212 0x33c37d828f140a)) (q (w 0x3243a28bf50e9e 0x2a443f802300ba 0x294039803b101a 0x24ac23a82bc8043) (w 0xa6054887f1cd2 0x8c426184b91dd5 0xa45bf8c3d124e 0x23141cd846d123a))) (q (q (w 0x1d40398021025a 0x2fd420180a500e2 0x396c07480c90e8a 0x174288803b101a) (w 0x8601180a910fe 0x39402f8a750275 0x1a945438aaf0e72 0xfac1cf84c31dd6)) (q (w 0xc6464384cd124e 0x1d1402e832b062a 0x2dfc01180c9136a 0x1fa40c1880d1d0e) (w 0x32141d540298042 0xcac79882f703ba 0x11c428a892b18ca 0x2dfc496802908ce)))) (q (q (q (w 0x28140c1880d00ba 0x843f48023051e 0xee31381c88053 0xe7c01d89fd1259) (w 0x249c1f585730aea 0xb1c22b81ff1496 0xb244958c8708e2 0xa415682d1059a)) (q (w 0x80440689b50f46 0x843f481830192 0x8c02e890910b2 0x23ac26580d68043) (w 0x1fa40bf880d1362 0x1cf4010882f0302 0x2040bb817900b2 0x5fc40681810fd2))) (q (q (w 0x1ce2014c021105e 0x203473e80290a4a 0x20bc0c087e902fe 0x86449540298042) (w 0x1fa4406802908e2 0x84417818102fe 0x532010c02300ba 0x14dc0e8806b01e2)) (q (w 0x6744d88e89047e 0x3bfc5268c868053 0xf7c462403b899a 0xa43f4802106ea) (w 0x15fc07a88d880bf 0x321c16284710002 0xb241968ee91256 0x2a44cf824105a2)))))) (q (q (q (q (q (w 0x601d84cd08ce 0x20bc2fa83d108ed 0xcb46438f310436 0x24b426680211626) (w 0x78c2f8406b8076 0x4741e885af01e6 0x11dc26d86110232 0x34dc195882f0512)) (q (w 0x1ac1238c870592 0x24b426680290042 0xee10087b50076 0x31a000c00100bd) (w 0x96448e86030aaa 0x19ac1bb86410c32 0x319411684090ace 0x12d4227892b05a2))) (q (q (w 0x119c054887f0042 0x449383eb00be 0x1e0c01487e90806 0x1bec1478ab10402) (w 0xf34462406b819e 0x3dc232807b0696 0x1ccc03588d9134a 0xfac02f84670192)) (q (w 0x1fa42018001124e 0x263c46c40018052 0xbaa035c64d0c82 0x13741ed85bb1d0a) (w 0x99423e82e30652 0x8448488591256 0x1c621a8927123a 0x102424d85671909)))) (q (q (q (w 0x31941bb822d04b2 0xfac0f8807105a2 0x119c035803b124e 0x17c3ab87830f46) (w 0x21fc01080010402 0x601487e90152 0x36a450d8ad70e71 0x24aa000c0011132)) (q (w 0x396c014c47f0c86 0xee000880d0a22 0x249c3f483eb06e9 0x17e0108241047e) (w 0x1ae48e846d1189 0x21fc46c80e90c82 0xec000880d0152 0x2dbc22b40718c86))) (q (q (w 0x10e4493807386ea 0xadc010891d00be 0x21fc000880d1256 0x193401d80710152) (w 0x1bec5e5889880bf 0x18643a3892d14fe 0xadc28c8bf50552 0x21fc000880d01d2)) (q (w 0x23457640758152 0x346c39c81bd028e 0x1bd403a84030976 0x24ac15e805f11b2) (w 0x12bc3ab407580e2 0x1d426182c30cce 0xadc01d8021057a 0x236407480711256))))) (q (q (q (q (w 0x21fc000880d00be 0x2364074806b0152 0x4406803b00be 0x1ca01dc0a910fe) (w 0x840b88ef5056e 0x440680a910fe 0x249c120892711d6 0x231401d802108b6)) (q (w 0x396c014880c8077 0x6288803b0002 0x6600c801b0759 0x21f200dc4731905) (w 0xa643888750692 0xd94142871303d9 0x45c1ba8745196a 0x116c499403b8192))) (q (q (w 0x2c8439b830c80bf 0x26dc59584d707b2 0xa7408b837513de 0x3a4236406b84b6) (w 0x1ce4f7825a80e3 0x27bc1dc8c211175 0xa6014825b01d2 0x262000c00111f5)) (q (w 0x1ac40a40758152 0x20617b86d880d7 0xf74234846f0745 0x133c49d835310b6) (w 0x226c44b888b1126 0x22340b888a08133 0x52c05c40a5911e 0xbb205cc72903ea)))) (q (q (q (w 0x116c48f40bb846e 0x153433040d79186 0xdd206fc28f1562 0x15ac19a411987ce) (w 0x101c1c48017023b 0x24ec1ee85590826 0x1a41a9841f1842 0x1dbc06487450e66)) (q (w 0x133a096c53104b6 0x2a1409e412f911a 0x1a7450487e08277 0x11c413d414b91da) (w 0x5662b4815882bb 0x248c49583dd0901 0x57e46588f11262 0x232a0b2c24303d5))) (q (q (w 0x24520b3c85b0c96 0x13641ce416b8bda 0xefc124416d87a6 0x227c32588908317) (w 0x192c0b38930832b 0x150c2a2894a82cf 0xf145bc8cc2833b 0xb8a0cfc4e504be)) (q (w 0x116c42d850908f2 0x10920dcc19d07ba 0xa5c0b8850908f2 0x223c445861b0992) (w 0x1d5c449889f1142 0x165a0e4c2010f6a 0x247a0e8c1e70b6e 0x766238874b0ed6))))))) (q (q (q (q (q (q (w 0x21e20eec2bb0f01 0xaac63441e381c2 0x32c20f3cba1147a 0x7ae6438f0301f2) (w 0x7b644782971141 0x1e520f8cbdf1115 0x1a0a0fac5c518d2 0x18642018b8318ee)) (q (w 0xc0a0ffc6030c0e 0x1ac2101c52909fa 0x347a089c2bf0226 0x3ae44654205841a) (w 0x23cc30d88f08427 0x255c539421b8c06 0x200c479861b056e 0x11d43fd421d91e2))) (q (q (w 0x108424a83028447 0x2cec1fe42038406 0x8447d422f8a56 0x8ce15681728043) (w 0x198c11bc7271bd9 0x1c9c65842439a6e 0x46623e8118848b 0x566011815900b9)) (q (w 0x5941fb836d03e9 0x171428d824102c6 0x5962ce827e82c7 0x232c28f82130061) (w 0x1272018c8c71186 0x7d605484f7063e 0x84e1fc824d0e15 0x225c447859b1115)))) (q (q (q (w 0x1b1a039c0730493 0x1f0469b872705ae 0x13d2125c37703ea 0x97e1c98203047e) (w 0x227a13dc24109e9 0x225c44d87fb0422 0x9fe14182d28423 0x5d2142c4c30765)) (q (w 0xab4072832b0102 0x31e12c8d67018e 0xa8c23886b30fdd 0x26d40a582f902b6) (w 0x36bc394414b8192 0x52e0a588788513 0xcbc5898ea504f9 0x1ecc31942a98482))) (q (q (w 0x3c1a155c4a90766 0xac652d89d901e6 0x9e613c8da70e51 0x369c38681b90e41) (w 0x26d4158847f1712 0x9e410087830192 0x2243bf84508373 0x2a840dc83750c66)) (q (w 0x395a0dcc4a5076a 0x2f8a158ca5b1b5e 0xf7442d8353033a 0xac215ac46f08d2) (w 0x12944ec8e5701e6 0x1c846d4880e8563 0x36a438642bf80ce 0xad44058daf0587))))) (q (q (q (q (w 0x129423982b1057e 0x1bc78d830e8563 0xac41ba86330112 0x27f40dc864310f2) (w 0x10642c880a9173a 0x3244da87330cda 0x2b22037c2010f06 0x5cc07281751b4e)) (q (w 0x224412c8215055a 0x10f4530406f80de 0x9640a741b99542 0xed404c82b1882e) (w 0x1b1c0f281b910f2 0x16440548b9d00ea 0x26d439984a50832 0x1bc06786b90192))) (q (q (w 0x30cc31982848133 0x392422d42859e76 0x1e8c6d780670062 0x53c20b40678402) (w 0x6e427f83b503ca 0x2a406381ab173a 0x33c35c86fb0832 0x1bc04c889104b2)) (q (w 0x26652682a880df 0x33841908a87031d 0x9041978b13065a 0x53e0548b9d00ea) (w 0x1d41208341065d 0xaa455083b48553 0x2a40378099029e 0x2f40ba406f8832)))) (q (q (q (w 0xaac54580fb0c6e 0x34c432181e5031e 0x10640548593087a 0x53e78484ce81f7) (w 0xf7c4e282971095 0x2f6c706854f1516 0xb160448cea852f 0x10f414b86430555)) (q (w 0x3ee03780fa858f 0xc4a0f6c1f103d9 0x105c18b831d0d1e 0x2a44fe8d31076a) (w 0x164c164c8790832 0x336c14542e18152 0x2f6c70682431a6e 0x52c1d9865318ca))) (q (q (w 0x31c0d582c50c66 0x1bec06489b50e66 0xb840f68879019e 0x2f207dc06f01f6) (w 0x284698817503ca 0x28620c80a90b26 0x1ec0258369120d 0x3a407581790072)) (q (w 0xd2421b80e501da 0x103c6b0859b06a6 0x23e445e80a110f2 0x23d4448884d11c6) (w 0x1d143a88a6f01f6 0x1bc064825b0e66 0xcb402a81c88143 0x164412082a9065e)))))) (q (q (q (q (q (w 0x1bec20c801f0bb6 0x63a02ac0cf0d72 0xcb46708a8d1516 0x1d4120843d065e) (w 0x106400f80a90b26 0x54c602813c817b 0x22f4481840f06a6 0x15444888e311f2)) (q (w 0x28400f80bd10f2 0x1ca202ac41900de 0x12d47248daf1b52 0x1be162863306ea) (w 0x1bec09780c70356 0x28643c8285019e 0x2f60ba8da70195 0x15432686410141))) (q (q (w 0x3ee326812e8143 0x4cc53080850a0d 0x2160ba81790282 0x201477f87271ac5) (w 0x174c43c814b8346 0x96432089010c9a 0x48c0d841539122 0x4c54382cb104e)) (q (w 0x104c4028daf14c2 0x1d9c32688790346 0x180c29781a9173a 0x54c481861b158e) (w 0x240412c825b14de 0x284448884d11fa 0x15432085510b22 0x142430d818a8027)))) (q (q (q (w 0x228444f8195111a 0x26d443c88931116 0x28610087a30192 0x904681857d0659) (w 0x392423882888247 0x93473e84f482a7 0x12f20c5ca870a0e 0x2e0058145072e)) (q (w 0x69c2c0823b1765 0xcbc589827d0156 0x4c04c80630482 0x4a407f401380aa) (w 0xec09a8cb50256 0x1ac41d38513098a 0x130c0648745051e 0x114c1198b7e8077))) (q (q (w 0xec0488375097e 0x59c063821f030a 0x1ccc4da86fb14de 0x96406480cf04b6) (w 0x19042a88879025e 0x52c480403b8c9a 0x21e409782590076 0xee32686410ba6)) (q (w 0x8742fc80e71bb5 0x18e07280f70c16 0x17a073c64d00a9 0x2f6c03c84710226) (w 0x158c3ab405f82ce 0x39c43c80a500be 0x190402a80130076 0x193443c40ff80aa))))) (q (q (q (q (w 0x44e12c861b0006 0x240c08986411201 0xec07f889111c6 0x86a01dc01300aa) (w 0x2d2a07fc2591dca 0x324c28341138482 0x14bc01682d3034a 0x6243b1879901fe)) (q (w 0x2c4c19682ad05ee 0x21e40528241065e 0x26400980a901ce 0x21e2016c0550076) (w 0x20144e3867b1516 0x209c08981a5094e 0x240c480861b0e02 0x1904016889111c6))) (q (q (w 0x154009803b0132 0x53c07b80bc8027 0x1fdc23380f4805b 0x100c1e0845b0c72) (w 0x1c34390819b14b6 0x9e4261843d031a 0xed400986f50556 0xee00980a91332)) (q (w 0x7c40a780ad0bdd 0xd6202ac88f1116 0x15a426384c50232 0x22ec46388cb0a62) (w 0x96c3b788c3117e 0x10242ab88e8814b 0x1ec11685ef00a2 0xf740d58ad31a3e)))) (q (q (q (w 0x8043c180c90e66 0x85a028c43d0136 0x2efc37280e5023e 0x27f415580a500a2) (w 0x1ccc2258055018e 0x406786fb0192 0x118c09680d680a3 0x87c0af825908e2)) (q (w 0x14443c80df025e 0x29bc00080a90076 0x35fa01dc01304b6 0x14646188cb156e) (w 0x271438685691819 0x8043c1843d04f2 0x96c537825900a2 0x96430686f500ab))) (q (q (w 0x96c5378aa1005a 0x2c478b402d8002 0xf742388605120e 0x964306805108b6) (w 0xb443c812f02ce 0x29bc06489b50e66 0x152016c00104b6 0x2efc42d8297000e)) (q (w 0x964031860d00a2 0xb402f81ed10f2 0x3244da80010076 0xb6009825b14de) (w 0x204214403b8c86 0x1bd44fe87911332 0x188c0f4833680a3 0x1444668a3503a2)))))))) (q (q (q (q (q (q (q (w 0x180c30386190826 0x14c40d681af08c6 0x22fc4208259018e 0x33c37d888b1186) (w 0xa3c3bc825b14de 0x6409d405590f2 0x11bc2298b2b071e 0xd4c49d8aab10b6)) (q (w 0x225c44d84cf03e2 0x3244da87331126 0x6612d876f00d2 0x8b403d89070399) (w 0xab408f832f02ee 0x11bc2298bcb042e 0xf740ce885b086a 0x3244da873308b6))) (q (q (w 0x8043c180cf0df6 0x1d3c37a82be80c7 0x64031839101be 0xec43c805500d2) (w 0x4054802d0caa 0x96c3b780c90e8a 0x6600982950026 0x18c151402d8c9a)) (q (w 0x18cc0488375096a 0x31c0d58185058a 0x407d80cf0df6 0x64009802d10f2) (w 0x4c14a80190c82 0xb6120833c8033 0x10f4065403b949a 0xcba031caa1085e)))) (q (q (q (w 0x206054824119c2 0x18c447869503ca 0x222c14787790002 0x2f44474091912e) (w 0x22343a5834901ca 0x225c44f809110f2 0x6cc06487451116 0x204102832c8123)) (q (w 0x24406381ab0482 0xcb2048c0cf0df6 0x9040408b1304ba 0x244056cd05014b) (w 0x2ac77f8bf88123 0x12d423a83d10ff6 0x190444f8879111a 0x282055c64d149a))) (q (q (w 0x15442ed80ab0c9a 0x24604886410366 0x6ac1208dfd0059 0x33c37d8091018e) (w 0x21e2009c0190026 0x21e200cc0e1056a 0x24633680e102ba 0x19c03785230109)) (q (w 0x3244da81b910f2 0x21e2033c0a90b26 0x244033805f058e 0x26d400980a90b26) (w 0x231c45f88c30192 0x27dc31940679196 0x26d43a284b503b2 0x4c0f1806f8192))))) (q (q (q (q (w 0xb342ad408580ce 0x17ac00c409196fe 0x8043c187330b22 0x3244da83dd113e) (w 0x274c04882a48033 0x2a1c39440918cea 0x24403c8285026e 0x216c2618019106a)) (q (w 0x21425189231262 0x3244da801300ce 0x3bfc3938a0a8033 0xd4c23d880500cf) (w 0x23e433680e110f2 0x5c2364079917a 0x298431982bb015e 0x36a416287670ed2))) (q (q (w 0x20140d585330b26 0xd4c23d8a591736 0x240c62980e110f2 0x22f4480893f00f2) (w 0x23d442688fd11f2 0x1d143c1876f0032 0x324100825b0e66 0x5e00985910152)) (q (w 0xb1200cceff0489 0x147c1de87dd0356 0x15a403a80190ffe 0x1e646388cb1186) (w 0x5a042ceff046d 0x4c15e801306ee 0x37bc5dc8ef8802f 0x17140b1801f06da)))) (q (q (q (w 0x30cc09b8a5a803f 0x232c32584c31e32 0x13340b5806a8123 0x2a42c980a502a6) (w 0x12940708377057a 0xd4c3a782010f46 0x1c32035c0c90e8a 0x130c4168c33026e)) (q (w 0x2494491864b0a0a 0x26d40c5809100d6 0x21e41bb82bd0192 0x4c00b801f01c2) (w 0x24626680a480d7 0x1d14050c47b100a 0x22f448080c906a6 0xddc15e806b11f2))) (q (q (w 0x4c00b80e110f2 0x133424f8b9680d7 0x2ae06489b5014a 0x22f448083530141) (w 0x3243a280ab11f2 0x38443c801f00d6 0x4c00b82bd06ee 0x231c0ae88ca802f)) (q (w 0x3922035c8c3117e 0x1bc25182a50e4e 0x274c01a866d00d6 0x26d443c81670986) (w 0xddc07082bd0192 0x5c14a8013002e 0x3c64308882080d7 0x3cec319406f919a)))))) (q (q (q (q (q (w 0x2a1c43c8a5b096a 0x233476e806f01c2 0x2864cc888b1196 0x4cc0e58bfd1661) (w 0x3c5c606842702da 0x12d4151846902b6 0x3244da874506ea 0x2ae26182010f06)) (q (w 0x3cec78e8a870e41 0x59c055863307ba 0x266405080e110f2 0x32410089b50f6a) (w 0x4c00b806b0002 0x1a945438b368143 0x222c4668edd00de 0x282037c2010f6a))) (q (q (w 0x78a050c01306ee 0xddc06489b500be 0xa5403580130142 0xf440f0406b802e) (w 0x2440708e4906ea 0x28615e8cd50152 0x742668d3702dd 0x4cc0ba80e50206)) (q (w 0xc82055c0a91496 0x3cec19782830332 0x2ac2838c23049a 0x26d41bb88790316) (w 0x2844cc80c901c2 0x4c00b806b0366 0x269c7a189a48157 0x21ac0b88f02815f)))) (q (q (q (w 0x292c2668d3702de 0x182c126834281af 0x6cc06489b501ae 0x1a7416f883481af) (w 0x1ae43da815b08e2 0x80402681170ea2 0x383443c80c9019e 0x28400080e101ae)) (q (w 0x1904052404d8366 0x2ac02680a19a0a 0x9c009801700d6 0xadc19f40138152) (w 0x184200bc8f11006 0x76a026c5b109b6 0x1ae05789a701ee 0xa3477f8157076a))) (q (q (w 0x14a2055c5d30152 0xa1a057c4e5019a 0xca2066cb7f09ee 0x14b459683d117b2) (w 0x10642b4843908ce 0x93c1b8846481af 0x2f2c72882e901ca 0x226c059808f0572)) (q (w 0x1fc15b80d700fa 0x33c37d85110156 0x35e05782010f06 0x3940f28bbf1a61) (w 0x1b9c10b80e78416 0x2f2a07dc0af113e 0x35c44b8f6d01ce 0x33c37d80fb056e))))) (q (q (q (q (w 0x1064288807f015e 0x2a41da80ab019a 0x12da06bc0e10157 0x386c27d843b02ca) (w 0x79c1348207036e 0x14a459d81c70282 0x39e05484e50a96 0x27f42c9839900a5)) (q (w 0x3bfc5968b190152 0x14ac1b68b8c80a7 0x81c0dd8a3d0b96 0x35c0738053092e) (w 0x27f404240538156 0x466029801281f7 0x119c0b580a708d9 0xe841c683630a5a))) (q (q (w 0x2c2c29c8f4b07a2 0xf8c03d8089120e 0xc41a980a90b26 0x1dbc018806910f2) (w 0x96c39987450f46 0x29e43c80c90402 0x18ac25684830f3d 0x8f400a84331c5e)) (q (w 0x15cc087810d1346 0x1b443a287510df6 0x324067825108ae 0x3a40d182b70962) (w 0x23a47b688c31ee2 0x2154482880b1246 0x29c44b891f105a 0x21e407381f50232)))) (q (q (q (w 0x2ac33680a901ae 0x27f403540158026 0x303c152406b9dfe 0x27f43938019190e) (w 0x1ac43c80df01f6 0x96c3b78eff02ae 0x98206bc19f0152 0x222c44c8569006e)) (q (w 0x224c41e889f111e 0x15a406d88ca806f 0x89403d822d0812 0x31c29f81ab1a9e) (w 0x33c35c86fb006e 0x249a01bc2010f06 0x23b441888c712c2 0x1d4426180371136))) (q (q (w 0x23c1e8819f0192 0x196032808e806f 0x230c047cd331239 0xdc44b88e91eda) (w 0x1d4400480650986 0x2cc06b819f0192 0x134c14f882e806f 0x3d3429489f30986)) (q (w 0x233c20789a308ce 0xdc43c80df0062 0x3243a2819f01ae 0x96c3b782010f46) (w 0xfbc34140378152 0x2cec4f681b7076e 0x11342728cc30a52 0x2ce01b80e080cb))))))) (q (q (q (q (q (q (w 0x3c0c06bc3e10901 0x646438ee30272 0x36e4fe872701f6 0x3d3410840dd81ba) (w 0x24ac23d880c8233 0x1f4458a8b408253 0x4ae40387f31006 0x24544788b150fdd)) (q (w 0x4ac074847b08ba 0x23a095c3530252 0x320a047c8e91eda 0xfd4020846700e2) (w 0x130c047812b09fa 0x4640db83631676 0x2cbc018831b00d2 0x21e4020c0dd09d2))) (q (q (w 0xd44c580650166 0x1e8c3b78037089a 0x96c39987450ea2 0x4c00a80c90402) (w 0x1c62558148802b 0x2bc11785270229 0x14a2047c20309ca 0x2e32021c4990086)) (q (w 0x105a057c22f0b96 0x164c5c68d310d02 0x23c20c80af0152 0x23e1bb844304a6) (w 0x922057c25903fd 0x31a059c7fb01d2 0x1ae429f86fb1a9e 0x118c285807b019e)))) (q (q (q (w 0x10c43c80b304b2 0x96c53787450886 0xf443218377033e 0x23c064873304a6) (w 0x560098015011f 0xed406ec6f50371 0x36a453041158152 0x464095cdaf0dea)) (q (w 0x174423d87d0825b 0x4be1a985490ad2 0xeac67884370671 0x3a417f83e108da) (w 0x24c449c88350fde 0x130c0978813122a 0x8bc1b1822d06a6 0x2cbc7a584f50062))) (q (q (w 0x12942c8825f0256 0x1d143998879013e 0x1ed43d187830192 0x454070812d0402) (w 0xc8c5ad8366826b 0xd8c11680e90962 0x13d44058f7107c2 0x97c09587e71e96)) (q (w 0x4540708879013e 0x8043c180c90da2 0x230c4918855123e 0x540098135124a) (w 0x4e635f8924826f 0xff209dc7b30105 0x2cb429686c106e2 0x3dc24689a70a52))))) (q (q (q (q (w 0x102458f845681ef 0x8043c18569056e 0x24e428e88f0828b 0x4e44744149913e) (w 0x8b40a48145112e 0x1fc00480b509ea 0x10f404d813b01ee 0x1d4428880a90b26)) (q (w 0x1ed406786b90192 0xadc44f41398402 0xe2060c0c70182 0xd241a980eb01da) (w 0x1ccc447888b0492 0xe606487510e8a 0x1ec2508ab90965 0x96429f85410456))) (q (q (w 0xe444f4145858a 0x33c35c8145107a 0x96c537821f10f2 0x295c0c889248073) (w 0x26a0a2c8971246 0x1c9c6d481bf0072 0x29bc43c81450152 0xe642d5403984b6)) (q (w 0x464597853f0bb2 0x2a403a85930072 0xe609c80cf0d72 0x36435d409b81c2) (w 0x26bc16280f1001e 0x36a412581bf14c2 0x2a42c980750e4e 0x4e62b4854881b3)))) (q (q (q (w 0xf8407481c3078d 0x24c43f7881311e2 0xb147a583630272 0x157c2a181ab035e) (w 0x4e603483530ab2 0x38bc0e7843f01a9 0x115c1a68355080a 0x268c12b810f021a)) (q (w 0xadc11e847b1af2 0x24947b880e90346 0x202c482892311d2 0x14bc2d581e50272) (w 0x2d7c2ec839900d2 0x36408c8b2f0062 0x1b4405480750b26 0x1bec06487450e66))) (q (q (w 0x8043d180cf0d72 0x21e401c825b0ede 0x4c00a81370136 0x1c3460787288137) (w 0x36a415f8a5b0e72 0x41412d876f0dea 0xf841c340d59b5e 0x1ce43948569021b)) (q (w 0xafc00889c514b6 0x36bc08286f51b52 0x36a432b8608821f 0xf8427583870dea) (w 0x32e43f385b106f2 0x248c461891d124a 0xe4c04f810f123e 0x8043da87831b5e)))))) (q (q (q (q (q (w 0x296c0868738826f 0x10f42b48011138a 0x183437a813b04f2 0x384550806304b2) (w 0x1fba008c25b14de 0x4bc4988939081a 0x13d4116823f025f 0xc41a98129013e)) (q (w 0x3243a2801110f2 0x4dc10087a30f06 0x3440308cb88023 0x135420189a281a3) (w 0x266443c8f7109de 0x202c15b80d101c2 0x248c461891d124a 0x1d1409b8011123e))) (q (q (w 0x3d2008c0a90192 0x46c070877f0b06 0x3dc24689a70242 0x53402c80a281a3) (w 0xb0411f80f10222 0x14dc3678e890112 0x24b41c088ea80b3 0x227a051c8991256)) (q (w 0x1542988c0f01fe 0x21e405480df0146 0x300c0ee8b9a8147 0x231462983e106a6) (w 0x249c49682650fd2 0x3d63c189091256 0x2284445810d0fb1 0x23cc1f080f881ef)))) (q (q (q (w 0x4363f888cd0412 0x13ac1e88c4b0871 0x15a408685b1070e 0x44610087b50f06) (w 0x1c8416f84a71061 0x1f444d88ed1266 0x23c406b87ee80fb 0x3d403e81111196)) (q (w 0x3243a88da900b2 0x8043da80cf0d72 0x34443c825b0ede 0x96c537876f0146) (w 0x20b202cc0d10022 0x249416f80d18486 0x16444b88e9123a 0x33c35c80c90ea2))) (q (q (w 0x16600882010f6a 0xadc0fd846707c9 0x244d780b50292 0x1d44288807f0276) (w 0x1ed406786b90192 0x28c0a240098402 0x29bc3b7800910f2 0x38402c801104b6)) (q (w 0x2242c4827e8013 0x1fe05486cf1c16 0x8b433184a70065 0x1fc7a5812f135e) (w 0xd4c09480110f06 0x16410087a30062 0x3243a2800910f2 0xd342de40338152))))) (q (q (q (q (w 0x268c2688599184e 0xb641c585b108f6 0x2474492880b1ee2 0x247c482892311d2) (w 0x46401880690066 0x4402c800910f2 0x1e8c06487450e66 0x1de412d876f0402)) (q (w 0x26c004c0a9051e 0x28e2008c0150026 0xff42738a8d088e 0x7e4077822f082e) (w 0x37403a85270d8e 0xce1bb84190406 0x1661ea808907c5 0x16a203fc9d10b4d))) (q (q (w 0x3bc29583bb0762 0x21e4059853f00fe 0x164c02c80430c86 0x1ae406487450152) (w 0xce20c8033019e 0x126416880d30cd5 0xce019837680ff 0x394294846708d9)) (q (w 0x18c05e84c310f2 0x22643ec83e1083a 0x18e44d88a11116 0x2312030c0a900c1) (w 0x140c483405580aa 0x241a04dc52b07a2 0x138c07783d115c6 0x1bd429f80550136)))) (q (q (q (w 0x31c32181ab10f2 0x1ae437d80c90e66 0x1ed41018063019e 0x18e01982010f06) (w 0x1034074822d0341 0x247449287e71016 0x21e402a8897123e 0x10c1bb864300c6)) (q (w 0xcc06786fb0406 0x14dc0418d708087 0x162c03f80a900b2 0x10c1ea8f1b135e) (w 0x154c1f083c680b3 0x3dc3ec838b0faa 0x2284447888b1132 0xf440f540639136))) (q (q (w 0x1a3c4f282a10cc6 0x20bc3dc88ea80ff 0x15ac0c34083925a 0x7442ac88250b62) (w 0x20c2988ca3021a 0x6140d6835300fe 0x21e406f821f00aa 0x2a43218259018e)) (q (w 0x1ed406786b90df6 0x96c537876f0402 0x1de4021805900c6 0xcc0648733051e) (w 0x18e086893280b3 0x37b202cc05906ed 0x20b44f286630d1e 0x23a448e892505be))))))))) (q (q (q (q (q (q (q (q (w 0x1d440218059112e 0x1ed406786b90192 0x44021c0330402 0x294a008c013002a) (w 0xd1c62c820f07da 0x4c01680158b8a 0x1d6a02cc011149a 0x23429481c5088a)) (q (w 0x74c5468229060e 0xcbc19683f303aa 0x29403a85930e16 0x84c05482410102) (w 0x164008801300ff 0xc044dd83068107 0x13a04dc27b0442 0x20c04880a503ae))) (q (q (w 0x4405680590022 0x13e0cf82bc8023 0x8ba02cc223113d 0x139414681c7008a) (w 0x11615e864d0a4e 0x4ac02ccf4d00b1 0xfc071408390f2 0x39441fe8a8701e6)) (q (w 0xe4c103844914c2 0x47c0e3403f9b5e 0x205406281b10986 0x24612c81a3101e) (w 0x18441b186210675 0xabc26183030756 0x47c0b981c70566 0x204c0d882ff01d2)))) (q (q (q (w 0x61404889311272 0x1ed40418259018e 0x21e406782010df6 0x2c01f8061016a) (w 0xaf432680450a4e 0xb5c0068d308017 0xe9477f8b190ebe 0x11602c8878807f)) (q (w 0x1b9c09381a30fe5 0x11412c801700e2 0x21e4067828f0df6 0x174c01f80cd002f) (w 0xfe00582bd0c9a 0xaec0a882931965 0x9b400181a90ece 0x227c447861b04ce))) (q (q (w 0x3243a2889b1142 0x117c29f8d308007 0x87c00180ff0a5e 0x1ae4537864d10f2) (w 0x16442a880cf04b6 0xe01f82bd0016 0x9f2005c02300b9 0x8fc72981b5062e)) (q (w 0xfe74482c51c16 0x114423680f319f5 0x5e40a080e500b3 0x18cc483807b02ee) (w 0x143202ec00b007e 0x1c647c806181f6 0x53202ec05d007e 0x3a241a78e0b063a))))) (q (q (q (q (w 0x39405f80588107 0x241c03d817702f2 0x18cc03880598016 0x324399805d0106) (w 0x13b42ad405d8026 0x1e2041c10900e3 0x2a42c9807500ba 0x1c3202ec0130016)) (q (w 0x1e679d8daf1cfa 0x202c0bf80711059 0x2245678a6080e3 0x1102048c34f058a) (w 0x296c390872902a6 0x36bc73e89c5138e 0x28e79d800b0046 0x2ce02e8f3b0121))) (q (q (w 0x1e8c39980590061 0x4ac00582010192 0x2a405986330b26 0x1c32059c05d0026) (w 0x2a1c0ba84bb0186 0x136c619882d0266 0x230c23882310986 0x23e4491891f124a)) (q (w 0x174009800b0166 0x74c18a830e8167 0x22470586cf029a 0x1d4744834f058a) (w 0x233205ec0a90b26 0x231c465884102b2 0x162062c8bd117e 0x3142c980bd0c66)))) (q (q (q (w 0x2cc06487330152 0x105202cc01300ba 0x23a449288c307ba 0x16447c8923123e) (w 0x4c005805d0166 0x2a42c9809080b3 0x2a41da801e80bb 0x7e02c80130046)) (q (w 0x3a1c42584151389 0x1302048c46b0f12 0x2a1c2d0817511ae 0x2a3416287950266) (w 0xcbc19681d3034e 0x17242c98081014a 0x7c02c80a90482 0x2f0a062c0bd0167))) (q (q (w 0xfec20081c5090e 0x16c0f08077011a 0x2a3439381d3034e 0x294197832d1626) (w 0x9042e485930102 0x16405980c50152 0x389401f401f803e 0x32c400c8276807f)) (q (w 0x3bfc6d640598d1e 0x241c03d86a5061e 0x16e347800b00b2 0x19c40282ad06fd) (w 0x19b400580a9042a 0x19c02d806080cf 0x3354319807506ee 0x1ccc06786fb007e)))))) (q (q (q (q (q (w 0xfe00f80130192 0x2a42c982c906ed 0x3bfc006405b8046 0x8c0548bbf1ae2) (w 0x4c01f805a801b 0x794158403f803e 0x33c363835b0d72 0x1741bb89e30256)) (q (w 0x7c01f80750552 0x3cc065405b8026 0x1d3c0bb81790ff6 0x222c555835300f6) (w 0x2fe202ec8911136 0x34c2033c30513ca 0xcac17b82db03ca 0x96406786b905a2))) (q (q (w 0xe7c4f2801a8103 0x19c0408f251b5a 0x6e00582010eae 0x3da4049855504c1) (w 0x31c77288f90016 0x23f43f188e3117a 0x29bc399801b1122 0x33c12d80c90df6)) (q (w 0x2f41bb86330832 0x164c03a82a90d1e 0x7c009800b0152 0x2ba00dc05b007e) (w 0x1c408c80570a62 0x96c537802301aa 0x17444b401f8016 0x8fc0448226807f)))) (q (q (q (w 0x300c2b4808480af 0x1c9c15f82a502de 0x15c0418633020a 0x7f4100801f006a) (w 0x401189fd005a 0x4c37a801b052a 0x2941a184f8803f 0x28c03c405b8482)) (q (w 0x1b3c589858905a6 0x16c054823f0112 0x241c0588dac80bb 0x2c0648733021e) (w 0x19c161850c80cf 0x2664037805d0c66 0x6c14a801f00b6 0x369200fc0130dea))) (q (q (w 0x37b202ecdad1b52 0x27f4028825902d2 0x1a3c05281c106ee 0x21a028c25b14de) (w 0x2a3462d820d005e 0x1b3c0a0813302f2 0x86474480891c16 0xb3c08e40678dea)) (q (w 0x10c420982bf0712 0x15643a783c70a8e 0x6bc28086030c0e 0x27bc37a853106a6) (w 0x1de412d8a6f0ede 0x9640648733051e 0x143402680d080df 0x1ba026c925123e))))) (q (q (q (q (w 0x1bec02a80c700d2 0xddc12d876f019e 0x1440338633009a 0x1ed44f78733007e) (w 0x80412d80c9014a 0x2c011801f0d1e 0x6c00982950002 0x162416b8056803f)) (q (w 0x382c04486cf062e 0x303c02a403f93fa 0x96c3b780a901be 0x36c2ad8dac809b) (w 0x130c030804d006a 0x57c01f863308d6 0xa54000800b0046 0x4c4fe802d003e))) (q (q (w 0x85c039403f8036 0x5dc0bc811f01ca 0x37c1ee850b00f6 0xb401f837700b2) (w 0x1ccc14a802313fa 0x4c005801f0192 0x15a01fc01b0152 0x1b3c589858904ba)) (q (w 0x13611f80891c16 0x2124474815911d9 0x1340318633082a 0x40af847102d6) (w 0x7c10087a3052a 0x6c01f805b0016 0x2ef413740518026 0x2fc6b88103029a)))) (q (q (q (w 0x3a2404486cf02f2 0x15601180a90432 0x8b402bcaf900f9 0x3b8a02ccc651b52) (w 0x36b420e89e50cc6 0x18c31980591e4a 0x16c028868f00aa 0x1ed43c182950002)) (q (w 0x290406786b90402 0x2c00d801f051e 0xea200dc03f0026 0x2241628b1315be) (w 0x272200fc23b047e 0x77c6d48e87094e 0x7ca01fc89106b6 0x36bc02e40518266))) (q (q (w 0xe5403b80511b5a 0x3912028c9fd0046 0x36a477f800f031e 0x36b2007c9fd0e4e) (w 0x14400780558aba 0x42a028c01f057a 0x130c0ba84bb0186 0x36b41cf8133150e)) (q (w 0x48c09586331c92 0x298202ccaef0046 0x36a409180b51d0e 0x14843ff406195de) (w 0x60c0c080611c92 0x2a402880590a82 0x8043ab82590046 0x2bbc12d8a6f0d72))))))) (q (q (q (q (q (q (w 0x33c37d80c70356 0x7c01f82bd0016 0x240a028c0130036 0x238c37188270202) (w 0x271c6d78e87001e 0x24040d188051b52 0x31c0d58aef00a2 0x33c14786fb1482)) (q (w 0x7c01f82590016 0x190400d82bd0026 0x4cc214400f8036 0x146011899900ba) (w 0x3bfc00c85ef1e05 0x1ec028805513fa 0x8e40068ad313ba 0x31c01681ab1a3e))) (q (q (w 0x33c37d82bd13fa 0x3600f80c90e66 0x7c37a80510579 0x8b402b836a8033) (w 0x347c4ee807b011a 0x2d4253866315a6 0x15040d581810246 0x1ed43c18259018e)) (q (w 0x33c35c86fb0402 0xa3c520825b14de 0x6400580c90e66 0xa5400f803f001a) (w 0x4c00d800f0002 0x6c320801b057a 0x5d443381768003 0x3e7248458801b)))) (q (q (q (w 0x60548001004d 0x5f4405401380a6 0x4c05387e7105a 0x2ac07381f5017a) (w 0x4e00080110046 0x1cec30884df05cd 0xd342ba841b0676 0x95c12884570862)) (q (w 0x68c15b84b108f6 0x4ac7b8880b1346 0x2494461891f105a 0x27c42a89051246) (w 0x129408a8135025a 0x2c01180010152 0x8043da80130022 0x46200cc0c90e8a))) (q (q (w 0xe4008802301b2 0xe406c401b8002 0x7e00980190002 0x9c41ab80930645) (w 0xf84208840508ae 0x1f9c6bc89a3056e 0x23a448f8f711016 0x7944828923124a)) (q (w 0x176429785ab0272 0x1d405e839916be 0x1ccc3c180a90b26 0x33c35c80c90e8a) (w 0x1a40118001165e 0x1dbc10087a30062 0x7c008800b04b6 0x4e00980190036))))) (q (q (q (q (w 0x4009801500fd 0xcb41238bf88027 0x227c1e782f71a6a 0x48a00ac4cd1142) (w 0x6612c80c70356 0x1bec21684c3002a 0xc04c80cf0d72 0x560098001057a)) (q (w 0xc04c809b0089 0x540098001057a 0x33c37d86b90032 0x40098003057a) (w 0x2b404780328007 0xe00186410002 0x1134032849d0081 0x8043d18037006a))) (q (q (w 0x3243a887450e66 0x2a4001825b0ede 0x4400580230002 0x22005c0030076) (w 0x2c000800300b6 0x2fe41e5803c8013 0x274c0708f4b0196 0x27c1a881c71676)) (q (w 0x40cf84e50a96 0x25403587fa8017 0x6f424880c11396 0x2bb408f80e50356) (w 0x17bc03d817702f2 0x1ccc02687d907c2 0x33c37d80c90ea2 0x223c1c580090152)))) (q (q (q (w 0xaf444580031132 0xc004889b0016 0xc02780088017 0x267400b40118002) (w 0x38f44c5835f06e2 0x2bdc205837d0c9a 0x6ac00180010012 0x1ae437d80c70a7e)) (q (w 0xaf4008800b019e 0x2e001803b0012 0xaf40368a3f02a1 0x8043c187b509d6) (w 0x227c44c889b0b62 0xc004800b1142 0xdcc63f40118002 0xdf42b2864d06be))) (q (q (w 0x31c0d58af70816 0x1ae437d82990a7e 0x40018009019e 0xaf400440118022) (w 0x32f40cc40118022 0x90464d81250786 0x42168113005a 0xc00580111cb2)) (q (w 0x292c13d40098012 0xc0088009005a 0x190404740038016 0xa004c0030002) (w 0x400180430c82 0xc2c00180a10012 0x212c2cd8a5a8003 0x200c2cd880a8007)))))) (q (q (q (q (q (w 0xb5400040098ffe 0x4668080008017 0xbd42bc826b14f1 0x2009c00119f2) (w 0x7dc000401584c6 0x661408000802f 0x200dc1470001 0x4c4000401f8286)) (q (w 0xb609f80008047 0x2018c2ef0001 0xc24000403385ea 0xde50d8000806b) (w 0x201cca230001 0x2884000403b976e 0xfe2bc8000807b 0x2005c00b1bb9))) (q (q (w 0x9cc0004041943e 0x11650a80008087 0x2026c1610001 0x2804000404f9e02) (w 0x14e517800080a3 0x202acce70001 0x15dc0004057816e 0x16e346800080b3)) (q (w 0x2024c0490001 0x31d400040618cca 0x19667c800080c7 0x2033c0fd0001) (w 0x1d6400040699a26 0x1b605d800080d7 0x2037c2fb0001 0x11c000407195ae)))) (q (q (q (w 0x1ce0f78000808f 0x203ac2910001 0x8d4000407785ba 0x605c800080f3) (w 0x10203ec9df0081 0xfe20c807d007e 0x16141a0804d1459 0x1bc1da40418482)) (q (w 0x17e03a805e809b 0x164c02d808d00f1 0x39245c8800080ff 0x600d806f08e2) (w 0xc44046818f00d1 0x39425d803d177e 0x408b801d0986 0x1bc04a801b013a))) (q (q (w 0x6026801b00fe 0x4026807f0529 0x4408340018036 0x63c4e381970332) (w 0x5dc4cc808d1b7e 0x1fc00086f51d12 0x1a2a000c04d0036 0x1d7c2e68eb719c6)) (q (w 0x3be401880150536 0x64c04680570092 0x1fc0168b7100fa 0x4602680170b26) (w 0x17c04a40158002 0x1bc03982010eae 0x5414a8001002a 0x18cc0488dac802b))))) (q (q (q (q (w 0x23400c80750076 0x3a240bb86e500ce 0x134037809500fe 0x7600a80730002) (w 0x296a018c06100ed 0x47c0288039012e 0x3a01dc02d003e 0xec6d4802f1a42)) (q (w 0x1bc064875106ba 0x5e40118789023e 0x5e401880210112 0x7c016805d0112) (w 0x1cc000801d0046 0x1b944e34001802a 0x201401b8da90016 0x3241a9874508f6))) (q (q (w 0x447c8901117a 0x2a40378095004e 0x1545c380588003 0x6c005c01700fe) (w 0x4c4cc806a801f 0x5da009c00f0036 0x1ac03440158036 0x22c53c801905e6)) (q (w 0x3c00d8013002a 0x1c21483768027 0x4c00d800500de 0xa2002c001001e) (w 0xc386400788e6 0x3c40358d150116 0x1c0ba80e50012 0x1bc0648745012a)))) (q (q (q (w 0xe0008377000a 0xddc003c0070011 0x2345c8817b01ca 0x406480030e8a) (w 0xe002806f012a 0x47c01c8d5d15c1 0x26016801f0046 0x369c07280f3000d)) (q (w 0x3243a880090e8a 0x1bc04a80050006 0x12a001c00106ee 0x3a4075836904ea) (w 0xa7c399875101da 0x324249813d01f2 0xfc207834911f6 0x238c42688f510ee))) (q (q (w 0xddc47c88bd06a6 0x1bc04a80050006 0x605480010caa 0xe02282a71739) (w 0x16c01582550449 0x5c03c80650006 0x18c34782d68007 0x335402040059bf2)) (q (w 0x1c342508720800f 0x1ec0468a8314b6 0x6c37a81771332 0x254026801b0006) (w 0x1bc006400980de 0x241f8809d001b 0x6c02680030002 0xca004c0110007)))))))) (q (q (q (w 0x3d2c00c803700d6 0x5dc02989af011a 0x3a24037807300e2 0x1c8403d84a0801f) (w 0x5dc5418a5b0e1a 0x4601b8da90dca 0xc026800f0001 0x3c0048074801f)) (q (w 0x34cc1ff8480801f 0xe439c8a5b0e1a 0x1bc04a80011b52 0x4e016801f023e) (w 0x8fc713802509e5 0x3d2c0448537009e 0x4c0378073135e 0xc00080c90ea2))) (q (q (w 0x3c00f80230012 0x1f2000c00900ea 0x44f1800b0036 0x3402186de8007) (w 0x443478177000a 0x1603780950002 0x4002806d000d 0x55443540058006)) (q (w 0x37b46438ee31962 0xd44fd40079e06 0x1dec1bb80070013 0x18c34780a5053a) (w 0x4001801b00e6 0x11a000c0a9000a 0xaf4000806f0012 0x2))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h79 h80 h87 h95 h96 h97 h103 h111 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457317 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3929,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1083 18),(R Z2062 u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u79 Z328 79),Z4046,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1323 82),Z2243,Z3223⟩,⟨⟨(R u79 Z557 79),Z4139,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1519,Z2380,Z3591⟩,⟨Z792,(R u98 Z1841 98),Z2680,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3949 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u87 Z1167 87),Z2102,Z2971⟩,⟨⟨Z398,Z4064,Z398,Z398⟩,Z1369,Z2273,(R u63 Z3272 63)⟩,⟨⟨Z625,Z4155,Z625,Z625⟩,Z1551,Z2460,Z3652⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),Z2736,Z3854⟩⟩,⟨⟨⟨Z186,(R Z3993 u103 103),Z186,Z186⟩,(R u96 (R u87 Z1217 87) 96),(R u98 Z2154 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u65 Z446 65),(R Z4107 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1421 96),(R (R Z2328 u111 111) u125 125),Z3397⟩,⟨(R u79 Z657 79),(R u98 Z1737 98),(R u34 (R u18 Z2551 18) 34),Z3719⟩,⟨Z970,Z1962,Z2776,Z3879⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4011,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1267,(R u123 Z2206 123),(R Z3096 u59 59)⟩,⟨⟨(R Z509 u66 66),Z4123,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1472 u61 61),Z2356,Z3493⟩,⟨Z707,(R (R Z1795 u97 97) u103 103),Z2624,Z3763⟩,⟨(R u82 Z1011 82),Z2021,(R Z2880 u55 55),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1095 18),Z2068,(R u123 Z2940 123)⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4051,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,(R u82 Z1331 82),Z2254,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z584,Z4143,Z584,Z584⟩,(R u96 Z1528 96),(R u63 Z2390 63),Z3596⟩,⟨(R u18 (R u1 Z838 1) 18),Z1855,Z2695,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3953,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R Z2114 u97 97),Z2989⟩,⟨⟨(R Z403 u80 80),Z4085,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u123 Z1387 123),(R Z2297 u61 61),Z3323⟩,⟨⟨Z637,Z4159,Z637,Z637⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3671⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1917 34),(R Z2749 u119 119),Z3861⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3997,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1225 96),(R u98 Z2161 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u65 Z452 65),(R Z4111 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1432 96),Z2332,Z3427⟩,⟨Z663,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2577 82) 98),Z3725⟩,⟨(R u18 Z981 18),(R Z1981 u55 55),Z2783,Z3883⟩⟩,⟨⟨⟨Z250,Z4015,Z250,Z250⟩,Z1282,Z2224,Z3113⟩,⟨⟨Z522,Z4127,Z522,Z522⟩,Z1481,Z2361,Z3500⟩,⟨(R Z720 u80 80),(R u34 Z1810 34),Z2652,Z3774⟩,⟨Z1043,Z2030,Z2897,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3937,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1109 82),Z2077,(R u123 Z2952 123)⟩,⟨⟨Z354,Z4056,Z354,Z354⟩,Z1342,Z2261,(R u63 Z3236 63)⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,Z1535,Z2435,Z3632⟩,⟨(R u82 (R u65 Z864 65) 82),Z1875,Z2700,Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3957,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,(R u34 Z2125 34),Z2998⟩,⟨⟨(R u1 Z415 1),Z4095,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1398,Z2309,Z3331⟩,⟨⟨(R u79 Z647 79),Z4163,(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2499,Z3684⟩,⟨(R Z940 u23 23),(R u98 Z1936 98),Z2755,Z3866⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4002,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,Z2177,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,(R u96 Z1439 96),Z2337,Z3437⟩,⟨Z692,Z1754,Z2594,Z3739⟩,⟨(R u82 Z997 82),Z2011,Z2794,Z3895⟩⟩,⟨⟨⟨Z275,(R Z4038 u103 103),Z275,Z275⟩,Z1288,Z2229,Z3195⟩,⟨⟨(R u79 Z539 79),Z4131,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1496 u95 95) u125 125),Z2368,Z3553⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1826 98),Z2656,Z3789⟩,⟨(R u87 Z1052 87),Z2053,(R (R Z2906 u119 119) u128 128),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3942,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1119 82),Z2088,Z2965⟩,⟨⟨Z379,Z4060,Z379,Z379⟩,(R Z1363 u59 59),Z2268,(R u63 Z3266 63)⟩,⟨⟨(R Z614 u80 80),Z4151,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u96 Z1540 96),Z2453,Z3639⟩,⟨(R u82 Z902 82),(R (R Z1900 u97 97) u103 103),(R (R Z2724 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,(R u96 (R u87 Z1213 87) 96),(R u34 Z2134 34),Z3015⟩,⟨⟨(R u1 Z426 1),(R Z4103 u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1410,(R Z2324 u111 111),Z3339⟩,⟨⟨Z652,Z4167,Z652,Z652⟩,(R u34 (R u1 Z1669 1) 34),(R Z2537 u97 97),Z3699⟩,⟨(R u87 Z960 87),(R u98 Z1944 98),Z2767,Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4007,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1248,(R Z2193 u59 59),Z3086⟩,⟨⟨Z488,Z4119,Z488,Z488⟩,Z1455,Z2343,Z3458⟩,⟨Z703,Z1768,(R (R Z2615 u55 55) u59 59),Z3759⟩,⟨(R u82 Z1007 82),Z2016,Z2805,Z3902⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4042,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1299 18),Z2235,(R Z3199 u61 61)⟩,⟨⟨(R u79 Z550 79),Z4135,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1507,Z2374,Z3575⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1837 98),Z2670,Z3803⟩,⟨(R u87 Z1065 87),Z2057,(R Z2911 u128 128),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3930,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),Z2064,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u87 Z329 87),Z4047,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u82 Z1325 82),Z2249,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z562,Z4140,Z562,Z562⟩,Z1520,Z2381,Z3593⟩,⟨Z795,Z1850,Z2690,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3950,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u87 Z1176 87) u95 95),Z2103,Z2972⟩,⟨⟨(R Z400 u80 80),(R Z4079 u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u123 Z1376 123),Z2274,Z3317⟩,⟨⟨Z626,Z4156,Z626,Z626⟩,(R u63 Z1566 63),Z2461,Z3658⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z2745,Z3858⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3994 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u87 Z1218 87),(R u98 Z2157 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u65 Z447 65),(R Z4108 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1425 96),Z2329,Z3399⟩,⟨(R u79 Z658 79),(R u98 Z1739 98),(R u34 (R u18 Z2557 18) 34),Z3721⟩,⟨(R u18 Z971 18),Z1965,Z2778,Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4012,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1268,(R u123 Z2212 123),(R u123 Z3100 123)⟩,⟨⟨(R Z510 u66 66),Z4124,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1473 u61 61),Z2357,Z3495⟩,⟨Z716,Z1799,(R u123 Z2635 123),Z3764⟩,⟨(R u82 Z1012 82),Z2025,(R Z2881 u55 55),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3934,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),Z2070,(R u123 Z2941 123)⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4053 u103 103),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,(R u82 Z1332 82),Z2255,(R Z3228 u125 125)⟩,⟨⟨Z587,Z4144,Z587,Z587⟩,(R u96 Z1529 96),(R u63 Z2394 63),Z3604⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,Z2696,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3954,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2115 u97 97),Z2990⟩,⟨⟨(R Z404 u80 80),Z4088,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1388 u95 95),(R Z2299 u61 61),Z3325⟩,⟨⟨Z638,Z4160,Z638,Z638⟩,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3680⟩,⟨Z917,(R u34 Z1922 34),(R (R Z2750 u119 119) u125 125),Z3862⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3998,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1226 96),Z2170,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z459,(R Z4112 u103 103),Z459,Z459⟩,(R u96 Z1433 96),Z2333,Z3432⟩,⟨Z664,Z1746,(R u98 (R u82 Z2583 82) 98),Z3733⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),Z2787,Z3884⟩⟩,⟨⟨⟨Z255,Z4016,Z255,Z255⟩,Z1285,Z2226,(R Z3123 u128 128)⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,Z1490,Z2363,Z3517⟩,⟨(R Z721 u80 80),(R u34 Z1811 34),Z2653,Z3784⟩,⟨(R Z1044 u23 23),Z2031,Z2898,Z3914⟩⟩⟩,⟨⟨⟨⟨Z88,Z3938,Z88,Z88⟩,(R u82 Z1113 82),Z2080,(R u123 Z2953 123)⟩,⟨⟨Z361,Z4057,Z361,Z361⟩,Z1344,Z2262,(R u63 Z3246 63)⟩,⟨⟨Z601,Z4148,Z601,Z601⟩,Z1536,Z2446,Z3633⟩,⟨(R u82 (R u65 Z866 65) 82),Z1877,Z2710,Z3835⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,(R u96 (R u87 Z1210 87) 96),(R u34 Z2126 34),Z3003⟩,⟨⟨(R u1 Z420 1),Z4097,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1402,Z2311,Z3333⟩,⟨⟨(R u79 Z648 79),Z4164,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u34 (R u1 Z1663 1) 34),Z2511,Z3686⟩,⟨(R u87 Z948 87),(R u98 Z1937 98),Z2756,Z3868⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4004,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1239,Z2179,(R u123 Z3068 123)⟩,⟨⟨(R Z483 u2 2),Z4116,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1444,Z2338,Z3439⟩,⟨Z693,Z1763,Z2597,Z3741⟩,⟨(R u82 Z998 82),Z2013,Z2799,Z3896⟩⟩,⟨⟨⟨Z287,Z4039,Z287,Z287⟩,(R u18 Z1290 18),Z2230,Z3196⟩,⟨⟨(R u79 Z543 79),Z4132,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1497 u95 95) u125 125),Z2369,Z3560⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1827 98),Z2664,Z3791⟩,⟨(R u87 Z1053 87),Z2054,(R (R Z2907 u119 119) u128 128),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3944,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1120 82),Z2089,Z2966⟩,⟨⟨Z383,Z4061,Z383,Z383⟩,(R Z1364 u59 59),Z2270,(R u63 Z3267 63)⟩,⟨⟨(R Z616 u80 80),Z4152,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u96 Z1541 96),Z2456,Z3641⟩,⟨(R u82 Z903 82),(R (R Z1901 u97 97) u103 103),(R (R Z2726 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨Z172,Z3984,Z172,Z172⟩,(R u87 Z1214 87),(R u98 Z2145 98),Z3016⟩,⟨⟨(R u65 Z434 65),(R Z4104 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1414,(R (R Z2325 u111 111) u125 125),Z3341⟩,⟨Z653,(R u34 (R Z1729 u2 2) 34),(R Z2538 u97 97),Z3703⟩,⟨(R u87 Z961 87),(R u98 Z1948 98),Z2768,Z3876⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4008,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1256,(R Z2195 u59 59),(R Z3092 u59 59)⟩,⟨⟨Z491,Z4120,Z491,Z491⟩,(R Z1469 u61 61),Z2345,Z3488⟩,⟨Z704,Z1769,(R (R Z2616 u55 55) u59 59),Z3760⟩,⟨(R u82 Z1008 82),Z2018,Z2859,Z3904⟩⟩,⟨⟨⟨Z300,Z4043,Z300,Z300⟩,(R u18 Z1303 18),Z2239,(R Z3200 u61 61)⟩,⟨⟨(R u79 Z551 79),Z4136,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1508,Z2375,Z3579⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1838 98),Z2671,Z3806⟩,⟨Z1069,(R Z2059 u103 103),Z2912,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3931,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1089 18),Z2065,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u79 Z331 79),Z4048,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1328 82),Z2250,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z565,Z4141,Z565,Z565⟩,(R Z1521 u32 32),(R u63 Z2385 63),Z3594⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z2691,Z3827⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3951,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2109,Z2977⟩,⟨⟨(R Z401 u80 80),Z4081,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u123 Z1377 123),Z2276,Z3318⟩,⟨⟨Z627,Z4157,Z627,Z627⟩,(R u96 Z1643 96),Z2472,Z3661⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),(R (R Z2747 u119 119) u125 125),Z3859⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3995,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u96 Z1222 96),(R u98 Z2158 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u65 Z449 65),(R Z4109 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1426 96),Z2330,Z3412⟩,⟨(R u79 Z659 79),(R u98 Z1740 98),(R u34 (R u18 Z2560 18) 34),Z3722⟩,⟨(R u18 Z972 18),Z1971,Z2781,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4013,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1273,(R Z2218 u111 111),(R u123 Z3101 123)⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,Z1478,Z2358,Z3496⟩,⟨(R Z718 u80 80),(R u34 Z1800 34),(R Z2643 u119 119),Z3765⟩,⟨Z1023,Z2027,(R Z2883 u55 55),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3935,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1107 82),Z2074,Z2946⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4054,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,Z1337,Z2256,(R Z3229 u128 128)⟩,⟨⟨Z588,Z4145,Z588,Z588⟩,(R u96 Z1530 96),(R u63 Z2396 63),Z3613⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,Z2697,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3955,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2117,Z2992⟩,⟨⟨(R Z405 u80 80),Z4091,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1394,(R Z2300 u61 61),Z3327⟩,⟨⟨(R u79 Z645 79),Z4161,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3682⟩,⟨Z926,Z1929,(R (R Z2752 u119 119) u125 125),Z3863⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3999,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u96 Z1228 96),Z2171,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z460,(R Z4113 u103 103),Z460,Z460⟩,(R u96 Z1437 96),Z2335,Z3433⟩,⟨Z669,Z1751,(R u98 (R u82 Z2586 82) 98),Z3735⟩,⟨(R u18 Z985 18),(R Z1983 u55 55),Z2788,Z3885⟩⟩,⟨⟨⟨Z261,Z4034,Z261,Z261⟩,Z1286,Z2227,Z3177⟩,⟨⟨Z532,Z4129,Z532,Z532⟩,(R Z1494 u95 95),Z2365,Z3521⟩,⟨(R Z723 u80 80),(R u34 Z1813 34),Z2654,Z3786⟩,⟨(R Z1046 u23 23),Z2051,Z2901,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3939,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1114 82),Z2083,(R u123 Z2954 123)⟩,⟨⟨Z377,Z4058,Z377,Z377⟩,Z1347,Z2266,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z612 u80 80),Z4149,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u96 Z1538 96),Z2448,Z3635⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,(R (R Z2721 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨Z146,Z3959,Z146,Z146⟩,(R u87 Z1211 87),(R u34 Z2128 34),Z3004⟩,⟨⟨(R u1 Z421 1),Z4099,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1403,Z2320,Z3335⟩,⟨⟨Z650,Z4165,Z650,Z650⟩,(R u34 (R u1 Z1666 1) 34),Z2513,Z3688⟩,⟨(R u87 Z949 87),(R u98 Z1942 98),Z2757,Z3873⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4005,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1242,Z2183,Z3071⟩,⟨⟨(R Z484 u2 2),Z4117,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1447,Z2339,Z3452⟩,⟨Z694,Z1764,Z2598,Z3756⟩,⟨(R u82 Z999 82),Z2014,Z2802,Z3899⟩⟩,⟨⟨⟨Z288,Z4040,Z288,Z288⟩,(R u18 Z1293 18),Z2231,Z3197⟩,⟨⟨(R u79 Z544 79),Z4133,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1499 u95 95) u125 125),Z2370,Z3572⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1829 98),Z2665,Z3799⟩,⟨(R u87 Z1063 87),Z2055,(R (R Z2909 u119 119) u128 128),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u87 Z1158 87),Z2091,Z2968⟩,⟨⟨Z385,Z4062,Z385,Z385⟩,(R Z1366 u59 59),Z2271,(R u63 Z3269 63)⟩,⟨⟨(R Z617 u80 80),Z4153,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u96 Z1542 96),Z2458,Z3642⟩,⟨(R u82 Z906 82),(R Z1903 u97 97),Z2732,Z3847⟩⟩,⟨⟨⟨Z175,Z3985,Z175,Z175⟩,(R u87 Z1215 87),(R u98 Z2148 98),Z3017⟩,⟨⟨(R u65 Z437 65),(R Z4105 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1415 u32 32),(R (R Z2326 u111 111) u125 125),Z3392⟩,⟨Z654,(R u98 Z1735 98),(R Z2539 u97 97),Z3716⟩,⟨(R u87 Z962 87),(R u98 Z1949 98),Z2769,Z3877⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4009,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1260,(R Z2196 u59 59),(R Z3093 u59 59)⟩,⟨⟨Z492,Z4121,Z492,Z492⟩,(R Z1470 u61 61),Z2348,Z3489⟩,⟨Z705,Z1781,(R (R Z2619 u55 55) u59 59),Z3761⟩,⟨(R u82 Z1009 82),Z2019,Z2871,(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z304,Z4044,Z304,Z304⟩,(R u82 Z1316 82),Z2240,(R Z3201 u61 61)⟩,⟨⟨(R u79 Z555 79),Z4137,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1509,Z2376,Z3582⟩,⟨Z788,(R u98 Z1839 98),Z2678,Z3813⟩,⟨Z1074,(R Z2060 u103 103),Z2920,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1094 18),Z2067,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u87 Z332 87),Z4049,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u82 Z1329 82),Z2253,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z572,Z4142,Z572,Z572⟩,(R u96 Z1527 96),(R u63 Z2388 63),Z3595⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,Z2692,Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),(R Z2112 u97 97),Z2978⟩,⟨⟨Z402,Z4083,Z402,Z402⟩,(R u123 Z1382 123),Z2281,Z3319⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z2482 u111 111) u128 128),Z3670⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),(R (R Z2748 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨Z194,Z3996,Z194,Z194⟩,(R u96 Z1223 96),(R u98 Z2160 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u65 Z450 65),(R Z4110 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1427 96),Z2331,Z3417⟩,⟨(R u79 Z660 79),(R u98 Z1742 98),(R u34 (R u18 Z2561 18) 34),Z3724⟩,⟨(R u18 Z974 18),(R Z1979 u55 55),Z2782,Z3882⟩⟩,⟨⟨⟨Z249,Z4014,Z249,Z249⟩,Z1280,Z2223,(R u123 Z3107 123)⟩,⟨⟨Z520,Z4126,Z520,Z520⟩,Z1479,Z2359,Z3498⟩,⟨(R Z719 u80 80),(R u34 Z1802 34),Z2647,Z3773⟩,⟨Z1032,Z2028,(R Z2884 u55 55),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1108 82),Z2076,Z2947⟩,⟨⟨Z353,Z4055,Z353,Z353⟩,Z1341,Z2258,(R u63 Z3235 63)⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,Z1534,(R u63 Z2399 63),Z3620⟩,⟨(R u82 (R u65 Z862 65) 82),Z1868,Z2699,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3956,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1198,(R u34 Z2119 34),Z2997⟩,⟨⟨Z406,Z4093,Z406,Z406⟩,Z1397,(R Z2302 u61 61),Z3328⟩,⟨⟨(R u79 Z646 79),Z4162,(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2488,Z3683⟩,⟨Z937,(R u98 Z1932 98),Z2753,Z3864⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4000,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,Z2174,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z471,Z4114,Z471,Z471⟩,(R u96 Z1438 96),Z2336,Z3436⟩,⟨Z674,Z1752,(R u98 (R u82 Z2587 82) 98),Z3737⟩,⟨(R u18 Z986 18),(R Z1984 u55 55),Z2793,Z3886⟩⟩,⟨⟨⟨Z262,Z4036,Z262,Z262⟩,Z1287,Z2228,Z3194⟩,⟨⟨(R Z533 u15 15),Z4130,(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R Z1495 u95 95) u125 125),Z2367,Z3524⟩,⟨(R u79 Z761 79),Z1824,Z2655,Z3787⟩,⟨(R u87 Z1051 87),Z2052,Z2904,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3941,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),Z2086,(R Z2963 u125 125)⟩,⟨⟨Z378,Z4059,Z378,Z378⟩,Z1358,Z2267,(R u63 Z3265 63)⟩,⟨⟨(R Z613 u80 80),Z4150,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u96 Z1539 96),Z2450,Z3637⟩,⟨(R u82 Z901 82),Z1898,(R (R Z2722 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,(R u87 Z1212 87),(R u34 Z2131 34),Z3013⟩,⟨⟨(R u1 Z423 1),Z4101,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1404,(R (R Z2323 u111 111) u125 125),Z3337⟩,⟨⟨Z651,Z4166,Z651,Z651⟩,(R u34 (R u1 Z1668 1) 34),Z2525,Z3697⟩,⟨(R u87 Z950 87),(R u98 Z1943 98),Z2762,Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4006,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1247,(R Z2191 u59 59),Z3085⟩,⟨⟨Z486,Z4118,Z486,Z486⟩,Z1453,Z2341,Z3456⟩,⟨Z695,Z1765,Z2604,Z3758⟩,⟨(R u82 Z1000 82),Z2015,Z2804,Z3901⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4041,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1297 18),Z2233,(R Z3198 u61 61)⟩,⟨⟨(R u79 Z545 79),Z4134,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1500,Z2371,Z3574⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1836 98),Z2666,Z3801⟩,⟨(R u87 Z1064 87),Z2056,(R (R Z2910 u119 119) u128 128),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3947,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u87 Z1161 87),Z2096,Z2969⟩,⟨⟨Z386,Z4063,Z386,Z386⟩,(R Z1367 u59 59),Z2272,(R u63 Z3270 63)⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,Z1545,Z2459,Z3644⟩,⟨(R u82 Z907 82),Z1905,Z2733,Z3848⟩⟩,⟨⟨⟨Z176,Z3986,Z176,Z176⟩,(R u96 (R u87 Z1216 87) 96),(R u98 Z2151 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u65 Z443 65),(R Z4106 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1416 u32 32),(R Z2327 u125 125),Z3395⟩,⟨(R u79 Z656 79),(R u98 Z1736 98),Z2541,Z3718⟩,⟨Z967,Z1959,Z2773,Z3878⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4010,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1262,(R u123 Z2199 123),(R Z3094 u59 59)⟩,⟨⟨Z497,Z4122,Z497,Z497⟩,(R Z1471 u61 61),Z2349,Z3491⟩,⟨Z706,(R (R Z1794 u97 97) u103 103),(R (R Z2620 u55 55) u59 59),Z3762⟩,⟨(R u82 Z1010 82),Z2020,Z2872,Z3907⟩⟩,⟨⟨⟨Z307,Z4045,Z307,Z307⟩,(R u82 Z1319 82),Z2242,Z3222⟩,⟨⟨(R u79 Z556 79),Z4138,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1510,Z2377,Z3589⟩,⟨Z790,(R u98 Z1840 98),Z2679,Z3816⟩,⟨Z1076,(R Z2061 u103 103),Z2922,(R Z3928 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
