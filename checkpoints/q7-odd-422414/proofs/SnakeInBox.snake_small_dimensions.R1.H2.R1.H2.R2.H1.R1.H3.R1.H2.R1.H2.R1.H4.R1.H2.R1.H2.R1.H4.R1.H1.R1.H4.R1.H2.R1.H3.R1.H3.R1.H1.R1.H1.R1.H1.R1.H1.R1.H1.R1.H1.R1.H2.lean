import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2559980 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3288719401) (lf 48384350765126) (lf 3326211)) (node (lf 7674638256168252850312) (lf 30239925518358) (lf 121510733389981) (lf 3187075)) (node (lf 120407060603027) (lf 139100906021037) (lf 130307900334251) (lf 126458199326806)) (node (lf 7046766631) (lf 7315496973) (lf 133605831098546) (lf 7046766631))) (node (node (lf 11208351879) (lf 1466419) (lf 8120901719) (lf 3162411)) (node (lf 14161240211) (lf 66524279136281) (lf 194621209395299) (lf 126454038577176)) (node (lf 103914386186389) (lf 1745101) (lf 13429788193594314162220) (lf 138553901154406)) (node (lf 58827831877675) (lf 132505178579089) (lf 139104933028053) (lf 58827831877675))) (node (node (lf 1812062219) (lf 133603213615283) (lf 1117012018828214424) (lf 3211591)) (node (lf 47832446984199) (lf 33539064487979) (lf 15504007335) (lf 138548935098396)) (node (lf 88521223381137) (lf 7047028807) (lf 1892527) (lf 88521223381137)) (node (lf 1417261) (lf 133605092925651) (lf 136905641238745) (lf 1417261))) (node (node (lf 112711552835723) (lf 12416622771) (lf 120410617757850) (lf 3162467)) (node (lf 101715094446217) (lf 102816283967642) (lf 136905372803241) (lf 119859250413626)) (node (lf 56628540137479) (lf 58829979623499) (lf 1085497268139327664) (lf 56628540137479)) (node (lf 15906218125) (lf 7852499029) (lf 139104664527037) (lf 15906218125)))) (node (node (node (lf 9799024774) (lf 3288702993) (lf 119311441748119) (lf 3244303)) (node (lf 3422740499) (lf 828762948696850582) (lf 1135028616763703500) (lf 126453501706256)) (node (lf 120409073868947) (lf 851282596235411612) (lf 1062978719843958954) (lf 136353804124246)) (node (lf 11879653543) (lf 14832771277) (lf 66528306159669) (lf 11879653543))) (node (node (lf 13356032135) (lf 63225475784723) (lf 5973385241) (lf 3162419)) (node (lf 954862087250813074) (lf 8120639529) (lf 16242262243) (lf 136349643374616)) (node (lf 121508719730837) (lf 56629748359175) (lf 130307900154029) (lf 138554169589866)) (node (lf 58827831861259) (lf 50033618231379) (lf 1117027414004367540) (lf 58827831861259))) (node (node (lf 5033385995) (lf 133603213598867) (lf 50033349713947) (lf 3244363)) (node (lf 100615582834823) (lf 32989308665898) (lf 62129454243913) (lf 136351119769646)) (node (lf 160532187676712) (lf 3837319128084159971336) (lf 62129722499121) (lf 160532187676712)) (node (lf 3288702989) (lf 120410953375891) (lf 136905574121688) (lf 3288702989))) (node (node (lf 1140973579) (lf 12685090997) (lf 8389369947) (lf 3309929)) (node (lf 1269787) (lf 4094124061) (lf 1117020816129196200) (lf 133053390143546)) (node (lf 100617059377319) (lf 129207314784459) (lf 63779392733266) (lf 100617059377319)) (node (lf 26941189349391) (lf 16443416787) (lf 139104597409980) (lf 26941189349391)))) (node (node (node (lf 4764852231) (lf 7583703057) (lf 118761685926038) (lf 3178789)) (node (lf 5570453523) (lf 101167352037526) (lf 1135028616360984732) (lf 136349106503696)) (node (lf 981886983818403986) (lf 491576) (lf 62129722712109) (lf 131956025983066)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 13724918087124272185396) (lf 12416589993))) (node (node (lf 92919001325703) (lf 63225878437907) (lf 136903762043093) (lf 3277117)) (node (lf 3691192343) (lf 101717107875993) (lf 57181517660230) (lf 1277980)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 139104127393965) (lf 136355683172466)) (node (lf 102816082665643) (lf 63228026216531) (lf 66528306077785) (lf 102816082665643))) (node (node (lf 10403045515) (lf 1482805) (lf 50033282596890) (lf 3260753)) (node (lf 118209782145159) (lf 103916399648939) (lf 66528037642281) (lf 119858981978166)) (node (lf 12081004712) (lf 13490512009) (lf 62129655382064) (lf 12081004712)) (node (lf 11879686315) (lf 1089988771796639890) (lf 136904768684216) (lf 11879686315))) (node (node (lf 9961448974183116652550) (lf 16443154581) (lf 6241820701) (lf 3309933)) (node (lf 50031738724379) (lf 8389107765) (lf 58830516477995) (lf 1785946)) (node (lf 100617059360903) (lf 128656552321162) (lf 134706483716307) (lf 100617059360903)) (node (lf 26391433527310) (lf 14564368533) (lf 1139544861982818492) (lf 26391433527310)))) (node (node (node (lf 9597689991) (lf 132503030833297) (lf 1777753) (lf 3309861)) (node (lf 10403111059) (lf 66524279136309) (lf 720976) (lf 102264782405656)) (node (lf 414364153013288980) (lf 696397) (lf 68727060930605) (lf 128658296356966)) (node (lf 15637749897) (lf 7583965257) (lf 136905641320661) (lf 15637749897))) (node (node (lf 110512261243017) (lf 102816619602099) (lf 136903762043033) (lf 3227973)) (node (lf 47832446984211) (lf 136901614182553) (lf 128108608643271) (lf 128653330300956)) (node (lf 213014) (lf 126457260597382) (lf 1974503) (lf 213014)) (node (lf 129205167055019) (lf 12470404365078758055954) (lf 66528238960728) (lf 129205167055019))) (node (node (lf 13624369291) (lf 4094107701) (lf 120410684874907) (lf 3342675)) (node (lf 101715094462613) (lf 103366643826858) (lf 136905372803303) (lf 136351656640566)) (node (lf 56628540153895) (lf 14564270217) (lf 16175177905) (lf 56628540153895)) (node (lf 11879686285) (lf 6241820755) (lf 68727262249020) (lf 11879686285))) (node (node (lf 6493974569610265067656) (lf 31339772698647) (lf 105181121517887267174711324) (lf 3277173)) (node (lf 6107127819) (lf 95509714816837451367415836) (lf 58830449360938) (lf 1982578)) (node (lf 1035923583082487942) (lf 6241787981) (lf 134156727894226) (lf 1035923583082487942)) (node (lf 792729753094504590) (lf 9003002018649834406036) (lf 3227907) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 62125695688745) (lf 48384350765078) (lf 3350935)) (node (lf 7674638256168252833928) (lf 101717107957911) (lf 139103053766813) (lf 3219847)) (node (lf 102814874558603) (lf 139100906021021) (lf 130307900137643) (lf 128657222615126)) (node (lf 3825606697) (lf 14027432139) (lf 2007157) (lf 3825606697))) (node (node (lf 13355835527) (lf 32439284441139) (lf 5973401625) (lf 3244331)) (node (lf 14161436819) (lf 3825639449) (lf 133606435250403) (lf 128653061865496)) (node (lf 121508719730843) (lf 14228750536) (lf 139104396091627) (lf 131957099724906)) (node (lf 32438747488267) (lf 132505178546321) (lf 139104933028021) (lf 32438747488267))) (node (node (lf 2885804043) (lf 102816619585683) (lf 1794139) (lf 3293511)) (node (lf 84023517546404981246148614) (lf 33539064487963) (lf 1044962122311188646) (lf 1425454)) (node (lf 10805805208) (lf 5973352521) (lf 131957100691630) (lf 10805805208)) (node (lf 3288703019) (lf 118211795902611) (lf 136905641238713) (lf 3288703019))) (node (node (lf 95118293082253) (lf 12685058227) (lf 1810525) (lf 3342691)) (node (lf 7969822186296669536392) (lf 1548349) (lf 132506789159081) (lf 126456320278586)) (node (lf 10846928735012546469894) (lf 58829979607051) (lf 1990771) (lf 10846928735012546469894)) (node (lf 8707709976289488486540) (lf 7852433429) (lf 139104664395965) (lf 8707709976289488486540)))) (node (node (node (lf 1105927) (lf 7583703085) (lf 119311441649815) (lf 3162391)) (node (lf 5570224147) (lf 101167352135846) (lf 995415378645057692) (lf 128652524994576)) (node (lf 120409073868939) (lf 1135011022027194524) (lf 1941613) (lf 138552827412566)) (node (lf 12416524455) (lf 15906513101) (lf 68727329415253) (lf 12416524455))) (node (node (lf 7305658333200028598407) (lf 32439284424723) (lf 8120901705) (lf 3277107)) (node (lf 954862087519248530) (lf 8120639513) (lf 1892455) (lf 138548666662936)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 139104396091597) (lf 133057014022256)) (node (lf 10994520702001000833034) (lf 63227757764691) (lf 1135041812513849524) (lf 10994520702001000833034))) (node (node (lf 10403029131) (lf 837769598330101906) (lf 50583642456138) (lf 3293515)) (node (lf 118207768879239) (lf 32989308665882) (lf 62129454243881) (lf 102266795671606)) (node (lf 1417385) (lf 14027399367) (lf 62129454063665) (lf 1417385)) (node (lf 7315267629) (lf 133605092909203) (lf 136905574121656) (lf 7315267629))) (node (node (lf 3154255887) (lf 16443187381) (lf 6241869853) (lf 3342697)) (node (lf 1946378259) (lf 8389107771) (lf 1925227) (lf 136351925076026)) (node (lf 96218610196615) (lf 120410282221707) (lf 63779392733234) (lf 96218610196615)) (node (lf 26941189316623) (lf 14295916693) (lf 139104597278908) (lf 26941189316623)))) (node (node (node (lf 2617434119) (lf 97318524526737) (lf 972895731106496662) (lf 3195173)) (node (lf 10403094675) (lf 100617260679318) (lf 6241853521) (lf 138548129792016)) (node (lf 981886983818403978) (lf 491568) (lf 68726792478797) (lf 133055537627226)) (node (lf 15637815465) (lf 1712209) (lf 13724936101522781667380) (lf 15637815465))) (node (node (lf 110511187370119) (lf 11289668611578937106450) (lf 119311441764505) (lf 3350935)) (node (lf 5838675991) (lf 136901614297257) (lf 57181517660198) (lf 117658213859356)) (node (lf 8117414155484147122316) (lf 118210990497927) (lf 1080994218401956012) (lf 138554706460786)) (node (lf 102815948431499) (lf 50033618214931) (lf 66528306077753) (lf 102815948431499))) (node (node (lf 11476787339) (lf 3825639475) (lf 121510733439179) (lf 3342673)) (node (lf 819738705199775878) (lf 103916399648923) (lf 13282160193960348811304) (lf 126456051843126)) (node (lf 1368103) (lf 14564335817) (lf 62129386946608) (lf 1368103)) (node (lf 12684992683) (lf 1089990970819895442) (lf 2072701) (lf 12684992683))) (node (node (lf 96216999387275) (lf 1499191) (lf 8389369933) (lf 3342701)) (node (lf 3959644179) (lf 4094009373) (lf 59380809351242) (lf 1884262)) (node (lf 127005875364007) (lf 1679437) (lf 134706483716275) (lf 127005875364007)) (node (lf 26391433494542) (lf 16443482325) (lf 3162371) (lf 26391433494542)))) (node (node (node (lf 10134560903) (lf 132503030800529) (lf 5973401685) (lf 3326245)) (node (lf 12013723795) (lf 3825655849) (lf 63229100089443) (lf 1245208)) (node (lf 414364153013288972) (lf 178126521466952) (lf 62129722466349) (lf 131956831289446)) (node (lf 8560118009301034123400) (lf 5436416017) (lf 136905641320629) (lf 8560118009301034123400))) (node (node (lf 900803498022609030) (lf 100617462112403) (lf 136903762026649) (lf 3293509)) (node (lf 3691175943) (lf 833265998702641304) (lf 15638257831) (lf 131951865233436)) (node (lf 213006) (lf 1646665) (lf 1974447) (lf 213006)) (node (lf 129205167022219) (lf 12470512451469814947858) (lf 66528238960696) (lf 129205167022219))) (node (node (lf 13624500363) (lf 3825639445) (lf 120960977617098) (lf 3244381)) (node (lf 101715631349911) (lf 103366643826842) (lf 136904835915977) (lf 138550679928886)) (node (lf 30239724199943) (lf 15638012041) (lf 16175145169) (lf 30239724199943)) (node (lf 15906250925) (lf 7852433491) (lf 68727262117948) (lf 15906250925))) (node (node (lf 7674566190327676371080) (lf 30790016974886) (lf 139103053766869) (lf 3309941)) (node (lf 6107389979) (lf 103916399665309) (lf 15906726091) (lf 2031736)) (node (lf 1384489) (lf 7315529805) (lf 134156727894194) (lf 1384489)) (node (lf 1450033) (lf 1761367) (lf 3260675) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 3288719377) (lf 48384350666774) (lf 3178761)) (node (lf 1204243) (lf 101717107859607) (lf 139103053717661) (lf 102264245534736)) (node (lf 120407060603019) (lf 139100905971869) (lf 15772442795) (lf 131955757547606)) (node (lf 7046832169) (lf 14832738507) (lf 68727597867123) (lf 7046832169))) (node (node (lf 11208417415) (lf 63225610018867) (lf 66526426882121) (lf 3309867)) (node (lf 86321931657363) (lf 8120639541) (lf 15705358563) (lf 131951596797976)) (node (lf 121506840682645) (lf 1630279) (lf 139104127639757) (lf 133056611369066)) (node (lf 58827831894059) (lf 131955422757064) (lf 139104664330421) (lf 58827831894059))) (node (node (lf 5033287691) (lf 133603213631667) (lf 51133398278171) (lf 3342663)) (node (lf 100615582834835) (lf 33539064422427) (lf 1908841) (lf 119858445107246)) (node (lf 10805805200) (lf 7047094345) (lf 1974385) (lf 10805805200)) (node (lf 4094009387) (lf 133605361361107) (lf 136905641107641) (lf 4094009387))) (node (node (lf 112710479126669) (lf 12148170901) (lf 6241869909) (lf 3178857)) (node (lf 7969822190145161576584) (lf 4094124085) (lf 136904835670185) (lf 128655343566906)) (node (lf 10847144907794660253702) (lf 1486237360156401674) (lf 64329148424243) (lf 10847144907794660253702)) (node (lf 1433647) (lf 14564368595) (lf 139104127525053) (lf 1433647)))) (node (node (node (lf 1543626759) (lf 3288670225) (lf 118211661586583) (lf 3244315)) (node (lf 3422773267) (lf 101167352135830) (lf 1135028616763703452) (lf 131951059927056)) (node (lf 837755303000948874) (lf 4094107697) (lf 68727060930667) (lf 126458467762266)) (node (lf 11342766217) (lf 15906611405) (lf 68727329415221) (lf 11342766217))) (node (node (lf 9740061028098951421958) (lf 63225878470707) (lf 5973286937) (lf 3309875)) (node (lf 1237015) (lf 101717107974297) (lf 57731273482279) (lf 100066027552796)) (node (lf 8117288054694580748428) (lf 1468220762355195910) (lf 139104396091565) (lf 136355548954736)) (node (lf 10994736874783114616842) (lf 63228026200147) (lf 1135043461982617780) (lf 10994736874783114616842))) (node (node (lf 11476770955) (lf 1089971177462849682) (lf 50583642456090) (lf 3178833)) (node (lf 118209782161559) (lf 32989308600346) (lf 66527500755017) (lf 1490998)) (node (lf 1482921) (lf 14564270279) (lf 62129655578704) (lf 1482921)) (node (lf 7315365933) (lf 133605361344659) (lf 136905573990584) (lf 7315365933))) (node (node (lf 3154239499) (lf 12685058197) (lf 68725718605853) (lf 3178861)) (node (lf 3959660571) (lf 68723570860077) (lf 59930565173323) (lf 138550948364346)) (node (lf 100616656707719) (lf 129207314768011) (lf 63779392602162) (lf 100616656707719)) (node (lf 25841409253391) (lf 14832836821) (lf 139104060407996) (lf 25841409253391)))) (node (node (node (lf 4764917767) (lf 97318524493969) (lf 118761685827734) (lf 3227941)) (node (lf 12013707411) (lf 1515577) (lf 753752) (lf 85772107743256)) (node (lf 981886983751221386) (lf 458800) (lf 68726792478765) (lf 136354072559706)) (node (lf 12416524425) (lf 7583965261) (lf 13724936103172250435636) (lf 12416524425))) (node (node (lf 92919001391241) (lf 11289920813158069854226) (lf 136903762043081) (lf 3178821)) (node (lf 3691175955) (lf 136901614297241) (lf 57181517430822) (lf 119857237147676)) (node (lf 8117414157133615890572) (lf 127008023044231) (lf 1135039063399170220) (lf 138555109113976)) (node (lf 129205167038635) (lf 63227757748243) (lf 66528305946681) (lf 129205167038635))) (node (node (lf 13624270987) (lf 4094074931) (lf 121510733439131) (lf 3162451)) (node (lf 963853893275631750) (lf 103916399583387) (lf 13282196222757367775272) (lf 128655075131446)) (node (lf 30239724216359) (lf 15638077641) (lf 16175177961) (lf 30239724216359)) (node (lf 15906218155) (lf 1089990970954113170) (lf 68727329366077) (lf 15906218155))) (node (node (lf 96216999387271) (lf 31339772796967) (lf 6241755165) (lf 3285391)) (node (lf 6107127827) (lf 8389107757) (lf 59380809351210) (lf 1917034)) (node (lf 127005875298439) (lf 5436448843) (lf 134706483585203) (lf 127005875298439)) (node (lf 25841342136334) (lf 14832803989) (lf 3187075) (lf 25841342136334)))) (node (node (node (lf 13355786375) (lf 797232803100295312) (lf 66526426882133) (lf 3162407)) (node (lf 14161207443) (lf 3825655833) (lf 194620672491619) (lf 117657945423896)) (node (lf 103914654638235) (lf 1679561) (lf 13429734148749316948012) (lf 133056342933606)) (node (lf 1400875) (lf 7583965201) (lf 139104664576213) (lf 1400875))) (node (node (lf 900812294652502150) (lf 133602945179827) (lf 136903761928345) (lf 3342661)) (node (lf 5838659591) (lf 1116994424494424216) (lf 128108608413863) (lf 133051376877596)) (node (lf 180238) (lf 5436416071) (lf 1925351) (lf 180238)) (node (lf 837765199746654346) (lf 12470512453668838203410) (lf 66528238829624) (lf 837765199746654346))) (node (node (lf 86321394720907) (lf 7852204085) (lf 120960977617050) (lf 3342685)) (node (lf 119307280507017) (lf 103366643761306) (lf 136904835915945) (lf 1523770)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 16175145137) (lf 56628540203047)) (node (lf 12684992653) (lf 7852466261) (lf 68726725247036) (lf 12684992653))) (node (node (lf 7674638247921714299016) (lf 30790016974870) (lf 121510733455517) (lf 3342709)) (node (lf 85232590957988797898440714) (lf 139100906021045) (lf 15906726059) (lf 2064508)) (node (lf 3288670247) (lf 5436448781) (lf 134156727763122) (lf 3288670247)) (node (lf 3288719405) (lf 48934106587159) (lf 3285391) (lf 3288719405))))) (node (node (node (node (lf 1204363) (lf 7583703087) (lf 47834259308566) (lf 3162383)) (node (lf 1812127763) (lf 100617327796375) (lf 139103053652125) (lf 1179664)) (node (lf 120409073885339) (lf 139100905906333) (lf 15772246187) (lf 133055269191766)) (node (lf 7046897705) (lf 15906480331) (lf 66528306159701) (lf 7046897705))) (node (node (lf 13355901063) (lf 63225878454323) (lf 8120901717) (lf 3326251)) (node (lf 117108525703317) (lf 3825541145) (lf 16242229475) (lf 133051108442136)) (node (lf 121508719763613) (lf 56630687899719) (lf 139104127639725) (lf 136355146301546)) (node (lf 58827026554891) (lf 1728595) (lf 1135043461982863540) (lf 58827026554891))) (node (node (lf 2885902347) (lf 133602945163411) (lf 51133398212635) (lf 3195211)) (node (lf 118207768879251) (lf 32439015923739) (lf 66528037642343) (lf 131953073193006)) (node (lf 368681) (lf 7047159881) (lf 62129722695729) (lf 368681)) (node (lf 4094042157) (lf 133605361377491) (lf 136904835801273) (lf 4094042157))) (node (node (lf 1171471) (lf 16443154611) (lf 6241869901) (lf 3211625)) (node (lf 7969822190145161560200) (lf 4094124077) (lf 1080992019110232232) (lf 131953878499386)) (node (lf 10847144912192706764806) (lf 1486246156249423882) (lf 63228563054643) (lf 10847144912192706764806)) (node (lf 26941189349415) (lf 14832804051) (lf 139104597410012) (lf 26941189349415)))) (node (node (node (lf 2617368583) (lf 7583703081) (lf 118761685926086) (lf 3326235)) (node (lf 5570256915) (lf 828762948696850582) (lf 1135028616763637916) (lf 133050571571216)) (node (lf 981870491076804746) (lf 4026990640) (lf 62129722712141) (lf 128657491050586)) (node (lf 15637749927) (lf 14832738445) (lf 68727597867061) (lf 15637749927))) (node (node (lf 84122371432583) (lf 63225610002451) (lf 8120901657) (lf 3326259)) (node (lf 1677910035) (lf 136901614297269) (lf 56631493189671) (lf 102265050841116)) (node (lf 8117414157133615939732) (lf 1468229558448218118) (lf 132507057627309) (lf 138554572243056)) (node (lf 10994736881380184383498) (lf 63227623530515) (lf 2039929) (lf 10994736881380184383498))) (node (node (lf 13624254603) (lf 1089973376486105234) (lf 50583642390554) (lf 3211601)) (node (lf 118209782145171) (lf 32438948806682) (lf 66527500754985) (lf 117659958689846)) (node (lf 1482925) (lf 15638012103) (lf 62129655578672) (lf 1482925)) (node (lf 7315234829) (lf 981902380739747986) (lf 1121530463204868280) (lf 7315234829))) (node (node (lf 3154239495) (lf 16443220149) (lf 8389369941) (lf 3244397)) (node (lf 6107144219) (lf 4094074909) (lf 59930564976683) (lf 1753174)) (node (lf 127005875314855) (lf 119860459298954) (lf 63228495937586) (lf 127005875314855)) (node (lf 26391433527334) (lf 16443449557) (lf 1139544861982818492) (lf 26391433527334)))) (node (node (node (lf 4765048839) (lf 132503030849705) (lf 118211594469526) (lf 3260709)) (node (lf 14161191059) (lf 3825655861) (lf 753744) (lf 100065759117336)) (node (lf 1286173) (lf 696393) (lf 68727060930637) (lf 138553095848026)) (node (lf 15637881001) (lf 5436448785) (lf 139104933028083) (lf 15637881001))) (node (node (lf 110512261177481) (lf 11289920815357093109778) (lf 119311441666201) (lf 3195205)) (node (lf 5838659603) (lf 136901614280857) (lf 56631426072614) (lf 126454307012636)) (node (lf 1812127759) (lf 117661167575174) (lf 1974507) (lf 1812127759)) (node (lf 102816082649227) (lf 63228026183699) (lf 66527500640313) (lf 102816082649227))) (node (node (lf 11476885643) (lf 7852171315) (lf 121510733373595) (lf 3293523)) (node (lf 1253401) (lf 102816351084699) (lf 13282196226605859799080) (lf 131953610063926)) (node (lf 56628003282983) (lf 15638143177) (lf 16175177937) (lf 56628003282983)) (node (lf 12685025453) (lf 5973385299) (lf 68727262249052) (lf 12685025453))) (node (node (lf 44533509398543) (lf 31339772796951) (lf 8389369885) (lf 3178869)) (node (lf 3959644171) (lf 8389107741) (lf 59380809154602) (lf 1966192)) (node (lf 819750800968704134) (lf 7315497035) (lf 133605898215603) (lf 819750800968704134)) (node (lf 11745452199) (lf 16443416725) (lf 3195139) (lf 11745452199)))) (node (node (node (lf 10134610055) (lf 1080961229026328744) (lf 5973401673) (lf 3211559)) (node (lf 12013756563) (lf 8120639543) (lf 194621209362531) (lf 119856968712216)) (node (lf 121506840682651) (lf 1745097) (lf 13429788191944845393964) (lf 136354877866086)) (node (lf 58827026571307) (lf 12396716465226405969936) (lf 139104664576181) (lf 58827026571307))) (node (node (lf 1138699) (lf 102816485367955) (lf 977398781112287384) (lf 3162439)) (node (lf 5838921751) (lf 1531963) (lf 15504007367) (lf 136349911810076)) (node (lf 1745010702) (lf 5973286983) (lf 1925295) (lf 1745010702)) (node (lf 1053937981860438154) (lf 120410953392339) (lf 66527433523256) (lf 1053937981860438154))) (node (node (lf 95118293049483) (lf 7852236853) (lf 120960977551514) (lf 3318163)) (node (lf 119307817394325) (lf 846779546229620890) (lf 136905372803273) (lf 117660227125306)) (node (lf 56628003266567) (lf 1663051) (lf 132507057856721) (lf 56628003266567)) (node (lf 15906349229) (lf 5973385237) (lf 139104664527069) (lf 15906349229))) (node (node (lf 7674638256168252850316) (lf 30790016876566) (lf 139103053766861) (lf 3252619)) (node (lf 102814874558611) (lf 103916399599773) (lf 130307900334283) (lf 119861129461846)) (node (lf 3825541159) (lf 7315628109) (lf 1099011914909499570) (lf 3825541159)) (node (lf 62125695688749) (lf 47834326425623) (lf 3293443) (lf 62125695688749))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8a39bc3c7081d 0xc94258473986a6 0x1cf621786a08e77 0x10bc352473f898e) (w 0x3ec09c47418e5a 0x1d1638a86eb0e87 0x1c7a3a3c09905b5 0x10dc191473d8e7a)) (q (w 0x1d2626385b8886f 0x52431d865f0c31 0xa323a6c31b0e97 0xa54146474f8316) (w 0x1d4e1e3845a8ea3 0x18543aac67f0cdd 0x18e23abc1490a3e 0x147e18d851f0eaa))) (q (q (w 0xb623aac15d03dd 0x81c18a4759848a 0x1d7617486ba8eb7 0x10523afc0ad0519) (w 0x3ec09d47618196 0x1d960d281f08ec7 0xc5424c85b70aa5 0x1da612480088ecf)) (q (w 0x1844314c6810c51 0x9ea11ac149046a 0xbac187476b853e 0x1dbe13585ac8edb) (w 0x17a23b8c2610495 0xc423b9c1d303aa 0x10e42e8477585d6 0x1de62cb857c8eef)))) (q (q (q (w 0x223bdc30305b5 0x1b843bec101020a 0x3fc08180088eff 0x10da3bfc77f0f03) (w 0x1c08844378866 0x88416541118226 0x1e0e23f83228227 0x1b3e36784210db1)) (q (w 0xa323c2c4390b99 0x17f43154787856a 0xc6a2fec617046e 0x180c30d47898c6a) (w 0x96c3a546038292 0x165c2e6425b8636 0xb6c02b82d88c37 0x1e2e0db80088e97))) (q (q (w 0x15ea3c6c3c90821 0x165c2e4478f8b2e 0xfd409480aa8f23 0xec4386412984da) (w 0xba4360426d8e3a 0xbdc18943f585d6 0x1e5626384b48f27 0x10423cbc2650155)) (q (w 0x1ada1e1c4330786 0xa323ccc6e301da 0xb323cdc0c50486 0x81418a479d834a) (w 0x13402980788f3f 0x11841c283708f43 0x64410e47a388ba 0x98413482da843b))))) (q (q (q (q (w 0x1e9e34085f28f4b 0x1ea60a480010c22 0x7d23d5c19f034e 0xa7c39347ad834a) (w 0x17d42f980008f5f 0x17d62c2856c8be7 0x1ec614e829f0d51 0x1b2637581a50d91)) (q (w 0x12da3d9c5850bb5 0xa7c18a47b582ba 0x1ee626385be8f6f 0x17aa3ddc5830bcd) (w 0x1efe2c187bd85c6 0x1e0a291c5230bcd 0x1f0622d878388f6 0x1f0e08483c908c1))) (q (q (w 0x1eea3e2c3ef0b51 0xb723ddc5690a16 0x9bc2d447c788aa 0xb2a3e4c5ed0bce) (w 0xfa41e847cb845a 0x1f3e24d84f88f9b 0x9ea3e8c50b0bd9 0xfcc2f647d382ba)) (q (w 0x195634086548fab 0x161437e47d78c6a 0x1b1c102868c8fb3 0x1772346c1e5040e) (w 0xd3419c46c78a1a 0x11823edc4170822 0x14342a847dd878e 0x1d3e3a781788fbf)))) (q (q (q (w 0x1f860128029082d 0x10523f1c3ed0645 0xd3420847e58052 0x1fa61c2845c8fcf) (w 0x1fae1f783590645 0xaf23f6c2210525 0x14f425342bd8296 0x1eec27947ef8a12)) (q (w 0x1fce13082ba8fe3 0x17242e6819709cd 0x1fde0c581788feb 0x18d23fcc74f0525) (w 0x18d618d80010f4e 0x15043d3c53f0949 0x88c11587a88ff7 0x1ffe13785ac8ffb))) (q (q (w 0x91414948018bc6 0x201612282e09007 0x1b0a403c1fb0ac1 0x1722404c687040a) (w 0xdc191480b89ca 0xcde1a68336806f 0x12362468321091d 0x1042247c39d0931)) (q (w 0xda422f480d878e 0x10dc3b0480f88fe 0x204e1f985789023 0x205627284350b91) (w 0x65e2e481970b99 0x5223f3c7e7082d 0xe3c03e45fd8bfa 0x34400448178712)))))) (q (q (q (q (q (w 0x73c3a64819819e 0xa9415483e30702 0x46408d85db0bba 0x1fa423041cf8622) (w 0xf8e12285808703 0x112a3f4c5850b79 0x3bc0e7481b88d2 0x1641b841cf85ee)) (q (w 0x54240ec45d08b6 0x15d42d4481f83be 0xb1c2b7482184ce 0x1434279482389f2) (w 0xecc1d48634904b 0x99c13782d88753 0x209e07681388767 0x20c03f80190079))) (q (q (w 0x20a6122857a8033 0x20ae26483990a99 0x1252416c1bb1009 0x6240bc482f88c6) (w 0x20ce033813c9063 0x1fe241ac4770929 0xac414848378132 0x11a424a483982da)) (q (w 0x18f631e831a9077 0x103a41ec1bb0ed1 0x9c208483f8672 0xad42e64841881e) (w 0x20fe420883e9087 0xa34422c02502f1 0x53442248478516 0x4e2422c28b051a)))) (q (q (q (w 0x131c2584849817e 0x213604e828c9097 0x213e2cd823d0af5 0xb6a31cc6390635) (w 0xb44125485184de 0x21562cb85e690a7 0xb3a42bc5c50519 0xc94209485981f6)) (q (w 0x2176017807a90b7 0x15f20c7c18f09cd 0xc6a42fc59b047a 0xda422d463b8c76) (w 0x160413385ac90c3 0x72c28f48638af2 0x12dc0c084d68a3f 0x1f5c18d41818962))) (q (q (w 0x219608584608faf 0x125a053c0a707f1 0xa7418a43f988d2 0x25604a879690cf) (w 0xf0a3cbc3f31001 0x32441c43c3818e 0x17fe2ff80009003 0x2300c6010001)) (q (w 0x17e400045f78bee 0x62fd80008bf3 0x5222fdc6110291 0x18540a446118c26) (w 0x185630b81488c27 0xc6a0a4c6190291 0x1a04330431b8c6e 0x1866340863e8c2f))))) (q (q (q (q (w 0x182a303c6810c0d 0x1a0430e460b8d02 0x188634086208c3b 0x17da31bc6830c8d) (w 0x1a0c30845f78d06 0xc6e341831a8c23 0x184a2fcc67f0bf1 0x19fc31c46138cfe)) (q (w 0x18fe33a86508c73 0x1852000c6750001 0x197c32146158cea 0x191e32f864a8c87) (w 0x17fa325c65f0cad 0x197c31d45ff8cbe 0x183e319860e8c77 0x18ba313c6330c4d))) (q (q (w 0x18cc300462f8c66 0x18ce1f488208c03 0x1076212841d0c75 0x16ea212c2830ee1) (w 0x153c2ec8651861a 0x197e17483108caf 0x19861e780a30af5 0x1d3233ac3430e99)) (q (w 0x1fe233fc4cd099e 0xc2a340c005013a 0x15c087468383a6 0xb6c0e981be821f) (w 0x1c05082e11043 0x21a62ff862c9073 0x21ae17480ed0595 0x204a20ec41d0291)))) (q (q (q (w 0xfa42c0481387ce 0x77c299486d8af6 0x2dc300486f8bd6 0x180a438c13d017a) (w 0x2741e7487385ea 0x21de3a581be90eb 0x15f243cc053037d 0x7ec189487b874e)) (q (w 0x21fe1c385ec90fb 0x2012440c1890515 0x105a410c2451042 0xcd420b48838796) (w 0x15a427685d6910b 0x15942ed444b8896 0x221e05681388acb 0x1d7a444c3030bd5))) (q (q (w 0xb8c188475f8442 0x22362c185689117 0x73428e863b0ce1 0x146428b874c8ce3) (w 0x2246110856a911f 0x1684437c86f0bcd 0x22562d085e69127 0x104244bc0e91091)) (q (w 0xbac1894899874e 0x3bc236844c9137 0x1a060518680913b 0xeea44fc023082d) (w 0x121c19147d78fae 0xf0405348a1890a 0x180c33940a78b3a 0x229628685d69147))))))) (q (q (q (q (q (q (w 0x1054207809d07a5 0x1476337851c914f 0x164a3b0c3350ec1 0x15e2454c5bf04ba) (w 0x16e22cec59d0782 0x167c2bd48a99152 0x101404583bc9157 0xe1c1b848ad8802)) (q (w 0x18e432d8478915f 0x15a404883b88cb7 0x34444248b18ad6 0x154c1bf851e910b) (w 0x19aa28fc4c70a9a 0x161445248b38c06 0x42c1b6845e916b 0x22e604a80e2916f))) (q (q (w 0x22ee1708301037d 0x21162d6876f1089 0x105245ec10705b5 0x98c12648bf866a) (w 0xb72460c2e105ba 0x23160dd88c38206 0x231e22f80a107a1 0x73a464c5b50bb5)) (q (w 0x28c41c41cf88da 0x20e628b854c88db 0x232e18f8331114d 0x15b2466c0ad1131) (w 0x117a467c221074e 0x1c050837186e2 0xa2a468c81d07a2 0x1efc18848d3848a)))) (q (q (q (w 0x11f419147bf8b7a 0xe4c24b48d58902 0x184c31181ac91af 0x236e199841491b3) (w 0x179a46ec2310ad9 0xd7c3f848df8a56 0x1fc622e845f074e 0xa4c1488261049d)) (q (w 0x238e14a831491c3 0x239621a84310645 0x22fa0dec0570379 0x10ec19148e781a2) (w 0x106424a443b887a 0xfb41c4873891d3 0x231e463845a8e73 0x23ae20a84bd0521))) (q (q (w 0x5da476c10108b9 0x130c012818b050a 0xabc2e54177882a 0x5dc2e842858b46) (w 0xc042f641778662 0xbf42f548ef8a4e 0xb5428448f18b46 0xda440785250bda)) (q (w 0xb7404f824c91e7 0x19c03e48f585b2 0x17ec31081aa91ef 0x23ee24d856891f3) (w 0x16aa47ec2430525 0x3a409c48ff84de 0x149c18385ec9203 0x241615985d09207))))) (q (q (q (q (w 0xd4072490789ba 0x215e42b857a9213 0x242e12281b505b1 0x1582486c3cd0b01) (w 0x77c2f5490f8432 0xe341c3845a9223 0x245623f88549227 0x245e1e3891311c9)) (q (w 0x15f248cc24505b5 0x245248dc59b0482 0x122a48ac8e5122e 0x165c42a85e90606) (w 0x247629685e8922f 0x1e0c191852b10a9 0x19842bc491f878a 0x248612288468cc3))) (q (q (w 0x248e18f85a10fe9 0x15a42b782570b29 0x24962d0832284af 0xc8a449c8930645) (w 0x173a44ac783112a 0x117a493c583052a 0x54197492991aa 0x1902495c4030802)) (q (w 0xc7c245492d8636 0x82c1078602925f 0x133c0ac84b29263 0x133e05f813c82b3) (w 0x1642499c2530469 0x1f8a49ac63b0cf6 0xf7449a4937870a 0x42c416493984be)))) (q (q (q (w 0xf2c06784109277 0x24fe2cc8578927b 0x24e62ee89390bad 0x92a4a0c0bf0e85) (w 0x18ac119494384c6 0x251e110856e928b 0x23b24a4c63b0cf5 0xf941e948ed879a)) (q (w 0xc8429587c89297 0x137415985ca929b 0x25461528602929f 0xc524a9c3210a65) (w 0x152e24c85bf0a96 0x10024aac3b10805 0x1da416d49578762 0x8cc317863c92b3))) (q (q (w 0x256e2ef85c88c5f 0x17224aec5a30b99 0x17a239cc5e70e72 0xfbc2d5495f83b6) (w 0x13d24b1c5cb12c3 0x18840d74965833a 0xc0c35649678bf6 0x25a6234846b0db6)) (q (w 0x96a4b5c1b705b9 0x60c0e4837d07be 0xc4a08cc11b0232 0xaac36c411b85d2) (w 0x96e21786d88393 0x8d21bec42f0929 0xaac18843df811a 0x3cc07b860092db)))))) (q (q (q (q (q (w 0xa94178831092df 0xc4412e85da92e3 0x8042fd497385e2 0x3e42ff497583fa) (w 0x11ac24a497781ea 0xb94151831092f3 0x7f4100814892f7 0xb7413182e092fb)) (q (w 0xfbc1f2857892ff 0x260e1f283ce9303 0x21d24c2c2630bd5 0x2524454487587ca) (w 0x261e12482da9293 0x20c0cc835b0031 0x9042cd857a8033 0xb7404f82d88107))) (q (q (w 0x2626077813a8b37 0x11724c5c78308b9 0x7ca4c6c32307da 0x142c27a498f82a6) (w 0x264e2c185ce9323 0xc2a4cac2670499 0xb824cbc1d704c6 0x252c20a4999850e)) (q (w 0x15e4133824a9337 0x14542ec499d8b02 0x26861e487da933f 0x16024d1c3c70b01) (w 0x26961e3857904ce 0x16024d3c1c50f51 0x26a61e389a50496 0x2632460c1b71181)))) (q (q (q (w 0x105c2088381069a 0x26ae108889a931b 0x14d24d6c1730521 0xcc41914535871a) (w 0x62c127828c8663 0x26be4708179029a 0x26c60af81570f51 0x17ac2f4838d0915)) (q (w 0x26d631085fa9367 0x9ea496c92d0659 0x81c43349b7845a 0xd5c1a784149373) (w 0x23fe2f188fe9377 0xb6a4dec5850b75 0xf9c22f48bb9176 0x1fb24dfc86507a2))) (q (q (w 0x126c38747ed82a6 0x270e24d87129383 0x20a24e2c49b0ad5 0x214c28449c78b2e) (w 0x179c2f4838504c6 0xb4428448538a4a 0x27262f385e908a6 0x117a3e3c5e50f8d)) (q (w 0x13f43e385eb05a6 0x172c3b889c909f6 0xc8c47283570cc2 0x15ec2bc80a310a6) (w 0x17a227ec9810b2e 0x9840a885270602 0x13f42e681970ee2 0x165c2bd85790146))))) (q (q (q (q (w 0x1f1e10381f089fb 0x1f1c429c06b0d0d 0x20d435847c78dee 0x272e20c89c98dfa) (w 0x7d24e6c83b0de1 0x2fc20149cf82ba 0x1f4e3e986c293a3 0x274e36e80ed0d61)) (q (w 0x4f24eac0bf04f9 0x81c2a749d790a6 0x276e17582c893b3 0x6ae0d585ff0c49) (w 0x277622a83e707a5 0x17b42f483f30b51 0x5c4064829293bf 0x15ec436876e93c3))) (q (q (w 0x278e13482d88edf 0x16a24f2c3e7079d 0x14ec29947d58faa 0x17ac2f481bf071a) (w 0x24442f347738ee6 0x279e31984551223 0x27a6261853d0951 0x7e24f1c26113c5)) (q (w 0x169a4f5c1910316 0xe7437b45a78faa 0x11a423586c08fab 0x27be3fd857a93db) (w 0x27c635f842f0d29 0x27ce38a842f0d3d 0xa4a4fac3cb0fb5 0x11dc38b49f782e2)))) (q (q (q (w 0x1be24f6c9ed0d6a 0x19fc39049f98fb2 0x1c924fdc5850b12 0x161434749fd8b0a) (w 0x14e425249ff8d26 0x165c2f44a018a6e 0x281624d86d29407 0xb62503c38d0a65)) (q (w 0x160c43d4a0985fa 0x17a450385ea90f7 0x104442080d2940f 0x283603a81f89417) (w 0xe920b5c21502d6 0x8561c583550abe 0x172c2e68357031d 0xc7c0c785d086ab))) (q (q (w 0xe2e1aa85ab07de 0x60c12c83790ce9 0x17642eb854d038e 0x131c2a743a58a9e) (w 0x43233ac2070abf 0x14e42744a0f80b2 0xbf42f44a118ac2 0x6442b04a138b46)) (q (w 0x285e1d18322942b 0x153250cc10708b9 0xc142f54a1b8a1a 0x287e0d284f4943b) (w 0x17c2510c4630bd9 0x12da2f8c8a1060e 0x108c3544a238936 0x10bc34e4a258842)))))))) (q (q (q (q (q (q (q (w 0x1bba512ca250e12 0x20fa513c69b0846 0x93a514c40f069e 0x28ae148828b0136) (w 0x28b601880cb01c9 0x28be20c85d11449 0x28c6231845d13d9 0x28ce31e806d0c01)) (q (w 0x28d618e8321087d 0x23fa43ac40910e9 0x2844ee48ff87e6 0x27de06889f693bb) (w 0x27ea053c433014d 0x121405344338b0e 0x23ce23f88f2814f 0x14ca460c0071181))) (q (q (w 0x1824038453383aa 0x16b42bd49fb8bf2 0x7c44f4a3790da 0x28e60b888e0913f) (w 0x43600180050219 0x1d3251dc46308b9 0x126c2594a3d839a 0xce619c8414947f)) (q (w 0x1cd2520c0a10b01 0x58a521c721098e 0x22cc26a41638c3e 0x22ce260857a8c3f) (w 0x1cc2522c3270751 0x1c9a398c71d098e 0x17aa523c719098e 0x161438543098612)))) (q (q (q (w 0xd6c01e4a498e0e 0x292e0b4828886b7 0x1dba526c0cd0519 0x14b42f6476f848a) (w 0x14b42d3891c949f 0x24840c488d28b4f 0x248611c81508313 0x1caa528c3e90b55)) (q (w 0x18c2529c72f0b0a 0x131c2dd46318c2a 0x295e1e3857894ab 0x117a52cc3c71081) (w 0xdb44324a5b820e 0x248417f82dc94bb 0x9c1484a5f85c2 0x234c012828c94c3))) (q (q (w 0x24841464a63848a 0x18f2012c02502da 0xd343f14a659262 0xf3a3f1c411082e) (w 0x254c2d44a6788aa 0x9ac4a9ca0713be 0x16841f685cc94d3 0x8400f829094d7)) (q (w 0x91411c85aa94db 0x29c604c82e094df 0x29ce4a981db13bd 0x11820b1c61102c5) (w 0x33c1464a7586be 0x28ee1d38a3a94ef 0x21ee226887b0bb5 0x9f253cc0d10521))))) (q (q (q (q (w 0xacc0a84a7b845a 0xfa44204a7d855e 0xb6a1f4c9610b56 0x214441445ab85fa) (w 0x15c02d87dc90a3 0xaee15d85cc94ff 0x1b322cdc1b10b35 0xa2a540c6f302ba)) (q (w 0x165c2e54a838476 0xdf61be86a6950b 0x2a1e0ae80b10d41 0x1c7a544c15d03e5) (w 0x2632545c6d902ba 0xd5c39b498d878e 0xd4c39b4a8d869e 0x12e4514434b8696))) (q (q (w 0xc8c49b88130e6e 0x11741c087dd151a 0x2fc13f4353878e 0x7bc02189a6926f) (w 0x81c1894a8f83e6 0x2a4e14e83109523 0x6b254ac22b0501 0x6b616482cb008e)) (q (w 0x2a5e06380cb0011 0x5420c8c191043d 0x6f254cc2b70572 0x6f628488f30a7e) (w 0x6fa54dc2450af9 0xaf254ec7fb0a0a 0x1ac09d42bd829e 0x7ba550c0fb153f)))) (q (q (q (w 0x11bc31d4aa3840e 0x21ce1788872954b 0x19f241cc3951071 0x10c0d74aa79262) (w 0x11cc237863c9553 0x97455385909557 0x7bc55481f2955b 0x2a962398aa49553)) (q (w 0x2abe0ba80c90521 0x59a558c5631455 0x59e0f781f1001e 0x5420b2c01302c9) (w 0x3fc0044ab382d2 0x2ade07f82da956b 0x59e2fd861d02cd 0x223a55cc2a9111d))) (q (q (w 0x125255dc4270856 0x17ca464c3111192 0x13642e54abd81ee 0x1476309851c957f) (w 0x13d2309c0ad0279 0x21b41e74ac18a1a 0x54c0fc4ac38b02 0x2b1e05d85f2958b)) (q (w 0xc16182830702a1 0x2882564c7d70899 0xa541884a218a16 0x2b361ca8a649597) (w 0x17ea1edc3db0b29 0x165c2f545958c3a 0x2b3e103889a8c3b 0x12cc25b834109ad)))))) (q (q (q (q (q (w 0x7d409b828095a3 0x2af60798abc95a7 0x2d45634ad58bf6 0x19ac2508ad0958f) (w 0x69416444a18cc6 0x15ac1ed856e95af 0x185c33e849d07b7 0x17fa24ec5fb0c06)) (q (w 0x92a30bc06f00da 0xd1426a4ad98146 0x71c0e685510a9e 0x2b6e30b814889ab) (w 0x21ee23480fb10f5 0x21ea56ecaa512f9 0x285a089c0fb0226 0x8640a8487b8742))) (q (q (w 0x2344994a178436 0x6b2499c2cd0592 0x6b63138931044e 0xe2e1aa82670715) (w 0x22313c49b0add 0xd5c4504adf818a 0x2b8630d8a850c3a 0x168c27383570b99)) (q (w 0x98c5034285850a 0x22aa571c14f0b46 0xf742c948ab847a 0x14821eec5bb0b7e) (w 0xddc29045939146 0x2b962d18a069147 0x180c573c66b15a1 0x98c134828a95d3)))) (q (q (q (w 0x2bb630b897c95d7 0x194626386510abd 0x231a515c1691455 0x8da577c5a109f6) (w 0x11a438a423790d2 0x84418948698e6a 0x2bce26786cc95e3 0x230a57ac4210df5)) (q (w 0x40c52f48c3836e 0x2be60fd831495ef 0xb8257dc4211075 0x3f2341c2db0d06) (w 0x1252306c5f90c1a 0x2bfe0858afd93da 0x1962580c5ff12f9 0x23c1de80fd0c1e))) (q (q (w 0xef6552814881fb 0xc5211bc08d046d 0x196614d860f841a 0xbe2581c2ff02a1) (w 0x11a42ed42f98c62 0x2c1617b86b08c63 0x1b0a583c03501c5 0xa5c2fd478b8f16)) (q (w 0x2c2e11089d49613 0x2c3619184e50ba1 0x22587c2050625 0x1f543434b118192) (w 0x2c5603789769627 0x1bea4b1c9630ba1 0x10644174b17853e 0x2c6e1f98a6e9633))))) (q (q (q (q (w 0x1bc258ec4210929 0xd5c21f4b1f88d2 0x2c862e685cb07da 0x7263d881c90d2d) (w 0x1ec62d182b70b99 0x1132330c5970cc1 0x65c0a84b2387fa 0xc040a84b258b2e)) (q (w 0xdd40378a32964f 0x113c4c483b707ae 0x125c24a8343089a 0x1e7a1ebc0ef08d6) (w 0xf5c35c4a33852a 0x2c8c09c4b298e4a 0x11142014b23892a 0xb62222c4950272))) (q (q (w 0x2a4437b487790ee 0xc045274b2b85c6 0x16c28188ae965b 0x22be01280088a07) (w 0x24e04983f70155 0x2ae23a84710c79 0xc4223ac2ef0c05 0x263c1484b2f853e)) (q (w 0x2cc61548872931f 0x2c8a599c2f70f65 0x2b44c74b2381f6 0xbac37e498f827a) (w 0xc1c5274b358626 0x22b619e88ac949f 0x1ac2162c2c503e1 0x14dc37a4b3785d2)))) (q (q (q (w 0x263a59dc6f71673 0xb9c0a4498f9466 0x28ce31d82a50552 0x2ae05589510621) (w 0x17424a8c2950521 0xdec33844d989b2 0x9fa338c5d70bb6 0x113a59ec975158e)) (q (w 0x113e233849706ea 0x1c1c37f83d70d65 0x54449085aa967f 0x2d0e171887c9683) (w 0x2d1608581090011 0x5425a3c8731555 0x4b25a4c32309ca 0x10ec073412d80ca))) (q (q (w 0x263e035898e9697 0x1bda5a6c4190931 0x20040044b4f959e 0x2d4e0c6829096a3) (w 0x4e2364c6c90e4d 0x9543b54b55816e 0xac44844b5785f2 0x2d6614d83149213)) (q (w 0x8f6156823d1499 0x263a156c2070f6d 0x25dc5aa498f840a 0x17325adc06f0c2e) (w 0x1f4427b4a6f94de 0x1bd428686f68fa3 0x2d7e58b86cc96bb 0x2d8615c84dd0b95))))))) (q (q (q (q (q (q (w 0x2d8e39484690e1d 0x15e42bd80a30ee1 0x3965a980e48ee3 0x2c32278c4f103e9) (w 0xeac31a4b0d9246 0x1804227863c8757 0x2d4e036806f026e 0x29162018a450809)) (q (w 0x19ec31e84cd1151 0x12545ad860108ca 0x1b452280b71076 0x125233dc42100de) (w 0x19ee210867b08ce 0x114242cc1a510b1 0x5421b1c0f906c6 0x57451f41d183a2))) (q (q (w 0x2d6e21085bc9153 0x2a863728aa10d15 0x1c643918a550e4d 0x2d9e137857a96cb) (w 0x1c8a5b4c0bf0d99 0x1bb25b5c6e7034a 0x22e45264b6d8ec6 0x33437748b9819a)) (q (w 0xeee32a83ba96df 0x1c3a5b8c36d0011 0x2cc2224aa19542 0x10bc37d44458846) (w 0x10bc3754b738d36 0x2dde5b9849496eb 0x1cd24aec2af12b9 0x1a625bcc6ab085e)))) (q (q (q (w 0x11dc37e4b7596ea 0x108c3854b7b8d62 0x3bc3584b7d8d56 0x2e065ae86fc96ff) (w 0x2e0e37e8b5d0bb9 0x1c2c3848a490bb5 0x2604272843e8e13 0x208221fca850c36)) (q (w 0xf844a448218a0a 0x2e1600f88029293 0x1c5a5c3c98110c5 0x209c4f84b6d96da) (w 0x1fa4395482796ea 0x6943944b898e5e 0x11c09d4b8b8dda 0x26ba5c6c06d03ea))) (q (q (w 0x2e3e34088e10052 0x1cb25c8c9f90b79 0x3ec3784b899712 0x2e5609c8b938dba) (w 0x11024afc95f140d 0xd362088417069a 0x1d241ca83991291 0x11062638499092a)) (q (w 0xcde013840b066d 0x102e3428ad70d15 0x1dda4a4c50d13f9 0x10e4475c0cd11d6) (w 0x1fc624d87f093fb 0x22306c3b50c19 0x108c3824b978376 0x108c3594b998d4a))))) (q (q (q (q (w 0x16143a44b9b8d2a 0xd6e0cc835a973b 0x1d1a049c2710125 0x8e442842718136) (w 0x169e0a785a68e8f 0x6f20a3c14709a9 0x27e43a441bd8a4a 0xdc226ac6f70de6)) (q (w 0x1e8c1e883e70642 0x227c011899a86e3 0x159e2b384f88047 0x117422d8247141d) (w 0x1fa452148518b02 0x3c4386489f8b7e 0x90c004499b8d6e 0x1b7e21086de9487))) (q (q (w 0x1cc2000c0011289 0x227e5c485bf113e 0x1abe37688350d5d 0x1c824a2c4210e15) (w 0x5c4964b898882 0x12b40f7492d8966 0x28ae0a68a2a973f 0x22625d0c88f0749)) (q (w 0x204c43148998832 0x211a428c3c710a2 0x108438248819102 0x1b7c37547058e5a) (w 0xc940a987948dbf 0x15bc3f684b69747 0x104420a83a7064a 0x2e9e1218a76974b)))) (q (q (q (w 0x26f25d4c49b1749 0x2de43a086a7098e 0x2eae44f842f0e7a 0x33c2be83ef0699) (w 0xd361e5893d048e 0x1d6a2bec0cf0f19 0x6340bc478d8556 0x1a845ce86a6975b)) (q (w 0x227c15586a50d56 0xeca5ceca25113f 0x1dbc51b88d303ee 0x2ebe12287fb13de) (w 0x20b42528747146d 0x1d3c4014747848a 0x2084402474f848a 0x1c340809907c6))) (q (q (w 0x2e745d7874f01aa 0x1a6c175896c9043 0x20845cec6dd0dfa 0x90c06787f89043) (w 0x195c12c8ab89763 0x1a9c2c28a911756 0x10ac5bc87410e7e 0x1b0c44f842f084e)) (q (w 0x1a8c28683a48e7f 0x10bc2138b790e82 0x2eac44f85b70b6a 0xe9429f873e874b) (w 0x244808746874b 0x2ebc1a687f9015a 0x2e7441083a5048a 0x1e6c3fb88fc874b)))))) (q (q (q (q (q (w 0x25f4189473f818a 0x12545558aa510e6 0x104446787f88e83 0x28f42a747f7819a) (w 0x9641ca85b70552 0x81c54887670eb6 0x2086361842b084e 0x294c39587f70e09)) (q (w 0x135420c83a51042 0x1c74532855e8fef 0x16c42c289491072 0x195a44fc42b084e) (w 0x1c0c26386578a1a 0x195c39248cf8e02 0x2aac45a46578e62 0xa5418a8b651262))) (q (q (w 0x195c2b68221149a 0x233c0668411074e 0x108420c8971113e 0x3345d446578856) (w 0x1ccc4a287290e63 0x106429f86570e42 0x1c8c1d388fa8caf 0x1c1429f80cd0822)) (q (w 0x195c38d8a530e56 0xe9426a84190fee 0x1d1c0818afe89ab 0x1cfc5b784210012) (w 0xe9426a8baf0e9e 0xc4417586e88caf 0x2382382c5b50b0a 0xef2395c2930146)))) (q (q (q (w 0xe64107820b12e2 0x1b7424a84991136 0x195c26a85631712 0xdb40828928877b) (w 0x24cc004833b16d6 0x8040fe88ed0e82 0xc4423186bb0e22 0x20d441d889b12e2)) (q (w 0x1b9c1758563092a 0x1fa19dc2730d86 0x2c4c0a0807300ba 0x1c440fd88ed0012) (w 0x226c23183930d76 0x125424c88351076 0xef439786e70676 0x1ce26a8657074a))) (q (q (w 0x24c4471433b9042 0x20e40a9863d0522 0xef64b884c70f2a 0x1c6417584690d8d) (w 0x109c1de86e30e1a 0x106420a83250856 0x1bf421086ef019a 0x10441e3833b0a7e)) (q (w 0x106421086ef019a 0xe9432b84d500e6 0xddc0ab874c8677 0x177425a876d0396) (w 0x18c42d885b50b1e 0x10ac21386c31036 0x11a437382eb0e36 0x177427684b0877b))))) (q (q (q (q (w 0x1c8c40d86310b62 0xbac23483bd0a7e 0x1cbc38d86e70e22 0xe9c1e383250676) (w 0x1bbc0668411082a 0x135403984190842 0x117a039c3a50cae 0x16c4148ac30bc6)) (q (w 0x20b416d82e1094a 0xb741808b408677 0x5a44f588d2874b 0xbf4180805102a2) (w 0x9140db875905c2 0xcee122833a877b 0x2d0226ac2b1160d 0xcea1d2c3a50366))) (q (q (w 0x142c2f7433b800e 0x160c23182e30cea 0x81c3a484950626 0x1a7c1eb86a68b1f) (w 0xf5c38e46318d2a 0xb6a32bc6b70e1a 0xe445c476d9486 0xe61d287830562)) (q (w 0xac407284d50289 0x1b8c3a1870c81cb 0xaa41528a3c828b 0x1d9c3ad8675072a) (w 0x109c21582071522 0x1cc37986c30b1e 0x1534276851e89ab 0x131c228844d0926)))) (q (q (q (w 0x1bba2c7c42b084e 0x1fde20c84210822 0x20864188bad00f9 0x1bda418c4030ddd) (w 0x20cc0fc44d589aa 0xa4241cc0ad050e 0x20e418882951566 0xc040db831303f6)) (q (w 0xb7417082e305fa 0x181c3c44839836e 0x123c038839908ca 0x157a247c499092a) (w 0x24c43018313039a 0xaa415283e10c7a 0x512303c7b90e92 0x1c343b1848f001a))) (q (q (w 0xe541cc86070dc6 0x209a247c499092a 0x27ca413c0ad019a 0x2b40668b750e86) (w 0x97c55383dc913f 0xa542dd8311062a 0x54c47082910ac6 0xb2a1eec4c70f2a)) (q (w 0x1d9c044893105ca 0x1e2431e84930be6 0x3ec006844f089a 0x1b8c38681450ec6) (w 0x10541d3832507ba 0x10ac377889f0fee 0x123c20c8421084e 0x1bca247c03f000e))))))))) (q (q (q (q (q (q (q (q (w 0x12541ca83990c0e 0x126c41148b58932 0xe9c1e386a30d4e 0x117c22e835f06da) (w 0x209c5ba84830272 0xf72411c0ad019a 0x208c1eec415064a 0x10bc20c80070ba6)) (q (w 0x22d437984210dde 0x20e40f285d3091e 0x181a247c4d500e6 0x126424a83950732) (w 0x200c4e1870e8c0f 0x212c0a9858f0a7e 0x10541d383250f2a 0x108444386ef0822))) (q (q (w 0x42c37986070832 0xf722c7c0e90ba6 0x106421086ef110e 0x174c2c786f30c0e) (w 0x3a400384d500e6 0xa5452543dd891e 0xb8c180831102a2 0x90c3b68adf0b56)) (q (w 0x22247c0090d3a 0xb8c1888295174e 0x1084217848f0eda 0xe64055448f8c0e) (w 0xc4c24c84950416 0x1c041588a4c8157 0x5ec05584210e7a 0xc0c18081510d6e)))) (q (q (q (w 0x90c3b685ab05c6 0x1caa055c48f0012 0x24f43fb84151746 0x10843778009019e) (w 0x123e37986070832 0xf7426a80730156 0x3430580c280e7 0x113c4c481390f12)) (q (w 0x1044055c6ff0d66 0x108421784270856 0x30e13986070832 0x104226acb1d0e01) (w 0x1adc23584d511d2 0x42407f80c30e1a 0x28404c808501d2 0x123c03983dd0012))) (q (q (w 0x120c22e407387ba 0xf76181876c8187 0x1c2247c0670c25 0x17e431e86090736) (w 0x135600680b70c02 0x25ec2df82e70cfd 0xc522c7c2ab12da 0x1dc1cd83131466)) (q (w 0x1bec03986f680ef 0x16ae123890c80e7 0x181e24a88990899 0x181a305c33b0e8d) (w 0x4ca309c139015a 0xf9419c43f787ee 0x16a219cc3d3063e 0x11ac35843f787ee))))) (q (q (q (q (w 0x2cfc21084950b53 0x20e44f6469d8d86 0x73c41c89448e57 0x1254210842b0d66) (w 0x73e305869d0e56 0x2f405b83270c69 0x13da34ec95512ae 0x17b4223819d0a16)) (q (w 0x19ec181813b05ba 0x20ec34e87330e4a 0x1254233846508c6 0x2dc19e86348e4b) (w 0x1c744aa8957017a 0x119c23284990e4a 0x6744c84725892a 0xc0c16e85ed0f2b))) (q (q (w 0x1c1c381870b0936 0x20ec23187250e02 0xdec3174725892a 0x112c2eb856b076e) (w 0x1c244a28a4905e2 0x1e544ef43b78e0e 0xe9418182dd029a 0x11a41db83f88897)) (q (w 0x1c0c24d844b128a 0x109c21587010e0e 0x9cc36187250842 0x1cc29d803f057e) (w 0x50403f460b8c16 0x73c29b860a80ff 0x1af20e7c6f100e6 0x10bc07786310e62)))) (q (q (q (w 0x16a424a86130832 0x182e36186571652 0x1adc35e87310d71 0x106421780ef0d2a) (w 0x14dc39584950c26 0x73c03985370c16 0x195e24d844a8c63 0x112e24d844b0df9)) (q (w 0x1740a683f70bd5 0x1a2c1fbc3a50606 0x1a3a34ac46316c6 0x1a22384c73307ee) (w 0x1c24225872107ee 0x20ec231898f0d2a 0x2dca1fbc6c3092a 0x106424d8ba5019a))) (q (q (w 0x125c2c286708897 0x15142258b630e52 0x1a8a225c42b084e 0x156432b868b00fe) (w 0x14c11c89df0aae 0xc0c16e82db009a 0x1fe4c7842f0896 0xfac17f83e70265)) (q (w 0x1044484892107a6 0x17406681410ff2 0x1c34786a700bb 0x1cf402e86888897) (w 0x10bc4c7844b00fe 0x1cc36183f70832 0x17631881cf000e 0x17403fc53b00e5)))))) (q (q (q (q (q (w 0xd601a807c80bb 0x176039853700b9 0x1d3c0568b7f0271 0xb6c1708303036e) (w 0x1bc402e82450e8e 0x1ad44f68b3280bb 0x126c1db41cf8e2e 0x109c21587010e06)) (q (w 0x27b424a84970842 0x1254210870687ef 0x90c45d89ed07ee 0x112e15f82730012) (w 0x18ba2accbb10011 0x15a42b7833d0b12 0x126c1d88401010a 0x1c2c39987210012))) (q (q (w 0x20ec232846716c6 0x125a042c4950932 0x1c0c234849b076e 0x10ac4a287010e0e) (w 0x9cc0428421084e 0xede1d88626810b 0xafc22583dd0109 0x1cc29b805d0ab2)) (q (w 0xc540e38310810b 0x16f423387330866 0xf7624a883b0b7e 0x216039853b0109) (w 0x74c29d8537037d 0x21412282db05c2 0x1d02042c05d00e6 0x25c42dc82a9099a)))) (q (q (q (w 0x22ea219c5850fd2 0x108421987170a6e 0x1cc36285590dfe 0x174004870d0486) (w 0x1cc29d80850e26 0xb8c4b6869e8897 0x112c29d89870e7e 0x1cc02e80850012)) (q (w 0x21633d876280bb 0x164c0e684470599 0xaa424d8a1f09f2 0xf745b18721054a) (w 0x20ec3768b8b0e66 0x2e521eec49508ce 0x189e4d7844b815a 0x189a0a2c0ad0289))) (q (q (w 0x1f6a313c05d000e 0x14dc03943398672 0x183e154860e8c5f 0x1da313c07f0c4d) (w 0x1a4c5b6846508ce 0x20ec24a84990dda 0x1c64102876480ef 0xcac008839f0dc6)) (q (w 0xcf418d864f0752 0xc6e37784050806 0x1d92195c67b16d9 0x21436e43a99012) (w 0x1bcc36186ef0ac6 0x18c642c8728810b 0xb3c17184470fa1 0x111e23181a515ae))))) (q (q (q (q (w 0x3343fc82210c61 0x119c232858f0d56 0x195e22386f48c9f 0x193c22587f90442) (w 0x1b0c41d84950dba 0x2cc418a444b80ba 0x18f431d897d0626 0xd864b8881b06c2)) (q (w 0x18c2327c0fb0c0d 0x193a338c64f08d2 0x88436e86710cae 0x189c042889f0ff2) (w 0x111a327c05d0d86 0x51439087f90442 0x125422586e30e32 0x189c042864f1076))) (q (q (w 0x2d4a042c05d0d86 0x18c45b687430112 0x1cc29d8084828b 0x1a043ed40858c5e) (w 0xd8c34e4447819e 0x119437c83b10dea 0x112e377849508ce 0xcf43c486191255)) (q (w 0x112c38e826d12ae 0x119c23284990dde 0x111c004426d892a 0x1fda136c08504da) (w 0x1bbc44f8415171e 0x17413684190842 0x91c340858080bb 0x1294223c00904db)))) (q (q (q (w 0x1cc29b808500ba 0x2b7202ec6f100fe 0x226c4b887b30856 0x22b2042c2eb0866) (w 0x8044be87410c96 0x125444d846f12e2 0x2e7a225c4210932 0x2d6c2dc8a1f061a)) (q (w 0x17ac2f685830a16 0x189e0d2842105c6 0xa9415481fd07bd 0xc441898ad7059a) (w 0x14dc38781a50c4e 0x1254231844b0e2e 0xf7e21085630dc2 0xf7c313c53b0d85))) (q (q (w 0xf7e38682730dde 0x25f42da8aa50bb5 0xbac44d89710622 0x1c4df46318856) (w 0x25ac3b6464f80b6 0x1c1c219870a8caf 0x1d02338c4030e02 0x12644fc85b9068a)) (q (w 0xc4415283130402 0x16c16e82e30dfa 0x117422f846d0012 0x1fc361849508c6) (w 0x193c16e467b80ba 0x14dc33d464f8eda 0x2b74189467b80e6 0x29244b882e30bb6))))))) (q (q (q (q (q (q (w 0x10ac21089450c9e 0x1a5610d80348d27 0xdf60a8868f06fa 0x5444ff869516f1) (w 0x263c1be856d0bea 0xe9c23184970726 0x88411c846108be 0x6cc02d804d00a6)) (q (w 0x19ec03982dd05b6 0x15b437c437d80ba 0xe9c02d82e10442 0x176c231845d08be) (w 0x1ca43988b788d2b 0x16d434a87210e66 0x15641be82e30622 0x106402e86c30d26))) (q (q (w 0x14dc039853b0cf6 0x126c59d437d80e6 0x88437986f90ade 0x19ee1d3805b05c2) (w 0xd634780350d4d 0x117c236867b0011 0x151424a846308ba 0x1cc29b807300ba)) (q (w 0x126c29b870288db 0xa944ba86551162 0xb8c18983110b6a 0x110c32787010e0e) (w 0x392327c4270842 0x15bc24d86a3019a 0x169c11080951242 0x2934351409585b6)))) (q (q (q (w 0x15a42b6849b0442 0xb8c18882950b6a 0x1cf204ac419012a 0x120c37c80950072) (w 0x118422f83a707ce 0xe629b842f0832 0x15b43e485570069 0x11741d383bf074a)) (q (w 0x28a41c98560806b 0x118c22985e5092e 0x7ec10285b5006a 0xb8c11083130622) (w 0x16c02782dd05c2 0x193c2ac803900aa 0x11b420c842f0d86 0x14ec039837d00ba))) (q (q (w 0x2b44d7403580e6 0xe61d386c30ce2 0x1a9a04ac2ab1721 0x1a6435586a1010a) (w 0xe44d780cd012a 0xe601a86c3000e 0x2565c587cf0e51 0x25c456e40e58866)) (q (w 0xdf637187211136 0x394374844b0e65 0x1bbc200833d06fa 0x22072c499092a) (w 0xd7c01c80e50792 0x118c22e845f074e 0xd43618443092a 0x10cc37c403980ba))))) (q (q (q (q (w 0x100437e833d06fa 0x1264231845d074e 0x39636186ef092a 0x117422f83c916e1) (w 0xd401c80e5105e 0x23ec372403980ba 0x176c17586e30dd2 0x16c439d40e58e0a)) (q (w 0x126c0668569082a 0x1c8439987290d56 0x117c1d3846301ca 0x1b92229c41908c2) (w 0x2162b4849b010a 0xdf2236c6310dd1 0x1c14072846d010a 0x25439940858856))) (q (q (w 0xbac5ba40958e42 0x1fdc23180cd0f66 0x11b404283a708ba 0x10bc229835f012a) (w 0x118204ac4210dde 0x1084377857d16e2 0x14dc04a40e58832 0x17401a86c30072)) (q (w 0x28c426403980e6 0x1cc29d8038812b 0x1a9c3f886a28073 0x334418437d8d42) (w 0x1a044d74453815a 0x99e133898488db 0xaac1be845308d9 0x118c22e87bf074e)))) (q (q (q (w 0xe429b805d092a 0x1cf21bec03500e6 0x244d780cd1046 0x209a229c4190afa) (w 0x1bbc22e87f70906 0x114c37745578842 0xd41be8421085e 0x1cc29d805d0072)) (q (w 0xe63a38008806b 0x110c37e844b0db9 0xe403f86c30dde 0x158c22e83cd078e) (w 0x2a6a03fc05d006a 0xe416d83cd0f2e 0x11f44314039848a 0x10440728827094a))) (q (q (w 0x106421086ef078e 0x17401a8039092a 0xcea01cc07f08c6 0x201429b88bb14fe) (w 0x814205407f848a 0x214c2f581f305c6 0x54c41082210c66 0x11743618291051a)) (q (w 0x15402787bf052a 0x1bbc20180ad08be 0x11741d3807f078e 0x126429b83930012) (w 0xf341e386ef0842 0x17401a803908ba 0xf1c2ab404f80e6 0x118c24a84210dde)))))) (q (q (q (q (q (w 0xe4039807f009e 0x1cc29d805d006a 0x138c01b835c806b 0x2cfc4438410806f) (w 0x1b0c24a84190842 0xe6074810313da 0x13e00480ff15f9 0x1e0437f83f70e0d)) (q (w 0x9cc2ac804f0842 0x1c4a027c2bf006a 0xe41ea860b039e 0xd402780070206) (w 0x1fdc44f86ee8073 0x10cc38b404f8842 0x1561ee870d0e26 0x13c377889f08d9))) (q (q (w 0xe436180550842 0x1cc29d80730a8a 0x15608580088073 0x6945c588350d71) (w 0x17635783f5059a 0x189a03fc1051391 0x1fc004810100ba 0xb32072cb4501d2)) (q (w 0x2143768b8b07ea 0x221c3fb83a70c4e 0x15f4004810501d2 0x39420c84210dde) (w 0xd40398039168a 0x70c11a40398c5e 0x1acc34e86b6810b 0x396232846b0d7a)))) (q (q (q (w 0x1eac324836509f1 0x2f405b84d50bf2 0x126c09c813b08e2 0x1c4c38786b50dfe) (w 0x12641bc80e50e1a 0x221c19c40e5892a 0xaa415280e50203 0x40c24a84630f7e)) (q (w 0xd400480e9007e 0x39603985370072 0x125423187510f7d 0xd4072809f0132) (w 0x22c22640398072 0x1acc055846b0272 0x40c08080ab8dfe 0xd407482730012))) (q (q (w 0x10ac213842f0842 0x104405540e58072 0x39404c80a101fe 0x106401a80e904e6) (w 0x10ac213842f0842 0xe601a8b450072 0x26ba055c53b0ff1 0x39629d80e9110e)) (q (w 0xd4072809f106d 0xe6039853b0072 0xdc2b0821d0311 0xde1c8832309c6) (w 0xdc1c98b730931 0x5440668875081a 0xef418085e10156 0x1d641d98797146e))))) (q (q (q (q (w 0x2402c804b00ae 0x20a443680a1079e 0xd4039824507c6 0x1c8201bc4a50072) (w 0xea455040e58656 0xa4441088530dba 0x2b43df82950d86 0xfc02580510636)) (q (w 0x158c2a280e50012 0xe4c074844f1076 0x125423284630932 0x1bbc21086c307be) (w 0x160c3a88b5a81cb 0x27c04c80a10afe 0x14ec37784a501ca 0xdc01c803500e6))) (q (q (w 0x4d4070828e81cb 0x8840a0882100f6 0x1dc355888705c6 0x11942c782cd059e) (w 0x1bb43908b8b08c6 0x1741c9804b00a2 0x113c004883b092a 0x17636180e90932)) (q (w 0x1a6c21b8bad01cd 0x14ac090811d0522 0x179c2f582950556 0x1fe43ed86330f7e) (w 0x12542318111110e 0x1bc402e807301d2 0x1760728035006e 0xb2a03bc1450dd9)))) (q (q (q (w 0x1b7411086330f7a 0x1cc231804f0156 0x227c303846900ee 0x10ac01a80e901ca) (w 0xdc36186f1084e 0x1c223403780ba 0x14ec2528039006e 0x27c520403780e6)) (q (w 0xdc02a8034809f 0x108403f800880ab 0x18cc4f3830880bb 0xe9c20180ad0156) (w 0x2402c810508b6 0x22ac210849508c6 0x1cc01a803700ba 0x15437784a50072))) (q (q (w 0x2dd408d89f080ab 0x158406681fb092a 0x177c3f18a8d0696 0x2144231847f0f06) (w 0x2402c810508b6 0x1541e38a5707c6 0x129401b804f00e6 0xd631780350072)) (q (w 0x1bea01bc3b50755 0x33c4c64039806a 0x1763b78a6280ab 0x1de0da85290fdd) (w 0xb82011c0050045 0x2a4099407f836e 0x91c1e585808157 0x39606789a081c3)))))))) (q (q (q (q (q (q (q (w 0x231a073c36b08b5 0x117a07fc321070e 0x220a080c36b0216 0x46e25480091032) (w 0x1daa073c0e71039 0xbdc363411d82ba 0x51619887368243 0x17340cb87f30af5)) (q (w 0x25e04b80a88313 0x12220e7c0fb0c25 0x241210ec31d063e 0x26c212423589c2) (w 0xa3e15a8a4c848f 0xc262e484b90af1 0xccc408431b881e 0xcc618e892e8657))) (q (q (w 0x236a1aec2a50bf5 0x54c015437d81a2 0x118c0e786f08057 0xe1e3ad86f6839f) (w 0x72418a43918d86 0x20a412288448753 0xed6540827a8757 0x1b721eacb050df9)) (q (w 0x1f943a743dd839e 0x230c4ac43df9006 0x10ac1cb874c87eb 0xbc417a820d084e) (w 0x23243db883b092e 0x1bf437d86cd0d0e 0x25d407a83ba87ef 0x10ac178861306c2)))) (q (q (q (w 0x125418887b7084e 0x1bec37a8b5f0d9a 0xd86361856307f6 0x200a1ddc3a710b5) (w 0x2ad2205c17501a2 0x10363ac891900ae 0xeac1b0c3610df9 0x14ec36e84a5084b)) (q (w 0x129440981cf08c6 0x4411b442f8a72 0x13bc25b89cf15a6 0x20fc1d3881b09da) (w 0x10641a1893912e6 0x2e343098495092e 0x1bd437986cd1502 0x1b0c2d785630dfa))) (q (q (w 0x1b34433869a8867 0x73c2318432888f 0x10bc2448373043a 0x14ec29c84a51026) (w 0x114e43a88568867 0xf7c0688b030819 0x9141f18453046a 0x14ec1ee80830866)) (q (w 0x14e4252848d085e 0x1e5c206442f8de2 0xfd2219c40b1052 0xd821fac8c3156a) (w 0x1b0a236c54108c6 0x6540ce87a10f8e 0x234c40281510322 0xbec17f81270236))))) (q (q (q (q (w 0x103425f84c10246 0x1b742a0846d0816 0x6460e7848d085e 0x15040c8843306c1) (w 0x12340e784630dba 0x1bd45ae84f48323 0x40c3b441958dfa 0x282a1b0c2d905ba)) (q (w 0x1d2c2b985cf0572 0x246c0a88271037e 0x2adc00444338822 0xd8421981b30ed2) (w 0x103c25c8841081a 0x73c24685410dba 0x26e434d43618322 0x1b0c219c6f70d9a))) (q (q (w 0x11c621c840d08db 0x10e4238840b08d9 0x150436e836108e3 0x73c217848d0322) (w 0x13563c082da86c3 0x1b0c45f80cb0865 0x138e21c84328197 0x135420586c30196)) (q (w 0x150436e83610aee 0x73c217848d0322 0xd862318b828197 0x91453e816f0515) (w 0x32c171836089ab 0x6740ca40cb885e 0x5ec439436185ba 0x127c0d9866302a2)))) (q (q (q (w 0x261c16e83610012 0x1bf425585630f02 0x20c21986c70ec2 0x1b0c37b86f50dfa) (w 0xd84205840c86c3 0x10ce1718b8286c3 0xd8636e846306c2 0x114e122845307c5)) (q (w 0x1b741b0843308e1 0x118c0c885410196 0x1bc4217848d039e 0x50403a885c8197) (w 0x129402e8b7707ee 0x1d421983f480eb 0x123421786dd08c6 0x12241c78389039e))) (q (q (w 0x109406584a51026 0x129440986dd08c6 0x1d637881cf0196 0x1bcc41589390929) (w 0x118c37e8b5d0dee 0xdcc03a85af0ac6 0x32c25288130912 0x32e29f8075885e)) (q (w 0x6461f383ed107d 0x9ea1b0c53700e9 0x12521c7c27d150e 0x7241c7869704b6) (w 0xbec2828a368393 0x218a12dc2db05c2 0x113416c83a70a0a 0x118c12d80e90246)))))) (q (q (q (q (q (w 0x28b409280e285f7 0x2a5c01883b5052a 0x6ec0da883d02a2 0x88441f85770a12) (w 0x152c38d40318482 0x1b0c13d87d31516 0x7240188b5f0832 0xbec23186c30442)) (q (w 0xe341c281910d9a 0xf7424681910912 0xd8403a853d043a 0x48c3ac40318196) (w 0x6441d5825b0a0a 0x1d429e821d091a 0xfcc54d4125848a 0x49401841c987ce))) (q (q (w 0x2a8a018c3dd0196 0x67437b80cb9502 0x1fd42b88509024b 0x96e36184e3107e) (w 0xbee41f85710fe9 0xe34018853704b5 0x644244853f070a 0x96e03a821d0a7a)) (q (w 0xfcc48d81970575 0x2e5c28442bb87ce 0xf7c17d893d01a2 0x1d64091880485f7) (w 0x123417d84530a0a 0x14fc1c2838d043a 0x96c0e484890a6e 0xf7403a80310a7a)))) (q (q (q (w 0x2d456440318de2 0x4e42278343084e 0x1ac40778497092a 0xfec36686f10df6) (w 0xe1a03ac56308c6 0x14e437b412396be 0x1b0c37d82ad043b 0xc4212dc6cd0a82)) (q (w 0x1edc10081fd16ae 0x1b0c37d8b5f1502 0x45c2e981cf0a76 0x73e018825b00ea) (w 0x2ddc361832b07e9 0x121c23181cf0246 0x1d41ee83031142 0x1fd203ac6cd0062))) (q (q (w 0x118c29d854111d2 0xc403a83310b2e 0x96e1f682ba839f 0x5442708a151509) (w 0xbf4180838908da 0x96c4d9848b0bca 0xc403a859707ba 0x2c9c4d941cf839e)) (q (w 0x165c1ee819104b7 0x646198803100ea 0x64418d83e704b5 0x10e430d8197056e) (w 0x1d42cb83dd039e 0x40c09541918062 0xcac06c80db0012 0x1e3c0c482491376))))) (q (q (q (q (w 0x2b8450384a503c2 0x23942e484db09be 0x54206cc5970606 0x13f4293850113c6) (w 0x121c570881501b2 0x245c18188a10b2e 0x1d40c88487090a 0x1d6203ac03107ba)) (q (w 0x20a43cb8919021e 0x1d6206cca0101c2 0x2dda02bc91900ae 0x22cc0a888d30562) (w 0x15c2f182fd0602 0xc4231840b0012 0x36e03a83dd048a 0x27dc3cb80570011))) (q (q (w 0x36c25285431052 0x1d41ee80d9048a 0x46c25f87da81b3 0xd341e580c501c2) (w 0x1d406c8005000e 0x6fc19582bc818b 0x15c4fb8a630646 0x121c181840d0eb2)) (q (w 0xf7412281c9018a 0x242a062c0750062 0xac40a840d98602 0x118c5bb823d149a) (w 0x31401880d9048a 0x542062c07507ba 0x15c17e830109aa 0x2a6c1e5840b0012)))) (q (q (q (w 0x21d414640db8b2e 0x129406c8a7d0c36 0x271c1228a9b01b6 0x1d406283dd0b2e) (w 0x27e437d40318062 0x3160148a6080eb 0x1b4a06cc2691649 0x2b4206dc70113aa)) (q (w 0x7c01140e182a6 0x10a4216863c803f 0x43e2a086c28047 0x8ec53b411b9522) (w 0x1f403181428257 0x125c1bf855080c7 0x26640fc4191872a 0x1b1a0cbc1b70216))) (q (q (w 0x26ec27341bf88c6 0x73e0838a5e8393 0x7861ec808f0c69 0x269a11dc17f03dd) (w 0x21c023801302fe 0x4f409d81f303e2 0x18c040401384b2 0x2060c3861e80c7)) (q (w 0xc4a11dc23b02cd 0xa42009c3150026 0x10542e8834f031e 0x2a20c7c439056a) (w 0x4c41f8826501be 0xb7416d804d0266 0xb3a054c103000e 0x90c53840df834a))))))) (q (q (q (q (q (q (w 0x6fe17181be8263 0xa4414681711485 0xc2c093845e847b 0x914252833b1586) (w 0x259447a425b9232 0xade1d8845084cb 0x168c2e682690bd5 0xaee24d872684d3)) (q (w 0xb7215ec38506dd 0x19b429042fb8602 0xcee51485c88637 0x11321a6c95b0ac1) (w 0x1e0c2f5434f8762 0xdbe211849886c3 0x173414a888b1239 0xe3e11a895d02a2))) (q (q (w 0x7ba1d5c79f0d0d 0xddc2c9820102ae 0x189c0d28a1f09f2 0x126c2b5822702af) (w 0x15142e985370dea 0x170c42343b58382 0x21ec2b5834d0442 0x126c3cf86870432)) (q (w 0x14b42f685370dea 0x1b74180853b0d86 0x16842cb86f9076a 0x544379838f0b06) (w 0x12521a6c23512ba 0x14b42f684630046 0x70415182a70c06 0xdcc11a895d02a2)))) (q (q (q (w 0x174426f85a10646 0x14e41c7834d052a 0xc040ab86dc8047 0x14dc37a849b0046) (w 0x15142e9834d0546 0x165c37c81c10de6 0x8d44ae8151071e 0x224442340238a72)) (q (w 0x14dc37a849b0a76 0x1bcc011869b056a 0x165c37c8583046a 0x1bba011c539071e) (w 0xc9405683ff0826 0x131414a84b104fa 0x160c1d385c90b9a 0x1bcc116856b0ade))) (q (q (w 0x55e29c80230d9a 0x99628585e104c9 0x13841c188070625 0xc040a8845b103a) (w 0x13ac13285ed05c6 0xe9c2d181570dba 0x1be401185830ad2 0xc945408a2284cb)) (q (w 0x1bcc29d88a70d86 0x1bc41d886ef0df2 0x160c2b485a104ca 0x99601186f90a72) (w 0x288c00880451601 0x2a044e784f903de 0x14ec47a86c3033a 0x8bc11282650bc6))))) (q (q (q (q (w 0x1bcc2c185a30ad6 0x1b7429c80230d9a 0x189a0abc6f902ae 0x172426284b31502) (w 0x14e401186f302ae 0x2474180824a82af 0x15ec3d88a990146 0x186c2cb81890af2)) (q (w 0x126c0ab41898046 0x13ac25281890df2 0x55e59c85390de6 0x1bda0c4c2070aa5) (w 0x844343424b840e 0x6c60d886c284cb 0x5421a6c41909b1 0x12e42e443838f4a))) (q (q (w 0xed628685d8871f 0x9321eec43b0c35 0xe7424b40a38146 0xfb604485fc87bf) (w 0x2b921f8c2550bf9 0x142c32843f5829e 0xecc2f443f78b06 0x9d456843b385fa)) (q (w 0x2afc4b084d887ff 0x16040278a668817 0x21ec2b0440d85b6 0x115405083ce8827) (w 0x2d9c43b43cf87ce 0x9040a785371402 0x1096033813a8483 0x10c00681a10f51)))) (q (q (q (w 0x68609c813b059a 0x10a620d841f0c79 0x1772216c477092d 0x16142eb442f85d6) (w 0x824106835c8867 0x1172106c3130622 0x1baa1aec45b141e 0x3ec3734453853e)) (q (w 0x8b4167445b8e22 0x17641f0859088db 0x17ea238c2eb085e 0x4dc56382cb05ca) (w 0x9f455e8b088913 0x12263fe84890272 0x38a246c0b10e85 0xd5c53740338066))) (q (q (w 0x9144b184e7063e 0x47c0a140e38472 0x76416e85ed00f6 0xc0403181d103b6) (w 0xedc377407b8472 0x1bc437c86f50de6 0x1b43068402823f 0x76641a813d0272)) (q (w 0x1a821abc2e31521 0xede3868701088a 0x1a7c37f842303b1 0x108e58d8b2083b3) (w 0x29441e883e50b99 0xf94480845c87cb 0x8e412182450846 0x290c06480d1015a)))))) (q (q (q (q (q (w 0x24041b844238506 0x150a25cc537093f 0x13ec2f344bf83ca 0x135622e845f0f9a) (w 0xf4416e850708c1 0x13545358b210bc6 0x177c22b87ee87a3 0x2bbc2f544579642)) (q (w 0xb4c16b84570bda 0x3fc2f643d187a2 0xdc43c182d31126 0x12fc25484c309b6) (w 0x91421184b907a2 0xa0c14380ad0486 0x290c01380d10192 0x125451d840287a3))) (q (q (w 0x115e10387de8847 0x2b41218245093d 0xf44361853f01a2 0x180421443d19486) (w 0x1c4a230c0f51076 0xe5423041d983b2 0x7641fc883b1732 0x76609e806d0272)) (q (w 0x1ccc38b8b7d12a9 0x13140c441d983b2 0x118624c8a2f1732 0x1bbc03683951489) (w 0x4f437b8a270de2 0xedc08f853708c2 0x1ec0ec86ee876f 0x91415f83931626)))) (q (q (q (w 0x324536800b015a 0x8e40a8801b01a2 0xdbc377401b8506 0x27a426e801b0d36) (w 0x32400583b70a72 0x290c068802707a2 0x9140568283050e 0x150408f401b8442)) (q (w 0x88400d86c30a7e 0x9141e88a4301a2 0x1ee1ea83128037 0x7660a589010749) (w 0x1a2c34789c50d11 0x86c09e806b06df 0x14ac1d08560876f 0xd6406e87eb0076))) (q (q (w 0xedc361403b8336 0x172c2c1803b042e 0x7640a884e1046a 0x2b411c82450442) (w 0xa0c00d8003050e 0x35201dc5370a72 0x275a06ac8e50876 0x1b0c05681430032)) (q (w 0xf9451884948033 0xb4c17f8019019a 0x13840a880610832 0x14ec06a855d0ab6) (w 0x258c121801b0006 0x8e414182450076 0x6429781e28033 0x90c06a80610aba))))) (q (q (q (q (w 0x13840a881b30006 0xa0c122803b12c6 0x47a00cc01b0472 0x2b409c80e908ba) (w 0x77403c836e80c3 0x19c03580e905ba 0xf40a1813d0272 0x137c0568061019a)) (q (w 0x160c29b86c309c2 0x214c09f403d8b9a 0x8644cb82dd01d2 0x294458d8af7007a) (w 0x2b411080190b9a 0x13840a881b30006 0xec20586c312c6 0xa0c29d82450472))) (q (q (w 0x271438740198036 0x271435c403b8e26 0xec07786bd007b 0x1adc077870c8077) (w 0x40201dc1390076 0x17442e580d511fe 0x65c0eb81510326 0x9140858657091e)) (q (w 0x6c00182390486 0x2d0c0fc40618506 0x376143801b036e 0x172c080c5830075) (w 0x4044af413f8326 0x374461813f01c6 0x2b4110854103f2 0x6c0db8283050e)))) (q (q (w 0x20cc00c824500c2 0x186361853f015a 0x2a206ec9070a85 0xe9406e80d5090e) (w 0x2a600188c50206 0x27a42a181bb0fdd 0xe141c689b30b82 0x150a080c32108fe)) (q (w 0x17b42e0852513d2 0x35419b81010bd6 0x3740a841018006 0x1840f282390a62) (w 0xdd8032 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,3221610510),(12,9187564019034172579991),(13,9187320822455002652810),(15,1089990971020664967),(17,1139547611097399479),(18,6899911046515666509959),(21,7305586271207541497895),(24,133605495619799),(25,65289410679054060817121415),(26,1117019163707097209),(27,34759827421229969580310534),(28,136354878382214),(29,599233709661055653252748951574),(30,70727916354087589706612764),(39,133605830647955),(42,8966104026351018393747),(43,1094478076094898315),(46,76171477315281164759916679),(48,9187320822455002652718),(49,62870636653080970997645448),(57,1117024664419754118),(58,138555110080629),(59,8929282590301354418349),(61,16912711728),(63,842270998598467723),(64,36271648864101102483046444),(65,1121529913046163637),(66,282266651374322594358569009170),(73,134700644655253),(74,116010826260627),(75,954879131560116373),(81,1089987120515678387),(83,9335146994218279608473),(84,344407132413602357386685797473951608357003),(85,4462655056206179551408873255616652),(97,1139531116342124698),(98,109413756493959),(101,1035927977437028394),(106,9187455941986816770182),(108,76473745663667472048791724),(109,8486466144289054720050),(110,42041886273543582498152947838598144151),(111,481917599077490714),(112,108809485518330779562426408),(113,5111783786803820587637561634480296),(114,8486488680434569994374),(115,1053963273782313099),(126,282277532887434866873424109578),(127,8929291605748087439565),(128,23112771412505331877767273693870970759867593277579),(134,102265051635847),(135,1892398),(136,119859250954395),(137,1094443435035164731),(140,1866202061346350925282251137851418),(141,15503073340),(142,544992183452057647),(143,8929278100446696357938),(144,563012083009683485),(145,136355549462575),(146,1080990366621327407),(148,121508719665298),(149,968375087236817043),(150,66498483964537087903039633),(152,842273747041968275),(162,73450766923757856256327884),(163,13282196227155414196269),(164,222104838832168),(171,139104932995288),(172,544992186337779753),(177,16322417233370934451429382),(178,10847144907794660253719),(179,252556090431459955862663413800),(181,788223404620783751),(187,616564265785070719723181252782),(192,108807751488354105707528262),(196,62129386946607),(199,75264487744112170787610774),(200,7583932464),(202,1135039063196975146),(208,32340979549721143571333138),(213,17531121683048928624328710),(214,8295790288258634224962969708904492),(216,102815948431406),(222,626468692609219500911581560987),(223,995399429887238251),(228,8855486620552029077654),(231,8080516178031825715357),(232,98967926169768),(240,28110587807869520008265734),(262,213313376452625),(266,15906709713),(270,1892464),(282,1121528812863414441),(283,34456525915544701768908806),(285,252556997199629658077849288746),(286,6899911046515867697290),(288,1094507213153018030),(291,102266997989527),(293,16106528815),(299,112434676557185976996888658),(301,22199165617246654666786440789149271699044072308875),(306,9664602161),(307,139102986346675),(308,1139547609688113333),(310,8966153571994233585811),(312,103366643605651),(322,626472924366146514227314466984),(327,1121514516997619865),(342,66528037232687),(347,517963990765748250),(349,9150638968851158327395),(350,121510666264714),(354,2250768515762013560846),(380,37478951172067865624117276),(381,1139513521673158810),(386,139100905865373),(388,75264635376620353927921863),(397,14315231909132372639788),(405,968386083560824967),(408,121510666248348),(411,14564253847),(412,73148498570861897797746822),(413,9187577553474769576146),(421,1094495120404390089),(422,1121528813870055513),(423,517964540790104090),(425,1094502817254269082),(426,9187577558973266985127),(427,12684501039),(429,128103306305670),(430,8117553796211801292946),(432,1139544860841803964),(433,58829979664395),(440,73148646149317537614151818),(446,972895730502393991),(448,120410617782426),(449,842274846687953050),(451,16106586159),(453,623997044361407791257462661287),(455,9187577554025263595719),(456,16107552824),(466,9334894775043940892811),(468,136351656902704),(469,9664135215),(473,1139540460647653546),(474,563013732679901244),(477,972895727079022663),(478,9335146978823103701131),(481,118211795427475),(487,121510397894811),(490,16912711741),(491,63228025888797),(493,112434676557185976996626482),(494,9335174031208602861721),(495,7584055313),(497,1094498968359362743),(500,9298262528113656627335),(502,34456525915544702910005271),(504,34456636623030742931537938),(506,9335174029561348718773),(507,9039972015757404725309),(508,8389353552),(511,7301964596777753263759890567290920),(518,601707171555927807610074914994),(521,8892393620597640659089),(526,36573289955642605348159528),(529,986372986695770134),(530,1171482),(532,224306345467980),(534,8389263389),(535,68726725247035),(537,563016481593196636),(539,119311441690777),(541,136903761952921),(543,626472924476808980763803721880),(544,4575337528514627559512),(546,6107619353),(547,12215058480),(549,37783396488482840803500079),(551,6107537434),(553,1116994966062047287),(555,563012083009585199),(557,1080983769819512859),(566,517946396431958042),(568,112434713450673575331061812),(570,1842005785652297757),(580,17833685179344263221166086),(582,50031738937369),(590,2515315931222764106895402796941352),(592,1010195344037820853437998628902),(607,131957100691503),(615,5838921742),(632,3948049129371794194446),(641,15906463915),(654,33853944816841031007174696),(655,2515318406498379772374779905572936),(657,1139544862318485724),(665,1080994218401956011),(666,1135039063399309484),(677,66528037503032),(687,544997684567400496),(690,4612203982967640916019),(691,4243233067748024541226),(713,37480832969660159670714408),(714,162181455118376),(717,846779546028318867),(718,1139544311555875029),(723,9335169527061702738093),(724,10469744731),(725,1094498968963309715),(760,9335151509361906786461),(761,213856219643910),(762,563016481592983602),(763,216055242899462),(764,218254266155014),(765,213308745809960),(767,222652312666118),(768,224851335921670),(769,224853617901608),(775,8120508433),(776,216057524879400),(778,220455571390504),(779,222654258888719),(780,3187015),(781,1139547611231617208),(782,1139547611231649980),(784,3186987),(787,1974318),(788,3186995),(794,3099395317538511470598),(795,3219787),(796,218258695880776),(797,222656742391880),(798,224306009833544),(799,3285329),(801,3318087),(803,3318091),(805,3318099),(811,6936818045462168944774),(812,3691323409),(813,37480131907821365445066780),(815,3959881757),(816,76473745663672971553325268),(826,544997684567400495),(831,36573880323514957748928556),(833,9298001285247925452954),(838,131951059410991),(867,563012083009683516),(868,9150639005139001606187),(871,1117010367546597430),(879,1117010367815032890),(923,1094495120471548102),(924,9335174031760506552529),(929,6107389974),(930,1117012566838542358),(932,544999334170386520),(934,3099395317540793450536),(935,73450729886136376067539078),(937,1094495670428688586),(938,463901001410535466),(939,37480722275684918531293224),(940,1094478076094898346),(941,7583760431),(942,1080949679992578107),(943,101167351095319),(945,6107389966),(947,66528037437488),(948,1094477525801844870),(949,66524144877606),(952,9003105606937009922230),(953,9335151508261589835914),(954,8389091384),(955,1121523864993988761),(956,1139547611231568050),(957,1139513522008596634),(958,120407060603014),(959,707150362641645626),(960,102814874558598),(961,139103053766856),(962,1121530462063755417),(963,1121496924475826326),(964,213310893555784),(965,842267148361449518),(966,66528037167129),(967,1139547611231699122),(968,1139547611231748312),(969,8389001245),(971,136355885326525),(972,1035930179346415643),(973,842274297670213779),(974,481918149437284378),(977,1053962723422060682),(979,15436898479),(980,1918659564040838266886),(981,32340684347767820887670790),(982,481917598876090382),(983,1117021357562339383),(984,1139547609419391129),(985,563016481593065532),(986,463924642386993199),(987,8120623152),(988,544997684231733304),(989,9335043356444288893010),(991,1139531660124684344),(992,1139531116342493384),(993,986406529451647123),(994,1117027414004408500),(996,9335169527061367455956),(997,517946946456313882),(1002,16106790929),(1003,34457559077345613054541842),(1004,138546586230899),(1005,1035946125889290374),(1006,1094495120404332698),(1007,563012083009585200),(1008,118211594215559),(1009,995413729243398294),(1011,118211594494102),(1012,563016481593032760),(1014,100615380688935),(1015,1090000867967975594),(1018,9187577558973267247304),(1021,1859759),(1022,17833685210871661313736710),(1023,1135043461982617789),(1024,100616656593031),(1025,1094477526070509718),(1026,1094477526070542490),(1029,1121530462131003561),(1030,1094495120471548054),(1031,1139539913039519898),(1033,133605831188693),(1035,8154384215269987958920),(1037,68725584314442),(1038,1053963273782313164),(1039,130304812941480),(1042,563012083009732682),(1044,1099011914909311159),(1045,62129655570505),(1046,8966176068551893532811),(1047,1810520),(1048,117653650423830),(1050,8389328925),(1053,8389353560),(1055,1035946675981140168),(1056,118761685926023),(1057,1121530462130856089),(1059,8486331036855090659496),(1060,5838921754),(1061,544997684231815238),(1063,1121529913046130869),(1065,9664061455),(1066,1139547611231781084),(1071,1121529911972389045),(1072,1058466873409683661),(1073,9298276039463033012434),(1074,986403780672577675),(1076,1135043460169924701),(1077,3959832605),(1078,133605831123122),(1079,9335151511563212128460),(1080,224855966466058),(1081,224858516987944),(1082,119861331779735),(1083,8633923006042299809964),(1084,1053937981860438159),(1085,132505379938449),(1086,1450044),(1087,1139531665762771132),(1088,8486331036855090684078),(1090,1040449725516931207),(1091,1237018),(1092,1139544860908806301),(1093,1548344),(1094,134697892724818),(1095,37783101318056363772248104),(1096,98414076256354),(1097,76473745650166570851860680),(1098,9335174027361318961352),(1099,10402586679),(1101,8389091376),(1102,68725584314397),(1104,139103053611165),(1105,13429788193594314154028),(1106,563013732679901276),(1107,8929206035155875692742),(1108,4243233079294842822703),(1111,56524071293056340049674378),(1113,1099011915244781735),(1115,1058466873409495179),(1118,986391685037965469),(1120,8929066404873044705419),(1122,1058449279075721355),(1123,8929215044004330766538),(1124,68727597662268),(1125,8929264583050610270409),(1126,118761684885527),(1128,73148646153823890047664332),(1129,1094477526137757862),(1130,121510733349021),(1131,1712220),(1132,32038452888361113923944458),(1134,522480784196984851),(1135,1139544862318362829),(1136,8929061901822569136274),(1138,136903762043084),(1139,1040450275608289415),(1140,1777756),(1141,75264155639668449299849369),(1142,1094495670428213395),(1143,1139539913106481325),(1144,1139547609687875765),(1145,9335110971468977643707),(1146,8929070911221921120426),(1147,7674638247921580048399),(1148,17531343052985563827470346),(1152,1269782),(1153,1139539913106366621),(1154,1121523865061089449),(1157,8966176069101918019757),(1159,8892393620597372199057),(1160,139104597278893),(1161,130306826453197),(1162,9335174031209609765079),(1164,1094478076094898330),(1167,76473745663681217957617864),(1168,842273747646120104),(1169,9335174029561080512725),(1170,1139547611365736648),(1171,1121523865060548665),(1172,986399382491603098),(1173,12027736551604970209352),(1174,257522661627163368079881732167),(1176,224857711607857),(1177,282268465021333457680875208744),(1178,36272091640008665385730100),(1179,47832514355238),(1180,309521281802277595749064212552),(1181,8966176086144348250251),(1183,1121529913046376658),(1184,50033618018359),(1185,851282596369686674),(1186,1135024762164027481),(1187,98414009008210),(1189,1089990971155439762),(1190,9335169527061703000269),(1191,1121530463137489065),(1192,100616455241785),(1193,626472622208523650349258932396),(1194,517963990832963606),(1195,517963990832963654),(1198,1139547609419407541),(1199,9335151511563211866289),(1201,9298280542513306992820),(1203,32038674276311596202786826),(1204,6973711533054328791094),(1206,8120664089),(1207,224854087524358),(1208,8389599285),(1209,8389361717),(1210,213308745850927),(1211,222657211752454),(1212,6107627549),(1213,3959857177),(1214,222104838873135),(1215,102816485294234),(1216,133605831155925),(1217,981904030141407378),(1221,1139531116342476954),(1222,1094495120403939478),(1225,1121523865061097589),(1226,1103514961828012178),(1229,8486484144393913065499),(1230,8966135548799832473746),(1231,563013732276863021),(1233,1094498968963571890),(1234,1094498968963571893),(1236,73450582456316567458594962),(1237,68727060520977),(1238,1040432681274695830),(1240,31131758528153741401669642),(1242,164380478373928),(1243,517946396499173414),(1244,62126098341913),(1246,563016481593163832),(1248,8634058074443668545626),(1250,522480785875066930),(1251,9335174031210079281335),(1252,16912711768),(1253,16913211548),(1254,14630756440),(1255,463901001343385614),(1256,48384350765111),(1257,12483526683),(1259,9664061462),(1260,62129655578671),(1261,68723436568618),(1262,133055739748507),(1263,9335169527061367193780),(1264,824256600088977543),(1266,995415378779332754),(1271,134156727500975),(1274,8966153565944704819334),(1275,968374537145409671),(1277,1697181528371671154694),(1278,9187518998431128805529),(1280,1974499),(1281,1139547611231781052),(1282,8486321992267675230262),(1283,9335151511563211866284),(1284,1139513522210095274),(1286,6494042137350181625991),(1288,74962293209714411527602344),(1289,1139547610761617589),(1291,132503232192657),(1292,990912328639144093),(1293,563012083009781840),(1294,1139544860908757149),(1296,139100838273117),(1297,517972787932479526),(1298,136353804386393),(1301,8929061902373466005673),(1303,1044952773643403353),(1306,119311374590104),(1307,9298276039463032750258),(1308,73146875099735434166681735),(1311,517972787999858726),(1313,842273747645841542),(1315,9150639029324163661929),(1318,968375087236792473),(1319,1139543211641249949),(1322,544999334170386488),(1323,1099011914909573335),(1324,1094495120471548039),(1325,990912328102273181),(1326,1058466323049701515),(1329,1094477526137757831),(1332,5132063722038993922395282962063532),(1334,101167351849095),(1337,626472622208523650349258932401),(1338,120410617364555),(1340,968375087236694151),(1341,517946396499173398),(1343,1094495120404078731),(1344,126456051392551),(1345,828762948898177171),(1346,1139547611231748280),(1348,463901001410535438),(1349,9150620988537844391975),(1350,1094502817254269129),(1351,151044402599570505968350543878),(1352,7583793199),(1353,4026982425),(1354,265742617134940179),(1355,118207768879242),(1358,124806113878154),(1359,3154329617),(1361,62125561430054),(1362,222659493994568),(1364,90068884532268669761585190),(1365,224308761436232),(1366,36272091640024608841080881),(1367,1040432681274515591),(1368,6863017558368784269427),(1373,37783396483989686670753832),(1374,213858971246598),(1376,563012083009732650),(1377,8966135553199758000274),(1378,792729753094307879),(1379,213858702778378),(1381,1515580),(1382,4169342507562110976049),(1383,68727060521007),(1384,108807751488354105707266086),(1385,2029367053930761338907),(1386,2176950012070290743302),(1387,481918149437308975),(1388,950361788171845811),(1389,1918673077040220094479),(1392,9335174031207529119901),(1393,9335174029561348661427),(1395,123314861323729655803740198),(1396,297139463151911136130586968102),(1397,103916131229862),(1398,234214121812410383),(1400,7583793169),(1401,12214525966),(1402,16643727447),(1404,1450040),(1405,68727597654103),(1413,98412129615927),(1414,626472924366146531820909822121),(1415,4026916881),(1416,824242854582960266),(1417,16107307089),(1418,1824007880018452495),(1419,16643465271),(1420,1810649),(1422,8120926295),(1423,14630756445),(1424,9187577548526832779416),(1425,50583642497083),(1426,9335174031209408135340),(1429,16107675695),(1430,1139543211641364653),(1431,8120664119),(1434,16911917104),(1435,10469482555),(1436,1974378),(1438,16926990850667038309138442),(1441,1548465),(1442,120409073868934),(1443,563001085544341544),(1444,9187528003982458257580),(1445,75263159371343042257780872),(1446,1777744),(1447,131949784424495),(1448,824251650810200202),(1450,5838684179),(1452,3691380777),(1455,16644489273),(1456,1121530463137374361),(1460,12214525975),(1461,8855491099955487432747),(1467,16644243548),(1469,16912711773),(1470,1135024764043100249),(1472,138554573144173),(1473,1135039063196926012),(1474,8965959893569615552647),(1475,9298276039463033053394),(1477,9298212957725321977899),(1479,599232500034174211926862971030),(1481,14631256091),(1482,14631256086),(1485,963856092365529116),(1488,20771540473459218341595872759017537576),(1496,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559980,get4 s2559980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7426d810b0075 0x88406e85330646 0x17342d08583015a 0x79405481010ba2) (w 0xa1c00d801900c2 0xee14182450486 0xec47785251691 0x17342d085d10bda)) (q (w 0x79411c80a90202 0xa1c00d801900c2 0xee14182450486 0xb7406ec0e9110d) (w 0xc8c40b89d6827f 0xe940c984e50332 0xec09f805305ae 0x4042e685d10b42))) (q (q (w 0x2b412182450152 0x794141801b050e 0x150a01dc01900c2 0x6403081e509ba) (w 0xec11c828312c6 0x6cc09f4053848a 0x6c11c805302a2 0x1f4346807a80a7)) (q (w 0x14f407181930332 0x16402587ef042a 0x6ec46282dd00a2 0x91401d896300a6) (w 0x184141801b0472 0x640308b2b0032 0x6e2348b228033 0xe0a01dc3450101)))) (q (q (q (w 0x1d7c16540518316 0x6414840538272 0x103422a803080b3 0xc0429685ed1232) (w 0x186122886d07c6 0x7442b0887b0755 0x21b4361875903aa 0x28dc2bd85c3052a)) (q (w 0x211c1208a0100c2 0x14e429d82450296 0xbfc5bd85da80f7 0x18437e807b05c6) (w 0x914500857b0b06 0x2d1421186ee80c3 0x2b443a8409145e 0x298c14684e1046a))) (q (q (w 0xc444b682950df6 0x54429b887705c6 0xf8c29d824100c2 0x1ee06b82451402) (w 0x16c343825b00f1 0x20145878879009a 0x24561818d0216 0x200452688d31102)) (q (w 0xb8c03d869b0562 0x9b4030887702a2 0x14e450086c30482 0x13612285370a76) (w 0x9e01480271005 0x9c2010c0211709 0x14202dc13103a6 0xf8a028c80503a6))))) (q (q (q (q (w 0x4c404e805b153a 0x14448c4007800e 0x146122828d0526 0x13c3fd84c10e9d) (w 0x14003829300a2 0xb8c1874007848a 0x141437b8759040e 0x1fec26086c3094a)) (q (w 0xa4c1468295009a 0x14242a1405b848a 0x171420a8ac308b2 0xb5418081df00ba) (w 0x9c1f18051000e 0x15ec135815102ea 0x914149828d0316 0x9c4858542804f))) (q (q (w 0xa4c0c5817502a2 0x914146857b04d6 0x1bf444e86b0804f 0x42c02ec3010de2) (w 0x240a880570206 0x144003804d004e 0xf8c1d382930316 0xa3402d857b04d6)) (q (w 0x2d1402e4027848a 0x5c43ac81510f02 0xe9c135802703ee 0x62c02d83e30af6) (w 0x914149828d00a2 0xbfc4808682804f 0x2b40a78301048a 0x27bc459817880b7)))) (q (q (q (w 0x1760a6826f15d6 0x150a030c0dd004d 0x2014004882d036e 0x186026800700c2) (w 0x5bc4698295061d 0x1b0c37b8151040e 0x91402e80610a82 0x134013805b05c6)) (q (w 0x1345658a62809b 0x37448c404d85c6 0xd82013c027009a 0xa2a026c31f0b42) (w 0x104c345405980b2 0x16e10382050e46 0x17618f83bf1315 0x3240b682b10511))) (q (q (w 0xc8c472837c80c3 0x5b4159805880f3 0x20618188bc80f7 0x2ec2054c5970af1) (w 0x11fc4a640dd800a 0x39600280e481c7 0xcaa07fc38d01fd 0xda40de4101863a)) (q (w 0x16e0fd805a8207 0xa4426183371209 0x4c626e816f0566 0xa1201ac5af0069) (w 0x3340c7413f855e 0x5be21c8a588287 0x1fa0bac4dd0949 0xbb44cf407f8216)))))) (q (q (q (q (q (w 0x62e0b486c282f3 0x12645be842d1735 0x63e5878684831b 0x9f20c9c5990611) (w 0x12c09a41978162 0x1a6a025c1150222 0x2c4c24c411192da 0x4d603d8150822b)) (q (w 0x6661e582490b01 0x8da0cdcb4f0df9 0xa0413f81b384a6 0x74e58f86fc837b) (w 0x75630e881f10a9 0x1cb20ecc4530d95 0x1bea0eec6d7053e 0x78e5af86f314aa))) (q (q (w 0x7de30e81df10a9 0x1dd210ac2971261 0x123434d4217853e 0x8d637886cd0dba) (w 0xc5211bc5a90de1 0x1e3437d42418422 0x2872121c6f70d36 0x12c097425b8b3e)) (q (w 0x4be30c86648097 0x1de2136c0bf0da5 0x1b3204fc0a1013e 0x70c46c427193a2) (w 0xa0e16582c9008e 0x1bba08cc3430231 0xa1620c842114b2 0x4e2143ca030df1)))) (q (q (q (w 0x24b4258428996d2 0xac600289f48517 0x2a5211bc2370929 0xdec27940b98172) (w 0x5fc25942ed86ea 0x36430d4309830e 0x1dc42e640d98c3a 0x1b9424d86e2861f)) (q (w 0xcde50286d48657 0x135a1a2c1a50ea9 0x18940d743598cd6 0xdbe0fb80d886c3) (w 0xdd62cb83dd1641 0x11421bec4210931 0x4a1c1c3b101f6 0x1ada035c20500d6))) (q (q (w 0x482102c72105ee 0x1451c412188ee 0x28404e80508743 0x14612283e31586) (w 0x2761c4838d0ac1 0x226c24b8549085d 0xede24d8ac08757 0x21021dfc2070ecd)) (q (w 0x10643dc43d1970e 0xaa42db8ba087bb 0x3241d043e3854a 0x102e21583e287cb) (w 0xc7c21883c1107d 0x15ec1e58942881b 0xf2e30e85970152 0x103a1c7c38f081d))))) (q (q (q (q (w 0x64e47283230326 0x103e498867d08e1 0x104e2a48abb0931 0xaa218c97b15a9) (w 0x120c52d402b864a 0x804153831488a7 0x4e4045845088b3 0x464188445181ea)) (q (w 0x10b623b8835085a 0x17b2230c37b0ead 0xb0c13e44718a06 0x121e058813908ef) (w 0x1efa1bdc37b1269 0x6740fc448f88c6 0xed412e8310893f 0x1d3212ec93110e6))) (q (q (w 0x71c1a1842704be 0x12e618885bf0b76 0x2a9431d84270929 0x8241cd83970292) (w 0xd2104c9710c1e 0xc420b9c17102e6 0xb721cbc13908ee 0xd7c0ce845f037e)) (q (w 0x6fe286882509ea 0x18e411483af0add 0x164c336866f0be6 0x72c0c285470a42) (w 0x7bc1a080450022 0x13e41bb8a3f03ea 0x16141da42298936 0x91e12385d08737)))) (q (q (q (w 0xebe23284670f11 0x120423e88e50289 0x11de4d186f888cf 0x281a089c1130df1) (w 0x160437c448194d2 0x130e3fe82c88983 0x203a26ac7790df1 0x239458641038206)) (q (w 0xac615886f889af 0x136616585650899 0x1c8a271c1cb0a39 0xa5c14144e5948e) (w 0x1be2273c183045a 0x158c12743c7878e 0x128e25186f8849f 0x12a2276c7690df1))) (q (q (w 0x158c12644a98ac6 0xf4e2b183d2849b 0x1be2277c5970df1 0xf1437c43c18782) (w 0xf361e686f8878b 0x1be2279c5750df1 0x92437c4245848a 0x13ee3ee86f88493)) (q (w 0x1f12253c563094d 0x218c37c44fd8ac6 0x140e42a86f88a03 0x1f22282c85f0df1) (w 0x158c45345078ac6 0x14862ce86f88a13 0x1be2053c0a70df1 0x21b437c45299026))))))) (q (q (q (q (q (q (w 0x14ce2b188ca8a5f 0x23422a1c7370df1 0x245437c45578ac6 0x156e2b188c68ab3) (w 0x1be22aec91f0df1 0x23b437c45659302 0x15ce4d486f88ae3 0x23822bac9a50df1)) (q (w 0x271c37c45778ac6 0x20e04186f88af3 0x27722bdc5631181 0x1e3c37c457d8ac6) (w 0x16064f786f88aff 0x1be22c7ca590df1 0x158c2d3459194ae 0x166641486f88b2f))) (q (q (w 0xfa22cec7590df1 0x158c4ef43e98ac6 0x169e2b189528b3f 0x1be22d4c56314e5) (w 0x267437c45b1950a 0x16de53f86f88b6b 0x1be21a9c3530df1 0x263437c434b8696)) (q (w 0x173e2b187ee8b7f 0x1be22eeca8d0df1 0x187437c45df909e 0x17f657086f88bcb) (w 0x23d21c5c5630715 0x158c5c746078ac6 0x10fe21f86f88c17 0x1be2306c5631455)))) (q (q (q (w 0x158c07f45ab8b56 0x38e2b180e281ff 0xce200fc563003d 0xef437c43398ac6) (w 0x15602a86f8877b 0x1be203bc56300ed 0xc437c404f809e 0x183e3a986f88063)) (q (w 0x1be202bc0570df1 0x158c03a4145828a 0xdc62b1837080eb 0x1be2309c6610df1) (w 0x1e4437c40a98152 0x18762b189948c37 0x47a013c0270df1 0x158c4a5411f8ac6))) (q (q (w 0x5be0b786f88c3f 0x1be2003c0070df1 0x24fc37c40218042 0x7de0fb86f88c5f) (w 0x1be206cc0d90df1 0x2c9437c409f813e 0x96e12d86f88c63 0x1be20eac1d50df1)) (q (w 0x66437c4285850a 0xf2e1e586f88333 0x1be21bac3750df1 0x158c1d041938326) (w 0xf962b183e48743 0x1be21b7c36f0df1 0x203437c46339276 0x28e2b180a28c73))))) (q (q (q (q (w 0x1be2187c30f0df1 0x103437c43d187a2 0x14602886f8881b 0x1202233c4670df1) (w 0x1d7437344818ac6 0x12ee25d85d08ac7 0x192615a89fd0285 0x13d2327c3c70f45)) (q (w 0x1bcc37a86518936 0x198621087148cab 0x153a331c4c7147d 0x4fa01dc5510076) (w 0x22a4365413f829a 0x2b320a6c6e50dc6 0x14c42f845518732 0x19be11680de8cdb))) (q (q (w 0x3e409d8045056d 0x125419e83af0be6 0x255405b80bd0932 0x19c61b4860e856f) (w 0x10a4189865908e9 0x125421086bf0d22 0x196658e86fa88eb 0xea233dc4630dde)) (q (w 0xb7408580090202 0x1e5c2da81fb03a2 0x164423b809b0ac2 0xf1c3f185dd0696) (w 0x9cc3c18a010cf6 0x11fc296814b029e 0xb8c58b831083a3 0x74629681d10bda)))) (q (q (q (w 0x225426f87390ac1 0x13bc143847f03ae 0x74629681d103ee 0xd2e23188e902ad) (w 0x262a1d1c3a3121d 0x1f2c2b680e9074e 0x14ec361814d045a 0x160c13984c509be)) (q (w 0xb8c48885390a6e 0xd2c596852d0bda 0x2b5c02d414d83a2 0x1b0c0c7822d0626) (w 0x5342b0887b0a76 0xb8c0eb85a10a6e 0xd2c2f68b2d1222 0xc4202dc1d10a5a))) (q (q (w 0x47438c414d83b2 0x8b41648ad70d92 0x14ec29b86c3029a 0x165c18082e304e6) (w 0x16e29c81d100b6 0x4760a783010b3d 0x293a0c7c4df0745 0x63e296818f1142)) (q (w 0x15820e8c34b149d 0x16ec57c84c511ae 0x160c2f68463053e 0x1bec29683070bd2) (w 0xba43e541d183a2 0x19ac1ff83da8593 0xa6c30a86030cf2 0x8045744307852e)))))) (q (q (q (q (q (w 0x14ec361815d0697 0xc1c0e08545062a 0x17a42c1856b044a 0x174c2a286dd0602) (w 0x1bd21d1c52d0382 0x14dc2d783a30936 0x4740ec888a8747 0x1bca08ec52d0b2e)) (q (w 0x476139811d0746 0xb264cd82c90d6d 0x3c429b89c1060d 0xba432f87cb053e) (w 0xb240e085d30a8a 0xe8e02d81d1023a 0xf21d4c49b0d71 0x14b42f485830a6e))) (q (q (w 0xa7c1d48306807b 0xf417183110a6e 0x47411682c90746 0x7440e085d30a8a) (w 0x1c5201ec53900b6 0xc3a078c6bf01e2 0x47650084950832 0xb260fb846309de)) (q (w 0x9cc1648b2f01e1 0xafc01e81d100b6 0x1e743d7831081e3 0x3c429d86c30a6e) (w 0x13bc15f811c81e3 0x9cc07881f708c6 0x21f404e40f1807a 0xcc429484e90916)))) (q (q (q (w 0x274596814c813b 0x52c13985391402 0x3c401e81d100b6 0xc423a86ee813b) (w 0xa1c18082c881e3 0xf42968273013a 0x118c0e080f0813b 0x284410c81fb06e6)) (q (w 0x17a41f9848b0712 0x17b402d83310296 0x274171828703a2 0x9ea01ec03d0a5a) (w 0x16fa04ec27d02ca 0x15cc23b804f0136 0x26e1d8892a809f 0x17ba078c5c509f9))) (q (q (w 0xa54029411d88c6 0xa7c210854a80a7 0x59606883a0829b 0x4ca0e8c551092d) (w 0x1d6c3734097812e 0x86614a875a8267 0xe5a164c9450e69 0xf845564331853e)) (q (w 0xed436383110626 0xabc01280588713 0x9e418a4025829e 0x1dd4273889a829f) (w 0x7144b343a385d6 0xfce23d88928753 0x13bc1b788df11c9 0x4d6012813487ff))))) (q (q (q (q (w 0xffa23ac4911039 0x12142f743ff8062 0x84c50643ef87de 0x12c41dd856e8427) (w 0x6ec0da88ae8777 0x100e0f0840288f7 0xa0449b80410365 0x16c20d9c849099e)) (q (w 0x184a0bac43f02ea 0x83c5ac443f8aca 0x81c1008592890b 0x7ac0d9448b8396) (w 0x2fc09e831500de 0x4f458a813889bf 0x12c419f85b889d3 0xdf437d433f899a))) (q (q (w 0x14e0298310899b 0x13f60a889211411 0xac2296c5630621 0x9dc16540998132) (w 0x158c37381390a5a 0xc440c189328a5b 0x19ac26945638626 0x1eb457681ee8acb)) (q (w 0xa740588a7a8ae7 0x16d624d87228b27 0x3c22e2c0c70821 0xb1418940f184d6) (w 0xa02162c13b04d7 0xf1c22e45dd845e 0x17be0cc804e8bd3 0xc5417a82a90bf5)))) (q (q (q (w 0x47a309c9710626 0x2b43f646158442 0x21c17289b08cf3 0x19e633c80df15ae) (w 0x19ee16582770271 0x1942340c2b91695 0x11244a342298452 0xbdc21683128893)) (q (w 0x8b4150819685ef 0xa8656383ae832f 0x125c18881190625 0x27ea08cc0ef092a) (w 0xb8c597442d808a 0x1a16103821c8d07 0xeba344c0af0bfd 0x17dc320468b8be6))) (q (q (w 0x190621c87b08bef 0x19c21b5c36b1251 0x1294280467191aa 0x1a363f383228a03) (w 0xdba347c0a107a5 0x7e436146918872 0xc8c050812c83f3 0x31c05283c30822)) (q (w 0x29615a88ea8143 0x31e14a87770d35 0x4a096c5250a05 0x233422643c3840e) (w 0xcf424c45038272 0x11cc5558429080a 0x3c0088a228d27 0x11c02484f88d2b)))))))) (q (q (q (q (q (q (q (w 0x1a6611682808d2f 0xe9234ec97712f9 0x136c3c143a58216 0x14a34fc36f0c36) (w 0x123c24a46a185d6 0x8ee173823a891f 0x255a353c53f0d85 0xde420142b7856e)) (q (w 0x125419e80110082 0x12642028139027a 0xf161e2862e8807 0xeba202c01113f5) (w 0x255c19e809b0c32 0x17ca04dc4950932 0x2da4201461986c6 0x29ec18684e68c5f))) (q (q (w 0x1bec210840289cf 0x1abe1448af3026e 0x1a62266c4cd0ddd 0x1abc3774699817e) (w 0x2dc05e86188d5f 0x1c9c1d88b23075e 0x108436f86610e8a 0x12621d7c6ef083e)) (q (w 0x250437646198732 0xe8a359c7170db6 0x108422046b5959e 0x1b4c22086d88d6f) (w 0x1af617583888d73 0x1bea362cb5f0621 0x1b3437e86dd042e 0x2762ca809c8d93)))) (q (q (q (w 0x12222cac2eb0f95 0x2ec173817d0352 0x1f2c3db846d136e 0x1b345af87430ec6) (w 0x1b745c986fb0dea 0x7643f486ec8353 0xd9c22846df8dd6 0xa9411d4367834a)) (q (w 0x81c3ad8a91034a 0x1b0c37b86fb0dea 0x9cc255853d0a82 0x74c1d586fc8477) (w 0x8ec36e44518dee 0xfac025423b8a72 0x104429980a107a6 0x1a4150404b8282))) (q (q (w 0x12c343813b07be 0x10ac05685331142 0x2cdc37786fd0832 0x152c13e869b05c6) (w 0x65c3e5814d0b2a 0x1bec3668b5f045a 0x8ec36e80fb0dee 0xb8c02540698a72)) (q (w 0x1a603486f08097 0x286108839d0ecd 0x59c32383670c2d 0xa9415482e70292) (w 0x1d6c548820700da 0x1d8c2a0844f0d86 0x12ac37d86dd1726 0x27ea0a0c6f104e6))))) (q (q (q (q (w 0x2d43eb86f506c6 0x113c120800d0a7a 0x109c36e87630e86 0x2d7c0a6854b0856) (w 0x2e4c37d86cd0246 0x14e4034821d0282 0xf9434d40698de2 0x22c2c388dc8283)) (q (w 0x2af42f9863d0272 0x1b417385fb0c06 0xaa41ca839900de 0xefc1e18a91054a) (w 0x83c04e41678eb6 0xcc204ec2e705ca 0x59c37b4197817e 0x1b0c37d86dd0423))) (q (q (w 0x2cba10ec5390a82 0xbcc56d409d813a 0x37a150c3130026 0x1f04074835f0ace) (w 0xbce1d381a51316 0x3b4174867b0cbd 0x10bc1bd85da85d3 0x180a198c2eb092e)) (q (w 0x11cc349893502f2 0x108c20f841b0662 0xe5c074829b052e 0x22198c0bf0272) (w 0x120c2b8836781ce 0x8ec364437b878e 0xefe2df86ee873b 0xcd42a5837b0a59)))) (q (q (q (w 0x16fc20b841901d2 0xf1c1cb80ad0c72 0x1b3219ac6cd053e 0x1b7419a86ef032e) (w 0x8ec37d821d00d2 0x1a61ce853d0a72 0x65e09c80e90845 0x2af44ba421d8842)) (q (w 0x9ae09d826b0477 0x1b6a19acacf0df9 0x1e721bdcb2f0736 0x59401a439d966e) (w 0xe41d0860a87a7 0x15da1f2c4150822 0xe4002861f0fc2 0xf965ca80ad07ca))) (q (q (w 0xfae20187430cc1 0x255c036833d0d15 0x1bc424c84950ec6 0xe41d086c3085f) (w 0x2dc05e80ad075e 0x14dc03486ef07d6 0x1b74366806907ca 0x1bd44e9839c8073)) (q (w 0x14dc36e8627073b 0x126c3dd86508743 0xe9c37a86f3034a 0x120c29d86c3103a) (w 0x38c29b86dd0742 0x1bc201cc0690072 0x1c7a0d4c2730352 0xc4459787af0936)))))) (q (q (q (q (q (w 0x15b42c185eb05c6 0xe8640e83a70ade 0xba41d084830d61 0x6a407186dd045a) (w 0xe603480390a6e 0x1b0a071c49f0d85 0xadc37841a9958a 0x1b321d0c6ef0842)) (q (w 0x84436183a107a6 0x84603480390df6 0x4ec2368067093d 0x1dac0fd81531726) (w 0x48c36186fb0f6e 0xe41088273045a 0x2cc0a042118dba 0xf4c37784210806))) (q (q (w 0x154428f4141806a 0xb94213842b03a2 0x2d7c3db8b2f0a96 0x1b0c0a086f30d9a) (w 0x13ac2e986f702ce 0x1a436e80390df6 0x45c2c3865a8283 0xde41cc86f30e92)) (q (w 0x19641be8421021a 0x1b0c1e986ef06e2 0x1b7437d86f702ce 0x174c0398003000a) (w 0x110c01c80690282 0x126c1dd41678422 0x1bbc05684190dea 0xa7c0a6827d0a96)))) (q (q (q (w 0x1bcc26386cd045a 0x59c36e86fb0dee 0xe603480390282 0x1edc14f82ad0139) (w 0x27638d86d3045a 0x138a0a0c1fb093d 0x176c2ec82a908e6 0xbac3ba889b12e2)) (q (w 0x1bec37e8075029b 0xe436e854509d6 0x10ac1f185ba82cf 0x131c2c28749084e) (w 0x1bac37386ed0dc6 0xf4c2a484cc83a3 0x226c56786c30bb2 0x1bec2c282eb0dee))) (q (q (w 0x59c03481d10dfa 0x102c3a442118072 0xc4404e846f03ba 0x8442c282eb1192) (w 0x1a40e886fd0df6 0xe7a04ec1670072 0x10cc24b85130412 0x18a431f8aa50c26)) (q (w 0x125a0b3c62b0c5a 0x2d1c213867f05da 0x56436f85bb05ea 0x8cc139829f165e) (w 0xcfc2b5809102ce 0x16142b4854512e2 0x1bb4371832b03a2 0x1bf20b3c6eb0dca))))) (q (q (q (q (w 0x26c42b941d18072 0x1b0c56a879c8413 0x17640e5814d0a76 0x226c18882a50552) (w 0xbac2a280350016 0x1b4c19f874c8423 0xa941548179066e 0x534239846f053e)) (q (w 0x161417588c90622 0x74437d85850422 0xe404e81670a8a 0x20ac555414d80d2) (w 0x1cb4363825d0a1a 0x1c8a0bcc71f0e4e 0x126c19f41d18826 0x7441cd871b0e9a))) (q (q (w 0x1764239846f0396 0x5e42c289711192 0xbac44d87750306 0x1a40b3814d0dfa) (w 0x13e201cc09d0072 0xf6c16084f51146 0xb9c30186730cfa 0x5f451f409d85ca)) (q (w 0xc4418a809d030a 0x1142ff414d8936 0x4e409d84f9001a 0xf6c11882c30582) (w 0xb9c30181490cfa 0x734230416785ca 0xc342af855302f3 0x5f626382a50552)))) (q (q (q (w 0x72e176850f0a99 0xb2c04482270341 0x7ec07141a18272 0x17b41fb85ea81c7) (w 0xe9c41841cd85c6 0x9ac22e85e9026e 0x123c24a82a508c6 0xd4361800b050a)) (q (w 0x36a0e8c0e90a76 0x2cbc24182c30bd2 0x3a43698799053e 0x84629b84a481b7) (w 0x8341cf425d809e 0x17ec20082e7064e 0x117455e83a70c9a 0xde405e82a50552))) (q (q (w 0x2c74211848f08c6 0x974377842106fa 0x151407481d101b6 0x1bec37e803900d2) (w 0x1ac206dcb930dba 0xa420e8c3c70186 0x1ae40ee420d82e6 0xa9413586c3041a)) (q (w 0x196c1f085bd052a 0x11741d38401067a 0x2b409b80bf017a 0x2c74211846306f2) (w 0x744377842106fa 0x1b7437d80ed0886 0x1a401c8b9301d2 0xd206dc6fd01b6))))))) (q (q (q (q (q (q (w 0x32434d41d181a2 0x77614a82ab041a 0xb0605680bf077d 0xb9417380890411) (w 0x6943ce80df00da 0x4e437986f50276 0x14ec36185370413 0xcf614486ee85db)) (q (w 0x1bca176c06905d9 0x1bdc548875b02fa 0xb3a1cdc4eb0d4e 0xa5411083150282) (w 0xd4106817313ee 0x4e4056813b00ce 0x1a41cd82090d86 0x36c36e86fb05da))) (q (q (w 0x118c14a87be8283 0x1b0c2108659041a 0x4e4056839b0412 0xbb403481410dde) (w 0x50606d86dd0df6 0x2cbc37b81cd0de5 0x50419e80310d9a 0x1bec176803900d2)) (q (w 0x50637e80db0dba 0x1e0c01489510f7d 0x1f9c3ed84170832 0x11e2014c3c70c72) (w 0xe7c4be82a1062e 0x123c1bc82a50552 0xd4142837d163a 0x185c30086530cba)))) (q (q (q (w 0x1b401486ef016e 0x1bec09d8a9f001a 0x15142218139015a 0x1bda014c53b0d86) (w 0x1cc14286f30882 0x1a437e80290df6 0xa60a080db0072 0x97431c83dd0dcd)) (q (w 0x1b2c0ec80bf0dde 0xe403486eb0dc6 0xda42524173815a 0xf1c027860f0d1a) (w 0x1bbc3548483014e 0xba405f80b10d7e 0x123a053c0ad0db2 0x1bbc42486cf16be))) (q (q (w 0x4e40b980a704ba 0xe40a0802901b6 0xfbc34641cd80d2 0xb8c1ae836909fe) (w 0x2cbc25287830f82 0x16fc31c87e70132 0x2661e386cd009e 0x212413686b70dad)) (q (w 0x29c0e680990dde 0x2b401c814102e6 0x36c03480290272 0x129433884368133) (w 0xf1c02786390fce 0x2c436086ef0d56 0x1bb436d82e9017e 0xa409c80ad0132))))) (q (q (q (q (w 0x50406d803900d2 0x2e4c35086dc8053 0xa42e986c90052 0x20ec20c85028133) (w 0x25f430940a788d2 0x25c403686170be6 0x11f41b6850081b7 0x34408886bf0012)) (q (w 0x16fc27d85e9019a 0x15607483c700aa 0xd422581dd0d85 0x1bbc22182eb0622) (w 0x174c07680550df6 0x26401c806905d6 0x21201ac0290dba 0xb340c182a50112))) (q (q (w 0x226c18881390596 0xd417582730df6 0xd601480390dba 0x1b3201cc8490ddd) (w 0xd436e86fb042e 0x9942a940298052 0x1a1a01ac6f7098a 0xd42e882950482)) (q (w 0xa429c8b130dee 0xd629c8b13169a 0x1ac434d84630095 0x123428187cb015a) (w 0x1b745c9874305d2 0x12f4558404b8de2 0x17c42d085c30a12 0x19c59b806303b6)))) (q (q (q (w 0x1bd40d281f10626 0xe4c10386dd02a2 0xd6c29e86c309b6 0x29426e854111ce) (w 0xd402586cd12ba 0x12e29c86f70052 0x1b7459184930135 0x15637784ab0de2)) (q (w 0x23dc0f8404b8096 0x1bd444281a506b6 0x544095853d0c3e 0x1ac43368065043e) (w 0x1b7434288e512f2 0x137426d83930de2 0x10e42e385c10832 0x14e401485410d86))) (q (q (w 0x10e411a804b006a 0x1b7201ac04b0052 0x1b344d686c3085e 0x2b405f80bd016e) (w 0x171c01a86ef0806 0xd6014804b0832 0xa5429c85410721 0xd601480350ba2)) (q (w 0x18f41d684650899 0xa8c18982e70c06 0x2e4c34d875b054e 0xe541cc82070dba) (w 0x150436186f10dee 0xa401a84390a72 0x12e20c862e806b 0x1bda01ac03500a9)))))) (q (q (q (q (q (w 0xa541c340558312 0x1b0c02a84c50ba2 0x14e401a8b4d0a82 0xbac08d40358052) (w 0x1bdc36e80558dfa 0x1b0a01ac539006a 0x15042f2806386ae 0x96c0a840698062)) (q (w 0x118c23581f70d62 0x1bdc03486ef1646 0x13bc4a786f10dba 0xb8c549869a80d3) (w 0xc41b785e50872 0x1bc436e80fb0072 0xc434840398d9a 0xe60348038810b))) (q (q (w 0xd401c84510db9 0x68201ac0290a72 0x126c0a68309013a 0xa42d786f30dea) (w 0x14dc36e80fb0073 0x1362034c5450ba6 0x3ec37e82eb08d2 0x10fa034c0690dba)) (q (w 0x118c1b78523094a 0xffc37786dd1646 0x44a04cc6fd09de 0x1a436e809905d6) (w 0xac2034c029006a 0x1a43784099819e 0x11641738ada80d3 0x1a6c548897b015e)))) (q (q (q (w 0x1d8c29f86490d86 0x26e36e86f70e86 0x59c10783090629 0x1bd405380530936) (w 0x3ec2d786f30dee 0x59a04ec0290dba 0x26c04e40a58936 0x26e0348029006a)) (q (w 0x10a4379832712ad 0x3405b86010c7a 0x1d8c2278465008a 0x3ec59183830e86) (w 0xd404d86ef0dba 0x1dd426289268137 0x2761758a1b076a 0xdba04dc09b0de1))) (q (q (w 0x2cd4057c12d11ca 0x14fc36186f7040e 0x10ec34d40cd8062 0x1bf4096836f088a) (w 0x1bbc00d8b2308c6 0x1a401486dd019a 0x102414840cd8136 0x75405482b302d2)) (q (w 0xbac36340cf86de 0x1bd437b86fd03a6 0x44654886c281db 0x3b42f280cf00c5) (w 0x12942ef80310dee 0x10fc1b740638dba 0x2c8c23186fd019f 0x1b7403186ef0036))))) (q (q (q (q (w 0xa401a80cd094a 0x18e378809b00d2 0xb9417380430f51 0x12143e5846d016a) (w 0x3ec00686f70d9a 0x1bc429b87430ec6 0x1bf2034c0630dba 0x336042809b814e)) (q (w 0x3ec01880af0135 0x1bbc5b4874281db 0x1a437886dd01da 0xe2034c0630052) (w 0x3ec14486ef014e 0x3b637886dd0a8a 0x1bd424280a50f95 0x29c37986f70d9a))) (q (q (w 0x16bc07d82890dde 0xa407686dd0de2 0x2960348063006a 0x129401883cb0135) (w 0x1aca04dc6dd01f6 0x6c5918463019e 0x129436e809b0dde 0xa403480a50de2)) (q (w 0x5da00dc063006a 0x14c40a84035886a 0xd5c031c3f50bda 0x4c437b87831126) (w 0x136c01a40698952 0x12a42a086c300d2 0xd637b853d00aa 0x240c27f813102a1)))) (q (q (q (w 0x156c2d180ff0aae 0x120c02685eb0bda 0xb8c1758b370dfa 0x14e437b80350236) (w 0xd636e801b0052 0x51202ac5590d3d 0x1a618e831f086a 0x179204dc10506d5)) (q (w 0x1064361882f06ae 0x1bf2052c69f0a82 0x14e437b80a50d7a 0x1b7401a853d0dea) (w 0xd600d80290b5e 0x1eb2052c2b30c19 0x1b7429b86f50cf2 0x4ec0fe80f70d86))) (q (q (w 0x1b0c36e813d058a 0x2232067c6f30a76 0x1e0c46f849b05e6 0x14dc21a88e50dea) (w 0x3b636186dd02ae 0x276c16682270475 0x1bf4175889b03d2 0x33c03780ed01f7)) (q (w 0x1b74379853b0d86 0x38414840cf8052 0x4f443880ad0cd6 0xb9456b8b3881ff) (w 0x4f405e826b044e 0x4dc20141058dba 0x55c29b84190072 0x151436e80290ba6))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c082806f01f6 0x6c06786ef0a76 0x2b2c14640398dba 0xe9c2b782210586) (w 0x4f409d80ad0fb6 0xc1402f8096819f 0x274c061805d0906 0x2aa02ec15101d2)) (q (w 0x1343be848300be 0x17402982e3166e 0x4fc1278151051e 0x2401480a50dba) (w 0x27ea02ec0e502ca 0xbac4d5805301e6 0x33c34a805d0dfa 0xfc29f86f50936))) (q (q (w 0x1bcc0f281650012 0xfe07286f70dba 0x10c40a486890271 0x1b415382e505ce) (w 0x1d6c548869b00de 0xfc36181430786 0x1bdc36e801b0052 0x254127403f8072)) (q (w 0xd2202ec13f0186 0x10a419384c90732 0x83c2398aab005a 0x1bf444d89ab0756) (w 0x181415a878700ba 0x274c55e896f0d36 0x2b405e80b301d2 0x1b74379813d0276)))) (q (q (q (w 0x106c12b402d8dee 0x30c2018677074e 0x3a44e98137157a 0x155a02ec5d30dba) (w 0x2cdc026848300c6 0x1a5402e805305c6 0x16bc29f86f50936 0xb405286dd0de6)) (q (w 0xd401c803f0dde 0x6b2026c0290036 0x4dc4fd86930d2a 0x14c10580f701e6) (w 0xbac44d89ab0756 0x794016804d0dfa 0xa436e86f30036 0xfc37780390dee))) (q (q (w 0x8c43d4402d806a 0x276401b84cb0ada 0x17ac28585831056 0xb9c59b84830bda) (w 0x1b40c882e305ca 0x81c548819b00de 0x1bbc01686c30786 0x1b7401c86f7007e)) (q (w 0xb601a801b0de6 0xb2a01bc7a70151 0x130422e822101d2 0x34406a82468073) (w 0xf1c2df83530702 0xfc1088476807f 0x285c03e403f8132 0x1a34086801d00ca))))) (q (q (q (q (w 0x2b403387db082e 0x1a1c43d81390276 0x1b0c01f80e9153e 0xf1c282840d0a76) (w 0x13bc2ac833a803b 0x118c2ed403f878e 0x12942c880390b06 0xe601f86fd078e)) (q (w 0xbac01c853f0221 0x7437b803f0dfa 0x5d200ec6dd0052 0x15740a8843d0566) (w 0xe742ef80a9031e 0x1b7429b8157094a 0xe6014853b0d86 0x7a40f388710941))) (q (q (w 0x7f42b181a50346 0x1bf4175889b0402 0x1b0c03586870072 0x9cc2d785450a76) (w 0xb400e86ef0dba 0xa401a86f30036 0x28d404d8b508073 0xdbc43781d5063a)) (q (w 0x88443586b10906 0xdc29f83cd0b02 0x2cda01bc13f09de 0x2a4414a82e30bfa) (w 0xa401b86c30eb6 0x1bd201bc6f70dba 0x1af4567804d8d4e 0xe437b80370dfa)))) (q (q (q (w 0xd401686dd003a 0x76014801b0b5e 0xb629d80ed0de5 0xb4377804b02ad) (w 0xa400d801d0a72 0xa542c18784805b 0x164c3ba856b0d36 0x1b3437e849b045a)) (q (w 0x1b7429b86f50de6 0x54c54080e2806b 0x1a6444d89db00ce 0x1b3437e822d099e) (w 0xb401a86ef0dba 0xb600e80290a72 0x3dc03782e70911 0x121433783c31522))) (q (q (w 0x14f437b86f5021e 0xb400e86dd0d9a 0x1fd41d3888c806b 0x121c34d4037907e) (w 0x135c14a82b90622 0x40c472826902a2 0xba435884831206 0x21bc48985e68073)) (q (w 0x15ac2b78583074e 0x120c01c86f50936 0xba411686f30d62 0x6c01686cd0dba) (w 0xa401a84a7003a 0x139c28d854e8073 0x126c25687a90852 0x17437986f71502)))))) (q (q (q (q (q (w 0x5fc00782970c02 0x1a641cb804101e6 0x1b3405f84cf1092 0xe4377862f0dba) (w 0x6c01485af006a 0x1b3201ac02d003a 0x154404e4039803a 0x11bc34d82970872)) (q (w 0x1ad41d5889b0eea 0x1b7437e86f70b26 0xa401a802d0072 0x2bc400789fa8073) (w 0x1a640cd80f305d6 0x10436e86fd0dee 0x1bbc36684cf1092 0xd4016801d0072))) (q (q (w 0xb657889fa801f 0x1bf437b86bd0de9 0x15425185390dba 0x7400d85af009e) (w 0x1a4a01ac029001e 0xe5c44d83ab042a 0x1a7c36e86fd0dee 0x1b3405f81970832)) (q (w 0x6c01a86ef0a72 0xd6014800f003a 0xe610181ff0ff9 0x12e38680a70e41) (w 0x182455583df00e1 0x13da029c5f90c02 0x20ac02980450086 0xa02029c13b0a1a)))) (q (q (q (w 0xe43aa40559502 0x15437986f7058e 0x3dc160813d00de 0x10dc34d403981d2) (w 0x106424a846310c2 0x2c43778639078e 0xe409c8849015a 0x1bc4066869a8073)) (q (w 0x176215861880ab 0x2ec05a85f70659 0x1bc0de405f817e 0xd82031c04102ba) (w 0x2a2402381c30bfe 0x2d405d8137139e 0x4e4031813c80cb 0x1c60e9865880c7))) (q (q (w 0x271203ec3c90b89 0x25637986fb0fb2 0x25e2bf8ad90151 0x13e2027c04f0ddd) (w 0x26e2b783a714ea 0x1b0a04ec1b90d85 0x6dc36140a582e2 0x2f62bd86c28157)) (q (w 0x1b0a061c16b0d85 0x160436140cd93c2 0x3564fb86c2819f 0x372071c59b0d85) (w 0x195c36140dd83ca 0x3b611e86c281cb 0x1b0a07dc1e510ed 0xef4361407f80fe))))) (q (q (q (q (w 0x41610986c28207 0x43626d89250b99 0x2be057803f0061 0xa0405c80c1151d) (w 0x10c1d440b982ba 0x3063718a890eaa 0x8b417380b90939 0x12143ad82590182)) (q (w 0x179205cc2071522 0x1d6c171829506ea 0x5e42a741119522 0x174c06384c50aa6) (w 0x1bba063c259040e 0x12143ad80c70172 0x174c2d789b91522 0x149414340c78dee))) (q (q (w 0x1bdc548811105c6 0x1a9c27580c7015e 0xa5c06040af8052 0x4cc1038a91090a) (w 0x13144c940c18dce 0xc941d384b50ada 0xa0405684150822 0x1b40378488818f)) (q (w 0x1bbc21c80c68223 0x2e4355815d018f 0x2b3c4dc82950e42 0x2e611685af0eb6) (w 0x13ac36e83a30df9 0x2e437b4113815e 0xa408980c1015e 0x4425a40b989d6)))) (q (q (q (w 0x103c4fd85470de6 0x4f414b889b1356 0xbac3ba867b01ee 0x8ac13b82750dee) (w 0x226c0c182970506 0x13ac37e82eb0eea 0x2e401480af0b5e 0xe400d40af8dba)) (q (w 0x2e413980af0dba 0x174200dc53d0a6e 0xfca01cc43b021a 0x10e403e40af863e) (w 0x2e62da871a80fb 0x26da060c49b0de5 0x2b5c0ae8345061a 0xbd401d410d845a))) (q (q (w 0x25a08dc50d0227 0x6c139857f15c6 0x2d4547412b801e 0x2a4414b8112825b) (w 0x44e15682070eb6 0x4ac00d80350949 0x4ce37e812b8052 0x1c640b083290969)) (q (w 0x2364261888f0a8e 0x82c20786bd08de 0xa5c175889b0756 0x13a0a0c7750536) (w 0x504391845b0662 0xbac3ba867b01ee 0x1b7400782730266 0x6c25280290b5e))))))) (q (q (q (q (q (q (w 0xcd436e400f806a 0x15ca01ac00f0256 0x88c027c22b04ea 0x2dac17589db0622) (w 0x1b7401a872f0e46 0x3e00d800f0256 0x89417c40358c4e 0xc5413d81c70402)) (q (w 0x7f43aa412b8622 0xbbc1a54133833e 0xc1c18883150256 0x174c00785450656) (w 0xa4099815d0b5e 0x4ae00d86e50dc6 0x25c1878b1904cd 0x129409584ef0afe))) (q (q (w 0x14e4014801b04e6 0x9aa095c00f006a 0xc540ad82e503d6 0x4ac01a89b70622) (w 0x1a6406386a28283 0x31e116815d021a 0x2b4c173815b0f51 0x37c56b80f301ee)) (q (w 0x8b40638719034a 0xa5414b829d0536 0xa4095801b0282 0x15542d840c7806a) (w 0x25c1318261050e 0x9cc25280c70afe 0x14e4014800f0036 0x8041f64029801e)))) (q (q (q (w 0xc5413d827f05e2 0x80408840978622 0x1c843aa89cf0266 0x6c01487291716) (w 0x2b5a014c0350dba 0xd437a81a5009e 0xa43ba829705d6 0x159200dc6dd0036)) (q (w 0x14e400d402990e6 0xa541a6400f801e 0xd619080ae8037 0xdba027c2590235) (w 0x1b32057c98313ca 0x122a007c01d001e 0x2bc054401d854a 0x37e15f800e818f))) (q (q (w 0x20424182670b4d 0x1b12040c00f0606 0x88416d80f385c6 0x1bcc007849b0136) (w 0x2a5c21b80328137 0x1f04231847f16ee 0x142c1af83a70a0e 0x126c32884f90ad2)) (q (w 0x169404986f3033a 0x281c2d380090b06 0x26c16a81090902 0x1abc007819d0102) (w 0x2ac0d886a70dea 0xa940b14033801e 0xc4c1888b2f041e 0x14441d9860705c6))))) (q (q (q (q (w 0x12e2040c00f0a16 0x15342af820f16be 0x212c0e580170102 0x1bcc24d84c70cc6) (w 0xcc37a86f70df6 0x1ebc4de40178d4e 0x1b54393872909ca 0x1bcc24d81948067)) (q (w 0x252040c19d0066 0xdec17182d90442 0x1bec00780330102 0x5e35380170dee) (w 0x24e37e83b70de5 0xb8405e80a30f45 0x3a04ac00f12fe 0x8fc007409b8472))) (q (q (w 0x43617e800e81ef 0x3a088c1b5001d 0x274007411b8376 0x4ae276800e813b) (w 0x3a085c10b001d 0x41c00741098212 0x50616b800e820f 0x3a0a1c2d3001d)) (q (w 0xb74007414585b2 0x55e16f800e829b 0x3a0b0c2db001d 0xb8400741638606) (w 0x59e06f81ae82cb 0x3a0b4c0df0465 0x6c4007416b848a 0x2ae055800e82e3)))) (q (q (q (w 0x3a0b9c249001d 0xc04007417585a2 0x5e617f800e82ef 0x1dfa0bfc2d5001d) (w 0x1e6c007418381be 0x63e45b800e8313 0x3a0cac8f3001d 0x23c4007419b91de)) (q (w 0x68e4b4800e8343 0x3a0d2c579001d 0x20c00741ad90ca 0x2f605e800e8107) (w 0x3a0d5c0df0355 0x286400741af9426 0x6d6490800e8363 0x3a0dbca5d001d))) (q (q (w 0x37c47c41b98b32 0x6f62ce800e8377 0x3a0e3c0df1551 0x37c17c40e381c6) (w 0x3f606f80fc8397 0x3a06ec0dd001d 0x1dc00740e581ca 0x15e02b800e80ef)) (q (w 0x3a076c0ed001d 0x73c00741cd8c0e 0x3ee07d800e839f 0x3a013c027001d) (w 0x1ec007407f80fe 0x16602c800e80f7 0x3a00cc019001d 0x66400740218042)))))) (q (q (q (q (q (w 0x766444800e8333 0x20edc633001d 0x2cb4007400181be 0x146028800e83bb) (w 0x3a0dfc1bf001d 0x40c00741e592fe 0x7c63c5800e8207 0x3a012c025001d)) (q (w 0x4d400741ff9486 0x80e23d800e826b 0x3a104c7c3001d 0x37c0d9420d88a6) (w 0x83e06f84de8367 0x3a108c2fb001d 0x1c007421389fa 0x8563bd800e800f))) (q (q (w 0x192007c3a5001d 0x37c1f8406581be 0x18e06f8062842f 0x11c204bc0df012d) (w 0x37e0b1820d0906 0x1e0c2f188e51015 0x83622f816108fe 0x2b423f857d0fc5)) (q (w 0x3a40bf81390bda 0x6bc104824d041a 0x52414b831482ff 0x125c31d86cd0a92) (w 0x18bc231841f0836 0x5ec0bf86ef0ab6 0x14441af81af02a2 0x194427c850b0a1e)))) (q (q (q (w 0x5c4379819d0936 0x5c3538035009a 0x24c37b40358dee 0xd60ce804d006a) (w 0x6bc0e682e30059 0x194427c850b008a 0x2d409d800d0936 0x1bcc04a80e90272)) (q (w 0x714189402d8d9a 0x15ba0bfc1c3009b 0x2d4044808b066e 0x10c0bf81aa8387) (w 0x3437a802d02ff 0x3a409c81c30276 0x40401b402d812a 0x2c437786a50872))) (q (q (w 0x1b5c05c80091092 0x42c0748139005a 0x6aa016c0950212 0x5fc04940378086) (w 0x4ec006802d0dea 0x25407481390386 0x1cbc17b86ba8127 0x25407481070126)) (q (w 0x1a9c00b8035005a 0x11dc0a0864e802f 0x2fc10e86fa805b 0xb401ac6ef0d9a) (w 0x1a9c00b84a50156 0x15fc0ba8a068127 0x12bc379409589de 0x440d986f5037e))))) (q (q (q (q (w 0xe9c20386f70dfa 0x212426780e90f46 0xb437786cd017e 0x12940b880950156) (w 0x4600b86a70126 0xf1c2f783d10011 0x24e2c181e2805b 0x129437b8591007e)) (q (w 0x18c41e78210807f 0xe9c138841906de 0x1bbc01a80830152 0x5c35384a5007e) (w 0x21fc3e040358022 0xfe3f3868d0f06 0x2560a184550bc9 0x39a05cc0670351))) (q (q (w 0xf1c01685ad0a52 0x1a02016c5750b22 0x49c2a1815106a2 0x11d4472832302f2) (w 0xe0400180d30252 0x53432785bf0bd2 0x272c2c740d3878e 0x34c083810b0256)) (q (w 0x11dc2ba802d078a 0x5c35384a50bde 0x532073c0350022 0x1b3444b86fb0d06) (w 0x2e414041018dde 0x1b5205cc0bf099e 0x2e436b86db0712 0x59417182211686)))) (q (q (q (w 0x1ab205cc5af029a 0x41c42486db05ee 0x40437780b901d2 0x1a9c008803501ce) (w 0x3042b74011802e 0x1e8c06a83a70442 0x1cc00280ab06e2 0x5044438292802f)) (q (w 0x29437a801701d2 0x44353802700e6 0x30c5128114802f 0xd603980d500c2) (w 0xb22030c1770425 0x1ac44e486f50242 0x354083803500c2 0x1cc37b814502ca))) (q (q (w 0x7445658290806b 0x1bec0a6837105c6 0x3062d481f88173 0x30e2128af903f1) (w 0x272406887930591 0x30414881fb0d62 0x30c14a8a6d03f2 0x2e407481070286)) (q (w 0x1405280350136 0x5c01380730006 0x16200bc6a70022 0xd5201ac2b30316) (w 0x5441578a8304de 0x4d40f8810901ca 0x4400b803502e2 0x414589818c8173)))))))) (q (q (q (q (q (q (w 0x29406a80cd00c2 0x42401a8009026a 0x73c0a2816500fe 0x4400b80b9006a) (w 0xa541c580588183 0x53410882e30622 0x30a066c035036a 0x7fc07680a5052a)) (q (w 0x2e406680e90216 0x4400b80c10032 0x29401081f88183 0x1fc185800903ae) (w 0x6942d581bd0bbe 0x2e40e780c102d6 0x1a9c2528017006a 0x1c7a008c6270022))) (q (q (w 0x3dc2d340178576 0x3cc0b0817103e2 0x18743b940218d4e 0x3cc0b08021000a) (w 0x532010c0bd0d4e 0x86010807f81e6 0x2e61bd8b2f0dad 0x20601086a70101)) (q (w 0x1bec05c82e30299 0x8404086a70066 0x1ab40d181188043 0xb8c0b18b2f0da2) (w 0xcc04987728067 0x4437b809d0156 0xcc37d40818df6 0x206040814d0022)))) (q (q (q (w 0x24e0ba87ff019d 0x1bd41b183730c69 0x105419986f10646 0x106421380ad016a) (w 0x2c14f854b04fa 0x88436686fb00ba 0xe9c1e0809302c2 0x1bdc0cc81f107a2)) (q (w 0x129401080710dde 0x1fc0088081013a 0x125c2c1811c8017 0x142c2a385490b76) (w 0x13da010c7b7053e 0x28401080b5085a 0x82c01b4021801a 0x343db80b50042))) (q (q (w 0xcc09c813b0d9a 0x1a9c37d86f70dea 0x36008800b01d2 0x2ec05a80530df9) (w 0x1bbc02586f50272 0x1bdc00686cd00e2 0x2c07480110d4e 0x85422484f88017)) (q (w 0x67437a86b10936 0x1ac40b1814d0de6 0x1a9c006c6f101de 0x28c10a86b08043) (w 0x1904281841108d6 0x4e4056869b0872 0xde05886cc8067 0x8409c86f10066))))) (q (q (q (q (w 0x1bbc00682888043 0x8da006c6a70042 0x7dc06c81d90832 0x2a40b980af0062) (w 0x1294006857f09de 0x36008800b0d4e 0x8620889230d1d 0xdc01084390d35)) (q (w 0x4e414480ad0dde 0xc42f2403381d2 0x2a404f8143015e 0x129400680330afe) (w 0x3600580110d4e 0x2b1c02f86650301 0xde5c086548067 0x162c0dd84cb0515))) (q (q (w 0x175c24d81c504be 0x1bcc5c086f51706 0x11a41fc86a7072a 0x29c37b805381f2) (w 0x1014203407187f6 0x2fc26780f501f2 0x1c437782890762 0xfe43ea8343006e)) (q (w 0x1b3437e89cd0de2 0x2e0449c40718d4e 0xfe42348343072a 0x1bdc37886fd1076) (w 0x3403886a70b5e 0x2e313800b0022 0x74420a861f082d 0x1bbc57a82b6801b)))) (q (q (q (w 0x126c4258325001a 0x1bcc03980050dee 0x189c37a86f10df6 0x16353800b0022) (w 0x2402b81030ffd 0x6e429780d50132 0x1294002816b00a2 0x1600580110d4e)) (q (w 0x67417180e902ad 0x5c409a81f080a3 0x4e4074816480af 0x257a00cc0ad0032) (w 0x8440fc802101e2 0x29400f806101da 0x6419c8003026a 0x7e353803500ae))) (q (q (w 0x860a8817701c5 0x7e01a813f003e 0x5440bb86150289 0x1a9c01a802100ae) (w 0x14a00fc01f027e 0x2e0401b80a71056 0x1bcc37883fb0dfa 0x2e0c028834e8043)) (q (w 0x47c0e980370442 0x7c01086f10dde 0x1435380110dee 0x160c42140058016) (w 0x20ec34d85690832 0x1bf424d84450762 0x4637986f50dde 0x2c01386270009)))))) (q (q (q (q (q (w 0x15fc04a80a8800b 0x7e0ce814c8017 0x48c002c10f0009 0x4f4032813a8043) (w 0x7c0658004806b 0x7e0028a9105c6 0xde0e289b5038d 0x1c8200fc01f0ded)) (q (w 0x9ea028c719009e 0x7a029c225052e 0x134c2dd40578a6e 0x1ea421586650b12) (w 0x13dc024848f158e 0x4f409d850b0386 0x7f40f581e70b3e 0x2cbc3db871905c6))) (q (q (w 0x5740ad8155053e 0x185a024c0051516 0x1c9c4be876b045e 0x1c61148a2280c3) (w 0x14c4e7875500c2 0x2ec10087aa80c3 0x4f454480350386 0x5c183407f80a6)) (q (w 0xc5418987b7038a 0x1514030807f03d2 0x1eac30b81f4802f 0x9fc117897d0176) (w 0xa7c3b587b702f6 0x5c38f871902a2 0x151401e804900a6 0xc42024c0050ba6)))) (q (q (q (w 0x167c1718313003a 0x194427c850b06ee 0x79c009401d8ba6 0x124366406183da) (w 0x1bd2024c01f00ae 0xc1a040c15d00e2 0x1bd418a849b0266 0x574040807f03d2)) (q (w 0x174c37985af0a8a 0xddc2f9831a80ff 0x7d432884f902be 0x14dc03f86cc8103) (w 0x12600f80050092 0x2d7c0298b3d0f6d 0xd1c014405380da 0xa7c59785bb0b7a))) (q (q (w 0x89414c827a8053 0x17fc0ac814880ff 0x2ec0d3819f0936 0x4f44e780350386) (w 0x2b9a03fc15d00fe 0x2ec0c281a70c02 0x4f454489cf0386 0x1fa049c15d0966)) (q (w 0x14e37d815d00a6 0x16143db82010051 0x1514029871f0e42 0x1143d44029800a) (w 0x194427c86950a2a 0xdfc0f04045939e 0x412a87b30bb2 0x5451140018122))))) (q (q (q (q (w 0x4ec34b800102be 0x619f856b027a 0x7c02b80290d99 0x61c49b40538092) (w 0x12cc5688341065a 0x24a03fc15d0f6a 0x11201ac0350936 0x23412983090f56)) (q (w 0xcc09c827f0502 0x126c4548a230682 0x1bc03686f50dfa 0x16bc2a2815d006a) (w 0x12402b86f3000a 0xd6200fc01f00a6 0x541a081850c02 0xce5118a3f03e6))) (q (q (w 0x79200fc01f0d99 0x116002801f024a 0x1d6c14d80371545 0x17a01bc2071522) (w 0x14dc02240498682 0x15e05a85dc80a7 0x1fc24d804d02cd 0x180431186450cd6)) (q (w 0x151402b806f0bf2 0x10e02185af02ba 0x1437987551512 0x13602280530052) (w 0x94402b8aed0069 0x16bc026815d0a8a 0x14c022801f0052 0x5a014c0050de6)))) (q (q (q (w 0x5743aa8a890086 0x7a432a40438ba6 0x16bc0d780350a16 0x10c00b8545000a) (w 0x1bcc0ae80290ba6 0x140298045003e 0x9e454740178d9a 0x59a00fc485052e)) (q (w 0x18945518a91038a 0x1b454086f70c2e 0x14dc09c80b50276 0x13ac00b80e9000a) (w 0x12451140298d9a 0x1bcc0ae86f51152 0x3a409c813b00da 0x1b340148017000a))) (q (q (w 0x1d6c00f8a90802f 0x4e405a86f70496 0x51c0a4401f80de 0x37c35840298cd2) (w 0x13a407586f1029a 0xa5c17180290c2e 0x1d6c1568a91090a 0x7c09b80e90dee)) (q (w 0xd600280170956 0xd2021c1eb04fd 0x4a01ac0170a72 0x7ca022c0050496) (w 0x14e40224049829e 0x1ac017006a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,170161290386949751159460525807690223837198),(2,46),(3,12282126450),(5,9335174021863760420978),(6,569518312461435688780058009715),(7,1139531114530275467),(8,623997044066214841285675475035),(9,3221610510),(11,15436529779),(12,136901479973015),(13,1121528813869277241),(14,42041865849974658486861357440655810602),(15,1080894150293012495),(16,16644964534),(17,1139547611097399479),(18,136901480063111),(19,1499250),(20,122105935508618074017660968),(21,5534662808035803062311),(22,623996741834741925980799418482),(24,121510666362994),(25,163354646046384696537060982823722206478346),(26,139100435669047),(27,4169441572458919747622),(28,9335174024611533095065),(29,297139765567851497672801648684),(30,139104395567159),(31,76472638732920062295376022),(33,2066283061176164335631),(36,247724370938748942),(37,9298194960925105897498),(39,309521281765379609497696673840),(40,5111746645576268860185065032196144),(42,9187460451631274082328),(44,136901547188390),(45,1139543211574140983),(46,8121098313),(48,3154468903),(49,513466986060439574),(50,3911173644627768205335),(52,9187519000632232583282),(53,385041),(56,37480943641132245744697382),(57,1117024664419754118),(58,138555109056627),(59,1058458625931321459),(60,9187446939189165613191),(61,136901479964807),(62,1121516718168154259),(64,1382802750809044680330089144173297673814786058),(65,136904365744242),(66,9335174017465445458034),(75,37783137972837786344325158),(77,12282405043),(83,118205889339418),(84,1139547610090717298),(98,109413756493959),(99,76473745587107379572523122),(105,2810232855136673027333395698300574337034502258),(109,4612230979822031069190),(110,1035946124077326383),(112,108809485518330779562426408),(125,1053945678844493871),(126,34457706651298199509360650),(127,30575955881149996484386300105205071882),(131,14698127515),(133,14698111115),(134,16980091061),(136,15772000427),(137,4612194984565754224687),(141,15771984011),(145,136355549462575),(149,98415552807026),(150,1237363174944880041803451889541126),(151,2957639),(152,1121523315976364201),(153,481941788668846125),(154,136901479989383),(161,12685041819),(164,222104838832168),(166,12617859226),(178,11946770586),(179,1342130966025822218),(180,1378131176279400466),(181,12282388594),(183,9187464955233519591538),(185,12013690994),(187,16980091053),(190,37481165029084381049233465),(193,86322065752154),(196,101167351931027),(199,129207382007947),(200,7583932464),(201,75264155635162102235725938),(202,1139539913509396685),(203,120402429534230),(205,139103993299117),(208,139104932823221),(214,120410617757835),(216,120960977617053),(217,4206249492212479082502),(219,129207314825355),(228,8855486620552029077654),(229,4575067278447493840924),(231,986388935117963421),(234,9335174018562608398450),(237,1058466321237368946),(238,139104395952301),(251,1139547609687761010),(257,8670798477591716356242),(258,1135033560404377661),(263,513458190034591791),(267,4206132396423546994706),(268,12416065583),(270,120404644126742),(289,136355549216815),(293,16106528815),(323,1139547610761625714),(350,121510666264714),(352,986372988440338455),(388,56631425966121),(412,69521278376613707965841523),(435,8634067138824708964486),(448,120410617782426),(455,75264635322574959376261330),(481,7583686670),(482,1121520566727778418),(483,120410953375858),(490,16912711741),(491,63228025888797),(500,9298262513267900473459),(506,9335174029561348718773),(526,36573289955642605348159528),(529,986372986695770134),(537,563016481593196636),(541,136903761952921),(547,12215058480),(555,563012083009585199),(563,75264155662188648540119154),(571,1017933926738837618),(595,15436898419),(596,15705333875),(605,1121523315305283751),(607,131957100691503),(618,1139547609016713330),(619,626472924366146531271154008233),(631,139104933027954),(632,3948049129371794194446),(633,134704335839346),(654,33853944816841031007174696),(656,1139534964968824946),(660,124259646742642),(666,1135039063399309484),(686,76473745654661923538010226),(703,1139547610090455154),(712,1099002568590942322),(715,9335169526508390031475),(723,626472622134709627167352127603),(731,986406527370879090),(743,1062978718233084019),(756,990912328974418034),(762,563016481592983602),(764,218254266155014),(776,216057524879400),(779,222654258888719),(781,1139547610493419634),(784,3186987),(788,3186995),(792,9335174016363585175666),(795,3219787),(796,986407080079573106),(798,224306009833544),(801,3318087),(805,3318099),(808,517973337956999210),(817,4464630041924447559718),(826,544997684567400495),(834,15502549039),(838,968390482211733654),(843,58830448975883),(846,3357541635536950878214),(847,9335174024612539990130),(867,563012083009683516),(871,1117010367546597430),(932,544999334170386520),(941,7583760431),(949,66524144877606),(963,1121496924475826326),(981,32340684347767820887670790),(987,8120623152),(1007,563012083009585200),(1037,68725584314442),(1050,8389328925),(1065,9664061455),(1076,1135043460169924701),(1081,224858516987944),(1096,98414076256354),(1106,563013732679901276),(1138,136903762043084),(1169,9335174029561080512725),(1208,8389599285),(1209,8389361717),(1210,213308745850927),(1211,222657211752454),(1214,222104838873135),(1217,981904030141407378),(1240,31131758528153741401669642),(1260,62129655578671),(1296,139100838273117),(1297,517972787932479526),(1311,517972787999858726),(1340,968375087236694151),(1344,126456051392551),(1349,9150620988537844391975),(1352,7583793199),(1355,118207768879242),(1362,222659493994568),(1367,1040432681274515591),(1384,108807751488354105707266086),(1405,68727597654103),(1413,98412129615927),(1416,824242854582960266),(1422,8120926295),(1431,8120664119),(1443,563001085544341544),(1450,5838684179),(1455,16644489273),(1456,1121530463137374361),(1469,16912711773),(1472,138554573144173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2559980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1b32022c22101f5 0x46c2e74035806a 0x92c024404d86da 0x12629b8005027a) (w 0x185c13a808f0ad9 0xa5c2ea8149006e 0x1d6c54885190536 0x12ac37b801f0226)) (q (w 0x12401a86fd0a6e 0x7e00b800509d6 0x1bdc37e8b810225 0x1401a80170956) (w 0x5e00b8539003e 0x7e0a480bb12ed 0x2c7200bc0170d99 0xe6402784d1168e))) (q (q (w 0x115c3ad8a9113b2 0x14d201ac50d040e 0x46c026814d03be 0x1a7201bc18f0216) (w 0xacc26b404992e2 0x248c03c8009001e 0x374253819511ca 0xaf42e7404d800a)) (q (w 0x4d4088819b0a4e 0xce2029c0dd0012 0x14c001811b0032 0x14f400280dd009a) (w 0xda403b4003802e 0xfa40e485c911ca 0x1ec012813501a2 0x1406e80370012)))) (q (q (q (w 0x72410c85ca806f 0x1ec01280d107d2 0x2408d8018804b 0x37401b80250672) (w 0x1400b853d0006 0x5f437d40038dee 0x663ad8a910de6 0x14f400184eb000a)) (q (w 0x73a012c6f70ba6 0xf54006820302da 0x1cc0628a790df6 0x3743ad8a91052a) (w 0xc01286f7000a 0x1bda001c0170a7a 0x13ac00285d30032 0x3a45aa85f8801b))) (q (q (w 0x7140b3814d0c46 0x1b403781ef033a 0x16437783c302a6 0x2a44103829505c6) (w 0x1437b84eb0eb6 0x3200cc003002e 0x1072006c0190a7a 0x1d2428b85190552)) (q (w 0x1d433a8971062a 0x92c37b86fb0dde 0x6400686f30dfa 0xe29e80050006) (w 0x70424a8a210075 0xfd425d81510832 0xa54171825900b2 0x4c4255875b1522))))) (q (q (q (q (w 0x81c25485af097e 0x3600280170006 0x3c0e583d70de1 0x3e2e9814b0382) (w 0x3c07d809b0b4d 0x1a6c55781890012 0xaac152829505c6 0x1bec3ad8a910552)) (q (w 0xbc01584b0801f 0x126c33184c70192 0x1bec121806710a6 0x1bd403983c30de6) (w 0x1400b800d001e 0x2a42006c6f70006 0x3e37a875b009e 0x1425586fd0496))) (q (q (w 0x662d7800d0006 0x21cc452858b0c79 0x6441cc8309168e 0x1d6c54887df0936) (w 0x81c37986fd0dea 0x3400180050032 0x22941548b468033 0x1bd43ad8a9100ba)) (q (w 0x6437e86fb00ea 0x1bdc0068003000a 0x600085688007 0xa006c10d07e9) (w 0x1142b540198a72 0x172c2b085830bc2 0x54415984e10436 0xe4c23181dd0342)))) (q (q (q (w 0x1ac24c84950d0e 0x1bcc37a84190936 0xc00b85370046 0xcb2011c019000a) (w 0x28fc5688341025e 0x126c03781eb1446 0xa4c2c68890804b 0x1a5c01981531362)) (q (w 0x4f409d80ad010e 0x126c0fe8201004a 0x16433380e0804b 0xbc414a83090c22) (w 0x16bc189831505ea 0x1a6c15a80fe8057 0x4f409d80b30d2e 0x18dc333402f8b5e))) (q (q (w 0x13e4568851306ca 0x1b40f481eb0ca2 0x941fd8011005e 0x1bf424d802b0402) (w 0x16bc2a286f30dea 0x1400c80230a6e 0x7d2008c003002e 0x14dc001402382ce)) (q (w 0x23c04685f4804b 0x4e409e806f01b6 0x224045856c8057 0xce03780da805f) (w 0x542b585890f55 0x79c0b28a230442 0x7f41008081033a 0x4c07480870d2e)))))) (q (q (q (q (q (w 0x5624d813d0276 0xde0f481eb00e1 0x742d98061147d 0x3ec110809b0ad6) (w 0xc4c18a82e30b2e 0x1bd424d8015006e 0x9437986fb0dfa 0x140018545002e)) (q (w 0x10ca00ac0110032 0xee418c83d90a3a 0x192c31481690bea 0x7f4100897d12ea) (w 0x8a00ec9710026 0x7f44ba89b10c42 0x12b42dc40238026 0x5a42fa856b07fa))) (q (q (w 0x11c314801d03ea 0x4c011897501f2 0xac01789710276 0x7424d8000803b) (w 0xbc01940018b0a 0x1bec03a80010056 0x6400a85d30de6 0x5c13980050022)) (q (w 0x9c000c0030a8a 0x1bcc05880628007 0x14000869b0d9a 0xc540fe80968023) (w 0x143428446802b 0x18c37940118022 0x460018010802f 0x13cc13e80ad0d19)))) (q (q (q (w 0x17ac07d852b0442 0x1401e85210bda 0x1cd200cc2e30002 0x40028a8b002a) (w 0x140008016802b 0x40318004802f 0xf1c1c08192803b 0x2a5a011c00100d2)) (q (w 0x10e41e38639036e 0x5a012c0010022 0x9437780bf0a7a 0x1c58840258d9a) (w 0x440b5878703b6 0x1e01080250002 0x9637780bf002d 0x40138537000d))) (q (q (w 0x5c0328054800f 0x406b80050de6 0x1b32013c6cd0022 0x1c2758027004a) (w 0x14dc00180210a7a 0x57410b876a800f 0x1c3457d8720804f 0xae05f801d0e3e)) (q (w 0x10ec5b0847f03a9 0x4006869f09de 0x42c004402f8022 0x440b7807d0046) (w 0x119c2f440098002 0x1572011c1070002 0x16c0548631087a 0xde00080830022))))) (q (q (q (q (w 0xf545bd86c70df9 0xee01786f70dea 0x14107801b032d 0x1bbc00dc0bf0002) (w 0x1cba004c03b0012 0x190c18988730052 0x6cc19781eb0c8a 0x10407e806f080e)) (q (w 0x107c20d829b052e 0x108c1078139027a 0x12ac22185af0002 0xbc0028107022e) (w 0x1bbc00081070582 0x1bbc00d80090046 0x5a004c0090046 0x1294000800b0582))) (q (q (w 0x6b41c284908017 0x1f423b812b06ce 0xf14008816f078e 0x814548401b8002) (w 0x1bbc05f801d0e36 0x2c00284a50036 0x175c37e40238012 0x17a42c184631702)) (q (w 0xa600084a50b22 0x1c6439080350e35 0xb0401486ef003a 0x140058023020e) (w 0x34a005c0090002 0x6c0c1812b0b6e 0x440b7807d08ee 0x12941e280830886)))) (q (q (q (w 0x2c01b80250002 0x1b340038009094a 0x135458586ee8013 0xc8c29483e7071e) (w 0xe430d829509b6 0x5dc143838d0876 0x13bc5b0815103ee 0x2e0008011001a)) (q (w 0x1bdc37e8207001d 0x2c00284ab0b5e 0x31a005c539000e 0x42bf8173010a) (w 0x4b400e400d8022 0xa5c037805102ba 0x1d6c54880130536 0x3437b8005040e))) (q (q (w 0x2400585af094a 0x10e44c1400d800e 0x15fc054863102e6 0x40418011007a) (w 0x206c09b84f0801f 0x1bd402a8a81096e 0xe9c37e86f30de2 0x2b420a8411064a)) (q (w 0x10e400080d7002e 0x129400780050022 0x240058007001a 0x26366800b004a) (w 0xfa005c5390042 0x3605682c10286 0x11dc1108b5f04f9 0x3400384a50002))))))) (q (q (q (q (w 0x423b8521078e 0x2c0048007094a 0x87400e871e801b 0x34377800f817e) (w 0x3636680090016 0x2a92008c29f0e3d 0xe9c4be8401064e 0x25c401981b10026)) (q (w 0x20d405b84630d5a 0x1b4c367821d092a 0x1bbc00786d90db6 0x1294000800d005a) (w 0x240058007000a 0xa7c00c8b2e801b 0x48c00080310df6 0x42007c4a5000a))) (q (q (w 0x1bbc05f820f00c6 0x1c0028001001e 0x1b3400680090016 0x25cc14d801e801f) (w 0x5400e8133014e 0x1c9c39a871510d2 0xac37780050e3e 0x4e021813c8023)) (q (w 0x1c3402580490e41 0x40138004802b 0x4c05a80bb002a 0x1edc59781fd0402) (w 0xac3778011053e 0x1c002800d001e 0xc36680090016 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h31 h39 h55 h59 h61 h79 h95 h96 h97 h103 h112 h119 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u32 := (R (R (R Z4067 u39 39) u96 96) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u16 := (R u48 (R u32 (R u15 Z787 15) 32) 48)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2559980 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1187 32),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3327⟩,⟨Z404,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2364,Z3866⟩,⟨Z651,Z1535,Z2733,Z4118⟩,⟨(R u18 Z974 18),(R u34 Z1924 34),(R (R Z2964 u123 123) u125 125),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1235,(R u48 Z2229 48),Z3517⟩,⟨(R u65 Z450 65),Z1404,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3934⟩,⟨Z703,(R u98 Z1739 98),(R Z2779 u50 50),Z4157⟩,⟨Z1032,Z2053,Z3003,Z1032⟩⟩,⟨⟨(R u1 Z205 1),Z1268,(R Z2275 u112 112),Z3644⟩,⟨Z532,Z1452,(R u119 Z2633 119),Z3960⟩,⟨Z814,(R u34 Z1802 34),(R u127 (R u119 Z2850 119) 127),Z814⟩,⟨Z1076,Z2093,Z3111,Z1076⟩⟩,⟨⟨Z283,(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨Z605,(R (R Z1499 u95 95) u125 125),Z2691,Z4055⟩,⟨Z937,Z1860,(R Z2911 u128 128),Z937⟩,⟨(R u82 Z1121 82),(R u34 Z2134 34),Z3221,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1196 32),Z2200,Z3385⟩,⟨(R u1 Z420 1),(R Z1388 u95 95),(R Z2376 u112 112),Z3912⟩,⟨Z663,(R Z1547 u96 96),(R Z2751 u125 125),Z4122⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z2969,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1245,(R u48 Z2236 48),Z3553⟩,⟨(R Z509 u66 66),(R u32 Z1412 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3938⟩,⟨Z716,Z1756,Z2789,Z4161⟩,⟨Z1043,Z2065,(R Z3015 u114 114),Z1043⟩⟩,⟨⟨(R u1 Z212 1),Z1280,Z2294,Z3665⟩,⟨Z546,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2653,Z4032⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1824 u164 164),Z2875,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1088 18),Z2103,(R (R Z3118 u123 123) u128 128),(R u18 Z1088 18)⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1325 82),(R u48 Z2332 48),Z3799⟩,⟨Z618,(R u32 Z1503 32),(R Z2697 u114 114),Z4062⟩,⟨Z948,Z1886,(R (R (R Z2933 u59 59) u61 61) u185 185),Z948⟩,⟨Z1132,(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128),Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1202 32),(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),(R Z2381 u112 112),Z3916⟩,⟨(R Z667 u79 79),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2757,Z4129⟩,⟨(R u82 Z1007 82),Z1955,(R Z2989 u50 50),(R u82 Z1007 82)⟩⟩,⟨⟨Z175,Z1254,Z2252,Z3602⟩,⟨(R u15 Z518 15),Z1428,(R (R (R Z2615 u55 55) u59 59) u179 179),(R (R Z3949 u39 39) u103 103)⟩,⟨Z721,Z1780,Z2799,Z4165⟩,⟨Z1051,Z2076,Z3085,Z1051⟩⟩,⟨⟨(R u65 Z231 65),Z1288,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3692⟩,⟨Z558,Z1478,Z2665,Z4040⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1829 98),(R (R (R Z2883 u55 55) u64 64) u184 184),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1103 82),(R Z2114 u97 97),(R (R Z3122 u123 123) u128 128),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z323 u39 39),(R u82 Z1334 82),(R u48 Z2342 48),Z3816⟩,⟨Z628,(R u32 Z1513 32),Z2719,(R (R Z4104 u39 39) u103 103)⟩,⟨Z960,(R (R Z1901 u97 97) u103 103),Z2946,Z960⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2158 98),(R Z3229 u128 128),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1224,Z2223,Z3495⟩,⟨(R u65 Z443 65),Z1398,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z3924⟩,⟨(R (R Z694 u16 16) u142 142),(R u34 Z1723 34),Z2768,Z4153⟩,⟨(R u82 Z1012 82),(R u48 Z2028 48),Z2994,(R u82 Z1012 82)⟩⟩,⟨⟨Z187,Z1262,Z2259,Z3635⟩,⟨Z528,Z1440,Z2623,Z3956⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R Z1795 u97 97) u103 103),(R u127 (R u119 Z2837 119) 127),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1064,(R Z2086 u33 33),(R (R (R Z3092 u59 59) u64 64) u188 188),Z1064⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),Z2320,Z3706⟩,⟨Z594,(R (R Z1495 u95 95) u125 125),Z2678,Z4048⟩,⟨Z926,(R u98 Z1840 98),(R u119 Z2889 119),Z926⟩,⟨(R u82 Z1114 82),(R u34 Z2122 34),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u82 Z1114 82)⟩⟩,⟨⟨Z400,Z1349,Z2354,Z3847⟩,⟨(R u15 Z633 15),Z1525,(R (R (R Z2726 u55 55) u61 61) u181 181),(R (R Z4111 u39 39) u103 103)⟩,⟨(R Z966 u81 81),(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),(R Z966 u81 81)⟩,⟨(R Z1176 u95 95),Z2166,Z3321,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1189,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3328⟩,⟨Z405,Z1370,Z2365,Z3868⟩,⟨Z652,Z1536,Z2736,Z4119⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),Z2965,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1236,(R u48 Z2230 48),Z3521⟩,⟨(R u65 Z452 65),(R u32 Z1406 32),Z2525,Z3935⟩,⟨Z707,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2781,Z4158⟩,⟨Z1037,Z2056,Z3004,Z1037⟩⟩,⟨⟨(R u1 Z206 1),Z1273,Z2276,Z3649⟩,⟨Z536,Z1453,(R Z2644 u123 123),(R (R Z4022 u39 39) u103 103)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u34 Z1810 34),(R u119 (R Z2855 u103 103) 119),(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u18 Z1077 18),Z2094,Z3112,(R u18 Z1077 18)⟩⟩,⟨⟨Z287,(R u82 Z1319 82),Z2329,Z3774⟩,⟨Z615,Z1500,Z2692,Z4059⟩,⟨(R Z938 u17 17),Z1872,Z2912,(R Z938 u17 17)⟩,⟨Z1126,(R u34 Z2137 34),Z3222,Z1126⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1197 32),Z2205,Z3422⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),(R Z2377 u112 112),Z3913⟩,⟨Z664,(R Z1552 u96 96),Z2753,Z4123⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2971,(R u82 Z998 82)⟩⟩,⟨⟨Z139,Z1247,(R u48 Z2240 48),Z3559⟩,⟨(R Z510 u66 66),(R u32 Z1413 32),Z2594,Z3939⟩,⟨Z718,Z1766,Z2793,Z4162⟩,⟨(R Z1044 u17 17),Z2067,(R Z3016 u114 114),(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1282 u81 81),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3668⟩,⟨Z547,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2654,Z4034⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2878,(R u82 Z906 82)⟩,⟨(R u18 Z1089 18),Z2106,(R (R Z3119 u123 123) u128 128),(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1329 82),(R u48 Z2333 48),Z3800⟩,⟨(R u15 Z619 15),(R u32 Z1504 32),Z2700,Z4063⟩,⟨Z949,Z1887,(R (R (R Z2934 u59 59) u61 61) u185 185),Z949⟩,⟨Z1135,(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128),Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1211,(R Z2220 u123 123),Z3489⟩,⟨(R u65 Z437 65),(R (R Z1393 u95 95) u123 123),(R u48 Z2446 48),Z3917⟩,⟨(R Z668 u79 79),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2761,Z4130⟩,⟨(R u82 Z1009 82),Z2011,(R Z2990 u50 50),(R u82 Z1009 82)⟩⟩,⟨⟨Z176,(R Z1256 u17 17),Z2253,Z3613⟩,⟨(R u15 Z519 15),Z1429,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3950⟩,⟨Z722,Z1781,(R Z2802 u114 114),Z4166⟩,⟨Z1057,Z2077,Z3086,Z1057⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),Z2307,Z3696⟩,⟨(R Z559 u79 79),Z1479,(R Z2670 u50 50),Z4044⟩,⟨Z917,(R u98 Z1836 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z917⟩,⟨(R u82 Z1107 82),(R Z2115 u97 97),Z3177,(R u82 Z1107 82)⟩⟩,⟨⟨Z329,Z1341,(R u48 Z2343 48),Z3817⟩,⟨(R u15 Z630 15),(R u32 Z1514 32),(R (R (R Z2721 u55 55) u61 61) u181 181),(R (R Z4108 u39 39) u103 103)⟩,⟨Z961,Z1905,Z2947,Z961⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2160 98),Z3317,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1227,(R u48 Z2224 48),Z3496⟩,⟨(R u65 Z446 65),(R u32 Z1399 32),Z2499,(R (R Z3928 u39 39) u103 103)⟩,⟨(R (R Z695 u16 16) u142 142),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2769,Z4154⟩,⟨Z1021,(R u48 Z2029 48),Z2995,Z1021⟩⟩,⟨⟨(R Z189 u66 66),Z1264,Z2265,Z3639⟩,⟨(R u15 Z529 15),(R Z1441 u96 96),(R u119 Z2627 119),Z3957⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1799,(R u127 (R u119 Z2841 119) 127),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1069,(R Z2088 u33 33),(R (R (R Z3093 u59 59) u64 64) u188 188),Z1069⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1302 18),(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨Z597,(R (R Z1496 u95 95) u125 125),Z2681,Z4049⟩,⟨Z934,(R u98 Z1841 98),(R u119 Z2891 119),Z934⟩,⟨(R u82 Z1115 82),(R u34 Z2125 34),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u82 Z1115 82)⟩⟩,⟨⟨Z401,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2361,Z3848⟩,⟨(R u15 Z634 15),Z1532,(R u119 Z2729 119),(R (R Z4112 u39 39) u103 103)⟩,⟨Z970,(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z970⟩,⟨Z1182,Z2170,Z3323,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1190 32),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3351⟩,⟨Z406,Z1375,Z2374,Z3902⟩,⟨Z653,Z1545,(R u119 Z2739 119),Z4120⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),Z2966,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1239,Z2231,Z3524⟩,⟨Z486,(R u32 Z1407 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3936⟩,⟨Z710,Z1746,Z2787,Z4159⟩,⟨Z1038,(R (R Z2058 u103 103) u112 112),Z3010,Z1038⟩⟩,⟨⟨(R u1 Z207 1),Z1274,Z2283,Z3651⟩,⟨Z541,Z1455,Z2647,Z4024⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 Z1811 34),Z2859,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u18 Z1081 18),Z2096,Z3113,(R u18 Z1081 18)⟩⟩,⟨⟨Z288,(R u82 Z1322 82),(R u48 Z2330 48),Z3793⟩,⟨Z616,(R u32 Z1501 32),Z2693,Z4060⟩,⟨(R Z940 u17 17),(R (R Z1874 u33 33) u39 39),Z2922,(R Z940 u17 17)⟩,⟨Z1129,(R u98 Z2145 98),Z3223,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1199 32),Z2211,Z3445⟩,⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),(R Z2378 u112 112),Z3914⟩,⟨(R Z665 u79 79),(R u32 Z1617 32),Z2755,Z4127⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z2972,(R u82 Z999 82)⟩⟩,⟨⟨(R Z162 u2 2),Z1248,(R u48 Z2241 48),Z3560⟩,⟨Z512,Z1423,Z2598,Z3944⟩,⟨Z719,(R (R Z1768 u33 33) u39 39),Z2794,Z4163⟩,⟨(R Z1046 u17 17),Z2070,(R Z3017 u114 114),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1285 u81 81),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3689⟩,⟨Z548,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2655,(R (R Z4038 u39 39) u103 103)⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u82 Z907 82)⟩,⟨(R u18 Z1094 18),Z2109,(R (R Z3120 u123 123) u128 128),(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1331 82),Z2339,Z3810⟩,⟨(R u15 Z621 15),Z1509,Z2706,Z4064⟩,⟨Z951,Z1898,(R (R (R Z2935 u59 59) u61 61) u185 185),Z951⟩,⟨Z1141,(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128),Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1214,(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨(R u65 Z440 65),Z1394,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3918⟩,⟨(R Z670 u79 79),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2762,Z4131⟩,⟨(R u82 Z1010 82),(R u48 Z2025 48),(R Z2991 u50 50),(R u82 Z1010 82)⟩⟩,⟨⟨Z184,(R Z1259 u17 17),Z2257,Z3632⟩,⟨(R u15 Z524 15),Z1430,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3951⟩,⟨Z723,Z1792,(R Z2805 u114 114),Z4167⟩,⟨Z1058,Z2080,Z3087,Z1058⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),Z2309,Z3697⟩,⟨(R Z560 u79 79),Z1481,(R Z2671 u50 50),Z4045⟩,⟨Z922,(R u98 Z1837 98),(R u119 Z2886 119),Z922⟩,⟨(R u82 Z1109 82),(R Z2116 u97 97),Z3195,(R u82 Z1109 82)⟩⟩,⟨⟨Z332,Z1343,(R u48 Z2344 48),Z3823⟩,⟨(R u15 Z631 15),(R u32 Z1515 32),(R (R (R Z2722 u55 55) u61 61) u181 181),(R (R Z4109 u39 39) u103 103)⟩,⟨Z963,(R u34 Z1906 34),Z2948,Z963⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2161 98),Z3318,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1229 u96 96),Z2226,Z3498⟩,⟨(R u65 Z447 65),(R u32 Z1400 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3929⟩,⟨Z700,(R u98 Z1735 98),(R Z2776 u50 50),Z4155⟩,⟨Z1023,(R u48 Z2031 48),Z2997,Z1023⟩⟩,⟨⟨(R Z191 u66 66),Z1265,Z2269,Z3641⟩,⟨(R u15 Z530 15),(R Z1446 u96 96),Z2630,Z3958⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1800 34),(R u127 (R u119 Z2843 119) 127),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R Z1070 u81 81),(R Z2089 u33 33),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z1070 u81 81)⟩⟩,⟨⟨Z275,(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3749⟩,⟨Z600,(R (R Z1497 u95 95) u125 125),Z2682,(R (R Z4053 u39 39) u103 103)⟩,⟨Z935,Z1850,(R u119 Z2892 119),Z935⟩,⟨(R u82 Z1119 82),(R u34 Z2131 34),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u82 Z1119 82)⟩⟩,⟨⟨Z402,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2362,Z3849⟩,⟨Z643,Z1533,(R u119 Z2730 119),(R (R Z4113 u39 39) u103 103)⟩,⟨(R u18 Z971 18),(R u34 Z1918 34),(R (R Z2961 u123 123) u125 125),(R u18 Z971 18)⟩,⟨(R u32 Z1184 32),Z2174,Z3324,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z1191 32),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3382⟩,⟨(R u1 Z417 1),Z1381,Z2375,(R (R Z3906 u39 39) u103 103)⟩,⟨Z654,Z1546,(R u119 Z2742 119),Z4121⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),Z2968,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1242,(R u48 Z2235 48),Z3525⟩,⟨Z498,(R u32 Z1411 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3937⟩,⟨Z713,Z1754,Z2788,Z4160⟩,⟨Z1039,Z2064,(R Z3013 u114 114),Z1039⟩⟩,⟨⟨(R u1 Z211 1),Z1277,Z2285,Z3663⟩,⟨Z542,Z1464,Z2652,Z4030⟩,⟨(R u18 Z890 18),(R u34 Z1813 34),Z2872,(R u18 Z890 18)⟩,⟨(R u18 Z1087 18),Z2102,Z3117,(R u18 Z1087 18)⟩⟩,⟨⟨Z300,(R u82 Z1323 82),(R u48 Z2331 48),Z3794⟩,⟨Z617,(R u32 Z1502 32),(R Z2696 u114 114),Z4061⟩,⟨(R Z941 u17 17),(R (R Z1875 u33 33) u39 39),Z2932,(R Z941 u17 17)⟩,⟨Z1130,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128),Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1200 32),(R (R Z2217 u111 111) u123 123),Z3449⟩,⟨(R u1 Z424 1),(R Z1391 u123 123),(R Z2379 u112 112),Z3915⟩,⟨(R Z666 u79 79),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2756,Z4128⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),Z2978,(R u82 Z1000 82)⟩⟩,⟨⟨Z172,Z1251,(R u48 Z2242 48),Z3561⟩,⟨(R u15 Z513 15),Z1424,Z2610,Z3945⟩,⟨Z720,(R (R Z1769 u33 33) u39 39),Z2795,Z4164⟩,⟨(R Z1048 u17 17),Z2074,Z3071,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1286 u81 81),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3690⟩,⟨Z554,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2656,Z4039⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u82 Z910 82)⟩,⟨(R u18 Z1095 18),(R Z2112 u97 97),(R Z3121 u123 123),(R u18 Z1095 18)⟩⟩,⟨⟨(R u15 Z317 15),(R u82 Z1332 82),(R u48 Z2341 48),Z3813⟩,⟨(R u15 Z622 15),(R u32 Z1512 32),Z2710,(R (R Z4103 u39 39) u103 103)⟩,⟨Z952,(R (R Z1900 u97 97) u103 103),(R (R (R Z2938 u59 59) u61 61) u185 185),Z952⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2157 98),(R Z3228 u125 125),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1215,(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨(R u65 Z441 65),(R u32 Z1395 32),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z3923⟩,⟨Z671,(R u34 Z1720 34),Z2767,Z4132⟩,⟨(R u82 Z1011 82),(R u48 Z2026 48),Z2992,(R u82 Z1011 82)⟩⟩,⟨⟨Z186,(R Z1260 u17 17),Z2258,Z3633⟩,⟨(R u15 Z525 15),Z1436,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3955⟩,⟨(R u15 Z735 15),(R (R Z1794 u97 97) u103 103),(R u127 (R u119 Z2834 119) 127),(R u15 Z735 15)⟩,⟨Z1063,Z2083,Z3091,Z1063⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),Z2311,Z3704⟩,⟨Z565,Z1490,(R Z2673 u50 50),Z4046⟩,⟨Z924,(R u98 Z1839 98),(R u119 Z2888 119),Z924⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u82 Z1113 82)⟩⟩,⟨⟨Z363,Z1344,(R u48 Z2345 48),Z3842⟩,⟨(R u15 Z632 15),(R u32 Z1516 32),(R (R (R Z2724 u55 55) u61 61) u181 181),(R (R Z4110 u39 39) u103 103)⟩,⟨(R Z964 u81 81),(R u34 Z1911 34),Z2958,(R Z964 u81 81)⟩,⟨(R u119 Z1168 119),(R u98 Z2163 98),Z3319,(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1230 u96 96),(R u48 Z2228 48),Z3500⟩,⟨(R u65 Z449 65),(R u32 Z1401 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3930⟩,⟨Z701,(R u98 Z1736 98),(R Z2778 u50 50),Z4156⟩,⟨Z1027,(R Z2034 u39 39),Z2998,Z1027⟩⟩,⟨⟨Z194,Z1267,(R Z2271 u112 112),Z3642⟩,⟨(R u15 Z531 15),Z1447,(R u119 Z2632 119),Z3959⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z1801 34),(R u127 (R u119 Z2847 119) 127),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1072 u81 81),Z2091,(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z1072 u81 81)⟩⟩,⟨⟨Z281,(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨Z604,(R Z1498 u125 125),Z2690,Z4054⟩,⟨Z936,Z1852,Z2897,Z936⟩,⟨(R u82 Z1120 82),(R u34 Z2132 34),Z3220,(R u82 Z1120 82)⟩⟩,⟨⟨Z403,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2363,Z3854⟩,⟨Z650,Z1534,Z2732,Z4114⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),(R Z2962 u123 123),(R u18 Z972 18)⟩,⟨Z1186,Z2185,Z3325,Z1186⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
