import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1630279) (lf 13429734148749316948012) (lf 1753174)) (node (lf 14698127499) (lf 12322848423588720623686) (lf 1693419987324829752) (lf 14698127499)) (node (lf 129204361715851) (lf 47834326425623) (lf 3227973) (lf 129204361715851)) (node (lf 12148170901) (lf 1585320401457348696) (lf 3449251) (lf 12148170901))) (node (node (lf 900812294652502150) (lf 127008023044231) (lf 1657386792527921200) (lf 136353804124246)) (node (lf 1843345) (lf 53331750412305) (lf 16980549853) (lf 1843345)) (node (lf 8707709976289488486540) (lf 66526963769429) (lf 3539287) (lf 8707709976289488486540)) (node (lf 12349530290) (lf 1892455) (lf 83572547584016) (lf 12349530290))) (node (node (lf 44531361898509) (lf 15638012041) (lf 1666395090623021106) (lf 138553901154406)) (node (lf 127005875314855) (lf 50033618231379) (lf 3350935) (lf 127005875314855)) (node (lf 62125695639569) (lf 12765570287955625001034) (lf 3260771) (lf 62125695639569)) (node (lf 1116994424628740264) (lf 66527500755017) (lf 123155503644696) (lf 1116994424628740264))) (node (node (lf 47832446984199) (lf 1053962173263995018) (lf 68727597867093) (lf 47832446984199)) (node (lf 11879653513) (lf 981902380739747986) (lf 3457327) (lf 11879653513)) (node (lf 102816619602099) (lf 68725987057741) (lf 3375473) (lf 102816619602099)) (node (lf 68723570860077) (lf 1630362445917274154) (lf 117659958689846) (lf 68723570860077)))) (node (node (node (lf 9799024774) (lf 47834057990151) (lf 132507057873101) (lf 1917034)) (node (lf 1794187) (lf 114912858300615) (lf 16712016057) (lf 1794187)) (node (lf 1053944578930204810) (lf 12617996332616565440534) (lf 3211591) (lf 1053944578930204810)) (node (lf 1499191) (lf 15101272273) (lf 3219847) (lf 1499191))) (node (node (lf 11476770955) (lf 5436416071) (lf 16175177905) (lf 128657491050586)) (node (lf 1417385) (lf 62128917192777) (lf 25636356158) (lf 1417385)) (node (lf 11142112670088899674126) (lf 66526963769369) (lf 3473755) (lf 11142112670088899674126)) (node (lf 1515577) (lf 1612345848116297766) (lf 113259361976336) (lf 1515577))) (node (node (lf 14027202705) (lf 50033081278475) (lf 133605898215603) (lf 138554572243056)) (node (lf 127005875298439) (lf 50033618214931) (lf 3547567) (lf 127005875298439)) (node (lf 132503030849705) (lf 1558297154224275530) (lf 3408231) (lf 132503030849705)) (node (lf 1531963) (lf 13282160193960348811304) (lf 138548666662936) (lf 1531963))) (node (node (lf 10330573028832560988168) (lf 6241787981) (lf 136905641320661) (lf 10330573028832560988168)) (node (lf 1400875) (lf 7852433491) (lf 3424567) (lf 1400875)) (node (lf 133602810945683) (lf 139103053766869) (lf 3506545) (lf 133602810945683)) (node (lf 139100906021037) (lf 129758144512202) (lf 131953610063926) (lf 139100906021037)))) (node (node (node (lf 4764917767) (lf 118211393167559) (lf 139104396091565) (lf 2064508)) (node (lf 1279072873654419468) (lf 13960339654) (lf 68727329366109) (lf 1279072873654419468)) (node (lf 90673421238059478307651596) (lf 14430126278) (lf 3457359) (lf 90673421238059478307651596)) (node (lf 34638307581975) (lf 63229100089443) (lf 3506557) (lf 34638307581975))) (node (node (lf 918820095555379338) (lf 14027399367) (lf 16174948529) (lf 126458870415456)) (node (lf 1368103) (lf 114912858316945) (lf 2040049) (lf 1368103)) (node (lf 96768768688294) (lf 123709622509769) (lf 3375457) (lf 96768768688294)) (node (lf 11511308765289616048152) (lf 127008828350631) (lf 136349106503696) (lf 11511308765289616048152))) (node (node (lf 12013707411) (lf 129207314784459) (lf 1099011914909499570) (lf 12013707411)) (node (lf 3825541159) (lf 133605092925651) (lf 3522845) (lf 3825541159)) (node (lf 1080961228892078224) (lf 1810525) (lf 3342697) (lf 1080961228892078224)) (node (lf 1414164371881812010) (lf 1080992019110232232) (lf 117658213859356) (lf 1414164371881812010))) (node (node (lf 119309428007049) (lf 14832738507) (lf 134706483601589) (lf 119309428007049)) (node (lf 58827831894059) (lf 14832804051) (lf 3391803) (lf 58827831894059)) (node (lf 133603213598867) (lf 6510338135) (lf 3424627) (lf 133603213598867)) (node (lf 4228309039) (lf 129207784521898) (lf 113262180548666) (lf 4228309039)))) (node (node (node (lf 13356032135) (lf 118210990497927) (lf 62129722695761) (lf 136353267253326)) (node (lf 1286289) (lf 44535523155985) (lf 1711436585663037500) (lf 1286289)) (node (lf 15906218155) (lf 66526963769431) (lf 3408215) (lf 15906218155)) (node (lf 11437260579666835849238) (lf 133606435250403) (lf 3441023) (lf 11437260579666835849238))) (node (node (lf 43433863553039) (lf 14564335817) (lf 63228563054643) (lf 136354475212896)) (node (lf 100617059377319) (lf 132506252353743) (lf 3162371) (lf 100617059377319)) (node (lf 1450033) (lf 119311441666201) (lf 3490145) (lf 1450033)) (node (lf 136901614297257) (lf 127008761233574) (lf 1245208) (lf 136901614297257))) (node (node (lf 954862087519248530) (lf 129206509461643) (lf 68727597867123) (lf 954862087519248530)) (node (lf 12416524455) (lf 133605361377491) (lf 3309861) (lf 12416524455)) (node (lf 32439284424723) (lf 53332555816989) (lf 3244397) (lf 32439284424723)) (node (lf 12550824107) (lf 59930565173323) (lf 136349911810076) (lf 12550824107))) (node (node (lf 1532061) (lf 14027432077) (lf 66528306077785) (lf 1532061)) (node (lf 129204361732267) (lf 16443449557) (lf 3350935) (lf 129204361732267)) (node (lf 3825639475) (lf 6376054863) (lf 3252619) (lf 3825639475)) (node (lf 1679561) (lf 62129722712109) (lf 128655343566906) (lf 1679561))))) (node (node (node (node (lf 1138823) (lf 47834058006599) (lf 13429788191944845393964) (lf 1785946)) (node (lf 1532051) (lf 12322848423588720623630) (lf 16712114393) (lf 1532051)) (node (lf 129205167022219) (lf 12617996333166656897094) (lf 3293509) (lf 129205167022219)) (node (lf 16443154611) (lf 1585320401457348688) (lf 3506553) (lf 16443154611))) (node (node (lf 900812294652559497) (lf 963883583378350214) (lf 1657386792527724592) (lf 138552827412566)) (node (lf 15100780697) (lf 62127843434513) (lf 16980549821) (lf 15100780697)) (node (lf 1433647) (lf 53332287332377) (lf 3359067) (lf 1433647)) (node (lf 101167352135846) (lf 57731273482279) (lf 85771570872336) (lf 101167352135846))) (node (node (lf 44533509398543) (lf 1663051) (lf 134706483716307) (lf 136355146301546)) (node (lf 100617059360903) (lf 63228026200147) (lf 3449251) (lf 100617059360903)) (node (lf 97318524526737) (lf 12765570287955625001034) (lf 3309923) (lf 97318524526737)) (node (lf 1116994424628740248) (lf 66527500754985) (lf 126454038577176) (lf 1116994424628740248))) (node (node (lf 1253401) (lf 5436448843) (lf 68727597867061) (lf 1253401)) (node (lf 15637815465) (lf 1089990970819895442) (lf 3506479) (lf 15637815465)) (node (lf 100617462112403) (lf 68725987057693) (lf 3441009) (lf 100617462112403)) (node (lf 68723570860061) (lf 1630361895557480490) (lf 123157516910646) (lf 68723570860061)))) (node (node (node (lf 1105927) (lf 56630151012359) (lf 132507057873069) (lf 1966192)) (node (lf 1794235) (lf 114363102478534) (lf 16711884985) (lf 1794235)) (node (lf 1417261) (lf 118761685926086) (lf 3359055) (lf 1417261)) (node (lf 31339772796951) (lf 1843417) (lf 3375485) (lf 31339772796951))) (node (node (lf 1400971) (lf 7047028807) (lf 132507057660081) (lf 131956025983066)) (node (lf 1482921) (lf 62128917192721) (lf 2072825) (lf 1482921)) (node (lf 11142112670088899641358) (lf 123709622509781) (lf 3490139) (lf 11142112670088899641358)) (node (lf 66524279136309) (lf 1612345848116068390) (lf 119856431841296) (lf 66524279136309))) (node (node (lf 936845489248239752) (lf 58829174300683) (lf 134156727894226) (lf 138554706460786)) (node (lf 819750800968704134) (lf 63228026183699) (lf 3383707) (lf 819750800968704134)) (node (lf 132503030849681) (lf 14832853195) (lf 3424615) (lf 132503030849681)) (node (lf 34638576115755) (lf 132506789404873) (lf 102265050841116) (lf 34638576115755))) (node (node (lf 12416393353) (lf 7315529805) (lf 136905641320629) (lf 12416393353)) (node (lf 32438747504683) (lf 7852466261) (lf 3522871) (lf 32438747504683)) (node (lf 102816619585683) (lf 139103053766861) (lf 3539313) (lf 102816619585683)) (node (lf 1135011022027194524) (lf 129758144512170) (lf 136351656640566) (lf 1135011022027194524)))) (node (node (node (lf 4765048839) (lf 127007486189767) (lf 132507057627309) (lf 119860592590926)) (node (lf 1548445) (lf 13893189830) (lf 68727329366077) (lf 1548445)) (node (lf 11879686315) (lf 1777753) (lf 3490127) (lf 11879686315)) (node (lf 11437260579666835947558) (lf 194620672491619) (lf 3359103) (lf 11437260579666835947558))) (node (node (lf 918828892453707914) (lf 14564270279) (lf 1085497268139327664) (lf 128657893703776)) (node (lf 30239724216359) (lf 123709085573321) (lf 2040033) (lf 30239724216359)) (node (lf 11812593834) (lf 136904298930391) (lf 3408225) (lf 11812593834)) (node (lf 101717107974297) (lf 127558852821190) (lf 138548129792016) (lf 101717107974297))) (node (node (lf 1466515) (lf 129206375243915) (lf 1099011914909499570) (lf 1466515)) (node (lf 7046832169) (lf 118211795902611) (lf 3178789) (lf 7046832169)) (node (lf 1466419) (lf 53332555817045) (lf 3391851) (lf 1466419)) (node (lf 1414163272303001642) (lf 1117020816129196200) (lf 119857237147676) (lf 1414163272303001642))) (node (node (lf 972878684850651272) (lf 15906480331) (lf 1117027414004367540) (lf 972878684850651272)) (node (lf 58827831861259) (lf 16443416787) (lf 3506491) (lf 58827831861259)) (node (lf 837769598330101906) (lf 6510338127) (lf 3506547) (lf 837769598330101906)) (node (lf 1432179320012849198) (lf 1941613) (lf 117660227125306) (lf 1432179320012849198)))) (node (node (node (lf 108862792335495) (lf 127008023109831) (lf 62129722695729) (lf 138552290541646)) (node (lf 1843357) (lf 53331750412361) (lf 1711436585662906428) (lf 1843357)) (node (lf 12685025453) (lf 53332287348761) (lf 3424599) (lf 12685025453)) (node (lf 11437260579116744491030) (lf 15705358563) (lf 3473791) (lf 11437260579116744491030))) (node (node (lf 43433863536651) (lf 15638077641) (lf 1666395641519816786) (lf 138553498501216)) (node (lf 96218610196615) (lf 132505178595473) (lf 3187075) (lf 96218610196615)) (node (lf 62125695688749) (lf 136903762043033) (lf 3514795) (lf 62125695688749)) (node (lf 136901614297241) (lf 1908841) (lf 113259898847256) (lf 136901614297241))) (node (node (lf 47830433718291) (lf 129207314768011) (lf 66528306159701) (lf 47830433718291)) (node (lf 11342766217) (lf 120410953375891) (lf 3326245) (lf 11342766217)) (node (lf 63225878470707) (lf 68725718605853) (lf 3309933) (lf 63225878470707)) (node (lf 103366643826858) (lf 59930564976683) (lf 138548935098396) (lf 103366643826858))) (node (node (lf 1794205) (lf 15906611405) (lf 1693419988130267224) (lf 1794205)) (node (lf 129205167038635) (lf 16443416725) (lf 3547567) (lf 129205167038635)) (node (lf 7852204085) (lf 1843297) (lf 3375481) (lf 7852204085)) (node (lf 1745097) (lf 68726792478765) (lf 136351925076026) (lf 1745097))))) (node (node (node (node (lf 1204359) (lf 56630151028807) (lf 13429788193594314162220) (lf 1835104)) (node (lf 1794195) (lf 12322848423588720590862) (lf 16712114361) (lf 1794195)) (node (lf 837765199746654346) (lf 12617996333166656897046) (lf 3342661) (lf 837765199746654346)) (node (lf 12685090997) (lf 1585320401457315920) (lf 3539321) (lf 12685090997))) (node (node (lf 5033287691) (lf 1035941177416278150) (lf 1657386792259289136) (lf 123159932829786)) (node (lf 123155772539024) (lf 62128917192781) (lf 1139544861982818492) (lf 123155772539024)) (node (lf 26941189316623) (lf 66526963769417) (lf 3391835) (lf 26941189316623)) (node (lf 12349530278) (lf 57731273252903) (lf 102264245534736) (lf 12349530278))) (node (node (lf 10035389090457605750792) (lf 50033081294923) (lf 134706483716275) (lf 138554169589866)) (node (lf 127005875364007) (lf 63227623530515) (lf 3482023) (lf 127005875364007)) (node (lf 132503030849709) (lf 1558297154291458130) (lf 3342691) (lf 132503030849709)) (node (lf 1116994424628641944) (lf 66528037642313) (lf 131951596797976) (lf 1116994424628641944))) (node (node (lf 48929945346069) (lf 6241755211) (lf 13724918087124272185396) (lf 48929945346069)) (node (lf 12416524425) (lf 1089990970954113170) (lf 3522863) (lf 12416524425)) (node (lf 133602945179827) (lf 123709890978005) (lf 3457393) (lf 133602945179827)) (node (lf 68723570810909) (lf 130307900137643) (lf 126456051843126) (lf 68723570810909)))) (node (node (node (lf 1543626759) (lf 12027664488512367419398) (lf 139104127639757) (lf 1982578)) (node (lf 981886983818330250) (lf 114363102478534) (lf 1121530463204868280) (lf 981886983818330250)) (node (lf 7315267629) (lf 14497276114) (lf 3408207) (lf 7315267629)) (node (lf 34638307680295) (lf 1843409) (lf 3391869) (lf 34638307680295))) (node (node (lf 1663115) (lf 7047094345) (lf 16175145169) (lf 136354072559706)) (node (lf 1482925) (lf 123709085573325) (lf 2072817) (lf 1482925)) (node (lf 11142112669538808283150) (lf 136903762043093) (lf 3539291) (lf 11142112669538808283150)) (node (lf 66524279136297) (lf 1612345298024710182) (lf 123154966773776) (lf 66524279136297))) (node (node (lf 3422740499) (lf 120410416455883) (lf 134156727894194) (lf 138555109113976)) (node (lf 1035923583082487942) (lf 12470512453668838203410) (lf 3408145) (lf 1035923583082487942)) (node (lf 1080961229026328720) (lf 14698569931) (lf 3457383) (lf 1080961229026328720)) (node (lf 11584834534455804051498) (lf 136904835915977) (lf 1277980) (lf 11584834534455804051498))) (node (node (lf 14563877001) (lf 7315628109) (lf 139104664576213) (lf 14563877001)) (node (lf 58827831877675) (lf 7852499029) (lf 3211577) (lf 58827831877675)) (node (lf 133603213631667) (lf 9298167940976408625308) (lf 3359091) (lf 133603213631667)) (node (lf 4228341815) (lf 1062978719843958954) (lf 138550679928886) (lf 4228341815)))) (node (node (node (lf 11208302727) (lf 113812943986823) (lf 1135039063399170220) (lf 123159127523406)) (node (lf 1810589) (lf 1712209) (lf 68727329235005) (lf 1810589)) (node (lf 12684992683) (lf 48934106603545) (lf 3162451) (lf 12684992683)) (node (lf 11437260579666835947542) (lf 194621209362531) (lf 3383707) (lf 11437260579666835947542))) (node (node (lf 43431850270731) (lf 15638012103) (lf 1990771) (lf 131956428636256)) (node (lf 56628540153895) (lf 132505178595529) (lf 1974497) (lf 56628540153895)) (node (lf 11812593830) (lf 123709622509721) (lf 3440993) (lf 11812593830)) (node (lf 136901614297269) (lf 127558852821158) (lf 85772107743256) (lf 136901614297269))) (node (node (lf 1728659) (lf 129207314800843) (lf 133605831098546) (lf 1728659)) (node (lf 7046897705) (lf 133605361361107) (lf 3195173) (lf 7046897705)) (node (lf 32439284441139) (lf 53332555817037) (lf 3457387) (lf 32439284441139)) (node (lf 1414164371814629418) (lf 1117024664621220008) (lf 123155772080156) (lf 1414164371814629418))) (node (node (lf 1286291) (lf 14832771277) (lf 1135043461982617780) (lf 1286291)) (node (lf 102816082665643) (lf 14295916693) (lf 3522875) (lf 102816082665643)) (node (lf 1089971177462849682) (lf 6376087639) (lf 3277173) (lf 1089971177462849682)) (node (lf 630857) (lf 68727060930667) (lf 119859250413626) (lf 630857)))) (node (node (node (lf 84122371432583) (lf 118211393151111) (lf 62129454063665) (lf 119861129461846)) (node (lf 1253521) (lf 44535523123217) (lf 1711436585126035516) (lf 1253521)) (node (lf 15906250925) (lf 48934106505241) (lf 3473751) (lf 15906250925)) (node (lf 101717107957927) (lf 16242229475) (lf 3506559) (lf 101717107957927))) (node (node (lf 43433863536647) (lf 15638143177) (lf 1666395641519816754) (lf 131956831289446)) (node (lf 127005338443943) (lf 8855446076609772716176) (lf 3293443) (lf 127005338443943)) (node (lf 62125695688745) (lf 9150593986187708924056) (lf 3539297) (lf 62125695688745)) (node (lf 136901614280857) (lf 66528037642343) (lf 117657945423896) (lf 136901614280857))) (node (node (lf 47832447000599) (lf 981897982156300426) (lf 66528306159669) (lf 47832447000599)) (node (lf 15637749927) (lf 133605092909203) (lf 3457325) (lf 15637749927)) (node (lf 63225878437907) (lf 68725987057749) (lf 3342701) (lf 63225878437907)) (node (lf 1548349) (lf 1630362445917470794) (lf 1425454) (lf 1548349))) (node (node (lf 14698127507) (lf 1695823) (lf 1693419988130267192) (lf 14698127507)) (node (lf 102816082649227) (lf 1761367) (lf 3178821) (lf 102816082649227)) (node (lf 7852236853) (lf 53332555800657) (lf 3408249) (lf 7852236853)) (node (lf 1745101) (lf 68727060930637) (lf 138550948364346) (lf 1745101))))) (node (node (node (node (lf 1204363) (lf 56630687948871) (lf 139104396091627) (lf 1884262)) (node (lf 1532043) (lf 12322848423038629232654) (lf 16712016089) (lf 1532043)) (node (lf 1053937981860438154) (lf 12617996333166656798742) (lf 3162439) (lf 1053937981860438154)) (node (lf 16443187381) (lf 1585320401323098192) (lf 3187075) (lf 16443187381))) (node (node (lf 1155211) (lf 1035945575462789254) (lf 16175177937) (lf 126458467762266)) (node (lf 160532187676712) (lf 53331750395921) (lf 778303) (lf 160532187676712)) (node (lf 11142112670088899674150) (lf 53332287234073) (lf 3440987) (lf 11142112670088899674150)) (node (lf 12282380454) (lf 1612345848116297798) (lf 1179664) (lf 12282380454))) (node (node (lf 11879456905) (lf 58829979639883) (lf 134706483585203) (lf 136355548954736)) (node (lf 127005338427527) (lf 63228026216531) (lf 3514795) (lf 127005338427527)) (node (lf 97318524493969) (lf 1558297154291458122) (lf 3359079) (lf 97318524493969)) (node (lf 1116994424494424216) (lf 66528037642281) (lf 136349643374616) (lf 1116994424494424216))) (node (node (lf 31337759301641) (lf 7315497035) (lf 13724936101522781667380) (lf 31337759301641)) (node (lf 15637881001) (lf 6241820755) (lf 3309875) (lf 15637881001)) (node (lf 133603213615283) (lf 123709890977997) (lf 3482023) (lf 133603213615283)) (node (lf 139100906021045) (lf 129207851638955) (lf 128655075131446) (lf 139100906021045)))) (node (node (node (lf 4764852231) (lf 12027736546106405347334) (lf 139104127639725) (lf 2031736)) (node (lf 1286173) (lf 13960339658) (lf 2072701) (lf 1286173)) (node (lf 7315365933) (lf 14497276102) (lf 3440975) (lf 7315365933)) (node (lf 30239992635415) (lf 1859683) (lf 3416479) (lf 30239992635415))) (node (node (lf 13624500363) (lf 7047028745) (lf 16175145137) (lf 138553095848026)) (node (lf 12081004712) (lf 132505178595533) (lf 2072801) (lf 12081004712)) (node (lf 97318524510375) (lf 119311441764505) (lf 3318163) (lf 97318524510375)) (node (lf 66524279136281) (lf 128108608413863) (lf 131951059927056) (lf 66524279136281))) (node (node (lf 5570224147) (lf 129206509478091) (lf 134156727763122) (lf 5570224147)) (node (lf 1035927981128999046) (lf 120410953392339) (lf 3522841) (lf 1035927981128999046)) (node (lf 1080961229026295952) (lf 120960977617098) (lf 3506535) (lf 1080961229026295952)) (node (lf 1414164371881812018) (lf 136904835915945) (lf 113260167282716) (lf 1414164371881812018))) (node (node (lf 14564139161) (lf 14027432139) (lf 139104664576181) (lf 14564139161)) (node (lf 32438747488267) (lf 14564368595) (lf 3359035) (lf 32438747488267)) (node (lf 133602945163411) (lf 6510338139) (lf 3391859) (lf 133602945163411)) (node (lf 4228341807) (lf 129758144315562) (lf 1523770) (lf 4228341807)))) (node (node (node (lf 13355786375) (lf 127008023060679) (lf 1974385) (lf 131955220676686)) (node (lf 1286297) (lf 53331750412365) (lf 1711436585663037532) (lf 1286297)) (node (lf 11611234445) (lf 53332287348809) (lf 3359063) (lf 11611234445)) (node (lf 11437233557518980268054) (lf 194621209395299) (lf 3408255) (lf 11437233557518980268054))) (node (node (lf 43431850270727) (lf 13490512009) (lf 64329148424243) (lf 133055940280416)) (node (lf 56628540203047) (lf 114912858284177) (lf 138555110064352) (lf 56628540203047)) (node (lf 11745444006) (lf 136903762043081) (lf 3473761) (lf 11745444006)) (node (lf 101717107875993) (lf 127558852591782) (lf 100065759117336) (lf 101717107875993))) (node (node (lf 14161436819) (lf 120410416439435) (lf 2007157) (lf 14161436819)) (node (lf 11879653543) (lf 133604958691475) (lf 3260709) (lf 11879653543)) (node (lf 63225475784723) (lf 68725987057755) (lf 3178861) (lf 63225475784723)) (node (lf 12685107379) (lf 1925227) (lf 128653330300956) (lf 12685107379))) (node (node (lf 1286283) (lf 15906513101) (lf 2039929) (lf 1286283)) (node (lf 96218878664843) (lf 14832836821) (lf 3162431) (lf 96218878664843)) (node (lf 1089973376486105234) (lf 6376087631) (lf 3309941) (lf 1089973376486105234)) (node (lf 178126521466952) (lf 62129722712141) (lf 123157785346106) (lf 178126521466952)))) (node (node (node (lf 900812294115631238) (lf 127007486173319) (lf 1657386792527921232) (lf 123159664394326)) (node (lf 1843353) (lf 62128917192783) (lf 16980549869) (lf 1843353)) (node (lf 15906349229) (lf 66526426882073) (lf 3490135) (lf 15906349229)) (node (lf 101167352135846) (lf 16242262243) (lf 3539327) (lf 101167352135846))) (node (node (lf 1187857) (lf 14564270217) (lf 1666395641519685682) (lf 136354877866086)) (node (lf 100616656707719) (lf 1728595) (lf 3326211) (lf 100616656707719)) (node (lf 62125695688721) (lf 1794139) (lf 3162467) (lf 62125695688721)) (node (lf 833265998702641304) (lf 62129454243913) (lf 119856968712216) (lf 833265998702641304))) (node (node (lf 47832446984211) (lf 1053955576194228362) (lf 68727329415221) (lf 47832446984211)) (node (lf 12416589993) (lf 133605361344659) (lf 3359023) (lf 12416589993)) (node (lf 11289668611578937106450) (lf 53332555767837) (lf 3285391) (lf 11289668611578937106450)) (node (lf 68723570860085) (lf 1630362445917470762) (lf 1490998) (lf 68723570860085))) (node (node (lf 12550643851) (lf 44535523139655) (lf 1693419988130136120) (lf 12550643851)) (node (lf 129205167055019) (lf 48934106587207) (lf 3195205) (lf 129205167055019)) (node (lf 12416622771) (lf 12986944728738600517712) (lf 3424633) (lf 12416622771)) (node (lf 14228750536) (lf 68727060930605) (lf 1687630) (lf 14228750536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169c327c13f0bb9 0xa7c1b982808ca3 0x195611c81fe8ca7 0x195e1498231051d) (w 0x7fc32cc211061d 0x109232ec24f0cb7 0x16542a3465f8ca2 0x170e19485c28cc3)) (q (w 0x18c2331c2b1051d 0x15fa2e1c63f0b86 0x16042b146658b02 0xe641d946678afe) (w 0x19ae11e830e8cd3 0x197419cc33903fd 0xc4422183e9049e 0x137a32ec46d093e))) (q (q (w 0x160429a44df8b2a 0xe14337c57f0cdb 0x11ea339c47f0ce3 0x16742544675877a) (w 0x12a233bc4c70b3b 0x15ec33cc4cb0b26 0x14c42ca85928cf7 0x19fe1c2867d8952)) (q (w 0xe9c340c6610af5 0x13ba341c3bd0cea 0x1a1e29886858b2a 0x29c281852f09b1) (w 0x19ec23f468983ee 0x1536262854c8d17 0x20c004468d875a 0x1a4606c81a08d1f)))) (q (q (q (w 0x84c1d9823b0521 0x1a5633d86748d27 0xd3a2e8c0970ba1 0x6a40d0469784aa) (w 0x1a6e06e83d48d33 0x195234ec2d9069d 0x1a7e148865584de 0x164c350c5950ac1)) (q (w 0xef425484250d47 0xade15b81fe8d4b 0x5bc0d046a78562 0x115412a82e08d53) (w 0x93c15b46ab87d2 0x156215bc2930522 0x7dc20185010af2 0x1ab607f81368807))) (q (q (w 0x682357c0b7024d 0x110c1f446b182da 0x128424f8255069e 0x137e26f85608943) (w 0x167a359c16d03b5 0x12a235ac4a90992 0x1ade2ef85ef03da 0x1aac35cc05508a9)) (q (w 0x5bc0b886b68d57 0x1aee15583848d6f 0x85435ec2b70b4e 0x14d435586b70012) (w 0x15fc26584c30b26 0x115c30386750af6 0x180c1b784ad0c16 0x93c0ff82590942))))) (q (q (q (q (w 0x11b4304849f07d2 0x12ac307831905fa 0x7fc34984af0c0a 0x182424f83e9049e) (w 0x14d435e459388da 0xca433a857f0986 0x19741d985b90c0e 0x164c30082110cd6)) (q (w 0x115c1f4824f03fe 0x12b4305846d093e 0x180c1b784ab0c1e 0x12bc30286090942) (w 0x164e0f785dc8943 0x193e09c81350c9d 0xadc2d382ab084a 0x151c2b183a90162))) (q (q (w 0x15fc10084cb0986 0x115c33a86830af6 0x180215bc3bd071e 0xc4c18c8547861a) (w 0x110c30382b70cbb 0x182c30784a10732 0x12b425586050c12 0x180215bc46d095e)) (q (w 0xc4c221c319061e 0xdbc1b8861c8943 0x1a0e34f82928cd7 0x4a232fc3bd0cbd) (w 0xd642e8469381e2 0xc64194861d0b7a 0xeda2e8c3850706 0x5c4004461d818e)))) (q (q (q (w 0x8d41d783d282e3 0x1aae0c384748d3f 0x1ade23181df0931 0x1af609e83c70841) (w 0xc3a00ac0150041 0x108211cc2310472 0xfd41de84810cce 0x28e05186048d7f)) (q (w 0xed232ac2ef0ca9 0x163c29946c1818a 0x14ec29c46c38b1a 0x14462b385108d8b) (w 0x138c289c53b0a25 0x13a626184e889c7 0x14c4363c5950a45 0x131e26384f28d93))) (q (q (w 0x14aa365c58f09e1 0x1b1c2c544c7898e 0x1d403b80088d9b 0x1b4615981fe8d9f) (w 0x1b42369c21b0515 0x166425446d186ce 0x1ad635a84ea8b33 0x138219cc32f0671)) (q (w 0xdc430046d5898a 0xab40ff46d78c0a 0x2236dc5ff0db3 0x1b7e04286dd8112) (w 0x145a370c5810a35 0x1b962bd86e38b2a 0x15ae21284c90ad5 0x12a427085670b35)))))) (q (q (q (q (q (w 0x1b9e26484e489c3 0x69a374c6e10a1d 0xdac0ff46eb818a 0x1bb6371853086d7) (w 0x180a377c58f0b19 0x1541a280090112 0x162426a46f1857e 0x68226ac0a709da)) (q (w 0x21c00444ed8376 0x1bd627e81f68de7 0x130605384c109b5 0x2226dc02b03b5) (w 0x21c34746f781fa 0x1bee07f81308df3 0x2237ec1f10bb9 0xe641f546ff8056))) (q (q (w 0x1c0e04280088e03 0x142a382c3710705 0xa1429887078b2a 0x14962c785248e13) (w 0x1c361a2870b8a32 0x4da387c5810a1d 0xef43054711818a 0x1c4e25984b50c1e)) (q (w 0x1c5630182c70c19 0x16238bc3bd0755 0x104c21947198302 0xb4c1864413855e) (w 0x5ac0d0471b865e 0x131626285648e3b 0x175431d835b0c49 0x45408f83ee8acb)))) (q (q (q (w 0x1c8613b84148e3f 0xaf60fd81fd0579 0xa42333c6670901 0x3c40e84723843e) (w 0x2ac0e1472583c6 0x16042b841c3838a 0x15c61378260838b 0x6a2b6c5950ad9)) (q (w 0x15ec2404727843a 0x1cae377857c8e53 0x11fa396c5870971 0x163c2b7472f88b6) (w 0x1cc6078812c8adf 0x12e625d84b90001 0x10fa25dc231044d 0x12ec147473388b2))) (q (q (w 0x44c08444bb8526 0x1cde15a81fe8e6b 0x126a264c4c909e9 0x2dc1d644f588b2) (w 0x1a16342858a8e73 0x1cee015802d07e1 0x120239ec2550525 0x1ca21c3c3870cde)) (q (w 0x4fc212473f877a 0xef424047418556 0x1a86350850a8e87 0x1c9a3a2c0e9026d) (w 0x1092070c0d701c2 0xda41b546678cce 0x15521b5c34f06d3 0x46c09945558ace))))) (q (q (q (q (w 0x35c0994115822a 0x154e2c785528e8f 0x7323a4c39107c5 0x137c094474b8992) (w 0x13f42c3851489bf 0xaac1de83868a2b 0x1d3622b847e870f 0x1b72368c3650da1)) (q (w 0x17fa3a7c34f00aa 0x1d4630083790526 0xa423a9c4750899 0x1b7c00c8755871a) (w 0x180c1bc85ff0dae 0x183a3abc60106ea 0xcac0ff4759835e 0x1d6e188830d0422))) (q (q (w 0x1d7618682330449 0x1b7c301475f8622 0x154004476186de 0xcc432c4763805a) (w 0xe2c3b1830c8ecb 0x1d863ab87610c0a 0xc443b1c2ef0d05 0x1d5c00c8767861e)) (q (w 0x180a3b5c7610ed3 0x17fa3b6c377069a 0x64188876d0ed6 0x18123b0c7570ec2) (w 0x17fc1b9876b8716 0x1d5c00c830f0ed2 0x1da61fa84228eaf 0x180c3abc7570dbd)))) (q (q (q (w 0x16042a5476d86ee 0x1a4634880cc8b03 0xa3a3b7c1770341 0x17fc3b08771871a) (w 0x180c1b786050eda 0x86c14947578eae 0x17fc15986da8ec3 0x1db61b381fe8db7)) (q (w 0x17323b9c367069d 0x64188477583c6 0x1de61c883ac8eef 0x18423bdc217061d) (w 0x2b40a8477d895e 0x195632a830e8eff 0x7fa3c0c1370bb9 0xc34198c32b0662))) (q (q (w 0x6bc0d285de8f07 0x87418847858352 0x1be410e87548f0f 0xdd41b786010c0a) (w 0x2323c4c08b0c06 0xe2c04d830d00aa 0xdd41b786010c0a 0x193c35f478b8c06)) (q (w 0x87c18f87850c0e 0x18442d382910b72 0xe3404f860f0c16 0x12cc25a84af0142) (w 0x1b7c3c386010dae 0xd3412a86090eae 0x193e01687890f16 0x18041c5834d0619))))))) (q (q (q (q (q (q (w 0xddc1bc86050c06 0x193e32785ff06e6 0xc3a35fc0a9038d 0xe2c18747898662) (w 0x1d4632787510f17 0x1c9c158806d0149 0x8e43a781ff00f6 0xdcc16785ff051a)) (q (w 0x1b5c3028311061e 0x1d3e32787570ea2 0x1d4614682ad0f11 0x18123c6c6db0515) (w 0xdd4300836f0ea2 0x180c1bb85ff0c9e 0xbc40ff474f8e9e 0x1d3c13a83110472))) (q (q (w 0xbc632785ff0516 0x181430183670f11 0x1d3c178837306ee 0x180c1b2878c85e3) (w 0x1b5c1bc83750bfe 0x193c3a782f10c02 0xd9e327828e85e3 0x197a3a7c64f069d)) (q (w 0x13bc2b181d10e8a 0x15ec2bf84cb0986 0x1e1415181e308fa 0x18442d385b908b2) (w 0x1c4c04f860f0c16 0x12cc25a84af0142 0x129c3a782d90c1a 0x173404585ef0eae)))) (q (q (q (w 0x1b7c110860700f6 0xde430082f10c06 0x1db2261c3670bfe 0x864261836586ca) (w 0x17fc1bc86010dbe 0x86630182f106ce 0x8641bb828f0bfd 0xc7c23f42198c9e)) (q (w 0x53c054814c86cf 0x53e1c68218829b 0xdbc301821d0dbd 0xbc430283730bfe) (w 0x18220a7c14f0dae 0x4da10cc6070722 0x15541f042f18202 0xace15986d88987))) (q (q (w 0x332272c56b09c9 0x1a440d344ef81b2 0x12722b5c0530ac7 0x13f2265c4cb0b16) (w 0x13f60fb80010e5a 0x69a2bfc0df015d 0x14ec2b4464f82da 0x1b5e16c830c8d23)) (q (w 0x115236cc339061d 0xec41ce472d82da 0x1d3e0b181a08e8b 0xe023a8c4590d15) (w 0x14942cb47578cfa 0x1e1625483410edb 0x13f23c4c36f06ae 0x112a122c2450492))))) (q (q (q (q (w 0xccc186478d8732 0xd3c016825e8f1f 0x60c223847284bf 0xd0426585228f23) (w 0x148e1fa83dc8997 0x39400b82370041 0xc1c37683848043 0xb2416084fc8ddb)) (q (w 0x2407b80ae8f27 0xca433884808f2b 0xb3c12e4671877a 0x86c188479783fe) (w 0x1e6e1ab83468f33 0x4da3cec2b7089d 0xb414747478e8e 0x165e2cb84a88f3f))) (q (q (w 0x1e861a286c90701 0x14e233bc6770a55 0x5b422646918d22 0xefc154841e8f47) (w 0x1ad635a81948f4b 0xe022cdc59b0951 0xe1228dc51b0cda 0xca41c0466d8536)) (q (w 0x150c1cb83a68f4f 0x1eae1b187568f53 0x165a3d6c1190209 0x16362c6858f8b1e) (w 0xd5c3ab47af892e 0x141628281f68f63 0x5c228fc53b0a3d 0x1c08241718206)))) (q (q (q (w 0x13242cf47b382e6 0x220eac4a903aa 0x162c24b47b584b2 0x13ae27d84ea8f6f) (w 0x1ad602e81af0d69 0x14e429d85910939 0x73a3dcc3810b23 0xae414747bb83c6)) (q (w 0x1efe189830c8f7b 0x119a3e0c6c90705 0x1a8c254417b82f6 0x1a8e1de83a688cf) (w 0x2ba3e1c0df0349 0x3041da47c582fe 0x11ac0b2844c8f8f 0x140628081f68f93))) (q (q (w 0x1f2e1da80190445 0xee23e6c21f0771 0x13c234dc3b30d36 0x163e0e884f18b1e) (w 0x1ea23b9c2510ee5 0x1e4c25e83bf0a5e 0x924164800d0002 0x194c1428303060e)) (q (w 0x16542a7850b0a2e 0xdfc29c85310a76 0xefe14f820706e2 0x7da1e8c0dd07a1) (w 0x60c23a45038a06 0x100a285c44b08aa 0xb041224403821a 0x14540fb42c18592)))))) (q (q (q (q (q (w 0x145638483848593 0x1f1228bc53b0a55 0x13c40e7452b8226 0xfa4017825c89e3) (w 0x1c3c2a5453987d6 0x152e33e83828a77 0x1656254876d0689 0x194a384c2070501)) (q (w 0x1b94181470f840e 0x1ea6016825c8edb 0x1c6200ac0db0029 0xdbc3cd40db80a2) (w 0x174633585d08e33 0x1ec2335c3710dd9 0xdbc3d046ed86de 0x1bc60a786f08f37))) (q (q (w 0x225ec4bd0001 0x134c0534001897e 0x134e26b80a6897f 0x442053c4d9014d) (w 0x13dc0f9411189ba 0x7de27f81f683e7 0x442254c59f0951 0x13ec26741118ace)) (q (w 0x134627d84d0899f 0x141a26bc5870a7d 0x161c0f944d98b0e 0x7de2c481f683e7) (w 0x150226ec5790a01 0x157c26944f78abe 0x12f629784bc89a7 0x227dc52f0a05)))) (q (q (q (w 0x37434f400189f2 0x13fe179879089f3 0x19d2280c1ef0e49 0x6400445038eda) (w 0x14be12387088a0f 0x113229fc5250a19 0x1a222a0c2e100ae 0x158a2afc3c10786)) (q (w 0xafc2294567800a 0x1134179845488a7 0x1274366834685e7 0x107a2bcc1e306b6) (w 0x42a2458788ce 0x167e15f844e8b13 0xd1a33ac0050119 0x884004469f8cee))) (q (q (w 0x1c9616e83108e13 0x9123b6c2210621 0x14fc1a042cb8596 0x1b3636683448a7f) (w 0x1e461a2870b0609 0x15ce2b985170689 0x126a3d0c5170a9d 0xa1a366c1e30d9a)) (q (w 0x10dc1a247b18a22 0xa0221bc49b0f76 0x1052350c41f0d42 0xfa43e7c3f10232) (w 0x1f4e02e83048fa3 0x43c20084fb0ab5 0x10061a6828e821f 0x1a222adc35b0d99))))) (q (q (q (q (w 0x107a1fec3ff07fa 0x9543e846cd87ea 0x1f5615f830c8fa3 0x159a21bc35b086d) (w 0x91c3c2456780ae 0xf2606a83c88f0b 0x15723ebc38f0881 0x804187455d8982)) (q (w 0x142e1cc850a8fb3 0x12023edc39907d1 0xb44225417b82f6 0x5ec23d446d88da) (w 0x1f7610b83b682f7 0xa023efc46f0899 0xb323f0c26904ca 0x13e1818307009e))) (q (q (w 0xb3623d83c908fd 0xfa20afc18b02bd 0x100a0c5c40904a2 0xef420f842504da) (w 0x9b413283dc8793 0x9b606d807284cb 0x100e1dc82350769 0x6823f1c221061d)) (q (w 0x81c18147e580a6 0x1fa615f83028fcf 0xd8c0f185910705 0xecc00c80ca8b23) (w 0x5fc0bb47eb876a 0x3243f6c1a7034a 0xcdc19681fe8fdf 0xf361e683b28fe3)))) (q (q (q (w 0x5d60ed805302e9 0xb2a3f9c16b034d 0x1b241a342cb8586 0xb1c3f347f58702) (w 0x5b407d81da8fcf 0xb7e16f84548fef 0xd3a348c6910705 0x1b3213dc27b04e6)) (q (w 0x150422546cd853e 0x10de0f184368a83 0xe9a3fcc24f03fd 0xc3a3fdc2010722) (w 0xc6c3e947fd843a 0x1ffe15583828fa7 0x2006113801700e5 0xc141818011041d))) (q (q (w 0x83e10d830e8023 0x1a5a401c2130515 0x19bc1c048058802 0x4c284820c8cdf) (w 0xea2009c3a903ee 0x119205ac3c3016a 0xeda0fbc4fb0aee 0xbac0fb420d8776)) (q (w 0x964147417d82fa 0x142616e830c83ef 0x125a403c4690895 0xa2a0bec49d02fa) (w 0xabc39b4809849e 0x202e10882908e6f 0x15da33dc67b0901 0xc641c2457789f6)))))))) (q (q (q (q (q (q (q (w 0x203e10f8292901b 0xeda079c0f307c5 0xb8a408c0c9043e 0x8f434d481385de) (w 0x84c1e648158766 0x205e13b81fe879b 0xc0a182c2c70609 0xef42124819858e)) (q (w 0x1cfe33c873e9037 0x20761a0870b0611 0x14ba40fc4c703a1 0x1642410c2470a7e) (w 0xd8c3dc48238556 0x8f407183d48f73 0x1a6e1cc869a904b 0x127c23a80ad0829))) (q (q (w 0x4d4063839a88eb 0x10a4099449f81fe 0xe641f8482787de 0x20ae0f1849c9053) (w 0x1e1c10e8763061d 0xf141e383fc8ec7 0xd0e3648342878b 0x93c33143c78706)) (q (w 0x198e1ac879a87fb 0x1b2617c82ef0895 0x1b22416c42b0265 0x514099482f8732) (w 0x1d1c06781369063 0x2064163870c9067 0x4d439a81368e1b 0x20d602a834e8e6b)))) (q (q (q (w 0x1ca241bc0bd0769 0xd0c1c047298dc6 0xd2438583028687 0xfac139825c8e17) (w 0x5ea41dc3f11073 0x1a041d5417b8aee 0x1f3a2bbc3bd0902 0x1132340c7db0732)) (q (w 0x4c23e7c16708d6 0x394011483d817a 0x874148407180e2 0x1396272812a907f) (w 0x137e3b480f109bd 0x5ca420c813061d 0x210e22a844b0306 0x15c614985710521))) (q (q (w 0x1cd2422c1bb0149 0xa42423c1370056 0xfec24c46558caa 0x212e16d875e9093) (w 0xb64225818308a9 0x21340b98454909b 0x3140d2484d85b2 0x214603780a4909f)) (q (w 0xecc1dc80dd0195 0x1e1c177830e8197 0x1eb41f44853843a 0x85c0ff47ad87e2) (w 0x2ac06c876e90ab 0xfba3b7c7ed019a 0x2166121885787e6 0x49a42dc56f087d))))) (q (q (q (q (w 0x56c0c941278dce 0x1d8432a879890bb 0x8d418746558436 0xc4c3ec4761847a) (w 0x8e611c880a8fb3 0x1262405c0e910ad 0xad4113472b8e56 0x5540ef81cc856b)) (q (w 0x7640d341df83da 0xe4421e4857826e 0xfac13983f090bf 0x2186103828484e7) (w 0x4b2431c2a30849 0x1bf42ef44e189c2 0x219637686028dfb 0xfaa433c3630701))) (q (q (w 0xa7c2ff48698816 0xd343d4486b883e 0x1ea60ec827307e2 0xd1a3a5c74b0951) (w 0x1f0625383590f82 0x1e6a436c3190f35 0x91c3e0486f858e 0x1cae395847c90e3)) (q (w 0x69a439c0f5015d 0xef439548758186 0xbcc355472b87ea 0x21cc09b4877889a) (w 0x7b42f786fd10f3 0x4d437e487b8bbe 0x2740a8487d81be 0x91c15087c090ff)))) (q (q (q (w 0x1e6c229860c9103 0x1c9c30083190e1a 0x6c10088810bfe 0xd6c04f806b0c0a) (w 0x22c03c86030b9a 0x61c1eb839b094e 0x183c43f814b0b4e 0x5fc0de8135015a)) (q (w 0x7b42f7887d10f6 0x3f400486fd0bbe 0x177c0f685ef026e 0x7b42f780830dfa) (w 0x12d430244538bbe 0xc34300831910f7 0x11fc1de83130c16 0x10f42b6857b08fa))) (q (q (w 0x15c30684590722 0x181c0d4815302de 0x69c22981bb0c1e 0x51409a487d88a6) (w 0x10fc1ad857290ff 0x1e430686030b9a 0x15ce253864f0116 0x182c36383f50f6d)) (q (w 0x180c43f8357068a 0x1fb40f782d90bba 0xc3415f85730bde 0x129c18983190c02) (w 0x1cac04b87748f6f 0x7bc2ee887f0c16 0x193c42f860c8e57 0x15ec2b6872b0bde)))))) (q (q (q (q (q (w 0x169a2b6c7b708fe 0x25c04e85cd1046 0x177443f860b07ea 0x183432785ef03de) (w 0x15b6253856d08b2 0x1804395c06f0619 0x183430182bf058e 0x15ce327808b0ae6)) (q (w 0x15b43dbc09f0c09 0x183c43e81a702a6 0x6cc0dd81b7015e 0x114e30381a908a6) (w 0x11dc247819d10ed 0x21da2b6c4590c1a 0x18342b681c102fe 0xf5c1cd848f08b2))) (q (q (w 0x15b623b845301b2 0x180c2b888810bfd 0x22c2e685a70c0a 0xf5c04b809d013e) (w 0x642f788238006 0x217e2ef80cf03da 0x1d7243ec45301b2 0x11fa3aec3110eee)) (q (w 0xd6c30083190cde 0x1bc2e68605061a 0x6a42538097013e 0xa9c0f286888cdf) (w 0x11f41c1849b0786 0xc8433285310b16 0x1e6c29386c7064a 0x181415f835b068a)))) (q (q (q (w 0x27c33785cd0b4e 0x6a42538097013a 0x3640d980af0216 0x181c2b6845310fa) (w 0x15b606185dc854f 0x2242f7800903de 0xa9c30180850116 0x217a153c45310fa)) (q (w 0x364153860f0376 0x6740e042a788a6 0x17ba229c0d902fe 0x3242ee86f903de) (w 0x1be42f7466f818a 0x177c06381ed10bf 0xa9c337c66f0dfa 0x69c0a981d290fb))) (q (q (w 0x78c2c885df07b6 0x87c37c85ef03da 0x90c1478293052a 0x14c426486c70e32) (w 0x74e2ff84a70a7a 0x1cd443fc5930bdd 0x1c8c3cf86f91107 0x2410f801a910b)) (q (w 0x74c30180850112 0x17fc44282950706 0x74e1b183d7094e 0x180c04580891105) (w 0x169c0e983d71102 0x181404b85cd013a 0x21f4153806b013e 0x74e22c860c80d7))))) (q (q (q (q (w 0x11640d381530ae5 0x7bc2f7864f0c1a 0x1bf40dd860f0bba 0x12d41bf8604854f) (w 0x1184305855f04d6 0x12741de847908c6 0x14c42c583a90936 0xd1c29486c70a9a)) (q (w 0x1c7c1f58243071e 0x774085860f094e 0x17341ad8607023e 0x19bc04580790c06) (w 0xa9c058819d03b6 0x6cc05780fb0376 0x17740f785ef036e 0x47e03586090dfa))) (q (q (w 0xee2153c3630f6d 0x81c30043b98732 0xe641da44618c0e 0x7b40d985de88c7) (w 0x37c23cc5ef015e 0x4dc09a80ff01f2 0x180c15383468abf 0x1d404285170b9a)) (q (w 0xb41d480090a9e 0xfbc1de838f0486 0x51408e860b07d6 0x129c0d980c3015e) (w 0x364058806b0c12 0x47c097866f0c0e 0x6140ed85ee854f 0xa9c2ef81c103da)))) (q (q (q (w 0x183c06c811f025e 0x3e423c42a788a6 0xaac1e3447981fe 0x27c30086050602) (w 0x15340cb83ad0eee 0xd1c296852909d6 0x17340a9844906b6 0xe3c1ce82430c06)) (q (w 0xfbc045807903b6 0x17bc30585a707d6 0x4540a28143023a 0x177c06780af03da) (w 0x129c15381bb037a 0x19bc30380b10352 0x157c06c84790266 0x1ae08f806b0c12))) (q (q (w 0x704067c18503b5 0x7b42f784ab08a6 0x11e403586110bbe 0x113a08fc55f01b2) (w 0xb422b800900aa 0xea4330857b08fa 0xfbc1de838f073a 0x51408e860b07d6)) (q (w 0x314057860f0c0e 0x6cc0dd80c3033a 0x36423c8133023e 0x47e0d4855f0162) (w 0x4c20cbc4ad0c15 0x1802153c0df01b2 0x110415f82c70eda 0xd641a38527038a))))))) (q (q (q (q (q (q (w 0x18141c7839d0486 0x183425783eb07de 0x54c0b686030b9a 0x76c37c808b00f2) (w 0x2bc07d840f03d2 0x7bc0d981b70bde 0x129c08f85dd0dfa 0x129208fc06b0c22)) (q (w 0x9840fe827108e6 0x17fc13c828e8603 0x53409088810062 0x1734180809d0b4e) (w 0x21c04580790c06 0x181425681e90c12 0x2bc0dd81d9095e 0x1ac30881b3036e))) (q (q (w 0x67443c811f02da 0xe1a018c1b70366 0x173425085a706b2 0x181c00c809d0c06) (w 0x19bc37c808b00f2 0x18143058031034e 0x183c0d484af095a 0xc603586110376)) (q (w 0xaac21183590d21 0x12bc2d386510c0a 0x4cc30185cd013a 0x474305808b00f2) (w 0xc41f984110232 0x2bc0358611094e 0x29a018c1b3036e 0x99c21284fb0282)))) (q (q (q (w 0x169c1ef83e30556 0xafc220809d0396 0x1974192832108ba 0x15842bd848108fa) (w 0x152433085530ade 0x4861de83910752 0xeac1c282010885 0x169c33086c50556)) (q (w 0x274037857b0b06 0x1834226845708fa 0x181c1cd83bd0242 0x129c0d380b1018a) (w 0x183c08f86090352 0x6dc057810b0376 0x18140f785dd0366 0x1844256860b095e))) (q (q (w 0x674423410b80d6 0x7bc2ee811f0216 0x1832018c0310bde 0xb1c436410b88aa) (w 0x50634685288243 0x208c2ff821d0c01 0x183c37c88810242 0x17bc08f8609037a)) (q (w 0x169c01885df03da 0x27c3028359013a 0x21ca08fc0970b9a 0x53609b813501be) (w 0x2bc43981e902e9 0x1bf408f814d01b2 0xc42ef81ed0bde 0x47e306806b0c22))))) (q (q (q (q (w 0x53406c84ab0381 0x4bc24f844c829b 0x274256815082eb 0x76c37c8175026a) (w 0x2b40bf8187030a 0x180c08f814d0156 0x177c0f685ef0dfa 0x22c03586110062)) (q (w 0xc42ef81ed0bde 0x1ae18782e08063 0x47e09b80f90e69 0x3e40a6c40f07d5) (w 0x33e0bf80ce82eb 0x6f615082ab0c2d 0x7061ab83590bb5 0x16942e588810be9))) (q (q (w 0x2240e5c5f90be2 0x2140e54279810e 0x72e13c80090106 0x23213cc6f90bed) (w 0x5dc04b872b05b2 0xc060d9800510ea 0x69c1c3c66f0ac5 0x71a1e3c00900a6)) (q (w 0x364208c0a50666 0x1fc2221c0ad034e 0x110c02581c70562 0x8406c80ad022e) (w 0x69c0628225025e 0x19c430542b18466 0x12c30782950576 0x181c01987f10c0a)))) (q (q (q (w 0xff61fe80a10b72 0x1d6c1c4824f051d 0x4241fe830d014a 0x31409782250562) (w 0x1d40d484a7078e 0xc44010830d0466 0x2402981a700aa 0xe2c42842b18062)) (q (w 0x182a1e3c30d0296 0x6d430783c70aee 0x1d40d48607015e 0xc3418980d90162) (w 0x31402a83110402 0x10421e3c053034e 0x4cc1e380ad0286 0x69c06c80750062))) (q (q (w 0x2402a830d00a6 0x14c0d383870562 0x91c2bc42b18012 0xc4c331876a878f) (w 0xff630185cd057e 0x1df2208c7130755 0x145c378844386b6 0x104630184110a9e)) (q (w 0x50c30781b5015d 0x294331804b0652 0x89411884110c0a 0xff418782010042) (w 0x16e42e686030c0e 0x22401380770062 0xafc06c80b10562 0x6741c380c50ebe)))))) (q (q (q (q (q (w 0x1241c680a48043 0xe1c010879f0266 0xac403b802b0062 0xca42da4021833a) (w 0xca42df40278bb2 0x4dc43f419d8c5a 0x86158802b0042 0xac625382a10a29)) (q (w 0x183a1c3c4ab0c21 0x5fc0d343fd8966 0x21fc0e380c30823 0x4d443f44538062) (w 0x114c239c0df01b2 0x2ba24fc02108f3 0x6d443f80c3023e 0x840018473093e))) (q (q (w 0x11ce0f685de8043 0xd642e5449f8bde 0x1c1c14144a18bee 0x13042a283948a2b) (w 0x157e12382808a93 0x127a2b9c2dd0ebd 0x6442045778042 0xa7c43845798eee)) (q (w 0x180c2e685ff0c12 0x12cc25886050c16 0x22c3b180cf01fe 0x15dc043800900f2) (w 0x4d20e1c0310386 0x70c0df80df01b2 0x30c42b41bf8062 0x15dc04381bf0012)))) (q (q (q (w 0x1a820dfc5770106 0x182c12382a307ea 0x70e25386030c22 0x1c22d2c7b10a51) (w 0x1c6187801b047e 0x173211fc2d303fd 0xb4e30186050cc6 0xafc18783130666)) (q (w 0x1e400487770032 0x71c043808b0106 0xc42bb80d9019e 0x1c4c0e186088b6b) (w 0x17fc3d484af096a 0x69c04585a70c0e 0x8841ce8201043a 0x193c3f980870012))) (q (q (w 0xe2c18641c38dfa 0x21c00480710386 0x1bf42bb87f30142 0xb2a038c5b5037e) (w 0x199424083470782 0x14c429a860f0d8e 0xd6433183810916 0x17342ff860d0c0e)) (q (w 0x1e1c18986030c0a 0x6a4253830d0eda 0xfc430441c38016 0x149c0e284410722) (w 0x18343038359068a 0x129c30186050b9a 0x214c3cb87e3073a 0xb8c0fd81fd05de))))) (q (q (q (q (w 0x1e400481c3057e 0x1fcc32780870116 0x16d40d381530aee 0x1c603881bf0dfa) (w 0x7640048777034d 0x15da0e1c083010e 0xe2c16942cb8106 0x69c00c830f0626)) (q (w 0x22c03c81d90012 0x70c15f82cb010e 0x6fc2bb86fd00e2 0x129c29f828680e3) (w 0x174c1b1862e8387 0x129c3c841c18382 0xb4e28d83048597 0xd1a1e0c3910bc9))) (q (q (w 0x20ea28dc4a70b4a 0x115c2cf453f81fe 0x167e227860c8aef 0x4d22b2c1c10ac9) (w 0x3e443445a5818e 0x5bc0b180af073a 0x172e14f83828b6b 0xa022e9c3bd0841)) (q (w 0x57a2edc3030dd2 0x11020afc179009a 0x91c1a34179838a 0x161e1fa85868be3) (w 0x19a22fcc0f107bd 0xed2119c23d0466 0xf543f543cf879e 0x1a4605480f90c2f)))) (q (q (q (w 0x2f41da80e30269 0x88c00282e08d43 0x1ba60d281728447 0x7fa244c4890349) (w 0xa3a1e5c4090796 0xa401946f184aa 0xe44346859a8053 0x1dae163881c8d1b)) (q (w 0x16da0f7c1ef0d3d 0xf522dbc5eb063e 0xc7c2e0423b8476 0xc6c31c45c18632) (w 0x16f22e3c5c10b8e 0x5da2dec61f0652 0x111e0c1844700ae 0x16f62e385bd0c41))) (q (q (w 0x171e18684470341 0xf4230fc39b08a9 0x171c062848d046a 0x1c4258830f034a) (w 0xca418d860f0c02 0x171e18985b90c0a 0xeac1ad87a10689 0x181c36f87130c06)) (q (w 0x2c406280c30b9a 0x69404d8201057e 0x1804010830f061a 0x18442dc860f063e) (w 0xc4c2e384af0966 0x21fc23984a70392 0xf4424640218392 0xac32e88310c1e))))))))) (q (q (q (q (q (q (q (q (w 0x240fd82f505f6 0x60402880db015e 0x1b0c38240518626 0xd8c0f182ab0936) (w 0x1234308860b08ae 0xc6430784ab0962 0x90411b86d90c02 0x144039801f03f2)) (q (w 0x25c30285a70b9a 0x2e406280c3013a 0xc4c2ef81a50342 0x7b4010887f0062) (w 0x86010809f0392 0x14607180dd0269 0x1e7c01584310265 0x12419c80a481b7))) (q (q (w 0x7e4130865683db 0xe440a08348846f 0xc120a0c4a7048e 0x3e441842f586ea) (w 0xc161bb852e85f7 0x1fba297c3770fcd 0xdd438545c7800a 0x176e1bc85da8c43)) (q (w 0x206234fc3710fa5 0xcdc32c470b86ea 0x172e1b985ca866f 0x1c3232cc3770f09) (w 0xde4410470d86ea 0xdd61ba876a8edb 0x1d4a180c0030601 0x30c3f6475385e6)))) (q (q (q (w 0x1e1616386628ed7 0x1e4633483990f95 0xea23cbc02110dd 0xc33a47a18722) (w 0x1ea625387b88ceb 0x1ec630d82a10b65 0x1ede2d182a10b9d 0x4223d4c1e30f51)) (q (w 0x4cc1f2802f0232 0x26401447b9851e 0x90402581f9022e 0xa842d3813307a6) (w 0x2e427c82910bfe 0x21ec09a8295018a 0xa60e4887f08e6 0x4cc06181010011))) (q (q (w 0x1ea42e64117826a 0x17fc15085a70132 0xfcc3dc86110c0a 0x8421984ad096a) (w 0x13e60e4887f052a 0xa627c84b10051 0x13e601084a70709 0x11fc0c384590b3d)) (q (w 0x6840d48031038e 0x8406280b90b6a 0x183c23981c910fe 0x5bc0e9847e8b6b) (w 0x16d40d281a70352 0x13e429a866500aa 0x12b4302860f0c22 0x11cc01084b50962))))) (q (q (q (q (w 0xd5c09040298052 0x12b4302860f0c22 0x74e30184b50962 0x1aa401884b1038d) (w 0x183436f81d289f3 0x2e408480ad09f2 0x72443f81350266 0xa42398007000a)) (q (w 0x180403887e48053 0x1bfa014c4730052 0x74e09981350186 0x72443f802908e6) (w 0xa3c15a82928053 0x2402b875e856b 0x190227cc0710342 0xc3a2dac61b040e))) (q (q (w 0x99c1df47a9844a 0x1ee60b781a6877f 0x11341cd8055022d 0x45e09a80c5089e) (w 0x1e523e5c0f70011 0x1f2a3cac16502de 0x11ac24280af0d52 0x30c0998795022e)) (q (w 0x72443f81350172 0x12cc302411788e6 0xf7a3e5c6bb08d7 0x2ba3e9c61107ea) (w 0x68430481b501f2 0x180c02982c70282 0x2c401586df0012 0x181c10380c30172)))) (q (q (q (w 0x72443f8473018a 0x4d409981170c1a 0x13e208bc1c910fe 0x9f408b86010056) (w 0x4d406180c50266 0x45e0e4887f08e6 0x89e2b88237044d 0x6fc0da80af01f2)) (q (w 0x1b7c00480530342 0x30c05c80c50056 0x17fc0e4887f08e6 0x21fc09a8133022e) (w 0xd643cb41178392 0x8de03d8602837f 0x2406184790349 0x21fc2398089010a))) (q (q (w 0x1bfc09944798392 0x6840d280530186 0x14c0e9479780e2 0x17441c6860483a7) (w 0x81c2ff8291052a 0x198436283ab0402 0xef4240857b0b06 0x2c433781a90c0e)) (q (w 0x8423c81a70342 0x1e5c30081d30c1e 0x21fc08b80290c16 0x4ca014c4730392) (w 0x100c1ea41178056 0x1ca418341d3876a 0x100e2538207077a 0xc3c17786df05c5)))))) (q (q (q (q (q (w 0x160e06280c30ebe 0x22394c4490739 0x1fd23cbc1a50186 0x95c30187e786b2) (w 0x1d3c04c85cd0f2e 0x17fc2398021094e 0x164c0a38143015e 0x114a12bc2430052)) (q (w 0x1832229c4730392 0x154301844f037e 0x2404c85cd010a 0x61c300879f08a6) (w 0x95c0da817f00e2 0x51c0a1828f015e 0xa423985a70bfe 0xa54155829f0b26))) (q (q (w 0x30c12a8734837f 0x71a12bc009011a 0x54405684538966 0x14c0d081a701b2) (w 0xa3c04f809b04ae 0x169c15185ff0c0a 0x164c01484730392 0x95e0df8295082e)) (q (w 0x95c3a7c0a10c09 0x1e7c2ff4257837e 0x181405085a70546 0x6fe12b81bf052a) (w 0x95e2d682a30c29 0x10522d6c1e309e9 0x199a3f7c3eb04e6 0x6fc01481390042)))) (q (q (q (w 0x24061811e8ccf 0x1fce2c984730392 0x129c2b486c50f95 0x164c0a185a70042) (w 0x37c23981b5015e 0xb41f747cb8052 0x12ac30887690c12 0x1fcc08e81bf0272)) (q (w 0x11cc0da80af0226 0x1f2e3e5802901be 0x1f2c03a84b31089 0x183c0da80af0286) (w 0x164c014847301be 0xc12c84ba8f97 0x1fd63f287968fe7 0xaf400f833b04d9))) (q (q (w 0x1dc1c68049014a 0x1d1c0d082390f3e 0x9b63fa80030056 0x9b440cc02d0975) (w 0x11cc2ff87f50006 0x9b620b85930052 0x1c1c2b08769070d 0x6fc0148139060a)) (q (w 0x1734331846a903b 0x13e43af8077057e 0x11cc01081a50186 0xefc21148218b26) (w 0x1b8c262870f0e16 0xdfc29885370e0e 0x12ac302861106ae 0x4e401084a70966))))) (q (q (q (q (w 0x207410381bf0052 0x9b413e88210c02 0x181a136c6030742 0x164c239826d109e) (w 0x1b7c002879684db 0x164c239826d0112 0xd22136c7cb0c1e 0x182415f837f848e)) (q (w 0x47430083ef0622 0x2842ff8151040e 0xe1401686050526 0x11e43f286030f2e) (w 0x198436287170402 0x10942b085690d8e 0x2c405c812f077a 0x129c42781a50c0e))) (q (q (w 0xa409c84730042 0x11dc0df84170b26 0x31430341bf84da 0x199c0bf83bd034e) (w 0x6a401880df038e 0x164c0148473037e 0x6920dfc26d08ee 0x51405784730822)) (q (w 0x164c0df860b0292 0x164c062826d8052 0x1f042e643bf88e6 0x181404280750c06) (w 0xb414a82b90012 0x182c14982910486 0x7b40394411837e 0x1fd40c08077014a)))) (q (q (q (w 0xad400f80710342 0xae41448231055e 0x2bc0a583bf08e6 0x6fc3058149028a) (w 0x7e20880290b26 0x682039c4a70fcd 0x1cc43d418180e2 0x21403a86030b9a)) (q (w 0x1e7c14780090486 0x182c01085ff003e 0x12b4308401f837e 0x182c010870d06b6) (w 0x12d40524021837e 0x1aa40c3844e83db 0x173410380210c1a 0x15403a86010c06))) (q (q (w 0x2427c8163010a 0x2bc1df860708e6 0x6fc3058149028a 0x7c13e80290b26) (w 0x68401881ec8463 0x2bc0a5847302ca 0x6fc3058149028a 0x892014c0290b26)) (q (w 0xb94171858303f6 0x820dfc59308e6 0x1d7c3004021840e 0xa430681bf0042) (w 0x1dc09b86030b9a 0x8c4003802b0112 0x9f41df86070b26 0xd5c308401f803e))))))) (q (q (q (q (q (q (w 0x7c061826c8043 0x21da00fc59308e6 0x584057402982da 0x7b622c85ea837f) (w 0x11f2112c5b70bc1 0x3fc0994231877a 0xa2625387fe84db 0x68215ac14b0265)) (q (w 0x1e9a15cc0bf037e 0xa8c3b442e5894e 0x104618f82f4877f 0xfaa211c11503b5) (w 0x13d2239c7ef023a 0x15dc24d44798b1a 0x145c2c584a7868a 0x13d227cc59d0cf2))) (q (q (w 0x65227ac3810d86 0x58c0cf453782b6 0x67e00f885c82c7 0x4a609484e30505) (w 0x166a093c1270951 0x7c27844e3803e 0x15a60b387de89e3 0x1e8a0a6c0fb0299)) (q (w 0x113a014c029090a 0xbe43554485890a 0xfac214847285f3 0x160e0ac819a8aef) (w 0x17e22c6c6510c15 0x5b4227459387ea 0x178605686be8b6f 0x13ea333c81f068d)))) (q (q (q (w 0xd7428244fb86ba 0xc9433646bf86c2 0x13ee1b084fa8cdb 0x1f32361c0c90349) (w 0x3ac2604707818e 0xed402881d28e1f 0x6b40d584c08f47 0x108a1ffc3ff0f4f)) (q (w 0x404099442381fa 0x1f362aa83de8f97 0x20d23f2c3570705 0x30c09a47e784aa) (w 0x1ef612a87bc8fff 0xf3a40ec01f0cf1 0x1f3427143cf817a 0x93c1f747cd87ea))) (q (q (w 0xbcc170481f8812 0xf6c1a3482188aa 0x149425343db893a 0xaac3f244a78dde) (w 0x208e1ac83448fcb 0x152a41dc15b09e1 0x64a420c01f06b2 0xea2059c1ad0166)) (q (w 0x3c43a541ad872e 0x135c1c9474b803e 0x21dc0d044bf897e 0x214601583f0908b) (w 0x215e089811d07dd 0x1f1a42ec3910881 0x5943ef47c781ce 0x15762ae840490db))))) (q (q (q (q (w 0xe442cb855307c5 0x2196432861090df 0x21c632683570c59 0xe0c18c82a10c31) (w 0x4d42ee48738702 0x4e4058812510eb 0x21e6189879a824b 0x19aa43ec2070e71)) (q (w 0xc5e10183170536 0x16c2335c2b50c15 0x21ce43983810632 0x220e2ec87b71019) (w 0xd8c32687b11019 0x16ba406c8731106 0x6f60de85a9053e 0x184a2d4c31b0b71))) (q (q (w 0xe041c283570542 0x21ce0a181328b5f 0x4d23acc7590b71 0x22160a388838172) (w 0x2ba334c6690c19 0x19fa0f3c1e903ce 0x96c1f74887853e 0x17fc01c85a69113)) (q (w 0x16cc1ab85aa9117 0x16ce0a984f08b57 0x125c24d826b021d 0x60e0c180ae821f) (w 0x6820d6c4d70359 0xeb20d9c1b302ca 0x13540d84497871e 0x126e1ac85cc8363)))) (q (q (q (w 0x1e8226ac113015d 0xc6434544d7816e 0x16ec1948618911b 0x16c419485a08b77) (w 0xe041c185bb0542 0x16c61cc860c8b43 0x16ee2e483290c99 0x223e2e783630c35)) (q (w 0xe141c083570f61 0x16841ab85ba9123 0xbb40bd48939122 0x1d763ae81a485db) (w 0x16ac317819d0b5d 0xc3a0cec5a11126 0x7f419e45ab902a 0x16ae10d85aa8b5f))) (q (q (w 0x1dba449c23b0521 0x22562b387ed0032 0x145629882a10a29 0x17d2341c21b0d05) (w 0xaa417644a18942 0x1d5c34a857b054a 0xbb61de86790cfe 0x119e09f846710c5)) (q (w 0x3323a0c3bd0e81 0x3c43a440cd8032 0xfd43d747498486 0x1ec41b187b6912f) (w 0x1ede3ab867f0f63 0x1632361c6c30011 0x7c0e7458d8246 0x74600f81d0839f)))))) (q (q (q (q (q (w 0x7ca0e6c01f0399 0x7c3dd41f3803e 0x1a4e00f86928f77 0x157a1bcc37910c1) (w 0xdbc411455f86ee 0xdce1b9866c9047 0x137a336c36f0fc9 0x7c33344df803e)) (q (w 0x75600f81d48ccf 0xb4a2c7c01f0b1d 0x7c21b42d386de 0x72e00f81ca86df) (w 0x14da1b8c3711019 0x7c40594437803e 0xdde1bb85f08167 0x14de04585790df1))) (q (q (w 0x73a08cc119015d 0xfd431941cf8992 0x17c6100873c8af3 0x18dc31d856508f1) (w 0x1adc2a446378c72 0x15261fa85930d7a 0x137a2c9c2a306f1 0x2e437d44df8546)) (q (w 0x17cc18c85f68d6f 0x19042da868c8be7 0x16d632586230c8a 0x1e0a013c0270ba9) (w 0x137a311c2d90ee6 0xc4c3ea413f827e 0x16b61ad85ac89bf 0x17ea320c0f103a9)))) (q (q (q (w 0x2c438b45f38be6 0x15943ab45fb8402 0x7c2f7464b86f6 0x5ae0b585628d7b) (w 0x1c8237dc3290b71 0x4cc1f7828f023a 0x1fb2390c10104b2 0x12da3b9c1a700ae)) (q (w 0x7c42f478386f6 0x1f9621a876e8fab 0x1822406c2550f59 0x17fc0fb828d0ff6) (w 0x19fc1768887052a 0x7de2cc8581077a 0xdf420f83d90791 0xc841de8349068a))) (q (q (w 0xb643b7437d864a 0xafc1d3837d0c06 0x1804187830d0402 0x16040fb83130632) (w 0x16742cc85610a2e 0x181c1de848f0cf2 0x17321bec02d000e 0x18223fdc35900ea)) (q (w 0x180c34b88350e92 0x221c1a885ff0ff6 0x154247875705da 0x15432e85970aa6) (w 0x17bc2ee837d0012 0x1e0c3ea86f90c0e 0x7dc303437d8c16 0x180c33b882283ef))))) (q (q (q (q (w 0x7dc32e82bf0b9a 0x123c01680770112 0x2ba0fbc7d50f06 0x1c5c058811f02c6) (w 0x169c44282910402 0x1aec0d482950bfe 0x14c439f867f110e 0x58e2cc85810cf2)) (q (w 0x197418785fb0ee5 0xc4c18c86010a12 0x16642c0800902c6 0x126c30141638c0e) (w 0x58c0fb868e8937 0x58e0fb837d0faa 0x1824301837f0bfd 0x58e0b1860a83ef))) (q (q (w 0xd1216fc16f05bd 0x167428b875709be 0x58e0b1860e86fb 0xb8c0fd82ef0f51) (w 0xdfe017828e85df 0x18222fdc2c710b9 0x1d26303860d0d1a 0x1dba3c1c6ed0c21)) (q (w 0xbbc3af47a9800e 0x19f633e889085df 0x964147882d07d9 0x10ac1f743ed8202) (w 0x40412c87cb051e 0x1fee0a488828fab 0x15de08085770f95 0x240b7856708a9)))) (q (q (q (w 0x1e0e18c878288ab 0x1dba3e5c0570341 0x11842ff476f8ace 0x21943b7865c905b) (w 0x16d23b7c6f910fe 0x180c25d86bd0dda 0x4dc058802d0df2 0xbba2dac02b0ede)) (q (w 0x1c2da80db81b6 0x18022dac1630ede 0x1c2da831901b6 0x192a06dc1630ede) (w 0x16d600486bd00ea 0x1972325c6f901b6 0x192c3b7c00900aa 0xd8c2e640db81b6))) (q (q (w 0xa543cf464b8c22 0x36a3dbc67f0f6e 0x1cec34740db8dbe 0x180a41ac39d01b6) (w 0x20d435e86010f06 0x1e0e41a87a88d7b 0x1af43c183ed05dd 0xe7406d8163000e)) (q (w 0x1dbc41a85b507db 0x1a1c0e843ed87da 0xe7439d87028b6b 0x58c25680db07da) (w 0x1cb402a86f281b7 0x175a1f6c39b01b6 0x54c03b84a10c82 0xdec00488210943)))))))) (q (q (q (q (q (q (q (w 0x180c3ab83590736 0x180418c887f0bba 0x115c34c888c8baf 0x175c029805508a2) (w 0x1146300839b10fe 0xac15a88190395 0x19f20e5c00900ee 0x2401582b51032)) (q (w 0x14c42241cb8396 0xc6422884ad0396 0x36c0b186030c02 0x158a0e5c3ed0736) (w 0x17741cd84550942 0xdec0e5837d06b2 0xfb406d860310fe 0x2bc0b2818087db))) (q (q (w 0x115603b87b688a3 0x128605781b30b75 0x1284301835706f9 0xad4418845108aa) (w 0x72c004802b0ff6 0x58c06d83ed095a 0xad602986b88397 0x1b741cd80db0396)) (q (w 0x72e06d839b056a 0x1c7c0f580cf0d61 0xb4015807f09b6 0x1fe0b684ad0012) (w 0x2640e0416b82d6 0x158a0e0c75708aa 0x70439d865d0892 0xb401583ef080e)))) (q (q (q (w 0x58c0b5887f0012 0x5ae2b580db0396 0x706016802b104d 0x2e40f5c2fb015d) (w 0x6840d3844f030e 0x704004805300aa 0x36c0e5816302d6 0xd3c23087e882d7)) (q (w 0x1d5c3708351111e 0x1fcc30083190b32 0xdb417b830c85f7 0x102417d82d9069e) (w 0xac04083ef080e 0x1fc43f8009005a 0x36c0e5816306f6 0x1c381407f82d6))) (q (q (w 0x10ca03fc16b00fe 0x5142058673052a 0x2e40fd80af07a6 0x115c0d481870d56) (w 0x113c0d081a70cba 0x704004805300aa 0x36c0e5807f095a 0x206307807f82c6)) (q (w 0xe7206dc0050fd9 0x95439e87ad043e 0x30c39a416b8006 0x214c17187868383) (w 0xb443ad41cb800a 0x1d6a171c2ad0566 0x4fa11fc765047e 0x3f4419413f8072))))) (q (q (q (q (w 0x9de13b83e881fb 0x177a17bc14f0cf1 0xfd41e342fb8eb2 0x180c30485ff0c22) (w 0xd3e0a7860b0b9a 0xddc1bdc14f0ced 0x53c0f1866686fb 0x16cc27c43c7848e)) (q (w 0xe0a1f6c14f003e 0x53c15080390a2a 0x53c05b84e0880f 0xfb60f183ec8817) (w 0x18d2219c66d0b4d 0xa7c31544498af2 0x91c291444f8c26 0x11560a7881c88a3))) (q (q (w 0x14f2250c14b0269 0x182a0e7c153039e 0xa1a26dc5ff053e 0x18242d382470072) (w 0x1872270c14f0bfe 0x112431d44f98442 0x53c29283448893 0x15ae119877a8a2b)) (q (w 0x13922bcc14f0b31 0x169c2c682a30072 0x53c2ca40398c16 0xae01586b289cb) (w 0x1eea2cac1e90fed 0xc0a2ccc5ad0d0a 0x53c1c24303829e 0xe060a78380870b)))) (q (q (q (w 0xd121a3c14f068d 0x53c1a04345829e 0xe0e0a783828683 0xc22183c14f060d) (w 0x53c1a44309829e 0xa0e0a782828693 0xa02142c14f0509 0x53c1434281829e)) (q (w 0x132e0a784ca850f 0x1aea2d6c14f0ead 0x53c3a845b3829e 0x18ae0a786708baf) (w 0x156a320c14f0d69 0x53c281455b829e 0x199e0a7868a8a07 0x165a254c14f0951))) (q (q (w 0x53c2ce4597829e 0x166e0a7859a8b3b 0x13a0eac14f03a9 0x53c1b7404f829e) (w 0x19c60a787e086df 0x422c8c14f0b21 0x53c33f4011829e 0x7be0a781ee8ce7)) (q (w 0x1a322c3c14f0b0d 0x53c2a54677829e 0x19e60a786948a97 0x1eba094c14f0251) (w 0x53c23c467d829e 0x13c60a784f088f3 0x1f32271c14f09c5 0x53c1ed467f829e)))))) (q (q (q (q (q (w 0x1a160a7874a87b7 0x2102253c14f094d 0x53c4374687829e 0x49e0a781268d17) (w 0x16822c7c14f0b1d 0x53c41d45a1829e 0xbb60a782ec8d1b 0x225a34ac14f0e7d)) (q (w 0x53c2334699829e 0x18de0a7863688cf 0x672355c14f10cd 0x53c33d419d829e) (w 0x1ad60a787aa8cf7 0x1fa27ac14f09e9 0x53c3a4407f829e 0x7de0a781f68d73))) (q (q (w 0x221a0b1c14f02c5 0x53c35246bb829e 0xd0e0a783428d4b 0x1e4a040c14f0101) (w 0xa1c14c8035006e 0xd61038247060a 0xd1201bc09b0b99 0xc9c282414f898e)) (q (w 0x3c409442878646 0x1adc1cf4129848e 0x17840df80df0f8e 0xc16062884f034e) (w 0x1d7a16dc2db0f31 0x165a191c0050ace 0x3c40ea43278dde 0xa24258860a8acf)))) (q (q (q (w 0xb1c1a286c70a62 0x27429b85a70c02 0x7c2f7871d034a 0x14940fb42898062) (w 0xf5c13e83090a32 0x7ca35bc207067e 0x14a437a851109c2 0x7dc310805d063a)) (q (w 0x7ce19f809f0b72 0x17bc22180790b99 0x12ac3074443803e 0x18442ed84e18632) (w 0x110c30283570542 0x1d3a221c207048e 0x169c03c85cd06b2 0x110e00f85ef0886))) (q (q (w 0x28404e85a90c09 0xd0429386e10606 0x176e10382470886 0x27c0f983150b71) (w 0x169c14c82a10c0a 0x149c37083030bb6 0x1adc22183410eda 0x81c13e83d7048e)) (q (w 0x70c020828083e7 0x16c03282450122 0x134428886e10612 0xd1429685290a4e) (w 0xb0402dc31d062a 0x11ac3074065863a 0x1832048c31f0636 0x1e6c3c282bf0b6e))))) (q (q (q (q (w 0x16e4057831b030e 0x6840d3803101b2 0x3ec0ec81810c02 0x180c03c85cd06b2) (w 0x129c29940fb8116 0x1e141c086110c1a 0x16e4057831b03d2 0x77401880cf01b2)) (q (w 0xd640ed81a1034e 0x183c14485b88387 0x18343c281210636 0x17341ac81c302da) (w 0x3ec045860300f2 0x486358853681f7 0x180403881c3834a 0x14ba07dc08301f6))) (q (q (w 0xd1429386e100b6 0xa7416041dd858e 0x144c28f83790606 0x20841c783ad0a9e) (w 0x146c306806502da 0x180c300882d03ba 0x482032c5ff0c0e 0x1d54445806500e2)) (q (w 0x177405085b90b4e 0x30c3378019013e 0x173404580830162 0x181437c800b00f2) (w 0x20b40ee412181f6 0x77630085ff0c0e 0x16e163805b0e19 0x114a0f4c31f07f9)))) (q (q (q (w 0x1b0c0d380e502c2 0x7a4165805d0bbe 0x19bc02d82010036 0x2c03180a503ba) (w 0xc00f85ef0bfe 0x1834163808f000a 0x16e01f86030c02 0x27c30282a10705)) (q (w 0x14c42ff805b0b72 0x183416383450d8e 0x1e1202dc6030c02 0x27430285b90636) (w 0x183402d85a70142 0x177a02dc6030c02 0xc5c304805d01f6 0x1e6c03982c1048e))) (q (q (w 0x28430186050636 0x2c00f85ef0116 0x23e04e85b880c7 0x79c0ed406380c6) (w 0x586372836681cb 0xb1c0f9853f0c11 0x17fc00f85ef067e 0x7a622c861083bb)) (q (w 0x586208845902c1 0xd5c302835b006d 0xa760dc81a08533 0x7c2f7808b0c05) (w 0xb2e3be86048583 0xa8c150887b0c15 0xc5e25a860a862b 0xa0c28685250691))))))) (q (q (q (q (q (q (w 0xa0e18a82c1058e 0x12bc30882990a29 0x182218ec2c1058e 0x17bc160824701f6) (w 0x57c21f4341803e 0x12f4397845b09ce 0x57e124801f048a 0x57c02f83410bbd)) (q (w 0x824371866505ea 0xac429885350406 0xc7430283190ba2 0xb04163833f05fa) (w 0x57e2b78283062a 0x27c2dc805d0821 0xbf42ef85d10c0a 0xd9a101c2c1067e))) (q (q (w 0x194422c804500ce 0xc14308860b0822 0x27c25784b50b72 0x7c2f785d10c0a) (w 0x10d4160833f05fa 0x20b4101803f08ee 0x13342868519050a 0xc540af857d0a66)) (q (w 0x173201fc27d05fa 0x26430285c10f0a 0x11616080a1013a 0x181c1ce808703b9) (w 0x10d4160801f0bde 0x31c37c406784fa 0x14421781d282bf 0x1ab409a839f076a)))) (q (q (q (w 0x222c2ee806702be 0x9f402285a7007e 0x11dc21a801f0bde 0x87c3568570807f) (w 0x198a022c08702be 0x80428140678632 0x1c8c148831f0c0e 0x1be404f838d0b72)) (q (w 0x182c2ff801f0bde 0x12bc3088459096a 0xfe01f82c1058e 0x17bc03c80670b99) (w 0xfc30282c1003e 0x16a201fc2c1058e 0x17341ac87850512 0x7c2f786fd00f2))) (q (q (w 0x19e30282c1086a 0xcfc17e827d00b5 0x173437c84350582 0x16e00f85ef00f2) (w 0x1ab40c887790c11 0x6412185df06ea 0xa4414782890402 0x1c1418d82950b72)) (q (w 0x17fc02286070f0a 0x1b1c2a6853100b6 0x17341ac83450a52 0x7c2f786f900f2) (w 0xb041638435067e 0xfc30780670c0a 0x19e14c861080b7 0xfc30784b300b5))))) (q (q (q (q (w 0x1942ca8066807f 0x2c2d3888b0736 0x19bc2e680a11042 0xbf403c80830df2) (w 0x193c05882c1067e 0x5b40d080310b72 0x2082018c01f0bde 0x20c33780fb0736)) (q (w 0x6d405780310c0a 0x5b432781a1053a 0xcfc17e85dd0dfa 0xc600f85ef0582) (w 0x14c429f8661092d 0xa8444083830c12 0x17341ac80630b4e 0xcfc00f85ef00f2))) (q (q (w 0x1184001827d0582 0x2c40af86f90c0e 0x16e00f85ef05fa 0xd6444080630b4d) (w 0x182416080790b9a 0x9f4018805b0d5a 0x7c2f7803f0c1a 0x181400f85ef0df2)) (q (w 0x8bc24040318966 0x14442bd8069006a 0x148428e86e3099e 0xb0410381f3060e) (w 0x9040114035863e 0x1be41db801b00a2 0x17bc2af820102be 0xd1a028c2c1003e)))) (q (q (q (w 0xa8c028850d0a4a 0xd430384b50c16 0x177c37e82fb00ba 0x2842d382c1048e) (w 0xd6307809f0b72 0x21c37c80c3020d 0x178406c81c7019e 0x17bc0b6864f0342)) (q (w 0xa643be4051803e 0x27c028803500c7 0x48201ac3d70582 0x17bc160864f00c6) (w 0x100c18b4051803e 0x21c29f83990c0e 0x177c37e82fb00ba 0x16e4304831f00a2))) (q (q (w 0xb0419f809f006a 0x183c13e801f0bde 0x17bc02d86ac806b 0x17ba028c6fd003e) (w 0x1814028801f01f6 0x1cc2e64051806a 0x91c00f85ef00f2 0x181418c80510c12)) (q (w 0xb04018860f006a 0x2082018c03f0c1a 0xe6c00c813703b2 0x21c04182fd0ae2) (w 0x1bf4022803f0c1a 0xcfc37c80310bfe 0xd600f85ef0582 0xa543e087550c09)))))) (q (q (q (q (w 0x6414982910486 0xb0437e80350d5a 0x173401885ff0df2 0xd600f85ef00f2) (w 0xe6c3aa80fb0c09 0x193c410866f0032 0x20c37c803502da 0x17bc160833f05fa)) (q (w 0x183401885ff003e 0x214c36d4031807e 0x17bc37c85ff107e 0xd60188601003e) (w 0xfe018878b0c01 0x5e2022c0830385 0x7dc0a08527031a 0x7c2f7808b0c06))) (q (q (w 0x146304839104fa 0xa8c351853b0abd 0xafc3c7860f062e 0x169c306839100a2) (w 0x181c10085df0142 0x6435686090442 0x1be402286fd007e 0x180c018860100e2)) (q (w 0xd400f85ef0116 0x183c17d874c80a3 0xc343c7844b0626 0x149433281f7057e) (w 0xa8c2af850d0a1e 0x22c30184b50c16 0x9f405085a7013e 0xe6c3048201006a)))) (q (q (w 0x11437e80190d5a 0x1be401f822100e2 0xc4300801f0bde 0xafc43c403580a2) (w 0xfe00c8777061e 0x1c740b685370349 0x180400f85ef00e2 0xa7c33540458062)) (w 0x91c44087c10b4e 0x11437e80350c0a 0x180c03c85cd03b2 0x14600f85ef0116)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(8,846849518089030855946956030024),(9,59485062437019035034756677438475403335),(10,109962371203209),(15,516155),(16,138544975421531),(19,9150593952648576835612),(20,9298253512116429856951),(21,1094478076094898315),(24,712767),(26,1843263),(27,1843228),(28,72540862307588774950199334),(31,7932852127056423256155),(34,12282388543),(39,846853145309220565352855535686),(40,98413471981631),(53,8043753310219270668434),(63,9150620989088540336225),(64,1117019163707097185),(71,1187864),(72,5973401625),(81,10537345120),(83,222104838832168),(89,11437526291494759424041),(90,13208413748962376736809),(101,8523413684433464967302),(102,1035937327380496551),(103,102816753819818),(109,1089973376687325319),(112,968387731217784967),(114,1139513522008703144),(121,13355924648406880313355),(126,8486344547104015343750),(133,124258908258418),(135,7707625169460437423097580949741640),(136,128452353101016640017219596),(138,12685009069),(139,11812593803),(140,130304208887976),(143,837765749569536138),(146,3288653839),(147,279249568330498086),(148,2170443156859309931684232843091982),(159,37783101309046414865981457),(166,1139539913509134509),(167,173179256135762),(176,309521584070549423609117614102),(177,9150666050926625734753),(181,73148683042801838890270855),(184,8966176068551625236614),(186,1139539913509036205),(189,7626493056676983223126425174900808),(190,7707625170669437038695704552898632),(192,118209782366271),(193,134702188298408),(197,1085496717980950733),(203,2072688),(206,871585959134110393705593700449),(207,11437499272096421175334),(214,117581244339748101895807014),(216,4427475311459307946008),(217,133602945179801),(222,1080977169931051089),(223,842273747646120104),(224,8633913996643820191879),(226,3449203),(229,1089990971021189255),(230,1414163272303001642),(231,194075815280699),(232,172627352576042),(233,9150666051479267508390),(234,3959832618),(239,11585118260682304167978),(243,139100906021032),(244,138546586230899),(245,1085496714893582504),(246,9150404784419448447030),(247,414381198463688751),(251,1558374128562061394),(262,127006881923177),(263,127008090284239),(268,128658296430691),(273,65894353330339971014918343),(274,9150548930945954291766),(275,70730646931632093517660294),(280,13872496542763753201720),(281,1094503917571219657),(283,1286234),(284,14430101705),(285,1117024664621293736),(287,1013428127551553683),(299,8265069165717538734161),(303,8634067138824709456076),(306,1630361895557636173),(310,129205167063215),(313,129207784546474),(315,1058470171273437386),(316,123154295685178),(317,130306826453197),(320,1504246261309063238),(322,1504246261309030414),(323,1837521980254421017),(332,8389369947),(339,101716571013289),(345,123709286916303),(346,16309305491),(347,1139545412208287850),(348,6899911046515666509959),(350,1080987070167130256),(356,186372858675272),(357,1015904),(358,931039717331005828323848421448),(361,34760196396652087829258262),(365,1040451924875927699),(367,1094498968963309715),(369,1094498418939273423),(370,12987052816778924646425),(374,307045703955184262902547415102),(375,73148498570861901555843206),(376,129204361674891),(377,133605831123122),(379,3383358),(380,1135043461982658745),(381,136351656902713),(384,64986625826348286216446087),(385,1540279456911474758),(387,1540279456911376406),(388,1540278906820018198),(401,8486470661088258408595),(403,3121214),(408,123709622509772),(411,136903627759817),(412,119311441690777),(417,3579082731499056414794),(418,190221686366290),(419,190221686366282),(420,190221619183690),(423,76171182126839191989092411),(434,123709890977992),(436,139103053766856),(437,1139531116342493384),(439,940939013525403965817992208413),(440,871585959134056323021737304151),(441,1585333595798102089),(443,1558304301117038671),(445,2842686),(446,481935743771074622),(447,114363102224523),(448,193520556802136),(449,193520556802128),(450,193520556769360),(451,2039932),(476,1094503917571063974),(479,111225787599529898527817745),(480,8486321992267675230262),(482,37783396483989687744757812),(483,309517351981630540618521722909),(484,61147003124512628533347499552801423432),(485,8892398125847945208020),(486,1121523315976560841),(487,1121523315976298665),(488,1080992019110232231),(493,940939006552453628518105317419),(502,8965680620359905665053),(511,123617277286611945135743031),(512,120410684915919),(515,3579082724901046837265),(517,3800308532600788828174),(521,8892375592454766067885),(529,842270998598623371),(537,12987156414964926521435),(539,11437499272096421175318),(547,134704335896755),(548,9298240005718076661856),(551,8855419053355559501905),(552,109412398870107956041179215),(554,3383355),(561,1094503917638443174),(563,4169432578454475628561),(566,1139544311555875029),(569,9298240006267967250602),(570,9150688574425945243852),(572,4612231017210392854588),(578,1121529911972405426),(580,136904835522726),(589,119857237205085),(591,12483739711),(592,132502896558225),(596,3539006),(604,213856219643910),(605,1035945575932575878),(607,3911169165217732329512),(608,224853617901608),(609,1914089222441615402),(610,3481969),(611,2842939),(612,3547451),(613,37782916774058281973399612),(617,220455571390504),(618,98967926169768),(619,108203104088588605979025455),(620,3187015),(621,131955220553809),(622,218258695880776),(623,14429134931),(624,139094731202647),(625,3473467),(626,50583642456126),(628,3449143),(629,3547447),(630,136901480038553),(631,1035929630799093894),(632,4027015218),(634,37783396492990289057349692),(635,3285347),(636,1044962121572802695),(637,1824026575072108616),(638,3099395317538511470598),(639,136355885244595),(640,11585118287070851620893),(642,224306009833544),(643,109412615340170),(644,133605160050835),(645,76171477315286115515269330),(648,3481935),(649,3514703),(651,3514715),(655,3514711),(657,13356005721448725102666),(661,833264349233897640),(668,8707921672962785788108),(671,71032730812578761746538634),(672,9003105606939157643476),(675,14497235030),(676,4237642543515028428393852329292736487647207468),(677,53332488618046),(678,3481959),(681,3416427),(682,3481963),(685,4612208486017445355549),(686,37480832969660159670714408),(689,1035928531555958918),(690,1135030266030686301),(691,58827831918639),(692,1139544311555645621),(693,1094503917571203273),(694,100616522227758),(695,3416435),(696,1053962173465280650),(697,8966153565948462915718),(699,1135036313881665675),(700,3440702),(703,101716906614956),(704,3449191),(705,93694038682141518159069203),(707,4612194984016132833342),(708,195164521971718),(710,131951059410991),(711,4027015210),(712,4612172460518827057181),(713,100949475365900790123339790),(714,9335147005211651268781),(715,3407934),(716,37783396492986988307562525),(717,3473470),(718,3506238),(719,134154512908402),(720,106394622638973023098249308),(722,127005405601927),(725,9150666051479267893455),(726,53332488683582),(727,9150593986187239162008),(728,129208120270962),(729,1585329197751664657),(730,194067829317674),(733,9298275989428407902297),(734,1117015867252736089),(737,9150621011629736509529),(739,1089998115900416135),(741,1585329197751697487),(744,12987489730266156245072),(745,13577348635934797389872),(747,4612231017210124419128),(752,136351858401432),(760,129207314800711),(761,9150593984536695742522),(764,13355929156955920621615),(765,111829881547431942942285874),(779,614090803558139179633424580776),(782,1044962120431952007),(783,1094503367748239538),(785,1094503917168582871),(789,36574175471427284195803161),(795,5111781311527983705351631355232316),(800,4464503913093844582425),(805,138548934877277),(807,133603213631654),(808,95667176218673),(809,12322934001327489499206),(810,15503909071),(811,13893189833),(812,3948017612972844769342),(813,972895731240788172),(814,115456841883737),(815,111227595520068409375907920),(819,544999332492329016),(820,1058473471284658290),(822,12987070839973862924305),(823,15503515711),(824,1504253408134668358),(825,53332220182590),(826,119859250954375),(827,4243233078742872473638),(828,4464634545523806371902),(829,544992735422562360),(830,563013732344234046),(831,4612194984015730008106),(832,76171292834334579537576138),(833,1040450825364340943),(834,481918149437308975),(835,436899197003194397),(836,3099395317540793450536),(837,4243233078743140909098),(838,63225945612343),(839,12550488198),(840,5030631863957386563715866889134251),(841,11142315338119512449038),(842,4464621029226359275576),(843,1058466873409683663),(844,4612208498113751253054),(845,74962367014719950362837190),(846,1094495670428688586),(847,12618009843415447429145),(848,127008761045161),(849,13208413754460270772294),(850,4464621029225822404656),(851,116562259992721),(852,133603012305043),(853,1585335794821431325),(854,129205167055014),(855,91277699689437103546294314),(856,133603213639863),(857,1094478076094898346),(858,563003285641347101),(860,8929278100436763000870),(861,508960090113040446),(863,1837537373954220104),(864,1044962122311065775),(866,3514721),(867,3383643),(868,133605831155925),(869,3416379),(870,111225787599529900205940815),(871,1286278),(872,1013431426891784399),(873,1040449725382910154),(874,3481903),(875,133605361385687),(876,118211191816345),(879,1794182),(880,3449175),(883,3547439),(884,6863017556719449718930),(885,127005875388591),(886,563003285842886718),(887,3416445),(888,129207314809039),(890,213310893555784),(891,842269349062525062),(892,1532038),(893,83571004678233),(894,12215238719),(895,11476811910),(896,1094504467595583658),(897,14697971846),(899,1040455772629491847),(900,1040449724778430602),(901,12618090910408166268998),(902,4243165518152600313926),(903,15089702393262884872232),(904,127005875364010),(905,15100354663),(906,133055537406035),(907,13208413754460270542886),(908,1558314197057232970),(909,118211795427475),(912,9298240006266692165771),(913,127007553347719),(914,133605092802707),(915,968387730479317127),(916,126459072635059),(917,118211594363033),(918,1094498968359362743),(920,91277847263391892178780174),(921,13651153631026661179442),(922,1053944579131490442),(923,132505379938511),(924,13208332681418425950255),(925,15772434571),(926,129207314800838),(928,111225640025575111036100625),(929,13872496541113814548536),(930,133056142303399),(931,11745444009),(935,1187936),(937,9298276039463032750258),(938,15101190342),(942,8486470663288825249975),(943,1035946125889749126),(944,15638126793),(945,14430101639),(947,14430101702),(948,13577366650333239574576),(949,8929061901823173083271),(952,15101190346),(953,1089987120784138406),(954,85770296074299),(955,118211594215559),(957,127008090284233),(959,1080963428250878096),(960,11409866798),(963,118211594543239),(964,4612122917624525439038),(966,1099011915513651410),(967,136904298914002),(968,73450914556265487358607560),(970,73448995856160252103032966),(971,828762948495360138),(972,127008023134415),(974,9335146991469098057834),(975,13960339595),(976,13208386729564038815782),(977,9150666051479267565734),(978,13577312604388663763017),(979,1842038771873669164),(982,8670987639222433071242),(984,76169927396920719559073873),(985,56221766037669437796352171),(986,1058459725509836934),(988,133602945056915),(989,1414199006430904349),(990,1085496717913841871),(991,14430126169),(992,3579078221851175411741),(993,100617193595046),(994,101716839465128),(996,1121529913046130869),(997,116010826260627),(999,1121529913046163637),(1000,76171182131347190535807180),(1001,13356577678601401155626),(1002,1085496716705521803),(1003,1666456664415027250),(1004,14429134919),(1005,1094504467595583690),(1006,1044962121573015718),(1007,1139544311555596466),(1009,127008090284167),(1010,69520097640890996618215539),(1011,1058466873409659027),(1013,8560329705972183711912),(1014,1089973376687325330),(1015,9298240006267967209642),(1016,136903762043084),(1017,1058472370632253579),(1018,101167352111242),(1020,1058462474557808840),(1021,132503433502889),(1022,118761685901447),(1023,100617126535303),(1024,569517707961641409315949715604),(1025,1040445877025063113),(1026,1058466873409667279),(1027,1121529913046376658),(1028,1058460275534569670),(1029,129206173147179),(1030,71032730817082911062605962),(1031,127007486197895),(1032,1044962121035997319),(1033,1089990971155439762),(1034,9150666051479267909830),(1035,130306356682952),(1036,1035945575932059782),(1037,13577348635934461657136),(1039,1085496716705767594),(1040,8966135553199758000274),(1041,1558298803491717149),(1042,1117024664621359281),(1044,1094503917571096746),(1045,14020088505352482938909),(1046,126458200178759),(1047,1094503917571219669),(1049,1035927981598785670),(1051,1044962122311000233),(1052,71032730812578762820239498),(1054,1040428282691272873),(1055,118211460325511),(1057,8966135548799832473746),(1058,9298276039463032774834),(1059,128655344132262),(1060,14020088509751536091181),(1061,8486488680436113498246),(1062,73450582456316567458594962),(1063,127005942538415),(1064,129207784521867),(1065,118211795869831),(1066,1040449725651321031),(1067,129206173704365),(1068,129204025663563),(1069,1878064824006098994),(1073,13577312602188029493265),(1074,1135026959375073342),(1076,1085496717980573866),(1077,13577731441903123890273),(1078,1139544311555612853),(1080,9298276025712023183453),(1081,96218878656657),(1082,11812519982),(1083,9298276039463032791218),(1085,1974368),(1086,108202661326189092844003375),(1088,32342344752912631104512017),(1089,100617126535337),(1090,100617059377297),(1092,1062978719373934731),(1093,113259361722383),(1097,9150666052577504313512),(1098,73148498539327906729353390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab433787290eed 0x9f402886090a7e 0x1be402286fd010e 0x17bc01886010116) (w 0x90c3e04045803e 0x20fc028c293052a 0x180c02285ff043a 0x1be403c808b0b9a)) (q (w 0x7c2f780310c02 0x180a022c0350c0a 0x87441f85cd00a2 0x17bc37c80790116) (w 0x180401a8605003e 0x183a028c5ff0062 0x182c172805b8962 0x27414f85310b72))) (q (q (w 0xddc2d387c10d8e 0xd640288881048e 0x22c30180790b9a 0xd4302801f0bde) (w 0x182401f86ac80a3 0x1734301835900a2 0x1bf437c80790116 0xd430280450302)) (q (w 0x7c2f780310c02 0xd616384e48063 0xd2201fc7df0c19 0x9c412e4045858e) (w 0x18e09585dc80a3 0x177a032c5410c19 0x17ba033c5b900ba 0xb1c1a2406982b6)))) (q (q (q (w 0x1ce14a854a80e3 0x3ee21e81c50af1 0x41e21282f70ac1 0x21ca090c35b07d9) (w 0x147c184414181f2 0x5e6193849882bf 0xeda0c0c85b0b2d 0x14442cd418d8402)) (q (w 0x70e261859a8323 0x19ca0eec3570701 0x15542cd41f38626 0x5e61fa81788407) (w 0xe12104c11d04d9 0xd641a3422f853e 0x91614a86728483 0x70a00ec01d0035))) (q (q (w 0xd5c2a541c3848e 0x9c638a81f68493 0x90c12a83470c05 0x1ce039828e8507) (w 0x142400442898062 0xc4c18c86010ec6 0xa0c36385310702 0x183c325828904b2)) (q (w 0xa7635186068513 0x1d541c783990402 0x183c0b786a910ee 0xac625a860b0966) (w 0x1d54160c0190c9d 0x15341588009011a 0x95412c82830a52 0x1dc412a860306b6))))) (q (q (q (q (w 0x742158c5cd0c22 0xb960f1882b1016 0x17bc32780190df1 0x14cc26486ef05ca) (w 0xa4c14a83830a7a 0xa541c142e5851e 0x193c37c80190522 0xb9414186c70a62)) (q (w 0xac4302864b0b9a 0x121414442f58c22 0x2340b786a900aa 0xb9412a825905ea) (w 0x173415886050c96 0xa0c03942898c22 0xc6c1c085310d8e 0x25c14c86050b72))) (q (q (w 0x243b186010136 0x1ec03a80770c06 0x1ce30882890062 0xa0e2f587430bc9) (w 0x152a144c31b0709 0x7c33942b186c6 0xbd622c855a85cb 0xf8a17ec4590cf9)) (q (w 0x56c0ea42038406 0xc1612a885083ab 0x3fc09980d70d59 0xc5e14f862a862b) (w 0x167207dc39101f5 0x95c31a431d8062 0x3fc1f541bd837a 0xc9e151828484af)))) (q (q (q (w 0xc1a122c2450521 0xd1618d834180ba 0x47c0d380df0f89 0xc40c4367826a) (w 0x45c024879e86eb 0xde644180ae822f 0x9be149826f0521 0xf42066c0cd0521)) (q (w 0x86c392438d875e 0xe6c1a6872c875f 0x1ca130c00304c2 0xf9c06780af0b2a) (w 0x5b40d380bf0d62 0x113415b8028819f 0xa4c13083d7019e 0x5b40d380c904de))) (q (q (w 0x33e2ff82c10d62 0x5b422684a30051 0x2bc21184ee8053 0xb414980290762) (w 0x69c0d080d9030a 0x17fc347816d0056 0x17ec3014029819e 0x182430386010c1a)) (q (w 0x33e121868a8057 0x182430380fb0c19 0x61618c838081f7 0x2fc0dcc1b90349) (w 0xc2c10e825e84c3 0xec6002884a84bf 0xf1a1f1c1f10d5d 0x82412b43c786b6)))))) (q (q (q (q (q (w 0xfb601886b88413 0x12a200fc01f0251 0xc407d41298062 0xe6018803881f7) (w 0x1fa1fec0c10371 0x7c4205407f88ee 0x1694071889283e3 0x1c22201c21f0c3a)) (q (w 0xb640448311010a 0x1f8c11088148817 0x108e353883e8823 0x10fe32b8817051d) (w 0xe32221c1e11091 0xfd42c84235846a 0x6460c88592871b 0x114e33987b10b59))) (q (q (w 0x20f222dc2890b71 0x1f0a230c83701c6 0x11240e1446b81ae 0x70e31286150c66) (w 0x183c2dc83170c15 0xc5e30285ff0c0e 0x1cd2224c3570c35 0x11243094481818e)) (q (w 0xd6c05185cc8893 0xfc2051c31f0b72 0xeaa08cc3e90232 0x2dc20e828d0402) (w 0x181220ec29507c6 0x121625884b50102 0x19cc189831b0a8d 0x1cd400c8291052a)))) (q (q (q (w 0x16e4018808b0dbe 0x56c08544978c0a 0x180402e819b02a6 0x16e424b838904be) (w 0xa441cd80b10bde 0x64149834b04de 0x177c063857909d2 0xc404587350186)) (q (w 0xc2c270860084bf 0xe0c339864b0626 0x14c412f809f0c0a 0x6414882f7052a) (w 0x1ec04580310e6a 0x3a42da838284bf 0x184409b860503c6 0xa5400c83510da2))) (q (q (w 0x1cf434b865706d6 0x17bc12f82550de2 0x1b7c03d85cd0116 0xe7425787d084bf) (w 0x1ef415982ad05aa 0x1640f988008567 0xaf40a880ab01be 0x16630282950062)) (q (w 0x1cdc1f482d50739 0xacc05280590856 0x4d439a811f0092 0xa4c10e821f0032) (w 0x97c1a684010cae 0x21403d86df0112 0x20c28340598116 0x4740a840df8d5a))))) (q (q (q (q (w 0x5420f9c74707de 0x7cc07c825f88d6 0xa6c35f41f38092 0x187a159c381070a) (w 0xaf60b782dd075e 0xa0a185c15b0b31 0xc2b84225844a 0x181c40d860e8507)) (q (w 0xdec138434b8c16 0x166c2aa83dc84e3 0xdee3018609048e 0xefa009c013074d) (w 0xe2630585a70b1a 0x7c21d3c0050ae5 0x160a01dc0ef0076 0x9ac1ee405f80be))) (q (q (w 0x3441d440ef84c6 0xe6415a40d181aa 0xb44197830c81ab 0xb44364830c84c7) (w 0xcbe1e085e684d7 0xa0a1ccc3190ce5 0xa0e09b88330032 0x20521d7c0f107c5)) (q (w 0x7fa1d9c3b3090e 0x19ca119c82f0466 0xf0618c83bf8062 0x17341eec357046d) (w 0x184401882b10a96 0x12b425a82950c0a 0x98e131860c87c7 0x19ca200c0310561)))) (q (q (q (w 0x33c147442b8542 0x19cc304829501e2 0x22c2ee85ef101a 0x33e306803100b2) (w 0x33c301849b0e19 0x80410f8607073a 0x2742dc831b0c1a 0x181418d82450c02)) (q (w 0x26404e80a10b72 0x33e30080090062 0x69c122c1530acd 0x126604c85cc892f) (w 0xbdc298809d08b5 0xdaa251c2950062 0x1cc046825505aa 0x85413e80290132))) (q (q (w 0x18043a784a30522 0x17721b5c0cf0012 0xdac30487350ace 0x54c13e80290bde) (w 0x128c1488019034e 0x2430080cf0e9e 0x9061208498819f 0x934301859d0a2e)) (q (w 0x90c10a80cf03fe 0x1d3c251828f0522 0x33e00486010062 0x16343b483870695) (w 0x85614a83e30c16 0x936305858d0ed1 0xdae30484970bdd 0x32405f82150199))))))) (q (q (q (q (q (q (w 0x48c17b856106d6 0x177205fc6090062 0x2fe00480bf0382 0x184430682b70949) (w 0x3361a48719058e 0x7742d981970c21 0xc6c06686c70a62 0x26c04a85b90c0a)) (q (w 0x169c04680970126 0x4dc1f2824307ae 0x2412a86030186 0xf8c0f94093817e) (w 0x240618135051e 0x1ca049c093017e 0xe7404ac34b0956 0x158421283bb1022))) (q (q (w 0xf8c305858d05ee 0x203412a828f052a 0x252066c0310bba 0x124433c40958b1a) (w 0x183c30884210146 0x12cc2578713068e 0xaac14786050486 0xc43038095052a)) (q (w 0x182c2c686030b4e 0x32410f83b8812b 0x643f64095812a 0xb1c1a482430526) (w 0x158428b80950c1a 0x180c01882f70b3a 0x90c1f1828e812b 0xc42ce85170692)))) (q (q (q (w 0x1ca051c60d058e 0x177404a80a3095a 0x2fc04980cd0c06 0x33c04580738012) (w 0xd6c16540938c02 0x1e401a85cd0936 0x183430086030062 0x1cc049827d0052)) (q (w 0x6fa039c601019e 0x24e0d281a701ce 0x256001800500e5 0x1daa051c24f0f59) (w 0xccc3fe40bf800a 0xaac33940cd812a 0x214c18984230b4e 0x1cc30586050ffa))) (q (q (w 0xc406680050006 0x16cc30540cd8962 0x702067c6050b4e 0x15441041978006) (w 0xfba0dfc16d0e5a 0x3f20e0c25906fe 0x122c28440fd8006 0x2ac3bf41f38d52)) (q (w 0x4d421783b4842b 0x31c3d142b7818e 0xed407381d28597 0x82610487ee8667) (w 0x7fa1a4c4830f19 0x14aa137c21b04de 0xd2e3cb81a708d6 0xd2a1b5c1651041))))) (q (q (q (q (w 0xdf430a434b825e 0x3fc104437f8c66 0xe1e06381368413 0x20321dac3190d55) (w 0xc641834305860a 0x6bc0cc4423840e 0xa7e14f82b0885f 0x6e2158c31f0681)) (q (w 0x31403f41b98172 0x1d141f843418186 0x35c1db42938526 0xab440440d781c6) (w 0x120e06286ac855b 0x171c17880530011 0x177424186eb018a 0x169407387948907))) (q (q (w 0x4c6062884f0262 0x1354057811d0e01 0x118c0b2813101c6 0x177424186eb018a) (w 0x1cd400387ec81c7 0x4c62ee80e3018a 0x31409880f50125 0x1774071839f0d82)) (q (w 0x97a049c5dd0e22 0x31409a87110226 0x59437540e38bba 0x38c0a48131815e) (w 0x31438881350226 0x4c2071c0930bba 0x24c2ee8143028e 0x31409a409381c6)))) (q (q (q (w 0x1102049c5dd0126 0x12e426e8157058a 0x10142ae85570ab2 0x3c08680d30836) (w 0x4b4093822b004a 0x153425486e70f42 0x99c2cb856f0b36 0x11e2007c3910406)) (q (w 0x11640bc402583c6 0x38e1c8845081a7 0x1832086c1e309e1 0xd5437a41138772) (w 0x1742f4412d86a6 0xc7c31641318b8a 0xc1c18482c70b7e 0xe3c21c810a8287))) (q (q (w 0x13ac2544147857e 0x55e3bb81368293 0x182a0bcc3a70c19 0x34e308860901a6) (w 0x182a115c34f0bdd 0x11c43c6425f853a 0x1c0430642678a16 0xb1616c860c853b)) (q (w 0x18320bbc43502ed 0x59c306416582ca 0x5a60b4860c82cf 0x183216cc46f0c19) (w 0x112c3064307889a 0xd4e21a839e869f 0x18321aac4450c19 0xb5430642d185a2)))))) (q (q (q (q (q (w 0xb5e16b860c85ab 0x183216ec2dd0c19 0x11a4306416d82da 0x5be0b7860c8723) (w 0x18321cec4350739 0x193c306417182e2 0xe9e3ce860c873f 0x18321dcc50b0c19)) (q (w 0x1aa4306440588da 0xbce179860c8873 0x171a222c7db0c19 0x1424306444b886a) (w 0x114634d860c889b 0x1fb2234c84d0c19 0x1a04306446d886a 0x11c63e7860c88df))) (q (q (w 0x1832241c7530c19 0x1acc306448b8f22 0x125e421860c8923 0x1832251c5690c19) (w 0x21b430644a78f92 0x12e6410860c8953 0x183225ec8290c19 0x6cc30644c3908a)) (q (w 0x133621a86368367 0x2252267c78d0c19 0x188c30644d1886a 0xfb621a83ec89bb) (w 0x1dca16fc2df0c19 0x10d40e544e1886a 0xb8e171860c8397 0x5aa177c43505dd)))) (q (q (q (w 0xad4306416b886a 0x139e34e860c856b 0x1832274c5950c19 0x10d406d41218242) (w 0x118e231860c81b7 0xaa014c0290c19 0x10d407d402b886a 0x13be21a881281f7)) (q (w 0x1832205c40b0c19 0x201c30642c18582 0x9c621a827089e3 0x1832281c6d70c19) (w 0x15ac30642bd857a 0xdae1b5860c8a0f 0x183206ac0d50c19 0x10d405f42338466))) (q (q (w 0x9ae135860c817f 0x18320f9c1f30c19 0xd2430641bf837e 0x14263dc860c8693) (w 0x1832149c4350525 0x1944031426784ce 0x7de15f81f680c7 0x113c18682bf09c9)) (q (w 0x70c2d6854b0626 0x54402387270387 0x70a21ac0e90062 0x3a407a843501c2) (w 0x12c409b81350d5a 0xc425980790aca 0x1892070c08b0956 0xafc01885ad09ca))))) (q (q (q (q (w 0xc3c3bb81378626 0x12cc2b280e10032 0x38604580790956 0xe6c07a84a3015d) (w 0x4da0e1c26d0266 0xc3c04587770716 0x47425241378032 0x75c0b384ff015e)) (q (w 0x15940e1812f01ca 0xe2c277813706a2 0x6405d830f0eee 0x22c03c8005018e) (w 0x126c30240bb81c2 0x139415f865c81cb 0x1814301860f0b5a 0xc10e8570825f))) (q (q (w 0xc4072812e826f 0xe2c0fb830c81cb 0x4dc2ce851701ca 0x38401880bb0d5a) (w 0xdda05dc08b00f2 0xc426640e18936 0xc41ad837c81cb 0x21c05d8008825f)) (q (w 0xf6c0e840bb8106 0x173209bc35b03c6 0x1dc2ff8603025e 0x182430886550112) (w 0x75e24080088387 0x18140fbc2a10a95 0x26414c809b0b4e 0xbdc2c581370b9a)))) (q (q (q (w 0x165c365859d0a2e 0x180a10ec0bb0bde 0x17fc0eb821d010a 0x127c30481c30caa) (w 0x1eea0e1c0bb0c22 0x774302414f829e 0x13cc30786c50f1e 0xc343dd830b0626)) (q (w 0x35402a85cd02b6 0x1844042860300ea 0x8a0ebc0bb0bde 0x8f406b806d008e) (w 0x1f8c09a801b076e 0x75c00480c70442 0x17340f1868c8037 0x184405d85ef00ee))) (q (q (w 0x16c42bb40238036 0x6e0e1801b0046 0x8e00181011065 0x1732023c1f70bfd) (w 0xf1c2e6406d86de 0x1e8206bc6090bfe 0x56c07d41c3877a 0x135c2ef41d78bbe)) (q (w 0x159a0fbc6070c12 0x7e42d7421d82b6 0x9b61b18024847b 0x822185c09f05f5) (w 0xb1c0c0437d8b62 0x181402385a68717 0x3dc09943b78062 0xf1e15a846881ef)))))))) (q (q (q (q (q (q (q (w 0x4b426c82c70021 0xbde01882f687b7 0x11a61c084358a62 0x18e2240c2c70d3d) (w 0x57c2ce449f90e2 0xd4c38386f882bf 0x21c1c3868e899b 0x133626684d781fe)) (q (w 0x180c2e6835b08f1 0x34c30744798c22 0x1804045827081a7 0x2ba26bc4d70062) (w 0x133426b44f38d42 0x184226bc5dd099b 0x12540c044ff8eea 0x56c163868d006a))) (q (q (w 0x123c11b84fe8303 0xcd619a830c8a17 0x57a286c0bf02c5 0xe64307415f8062) (w 0x13fc2f743998c0a 0x17bc1c6861089ff 0x173430286090c16 0x143e0b18604871b)) (q (w 0x10ba02cc0590bb9 0xae40d2405d80ba 0x1c8a15cc0ad036a 0xc12217c5a50862) (w 0x118405744318b62 0xdf407f84a3029a 0xab4198414d8b62 0xae413080ae855b)))) (q (q (q (w 0x7ec17083b884c3 0x12cc1d98451061e 0x12bc00285b1096a 0x11bc148825c8573) (w 0x15dc1ea823b03f2 0x37425a84b3095e 0x16c406581130cd2 0x7ec1dc40cb8572)) (q (w 0x21a420784b308a2 0x16c41a7810b0306 0xa74089866901ba 0x12cc43484508217) (w 0x7ec168836b015e 0x44c33480dd0b62 0x42c03580cb0216 0x1c2d882730466))) (q (q (w 0xf540fc846e80d7 0x129c25482f30796 0xbc222811902ca 0x19a406e85b100d6) (w 0x120a035c0cb0226 0x4140b780ad095e 0x205418781bf0012 0x32c06282b90b62)) (q (w 0x12cc25a806b0226 0xbcc0b78008815b 0x83c23a80648217 0x9cc12e82330796) (w 0x12cc056829d097a 0xae4065806b0216 0xee2032c5b10cd2 0x1c17084af0966))))) (q (q (q (q (w 0x7fc109821704ba 0x1942d88273097a 0x2412c848a80d7 0x2a40e983d50032) (w 0x12d4056c5b1082a 0x12f414e82d705a2 0x1ac0fd806504e6 0x2b2065c4b30b62)) (q (w 0x12f414e84b5061a 0x7ec03282730466 0x32c25985b100d6 0x4cc0548616815b) (w 0x5bc25a841508e6 0x7ec139829d015a 0x12cc2d8806b05e6 0x84c3fc406b895e))) (q (q (w 0x32e16e8008815b 0x12cc1dc82230442 0x16c4056853903f2 0x111401784af00ca) (w 0x13cc3d940ad80d6 0x12cc0b781690d22 0x12d410f81710012 0x7ec0fe82f30a72)) (q (w 0x16c4222802f015a 0x11ba017c06b00ca 0x12bc0fe80ad896a 0x42e035802f07ca) (w 0x16c405581650fd5 0x464060817282cb 0x3062d8846302ca 0xf5419980ab0dd1)))) (q (q (q (w 0x3062d880c1046a 0x120c26180ab0c2d 0x242bb81030182 0xee4111822105ba) (w 0x16c40ff84090966 0xbc1f284af00ca 0x2b2032c10b00d6 0xbc1f284af03f2)) (q (w 0x10fc03240ad80d6 0x1ac01783e5015a 0x864101402f8216 0x1812032c3d70062) (w 0xcfc0f7849b095e 0x3c406b8611048e 0x1802035c27d07ae 0x9dc37840ad84e2))) (q (q (w 0x16b2060c7d104aa 0x8cc3bd40d78652 0x1f8c065410383fe 0x841a140cb861a) (w 0x111412186050c06 0x12b401784510812 0xafc162848708a2 0xc4c11986690622)) (q (w 0x863f182210a0e 0x94c085c2b50011 0x1014081840d088a 0xee20b2c0210b62) (w 0x5a62d882dd04d6 0x8cc08182d10619 0x840b486fe8207 0x40e2d8810304e6)))))) (q (q (q (q (q (w 0xd220b4c5b10e75 0x5a400480cb05ba 0x860b280210206 0x133a065c2010e2d) (w 0xc1a081c26705b2 0x5220b2c15308ae 0xe442cf41498062 0x5ce18c838482e3)) (q (w 0x13d20c1c31905c9 0x1f720e9c36303c6 0xc43c441e38ec2 0x19dc0c7830883df) (w 0xc42cb418f8062 0x84e21a838283f7 0x1f5a01ac0310069 0xe9c17c4217857e))) (q (q (w 0xaf42cf83d703e6 0xb74226843902de 0xc405b805c83e7 0x8ce01886668447) (w 0x4aa11ac16f09d9 0xc40ca412b8062 0x6660188198832b 0x66a0c9c0310325)) (q (w 0xc42eb419b8062 0x97601886ec84a7 0x15e2133c0310c81 0xc42cd426b8062) (w 0x9ce018865884e3 0x1a2a13bc0310b0d 0xc4093429d8062 0xae601882ec824f)))) (q (q (q (w 0x1a62168c0310d29 0xc423342d98062 0xb86018867a85bb 0x1aea176c0310d69) (w 0xc435242f38062 0xc26018886485f3 0xbf2198c03109c9 0xc410142fd8062)) (q (w 0xcce01884528407 0xdea0c8c0310321 0xc402f43438062 0xd26018837e80bf) (w 0x10aa083c031020d 0xc414f434f8062 0x3e018800e853f 0x11e2031c03100c5))) (q (q (w 0xc41cc436b8062 0x9b6018826c86f7 0x92023c031008d 0xc412440258062) (w 0xdf601887308493 0x602069c03101a5 0xc402e41818062 0x2b601880ac80bb)) (q (w 0xe2a06bc03101ad 0x2ec2ee40318062 0xc0605d830086ff 0x133200dc1890035) (w 0x5dc0d140bb8176 0x2ae11d80ab01ce 0x177a073c3d30825 0x220bbc5ef0d1a))))) (q (q (q (q (w 0x19220d1c0890fce 0x1f6438b438b85e6 0x215c073439185a2 0x70408284b10152) (w 0xabc204881f0da6 0x163a054c24f03f2 0xe8c21040e781d2 0x49e17b81270ac2)) (q (w 0x4d609a857f0349 0x694061800306cd 0x3ca061c0c30d5a 0x16c424b40f38496) (w 0x5c616b81708383 0x1c60e884c700e1 0x20920e8c1011111 0xe8c21e41f9890e))) (q (q (w 0x61c0bf859e8497 0x61e20185dc82ff 0x10f2157c7bf04a5 0xc421b3c0b3097e) (w 0x1a321ccc30f09de 0xc4c10743a389fe 0xece0a98684874f 0x173430780250c21)) (q (w 0x21ac30240258bde 0x52c2ee43cb877a 0xbcc3ec82848297 0x144c30285ff09b6) (w 0x5142ee4285863a 0x3d607a85dc828b 0x51a18ac3150bb9 0x2dc43e819b02a6)))) (q (q (q (w 0x66e16585dc828f 0xf6a0a6c14d0bb9 0xefc28f870b0452 0x13a114c31d08d2) (w 0x19c41ae829b0592 0x11a41df86e10a22 0x17f2027c26b04e2 0xa6e2fa85f304ba)) (q (w 0x972164c43506e1 0xaa41df42cb8632 0xf4e16382f486bb 0x18621eac3190571) (w 0xe5a1edc5cb030a 0xe9c30043978b12 0xc641078600874f 0x86c15643e58626))) (q (q (w 0xd841c1421b841e 0xdec3004297852e 0xb5406a81c0855b 0xd9436888028383) (w 0x1f9c25a80aa85ab 0x68c0648811100a 0x191a055c25505aa 0xaca16ac18507b6)) (q (w 0xa5c1b985050642 0xf7c1c78306852f 0x3b422183fb08ae 0xc1e16287988567) (w 0xe421a4c3490c49 0x13843e580b10352 0xd8605f875f05de 0x158419083250791))))))) (q (q (q (q (q (q (w 0xc84192810e86cb 0x162c1ab824904ba 0xfec1ef410f85ee 0xfdc20f40ed81da) (w 0xd040d2439181de 0x50444280ae8683 0xc4c0d482d08283 0xf6e16285030eba)) (q (w 0x22416287870011 0x65c2ee43df85be 0x8bc1898502832f 0x108c117863c87f7) (w 0xa5440244038632 0x6140b98351080b 0x10263ff85dc82e7 0x196a209c17f015d))) (q (q (w 0x8fc00444238672 0xb8c147824f04b2 0xd94109423f8ec6 0x12721b2c2f705e6) (w 0xf221a3c34710b2 0x118a0fac1f504d2 0x96c00480c90912 0xff416f84a70232)) (q (w 0x774227425b8b62 0xb3c42a41dd870a 0x9ba134c30d061e 0xb82137c20f065a) (w 0x42106c0b1041a 0xb6c0044011857e 0xce413442cf8112 0x53e1ad814e85b7)))) (q (q (q (w 0xc9c05883bb0319 0xa72095c12b10c6 0xc84009418d8486 0xa940fa82128027) (w 0xf9c0ab875e83eb 0x11a41a884e70d2e 0xf1c16285030626 0xb7e192835c82af)) (q (w 0x7d617b856103e9 0x1b142348185074d 0x3c39c42e1863a 0xebc02181f0801f) (w 0x1164087404381e2 0x7840208110821f 0xbca020c5490d26 0x3a40ea41118632))) (q (q (w 0xcb61508248864b 0xe2a0e9c31903a5 0x112424f831903ba 0x1e9c15741dd85aa) (w 0xafc30083930a8a 0x1ccc018843d03c2 0x56c1d084590d1a 0x17e2018c26b038a)) (q (w 0x7d437a400f801e 0x7d616f82b90642 0xbcc0de809d0261 0x147c18c83c10806) (w 0x57a098c31d0d8a 0x17c1cb8061028e 0x2dc103887d0076 0x160409484eb07ae))))) (q (q (q (q (w 0x11240c2405f84d6 0x102c1cd40618c32 0xe541014147878e 0x13ec13f82070a86) (w 0xf0418c8185009e 0x57e18e86c506e6 0x170a027c25d009d 0x9ba0dec313041e)) (q (w 0xd8c4154203866e 0xaac200426f87ea 0xa241e3860084ff 0xd442028564855f) (w 0xc743628381077e 0x1724240862e85ab 0x9c1a785ce8643 0xd8c2d040278b46))) (q (q (w 0x9e19980270b76 0x11f20dec1bd0b79 0x56c22c819f0496 0x2e605c85dc8497) (w 0x1772080c1010bb9 0x3fc2ee40f981f2 0x31e06385dc81ff 0x1772082c1230209)) (q (w 0x2f42ee40c5818a 0xcde091865e817b 0x177208ac1150bb9 0x48c3d642f185e2) (w 0xd3e09187e48673 0x17721a8c1230ac5 0x4cc2ee411f823e 0xd7629f85dc8267)))) (q (q (q (w 0x17721b1c6ad0bb9 0xa9c2ee43018602 0xe063fa85dc854f 0x13421c2c7110bb9) (w 0x48c182438b8246 0xe4e39085dc860b 0x17720b5c12302d5 0x1fec2ee43978faa)) (q (w 0xeee2bb85dc874f 0x17721e4c3cf0bb9 0x7ac2ee43cf89f2 0xc8e091832283d7) (w 0x177212bc2570bb9 0x45c2ee417582ea 0xde61bc85dc822f 0x177206fc0df0bb9))) (q (q (w 0xd2c2ee42838506 0x3f607e85dc8697 0x28a104c2090bb9 0xadc2ee40a38246) (w 0x18e0918062856f 0x17721f3c7a30bb9 0x3dc2ee44018dee 0x6e00d85dc81ef)) (q (w 0x1772011c0230bb9 0x2ec2ee4387870e 0x100e42385dc8177 0x2a2202c42f0bb9) (w 0x4d42ee40a98246 0x7460e885dc826b 0x1772215c4a10bb9 0xd042ee40c38186)))))) (q (q (q (q (q (w 0x10be28685dc8683 0x1772091c1230861 0x5042ee415782ae 0x6e60dc85dc8283) (w 0x17721b0c3610bb9 0x2fc2ee4431909e 0xc1410b8696817f 0x3ac0f081cc842f)) (q (w 0x13240e281ab06ce 0x4a4135825309d6 0xecc15941ab82b6 0x832129c54903c2) (w 0x2dc065420d8402 0xa5409c81330522 0xfac1f9841f0842 0x15842c08325077a))) (q (q (w 0x181c305845504d6 0x32e307839d0bde 0x182c26d83650bfd 0x123c1eb86070c0a) (w 0x12b430780cb0273 0x11343fe80088197 0xf5415c86010626 0x6b2159c6070046)) (q (w 0xef413581f50b02 0xacc05b848f07ae 0x181c30786050c16 0x4e4065848f0312) (w 0x169a065c4ad0c1e 0xc243368329011e 0x4e630880590c06 0xa4430182950491)))) (q (q (q (w 0x2dc1d582010e7a 0x153417b85310272 0x182c30884e3077a 0x32c2f786070c0a) (w 0xfec1ff824a835b 0x13ac0e286bf083e 0x131430085310af6 0x4a413582df0426)) (q (w 0x138c301813105ee 0x18442ff83bd0492 0x181c302860b09b6 0x6b406581890bde) (w 0x98c21141318c1e 0x16e4147824f035b 0xc6419482950c02 0x180c1848249021e))) (q (q (w 0x7d630883d700b2 0xca4184807b05a9 0x92c05481ad0b72 0x13ac17b857b0c0a) (w 0x184413581c50252 0xc14301424f8bde 0xace1eb839d021e 0x93c17d80a90359)) (q (w 0x5cc18440a98312 0xacc05486010632 0x105c17b853103ea 0x184430286070262) (w 0x8dc2e640a98196 0x105c1eb826d021e 0x32c30886050262 0x25c37d41318bde))))) (q (q (q (q (w 0x55c184808d035b 0x13a0abc02302f2 0x13e300882d0632 0x18140c4813102ae) (w 0x2a42ff80cb0c22 0x7c41e1870e8263 0x4105800d0756 0x64c0cc804d02aa)) (q (w 0x9ac2c0812909d6 0x2006c03b016e 0x7c40e6803d02b2 0x343d380eb03c2) (w 0x132414b81310076 0x17fc17b81290a62 0x181c30286110152 0xfa2000c0cb0bde))) (q (q (w 0x363788255084e 0x12bc000c0010c1d 0x67c0b281928077 0x13ac17b857b0462) (w 0x2dc1d4838f0252 0xf61358581077a 0x180c1ad80e7068d 0xc7428b82f70b16)) (q (w 0x140c300404d8b9a 0x13404f85b9063e 0x92c189809b09fe 0x13ac17b857b05a2) (w 0x17bc13581c50252 0x4303830b0c22 0x12d401d860b0312 0x12ac000c60f0002)))) (q (q (q (w 0x181c02f85fe8077 0x2642d3405f8bde 0x19b4065c5cd0153 0x1844301836f01cf) (w 0xec06086050c16 0xbdc2c58531073a 0xc7428b81290992 0x8dc32540eb8bde)) (q (w 0x17fc26d85cb0492 0x14c4302860b0c22 0xec075813185ee 0x180c04d806c81d7) (w 0x1b630885ef0182 0x3ae00084b301d5 0x4c20aac3fb0c01 0x32a0abc03b00b2))) (q (q (w 0x1844301866d0242 0x17bc302860b02b3 0xbdc29880eb0076 0x17c439c415782ae) (w 0x1604182838f0c0e 0x17fa0b2c15704d6 0x3ac305805f02aa 0x55c17b85310c0a)) (q (w 0x10641d5405f82ca 0xa94148817d0402 0x9241ab82950552 0x18441848603016e) (w 0xbdc2c586070c16 0x180a0aac26b0b02 0x59630884db0492 0x55c302805f02aa))))))))) (q (q (q (q (q (q (q (q (w 0x3ac000803b08ee 0x13602686108077 0xee00084b30075 0xfac12183f30995) (w 0xc6c169405f87e2 0x173404b85b900ce 0x192c02385a681d7 0x20abc07b013a)) (q (w 0x1c0a000c03b0962 0xee0448255101e 0x181430183190451 0x41d081798c1e) (w 0x401d860104fa 0x21d201dc0010caa 0x1f8c06383cf03f2 0x5f604280890012))) (q (q (w 0x17340ccc0970b71 0xbcc3438329039b 0x182c26d85ff0c06 0x5f40f0c60f0c0a) (w 0x5f6000803b0bde 0x181430581110bfd 0xec30081118c1e 0x12bc00d403b82fa)) (q (w 0x16e20bec03b0002 0x56c3008267013e 0x5f401d85ef0c1e 0x40414982f08077) (w 0x25c033402d805a 0x11fc2c284eb086e 0x184430084590632 0x4060c484ad0036)))) (q (q (q (w 0x624080809705f5 0x74c30041018c1e 0x1734256801b0c22 0x430786050202) (w 0xec25a85ef0076 0xf9444582848077 0x182c3028099019e 0xbcc0b981788203)) (q (w 0x181430783190222 0x88400e41738c16 0x22414280091116 0x7140428369042e) (w 0x760f1860b04d6 0x126c34382e109b5 0xefa042c5cd0c06 0x16e40bec4db0652))) (q (q (w 0x78c1b4801d042e 0x13ac0ad819f0162 0x184413581c50252 0x40404285cd04da) (w 0x430284550a62 0x94419283ee803b 0x7417d82db081a 0x17341368611010a)) (q (w 0x14c40b986010202 0x624307860508aa 0x17bc000803b0742 0x18440188236803b) (w 0x183c00e83d7095e 0x1842018c0010bde 0x740ad84af021a 0x7601885cd0bde))))) (q (q (q (q (w 0xc630884590355 0x116439984df0355 0xe841eb84ad0c22 0x7142f7815b0002) (w 0x12b4018410184d6 0xf5c08086010632 0x17bc00e803b0742 0xc630280010c1e)) (q (w 0x7601884b50039 0xfc02b873b0011 0xf9c05e80af0206 0x16c4256819b02ea) (w 0x133a018c01d0002 0x147c22b84d90022 0xb7c2348233025a 0x9f41828603063a))) (q (q (w 0x44418c85b10742 0x180430284ad0c16 0x400e80310042 0xc1404b80848023) (w 0x7401885b1095a 0x4440c482fb0002 0x180425686050022 0x17bc00e80010042)) (q (w 0x12f2008c4af0c1e 0x35400440319072 0x42a01dc5b1056e 0x16c41dd803b0336) (w 0xfe03d85cc8077 0x184418c82ed0612 0x7401086010c0a 0x15e30780110002)))) (q (q (q (w 0xee4044834d0671 0xec02b802f0382 0x62400085b10022 0x762558011803a) (w 0x17ba02bc7f104d1 0x1fbc05ec0e903aa 0x356008801d0962 0x15e00080570021)) (q (w 0x17bc19283870e05 0xfba080c00103a2 0x40e0448255020a 0x17fc32982ff045d) (w 0xbdc29886050c16 0x56c220831d0a26 0x90c2f7826b038a 0x40c044810507de))) (q (q (w 0x180406a838f0202 0x12c400e841500ae 0x2f41f740578022 0x110205ec05704a2) (w 0xafc13581c500d2 0x3541c780bd04f6 0x594302405780ae 0x180a05ec01d00d3)) (q (w 0x39a06ac6110302 0x184430586030f76 0xbdc09485310992 0x7430285ef02b6) (w 0x44258805701cf 0x6c06a860080af 0x95442b813281ab 0x202bc05701f2)))))) (q (q (q (q (q (w 0x3aa07cc01d0036 0x3e430082c7029e 0x1844301815b06ae 0x740c485ef0c0a) (w 0x5ac36f405780ae 0x44258805701ce 0x17fc14f803e80af 0x7430286110c16)) (q (w 0x12c402b80bd00ae 0x7600884b30022 0x2a201fc2d709e1 0x48412485cd0556) (w 0x304308860b0c06 0x12ac30285ef0b62 0x15e00e80010022 0x136c14f82890399))) (q (q (w 0x14c4308860b0bfe 0x84300860505ee 0x4400e84ab00ae 0x600884b30002) (w 0x1c01f80a303fd 0x442588000800f 0x4619282828003 0x76000818900b2)) (q (w 0xafc255865d0c1d 0x136c10c83bf0882 0x56c13581c50c0a 0xfe2f7801d0002) (w 0x15e2f7807b0745 0x62400840a3807e 0x1a405185ef0002 0x12bc008c03f0146)))) (q (q (q (w 0x742f7403f80ae 0x11741028688803b 0x1e3c30786a3016a 0xfe41fb82bf05d2) (w 0x75c1a1802b0882 0x182c2ff86090432 0x56c2c081890c0e 0x44000826b038a)) (q (w 0x4600e85ef007e 0x17fc30180e30c11 0x7630386110c16 0x7dc1d7841b0bf1) (w 0x181c30586090432 0x4a437385ef0312 0x7ec2a9826b0b02 0x1802008c0110002))) (q (q (w 0x9f402c85ab02f2 0x104436f402b8742 0xac08881e10c02 0x17bc0088353095e) (w 0x116a015c4ab0002 0x1642e684db012e 0x181406a860104de 0x1844305801b0c12)) (q (w 0x162c298802b0022 0xfe2f7800105ee 0x34c133819909fd 0x12cc01580010c1e) (w 0xac008801b0c02 0x4601f85ef02b6 0x17bc000821d0c11 0xaac12640118022))))) (q (q (q (q (w 0x1192015c60b0b4e 0xfe16c846905d6 0x173202bc683041d 0x180c15f80971046) (w 0xca41e3830d0b72 0xf5415c86010626 0x123c30386050c1e 0x145c1cd80110312)) (q (w 0x28e3058001063a 0x62432a814703c1 0x400880a30bde 0x25c1a285b8816b) (w 0x16414880850402 0x18041e08111052a 0x183c18e851f016a 0x28e05185ef0c0a))) (q (q (w 0xc0c20c82e702f5 0xa44121820107c2 0x61414a82a5051e 0x180418c83c10222) (w 0x183c07882df016a 0x17bc00886090c0a 0xc74362851f091e 0x7ec2a982f70af6)) (q (w 0x12ac30580010146 0x181409c860e8147 0xef436685fe816b 0x1844302860f016a) (w 0x158430586090c0e 0x405182f70a62 0x1641f28308816b 0x2d405186050c1e)))) (q (q (q (w 0x44400d8600817b 0x2d605180b5017a 0xf2c1f082430839 0x183c1de83f504ee) (w 0x1b9c2b086070c22 0x154c13585810252 0x1824078860b03f6 0x17bc00080a305ee)) (q (w 0x94c30740bd816a 0x182405e83a10c22 0x15842c585530c16 0x4405a82f703f6) (w 0x2d600080a30bde 0x16430180990865 0x1a426d82ae817b 0x173404b85b9017a))) (q (q (w 0xbdc298858b04de 0x17bc00881890736 0x184400086090c16 0x136a05ec6050146) (w 0xc6c144830900b2 0x25c00d85b90c02 0x14c42c5826f0b9a 0x182430585ef05ee)) (q (w 0x181405186110002 0x15d401f40bd817a 0x4ec05384d309f6 0x49c3d281df027a) (w 0x4a433f85610992 0x11dc008860705ee 0x18441fa8605016a 0x2f4078860b0146))))))) (q (q (q (q (q (q (w 0x29e00086090bde 0x17342ba83dd007d 0xe5413781df09ee 0x4a433f858b0992) (w 0x29c1d080f105ee 0x2d423b85ef0022 0x184400086090c16 0xfe05e86050146)) (q (w 0x27c01f40a3895e 0x180c09b8036814f 0xb4418f8601078e 0x181c05385b905f6) (w 0xfc2f780110736 0x183c30886090c16 0x4a426482f70b16 0x40c4831d0a2e))) (q (q (w 0x2d610682b0814f 0x16e417d805d063e 0x6c30080bd813e 0xc74275851f014e) (w 0xfc0c4860f0252 0x29e01f84b30146 0x169c12685d30081 0x1061fa80f10b1a)) (q (w 0x27c17d803d04a5 0xfc008860f0c22 0x7ec2a9858b0ac2 0x28c17b86090c16) (w 0x29c2f781890002 0x44259803e8023 0x1b7a01ec4ad0023 0x12d4008403f8e46)))) (q (q (q (w 0x3c405b800e8147 0x160430486070432 0x3e13581fb0aa6 0x40cf80b10805) (w 0x183c0f480fa814f 0x401e85ef02b6 0x3560c481768183 0x11a41c180ef050d)) (q (w 0x6c426080d5092a 0x117c07680a701a2 0x3ec30382190c22 0xbdc29886090c0a) (w 0x154c2c0812909d6 0x9ac0ad847703f6 0x401e80c10bde 0x1a1424985f8814f))) (q (q (w 0x182407d8219001e 0x17bc0ad81fb0aa6 0x4425a8001014e 0xca409b81cc801f) (w 0x29e30883090c06 0x1641e3804f0bfd 0x3c1cd8189014e 0x4a426482f70b16)) (q (w 0x18242f7831d0a2e 0x16c01e86110002 0x13e05180110c0a 0x180411183b50399) (w 0x3c1cd8189078e 0x184427582f70a62 0x401e86070252 0x3e3078605009e))))) (q (q (q (q (w 0x92428080430195 0x1324373800f0c06 0x182402785ef0252 0xf430886070002) (w 0x12c4008400f8c0a 0x3e00884b5001e 0x614021c07b0c95 0x162c2988605014e)) (q (w 0x145c09484c905ee 0x180405e860f063a 0x3c2f7860f0036 0xc7428f812909d6) (w 0x624000803d0c12 0x11ec11682cc8037 0xa5c2ff83e5077e 0x2cc22184c10aa2))) (q (q (w 0x4420b815b08b2 0x15ec298800f0742 0x77c27582f70b16 0x17bc09484c901e2) (w 0xfa027c03d0c22 0x1661df803f852a 0x3c01e83e50612 0x57c205860080b7)) (q (w 0xdda051c0f1067e 0x17fc051860306ae 0x145c007804f00b6 0xf430885ef063a) (w 0x44304860f10f6 0x172000c01b0002 0x4a427581af016a 0x2007c31d0a3e)))) (q (q (q (w 0x4d2000c0110962 0x15b4204811f042a 0x4604c80750012 0x1e0200dc0010bbd) (w 0x142b684090696 0x1dc008403d8006 0x177c01e850e8023 0x24c00d404f8002)) (q (w 0x292027c04f00b7 0x6ec02ec1b50282 0x12ac00883930702 0x112051c04f0036) (w 0x148a022c31d0a2e 0x29e30486110432 0x1d9c058820107d9 0x29c30540b38806))) (q (q (w 0x154c05984bb0486 0x33405184ab03f6 0xde2051c01b009e 0x111c24640a781ee) (w 0xcec0d2830d07a2 0x17205ac4ed0376 0x2411a83810022 0x17606684ab0726)) (q (w 0x8e408b80b50149 0x3340f980090022 0x2d61ba82268023 0x33436f805d0022) (w 0x4602780a30036 0x21d426a81b50861 0x6c06281b9070a 0x12cc008c04f0022)))))) (q (q (q (q (q (w 0x44257806c809f 0x132428b858b073a 0x176094831d05ee 0x1542f080d90825) (w 0x1fcc00483810a12 0x27c02e823f0966 0x176008801b0186 0x34a036c4af0021)) (q (w 0x26c027806d09fe 0x1e7a027c05d0022 0x2d40f9800905c6 0x6c0cb804f0dbe) (w 0x6c049805d0022 0x13e074805e8023 0x90c04080450c49 0x1160cb86010976))) (q (q (w 0x4202ec4ad0021 0xaec025400d801a 0x178405280330296 0x1c6c03a81a7002a) (w 0x7fc1c0800900a6 0xb40e587670422 0x17e14d85f6802b 0x18ec31283d30ba9)) (q (w 0x13c038406d8c72 0x1fc326862d058e 0x1d427f856500da 0x17c300802d0012) (w 0x6c02e839d001a 0xc32027c01b007a 0x1540fe872b067a 0x2400a83810422)))) (q (q (q (w 0x4402781cb0ece 0x6c016839d001a 0x112006c011096a 0x65c25a86df0166) (w 0x12c400d8011001a 0x514053400d8022 0x5600883a7015e 0xb611382bd0011)) (q (w 0x14240bf80b903d5 0xf4004838100aa 0x45c0524045872e 0xb400a81b300ee) (w 0x1140cb84b50dbe 0x24c00d800d0022 0x26433a400d8036 0x1d040b185a70023))) (q (q (w 0x182c303860f0c0a 0xd44029834e802b 0x72c039402d801a 0xb4022c003000a) (w 0x3400d839d060a 0x14e04d808c809f 0x1b7c3018121006d 0x17bc30284af0c22)) (q (w 0x13e027801b02c6 0x6c02787630129 0xa3414a8336809f 0x97c12182010142) (w 0x183c10c80f1053a 0x17bc30586090c0e 0x160417b8561009e 0x58c302800d04d6))))) (q (q (q (q (w 0x2c406d40558036 0x181c30781c300bb 0x1604027860b0c12 0x15602a801b04d6) (w 0x18242f7824506a1 0x17e00d800d009e 0x1cc1ef80530029 0x158402f8003000a)) (q (w 0x13c1cd800d05ee 0x6c24280550036 0x6c3b18072809f 0x13e02780050006) (w 0x14e027844b0dbd 0x183c02783e500b1 0x26404240558c0a 0x17bc18e86c5019e))) (q (q (w 0x16602783e500aa 0xf9402c84ad0611 0x18143078055009e 0xb1c17a803680ab) (w 0x17bc01bc6030c22 0x12bc10d80ab0c02 0x16600d804f00aa 0x3402c8123005d)) (q (w 0xda02cc055009e 0x16ac3008053095e 0x1542f7804f06a6 0x15425a801b00b2) (w 0x18440508040806f 0x17bc006860b0c12 0x15842c586e70aa6 0xbdc09481fb04e2)))) (q (q (q (w 0x15401b84af00b2 0xde3078055096a 0x9d414740418962 0x5bc0b8807d06da) (w 0x22412a81a30012 0xb2027c037019a 0xb600d8037019a 0x1814255804f02b1)) (q (w 0x42f7860b0bbe 0xdc18e86c5005a 0x13e2558036805b 0x184413784990055) (w 0x342f7860b0c12 0xbdc30285610b16 0xb6016802b809e 0x83c16783130611))) (q (q (w 0xdc06686de809f 0x180c1ab803480a7 0x1844027860100a6 0x181401b84ab019a) (w 0x1ed2027c02d0036 0xff41e68119000e 0x33402785b1094e 0xb401b800d0036)) (q (w 0x126c01a40078056 0x1e0208006801b 0x1e00384b3006d 0x42ef8093085d) (w 0x12ac02180688057 0x84c0158007005b 0xbba015c00709b6 0x2fc23680c50dbe)))))))) (q (q (q (q (q (q (q (w 0xac3024037800e 0x222c194808e8057 0x17fc142860f05e6 0x192a020c0070056) (w 0x172c44580990956 0xc7436285ff050a 0xae003802b0082 0x1061c6813f0151)) (q (w 0x444016c02d0425 0xac300800709b6 0xc5a015c6050c16 0x58c1a081a90602) (w 0x177c00380930c1e 0x136c01640438002 0x10e021802d800e 0x16e4255815700d1))) (q (q (w 0xb9418c831b0c1e 0x17bc26d80430c02 0x4241534043800e 0x52027c5e1038e) (w 0x183c17b83db0ac2 0xac00d80070c0e 0x73c11740158086 0x1ddc189850b034e)) (q (w 0xb1428186110ebe 0x17fc2f7833f0956 0x12ac0344053800e 0xac00d800700a6) (w 0x60c3074015802a 0x180400385ef09b6 0x1aa00ac02d002a 0x140c2dc8603012e)))) (q (q (q (w 0x8430483130652 0x1634445801e805b 0x180c00fc06b0132 0x136c01086090816) (w 0x10c00385ef0bfe 0x136c156802b002a 0x1043084053800e 0xac12d86090956)) (q (w 0x17fc2f780150086 0x1c26d80010bbe 0x7c2f7404180a6 0x90200fc0070bfe) (w 0x101c29885a70d8e 0x4641ab82430b96 0x12ac1fe84a70c22 0xac00f86090b62))) (q (q (w 0x136c2ff80150086 0x14c00085df000e 0x540208602802b 0xda00ac6050c16) (w 0xeaa00fc0070762 0x15842a68425024a 0x9c41de82a30322 0x183c2d3882d08aa)) (q (w 0x1c2f785ff0c0e 0x6c00f802b8c02 0x183a01bc0150142 0x6c003860706c2) (w 0xde01b82710a9a 0x5401b80a10055 0xde06180088057 0x52015c02b0c15))))) (q (q (q (q (w 0x13a015c02b0966 0x1d7426e808902fe 0x42ef82c5066a 0x30c36f4001800e) (w 0xa041ec86a28083 0x1314288854d083e 0xa8c020860904e2 0x20b41de80a10b4e)) (q (w 0x1c2ff86070c1e 0xac00a801b0002 0x600a84b30c16 0x26c27f804d0bdd) (w 0x8aa015c015095e 0x106003809b095e 0x102021c1530971 0x600a80010056))) (q (q (w 0xb7403183a5064d 0x11b2015c5a71116 0xc8c1cc82ef0032 0x28400a4019800e) (w 0x17fc01586068083 0x144402080070c16 0x600082710daa 0x4aa015c01b0126)) (q (w 0x2842c685a71116 0x144c2ff8001002a 0x9c436a84c5063a 0x630580070056) (w 0x36302800d0c05 0x200ac4b10001 0x15b436f402b895a 0x106000814b10ea)))) (q (q (q (w 0x13fc020808101c9 0x6c2b6802b0d9e 0x106000814b10ea 0xbdc29883710c09) (w 0x1ec300804d800e 0x20200fc01b003e 0x25c27f80e5017e 0x14c40ce8604809f)) (q (w 0x7c0278053800e 0x10400d82f70056 0x19743258468803f 0xc04c8339069a) (w 0xe7400084ad00fe 0xe2c18640038c1e 0xccc30083130db2 0xc0c5807b009a))) (q (q (w 0xe7400084ad0c0a 0x10600f801b000e 0xc020807b004d 0x12b418e86c50c0a) (w 0x7c00d80070002 0xd7c0ae84fc8007 0xdcc06b80f304ca 0x8642e686090ace)) (q (w 0x1b142f785ff0b72 0x1c1388555063a 0x183c03f800b0132 0x1741be400b813a) (w 0x1c2f7888b0c12 0x2c09486e700fe 0xc307801b0c0a 0x440404003803e)))))) (q (q (q (q (q (w 0x25c1b8400b8036 0x180400084ad00a6 0x1b1417b801b0032 0x18140058007063a) (w 0x92001c01f0006 0x425686050c96 0xc00d844b0d9e 0x2e25a80008007)) (q (w 0xd430140038006 0xa00cc4ad0aca 0xf8c0254003802a 0x8f42f0846b0066) (w 0x5c39581c7014a 0x1d743af831102fe 0x428182c50112 0x1ec00180070036))) (q (q (w 0x18141da8610802f 0x180400fc5cd0c1e 0xac17b8531002e 0x6b424d401780f6) (w 0x169c1508047077e 0x183c302807f0022 0x1c00d80170bfe 0x4602d800b8016)) (q (w 0x1814325831908d1 0x180403d80178c1e 0x2c00184ad0816 0xcb42d3401b8002) (w 0x17fc30286030c22 0x42568099000e 0xb430040258036 0x183c3028309002e)))) (q (q (q (w 0x12b400385ef0bfe 0x6c000800b0006 0x425a8011004a 0xe0e48001802a) (w 0xa541bd8013077d 0x90c10083910516 0x19412f82df077a 0x182c30286070432)) (q (w 0xbdc2b086090c1e 0x9f413885550a9a 0x2e0b38000800f 0x2008c0ff0001) (w 0x21c00040138116 0x5e0ec8000802b 0x200dc0790001 0x76c00040258106))) (q (q (w 0xae0b68000804f 0x2016c0f50001 0xe7c00040338df2 0x11e23880008083) (w 0x2001c00304f1 0xd8c000404b86ba 0x13e2488000809b 0x2029c1e70001)) (q (w 0xc54000405584ae 0xa6014800080b3 0x202dc2c10001 0x3f4000405d81be) (w 0x18e104800080bf 0x2032c1bf0001 0x1004000406989d2 0x1b61bf800080d7))))) (q (q (q (q (w 0x2038c0bb0001 0x534000407389ae 0x6130800080eb 0xcbc2f681ed0875) (w 0x12e39d804a80ef 0xf40404079873a 0x12ac258806280fb 0xb4000806a80c7)) (q (w 0xa4402481508003 0x474214805d00b2 0x8c02a80790266 0x1a024c39d0022) (w 0xa0c07486010032 0x1b400980490036 0x18042568110800f 0x43c322401980da))) (q (q (w 0x25c19040558c86 0x91c13981ef0aca 0x180c163807700aa 0x6403081dd082e) (w 0xbdc29886e10c02 0x1b4024826b038a 0x17ec163818e8033 0x18943198615040e)) (q (w 0x71400c85e30c62 0x1804003826b0dc2 0x1e03680130092 0x4c03684350ba1) (w 0x17414882950c1e 0x129200cc6050046 0x2bc207885700a2 0x14c013800b06aa)))) (q (q (q (w 0x15341d6863e8017 0xcc4138831905fe 0x1814301861104ba 0x164058800b0aca) (w 0x64025838f009a 0x44011801b0266 0x4c003806d0c02 0xe6c00b84b88017)) (q (w 0xa0c0368227000a 0x1c009800b00be 0x14c424d8184800b 0xd641bb400785ee) (w 0x18b432186190bb2 0xc7428b801b000e 0x14009806d0c02 0xa002c6050016))) (q (q (w 0xe002803d00fa 0x159410940058956 0x17414882950956 0x18a40c6828e800f) (w 0x84c01a82950c4e 0xa0c074806d0c02 0x5c00285650972 0x1b4003839b0506)) (q (w 0x9400d80130006 0x12c40984005802a 0x181400280030956 0x1b40668226800b) (w 0x1b41ce8063015a 0x46c0994007802a 0x6d4003804f015e 0x5401283810002))))))) (q (q (q (q (w 0xc00280130372 0x80403381428003 0x1243008571013e 0x74036831d0a3e) (w 0x12bc00a82710aaa 0x40098049096a 0x54c0a481928007 0x440a88115004e)) (q (w 0x12d402680b100b2 0x4cc050809f05f6 0x1600080110bbe 0x2003c2250bd1) (w 0x10c0ca400b813e 0x4a4275860100ce 0xbdc2bd82fb000e 0x4c001806d0016))) (q (q (w 0x12d401280050736 0x600084b30002 0x180c2e6812f0c21 0x22001c6090bfe) (w 0x5401b40058ada 0xf41134007804a 0x2b400a801300da 0x104009806d000e)) (q (w 0x400a8025000a 0x182c3e986088003 0xe3c002c2710aaa 0x2e1c38008800f) (w 0x61c30084af0221 0x94000800900da 0x240c38003002a 0x54012807100ea)))) (w 0xe00080130036 0x4603680730001 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1884206),(1,16644964398),(2,1135039063196975146),(3,1135039063198031914),(5,1040424982209970222),(6,1008926173768343639),(7,8522940745993075220505),(8,942126),(9,219),(10,139),(11,1466539),(13,157),(15,12987642871352097210455),(16,129208120172658),(18,147),(20,12281856078),(21,12282388594),(22,11611234350),(23,1058472921126355058),(24,581901642269121693334019063922),(25,134),(28,8855085730906832756774),(29,9298276035065321242670),(31,127008291545169),(32,12282282098),(34,981898530502271091),(35,136904365744242),(43,127008023150799),(45,109413688991858),(50,1017933376915955826),(51,100065759387671),(52,1139539910623338610),(54,1761326),(58,1080993118688264238),(72,5973401625),(99,127004801294382),(103,1585399025263312984),(112,104580126879701933228777551),(131,62129386946608),(135,37783396492998536334155867),(136,1117024664017289303),(137,1058472919313989746),(148,432),(170,41875550215048038563308134632469749807),(176,309521584070549423609117614102),(178,1135039062124118113),(180,129208119550066),(190,1080977168387547161),(194,1585333595798208599),(217,100617461899378),(222,9150593980686123450457),(229,981902930159394931),(257,136904701567183),(263,127008090284239),(273,93696215596118192817561625),(285,1117024664621293736),(292,68725987041360),(305,118211795427442),(313,481935743771099215),(319,563012082338078737),(332,8389369947),(346,15167807602),(356,76171477148609492753850455),(357,563016480385097815),(379,413),(380,544997684231667760),(381,136351656902713),(382,563016481593196636),(387,1040451924875927666),(388,138553095626840),(398,428),(408,6174761042),(420,8634085152673193787484),(437,9298140883638408863804),(445,136354474942544),(452,111230030490288337657126959),(475,123159127916636),(482,37783396483989687744757812),(484,1121523315976249390),(514,1085494517681938478),(517,127008291610738),(533,132502292406318),(550,118761685409906),(589,119857237205085),(604,8338910223695174844530),(629,3547447),(651,3514715),(690,1135030266030686301),(710,131951059410991),(728,129208120270962),(741,1585329197751697487),(810,15503909071),(814,115456841883737),(820,1058473471284658290),(866,3514721),(913,127007553347719),(945,14430101639),(975,13960339595),(1064,129207784521867)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xf241c780e90009 0x1d400184ab015e 0x1601680010022 0x3a40028007008d) (w 0x4403a80030956 0x54012800b0002 0xb241a440038002 0x159406384050856)) (q (w 0x540044005896a 0x4c00d8025000a 0x4425684b10076 0x1b400086010006) (w 0x1814165860e8003 0x96442840038c06 0xe0018610800b 0x17fc302849b0b95))) (q (q (w 0x182c18e86c5000f 0x1e003860a8017 0x46300801b0019 0x360e5800d0c01) (w 0xca003c01b000d 0x4c00d800b001a 0x180c08786108017 0x12c425686050c1e)) (q (w 0xf5c0058013082e 0x180c07086088017 0xc7428b86050bfe 0x2e009801b0016) (w 0x2c006c7630065 0x2c00980108017 0x183a008c4af0017 0x1844033860302c2)))) (q (q (q (w 0x2a00cc2fb0b72 0x284005401d8966 0x41c16183c48047 0xa8c19882fd03ca) (w 0x169c305829906d6 0x17fc30186110c1e 0x6c00985cd0b1a 0x8c00e8011096a)) (q (w 0x1802011c00b0002 0x11400981cb0032 0x9400980150012 0x27c00e80110046) (w 0x46010800b8016 0x66255801302c9 0x5f4307401d8962 0xc22010c5b90c0a))) (q (q (w 0x8425680238026 0x16e400e860f0652 0x86259801d8c0a 0xef4013c0a10071) (w 0x4c0178607016e 0x17fc305800b0002 0x84307801d0bbe 0xe22010c01d096a)) (q (w 0xbdc2b0802d8142 0x182400084af0c22 0x12d4010801d0bfe 0x2c40134021803a) (w 0xbc30383bd0082 0x425a860b0026 0x12cc307800b0bfe 0xbe257801c804f))))) (q (q (q (q (w 0x17fc017802d0c21 0x9c17b85610c12 0x12d40008021003a 0x5c018401d803a) (w 0x5a415a80130972 0x181200bc00b0b62 0x12ac2dc80910046 0x7410186010966)) (q (w 0x9e32a801c8043 0x6f4013800f0c01 0xa42ef83a1095e 0x16e4005801d04fa) (w 0x1812013c0210c1e 0x15c18983090656 0xb6005820f060e 0xb43008091001d))) (q (q (w 0x842dc860f004e 0x7413e80290bbe 0x37411d400f8016 0x87c3348113085a) (w 0x1415a80090e46 0x552002c00b0b62 0x2c00086050026 0x12c425985df0043)) (q (w 0x7413e80290956 0x9e0058477001e 0x13ac111800d0c01 0xa42ef860f0252) (w 0x181c000800b04fa 0x7400780270b72 0x3e1848604801b 0x160028011002d)))) (q (q (q (w 0x169a008c00b0815 0x1814305861104fe 0x12ac04e80970b9a 0xfc0884017801a) (w 0x5c008860106f6 0x1c1318056803b 0xbdc298800d0016 0x33c04c849a800f)) (q (w 0x1c3008319030a 0x181430782f70a62 0x17fa003c01d002e 0x197410782bf04e6) (w 0x8c2b286030626 0x1814256801b0022 0x12c400286090c1e 0xc03d801e800b))) (q (q (w 0xbdc29880050c02 0x1600384b1095a 0xbe2003c09d0019 0x183c30585a70556) (w 0x1c2c686050c0e 0x600280010956 0x177c30280210031 0x12dc002800108ee)) (q (w 0x15941db40018002 0x12b400d8013000b 0x2003c001000e 0x1e7c0044011895a) (w 0x180422682950ec6 0x180c00183130492 0x443028611001e 0x400384b10026)))))) (q (q (w 0x27c00640018016 0x1a400240018002 0x1bc18780650736 0x16c04e80c9013e) (w 0x940db8009015e 0x9f400a80130036 0xa402081a10366 0x3400580010056)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h75 h79 h95 h96 h97 h111 h119 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R (R (R u79 (R (R Z775 u71 71) u75 75) 79) u95 95) u111 111)
  have u77 := (R (R (R u79 (R (R Z776 u71 71) u75 75) 79) u95 95) u111 111)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1746,(R Z2776 u50 50),(R (R Z4068 u32 32) u96 96)⟩,⟨(R u77 Z653 77),(R Z1979 u55 55),(R (R Z3096 u59 59) u64 64),(R u77 Z653 77)⟩,⟨Z1065,Z2185,Z3635,Z1065⟩,⟨(R u82 Z1322 82),(R (R Z2458 u16 16) u64 64),Z3861,(R u82 Z1322 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1792,(R (R Z2881 u55 55) u64 64),Z4122⟩,⟨(R u80 (R u79 Z812 79) 80),Z2020,(R u128 Z3215 128),(R u80 (R u79 Z812 79) 80)⟩,⟨Z1126,Z2235,Z3724,Z1126⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2594,Z3895,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z357,(R u98 Z1841 98),(R (R Z2938 u59 59) u61 61),Z4157⟩,⟨Z952,Z2065,Z3328,Z952⟩,⟨Z1201,(R Z2297 u61 61),Z3771,Z1201⟩,⟨(R Z1442 u96 96),Z2655,Z3931,(R Z1442 u96 96)⟩⟩,⟨⟨Z532,(R Z1903 u97 97),Z2977,Z532⟩,⟨(R u82 Z1008 82),(R Z2112 u97 97),Z3540,(R u82 Z1008 82)⟩,⟨Z1262,Z2343,Z3826,Z1262⟩,⟨Z1509,(R (R Z2724 u55 55) u61 61),Z4039,Z1509⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1764,Z2782,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u79 (R u77 Z659 77) 79),Z1985,(R u128 Z3115 128),(R u79 (R u77 Z659 77) 79)⟩,⟨(R Z1074 u81 81),(R Z2196 u59 59),Z3644,(R Z1074 u81 81)⟩,⟨Z1341,(R u80 Z2479 80),Z3868,Z1341⟩⟩,⟨⟨(R u65 Z226 65),(R u34 Z1800 34),(R u128 Z2900 128),Z4128⟩,⟨(R u82 Z906 82),Z2028,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u82 Z906 82)⟩,⟨(R Z1153 u55 55),Z2242,Z3738,(R Z1153 u55 55)⟩,⟨Z1394,(R (R Z2616 u55 55) u59 59),Z3906,Z1394⟩⟩,⟨⟨(R u80 Z399 80),Z1867,Z2958,Z4164⟩,⟨Z963,Z2077,Z3339,Z963⟩,⟨Z1215,(R (R Z2302 u13 13) u61 61),Z3786,Z1215⟩,⟨Z1447,(R Z2670 u50 50),Z3939,Z1447⟩⟩,⟨⟨(R Z590 u16 16),(R u34 Z1916 34),Z2994,(R Z590 u16 16)⟩,⟨Z1023,(R u34 Z2125 34),Z3575,Z1023⟩,⟨Z1271,Z2361,Z3831,Z1271⟩,⟨Z1535,(R (R Z2747 u119 119) u125 125),Z4046,Z1535⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1777,Z2794,(R (R Z4078 u32 32) u96 96)⟩,⟨(R (R Z693 u13 13) u16 16),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3194,(R (R Z693 u13 13) u16 16)⟩,⟨Z1100,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3684,Z1100⟩,⟨Z1358,Z2499,Z3878,Z1358⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z1826 98),(R u128 Z2905 128),Z4135⟩,⟨Z917,Z2041,(R u128 (R u127 Z3295 127) 128),Z917⟩,⟨(R (R Z1177 u95 95) u119 119),Z2254,Z3758,(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1420 u32 32),Z2636,Z3916,(R Z1420 u32 32)⟩⟩,⟨⟨(R u65 Z440 65),Z1886,(R Z2962 u123 123),(R u65 Z440 65)⟩,⟨(R u18 Z972 18),Z2093,Z3458,(R u18 Z972 18)⟩,⟨(R Z1234 u96 96),Z2329,Z3800,(R Z1234 u96 96)⟩,⟨(R (R Z1471 u13 13) u61 61),(R Z2696 u114 114),Z3950,(R (R Z1471 u13 13) u61 61)⟩⟩,⟨⟨Z611,(R u98 Z1936 98),Z3001,Z611⟩,⟨Z1038,(R u98 Z2148 98),Z3591,Z1038⟩,⟨Z1280,(R u63 Z2388 63),Z3837,Z1280⟩,⟨(R u63 Z1571 63),(R (R Z2752 u119 119) u125 125),Z4053,(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1781,Z2871,Z4112⟩,⟨(R u80 (R u79 Z805 79) 80),Z2015,(R (R Z3199 u61 61) u64 64),(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1109 82),Z2229,Z3718,(R u82 Z1109 82)⟩,⟨(R Z1366 u59 59),Z2525,Z3883,(R Z1366 u59 59)⟩⟩,⟨⟨Z310,(R u98 Z1836 98),Z2932,Z4139⟩,⟨Z948,Z2045,Z3317,Z948⟩,⟨Z1182,Z2258,Z3762,Z1182⟩,⟨Z1429,(R (R Z2646 u119 119) u123 123),(R (R Z3925 u32 32) u96 96),Z1429⟩⟩,⟨⟨(R Z510 u66 66),Z1894,Z2966,(R Z510 u66 66)⟩,⟨(R u82 Z998 82),Z2102,Z3495,(R u82 Z998 82)⟩,⟨Z1247,Z2333,Z3813,Z1247⟩,⟨(R u77 Z1490 77),Z2706,Z3959,(R u77 Z1490 77)⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),(R u98 Z1944 98),Z3085,(R u79 (R u77 Z647 77) 79)⟩,⟨Z1053,(R u98 Z2157 98),Z3613,Z1053⟩,⟨(R u18 Z1290 18),(R u63 Z2399 63),Z3854,(R u18 Z1290 18)⟩,⟨(R u98 Z1735 98),Z2757,Z4060,(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1751,(R Z2778 u50 50),(R (R Z4069 u32 32) u96 96)⟩,⟨(R u79 (R u77 Z656 77) 79),(R Z1982 u55 55),(R u128 Z3109 128),(R u79 (R u77 Z656 77) 79)⟩,⟨Z1069,(R Z2191 u59 59),Z3639,Z1069⟩,⟨(R u82 Z1323 82),(R (R Z2459 u16 16) u64 64),Z3863,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z193 u66 66),(R Z1794 u97 97),(R (R Z2883 u55 55) u64 64),Z4123⟩,⟨(R u80 Z816 80),Z2021,(R u128 Z3216 128),(R u80 Z816 80)⟩,⟨Z1129,Z2236,Z3733,Z1129⟩,⟨(R (R Z1391 u75 75) u123 123),Z2598,Z3896,(R (R Z1391 u75 75) u123 123)⟩⟩,⟨⟨Z363,Z1852,Z2946,Z4160⟩,⟨Z960,Z2070,Z3333,Z960⟩,⟨Z1211,(R Z2298 u13 13),Z3773,Z1211⟩,⟨(R Z1443 u96 96),Z2656,Z3934,(R Z1443 u96 96)⟩⟩,⟨⟨Z565,(R u34 Z1906 34),Z2978,Z565⟩,⟨(R u82 Z1009 82),(R Z2115 u97 97),Z3542,(R u82 Z1009 82)⟩,⟨Z1264,Z2345,Z3828,Z1264⟩,⟨Z1510,(R (R Z2726 u55 55) u61 61),Z4041,Z1510⟩⟩⟩,⟨⟨⟨Z88,Z1765,Z2783,(R (R Z4075 u32 32) u96 96)⟩,⟨(R u79 (R u77 Z660 77) 79),(R (R Z2005 u111 111) u119 119),(R u128 Z3116 128),(R u79 (R u77 Z660 77) 79)⟩,⟨Z1076,(R (R Z2218 u75 75) u111 111),Z3680,Z1076⟩,⟨Z1344,(R u128 (R u80 Z2480 80) 128),Z3873,Z1344⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R u34 Z1802 34),Z2901,Z4129⟩,⟨(R u82 Z907 82),Z2031,(R u128 (R u127 Z3291 127) 128),(R u82 Z907 82)⟩,⟨(R Z1154 u55 55),Z2250,Z3739,(R Z1154 u55 55)⟩,⟨Z1398,(R (R Z2619 u55 55) u59 59),Z3908,Z1398⟩⟩,⟨⟨(R Z402 u71 71),Z1868,(R (R Z2959 u123 123) u125 125),Z4166⟩,⟨(R Z964 u81 81),Z2083,Z3341,(R Z964 u81 81)⟩,⟨Z1218,(R u77 Z2311 77),Z3787,Z1218⟩,⟨Z1458,Z2679,Z3945,Z1458⟩⟩,⟨⟨(R u80 Z608 80),(R u34 Z1917 34),Z2995,(R u80 Z608 80)⟩,⟨Z1025,(R u34 Z2131 34),Z3579,Z1025⟩,⟨Z1273,Z2363,Z3832,Z1273⟩,⟨(R Z1552 u96 96),(R (R Z2748 u119 119) u125 125),Z4048,(R Z1552 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1778,Z2795,Z4104⟩,⟨(R u80 (R u77 Z700 77) 80),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3195,(R u80 (R u77 Z700 77) 80)⟩,⟨(R u82 Z1103 82),Z2223,Z3686,(R u82 Z1103 82)⟩,⟨(R Z1363 u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3880,(R Z1363 u59 59)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1827 98),(R Z2908 u119 119),Z4136⟩,⟨Z922,Z2042,(R u128 (R u127 Z3296 127) 128),Z922⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2255,Z3759,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1423,(R (R Z2641 u119 119) u123 123),Z3917,Z1423⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z1888,(R Z2963 u125 125),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u18 Z983 18),Z2094,Z3488,(R u18 Z983 18)⟩,⟨Z1235,Z2330,Z3803,Z1235⟩,⟨(R (R Z1472 u13 13) u61 61),(R Z2697 u114 114),Z3951,(R (R Z1472 u13 13) u61 61)⟩⟩,⟨⟨(R Z615 u75 75),(R u98 Z1937 98),(R Z3015 u114 114),(R Z615 u75 75)⟩,⟨Z1043,(R u98 Z2151 98),Z3595,Z1043⟩,⟨(R Z1282 u81 81),(R u63 Z2390 63),Z3840,(R Z1282 u81 81)⟩,⟨(R (R Z1574 u15 15) u32 32),Z2753,Z4054,(R (R Z1574 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),Z1789,Z2872,Z4113⟩,⟨(R u80 (R u79 Z807 79) 80),Z2016,(R (R Z3200 u61 61) u64 64),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u82 Z1113 82),Z2230,Z3719,(R u82 Z1113 82)⟩,⟨(R Z1367 u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3884,(R Z1367 u59 59)⟩⟩,⟨⟨Z316,(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),Z4140⟩,⟨Z949,Z2047,Z3318,Z949⟩,⟨Z1186,Z2259,Z3763,Z1186⟩,⟨Z1430,Z2647,Z3928,Z1430⟩⟩,⟨⟨Z516,Z1898,Z2968,Z516⟩,⟨(R u82 Z999 82),Z2103,Z3496,(R u82 Z999 82)⟩,⟨Z1248,Z2339,Z3816,Z1248⟩,⟨(R (R Z1495 u95 95) u125 125),Z2710,Z3960,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u79 (R u77 Z648 77) 79),(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64),(R u79 (R u77 Z648 77) 79)⟩,⟨Z1058,(R u98 Z2163 98),Z3620,Z1058⟩,⟨(R u18 Z1303 18),Z2435,Z3858,(R u18 Z1303 18)⟩,⟨(R u98 Z1736 98),Z2762,Z4063,(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1752,(R Z2779 u50 50),(R (R Z4070 u32 32) u96 96)⟩,⟨(R u79 (R u77 Z657 77) 79),(R Z1983 u55 55),(R u128 Z3110 128),(R u79 (R u77 Z657 77) 79)⟩,⟨(R Z1070 u81 81),(R Z2193 u59 59),Z3641,(R Z1070 u81 81)⟩,⟨(R u82 Z1325 82),(R (R Z2460 u16 16) u64 64),Z3864,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1795 u97 97),(R (R Z2884 u55 55) u64 64),Z4124⟩,⟨(R (R u80 Z829 80) u96 96),Z2025,(R Z3228 u125 125),(R (R u80 Z829 80) u96 96)⟩,⟨Z1135,Z2240,Z3735,Z1135⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z2604,Z3902,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R Z378 u16 16),Z1854,Z2947,Z4161⟩,⟨Z961,Z2074,Z3335,Z961⟩,⟨Z1212,(R (R Z2299 u13 13) u61 61),Z3774,Z1212⟩,⟨(R Z1445 u96 96),Z2664,Z3936,(R Z1445 u96 96)⟩⟩,⟨⟨Z569,(R u34 Z1910 34),(R Z2989 u50 50),Z569⟩,⟨(R u82 Z1010 82),(R Z2116 u97 97),Z3543,(R u82 Z1010 82)⟩,⟨Z1265,Z2356,Z3829,Z1265⟩,⟨Z1519,Z2736,Z4044,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1768 u33 33),Z2787,(R (R Z4076 u32 32) u96 96)⟩,⟨(R u77 Z669 77),(R (R Z2006 u71 71) u111 111),(R Z3121 u123 123),(R u77 Z669 77)⟩,⟨(R u18 Z1089 18),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3682,(R u18 Z1089 18)⟩,⟨Z1352,(R u128 (R u80 Z2481 80) 128),Z3874,Z1352⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R u34 Z1811 34),(R u128 Z2902 128),Z4131⟩,⟨(R u82 Z910 82),Z2039,(R u128 (R u127 Z3292 127) 128),(R u82 Z910 82)⟩,⟨(R Z1155 u55 55),Z2252,Z3741,(R Z1155 u55 55)⟩,⟨Z1403,(R (R Z2620 u55 55) u59 59),Z3909,Z1403⟩⟩,⟨⟨(R u1 Z420 1),Z1880,(R (R Z2960 u123 123) u125 125),Z4167⟩,⟨(R Z966 u81 81),(R Z2089 u33 33),Z3393,(R Z966 u81 81)⟩,⟨(R Z1232 u96 96),(R u77 Z2320 77),Z3789,(R Z1232 u96 96)⟩,⟨(R Z1469 u61 61),Z2681,(R (R Z3946 u32 32) u96 96),(R Z1469 u61 61)⟩⟩,⟨⟨(R u80 Z609 80),(R u34 Z1922 34),Z2997,(R u80 Z609 80)⟩,⟨Z1032,(R u34 Z2134 34),Z3582,Z1032⟩,⟨Z1274,Z2381,Z3833,Z1274⟩,⟨(R u63 Z1566 63),(R Z2749 u119 119),Z4049,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1779,(R Z2805 u114 114),Z4105⟩,⟨(R u80 (R u77 Z701 77) 80),Z2011,Z3196,(R u80 (R u77 Z701 77) 80)⟩,⟨(R u82 Z1107 82),Z2227,Z3697,(R u82 Z1107 82)⟩,⟨(R Z1364 u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3881,(R Z1364 u59 59)⟩⟩,⟨⟨Z304,(R u98 Z1828 98),Z2912,Z4137⟩,⟨Z926,Z2043,(R u128 (R u127 Z3298 127) 128),Z926⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2256,Z3760,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1424,(R (R Z2642 u119 119) u123 123),Z3918,Z1424⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z1892,(R (R Z2964 u123 123) u125 125),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u18 Z985 18),Z2096,Z3489,(R u18 Z985 18)⟩,⟨Z1236,Z2331,Z3806,Z1236⟩,⟨(R (R Z1473 u13 13) u61 61),(R Z2699 u114 114),Z3952,(R (R Z1473 u13 13) u61 61)⟩⟩,⟨⟨(R u79 (R u77 Z645 77) 79),(R u98 Z1942 98),(R Z3017 u114 114),(R u79 (R u77 Z645 77) 79)⟩,⟨Z1051,(R u98 Z2152 98),Z3596,Z1051⟩,⟨(R Z1285 u81 81),(R u63 Z2394 63),Z3847,(R Z1285 u81 81)⟩,⟨(R u34 Z1719 34),Z2755,Z4055,(R u34 Z1719 34)⟩⟩⟩,⟨⟨⟨Z172,Z1790,Z2878,Z4114⟩,⟨(R u80 (R u79 Z808 79) 80),Z2018,(R (R Z3201 u61 61) u64 64),(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1115 82),Z2232,Z3721,(R u82 Z1115 82)⟩,⟨Z1369,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3885,Z1369⟩⟩,⟨⟨Z319,(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),Z4154⟩,⟨Z950,Z2063,Z3325,Z950⟩,⟨Z1189,Z2275,Z3764,Z1189⟩,⟨Z1436,Z2652,Z3929,Z1436⟩⟩,⟨⟨Z522,(R Z1900 u97 97),Z2969,Z522⟩,⟨(R u82 Z1000 82),Z2106,Z3531,(R u82 Z1000 82)⟩,⟨Z1254,Z2341,Z3817,Z1254⟩,⟨Z1500,(R (R Z2721 u55 55) u61 61),(R (R Z4019 u32 32) u96 96),Z1500⟩⟩,⟨⟨(R u77 Z651 77),Z1958,(R (R Z3093 u59 59) u64 64),(R u77 Z651 77)⟩,⟨Z1063,Z2170,Z3632,Z1063⟩,⟨(R u18 Z1306 18),Z2446,Z3859,(R u18 Z1306 18)⟩,⟨(R u98 Z1739 98),Z2767,Z4064,(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1763,Z2781,(R (R Z4073 u32 32) u96 96)⟩,⟨(R u79 (R u77 Z658 77) 79),(R Z1984 u55 55),(R u128 Z3114 128),(R u79 (R u77 Z658 77) 79)⟩,⟨(R Z1072 u81 81),(R Z2195 u59 59),Z3642,(R Z1072 u81 81)⟩,⟨(R u82 Z1329 82),(R (R Z2461 u16 16) u64 64),Z3866,(R u82 Z1329 82)⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R Z1796 u97 97),(R u128 Z2899 128),Z4127⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2026,(R u63 Z3246 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1151 u55 55),Z2241,Z3737,(R Z1151 u55 55)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2615 u55 55) u59 59),(R (R Z3903 u32 32) u96 96),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u80 Z396 80),Z1866,Z2948,Z4163⟩,⟨Z962,Z2076,Z3337,Z962⟩,⟨Z1214,(R (R Z2300 u13 13) u61 61),Z3784,Z1214⟩,⟨(R Z1446 u96 96),Z2665,Z3938,(R Z1446 u96 96)⟩⟩,⟨⟨Z573,(R u34 Z1911 34),(R Z2990 u50 50),Z573⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),Z3560,(R u82 Z1011 82)⟩,⟨Z1268,Z2357,Z3830,Z1268⟩,⟨Z1533,Z2745,Z4045,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1769 u33 33),Z2788,(R (R Z4077 u32 32) u96 96)⟩,⟨Z671,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3177,Z671⟩,⟨(R u18 Z1094 18),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3683,(R u18 Z1094 18)⟩,⟨Z1355,Z2488,Z3875,Z1355⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1815 34),(R u128 Z2903 128),Z4132⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2040,(R u128 (R u127 Z3293 127) 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1156,Z2253,Z3756,Z1156⟩,⟨Z1404,Z2630,Z3914,Z1404⟩⟩,⟨⟨(R u1 Z421 1),Z1881,(R (R Z2961 u123 123) u125 125),(R u1 Z421 1)⟩,⟨(R Z967 u81 81),Z2091,Z3439,(R Z967 u81 81)⟩,⟨(R Z1233 u96 96),(R (R Z2323 u111 111) u125 125),Z3791,(R Z1233 u96 96)⟩,⟨(R (R Z1470 u13 13) u61 61),Z2682,Z3949,(R (R Z1470 u13 13) u61 61)⟩⟩,⟨⟨(R u80 Z610 80),(R u98 Z1932 98),Z2998,(R u80 Z610 80)⟩,⟨Z1037,(R u98 Z2145 98),Z3589,Z1037⟩,⟨Z1277,(R u63 Z2385 63),Z3835,Z1277⟩,⟨(R u63 Z1568 63),(R (R Z2750 u119 119) u125 125),(R (R Z4050 u32 32) u96 96),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1780,Z2859,Z4110⟩,⟨(R u80 (R u79 Z804 79) 80),Z2013,(R (R Z3198 u61 61) u64 64),(R u80 (R u79 Z804 79) 80)⟩,⟨(R u82 Z1108 82),Z2228,Z3716,(R u82 Z1108 82)⟩,⟨(R Z1365 u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3882,(R Z1365 u59 59)⟩⟩,⟨⟨Z307,(R u98 Z1829 98),Z2922,Z4138⟩,⟨Z935,Z2044,(R u128 (R Z3316 u96 96) 128),Z935⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2257,Z3761,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1428,(R (R Z2645 u119 119) u123 123),Z3923,Z1428⟩⟩,⟨⟨(R u65 Z452 65),Z1893,Z2965,(R u65 Z452 65)⟩,⟨(R u82 Z997 82),Z2100,Z3493,(R u82 Z997 82)⟩,⟨Z1245,Z2332,Z3810,Z1245⟩,⟨(R u77 Z1479 77),Z2700,Z3956,(R u77 Z1479 77)⟩⟩,⟨⟨(R u79 (R u77 Z646 77) 79),(R u98 Z1943 98),Z3071,(R u79 (R u77 Z646 77) 79)⟩,⟨Z1052,(R u98 Z2154 98),Z3606,Z1052⟩,⟨(R Z1286 u81 81),(R u63 Z2396 63),Z3848,(R Z1286 u81 81)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2756,Z4056,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z1791,(R (R Z2880 u55 55) u64 64),Z4115⟩,⟨(R u80 (R u79 Z810 79) 80),Z2019,(R u128 Z3214 128),(R u80 (R u79 Z810 79) 80)⟩,⟨(R u82 Z1120 82),Z2233,Z3722,(R u82 Z1120 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3886,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z353,(R u98 Z1840 98),(R (R Z2935 u59 59) u61 61),Z4156⟩,⟨Z951,Z2064,Z3327,Z951⟩,⟨Z1192,Z2276,Z3765,Z1192⟩,⟨(R Z1441 u96 96),Z2653,Z3930,(R Z1441 u96 96)⟩⟩,⟨⟨Z528,(R Z1901 u97 97),Z2972,Z528⟩,⟨(R u82 Z1007 82),Z2109,Z3536,(R u82 Z1007 82)⟩,⟨(R Z1256 u17 17),Z2342,Z3823,(R Z1256 u17 17)⟩,⟨Z1507,(R (R Z2722 u55 55) u61 61),(R (R Z4035 u32 32) u96 96),Z1507⟩⟩,⟨⟨(R u77 Z652 77),Z1959,(R (R Z3094 u59 59) u64 64),(R u77 Z652 77)⟩,⟨Z1064,Z2172,Z3633,Z1064⟩,⟨(R u82 Z1316 82),(R Z2456 u64 64),Z3860,(R u82 Z1316 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2768,(R (R Z4067 u32 32) u96 96),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
