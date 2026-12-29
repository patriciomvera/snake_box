import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3837174995301750325256) (lf 7315628109) (lf 3350935)) (node (lf 11745222795) (lf 96768768688270) (lf 14832803989) (lf 10200834072)) (node (lf 1253401) (lf 101717107957927) (lf 121510666272924) (lf 1335408)) (node (lf 17594266632214) (lf 614467) (lf 7315742797) (lf 1876080))) (node (node (lf 10134560903) (lf 58827831894059) (lf 43985431740430) (lf 3309867)) (node (lf 936845490254872712) (lf 32439284441139) (lf 972895731106496662) (lf 10469269532)) (node (lf 7969822190145161576584) (lf 12416639157) (lf 1053968771944571042) (lf 11677925422)) (node (lf 417827) (lf 6912925767) (lf 508966138500743216) (lf 417827))) (node (node (lf 1138699) (lf 6862972516324592599178) (lf 50033618214931) (lf 3178821)) (node (lf 14161240211) (lf 133603213598867) (lf 66526426767385) (lf 1335326)) (node (lf 120407060603027) (lf 103916399648939) (lf 56631426072614) (lf 15369453626)) (node (lf 1876149) (lf 7047159881) (lf 7852679253) (lf 1876149))) (node (node (lf 13624500363) (lf 12684992653) (lf 1089990970819895442) (lf 3342675)) (node (lf 30238650327059) (lf 12685090997) (lf 120410617757850) (lf 12214255651)) (node (lf 103914386186389) (lf 12685107381) (lf 128108407095464) (lf 128657222615126)) (node (lf 127005875314855) (lf 6107521035) (lf 7852630109) (lf 127005875314855)))) (node (node (node (lf 1204363) (lf 15637749927) (lf 13758980237) (lf 3178789)) (node (lf 11879440525) (lf 62125695688749) (lf 48934106488855) (lf 102264782405656)) (node (lf 101715094462601) (lf 101167352135846) (lf 6241787937) (lf 1335416)) (node (lf 1318945) (lf 1679561) (lf 7315497005) (lf 1876088))) (node (node (lf 11208351879) (lf 90068884478223274941366282) (lf 1712209) (lf 3244337)) (node (lf 5570224147) (lf 63225878470707) (lf 5973401685) (lf 102265050841116)) (node (lf 17044376608779) (lf 101717107875993) (lf 827491) (lf 119858981978166)) (node (lf 1466531) (lf 127008023060679) (lf 63779392733266) (lf 1466531))) (node (node (lf 2885902347) (lf 1417261) (lf 102158438002440724053245970) (lf 3293509)) (node (lf 86321931657363) (lf 8929061900174174208146) (lf 119311240331416) (lf 548894)) (node (lf 120409073868947) (lf 103366643826842) (lf 127558852591782) (lf 133053390143546)) (node (lf 56628003282983) (lf 13490512009) (lf 112434528969722038816768052) (lf 56628003282983))) (node (node (lf 95118293049483) (lf 1433647) (lf 7852433491) (lf 3342691)) (node (lf 47832447049751) (lf 16443220149) (lf 761947) (lf 14362001443)) (node (lf 103914386137229) (lf 103916399599773) (lf 59380809154602) (lf 14630559834)) (node (lf 127005338427527) (lf 129207314784459) (lf 7785513052) (lf 127005338427527)))) (node (node (node (lf 1105927) (lf 15637881001) (lf 15906611405) (lf 3309861)) (node (lf 14027202701) (lf 11879702701) (lf 47834259308566) (lf 10201374744)) (node (lf 101715094446217) (lf 1515577) (lf 6174670880) (lf 117659421818926)) (node (lf 2214830105) (lf 1876173) (lf 130307430383788) (lf 15436021862))) (node (node (lf 13356032135) (lf 129204361732267) (lf 7583965261) (lf 3211577)) (node (lf 10134659219) (lf 100617462112403) (lf 5973401625) (lf 10469810204)) (node (lf 32437673615379) (lf 1531963) (lf 1876195) (lf 128655075131446)) (node (lf 1384611) (lf 117661167575174) (lf 133605898215603) (lf 1384611))) (node (node (lf 10403029131) (lf 7315267629) (lf 133605361361107) (lf 3342663)) (node (lf 954862087250813074) (lf 4094074931) (lf 50583642456090) (lf 1875998)) (node (lf 981886983818403986) (lf 33539064504349) (lf 62129454243913) (lf 1876035)) (node (lf 56628540137479) (lf 15638143177) (lf 134705476960436) (lf 56628540137479))) (node (node (lf 112711552966797) (lf 26391433527334) (lf 14564368595) (lf 3309933)) (node (lf 100615582834823) (lf 31339772796967) (lf 6241869853) (lf 1876003)) (node (lf 8117288054694580748428) (lf 1548473) (lf 129758144512202) (lf 14630649946)) (node (lf 8486322021408760414342) (lf 119860459298954) (lf 3162371) (lf 8486322021408760414342)))) (node (node (node (lf 4764852231) (lf 32438747504683) (lf 5436432399) (lf 3309863)) (node (lf 936836692953890952) (lf 1450159) (lf 118211661586583) (lf 10201464856)) (node (lf 6789122479188201341064) (lf 66524279119897) (lf 106993846205060452603936802) (lf 126455514972206)) (node (lf 1319065) (lf 5839069255) (lf 62129655578704) (lf 16241279088))) (node (node (lf 11342520455) (lf 102816082649227) (lf 50033618231379) (lf 3244349)) (node (lf 10403111059) (lf 133602810945683) (lf 5973385241) (lf 10469900316)) (node (lf 50031738740763) (lf 32989308665898) (lf 1892455) (lf 12482797626)) (node (lf 1482921) (lf 5973286983) (lf 133605831098546) (lf 1482921))) (node (node (lf 11476787339) (lf 11611234445) (lf 133605092909203) (lf 3342667)) (node (lf 17044108140551) (lf 12416622771) (lf 120960977617098) (lf 16241279006)) (node (lf 33537319477275) (lf 4094124061) (lf 66528037642313) (lf 119861129461846)) (node (lf 100617059377319) (lf 6107537483) (lf 66528238960728) (lf 100617059377319))) (node (node (lf 2080497675) (lf 97318524510375) (lf 14832836821) (lf 3187075)) (node (lf 118209782145159) (lf 30790016974886) (lf 121510733455517) (lf 15436374118)) (node (lf 8117414157133615890572) (lf 1515681) (lf 129207784521898) (lf 15436914790)) (node (lf 3825541159) (lf 6241755211) (lf 3260675) (lf 3825541159))))) (node (node (node (node (lf 1138823) (lf 11879653543) (lf 14027432139) (lf 3211529)) (node (lf 11745222791) (lf 96768768655502) (lf 16443416725) (lf 10939990040)) (node (lf 84122774184073) (lf 101717107957911) (lf 121510263619740) (lf 16241279011)) (node (lf 17594266632206) (lf 680003) (lf 7315742765) (lf 16241279077))) (node (node (lf 11208302727) (lf 58827026554891) (lf 5369315342) (lf 3326251)) (node (lf 1204243) (lf 63225610018867) (lf 118761685827734) (lf 10940022812)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 1089997568963535010) (lf 102266795671606)) (node (lf 811043) (lf 5839052807) (lf 1990771) (lf 811043))) (node (node (lf 1812062219) (lf 8633913991695816810658) (lf 63227757748243) (lf 3195205)) (node (lf 14161436819) (lf 6863008549520194945170) (lf 119311441764505) (lf 11677319198)) (node (lf 102814874558603) (lf 103916399583387) (lf 127008828350631) (lf 126456320278586)) (node (lf 1026919682631073954) (lf 14027399367) (lf 7852679221) (lf 1026919682631073954))) (node (node (lf 7453250302387237781643) (lf 15906349229) (lf 1744981) (lf 3318163)) (node (lf 47830836371475) (lf 12416622741) (lf 1810525) (lf 12215148598)) (node (lf 121506572230805) (lf 12685107373) (lf 1925227) (lf 14362214486)) (node (lf 127004935774343) (lf 7181262859) (lf 7852630077) (lf 127004935774343)))) (node (node (node (lf 1335435) (lf 12416589993) (lf 14832771277) (lf 3195173)) (node (lf 11879440521) (lf 62125695688745) (lf 48384350765126) (lf 10201096216)) (node (lf 119307280507017) (lf 101167352135830) (lf 5973352481) (lf 100067235512366)) (node (lf 18144022470681) (lf 1745097) (lf 110016382146554406048989228) (lf 128658296356966))) (node (node (lf 13355835527) (lf 90068884532266470469812234) (lf 663629) (lf 3277107)) (node (lf 3422773267) (lf 63225610002451) (lf 66526426882133) (lf 10469531676)) (node (lf 32437673631771) (lf 12416622745) (lf 860261) (lf 12214640694)) (node (lf 1859747) (lf 118210990497927) (lf 63779392733234) (lf 1859747))) (node (node (lf 5033385995) (lf 3288703019) (lf 102158438020455122562727954) (lf 3342661)) (node (lf 99516339626131) (lf 8929061901273685835922) (lf 1794139) (lf 14362001438)) (node (lf 120409073868939) (lf 103366643761306) (lf 127008761233574) (lf 12483231802)) (node (lf 56628540153895) (lf 14564335817) (lf 134706483601589) (lf 56628540153895))) (node (node (lf 112710479093899) (lf 26941189349415) (lf 6241853525) (lf 3178857)) (node (lf 84023517546404981246148614) (lf 16443154581) (lf 6241869853) (lf 14362632278)) (node (lf 121508719730837) (lf 12685058205) (lf 58830449360938) (lf 15369715802)) (node (lf 127005875298439) (lf 120410282221707) (lf 7785513020) (lf 127005875298439)))) (node (node (node (lf 1006706695) (lf 15637749897) (lf 14832738445) (lf 3326245)) (node (lf 14027202697) (lf 11879702701) (lf 119311441748167) (lf 15369175064)) (node (lf 119307280490633) (lf 66524279136309) (lf 5906235424) (lf 119858445107246)) (node (lf 10805813401) (lf 1876181) (lf 62129722695761) (lf 15704391786))) (node (node (lf 7305658333200028598407) (lf 102815948431499) (lf 7583965257) (lf 3277113)) (node (lf 10403094675) (lf 133602945179827) (lf 66526426882121) (lf 15369207836)) (node (lf 50029859659795) (lf 33539064487963) (lf 1908965) (lf 12214730806)) (node (lf 1417379) (lf 126457260597382) (lf 134156727894226) (lf 1417379))) (node (node (lf 11476770955) (lf 7315365933) (lf 133604958691475) (lf 3162443)) (node (lf 954862087519248530) (lf 4094107701) (lf 50583642390554) (lf 15435874334)) (node (lf 981886983818403978) (lf 4094124085) (lf 62129454243881) (lf 15704342595)) (node (lf 88858040197222780681601030) (lf 14564270217) (lf 66528306077785) (lf 88858040197222780681601030))) (node (node (lf 918828892453707914) (lf 26391433527310) (lf 14832804051) (lf 3285391)) (node (lf 118207768879239) (lf 31339772796951) (lf 761941) (lf 1335397)) (node (lf 8117414157133615939732) (lf 1548465) (lf 129758144512170) (lf 133055537627226)) (node (lf 8486322024707295297670) (lf 128656552321162) (lf 3187075) (lf 8486322024707295297670)))) (node (node (node (lf 4764917767) (lf 58827026571307) (lf 5436399631) (lf 3326247)) (node (lf 936845489046913160) (lf 1450157) (lf 118761685926086) (lf 133051108442136)) (node (lf 7969714099905612644488) (lf 66524279021593) (lf 106994141352965631956762658) (lf 128654538260526)) (node (lf 1335331) (lf 6912811079) (lf 62129655578672) (lf 983152))) (node (node (lf 11342651529) (lf 129205167055019) (lf 63227757764691) (lf 3277117)) (node (lf 12013723795) (lf 102816619585683) (lf 66526426865689) (lf 133051376877596)) (node (lf 50031738707987) (lf 32989308665882) (lf 57181517660230) (lf 117660227125306)) (node (lf 1876137) (lf 7047028807) (lf 2007157) (lf 1876137))) (node (node (lf 13624270987) (lf 15906218155) (lf 133605361344659) (lf 3162451)) (node (lf 30238650343447) (lf 12685058227) (lf 120960977617050) (lf 983070)) (node (lf 3394471143134332141588) (lf 4094074909) (lf 66528037642281) (lf 14362124374)) (node (lf 96218610196615) (lf 7181279307) (lf 66528238960696) (lf 96218610196615))) (node (node (lf 25840603750407) (lf 96218744414351) (lf 16443449557) (lf 3219847)) (node (lf 819738705199775878) (lf 30790016974870) (lf 121510733389981) (lf 15704342563)) (node (lf 18144022454287) (lf 1450145) (lf 1941613) (lf 15704342629)) (node (lf 3825606697) (lf 7315497035) (lf 3285391) (lf 3825606697))))) (node (node (node (node (lf 1204359) (lf 12416524455) (lf 14832738507) (lf 3211543)) (node (lf 95667109314694) (lf 96218677297294) (lf 1761367) (lf 95667712540696)) (node (lf 101715094462613) (lf 101717107859607) (lf 6241853521) (lf 16241680498)) (node (lf 17594266599438) (lf 811075) (lf 7584194637) (lf 16242221170))) (node (node (lf 13355786375) (lf 58827831861259) (lf 5369282574) (lf 3178801)) (node (lf 1812127763) (lf 63225878454323) (lf 118211594469526) (lf 95667980976156)) (node (lf 1269787) (lf 12416639145) (lf 1089999767986790562) (lf 12214362166)) (node (lf 1368227) (lf 6912794631) (lf 64329148424243) (lf 1368227))) (node (node (lf 2885804043) (lf 8633859947400709554314) (lf 63228026183699) (lf 3227973)) (node (lf 7748434236364146507923) (lf 8929061901273753084066) (lf 119311441666201) (lf 12214255646)) (node (lf 120407060603019) (lf 102816351084699) (lf 127558852821190) (lf 128655343566906)) (node (lf 1368103) (lf 14564270279) (lf 8121131093) (lf 1368103))) (node (node (lf 10537246859) (lf 15906218125) (lf 5973385299) (lf 3162467)) (node (lf 30238650327047) (lf 16443187381) (lf 6241869909) (lf 12482723875)) (node (lf 103914386186381) (lf 12685107357) (lf 59380809351242) (lf 133055269191766)) (node (lf 100617059360903) (lf 58829979607051) (lf 7852499005) (lf 100617059360903)))) (node (node (node (lf 1335443) (lf 15637815465) (lf 15906513101) (lf 3227941)) (node (lf 14027202703) (lf 1369121227842879528) (lf 48384350765078) (lf 117657945423896)) (node (lf 119309428007063) (lf 101167352037526) (lf 6174736464) (lf 102266258800686)) (node (lf 2214846493) (lf 1876169) (lf 130307900154029) (lf 15435956326))) (node (node (lf 11208417415) (lf 102816082665643) (lf 663625) (lf 3309875)) (node (lf 5570256915) (lf 92487031319405306755432466) (lf 5973401673) (lf 117658213859356)) (node (lf 50029859676187) (lf 12416524441) (lf 893029) (lf 15369420854)) (node (lf 434221) (lf 127007083520135) (lf 63779392602162) (lf 434221))) (node (node (lf 5033517067) (lf 4094009387) (lf 120410953392339) (lf 3162439)) (node (lf 99516339658901) (lf 1482805) (lf 51133398212635) (lf 14630469662)) (node (lf 837755303000948874) (lf 102816283967642) (lf 1908841) (lf 14362001475)) (node (lf 30239724199943) (lf 15638077641) (lf 134706416615636) (lf 30239724199943))) (node (node (lf 11611119757) (lf 26941189316623) (lf 7852466261) (lf 3309929)) (node (lf 100615582834835) (lf 9002857885867424759956) (lf 6241869909) (lf 14630469667)) (node (lf 121508719730829) (lf 12684992669) (lf 130307900137643) (lf 126458467762266)) (node (lf 6715398561535624495238) (lf 129206375243915) (lf 7785381948) (lf 6715398561535624495238)))) (node (node (node (lf 1543626759) (lf 8560118009301034123400) (lf 15906480269) (lf 3162407)) (node (lf 14027202721) (lf 11879702697) (lf 119311441748119) (lf 126454038577176)) (node (lf 119309428007061) (lf 66524279136297) (lf 1859683) (lf 11677769774)) (node (lf 10805813401) (lf 125358554317000) (lf 62129722695729) (lf 133056611369066))) (node (node (lf 1188989885655097350) (lf 129205167038635) (lf 14027423944) (lf 3309881)) (node (lf 12013707411) (lf 102816485367955) (lf 66526426882073) (lf 126454307012636)) (node (lf 32437673615371) (lf 33539064422427) (lf 1941733) (lf 133053121708086)) (node (lf 1482915) (lf 1646665) (lf 134156727894194) (lf 1482915))) (node (node (lf 13624254603) (lf 11879686315) (lf 133605361377491) (lf 3195211)) (node (lf 1237015) (lf 7852204085) (lf 50033282596890) (lf 15704342558)) (node (lf 981886983751221386) (lf 33539064438813) (lf 66527500755017) (lf 917571)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 66528306077753) (lf 88859811084653856798556166))) (node (node (lf 1171471) (lf 26391433494542) (lf 16443416787) (lf 3309941)) (node (lf 118209782161559) (lf 31339772698647) (lf 761933) (lf 1876131)) (node (lf 8117414157133615939724) (lf 1548449) (lf 129758144315562) (lf 14630715482)) (node (lf 1384489) (lf 1679437) (lf 3195139) (lf 1384489)))) (node (node (node (lf 4765048839) (lf 58827831877675) (lf 5033746447) (lf 3162411)) (node (lf 936845490254889100) (lf 1450153) (lf 972895731106496662) (lf 10201530392)) (node (lf 7969822190145161576596) (lf 11511025036863824265240) (lf 106994141370980030466244642) (lf 11677859886)) (node (lf 319523) (lf 4899528711) (lf 62129655382064) (lf 16241328242))) (node (node (lf 13490135177) (lf 129204361715851) (lf 63228026200147) (lf 3309885)) (node (lf 14161207443) (lf 133603213631667) (lf 8120901705) (lf 10469965852)) (node (lf 85232590957988797898440714) (lf 32989308600346) (lf 57181517660198) (lf 119859250413626)) (node (lf 1482925) (lf 5973352521) (lf 8121131123) (lf 1482925))) (node (node (lf 11476885643) (lf 12685025453) (lf 981902380739747986) (lf 3277139)) (node (lf 47830836387863) (lf 12148170901) (lf 120960977551514) (lf 11677319203)) (node (lf 121506840682651) (lf 4094009373) (lf 108807456308923179341512744) (lf 15369683030)) (node (lf 127005338443943) (lf 58829979623499) (lf 66528238829624) (lf 127005338443943))) (node (node (lf 2080497671) (lf 792729753094504590) (lf 14564368533) (lf 85772107743256)) (node (lf 963853893275631750) (lf 30790016876566) (lf 121510666338508) (lf 15704809578)) (node (lf 18144022421519) (lf 103366442483872) (lf 7584194667) (lf 15705350250)) (node (lf 7046832169) (lf 6241787981) (lf 3293443) (lf 7046832169))))) (node (node (node (node (lf 1335431) (lf 11342766217) (lf 15906480331) (lf 3244315)) (node (lf 9597722761) (lf 1450033) (lf 48934106587159) (lf 100065759117336)) (node (lf 119307280507029) (lf 100617327796375) (lf 6241853473) (lf 983075)) (node (lf 17044175241230) (lf 11953940565911115726914) (lf 7584194605) (lf 983141))) (node (node (lf 10134610055) (lf 90067113590792198824411146) (lf 4966629390) (lf 3211569)) (node (lf 3422740499) (lf 32439284424723) (lf 1777753) (lf 100066027552796)) (node (lf 17044376608787) (lf 12416639129) (lf 1876069) (lf 117659958689846)) (node (lf 1400995) (lf 98531217821732469624815622) (lf 63228563054643) (lf 1400995))) (node (node (lf 5033287691) (lf 8633913990596238000266) (lf 102157552558725185994768402) (lf 3260741)) (node (lf 1220629) (lf 8929043885775664726162) (lf 119311374647496) (lf 12482723870)) (node (lf 120409073885339) (lf 103366643826858) (lf 127558852821158) (lf 12483166266)) (node (lf 30239724216359) (lf 15638012103) (lf 8121131061) (lf 30239724216359))) (node (node (lf 11610988683) (lf 8707709976289488486540) (lf 6241820755) (lf 3309923)) (node (lf 47830836371463) (lf 12685058197) (lf 6241869901) (lf 12483584058)) (node (lf 103914654638221) (lf 103916399665309) (lf 59380809351210) (lf 14362280022)) (node (lf 127005875364007) (lf 99740291233316286277107722) (lf 7315628093) (lf 127005875364007)))) (node (node (node (lf 89070240874630) (lf 12416524425) (lf 14027432077) (lf 3260709)) (node (lf 11879424137) (lf 1369155862660481064) (lf 48384350666774) (lf 119856968712216)) (node (lf 119307817394325) (lf 100617260679318) (lf 6174736416) (lf 11677491246)) (node (lf 2214846489) (lf 1745101) (lf 130307833233612) (lf 133056342933606))) (node (node (lf 13355901063) (lf 96218878664843) (lf 925777) (lf 3178809)) (node (lf 5570453523) (lf 102816619602099) (lf 8120901719) (lf 119857237147676)) (node (lf 50031738724379) (lf 833265998702641304) (lf 958565) (lf 126456051843126)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 63228495937586) (lf 10773348927599370633250))) (node (node (lf 9597722763) (lf 4094042157) (lf 133605092925651) (lf 3211591)) (node (lf 117108525703317) (lf 3825639475) (lf 50583642456138) (lf 827422)) (node (lf 981870491076804746) (lf 1548349) (lf 66528037642343) (lf 14630469699)) (node (lf 56628540203047) (lf 14027399305) (lf 134706416615604) (lf 56628540203047))) (node (node (lf 13758603405) (lf 25841409253391) (lf 7852499029) (lf 3244397)) (node (lf 118207768879251) (lf 1499191) (lf 6241869901) (lf 14631067738)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 129207851638955) (lf 128657491050586)) (node (lf 8486285992611741450374) (lf 129207314768011) (lf 7248511036) (lf 8486285992611741450374)))) (node (node (node (lf 2617368583) (lf 1400875) (lf 5436432455) (lf 3211559)) (node (lf 792721504878035080) (lf 11879702697) (lf 119311441649815) (lf 128653061865496)) (node (lf 119309428007049) (lf 66524279136281) (lf 63229100089443) (lf 15369355310)) (node (lf 1319069) (lf 1630279) (lf 62129454063665) (lf 15704457322))) (node (node (lf 10268778631) (lf 129204227498123) (lf 1728595) (lf 3326265)) (node (lf 14161191059) (lf 133603213615283) (lf 8120901717) (lf 128653330300956)) (node (lf 50029859659787) (lf 32439015923739) (lf 2007269) (lf 12214796342)) (node (lf 1417385) (lf 5436416071) (lf 134156727763122) (lf 1417385))) (node (node (lf 10403045515) (lf 12684992683) (lf 120410953375891) (lf 3244363)) (node (lf 17044108140563) (lf 7852236853) (lf 121510733439131) (lf 917534)) (node (lf 1286173) (lf 4094124077) (lf 66527500754985) (lf 16241279043)) (node (lf 88859811120682653817520134) (lf 1663051) (lf 66527500640313) (lf 88859811120682653817520134))) (node (node (lf 25840603750411) (lf 25841342136334) (lf 14295916693) (lf 3252619)) (node (lf 118209782145171) (lf 30239992635415) (lf 761885) (lf 15435874339)) (node (lf 8117414155484147122316) (lf 1515697) (lf 1062978719843958954) (lf 15435874405)) (node (lf 3288670247) (lf 5436448843) (lf 3227907) (lf 3288670247)))) (node (node (node (lf 9597689991) (lf 32438747488267) (lf 5369315398) (lf 3244331)) (node (lf 936845490254889096) (lf 1466419) (lf 118761685926038) (lf 10469228572)) (node (lf 7969822186296669536392) (lf 11511308765289616048152) (lf 133606435250403) (lf 133052584837166)) (node (lf 352291) (lf 56630687899719) (lf 62129386946608) (lf 352291))) (node (node (lf 900812294652502150) (lf 129205167022219) (lf 63228026216531) (lf 3350935)) (node (lf 12013756563) (lf 133602945163411) (lf 8120901657) (lf 286750)) (node (lf 102814874558611) (lf 32438948806682) (lf 57181517430822) (lf 12483076154)) (node (lf 1876141) (lf 7047094345) (lf 66528306159669) (lf 1876141))) (node (node (lf 13624369291) (lf 15906250925) (lf 1089988771796639890) (lf 3293523)) (node (lf 47832447000599) (lf 16443154611) (lf 990912328639266970) (lf 11678277678)) (node (lf 86322065875085) (lf 11658617006051033448476) (lf 128108541542600) (lf 126458199326806)) (node (lf 100616656707719) (lf 7181393995) (lf 66527433523256) (lf 100616656707719))) (node (node (lf 3154370575) (lf 96768768688294) (lf 16443482325) (lf 10200793112)) (node (lf 963870385950048390) (lf 30239925518358) (lf 121510666338460) (lf 917539)) (node (lf 17044242358287) (lf 581699) (lf 62129722712109) (lf 917605)) (node (lf 7046897705) (lf 7315529805) (lf 3326211) (lf 7046897705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ea3cfc42f083d 0x14f23d0c37f070a 0xe523d1c19d0346 0x12fc34a47a58796) (w 0x1a623d4c54f0f4f 0x6023d5c79b097e 0x1e9c3c847ad8272 0x1ebe1e584c88f4f)) (q (w 0xe523d8c51f0a89 0x153c2ec47b3898a 0x1db409c87428f6b 0x1ee610485608f6f) (w 0xc2a3ddc4030f49 0xa123dec0ed057e 0x73c13847bf8476 0x1f0e15e830a8f83))) (q (q (w 0x1f163b884eb0d71 0x128a3e3c0d50615 0x4e40c147c981e6 0x1f3611082728f97) (w 0x15223e7c4af0a25 0xb0400747d183d2 0x11ec2d947d38352 0x17423eac44f093e)) (q (w 0xd4c2f547d785ca 0x156c2cd47d98b8e 0xf2c25147db8516 0x153c2ef47dd8786) (w 0x1f8602d85748fbf 0x36c0c247e38502 0xb0a3f3c18f0fcb 0x79c2a347e985b2)))) (q (q (q (w 0x1fb619581c28fd7 0xbfa3f7c6eb001d 0x51400747f1866e 0x1fce373873d0282) (w 0x50c377c6ef001d 0x1fce3f98147027e 0x192a373c6e7001d 0x1fd630983870c02)) (q (w 0x1eca3f6c32d0fd9 0x115424d47b38986 0x54c00481508fef 0x54e37a800e82a3) (w 0xa7c19d46f5872a 0x1b8e371800e8ff3 0xc3a117c22f0501 0x12bc39b47fb83ce))) (q (q (w 0x19ec30547fd8e4e 0x18aa3ffc1af0c62 0x17ee30782ad0bf6 0x18ae3ae86eb0385) (w 0x184a375c641070d 0x16d2300c1af0c02 0xd1a309c5310a6e 0x200e1a4880180ba)) (q (w 0x20160d281a9061d 0x3a403c23b0ae9 0x147c2dc4809817e 0x12040b580d29017) (w 0x10fc3b642e785ce 0x153c29f480d8f1e 0x204636f800e901f 0x1b52402c805001d))))) (q (q (q (q (w 0x205636c88138a2e 0x16ca40bc2dd01a5 0x7ba40cc5310a6e 0xa5414141ef834a) (w 0xd1a40ec1d91037 0xc2a40fc361055e 0x1492410c0ed0576 0x1c82411c05f0aea)) (q (w 0x15d2412c711095e 0x1642413c25704c6 0xcf2414c535081a 0x20b61ac882b8442) (w 0x20be0db81bd065d 0x20c60298059012d 0x20ce39481cf0ed9 0x20d616c82e10691))) (q (q (w 0x182441bc6790be1 0x88c41cc1af0002 0x12fc2ee483b8436 0x20fe2de86da907b) (w 0x17aa420c22104ed 0x11f40694843869e 0x17cc2f88000908b 0x17ce2de85ac8be3)) (q (w 0x1c82423c255048d 0x1272424c74b0442 0xc5c33f449d872e 0x21360e782769097) (w 0x148a41ec3171079 0x17a2291c1ab0a62 0x17c2bc484f89ee 0x15ec2f5485180ba)))) (q (q (q (w 0x16402d857890a7 0x196c33c860890ab 0x52426d4857835e 0x95c12e828090b3) (w 0x2176154833a90b7 0x25a42fc2210ad1 0x73c17c4861853a 0x196e33c865a90c7)) (q (w 0x19e432948658c82 0x219e143859c8ca7 0x1382434c57d0bdd 0x15f42ce486b88aa) (w 0xb401884a490db 0x21c623c839490df 0x21ce23d83d30729 0x7ba43ac4730729))) (q (q (w 0x21de187830b040a 0x1902341c683001d 0x20de1c38001106e 0x21e615082a71071) (w 0x5ba43dc2e90ba1 0x3a43ec06906da 0xaf418741b18362 0x220615e834c90ff)) (q (w 0x6ba441c3630695 0x14c429047f58fea 0x13fc1c785008a43 0x140622a849e89ff) (w 0x16ca442c7b30f91 0x114426d888788fe 0x17ee2fd81ae9113 0x602445c2990501)))))) (q (q (q (q (q (w 0x101426d488d824a 0xaf42dc488f89c2 0x224e2a185229123 0x1772158c2b10615) (w 0x13a426748958b7a 0x226621f84d0912f 0x226e1ec83e1106d 0x136c26c805f07e5)) (q (w 0x227e2178422913b 0xfa450c57d0ac9 0x83c451c0250792 0x229e09c84d2914b) (w 0x10e62208439106d 0x22a61ef812d09a5 0xd1a455c3df0ad5 0x602456c2df05d2))) (q (q (w 0x12fc2ef48af8256 0x7c01f48b18a9e 0x134a00fc0a1013a 0xc442ee48b389d2) (w 0x22de03f8182916b 0x166245cc2bd0b69 0x14422a8c5510866 0x10bc2cc48bb885e)) (q (w 0x16e416f85d0917b 0x13a42f448bf8b66 0x230e14f82fa9183 0x231617282d90b6d) (w 0x123a463c12d0301 0x37c24748c981d2 0x233607481809197 0x144a467c23f1101)))) (q (q (q (w 0x12fc28748d1885a 0x2356274850e91a7 0x1a1246bc4e30a1d 0xe8424748d9831e) (w 0x237627b850e91b7 0xc3246fc3b30941 0xe1a470c1df0652 0xdc08c464b8c96)) (q (w 0x1514018854691c7 0x16440db856111cb 0x14ea473c38f0a3e 0x23ae38e88e98a9e) (w 0x22f2476c4e91175 0x1f40c348ef8a9e 0x23ce11f87d291e3 0xcea47ac3b30935))) (q (q (w 0xc5c17d48f786b2 0xbc24f48f981be 0x23bc38e48fb8936 0x23f638c87210af6) (w 0x16cc2dd857b1181 0x23fe38988fd0a3e 0x222426c805f1011 0x16cc2dc847f11fe)) (q (w 0x1b7c47e851f11ce 0x23ec47a48098e2e 0x23d62dd85e891cf 0x7ba47fc4a70a19) (w 0xc241858901805a 0xc2c0dc89009207 0x15342cc49018612 0x241e28f88be920b))))) (q (q (q (q (w 0x202638b880911fa 0x1902484c3a10915 0x19061c386650cf2 0xe1a485c3250611) (w 0xf5c26746458c8a 0x243e217850c921b 0xebc0f6491189d2 0x70c2a285470566)) (q (w 0x23cc16149138ac2 0x151c1d781e111e7 0x24560dc851f0a8a 0x12641d7830d11e5) (w 0x1fb448a82090a96 0x23d42da89130372 0x209425f84590d0a 0x16342bc84e91222))) (q (q (w 0x1c5c36f8395080e 0x23f428f88090af6 0xec22c6c7210e3a 0x1fb62a285470062) (w 0x24143f648f38a9a 0x15ec2c6844f085e 0x1c7447e851f1012 0x15143dc854a8b1b)) (q (w 0x1c44412848a8f73 0x10dc2c6871308aa 0x147c3dc83971012 0x15da2c6c71711fa) (w 0x23fc47343ed87da 0x13a438e8577885e 0x236646c86c29013 0x1b7e36f800f01de)))) (q (q (q (w 0x15da47ac42f11fd 0x1c4c1f484d909c6 0x1c7438b83951012 0x23f632483868aef) (w 0x16ca47fc3e909b1 0x209448849058a2a 0x24562bb89138e3a 0x13642718825121d)) (q (w 0x15dc48a871307d2 0x15de38e8717072a 0x112c432c865070d 0x245e274850c922b) (w 0x138248cc47909b1 0xcfc386491b8296 0x85c092870d868a 0x247614f857509c2))) (q (q (w 0x247e1eb83a10f3d 0x1c62490c0e905f5 0x16142cc48eb91d6 0x15c403083f09247) (w 0x94c2f649258ae6 0x192433186710b16 0x248a324c42b070e 0x243c38e4923885e)) (q (w 0x20264048912924f 0x1ed2489c47b11cd 0x23be48788ef0bc2 0x2a42aa842b1229) (w 0x123c245853b083e 0x24741eb89158742 0x118c2d187150e1e 0x16dc28a88250e26))))))) (q (q (q (q (q (q (w 0x1c842bb858d0b66 0x247638888090e32 0x168c38a870f1229 0xf5c390857708c6) (w 0x1c32231c8090e32 0x16e42b9829f042e 0x49441284630a2a 0x247423f84d909b6)) (q (w 0x202438985770b1a 0x63c0c044638e22 0x129406a86c30e1b 0x1a1409288eb072e) (w 0x239c23c87b309b6 0x118c390838f0e2e 0x14542bb88090e26 0x15dc23189130b66))) (q (q (w 0x15de274851088c7 0x107a404c3650691 0xe5c3cf49158742 0xf5c38e87170f72) (w 0x1634231851f0ae2 0x24761cb842488c7 0x205a494c0d50946 0x6ac2904817816a)) (q (w 0xb260d482c88a43 0x7ca0f6c1a503d9 0x14dc2e641f3834a 0x14960d585248b9b) (w 0x902163c1a9058d 0x69c1214241834e 0x91e0d382468487 0x7c2122c1a70489)))) (q (q (q (w 0x6a416541f1834a 0x173e29b85ce8597 0xb0a162c1a90589 0x14dc3eb42c38352) (w 0x174629b85d08faf 0x15822afc5330abd 0x14d42c845618a66 0x163e29a858e8b23)) (q (w 0x21ca3f4c1a90fd1 0x69c42348738a6e 0x21ee23f887a908f 0x1572114c19f0451) (w 0xdfc1d3455d8a56 0xf9e1c083e6874f 0x1722115c19f0455 0x68415645c98a5e))) (q (q (w 0x74e0ce81d2855b 0x112a2c5c52d0b15 0xe0c223444b8706 0x11261c18448888f) (w 0x75a113c19f044d 0x6740ea41d7833a 0x146e0d1851a83ab 0x147228cc1a30a31)) (q (w 0x3c4470451d8346 0x208e0d5882291c3 0x226a41dc19f1075 0xe0c21c489b8702) (w 0x24ae25888ca8873 0x22fec5fd0001 0x17d400045ff8bfe 0x17de2fb80008beb))))) (q (q (q (q (w 0x6ba000c5f90001 0x182c0d745f98c12 0x182e30681ae8c13 0x6ba306c60f035d) (w 0x190c1c341af8c22 0xe1e32383868c1f 0x1932308c6790cc9 0x19e430a46438cf2)) (q (w 0x187633c861c8c2b 0x17d2323c67b0ca9 0x19ec30445f58cf6 0x183e33d860e8c13) (w 0x182a2fbc6770bed 0x19dc322460b8cee 0x633980008c8b 0xe1a306c6730c19))) (q (q (w 0x198c32f43878ce6 0x17f633185fc8c9b 0x186a32ac66311f9 0x18fc311461b8c7e) (w 0x18de31f86368c47 0x3a2ffc63f0bfd 0x6d400741a5834a 0x6ae0d5800e836b)) (q (w 0x3a0cdc19b001d 0x6a400741a7834e 0x6ce0d9800e8353 0x3a31fc6f3001d) (w 0x1be4007465f8d82 0x1996382800e8cc7 0x3a339c701001d 0x1c2400746778d46)))) (q (q (q (w 0x3e37e800e8cf3 0x70a003c0070385 0x340e1400b8016 0x70e1c2851a801b) (w 0x147228cc3850a31 0x14a40e1451b870a 0x146629485188387 0x149228dc5290a35)) (q (w 0x14dc43d451d8a62 0x19ee02e88228a4b 0x109a351c5e10b31 0x1b0626a849102fe) (w 0x1172379c1eb0585 0x1be606181a9075e 0x23da37ec3df1229 0x1c0d44701825e))) (q (q (w 0xef43fa47058016 0x15542ab87f48e13 0x208e02e82448aab 0x21de00280bd10ed) (w 0xd341a482570489 0x23de00480c110f7 0x2332316c5fd0c59 0x11cc44348fd825a)) (q (w 0x16d423a85b8910f 0x1c6c450871c88eb 0x39c07185fe922b 0xe6441b492d830a) (w 0x13c4454492f8746 0x241621b89049153 0x1982498c0c308b9 0x10dc2db49338bfe)))))) (q (q (q (q (q (w 0x49421b84da926b 0xebc2524937891a 0x24ee222889a9273 0x133a49ec57b0bd1) (w 0x16942f6493f87be 0x250612d85908b4b 0x93c3fa49438af2 0x17ac3ec85590ab6)) (q (w 0x6924a2c5990b3a 0xa7c3e349478052 0x252e18b85dc9293 0x19c62c586550ce1) (w 0x127c47d80b91021 0x2e402f8810929b 0x127c47d84d909b6 0x25462be85ea929f))) (q (q (w 0x254e2c385850fe9 0x16624aac2870b3d 0x10dc24f49578afa 0x4b427884d092b3) (w 0x21de061887692b7 0x12924aec3970949 0x193c1d3495f8056 0x1126432844892c3)) (q (w 0x151a432c019074d 0x25962a68963838a 0x108c288817b0d85 0x15c24b3c3df09a6) (w 0x118c28f8437121a 0x107c3278864921b 0x12f4282860f0846 0x25ae2de85e892d3)))) (q (q (q (w 0x16362bd858d0e3e 0x156c2cf81fb0bb5 0x176c2a7851892db 0x6bc16882d30b56) (w 0x161432a866712da 0x12dc2f485ed0b0e 0x10bc2de890f097a 0x2ac18982fa92df)) (q (w 0x74c44d81af014a 0x14f42c383a503ee 0x146c2cc859f11d6 0x1c6430b86670a9e) (w 0x2434268860f0caa 0x225c25e84b707b2 0x10dc2c6842f121e 0x1c744b7871f08c6))) (q (q (w 0x1c5438786dd09d2 0x17a22c6c7210e36 0x16f44b7890d8afa 0x1b74387871509d2) (w 0x2f423049718e42 0x162a4b9c4a30936 0x25c438e458b8cde 0x25c628a85aa8cdf)) (q (w 0x15124bac43709a1 0x153c38c851f0752 0x259c38d85990a9a 0xc4c2ed4977885e) (w 0x7dc0e981af0b8e 0x153c1d2853d0b3e 0x1b7438a871911d6 0x147c49248eb8e3a))))) (q (q (q (q (w 0x185c333851b11d6 0x161c2c2860f0caa 0x16341c489770af6 0x1c3c38a89670e36) (w 0x209425b84bd0996 0x10bc390866f0e3e 0x219420f458d8e3a 0xebc3e4466f8846)) (q (w 0x1c742c6890e8f93 0x219628f85708b1b 0x107a2c6c4e90b19 0x17fa475c3fd07f2) (w 0x109420f8047002a 0x123c054844a92cf 0xed41c349778916 0x25dc21b865d08c6))) (q (q (w 0x1c7c38787150916 0x167412785ea88c7 0xb3c0d7858712f3 0x195433385190b56) (w 0x22544b685d90ab2 0x17842ec497b8b7a 0x1ec24bfc59912fb 0x25ec38f8463072e)) (q (w 0x1b7438787150ac6 0x93c1af44638e32 0x22542f5894505a6 0x1f6411349458b7a) (w 0xf8c12581af1303 0x25140e189150ace 0x118c38d857d0b3a 0x1c7436e870f0e2a)))) (q (q (q (w 0x187c31c854f0cce 0x156c2ac86450caa 0x13d4279897f0a9a 0x10bc387871509ee) (w 0x1c8438888250e3a 0x2bc22343e38b1a 0x1462231c5ab0b52 0x1ecc4a6461f8cce)) (q (w 0x136426d83ef07d2 0x51440849158e2e 0x25fe26c84dd08ae 0x12924c1c36b0015) (w 0x11c1f3498581e6 0x2624c3c425083e 0x1a140c987b30812 0x17fc25280d7004a))) (q (q (w 0x60403a807901aa 0x10b4284864b0306 0x1c3c38a87170852 0x1a9427984f50dba) (w 0x1a124c4c01109ee 0x107c0c78397130a 0x20444a689890a26 0x49402f81410d86)) (q (w 0x115426c84db07ae 0x253627b86a509c6 0x16724c2c42f0e39 0x19142be8639128a) (w 0x1c743da855912f6 0x1c7c2de85d9130a 0x13dc27a84f3129a 0x1c8436e870f0e2a)))))))) (q (q (q (q (q (q (q (w 0x25161f1858d0e26 0x1b7e36f80f311b1 0x25fa46cc0f91271 0x1c644b483d70f92) (w 0x12dc242870f0e2a 0x138c25384bf0d0a 0x221422b88108e33 0xfbc1f48717122a)) (q (w 0x1c5c079897e8e2f 0x1c6c4c383970946 0x195c28287190a2e 0x12dc38787150c8a) (w 0x129c25f8685097a 0x1a9427a871309c6 0x1bac32d846309ee 0x1c3c38a84f50b7a))) (q (q (w 0x118e25b84bd090a 0x100620083f90ac9 0x25142c6846307c5 0x11544a744638e42) (w 0x1c5c231871e8e2f 0x138c1f18945094e 0x249c1f1c58d0e26 0x1c542b1896e88c7)) (q (w 0xf8c39086dd0e1e 0x243236ec71f0e3a 0x1b7438d870f8b7a 0x1c741f187210e3e) (w 0x1c560a2886a8dbb 0x1e7c0c683d70d4a 0x126c36f83970d86 0x144436e8455093e)))) (q (q (q (w 0x129c1f1871d085e 0x118c2c68713104a 0x118e2dd85b487c7 0x16362a583c70a8d) (w 0x240236ec38b0ba1 0x174236fc5d10fae 0x1014492471785d2 0x128a38cc51f10ca)) (q (w 0xb6c163471b875e 0x1c861a6834b0e3b 0xd2a408c18d0a21 0x240611f88258286) (w 0x136c2db81250ff1 0xfc4004845c922b 0x23de06188f6924f 0x25161b182350695))) (q (q (w 0x16b24a6c0d512b1 0xf5c26e494f886e 0x25be1f984dc92d3 0x118a4bdc2bd0611) (w 0x13e41ca44638a2a 0x10444a0497f89f6 0x1baa4a0c5710af2 0x14424c2c9870ca6)) (q (w 0xc40f6498989ee 0xb224c5c5470a8a 0x2636187830d05b2 0x1c6a4c7c3e90729) (w 0x12a4286499181f2 0x63c466499389e6 0x15141e287ec932b 0x266627a8510932f))))) (q (q (q (q (w 0x1e9623c840b0f49 0xb1a4cdc14109b5 0x26761a3834b017e 0x255a4cfc03b0241) (w 0x10f449d49a1885e 0x268e21f89089277 0x269615e8235068d 0x6024d3c45b0b71)) (q (w 0x19040e149a981b6 0x26b620583949357 0xd224d7c4e30bdd 0xa7c17c49b1857a) (w 0x1906320851a9367 0x16d24dac06d012d 0x240a498c5b31262 0x18442fc49b7857a))) (q (q (w 0x9024ddc51b1373 0x1b40b749bd84b6 0x170c15185aa937f 0x27062de85ec8b87) (w 0x155e2ab81cb0a79 0x17224e1c0e90309 0x14324e2c6550cea 0x11b44e249c78852)) (q (w 0x3dc24f42d785ae 0xb5c2f4446d88b2 0xe3c26342d78bde 0xf4426349c58712) (w 0x272e16d82c29393 0x21d24e6c2c10699 0x116c4cd4875880a 0x273e23884609337)))) (q (q (q (w 0x27462a283d10f71 0x167a4e9c43f0919 0x1f4c1a449d58a9e 0x27661b5816e93af) (w 0x159a4edc6270519 0x17144a949dd842e 0x147c3dc49df8b8e 0x17440de859093c3)) (q (w 0xb405e81a493c7 0x279e11c834a93cb 0x6ba4f4c5b70e69 0x8ec1a649eb85a6) (w 0x27be02e81a693db 0xa0a4f8c51f0af1 0x156c4a949f38532 0x16f44f449f58ab2))) (q (q (w 0x4d42ff49e98b76 0xb542f649f78262 0x4cc09b85fc93f3 0xd2c16d834c93f7) (w 0x3400586e293fb 0x16ca4ffc0070e5a 0xa0a500c47b08e2 0x8f40314a038106)) (q (w 0x281e28f8a00940b 0x211e14188470509 0xfc2504c1dd0a8d 0x282e2bc8573080e) (w 0x1b124ffc72d13fd 0xb041a44a0d831e 0xdb41b589fe941f 0x5d405981789423)))))) (q (q (q (q (q (w 0x84c1ea801e8167 0x147c4a14a138142 0xf441ca494390ca 0x265e28f8a07132e) (w 0x269e37187d3134d 0x228250ac5d30bd1 0x77413f4905920a 0xd2c05f8346942f)) (q (w 0xcac19689fe9433 0x287609681829437 0x16aa50fc3590d3d 0x27942514a218552) (w 0x11e426d4a238936 0x273c2514a25872a 0x28a605d81a8944f 0x138426e84731359))) (q (q (w 0x28ae0db8246935b 0x16e42d982df0585 0x28be2c185ea945b 0x127c518c3c50765) (w 0x11542dc4a33894a 0x16cc16f85b8946b 0xb0c2dc4a3788aa 0x289251cc455146e)) (q (w 0x79c1864a25911e 0x69c0d282849477 0x152c10481ec947b 0xddc04b4a3f8a8a) (w 0x290e20885909483 0x26f62bc89bd0ae1 0x6e410282c90615 0xbe2522c98d03de)))) (q (q (q (w 0x14a441c4a478552 0xf1c2514385870a 0x73c28c4a4987a2 0x127c0158a309497) (w 0x98c2c84a31894a 0xa4015854a949b 0x29462de85da949f 0x129424f83a91449)) (q (w 0x294e1d484a2944b 0x152a52ac4c9093d 0x11cc26e4a57805e 0x117a52cc91b08be) (w 0x2f42db4a5b88e6 0x297e0e2827094bb 0x298615083530671 0xb22531c2670015))) (q (q (w 0x145c2d54a6585b6 0x15cc203857894cf 0x29ae217859e94d3 0x1dc2536c3a10849) (w 0x1fc0c24a6f91aa 0x29ce217851294e3 0x3a42464a7594de 0x29e603780a094ef)) (q (w 0x109253dc4e3121d 0x29fe2178a7d80fe 0xf8a540c07f0d95 0x4ac35c4a8390c6) (w 0x109a542c7470dae 0x29341a54a878742 0x1992526ca690ae6 0x2a263c2800b000e))))) (q (q (q (q (w 0x2a2e14a8291000d 0x2a3614a82910e09 0x1d0400580070dcd 0x69c0d2827e951f) (w 0x2a548c00b000e 0x1b440034a938da2 0x2a54549865e952b 0x9fc02b89469527)) (q (w 0x3454749478502 0x2a5650c8946951f 0xd2a548c00d1521 0x2a5e1168a95952a) (w 0x118254cc6d11522 0x2a4a54dc4d708e6 0x1f5a549c6d1001a 0x138254ec5b508ea))) (q (q (w 0x16341d84a9f8186 0x2a8e28f85469543 0x9fa552c2e1068d 0x1172553c20b040a) (w 0xb645524aa988e6 0x1af425f867c954b 0x1dd425f868e9557 0x2abe33481c2955b)) (q (w 0xf7c20f4ab18c02 0x2ad61ef84229567 0xfca55bc4591465 0x295255cc4e1111e) (w 0x29561c4838f08c2 0x2aee27484f70d5d 0x1cba55ec5bd0f29 0x103c0394abf8a2e)))) (q (q (q (w 0x21aa560c097013e 0xf6421c4ac380b6 0xec08c4ac587c2 0x8e40408280958f) (w 0x2b2e14c837c9593 0x15e2505c23b1415 0x16ec49a4acd8476 0x2b3e2be86d4926b)) (q (w 0x2b4624f88fb01f5 0x9f2569c1db1405 0x2b5614b81db0106 0x2b5e20683cd0869) (w 0x28a4013802d0505 0x2a6256cc30d0612 0x98c12f81b7037a 0xb4c1fe870895b7))) (q (q (w 0x17a42cc824f03f6 0x1372384c59b0bd6 0x15c256ec3ef028a 0xd2256fc57300c2) (w 0x1641234ae180ba 0x6dc55382478506 0x166a571c20b040a 0xf408d4ae58a9e)) (q (w 0x19fa574c19915cf 0xf7c3664aeb9256 0x2bbe1ef84d295db 0x1582578c14709b5) (w 0x8842b34af387a2 0x2bde27486cc95eb 0x2be61e883c50f61 0x147c50386d1117d))))))) (q (q (q (q (q (q (w 0x1a7c1a7817695f7 0x47c42585da95fb 0x147c2d985bb15f6 0x153410882130db6) (w 0x2a4c12081dd0a8e 0x22fa57dc0610a3e 0xec451283f1071e 0x6dc118898b078e)) (q (w 0x2d405d86c515f6 0x30c15c82bf017e 0x18428f86d1000a 0x2bee108830c878f) (w 0xfc41c786f9117d 0x147c03086d10df3 0xce40bb8a1e95ff 0x96412b833f024a))) (q (q (w 0x120c1618afb1526 0x221c22885b30b96 0x1fb457f83e9072a 0xebc1d68031005e) (w 0x1b4436383c70cbe 0xa7c03082170a3e 0x120c08f8aea878f 0xe544cb84510b66)) (q (w 0xe5c28f86d107d2 0x1fb410886f90d96 0xeb4012802f1526 0x1f4c11a86c5075e) (w 0x1b441e382b7057a 0x11721e3c0610a3e 0x197a37cc3b1000a 0x1be24cbc3af08b2)))) (q (q (q (w 0x197a50fc39507d2 0xe241d6892508b6 0x16e423a8997143e 0x1b442b68061078e) (w 0xfbc32f43c78a3e 0x22fc4938a1f88b6 0x1b441c583a9075a 0x249e28f83c714d2)) (q (w 0x2fc05d8a250761 0x6dc2b04aeb800a 0x197c1d785910fda 0x15cc1f7845115d6) (w 0x29a4493839508ea 0x2bae28f86d1078e 0x17a42f584f115f9 0x113c2d985bb0906))) (q (q (w 0xc02a805f0762 0x221c57586cd07e2 0x29a42bd8927072a 0x147c36883c70ae6) (w 0xfc61c78942878f 0x262c1598a9d0615 0x26a241c1b90ac2 0x151c10689278426)) (q (w 0x2a4c2da82c303c2 0x22fc24c84830ba2 0xec41f88395081a 0x215411e823f00a6) (w 0x96c36880030012 0x147c1e3857910ca 0x265c1f888be8907 0x265e1e3851f0da2))))) (q (q (q (q (w 0xfc428f86f9117d 0xf1c3688483132e 0x120e1c7859087e3 0x10342b0820d0135) (w 0x942418395082a 0x1b443f683b1149e 0xf1c2bc886504b6 0x1744cb44838a3e)) (q (w 0x15e41f8848310d6 0x26a1f8c51f078e 0x14c3618271050e 0x15e410b8855047a) (w 0x7141e483c3078e 0xf1e28f83f10b1a 0x1b12241c45b117d 0x19fc25a894b0616))) (q (q (w 0x30c4f280b7023e 0x24c42dd88bf0fae 0x1b2c1e3865f0906 0xea41d683c90b1a) (w 0x1b6c1f8838b078a 0x250a1e3c51f0da2 0x1841f8c5610712 0x1ec428f854b0412)) (q (w 0x7a41204483878e 0x16d406182b70cbe 0x15b41f846c38b66 0x1ec428f854b0412) (w 0xc5c2ed43f1878e 0x15b636d81eb0d8a 0x27442b6811f0cfd 0x1ec42a68a3f0046)))) (q (q (q (w 0x279418582eb0b76 0xb9436885cb117e 0x120c0de86c305be 0x47e28f83c70a96) (w 0x1b322b6c4af0bb1 0x47c0f48a1f112e 0x1b0c2e588bf086e 0x147c2a586d1037a)) (q (w 0x21941eb8483078e 0x1bcc32f411f87e2 0x1742361c0c307e3 0x1b0c379c5b508ea) (w 0x47c54982350906 0x1ec428f854b0412 0xafc51f46c3878e 0xfc62a583f1000a))) (q (q (w 0x8d41f886c30b71 0x120c08f8a930462 0x1ec428f854b0412 0x2b6c161411f878e) (w 0x26a241c1bd03ce 0x147c1e383f110aa 0x28fc527809a87e3 0x16d424183f1057a)) (q (w 0xe2c1e683d50ba2 0x1ec42a582090ac2 0x99412f81bd078e 0x47c2b98a690b22) (w 0xe2c4f043f18a3e 0xf1c36880c3117e 0x278a1e3c3f10a3e 0x29a41e385b508ea)))))) (q (q (q (q (q (w 0x47e28f811f0ae6 0x15821e3c5170a81 0x12c434e43f1879a 0x12fc3464483895e) (w 0x1be606182c88d87 0x1ec624186c30ecd 0x1a5a498c4bf0db5 0x16413f49438962)) (q (w 0xc2405d82c8932f 0x24c433f4a1f861a 0xdb41b58a9295b7 0x1f8e11e87e295d7) (w 0x1b624cbc9970505 0x8241414afb823e 0x62c4d44209841a 0x14840ee8a908317))) (q (q (w 0x8e45144afd8a62 0x2aea57fc3490696 0x9ca580c4e309b6 0x13a432983e7009a) (w 0xe044c9850d0dd6 0x167c2ce852b0b0a 0x10bc21184250732 0x2c0e217886d1327)) (q (w 0x1ca582c42f0e65 0xa744ff407380aa 0x3340914b078536 0xa7c2dd82ec9613) (w 0x56c19d85ed018e 0x1dc2ff40c786b2 0x334264415b8c96 0x30454d4b0b88fa)))) (q (q (q (w 0x286e1938a1a9537 0x1c12361c4af0d85 0x14c433d4705801a 0xe160d183848cf7) (w 0x112245fc819117d 0x14b44a944498706 0x27d629589f492a7 0x15524efc52d13bd)) (q (w 0x1d0454745558a56 0x257e013895e951f 0x2c3600180050299 0x14f2587c4e309b5) (w 0x740e94b118a2e 0xc941908a90803b 0x1d40e2828283a7 0x2c56334851a9627))) (q (q (w 0x2c5e164800503dd 0xc3258cc3b30945 0x15f42b34b1b804e 0x2c7e02e8946963b) (w 0x2c862a3858d0ac1 0x18c630486310639 0x15cc2b880610481 0x15cc53485909647)) (q (w 0x1e3c2a7879c964b 0x2ca60068a3c964f 0xa4414a8a8b0016 0x2c00686789517) (w 0x2cb63c48b2b800e 0x1382550caa10a95 0x1352597c51d0b62 0x16f43b24b3187be))))) (q (q (q (q (w 0x2cd611d8a949667 0x2cde1b183611521 0xd2259cc0b90691 0x6f440f88239046) (w 0xc6c3fa4b3b86c2 0x2cfe07a830a967b 0x14825a0c2bd1539 0x25ec5a1c6f303c2)) (q (w 0x1e9426d4b45857a 0x2d2601780fc968f 0x2d2e4db820312f5 0x1e125a6c53103a5) (w 0x2a225a7c7890b7a 0x2c00686790b7a 0x6aa5a8cb4f000e 0x14c4003800b001a))) (q (q (w 0x2d56157870496a7 0x1e625abc00d0349 0x18e41af4b598b7a 0x16f439b46398c16) (w 0x2d7641f86d896b7 0xd225afc54f0bb5 0x16ca54fc149153e 0x115447d4b6188aa)) (q (w 0x4a409385fe96c7 0x4a60a384dc824f 0xa125b2c3ef1235 0xa745aa4b678106) (w 0x2dae1be8b698536 0xc225b6c2bd068d 0x2dbe5aa890303d6 0xaf44bd802d0615)))) (q (q (q (w 0x77c5aa830a96e3 0x7945014b73805a 0x12941e2887096eb 0xf142644b77893e) (w 0x127c252847916f3 0x2df62e387f496f7 0x2c6a5bfc2930501 0x2041424b1b8052)) (q (w 0x2c9412f85729703 0x2e161eb84e09707 0x2c3a5c3c0f70615 0x7845aa4b0f886e) (w 0x2a825c4c30b061a 0x24d42f64b8b83c2 0x153c29e493589a2 0x270436d4815902a))) (q (q (w 0x2e3e14a8a16971b 0x17b25c8c149128d 0x243c25e88bd13be 0x1b4c36d854f1727) (w 0x7d41a786bf0d92 0x13dc1b183611526 0x2e5636b83650d3e 0x1b645cbc11f0da9)) (q (w 0x47c43486d49733 0x2e3436c4b9b89ee 0x13dc36b8b951736 0x2e561b2869f069e) (w 0x17625cdc23b171d 0x2e764a989f50966 0x2e7e18b80df05f9 0x2d4a5d0c2a905f5))))))))) (q (q (q (q (q (q (q (q (w 0x21aa5d1caa5154e 0x1a0a5d2c05d00c2 0x1c349800b001a 0x1c0074ba78d26) (w 0x2ea63be800d0016 0x69a5d5c22d1431 0x1bca5d6c00d000e 0x2ec61928baf96a6)) (q (w 0x1db25d9c12b0d5d 0x4e45d94bb58a2e 0x2ede1ef88a69767 0x2ee607480db0d19) (w 0x2eee39182210e61 0x2ef609781390d3d 0x2ee434380dd0e4d 0x3400386629773))) (q (q (w 0x2a225dfc7790016 0xf5c2b44bc1801a 0x223c5bb84da9787 0x1fc2134bc588aa) (w 0x2f2607482fc978f 0x127a5e5c31106f9 0x85c1384bcd9452 0x2dce5b9830c979f)) (q (w 0x16ec30085870bd5 0x145428d85b50cd2 0xcec024822897a3 0x29741854bd38672) (w 0x28a452e4bd5857e 0x105620a859094bb 0x14bc0fc82d5035d 0x3bc07981a697af)))) (q (q (q (w 0x2f6e59c81a497b3 0x17325eec07f04e9 0x1bc27e4bdf88f6 0x298a5f0c17302de) (w 0x2bd2531c059009e 0xc0413f4be38afa 0x8cc5b64be5868e 0xaf42db4be786c6)) (q (w 0x2fae05d849e97d3 0x97c04e4bed8186 0x7145904bef84ca 0x2fce214809c97e3) (w 0x1d8a5fac4e302e9 0x171c4dd4bf7885e 0x17bc12889bb8b7a 0x13cc32a4bf98bda))) (q (q (w 0x16262c485ee97f7 0x8d43f788e116dd 0x20843ae857315be 0x153c5fb859e96df) (w 0x1d8c5ffc76717fb 0x12f42de86409803 0x19062ef85db096e 0xb3c1b283390e75)) (q (w 0x12f40ca895306fa 0x15cc3da82170f62 0x2fdc2cc857b0bc2 0x2fe427b84f30d5a) (w 0xa1c3b085150dd2 0x248c32081fb0622 0x1d6c3b387630a9e 0x19525fbcc010e9a))))) (q (q (q (q (w 0x26ec3da84b7097a 0x2fdc169824f035e 0x3004491864103f6 0x153c374875b0e9a) (w 0x2a524ddc7670ec6 0x15cc5928b8304c6 0x22e45994bf78476 0xbe43934c018b76)) (q (w 0x6bc19381f71807 0xd3c127829f06fa 0x66432a88690b6a 0x12dc28285bb0b8e) (w 0x1d342ef85db0f62 0x10cc3b386e90eb6 0x301614389570862 0x26ea5e1c2171785))) (q (q (w 0x1d8c3b3854f1342 0x301e022822a9377 0x1d8c604c42f10d9 0x13d4279864a9817) (w 0x92410b8b24981b 0x30465e98339181f 0x9d2609c3ef0af1 0xc22603c271180e)) (q (w 0x8fc4564c15953a 0x1f0c4bd86f313ca 0x2d0445c82bd1122 0x22b625e88d09123) (w 0x2b7a468c4f517f5 0xac55049e58af6 0x2c925fdc54b0506 0xce41618217037a)))) (q (q (q (w 0x16d42d9829f0186 0x7ac078830c982f 0x1fbc15f8c149833 0x152c4cb82830056) (w 0x26ec3af851503ce 0x306e33381c2982b 0xff423785bd1355 0x21a42f5859b077e)) (q (w 0x2ac2237c57d10da 0x28aa4d5c5bd0b8e 0x28ae590827f132e 0x9c4139801703ad) (w 0x4fc15a834883af 0x30764688c1a9563 0x2cca4b2c96504e1 0x2c842ed8295182a))) (q (q (w 0x14543f581e70a9a 0x30563b389bb0ebe 0x307e32084310b41 0x30862a382091641) (w 0x307e60f85850c81 0x180250aca150a19 0xa843b28bd106ae 0x71417c8a47053e)) (q (w 0x19a42a6855b0a8e 0x14543748519183e 0x26ec3b187670ebe 0x3024611c74d0eb6) (w 0x30963b18c150e4e 0x8642b989ab1279 0x234430d81d7042e 0x199c33485590ab6)))))) (q (q (q (q (q (w 0x1d8428c8c1f1846 0x26ec3b385150dd2 0x1c443b1874d0eb6 0x25942cd493d984a) (w 0x1c4449e857d0442 0x26ec3af8515184a 0x10cc2d0493d8ec6 0x17bc2f588d10baa)) (q (w 0x18022d0c3570b0e 0x28a24b2c3150626 0x3084184802f10aa 0x308e0f38a3b0a96) (w 0x153451489e50b35 0x151c1868309005e 0x1f6c30049e58a96 0x85c2b9857b0fb2))) (q (q (w 0x1c444f281c504e2 0x16844b287271846 0x1d8428c86670cd2 0x1454374875b0e9a) (w 0x1d9c3b189bb0ebe 0x17a22d0c93d0622 0x17540d78c2591a2 0x166c21983570ab6)) (q (w 0x15f4436846f0fb2 0x1d6c3a6893d0b42 0x1d9c3b189bb0dd2 0x17a42c2865488df) (w 0x1d9c60085dd096e 0x16863a6875b11a2 0x262c0db8bcf1649 0x15642a381c50b42)))) (q (q (q (w 0x199c3888c1f0a9a 0x1d343b0851917ee 0x26ec3af85150eb6 0x11bc39d87670ec6) (w 0x166c2c389648b43 0x151c4f2854d0e4e 0x1d7c28a86e90eb6 0xc443b387631376)) (q (w 0x9c46078c06927b 0x1c44311893d038a 0x14642d08bf70cd2 0x11bc39d8c0b0ec2) (w 0x9d2237c9bb0a2a 0x8444f245a19502 0x190249ec5471642 0x234450a46419246))) (q (q (w 0x19042ac85950b2e 0x1d6c3a685190cce 0x11bc3b387631376 0x15642dd8c248c83) (w 0xa7c60286670b6a 0x291c17c87650386 0x1d3439d8a2b038a 0x26ec3af85150eb6)) (q (w 0x158c23782870ece 0x1c9c32087630afa 0x2ccc2ed49e5982a 0x28ae3b38763180a) (w 0x1ab455d88110d95 0x1fbc3158ab10292 0x2a541a48803045a 0x7a417c8b37053e))))) (q (q (q (q (w 0x305439389e503ba 0x1d8c2cb82870eba 0x28ac2a68547038a 0x1d7c28a846f0c82) (w 0xc9c60148119376 0x6640d7837d05a2 0x17ac3d888d1069e 0xa244d585dd0bd2)) (q (w 0x151c0e288110e22 0x28ac2a685590ab6 0x1d6c3a686410afa 0x26ec3af85150dd2) (w 0x11bc14387670ec6 0xaa45e88b328c83 0x161c60885eb053e 0x1c9c1898965049e))) (q (q (w 0x9a45fb8c230e76 0x1d7c28a86e90eb6 0x7ec18887670ec6 0x188c3b0846f0c82) (w 0x20464dd85190cd2 0x165446884bd0bb1 0x2dba4f2c7d917f2 0x1a344f2873b10a6)) (q (w 0x180439382d30632 0x1c4414489651356 0x146433386691022 0x1ba43ad874d0ec2) (w 0x1d9c3b189bb0a2a 0x11bc32081fb0622 0x20464d087628d1b 0x17ac468824f13d5)))) (q (q (q (w 0x7ec2ac85d50bd2 0x1a342be881110a7 0x1d8c374875b0e9a 0x11be23786410ece) (w 0x28a2320c3d7113d 0x265c51d83090056 0x2c8410682110412 0x1a363f581e70a96)) (q (w 0x1cec2dd8c171665 0x26ae032816e8fd7 0x28822f1c5e30b35 0x1ab24f2c7651666) (w 0x116c42c49eb828e 0x1fae3f585da9443 0x153c474801d0a79 0xa0c04187ee803b))) (q (q (w 0x8f41404a2b932e 0x1ab25b7c8551477 0x13a427b87591336 0x1945024bd189c6) (w 0x1fbc0a283ef0102 0x13dc5e887590d5a 0x7a43f74a0589d2 0x265c56c47ef9456)) (q (w 0x8be040822e9457 0xdf256cc1e71455 0x11bc4f24bd1869e 0x174c2f64bf98ece) (w 0xcc43b3890f0fd6 0x1c9c5fc81e9140a 0x18aa3f5cbfb0d1a 0xb6405f80b5137e))))))) (q (q (q (q (q (q (w 0x1ab40cb837d153a 0x2e4a4dfc34f06b2 0x1fac18a890f0bae 0x2dbc50287ef137e) (w 0x7a43b386e90e9a 0x1a343938bf903ba 0x30243b047eb97f6 0x27724dfc7eb0fdf)) (q (w 0x1d8454a89dd8afa 0x26fc39d8bf7166e 0x11bc3ae8bfb03ba 0x26fe14c8bff0ebe) (w 0x254c56c84b71169 0x1d344f28727054a 0x1d9c59985ab0dd2 0x2a5245ac46f0eca))) (q (q (w 0x281611d8b9b166e 0x16744b685591169 0x1d9c599842f0b3e 0x281439d89bf0a3e) (w 0x1fbe14c87ef0eba 0x1d9c3f78bfd0ebd 0x28143f5873a8fdf 0x1fae3ae87ef050e)) (q (w 0xc2413f823103a5 0x16ac393829f03ce 0x147c3b28b3313ca 0x1d74502873b0fd6) (w 0x1fbc143876708de 0x17fc32883a683a7 0xbf405384250036 0x79c03a872705f2)))) (q (q (q (w 0x85c13f8281038a 0x165c4298559009a 0x15f440888a10ace 0x1d6c3a681d30ec2) (w 0xa1c3b3846f0dd2 0x720e9c5390fde 0x254c32583130c36 0x277c3da85db096e)) (q (w 0x14f40fb88bd0736 0x1d6c3a6892311d2 0x1fbc134846f0dd2 0x1d9c0e9875f0a9e) (w 0xc4c25b8952803b 0x10cc4ef85db0bb2 0x15340fa859f0b36 0x24f42a38b210e4e))) (q (q (w 0x74e3b386e90e9a 0x26c04e81991145 0x166c214854d0a8a 0x15ec0db82650b3a) (w 0x85c03a8573164a 0x74c0e2827104ea 0x17720e9c01d0e22 0xc4419383a78d86)) (q (w 0x12dc286461b8612 0x16744b6855912a6 0x13cc4fa46518b3e 0x10bc2cf859d0ca2) (w 0x16ac374874d0546 0x11bc3b38b330eca 0x186c0e285a08ca3 0x16ac14f86510e4e))))) (q (q (q (q (w 0x147c3b28b330b43 0x1c443b3846f03a6 0x2a0444f41d3803a 0x16641c488f28ca3) (w 0x15c412d857b0b22 0x10bc32883d70af2 0x1b0e00e87110ca3 0xb3c25b84bd12a5)) (q (w 0x1d762ca85db0bb2 0x13cc1688857088d 0x1d742f485eb09d2 0x2ccc2d485ab015e) (w 0xa24361851f0eca 0x1d6c3a681d30516 0x1c443b3846f0dd2 0x19042b841d3803a))) (q (q (w 0x22f42cf857b04da 0x1c44237853d085e 0x9b63b3854f003a 0x1d7a320c9650c95) (w 0x153c535426d84da 0x1cec16983388d87 0x1d7425b82bd12a6 0x277c3da85db0c36)) (q (w 0x1b0c13588bd0736 0x7140e781c90e4e 0x1ba43a688e90a7a 0x153c00e871108de) (w 0x1d7c13685230ece 0x1ab20e9c1d304db 0xd3c1b2886909ee 0x13dc4f587588737)))) (q (q (q (w 0x10bc4ab8a1509d2 0x1cec10b839b0696 0x11bc2be8be30ace 0xe6e00e87110ece) (w 0x1c441cd86510ec1 0x16843b2461b803a 0x15644ef861b0a3e 0x10bc2cf859d0ab6)) (q (w 0x1d9c23786e90e9a 0xe6c3b081d3050e 0x1d84136801d0e22 0x15843f6401d8736) (w 0x9b63ec81ae83a7 0xe6e58d81e50505 0x1d8a2d0c4b70a1d 0xdec54a401d803a))) (q (q (w 0xa445a9461b86ea 0x1ba609c833c8ca3 0x162a388c1350be1 0x155429e458b8c16) (w 0x16e423a845c8e4f 0x1d410b888a8e9b 0x1d7618882fa8eb7 0xcea3f5c0e50be1)) (q (w 0x6123f6c3590256 0x1fc13947ef81ca 0x39418a88389023 0x71c17c483981c2) (w 0x5fc17f4853862a 0x118c2f5485784ee 0x65c1be446395ea 0x1c460988710916b)))))) (q (q (q (q (q (w 0xd5c0e681c70bf2 0xcfc19c8a6110ae 0x1fae07087ea91e7 0x17b249ec4bd0a19) (w 0x88419c49bf89d2 0x27ae14589de93cb 0x1462502c021012d 0x2792535c5f90c22)) (q (w 0x16fc2d54a81853e 0x16fe33381af0a32 0x2cce03d80770bf9 0xdf25c9c0c30585) (w 0x2ee43654bf98332 0x2ff64f2876097f7 0x2ffe27481391269 0x2ffa600c51f1541))) (q (q (w 0x2c725ffc1390ff2 0x145c2b54c038a2e 0xb6c1708308980b 0x1f2e03f87ca9817) (w 0x287a42fc3df10bd 0x16f435d4c0f83b2 0xab631682ac9823 0x2092316c4e90ee9)) (q (w 0x181c09e48258472 0x1fc4e1413d8bee 0x181e06a81848bef 0x49445b4c158616) (w 0xe841e38796982f 0x308e21b8a76983f 0x309e1bf83830921 0xab2614c28307c5)))) (q (q (q (w 0x602156c1a10156 0x8ec5b34c2b81aa 0x30b627b869e96cf 0x30be1cc84ad091d) (w 0x256a618c8b707c5 0x29c41f1495b887e 0x2dfe1168b7e9867 0x1b1261acbb914e1)) (q (w 0x37c33f4c3780fe 0x2eb206fc4851772 0x121c2684bad8016 0x34005814e890f) (w 0x30ee0e782749873 0x11941fb807b02b5 0x13442698a1d088a 0x13ac288850f077a))) (q (q (w 0x121c0c0415b825a 0x20643c243bd8a1e 0x121e4118346888b 0xc22411c7851781) (w 0x1fc60a4bc1834a 0x1e7460f8790982b 0x1fc1ef8426983f 0x1ae40968770987b)) (q (w 0x2eb461c834c987f 0x1d3c49f87529873 0x67413b4c418706 0x4e41de4c43833e) (w 0x31160958182877b 0x1f1e14f87c7115d 0x9ca623c1e1143d 0x14ac2ec4c49866a))))) (q (q (q (q (w 0x3a43944c4b8a5e 0x4cc41b4c4d8eb2 0x314610b8276989f 0x5d2324c6490bd1) (w 0xec04b4c5380da 0x30e63828c3898ab 0x315e28984290141 0x472408c2171021)) (q (w 0x4940c14c5981fe 0x3176253812098b7 0x3fa62fc1390e45 0x2c6c0d94c61804e) (w 0x2f060d48bc09637 0x1dd41dec4e90779 0x2126424879698c7 0x3aa194c329133d))) (q (q (w 0xacc59f40eb8c0a 0x33408e46058646 0x1e241948b2b0646 0x267e28f8b8a8647) (w 0x472595c4130131 0x10b449e4c65816a 0x134c49d84d0927b 0x319e1d085409277)) (q (w 0x2a4a634c2b70691 0x19da635c36906ce 0x31b60058007001a 0x19ca637c2211155) (w 0x31c60058007001a 0x1da4376874f0fe9 0x1dfc3aa87f498e7 0x13a43b747f58dfe)))) (q (q (q (w 0x31de07681aa98eb 0xc7a63cc8310481 0x138c26f47ff8ffe 0xe244f044df87ae) (w 0x31f621d883698f7 0x9da460c5bd1181 0xf9426a4c7f866e 0xc4444a43e5826e)) (q (w 0x320e2de85aa9903 0x1aa212ac2551759 0x73c5884c85831a 0x322603f8276990f) (w 0x602645c4af0bb9 0x80c2a34c8d831a 0x7b45904c8f841a 0x1d36382874c9923))) (q (q (w 0x24fa649c2e90b69 0x4ac4164c95886e 0x1d1c1108792905b 0x326603f86c6992f) (w 0x2eb264dc4f71175 0x22ba64ecb250a6a 0x14d45914c9f831a 0x100c01e84349943)) (q (w 0x6c2651c09d012e 0x63447e4ca587de 0x345a9874c91fb 0x2c00386ee8e9b) (w 0xa6c5d34ca7801a 0x63433e4ca9831e 0x64434f4cab831e 0x2d22656ccab0cfe)))))))) (q (q (q (q (q (q (q (w 0x1e046384b498176 0x32be1d0878c98e3 0x32c63ba81390e95 0x1d2a653c76b194d) (w 0x1af2659c689097e 0x13dc35c4cb589ee 0x1b5c61688ba996f 0x32e614d8c70985b)) (q (w 0xc3465dc0d514e1 0x32fe21787aa997b 0x2c82660c50f0a22 0x64435c4cc38602) (w 0x302c50f41918d32 0x31e09580c69817 0x5bc0ba848101a1 0xc2c0f580fc998b))) (q (q (w 0xdf2663c9030612 0x332e0cb8cc98536 0x602666c36b1045 0x75a49bc0dd126e) (w 0x27d42ce4ccf8432 0x334e1668cd18b3e 0x33562f485930bb1 0x335e1b6836b194d)) (q (w 0x63c28784e3126d 0x147c44849378962 0x336e1b189a499b3 0x37466ec18f14e1) (w 0x33865b4890299bf 0xc341848b490a95 0x25025a4c1e10a3e 0x338e26e84e10b62)))) (q (q (q (w 0x33960dc8c470a45 0x241c3ea83071469 0x115440c851f1642 0x12940188a3299cf) (w 0x22346714ce9861a 0x33ac1f78a2899d7 0x240c67480d501f2 0x22342704ceb99ce)) (q (w 0x65c23c850299db 0x227443987af0132 0xfac02d805508f6 0x150c0d28ced0fee) (w 0xc242dc85b701aa 0x115446c830b170e 0x22742718cc099df 0x23640d48ced07d6))) (q (q (w 0x22fa678c2bf08aa 0x12942a18cf39402 0x33c406a830d0a02 0x244a677c45519de) (w 0x5e2489c7d70716 0x13244bf847d00da 0x12945198b0d0756 0x2d4c1818501178a)) (q (w 0x206448985b30b6e 0x11fc44e4b0d88aa 0x33aa678c7d7071e 0x17c6764ceb88aa) (w 0x35407c8a291112 0x240c6748cf5917e 0x11546758cef0a42 0x63c0808269003a))))) (q (q (q (q (w 0x1ec45394ceb99be 0x2c3267cc76319ef 0xc841bc837119ce 0x17c48c84c8961b) (w 0x129424f88050752 0xafc18188d9178a 0x33c42d985b70a42 0x33e422a8819161a)) (q (w 0x337c0c7810119d6 0x2c3666f801c9233 0x3e407b8ca519d9 0x2c92673cce901aa) (w 0x242c1868a29174a 0x6dc0f088d90a3e 0xc946738455064a 0x33d42dc4ce788aa))) (q (q (w 0x339c677852119d2 0x24641928b0d08aa 0x1cea48cc18f0202 0x229a3e5c7590f96) (w 0x2c366538a8f09d2 0x5e2675cabb1981 0x10441f64ced832e 0x1a411b8ced09fa)) (q (w 0xf7c58643ed86da 0x24fa586cca71752 0x4e42684cf189d2 0x329c54784e919eb) (w 0xa6c0cb801e99f3 0x33b427e840b0712 0xc843828bb0803f 0x126463d89e299f7)))) (q (q (q (w 0x147c227830b0b6a 0x3441f649e38a6a 0x14d44f182b30e0a 0x2c840f581a515be) (w 0xfb622784590a3e 0xdf41b6836b1619 0x7140cb8bdd050e 0x1a400f4b0d8612)) (q (w 0x2c841b681eb034a 0xacc2d88cf901a2 0x113c22c83ed161a 0x10dc6758cdf0f96) (w 0x7e080818f1232 0x152403683f11425 0x13f21f6c30f0932 0x1a42648ced0712))) (q (q (w 0xc142a181a50946 0x34454e83ed03d6 0xfb622c844f0642 0x33e41f685b11985) (w 0xc841bc837706e2 0x40421b8ceb003e 0x63c66f89190f96 0x147c5868cea803f)) (q (w 0xc1c59043ed8b72 0x1266483851f0faa 0x12925eec36d1995 0x332e1868c7b8a86) (w 0x33b63828bdd19d5 0xfb640c83ed0566 0x6cc531ca63013d 0xfc2c7843508da)))))) (q (q (q (q (q (w 0x1f5c1c5838f08f6 0x206454e85b70a3e 0x10d45314cfd91b2 0x228c264838f0b1e) (w 0x1264252849f0752 0x33f415f83030352 0xde41bb837119f6 0x206446c83ed0642)) (q (w 0x24643e58101003e 0x33e200fc18f19be 0x63c0808ceb17ba 0x10dc40c8cec87db) (w 0x9a448182b307da 0x7c0c789190202 0x102c5f7826687db 0x55402e805709fa))) (q (q (w 0x3440368be102f2 0x11642278ceb19f2 0x24643e58101086e 0xde4190818f19be) (w 0x12661f6837106ee 0x13241c78435013d 0x129424f88a30756 0x16dc1818a331462)) (q (w 0xde41bb84991226 0x1f2c080801f07da 0x7e0c78cdf1232 0xfb619281e11979) (w 0x2c6224cc8290fc1 0x19405087dd0f5e 0x113c4028ceb032e 0xafc10381df0406)))) (q (q (q (w 0x32ec185830d19d2 0x7c0efc3ed064a 0x337c0c781010f96 0x327c555401f9232) (w 0xf4c25143ed9966 0x1cf23d7c03f114a 0x31d44f287cb89d2 0x6e45a1890a8fc3)) (q (w 0x23661908bb0914b 0x242e0288057012d 0x233c103891386ea 0x6ac4818b4b1006) (w 0x744488b8719b2 0x336c46c897b16e2 0x3e40d54891857a 0x1164402491981ee))) (q (q (w 0x21fc2a181eb094a 0x14845a98be71232 0x224459d801d0de6 0xc945a24919857a) (w 0xaf44488b3b1232 0x7e66f8269003e 0x1b9c007882d0ced 0x28c606a8cdc9123)) (q (w 0x32da531c36d1305 0x2d0e2898b19885e 0x2d163a587ed0d79 0x143a5d8c8950f31) (w 0x1ed435a4bef9686 0x1dd265ecc111967 0x138c2748cb515ba 0x2124601879a99b7))))) (q (q (q (q (w 0x33763ce87910f2e 0x1092676c18f14e5 0xe5c53f4cf9885e 0x1e6c67684a70946) (w 0x17c421686ea94ff 0x1d5437f877f09e6 0x144c676c42f07fa 0x7ac4024cfd8a1e)) (q (w 0x1ebc04f4cff931a 0x2c8a3d7c37906ee 0x65c5ee8099082a 0x332c2528b011146) (w 0x1ebc18580c3017e 0x1428785130852 0x10467f8005010a 0x29c406b80d919fa))) (q (q (w 0x12fc0c7810104d2 0x7c00e8a3114fe 0xdcc04f4a7f99be 0x2c04451819702e6) (w 0x30c05f80b5094a 0x138c21487af0616 0x60a3d7c50f0a26 0x1eba451c2770092)) (q (w 0x33f40208cff010a 0x40453880d701b2 0x337c00e8a31031e 0x147459081eb04d2) (w 0x32223d7c01f14fe 0x7143d784bf1092 0x9a453f851d1642 0x29cc3cd47af803e)))) (q (q (q (w 0x228e03b88a294ff 0x4d41868c810e91 0x1dc4518183038a 0x143c06b80d919da) (w 0x63c53f8a710a26 0x2912640ca31003e 0x128c43b898d0062 0x1ebc64084a7093e)) (q (w 0x337c134801d1462 0x6e462347af803e 0x14c414809a931b 0x2c94591824100b2) (w 0x287c103820319ba 0x33944c68c81097e 0x1ebc0dc81b7064a 0x2cea3d7c01f04d2))) (q (q (w 0x2b840da4c47855e 0x207e157881f06c2 0x2b864a28b531499 0x15e44498a271995) (w 0x8fc570814b00be 0xc340f581a5055e 0x1512449c30b0576 0x29cc6384c818a66)) (q (w 0x52c52a858e9997 0x8cc033888304ce 0x224c66583630536 0xabc15d81eb034a) (w 0x1e6a033c30b061a 0xc44539858f9762 0x7465d80671127 0x63c66f801f0f5e))))))) (q (q (q (q (q (q (w 0x35c53840678202 0x144c28788a319da 0xc340e281ef0022 0x28c44498269031e) (w 0x7e033801f031e 0x2d545a887b50ef1 0x19e1578c71165a 0x33f2449c3651169)) (q (w 0x2dcc15d88050082 0x35406b80d90616 0xc940dd81b714e2 0x7e0c787af003e) (w 0x1fc217892914e1 0x63c08087b10f36 0x7e00f84bf094e 0x6ec0db8cbb1711))) (q (q (w 0x36611f857881af 0x2d5a3d7cbfd0e75 0x1292402c00b000e 0x5ca451c49f16f2) (w 0xa7467048b5832e 0x70c14489b89253 0x7c53986d69373 0x2c742ac8c1c9463)) (q (w 0x29562178957121e 0x14e408f86d50442 0x1b6c36b86cf0d92 0x1b6c47786d30b46) (w 0x2d5e00f86c70dae 0xdf25b9ccc31539 0x176457589f510ce 0xc4418c84f3131a)))) (q (q (q (w 0x1b6441f8895121e 0x1b6c47786d316ae 0x62465686d7085e 0x1afc36481011462) (w 0x22ec36b4867803e 0x7c49888669463 0x2d5e66a850c90cf 0x2de648182b31525)) (q (w 0xd1c18580b913dd 0x2dc45ca89ef8692 0x9340eb4bfd857a 0x6bc2f586190512) (w 0x10cc27988d112a6 0x144c287831b0632 0x1b5c36d883f112a 0x1b2408082ef15b6))) (q (q (w 0x2ff436c86cf0d7e 0x75e29c801f10ce 0x200c55881eb034d 0x2da45498309068e) (w 0xd941be829b053a 0x4040eb8189195a 0x75e433801f0da2 0x1b5c36d883f0f69)) (q (w 0x1b640eb86d31262 0x75e00f886717fa 0x2db428a89dd0da9 0x225436c8b4119b2) (w 0x2a4c1b183110dae 0x12fc43383250642 0xc6e00f81d70db6 0x24c64d285211681))))) (q (q (q (q (w 0x12fc18d88950db2 0xc9454986db06c6 0x7c0eb83110642 0xdac656401f90ce) (w 0x88452f41d7974e 0x244f180fc8637 0xacc120830b0b72 0x7ac5d38b251646)) (q (w 0x1fb2433c51f1642 0x2f74379867d053e 0x9a428f8867037a 0x33bc66349a58d12) (w 0x1a3c5d3899b0566 0x19f427184e917ba 0x269434b882d0a1e 0x269600f868904d2))) (q (q (w 0x77e5a48ce703bd 0xdf44eec34f13c9 0x77c34b829d032e 0xc2414f87ed0cfa) (w 0x7c34489a503c2 0xa1c18d830883bf 0x219c1be82b30d2e 0x1a2413481d7174e)) (q (w 0x32b45ee8189003e 0x14c56b8a128637 0x2c942a38b230482 0x1a5a4d2c1e10a3e) (w 0xa7c1a789a513ca 0x78414e830906fa 0x6246568bdd0636 0x7c134868903be)))) (q (q (q (w 0x654531837c83bf 0xe2430281d293c7 0x14d428f85910016 0x98c14d8bf883a7) (w 0x69456f81d31427 0x30643de851f1642 0x2d063f686b895af 0x235c0bc4b498e8e)) (q (w 0x6d4066836b00ca 0x2d841d848d78332 0x151428784e90ed6 0x1c141c685370a66) (w 0xec646b8b530de6 0x235e3cb882d0d79 0x1aca5fcc2b31829 0x2a3c5d4800b105a))) (q (q (w 0x1ef41d8889117f2 0xec60ef8ad71832 0x29c407180e719f9 0x29cc5a048918082) (w 0x224400e8b3f053e 0x30643de81b317ba 0x1aa256bc1df0762 0xec45ee8ad711ba)) (q (w 0x98c12f837c8763 0x2c840d28adf03a6 0x74e60c87bd0a3e 0x2c74138851517e1) (w 0x297c184425f8442 0x297e4f182b3050e 0x1e244248b2d0cf2 0x19ca56bcbdd04d2)))))) (q (q (q (q (q (w 0x1e0464b8c7114be 0x138c5ab4a5f8f7a 0x33417681790b76 0xdcc12f8ba90566) (w 0x2a043794adf850e 0x704298877d069e 0x2f0456f89e306fa 0x1940e987bd1832)) (q (w 0x1ef456b8a5f1782 0x2a0660c81d317ba 0x21b427185bb19a9 0xdac143817905da) (w 0x2a3c4f182b3019a 0x297c54087410e8a 0x1945ee81d315ae 0x297e3de8c191782))) (q (q (w 0x97c58e828b1371 0x8842d18539059a 0x279414f84629373 0xa6c231c37d069e) (w 0x1acc2be89b90016 0x1aa435086b10d72 0x6340e98a5f0d6e 0x30645e083b10312)) (q (w 0x315a1d8c1df0f7a 0xdf24dcc19500ca 0x26e40cc8a5f86de 0x6dc0dc803b053a) (w 0x2cbc3f0850c9373 0x10a402d80571716 0x1f8614f80a1012e 0xd3c3f0806506dd)))) (q (q (q (w 0x62401d829d06fa 0xc2407a899f1372 0x6e40db81e1061a 0x1ef460c8bc10762) (w 0xb6c60a41df83be 0x32d406386bc8763 0x16fa063c74b165a 0x6b43ec82a50afa)) (q (w 0x234431a81ad863a 0x2d5c2ec85590ab6 0x1a6c34e85bd112a 0x1a0434586890d32) (w 0x30ac08c47e18d22 0x5e40b9808f024a 0x2d4c64e8b229373 0x1dd2540c36b06da))) (q (q (w 0x13a40b986790282 0x1e6c48784e319b6 0x6544c68a811832 0x1854667860c95bf) (w 0x7fc18e862f0c66 0x1bfc5d88b590bb2 0x46230acc4b0e8e 0x10540478b2318ee)) (q (w 0x3b4158462f80ca 0x2cbe53d81788563 0x33456f86150c5e 0x2f741438c19059a) (w 0x6541348a8106fa 0xbbc00f85390fc2 0x2e0a56fc1df131a 0x287c5a981c5179e))))) (q (q (q (q (w 0xdf41438bdd15be 0x654134898d1502 0x7c29c81df0fc2 0x29cc30a4adf85de) (w 0x14e400f82ef059a 0xa1c4c680c71996 0x2b7c0cc837d0536 0xbbc00f85390fc2)) (q (w 0x13cc66840c783be 0x2d5c16686158a12 0x1a843558c1118da 0x63435c86bd0d66) (w 0xdf4143829b018e 0x1f8456f8199131a 0xbbc00f853903be 0xfbc042809c818f))) (q (q (w 0x143c2898abb0852 0xec41b7882704c2 0x2d5e1b9819904d2 0x23445e7c2a50b7d) (w 0x17ac2ac858713ea 0x142427985d912da 0x1ac43558c111382 0x1af435d86a90d42)) (q (w 0xd3c5ab818d0d72 0x77c3f08c19018e 0x158c177801f0a72 0x88454740c795be) (w 0x138c4dc80cd1752 0xa1c5ee850f04e2 0x147459081c506fa 0x1f840ca898d018e)))) (w 0xbbc00f853903be 0x15bf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(14,1753174),(15,12281307161),(51,599232499148658434945737621592),(57,918845935957803149),(89,8117414157133615882380),(99,581901640793229032400036945951),(107,571984822221138741686123626527),(108,1058470170803527819),(111,819738700904062999),(117,118477903405421912725274630),(143,133606435250206),(147,123615100178952994481725446),(148,990912328102273181),(158,1825580289944514897476308764278790),(168,119859250954395),(169,125903880405126),(173,2332724719933296752947333439938589),(197,247715023881977881),(200,85772108431393),(205,80273610948643),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,36906395423572044996191601286058419997588744060952),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(233,601709892007821698066826920089),(234,10847144907794660253702),(235,6973643971367295787032),(239,601708681421795116798422933535),(246,819750800968704134),(247,1035923583082487942),(248,1035927981128999046),(249,1035927981531652230),(260,128104850071694),(275,10994520702001000833034),(276,10994736874783114616842),(277,10994736881380184383498),(279,96768768712843),(288,837765199746654346),(289,1053944579064430763),(290,1053937981860438154),(291,70729023428980979902275750),(298,1026919682966642856),(303,69821664697719186973392943),(310,1000292125733577716973573570594),(342,282270278373146871828672757766),(344,828762948898070675),(353,837769598330101906),(354,1089973376620331187),(355,1089971177462849682),(356,1089973376486105234),(357,1089973376620322962),(363,2434171435411844410366175868420162),(371,121508719665298),(397,4929197518207345596856668183191585),(401,534845411673932271659561173112),(404,7969817691493806317718),(450,29922832695026112912244742),(451,14794739153262386675778),(461,828762948562706567),(467,963853891262119992),(472,57128534202868594385354783),(478,409875398806208543),(483,517972787932479526),(497,1425454),(498,481935193410887691),(499,12175328519691929477130),(502,6862891440530679652374),(504,15638077608),(512,58830449516621),(522,15906209933),(540,2028466291749516060052333485178886),(546,15369650290),(547,12470404365078758055954),(548,282280555275775397087943393298),(549,12470512453668838203410),(561,601694476174371635809961336879),(566,1094493471136735379),(567,14362107990),(570,133605831123122),(577,10201276503),(579,8633923006042299809964),(588,8670911061535019360395),(590,972895731106103367),(623,986403777450582091),(639,14832844956),(640,1094495120471548054),(652,194620672491619),(653,194621209395299),(654,16242262243),(656,15705358563),(657,16242229475),(658,16443482301),(680,62129655570505),(682,2454431560583041301546289728946210),(683,544992186337779753),(686,13282160193960348811304),(687,15638249672),(688,15638003880),(694,66528238960727),(699,6107562016),(708,50582702751789),(709,2271899778577775211286597128749090),(710,127008761258150),(711,133048423874616),(712,15906472108),(720,66526628192288),(722,517964540253012019),(735,67128468243458542767206983551720685602),(737,63228495716405),(740,13724918087124272185396),(742,16443654356),(743,16443654324),(744,16443408564),(753,526983285789138992),(760,14351864145614343323654),(761,66528171671602),(762,14499438098204019736582),(763,391843407305375775),(764,14315123789751604543522),(765,2312442300355490579888528234397714),(766,14942159955973048975366),(767,15089733908562725388294),(768,15089887040847405711394),(770,1094492919233421465),(771,83015275634702),(772,14499591230488700059682),(773,14647165183078376472610),(774,14794739135668052885538),(775,14499591248083033849922),(776,3187043),(777,16309330098),(778,299615645092857803675680391201),(781,102816082641057),(782,3186987),(783,222108463186019),(785,3350827),(789,963869287847886934),(790,14630715485),(791,21467879518079331693700427831687034861335893614726),(792,247605237042488134778759692312),(795,3350841),(796,247606446115881701997610811420),(799,80273610948709),(800,20106601885204116591857456178595725346),(801,3187015),(802,14647165200672710262850),(803,3219787),(804,2353036844632617677339224235900994),(805,15052993570294320398402),(806,3318099),(808,1022416083339305128),(809,3187019),(810,14942313105852063088706),(813,3187027),(815,80273610948638),(817,1035908187906162790),(818,1089951383434608754),(823,12027736550504988753992),(824,2271899778577775247328590166507564),(825,80273610948720),(827,702641815480746012),(828,80273610948728),(829,1090000867430719627),(833,684627416971264024),(838,127008761110703),(849,526983285789401168),(864,3357699279667662995487),(865,66528037625904),(878,16443318452),(879,9039940540592490430638),(881,819735405792378934),(883,837749804301860922),(884,409860555399315487),(885,14315123807345938333762),(887,981864992377716826),(889,133605830852786),(890,7822338331537795268742),(892,1089987120784113843),(894,481941791085092944),(896,50031738896413),(898,1026919683100868776),(900,19276098118592977042564909442877825058),(902,17044175265814),(903,544998784414605404),(904,117570471193471488694116358),(906,8966104026352293486731),(907,16443408573),(908,8966180598543021744346),(909,1040450275608019079),(910,1089975025887764626),(912,8929066404872709161106),(915,20106662767097666646072554816033570850),(934,73450656238788712510881960),(941,11744403471),(942,101708516966422),(975,7583907910),(976,6980165699),(977,6980165667),(978,125359158403281),(979,126454038577241),(980,8486186887577791701081),(981,10201464921),(982,409860003831472150),(983,70730056491636168126251055),(984,14362542169),(985,1026940026482163865),(986,544999334170386520),(987,8486484160886587252763),(988,1040456873416392902),(989,1026940026280878283),(990,1094475876802961555),(991,1058448728514674830),(992,463901001410535466),(993,1094477526137757846),(994,119857237327965),(995,55617339476344337441480733),(996,1040450275608043655),(997,119859250438202),(998,481917598943272974),(999,66526292607008),(1000,1044962120431952007),(1001,1094477525801844870),(1002,1094498968695120022),(1003,16443408569),(1004,66527701721141),(1005,544997684566941737),(1006,118211527385238),(1007,544997684231733304),(1008,73146874960083709382279192),(1009,1062978716488294539),(1010,247715573772001294),(1011,30238650343438),(1012,837771247731761298),(1013,117570471175457090184601610),(1014,32438948716573),(1015,247715573771911175),(1016,2176963522319282823190),(1017,707150362641645626),(1018,33853022344527157685223464),(1019,1094495120471548102),(1020,98410317701146),(1021,1040432131183337622),(1022,117659958714422),(1023,297135834677144667480610062360),(1024,846779546229497995),(1025,103366643826827),(1026,1026919682631073959),(1027,1062978718233223343),(1028,102816283861146),(1029,1094503917571162290),(1030,8929260079443331440723),(1031,544997684231585830),(1032,94011465785375),(1033,1053905541636317214),(1034,73148645707909245371203614),(1035,116560246309013),(1036,16309330130),(1037,96218610188430),(1038,100617059377294),(1039,842273747780124806),(1040,842274297670213779),(1041,1089970077414260850),(1042,846779546028187787),(1043,129206173802669),(1044,15906513068),(1045,481918149437284378),(1046,481917598876033053),(1047,101717040799896),(1048,792727553399939208),(1049,8486484158686758821927),(1050,102816753819802),(1051,2028448957264014187361744988487686),(1052,164713282278461703394822068178980731805706),(1053,2170465435547780508135207559380998),(1054,66528238559257),(1055,7852679198),(1056,481917598876090382),(1057,12684525676),(1058,977380085656101010),(1059,8633913992245169733770),(1060,1053944579064004651),(1061,684613667639451678),(1062,463901001343385614),(1063,7785512989),(1064,129207784136843),(1065,544965794837422121),(1066,129207784038539),(1067,16624574905800796888358939),(1068,990912328639144083),(1069,103915594293390),(1070,517946946456313882),(1071,486447589735489583),(1072,761196307486441608),(1073,463901551636135983),(1074,1094504467595583690),(1075,330793511405225556145656691474976128303128),(1076,62129588371516),(1077,1094495120404332698),(1078,62129588273200),(1079,118211594215559),(1080,1026942225639637192),(1081,134704738697353),(1082,1026942225236975816),(1083,1035943925054292115),(1084,16616688732438838669006218255830958086),(1085,8633918497494601515146),(1086,6383294111765882896523),(1087,1094477526070509718),(1088,1094477526070542490),(1089,102815948423322),(1090,8412683683694915035271),(1091,133605831188693),(1092,1094498968963555482),(1093,11745443982),(1094,85214298890262),(1095,120410617782426),(1096,5128591217090374139935),(1097,102816686669981),(1098,66528171720760),(1099,6107578442),(1100,517964540790104090),(1101,247615514018863101733507317766),(1102,1053963273782313164),(1103,7583907854),(1104,62129588420682),(1105,968390482211307670),(1106,1094503364593860777),(1107,414381198463688735),(1108,58829979246621),(1109,58830449500202),(1110,8120770592),(1111,265729972281516054),(1112,544997684231471129),(1113,6107512858),(1114,990895282651873428),(1115,25840670990362),(1116,1099011914909311159),(1117,7584055328),(1118,7584186472),(1119,133605831114962),(1120,66528171884635),(1121,98410049232918),(1122,133604757151925),(1123,409845160357371926),(1124,396364600662482975),(1125,396364600662482969),(1126,391843406298734618),(1127,8966176068551893532811),(1128,1824012830908153922),(1129,66526627758105),(1130,6107627552),(1131,8633778854012597428255),(1132,1094476426558980268),(1133,56630755123222),(1134,5905842205),(1135,69521204589670402100478086),(1136,100616656593031),(1137,6789122479188201341063),(1138,127558852821127),(1139,1035946675981140168),(1140,544997684231815238),(1141,6241755206),(1142,7584047136),(1143,66528037625944),(1144,17044175241223),(1145,2028404386284037918960722901221407),(1146,14563549276),(1147,1053958323832209555),(1148,544983387359035417),(1149,118761685926023),(1150,409875398537764893),(1151,1058466873409683661),(1152,1058449279075721355),(1153,8486331036855090659496),(1154,9003105544809300516938),(1155,8966176092744169717970),(1156,56630755123282),(1157,792721505750442120),(1158,63779258589276),(1159,7584055384),(1160,7584047192),(1161,851277096999280776),(1162,73753441105024531137265723),(1163,6107627600),(1164,8965959893570152628310),(1165,986403780672577675),(1166,13355319310),(1167,111608014364759),(1168,391843957598208031),(1169,7584153677),(1170,1062978719844090060),(1171,8597119583839509921932),(1172,69521647185413086771552430),(1173,47833453879321),(1174,1012661248707141040763291418634),(1175,2028456387322249135360833805762570),(1176,73450729890642175456633005),(1177,12507189738243388162054),(1178,8965919311140156309530),(1179,120402361966617),(1180,1040449725516660871),(1181,284756435575738605669514952710),(1182,8120926281),(1183,58830046847058),(1184,129207784677578),(1185,1053925882802675799),(1186,129205167038618),(1187,792729753094414482),(1188,101167351095319),(1189,544999332492271641),(1190,118761684885527),(1191,116006262300722),(1192,63779258589244),(1193,279807395206457740615961870370),(1194,97314363211856),(1195,62129588469840),(1196,118761685434451),(1197,517963990765395997),(1198,118211594076231),(1199,118211594018951),(1200,14462706768234112671750),(1201,127558852821031),(1202,123617129618052973334986786),(1203,123615616849935886723506194),(1204,120960977158219),(1205,66528171884636),(1206,544999334170198057),(1207,8634067138824306376842),(1208,124802355322930),(1209,8929206035155875692742),(1210,116004651491354),(1211,102158438020457321854566470),(1212,522479686430359597),(1213,1094477526137757862),(1214,544995485275627608),(1215,1026942225773822109),(1216,737848837404865422365647265802),(1217,8412566572510404124811),(1218,2150183033198864495656684560629826),(1219,12175328519692197920838),(1220,5368971293),(1221,8560329705972183711912),(1222,8929264565456276480169),(1223,8670996655769281716424),(1224,1040450275608289415),(1225,34156065510221499796414478),(1226,391843406231584793),(1227,96768768655499),(1228,5369339936),(1229,1094495670428213395),(1230,8929070911221921120426),(1231,73450914551752539801723014),(1232,7584178280),(1233,517970588104065111),(1234,330793511405225555843166982154286968078488),(1235,601707171482019217629267410998),(1236,247715573772009497),(1237,6936696433977169445003),(1238,8412701700842472407194),(1239,14831943740),(1240,1094478076094898330),(1241,98410049232934),(1242,6494033124652764741768),(1243,73450729886136926427529384),(1244,36557583432706108347097537595935293471),(1245,117654657196118),(1246,8670987639222433071242),(1247,7785373756),(1248,66528171753532),(1249,391843406298734606),(1250,14564376781),(1251,14026506328),(1252,128107669012692),(1253,851282596369686674),(1254,1094477525197996179),(1255,1089990971155439762),(1256,1040456873416532166),(1257,517963990832963606),(1258,544997684231667760),(1259,8965964399367460831366),(1260,6678442016945235722380),(1261,1765437995051483176),(1262,851239157404942383),(1263,299616854756740847033538379810),(1264,8966176092744169619654),(1265,68915560912578892004532363),(1266,481918149437308975),(1267,846779546028163211),(1268,7748452263954849112118),(1269,2454461274167221018898747011489826),(1270,1058448728716075162),(1271,6936818046012461826182),(1272,1094503917571096746),(1273,11745411214),(1274,299615645683329272013247643682),(1275,123615100291544634567647238),(1276,50581561876533),(1277,122407096840658888262115334),(1278,102816485294234),(1279,819754099772031030),(1280,133605831155925),(1281,96768768655495),(1282,6493974572908799950983),(1283,1094503917571219669),(1284,1044962122311000233),(1285,8670987648018593210506),(1286,100059182276633),(1287,1094478076094660755),(1288,851280396406726710),(1289,130304477339801),(1290,544994935586914384),(1291,1040428282691272873),(1292,103366643761299),(1293,101716369547318),(1294,409845160357371918),(1295,8929061902373466046630),(1296,1094495670428459155),(1297,972895730300936330),(1298,69823878784448976383066262),(1299,73148055835491134084399250),(1300,98416425255046),(1301,828762948562706598),(1302,8966135548799832473746),(1303,63778855551021),(1304,6174277662),(1305,1035946125889290374),(1306,1094498968963571890),(1307,1094498968963571893),(1308,73450582456316567458594962),(1309,1058442681200525451),(1310,788210208669253766),(1311,8523413684433464967302),(1312,833253901524369544),(1313,15906611372),(1314,599232499111764944048062873734),(1315,517946396499173414),(1316,128107534688406),(1317,13060772240176380764199),(1318,1058470169796755610),(1319,127008760782983),(1320,66528171851832),(1321,1040450275608436886),(1322,2454453846526911654767485914726442),(1323,1040455769877831815),(1324,599229175598864247485581377675),(1325,1089992620221554834),(1326,9003105565702706249862),(1327,56221839824644083232800924),(1328,32439284441130),(1329,1026924630164873355),(1330,1089975026156200082),(1331,522480785875066930),(1332,129207784546474),(1333,262474119626695491017844785186),(1334,56630687957006),(1335,119854284341280),(1336,25840670990358),(1337,7584022560),(1338,14630453280),(1339,396364601467789343),(1340,7674768869354546372744),(1341,14831984728),(1342,43985163116575),(1343,8053784608),(1344,8670820997239321985181),(1345,783682963769843762),(1346,102265051283483),(1347,56630687907854),(1348,8929034874177625145458),(1349,1026919682966675598),(1350,8412526043962652614802),(1351,837768498281513018),(1352,8412526042313250930856),(1353,98967590600734),(1354,846779546095444138),(1355,846779546095444141),(1356,56826413414915840278855710),(1357,133055739748507),(1358,133605830893746),(1359,986399381686542483),(1360,1040455773099180166),(1361,1094503917638443174),(1362,102816753819818),(1363,101716571013289),(1364,995415378779332754),(1365,85772108242972),(1366,119856968712281),(1367,224308023312483),(1368,846779546430840979),(1369,58829979648070),(1370,58829979648014),(1371,8966153565944704819334),(1372,1053962723422060682),(1373,14631010397),(1374,1089999760805240938),(1375,8486321992267675230262),(1376,53199082463666751589662856),(1377,8966104026349072146571),(1378,247615514129579596624601300998),(1379,6789163015433339715732),(1380,102816149790859),(1381,103366442475680),(1382,1058470170803527855),(1383,128650444644382),(1384,7969961829223346929810),(1385,96768768680071),(1386,96218677321863),(1387,2709859076825192028601592496970617703323598895),(1388,1040432681274704047),(1389,10201276446),(1390,1058466873409249419),(1391,38385271931864244298216310654206476319),(1392,8670811986741263925402),(1393,1053944579802652841),(1394,544997684567400496),(1395,7969898751338826875028),(1396,972888030699503764),(1397,103915124400158),(1398,119853948690462),(1399,58830046847002),(1400,990912328639144093),(1401,15638143144),(1402,486447590205251631),(1403,14630494238),(1404,1094503917571219657),(1405,129208119345182),(1406,70730536080009972552138919),(1407,6936818041062713122950),(1408,115459191160925),(1409,4169360525257544687630),(1410,12214476854),(1411,100067639173174),(1412,65288783476248604570755208),(1413,977391082450165909),(1414,38884340902571697300762576299372175391),(1415,120406858768467),(1416,517972787999858726),(1417,96768767614991),(1418,224308023345251),(1419,599232499111751435999570624679),(1420,10469744721),(1421,6789226072974478663818),(1422,62129588420650),(1423,792729752087707787),(1424,127008760987814),(1425,8707921672960638042284),(1426,129207784276138),(1427,1089997561312190569),(1428,564555066033151200969620537478),(1429,8154397742012795306120),(1430,98967590600824),(1431,56825417187137673021497432),(1432,58829979664410),(1433,122406174417886809864421391),(1434,1058449279075877039),(1435,8412566580757278351528),(1436,846779546229465235),(1437,8633918500243850543278),(1438,164713282643592123120496281013406914592793),(1439,968375087236792473),(1440,702623118480785439),(1441,85768148811808),(1442,837755300651352095),(1443,8412701705241055862938),(1444,837755300114481183),(1445,73450729886136926427553966),(1446,8375655076012326510764),(1447,16242221173),(1448,1089970077414260853),(1449,124806650757288),(1450,8412557571359201657000),(1452,133049028092016),(1453,100063410806838),(1454,16241303582),(1455,544999334170386488),(1456,1099011914909573335),(1457,1094495120471548039),(1458,1058466323049701515),(1459,1058448728514674823),(1460,1026923531660058801),(1461,68915708536079875420086432),(1462,1094478076094898346),(1463,1058470169058599051),(1464,1094477526137757831),(1465,8966158075593995247784),(1466,100617126535303),(1467,8412710711340798935190),(1468,601708379116548728304499490846),(1469,995413729242972310),(1470,20106946725783877926627040471493705762),(1471,102816082665614),(1472,96218677297291),(1473,129207784317098),(1474,120410617364555),(1475,968375087236792467),(1476,69823878640316744065187990),(1477,8523413693229625057414),(1478,63228093104158),(1479,127005338452137),(1480,8080516174183870578843),(1481,950361788171845811),(1482,12685107230),(1483,133606165790750),(1484,127001244287006),(1485,1058472918575866025),(1486,20106926475568271488631507921637015586),(1487,544983387358937113),(1488,517946396499173398),(1489,8375664084311025746090),(1490,1094495120404078731),(1491,810742502202212376),(1492,1053941280395296874),(1493,846779546028318867),(1494,1026919682631098536),(1495,1094473677444317352),(1496,1089937637794054200),(1497,981870484633411611),(1498,8486484121854260568154),(1499,481935743770910751),(1500,963870386016215063),(1501,8633913996085943459883),(1502,85768014356507),(1503,1035926881885814886),(1504,828762946549137542),(1505,111611906719851),(1506,8966144560948835467414),(1507,40686628233247),(1508,391843957598109727),(1509,103365905481785),(1510,7969961829223145488518),(1511,549916411850412382348959649793040573595682),(1512,101166882226237),(1513,90068884541281916531621932),(1514,1099011912090706067),(1515,14905496164052754554914),(1516,968367938397724810),(1517,56826413405903691610931334),(1518,12349448349),(1519,16443654361),(1520,65894279435249244284600468),(1521,508965588342104111),(1522,56826413437437686773571754),(1523,1094477526070567051),(1524,1099011913835569335),(1525,972895731106341011),(1526,118761685672083),(1527,10469703712),(1529,792721504878035025),(1530,6936696433977169379421),(1531,129207784399023),(1533,963870386016665623),(1535,1094424741257109535),(1536,8966176092743229816966),(1537,517976086736068650),(1538,517972787932512298),(1539,90068884532268669761585190),(1540,7584178224),(1541,8929075414271926919334),(1542,1837523629790265410),(1543,73146875104243433854066857),(1544,1089956879851757596),(1545,1058470171944239243),(1547,85215305531423),(1548,1040432681274515591),(1549,222109000056931),(1551,8929278100440118648870),(1552,1040455770481934478),(1553,950307905725718559),(1554,14942385176641851162690),(1555,5839020054),(1556,96768164479022),(1558,10469244958),(1559,5839069206),(1560,95659659354138),(1561,95659659354134),(1562,7896026202245907611679),(1563,100059182391311),(1564,68916815340722098231640220),(1565,463901001410535438),(1566,481935192605712415),(1567,981870488190181403),(1568,128657490935875),(1569,3154403342),(1570,265729972281516046),(1571,1053945129424298158),(1572,2250768515762013560846),(1573,8121000024),(1574,8043744286519219970071),(1575,136128068440738034159215693611858126782470),(1576,94011398602766),(1577,8117414164280642871450),(1578,6494015110253986824332),(1580,4381530368342877992106098368331910),(1581,85214298890254),(1582,6789122479188201242713),(1583,6863008500583537827867),(1584,963870385950048399),(1585,8043320895925364457503),(1586,65288783467241405047554195),(1587,56631426211878),(1588,1094478076094881946),(1589,851283145185796126),(1590,8412526040113757782044),(1591,481939042305794095),(1592,98967590600816),(1593,539769061058762446553242501160),(1594,128657491050589),(1596,56221544649715107025387656),(1597,8523418197380820164758),(1598,156546505898354161178027518096747805097990),(1599,2176945510119796596750),(1600,127008962789574),(1601,66528171802674),(1602,837755296490463263),(1603,4243233079294842822703),(1604,25841342136351),(1605,66528238821432),(1606,17044376600598),(1607,127008761061545),(1608,8523413675636835025030),(1609,1094498966950027442),(1610,116005658132571),(1611,1053944574902657067),(1612,102258474082319),(1613,7583563805),(1615,32437673631766),(1616,8671001163215454716076),(1617,7490170815431694205068),(1618,8670956114573656211590),(1619,981883686357368922),(1620,6641625096038660710431),(1621,85772107784223),(1622,10470228001),(1623,126451354099783),(1624,981886981401468955),(1625,69518990556991509095972892),(1626,10469965917),(1627,10469900381),(1628,98967926145136),(1630,73148498291587041370767388),(1631,10201276497),(1632,10201301024),(1634,465519862336850895076083253388),(1636,103366442459296),(1637,810742502201688096),(1638,8929075406574271570034),(1640,299615644760879468440541593634),(1641,448170868396693509057970307106),(1642,4464634545523068174417),(1643,981888633891168346),(1644,1094503917570973879),(1646,8929278100444548546680),(1647,47831910178841),(1648,569521333742904006832557506728),(1649,8966176086145354850458),(1652,8486470663287348846742),(1653,119857237655584),(1655,40380047027808568901730645705585066015),(1656,7181394002),(1657,133605831155922),(1658,414381199000559647),(1659,117657945645088),(1660,7583875086),(1661,8966144542254990459048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ea46388b5112a1 0xd3c1b5836d16af 0x31c4c68adf17e3 0x15f40074adf83be) (w 0x14240bc859d00ca 0x334158890f09c6 0x2ea412f8a8e97f3 0x9c464b8bdd17f2)) (q (w 0x2c840e2837d050e 0x2fc40ca898d0a3a 0x1f8460c898d15be 0xbbc00f853903be) (w 0x97c3544adf818e 0x9c464b84f70d6e 0xb240618b0097e3 0x181c0c1830b024a))) (q (q (w 0xdbc130809d00ea 0x2fc4143837d0762 0x71428785130852 0x6644c6851d1642) (w 0x77c3f080c715be 0xec6177801f0a72 0x97c143884306f9 0x1adc3548c110afa)) (q (w 0xec40c686b90d7a 0x1f840638adf0332 0x7c17781df131a 0xa744d240c78a72) (w 0x9a45ee819710ce 0x32fc66841df803e 0xb341b5837d050e 0x12dc5ee8197174e)))) (q (q (q (w 0x31c0ef898d0d3a 0x7c34c868b0d02 0x32ac64d867c83bf 0x77e00f869903be) (w 0x7844cf80f50619 0x318a0e9cc1903a6 0x744dc803d12fe 0xc8c0668b0901ea)) (q (w 0xdf43c4874b165a 0x74c4c68bdd1502 0xb22191c19504d2 0x2cfc08e8bed019a) (w 0x15ec2ba43b181ea 0x2f0402e805f0b3a 0xac4285862f02de 0x1e6c5968323019a))) (q (q (w 0xa1c1d8801d095e 0x2f7460c8a8106fa 0x9a40ca81d3131a 0x1f1c5a241d3894e) (w 0x205a191c74b0d7a 0x2cfc24f811d08ee 0x634191447781ea 0x11dc00e84af0d7a)) (q (w 0x129c0ef81d30332 0xacc58641d3818e 0x1ec45d3831b19de 0x1a244168aab17ba) (w 0x7c0e980c70d2e 0xdf414f89dc83bf 0x65c0ef829d114a 0x1a2434b882d1556))))) (q (q (q (q (w 0x77e00f80c703a6 0x2ea41cb8c3d194d 0x3d430284a30a02 0x129c56b84af003a) (w 0xc6e60c87bd17ba 0x1e6c3cb851517c5 0x742578b8b0e96 0x306418d832901ea)) (q (w 0x1d2a18dc199094e 0x20b439d432391ae 0xc8c25787610d5a 0x66418d832988ee) (w 0x74c06384a703be 0xa24468826c83bf 0x16f412f85e90516 0x1a7434d857d097a))) (q (q (w 0x1a2c34486990d2e 0xdf2136c6910d02 0x9c41b5831b850e 0x12bc0e28849165a) (w 0x2f741d8801d1642 0x14744c68269094e 0x9b40cc83290332 0x129c0e981df131a)) (q (w 0x2912063c01f018e 0x127c18680310186 0x74e07a8b3f0946 0x7ba0efc0f519d1) (w 0x3d4251830d0062 0xa7c5a284af003a 0x2e9a0f7c4a71206 0x1542136c9030566)))) (q (q (q (w 0x18cc30683870b0e 0x177c2e285c7063a 0xca62a789230f6a 0x11b465287150d05) (w 0x1a3c25387b116c6 0xdf41a78bff0652 0x65c13681f5053a 0x1a0434882ef17ba)) (q (w 0x1a6434e86950d16 0x1fb44a48c9e8763 0x15ec59146078cfa 0x1ed42ed84b70e12) (w 0x148c34d854f0b7a 0x181c5ee83b10d32 0x1a2c344869d0d2a 0x7c13486910d02))) (q (q (w 0x328438243b1818e 0x1f1e48182b316a6 0x1940508499012d 0xec14e8bc11062) (w 0x6643de87c711c2 0x2c0224cc26917ba 0x5362878891029a 0x63435a88ef0d71)) (q (w 0x77c00e8b45029a 0x95c13185730b62 0x1f1c14f829b06fa 0x66424c87bd1206) (w 0x5361d88269018e 0x6e40db829d14bd 0xfbc58d8ca28fc3 0x532130c261104e)))))) (q (q (q (q (q (w 0x16c40ef801d095e 0xdf412b82630ae6 0x1f1c14f829b168a 0x9a424c87e11206) (w 0x5361d88199018e 0x77e4818b17143d 0x904029805d02dd 0x95e1b580cd164a)) (q (w 0xec14e8c791649 0x6645ee825703be 0x20445c147c78a46 0x77c16d837d050e) (w 0x148c3e387e11206 0x9a41d88199029a 0xa74231414d818e 0x1a6413683b18afa))) (q (q (w 0x1a241348bdd032e 0x31c00f814d0d2e 0x145c58e869884db 0x884303826d0d36) (w 0x7c34486970d2a 0x2b92136c0c7029a 0x15f44f2834f0636 0x31c45d48a8f0ef2)) (q (w 0xa7c1598b2d0e0a 0x1e2a231c2691206 0x1e5a303c74313ca 0x1eba3e3c74b13ca) (w 0x1dbc25383970fee 0x4e4194842514da 0x1d4c3c986fb0ef6 0x1f1c30389e50676)))) (q (q (q (w 0x1d142a789568f5f 0x181c3e387af0e8e 0x25c05080750852 0xdf414f8065069e) (w 0xec14e88a50362 0x1ef423181f511c2 0x7c177819517ba 0x181e136814d018e)) (q (w 0x1ebe3a187ed0d69 0x1c1454787ed0d65 0x20b435a47c7853e 0x1f6a40bc7430f16) (w 0x1e8c3d083290bc2 0x153c3da850f1896 0x7c1778b4903de 0x205c1348903053e))) (q (q (w 0x9b40cc87e10646 0xc8e063814d0c0e 0x63435b89e50d51 0xa6c1be834f0646) (w 0x1f84481829f08c6 0x31c13486070332 0x26e2191c26d029a 0x1c3c43684e30a12)) (q (w 0xa1c3c6878f0f16 0x12bc0e9801c88c7 0x2d6453341d3894e 0x2af2303c7990f26) (w 0x181c57287b50afa 0x3374143846303a6 0xa7c1b580cd06fa 0x654134890303be))))) (q (q (q (q (w 0x1f6e2de895088c7 0x1e3e3c6878f0f16 0x312c2a787a30651 0xb3c31a831c8653) (w 0x2ec430389c111a2 0x123c1cf83290f32 0x2cfc06a801d184e 0xc7662582ef0616)) (q (w 0xb2418380c90231 0x33740e9878f063a 0x81c101837d069e 0x118c0dc81f5143e) (w 0x53400f8269032a 0xc76191826d018e 0x32f20f7c1ef14e5 0x167c0f7818d0a16))) (q (q (w 0x205c14386070a9e 0xa7c16d837d168a 0x6643f0890303be 0x9a41368323063a) (w 0x1c12063c0c7029a 0x2cfc302830d03c2 0x12bc52a414d81ea 0x1b5c5ee814d0d96)) (q (w 0x19fc36486d10db6 0x168c29c86cf003e 0x1b1c08f86d50442 0x21a436b414d818e) (w 0x53434f84f706b2 0x31c363811f0daa 0x5e4521867a823f 0x6d412b862f02de)))) (q (q (q (w 0x2f7454980cd0562 0xa1c36b825f0daa 0x654575837d1832 0x1b1c00f867f04d2) (w 0x53608f898d018e 0x77e27b83591719 0x47c36c814d0d3e 0x1b5208fc0c70d8e)) (q (w 0x2f7424c8b790762 0x19fc13481950dae 0x31c08f86c7003e 0x1c0413086cc829b) (w 0x1ef414d829f06fa 0x1b543f08b791206 0xd6436b819910d2 0x9a40a6869f09ee))) (q (q (w 0x47c363801f0cfe 0x74c3da414d818e 0x9a436d883f0dae 0x53436c801f0cfe) (w 0x31e063811f0da6 0x145428f8be30d2d 0x1a64344832516e6 0x47e00f80c7064e)) (q (w 0x80413a80130069 0x180c0d781c90516 0x176c30786550b8e 0x177c25b84bd1246) (w 0x1a6408f86950a9e 0x1a2c34086910622 0xc845d382490d3a 0x7c0638327064a))))))) (q (q (q (q (q (q (w 0x23445e789528027 0xd62de89c10bd6 0x47e0d789531849 0xd4c3ec857d0069) (w 0x176c2a7855b023e 0x1a6444a84b7097a 0xc44009869b0b7a 0x1a7434586810d22)) (q (w 0xc941908ba70492 0x7c06383270d12 0xd600f869c8027 0xd940ca8b6b1005) (w 0x22ea063c789064e 0x19e4063814d996a 0x4c4108c190f36 0x1e6a0e4c035064e))) (q (q (w 0x238467041d3885e 0x654063837d0cf2 0x9a4193882106ca 0x7243cd814d0f12) (w 0x19e201ac013006a 0x224c60c8b691006 0x20843c486bd06ca 0x24a444940c7864e)) (q (w 0x31c3c486bd0393 0xd40c6869d064e 0xd6009801f04d2 0x200c1a4813f0d05) (w 0x6d2063c2bd16e2 0x2e9c59c8309005a 0x224c5ee8b691712 0x4f20f7c3650d26)))) (q (q (q (w 0x1dc237843f0886 0x16ac2d6801101f2 0xa7c51481850302 0x7845c4830901aa) (w 0x1a0419881ef036e 0x1a6c0ab868b0d26 0x7c0098365018e 0x13a4578868e81f3)) (q (w 0x16b4486843709c6 0x200c480829f0d2e 0x31c34d85bd01f2 0x7c34c801306ca) (w 0x2464241850e818f 0x9a415e8cd9114a 0x13dc66040f98026 0xd406381ef8cfa))) (q (q (w 0x9a40e440c7803e 0x72600f86930026 0x31e00f80c703de 0x13dc34781470cf9) (w 0xaf407c834909d2 0xc841928ba706c6 0x3e6009801f018e 0x240411a8a190d05)) (q (w 0xc043f9834883df 0x14744868b2109d2 0x1a6419881ef0d2e 0x8061ad89c083df) (w 0x47c0f7867d09ee 0x12f44c885db0ab6 0x22541d384a7096e 0xd407c869b0b7a))))) (q (q (q (q (w 0xc4434586810d22 0xc945d383630492 0x1a6400980c70642 0x294434d40f9803e) (w 0x1a542a7811f9262 0x2e9c1b1869901f2 0x31c1888321064a 0x31e00f80350026)) (q (w 0x7ac43f80271409 0x32a45d3868300da 0x311c4528143027e 0x62415e8cd90692) (w 0x2f6a07cccab06ca 0x2e241848803005a 0xd941be8bdd16d2 0x129c4c881ee83d7))) (q (q (w 0xc9444a83a7174e 0x16f40f583110642 0x62434980f90d36 0x2e9a07cccab06ca) (w 0xc441908325023e 0x3e434a854f0392 0x31c65583650d32 0xd4009801f04d2)) (q (w 0x1bcc5f38b52818f 0x25ec4528b3b034a 0x220a07cc2bd19b2 0x2f0208fc2330286) (w 0x1945fa41c99202 0x2ea45e0890d0286 0x151a0f5cb5118e2 0x7aa0f7c1e1041a)))) (q (q (q (w 0x9a4623836517ba 0xdf40e4851d03de 0xc9c4108365032a 0x15d45098b5283d7) (w 0x8fc570805f0af2 0x3064410881f1782 0x95e00980c7064e 0x2c12fc4f70d65)) (q (w 0x31c45d48bc1121a 0x13dc387426196a2 0x19cc3328677001e 0x66414d809c84db) (w 0x52c55d85110852 0x8cc441805100ae 0x95c623826104da 0x9a441080f903d6))) (q (q (w 0xd406383271832 0xc9c00980d70026 0x97c38740d7818e 0x208c6388ba90e0a) (w 0x97e3598c6c84af 0x2f0446789131005 0x2dc45a588a5040e 0x208415e89b712f6)) (q (w 0x6541be4261864e 0x8fc5e0426d86ca 0xdc62e431d964a 0x2f740e4806701e2) (w 0x664193882106ca 0x12bc23b89ba8393 0x19c3bc85ab094e 0xa6c5b48a8916a2)))))) (q (q (q (q (q (w 0xa7c0cc83271042 0xd045924323855e 0x724191837d06c6 0x7260cc8523064e) (w 0x2d445d48a670ef1 0x224c5ee8b691512 0xdf2194c2af053e 0xca412b832306c6)) (q (w 0x208448182af0392 0x720e4c199064e 0x2fbc25384af08ee 0x6640e4829d04da) (w 0x4c0638261064e 0x35e01a80d704d2 0x20840db88e10639 0x95e1b18cc88393))) (q (q (w 0x1484103890b119d 0x3e437989b71696 0x2dc441081a5103e 0x62419382bd12f6) (w 0xc9c60c81ea81f3 0x742a6856c83d7 0xa7401d80f5042a 0x207c6368b8903c2)) (q (w 0x20843598c111832 0xd407c818d03d6 0x35c0c4825704d2 0x3d600980c7064e) (w 0x142c2a789551125 0x19c63887790d66 0x95c48182af16aa 0x19e13480130312)))) (q (q (q (w 0x304435c834f12a1 0x724136837d0d6e 0x3d42918067053a 0x35c0c4818d01f2) (w 0x9a401a80c7064e 0x306440f40358026 0xa745b48a931206 0x95c5ca882106fa)) (q (w 0x19fc19386d10332 0x9a400f8013006a 0x7e4a187608027 0x54c19281b319f5) (w 0x2741e7803e806b 0x1f7c339403f812e 0x1052033c6630cf2 0x6745eb40c784ca))) (q (q (w 0x3d61b38ab081af 0x37a07cc293045d 0xa7465c40df85de 0x72605d8b3882a7) (w 0x19c20f5c00514b9 0x14b42c5422f8a5a 0x9960d0887884c3 0x56a177c18d118d)) (q (w 0x181c3c6415b831a 0xe3c4b7431d8f36 0xc8e55c845f08e6 0xca64af802b144d) (w 0x33a212dc25b1759 0x1b4a1adc30b0df2 0x37445743a78742 0xec61b68b2c81bb))))) (q (q (q (q (w 0xf3e1b183611659 0x10561b183611045 0x117e1b281470695 0xdf2231c36b06f9) (w 0x98c592446f853a 0x126614a83e288ef 0x1cea2b6c1e71641 0x2254593458b895e)) (q (w 0x8ec59246038bbe 0x237465e460786c6 0x5360a6879a8c5f 0xd3c1b0836316ad) (w 0x1b5c06e86b88cc7 0x307c3b346718d32 0x163e301858e8cf7 0x1b4a301c29907c5))) (q (q (w 0x1d0c34a86b501ba 0x19c43a346f98ebe 0x37436d46718ec6 0x1d9c34e874b0d7a) (w 0x1c0600983e281bb 0x1cee36b88150da5 0x2d442ed854f177d 0x153c588475f98e2)) (q (w 0x1fce14c87008fc3 0xc1c061895d0a7d 0xb6c50f82c9038a 0x22bc1b686b68593) (w 0x255a40ac7451752 0xdac35b48178836 0x205c3a28815115e 0x76439d853f030a)))) (q (q (q (w 0xc2c18480d5038a 0x1c9a164c54f0592 0x16a41848467038a 0x160c28b829f054a) (w 0x1d1c4e085eb0b02 0x1d545ac8793063a 0x1e3c16487990dfe 0x27ac2cc42c9869e)) (q (w 0x1e843d185db0b3e 0x6e460745818a9e 0x1cee22a84d88e4f 0x1c9a3c7c4a712b1) (w 0x1ed43694727864a 0xce23d0c6d70db6 0x9fa3d1c34f042e 0x12bc5964247848e))) (q (q (w 0x1f7c37c48158c56 0x1d8a06ec67101ba 0x1d2a338c79b095e 0xaec5c3458b8b16) (w 0x20fc25787a08df3 0x2f0240bc6db0db2 0xde41cd861b0472 0x2e457f461b86f6)) (q (w 0xaec410830b01fa 0xde41bd839b0c36 0x2e0c1be437b86ea 0x198a303c6070476) (w 0xdf414c8a2b03b2 0x148c1bd86070532 0x9e41a3437b8e02 0x8b45d642798612)))))))) (q (q (q (q (q (q (q (w 0x8b43af8b2c8c0f 0xddc192837117ca 0xdec331c3110642 0x2e45e0437b8e02) (w 0x2eba3afc3491006 0x7643af836106c6 0xaf43e1897b16e2 0xdc449888d88ebf)) (q (w 0x2f023afc2bd0ebe 0x2b2c1b9839b1592 0x1d7c1bd86f90c36 0x1d7c331437b8e02) (w 0xa545aa82788cc7 0xaec4f742798522 0x9e41be839b0c36 0x1c04331837a84f3))) (q (q (w 0xaec1578a8c86f7 0x186e0f3830915b2 0xdc45a6822d17c9 0x1a34298861b06ee) (w 0x1e821bdc70106f6 0x18ba30dcadb16ba 0x129c5f7462f8f62 0xc1c29f83970946)) (q (w 0x153c3178a2b038a 0x186c5a287af1692 0x1c0414f81970332 0xdec3f9837d0312) (w 0x2a141f68a728a7f 0x65c0cc861b0302 0xdec29f830b01aa 0xfb63f9837d0312)))) (q (q (q (w 0x6a407c87c71525 0x143a29fc2bf0566 0x3f405e80b91602 0x14fc18581990f62) (w 0xfb40cb8a2b03b2 0x1fcc1cd837d0312 0x33aa07ec70106f6 0x2f040408281174a)) (q (w 0x76429f80fd170e 0xfb40cb81991456 0x1fcc1be839b0312 0x2a4207ec37b0e02) (w 0xafc5c343ed86da 0xa044a38ac28a7f 0x14c5f9462f974a 0x198e04082810a26))) (q (q (w 0x2fbc1b6836b1995 0x2dbc33d468d895e 0x319418546f98a46 0x129c37c8bc101da) (w 0x318c49b869d14fe 0x714346874b102e 0xdd41bd87271816 0x1c0407e83730736)) (q (w 0xfb45f740ed803a 0x2f045ea853705d2 0x7641cd83750cc6 0x7425783731456) (w 0x1a360408a3a8cc7 0x1c0407e866301d9 0x14841598c928cc7 0x2f0407c868d0016))))) (q (q (q (q (w 0x318c49b869d0f7a 0x198c3c4874b0db6 0x740768a2b03b2 0x3f41b9839b06f6) (w 0xb6c1ad40ed8e02 0x2f041adc0f7170e 0xb2438046638d1a 0x1ed463842c986f6)) (q (w 0xb2237ccb51177e 0xdcc076839b0cc6 0xb261bd870101fa 0xa043cb82171805) (w 0x2d12331c0810d1a 0xa7c16d8b2d06da 0x1b6c3318bc1170e 0xb243cd87910f3a))) (q (q (w 0x28ac0ec839b06f6 0x1c0407e837301da 0x10a42bb8ca68593 0x14c01f809d0c0a) (w 0x3e4040862f0502 0x764164853f1782 0xe6c1ba80ed1456 0x3b638080fd06e6)) (q (w 0x26b43548bb30679 0x27421a839113c6 0x1740308053007a 0x75c14082171062) (w 0xdcc1a780f90102 0xb260c6818f06ea 0x75e0eb82b10df1 0x304435a87b50d71)))) (q (q (q (w 0xb245e081d706da 0xe6c40b818f031a 0x1c9c07680fd06e6 0x74257870106f6) (w 0x1af415883b083af 0x2f040c7818d0d3a 0x1e443ce8663102e 0xdec39381d70f36)) (q (w 0x1c0407e83730736 0x1b5a0ebc01d01da 0x12bc16486d311de 0xfb465642b1803a) (w 0x2f543de853705d2 0xac436d42e986e6 0x7641748bc10592 0xe6c1bd81d71456))) (q (q (w 0x3b438080fd06e6 0xfc5328b3e81db 0x2f04040828100a6 0x7641cd837506b6) (w 0x329a0ebc3731456 0x18145498a8f0dd2 0xa0410b8053007e 0x2f0407c80810c5e)) (q (w 0x28ac0ec81d70a7e 0xdcc1ba839b01da 0xdec38080fd069e 0x1c0414c8ad881db) (w 0xc442c740ed81da 0x3f607683270f62 0x265c18080f911b1 0xac61bb81d7806a)))))) (q (q (q (q (q (w 0x2dc5f08cad01b9 0x16dc229845b0182 0xafc3d88c8b0b76 0x1c0400e80fd0562) (w 0xc9c1bc831106f6 0x294206ec0ed06e2 0x1e9c3d5869b0a9e 0x2c9207ec58f097e)) (q (w 0xc4407e42b1834e 0x1c0207ec0ed064e 0x3f4076837703ae 0x16dc23d88a283af) (w 0x116423682bf01ee 0x37407e81d70593 0x19ea06ec0ed064e 0x2c7410b827f038a))) (q (q (w 0x1e743c887970a2e 0x8c448f857881fb 0x1e44291801d01fa 0xa0412c803e81fb) (w 0x63c2bb8774807f 0x28cc30d8457085e 0x3f407c867901ee 0xc8459683770e02)) (q (w 0x3b4193869d064a 0x29b207ec0dd0f36 0xfc03a81d7885e 0xd201fc791003a) (w 0x3f401f82c901f2 0x1c0406e879b165a 0xc9c1bc83770642 0x1c045ba80ed064a)))) (q (q (q (w 0x177201fc0ed06ee 0xc3c3d881eb0b76 0xc9c18882bf0592 0x2d34118851d132e) (w 0x15b41bb81e704fe 0x3b41928701007e 0x374041803481bb 0x8c428e8283132e)) (q (w 0xddc0f3827f169a 0xc94380803f0ada 0x2c743cb403581da 0x85c11880350f36) (w 0x15b413f8515169a 0xddc380803f03ce 0x26a01ac0ed064a 0x254a01fc09f02ce))) (q (q (w 0x2aca06ec6fb0ea6 0xaec0d340ed885e 0x46207cc34b0692 0x304a07ec0c90326) (w 0x64c0b74167847a 0xafe45d879a83cf 0xb260d081a30b5d 0x2dba174c93f0da9)) (q (w 0x1bca180c23d1706 0xc9e0d581b50352 0x143a07cc9e701f1 0x3042dc435b895e) (w 0x11e44734379817e 0xe6e57786d486f7 0x15521d8c88709f9 0x171428688b307ee))))) (q (q (q (q (w 0x13a42ee85df0b8e 0xfde2218c7c87db 0xa0c142820b0c0d 0xca600283288417) (w 0x110e004814b14b1 0x2742229c3eb09b1 0x115c42c446d9902 0x114e229889c897f)) (q (w 0x250206fc0df17f5 0x14fe44388bf10ea 0x152206ec57d01b9 0x114444e45558052) (w 0x6cc158456d871e 0x6940d88b208563 0xac60d582b08c0b 0x342303c3c30935))) (q (q (w 0xb8c069461b816e 0x128a317c11b0242 0x1b32331c02b004e 0xcd443442e985d2) (w 0x19ee2be856915de 0x1ba63b88bb70dad 0x13f237cc7f91269 0xec2380c3890716)) (q (w 0xec638c851f0822 0x237a38cc07f07c5 0x19ea393c0050176 0x4bc37c467b87be) (w 0x19ec374412f86b2 0x61c03f82288cf7 0x2bc0548623067e 0xf641ab84490c96)))) (q (q (q (w 0x33d45ff84b707c2 0x243c49e8139114e 0x1dec3c987970daa 0x168c2428c410cf6) (w 0x174c4ab43d989c6 0x19ee217890f121a 0x1ba63b887750ede 0x203a1ecc4e307b2)) (q (w 0x12dc44d83a503a2 0x1afc36288ef127a 0x4ec36b86cf0da6 0x10dc67a84d1099e) (w 0x1c04271803511ce 0x1b6a09dc3d90762 0x4ec473843719ea 0xf641d8870109c6))) (q (q (w 0x17b416985da8277 0x14f40fb89df12a6 0x12dc37586110a36 0x23bc45e893d0b3e) (w 0x168c2718923085e 0x1bb43b4874f0ac6 0xf641d8876d0a9e 0x4ee09d87750ee2)) (q (w 0x1b5a0fbc18f1175 0x243c3b846f9959e 0x1d4e2be885e8e9f 0x61a3afc42f0ee1) (w 0xf8420c83ed1072 0x2ffc453835306ae 0x1d543c687330272 0x1b5c3cd877f0dfe))))))) (q (q (q (q (q (q (w 0xd43a7850d121e 0x63c36b43ed894e 0x4ec1d883ec8e9f 0x228209dc3d909c6) (w 0xeac44243d987be 0x1e5c46986968757 0x2ab428743ed927e 0x6ec299898a8f43)) (q (w 0x2ec2dc47a78a62 0x1b5a3d7c49f145a 0x32543be47bd885e 0xaf436f47c39032) (w 0x16ec48242bd9172 0x1b7e1ef890d127e 0x1cdc0c5c12d0315 0x1f1e34e86bd0db6))) (q (q (w 0x1c123f9c07f1099 0x2b423fcc2b7045a 0x20944eb481797d6 0x207e06d8a709033) (w 0x1fe61a587f90691 0x21ea410c1e91405 0x12dc22448278fa6 0x19403682448893)) (q (w 0x20e621b84ce905b 0x26c402e813f034d 0x24fc3a2484396da 0x4fc0d5484989c6) (w 0x219e45d879290bf 0x1f4243ac03b0245 0x49426847d1875e 0xebc0f4854a90f3)))) (q (q (q (w 0x4fc0d3834690ff 0x209440c88858fa6 0x20960a1885e9033 0x21ea42fc40b1655) (w 0x224656888170012 0x209c442c1431109 0x1d1436f8746904f 0x1b9c02082268dbf)) (q (w 0x21fc33484590c46 0x70c1268887117e 0x21a445085690a2a 0x1d143a383df0afa) (w 0x9a429c85a309c6 0xd242d8895e844f 0x824108837d02ba 0x21fc2a48561052a))) (q (q (w 0xd9440c83af03d2 0xa741364227844e 0x22464488623865a 0x224423c86230991) (w 0x188e1b283490b62 0x22460c4819507d9 0x33141968c8f04d9 0x209c1a58053141e)) (q (w 0xd944428349056e 0x221c45f84371122 0x210c44284e30c46 0x1f0c5d6462386ca) (w 0xd2c11984e30c46 0x22141a482b7104e 0x1c0411386df06ca 0x89e27f84e30276))))) (q (q (q (q (w 0x129423c80f30991 0x138c43c462391f6 0x1c041d78623086e 0xd242d887b88f87) (w 0x4ec36f83650f86 0x1c041d7862309c6 0x188c23984fd0722 0x89c1d784ff0e02)) (q (w 0x9b2113c4e30dd2 0x6241f646df865a 0xadc54686df198a 0x134409283490ff2) (w 0x213439843ed86ca 0x85c49f807f0f16 0xf8c26881250696 0xd941f682bd05d2))) (q (q (w 0x212427e83910826 0x10dc27f813b09c6 0x148444388bf08b2 0x89e27186e9044e) (w 0x276a15ec239034d 0x167c2ab860f0b0e 0x12dc25e89230b32 0x1ce439f8723121e)) (q (w 0x1d1c2a7842f04d2 0x14fc3a18515006a 0x89c27187010762 0xba609d874b0e82) (w 0x19021bdc47306f5 0x27542c084b70512 0xfd43a3842f121e 0x1c8c49e837b09fa)))) (q (q (q (w 0x1c041d887430026 0x1ce43a582e907c6 0x4ec27186e50e7e 0x101440342e9844e) (w 0x243c3cd43ed8822 0x9424b81188c83 0x16dc31184c90fae 0x2214268843711ce)) (q (w 0xd24092815d02c6 0x5761bd836509c6 0x132401281950131 0x16c4473895f0c46) (w 0x104c205837b0a7e 0x5741b289010fa6 0xec4380837b09fa 0x57627f82e9044e))) (q (q (w 0x58e1c8839309f9 0xba6239847f17d1 0x1cca0aec16302b9 0x1b5a0b1c78d039e) (w 0xe463c687330fe6 0x85c0e78c890d99 0x10141f685750e26 0x1db41bd84fd0822)) (q (w 0x1cf411387010762 0xe4e0ae87290276 0x13f41f680130e25 0x57439e839305d2) (w 0x5ba09dc13b044e 0x2bb436a415d820a 0x6a40138284844f 0xf8a174c2bb060e)))))) (q (q (q (q (q (w 0x37c36243938502 0xe8424840df9772 0xfb601481f08763 0x1b62194c0270651) (w 0x139c288440580fe 0x100c21a44138856 0x303402585fe886b 0x20da24bc5110846)) (q (w 0x9c2264c467015a 0x21dc51944fd83f2 0x12bc28644ff800a 0x59443088228a7f) (w 0x61a311c36d06d6 0x1b6406a86e980fe 0xa744114713824a 0x414066809717ba))) (q (q (w 0x1c4c38f47398206 0x17602b805d1116 0x48c389c32b1045 0x5e43d2829b053a) (w 0x1e1439c8099012e 0xb2c5ef82ec8f87 0x129c4888773028e 0x1e64411832b0246)) (q (w 0x57c0368623053a 0xcb438947f38d76 0x1b43f9837d0e27 0x3c401086230f86) (w 0x2e402e8665004e 0x1dca02ec6bb0d36 0x11c4078c4db122e 0x48c25383cb098e)))) (q (q (q (w 0x84079809f0852 0x10a425380f08c47 0x199404f8123017a 0x5b441186230076) (w 0x1941be836b02d2 0x264a078c06d0e26 0x1c84416856300fe 0x173417680bb0596)) (q (w 0x129c23c87b30eca 0xdac5848013116a 0x1c7c3cc8823019a 0xa1c14c829d011e) (w 0x1b4037871301e2 0x4e35d86d90f0a 0xdac411829d18a9 0x4c39c816f06da))) (q (q (w 0x1e9409140138d76 0x1d4c3b940f182e2 0x1c7c2ba84dd0f2a 0x16402d87991052) (w 0x2c417386650102 0x9c3c280a101e2 0x1dcc09c81868163 0x5b433280bd09b6)) (q (w 0x208c01d80b1009e 0x224c1be874906d6 0x1c4c013807501aa 0x208c06689d8809f) (w 0x13e0278089053a 0x1b41b6815d17b9 0x1aec02e8013009e 0x1b640c7818d0d36))))) (q (q (q (q (w 0x14fc3b240138312 0x10a420583950fba 0x1204088879d0142 0x2f740ba816f09c6) (w 0x1e1414d806d06da 0x1e644888772809f 0x129c1e587bb135a 0xa7401d81210142)) (q (w 0x1e1406780cd1046 0x333202ec04f0e26 0x17408c816f0076 0x208a02ec04f0e26) (w 0x3340b480b188de 0x118c411415d8e26 0x57408c803b011e 0x1aec027871300ba))) (q (q (w 0x4c0c486d9031a 0xdf40478118809f 0x2cba02ec16502be 0xec253882306d6) (w 0x1c4c3cc8119023a 0x58406680b082bb 0x176389805d02ba 0x15242578b270bbd)) (q (w 0x198c01580290eca 0x28402b83f10cca 0x4440648115012e 0x2c63ce87990622) (w 0x57608d87a50141 0x1d94231c4af121d 0x2a6c0ae8117093e 0x1e74058817909c6)))) (q (q (q (w 0x1b41b68bdd0f32 0x1e1402e81b70536 0x2c6563882280bb 0x6240c6805d0d75) (w 0x4e36c804f0026 0x13e34d818f0db1 0x2440bc40138026 0x11be2ac8b7c80bb)) (q (w 0x282311c009163d 0x1582332c1710226 0x43c06847398372 0x5dc0ba847d05ba) (w 0x241a5834900a6 0x88419f40d18286 0x5de041820a821f 0x82e15d80b90699))) (q (q (w 0x11f60a480bd1571 0xc2c0f282bb0349 0x1c5944753861a 0x2a944ce47c38016) (w 0x91403084428fe7 0x10fc24842438486 0x4be278812e8887 0x13b426a83e5189d)) (q (w 0x24fc1d1839909de 0x16a21f2c3df0d82 0x15aa276c52f0a52 0xf922d4c19f0346) (w 0x10fc36084ed06fe 0x12421f2c3df0b52 0x13b626a8187083a 0x27c0af80270235))))))))) (q (q (q (q (q (q (q (q (w 0xd2a0afc0370142 0xa4454a46c186ca 0x1522403c22d06c6 0xa141068075123a) (w 0x9fa106c1dd142e 0xd1a1f6c28107da 0x7ca2a4c2b706c2 0x30c16341f38052)) (q (w 0x20b62538a72904f 0x15a2421c3d70845 0x394093484987be 0x1172093c183030a) (w 0x135e23984d70182 0x2cc2430c4a711b9 0x1ca43988877887e 0x1b5443b86d8910b))) (q (q (w 0x12b432548778d9a 0xb84185488b8952 0x7643c08b5518e2 0x79407c430b86c6) (w 0x50c33940f98616 0xc2c5d54891827e 0x19cc02b8b7e914b 0x22960f280f9114a)) (q (w 0x31c440083210ea5 0x7643c088a516aa 0xc3407cc0f90616 0x2a9c12e8c708617) (w 0x2e02170c2e104fe 0x5da186c0f90472 0x1e0418582af01f2 0xc3c18682bb0ce6)))) (q (q (q (w 0xc9463840f981f2 0xb841a341778642 0xc141818177045a 0xabe184817781f2) (w 0x1e0442d83610f85 0x7640f2867300ae 0x3e4105834d055e 0xa1404082e883b3)) (q (w 0x76607c81d9060e 0xc1c142805705d1 0x3e40ec83470696 0xd8440e87c281f3) (w 0x76607c822d0f02 0xd040ec827b0611 0x1e0413c80f902ee 0x4c4e140f982ee))) (q (q (w 0x1d1a0bbc7350db2 0xcfa0ecc7710272 0x119422541e58552 0x2ae2105c48f0922) (w 0x9e6004814911ee 0x2b9a13dc07f113d 0x80c3df42af8326 0x21c2170c23b0502)) (q (w 0xba608c811d07a6 0x172181c13f02dd 0x664050405d812a 0x1b4c0c78694812b) (w 0x1b544d086d6860b 0x143c587848c860f 0xc2e1d084428613 0x1232039c40900e5))))) (q (q (q (q (w 0x1dc2186c8db101a 0x28c2187c6b905de 0xf3421a432195ee 0xf4e11d8572864b) (w 0x206a21ac4af11b5 0x1662221c07503ba 0x4823a9c3b70776 0x14d412d47bf908a)) (q (w 0x115463d852084b7 0xcb41be47c3946a 0x240f54801853a 0x20060cc880083d7) (w 0x11f21d5c3890755 0xe2c1bd447d8012 0x1c9e061872686f7 0x13220afc19302bd))) (q (q (w 0xe0c1fb44c98706 0xfde11d82808707 0x13fa1c6c38d0755 0xcac00343ab81ee) (w 0x3a41d844ff865a 0x20361ab8a2e8763 0x169e26a85a71155 0x249240dc8d30db5)) (q (w 0x2e0c140481d8b22 0x1a3c06d8728908b 0x544028817890b7 0x66408e415182aa) (w 0x1a3c0c787a090e3 0x8c41f647a18d9a 0x116416085b88463 0x229e02b8154914b)))) (q (q (q (w 0xab245cc17b0845 0x1ea42ed48c7859e 0x2d7c36d47a98bba 0x11ec2e848cf8da6) (w 0x236645486b891af 0x1b343638c6f172d 0x238607780fc91bf 0x31247bc07f0dad)) (q (w 0x5440b940c581de 0x240e037817482a3 0x241626e8a5b09c1 0x96e2b8825b0af1) (w 0x12ec26083191679 0x1cbc07486d28977 0x15e639f85fa8983 0x1d1a2fdc3ef0e29))) (q (q (w 0x6ac2dc4715885e 0x127c26d8a290172 0x1cec22a88fb07de 0xfe41c089849217) (w 0xe842604911883e 0x3032245c48d0916 0x244e2878513085a 0xa4e14982971525)) (q (w 0x1b6214bcb951001 0xc4456988951032 0x32b436d837d15b6 0xa4e14b82930312) (w 0xa4a48bc3651959 0x1f7c36d42938372 0xdf456d83110dae 0x246636989170312)))))) (q (q (q (q (q (w 0xd41be80f5065d 0x24644108ac90cbe 0xa6448b82930312 0xcac54c4293995a) (w 0xd8c549491786fa 0xa6414b891706c2 0xc0a149c1890526 0xdc4da42978192)) (q (w 0xb2a48bc0830607 0x145c47449198176 0xb8c08d48e98742 0x2ef4354491f8242) (w 0x317c39446a9825a 0x82610483e2924b 0x24a635c8cb30d79 0x1dbc3ac88e90ed9))) (q (q (w 0xd435347598eea 0x21ac09d48e9862e 0x24de0028ab69263 0xde2474c8e90cf9) (w 0x130c24f49438a3e 0x288c2c64947889e 0x252628f83a915f2 0x113c23a8a011799)) (q (w 0x1d1428b874292ab 0x25be55f873092bb 0x22fa4bdc2210f81 0x1884115498d9112) (w 0x257e22a895e8457 0x31a24c8c7d313d9 0x33d41af499386c2 0x1834325863b087a)))) (q (q (q (w 0xb4c2c2831512ca 0x27044b585db04a6 0x2be41ca443d8b7a 0x13a429f4997940e) (w 0x233e41f88ce933f 0x1c4133841102e9 0x99e45c84d280e3 0x2aea208c42f0d71)) (q (w 0x1ada45cc4e309ba 0x255c143857b0fc6 0x2696217859f117a 0x137443682870c45) (w 0x153c33783d707ce 0x10bc02086bd134a 0x1a7c3f58a709363 0x190c32989b107c6))) (q (q (w 0x13d427984af0dd6 0x22b427184e91576 0x1a8435885110a26 0x1a9c02086bd0d56) (w 0x15d24dbc035085e 0x1aa411f8063018e 0x1a7c02086b707ce 0x1c82031c12507ae)) (q (w 0x1aa402c834d0b62 0xf9c031849b10aa 0x19ec00e84a70d6e 0x49445c853f121e) (w 0x1a8432987eb030e 0x10400486bd0d56 0x10bc53e83970d4e 0x1a7c03f889f07ae))))) (q (q (q (q (w 0x12dc4874063806a 0x25f43a9465389e6 0x1aa649e84bd0ab2 0x1aac35880630dd5) (w 0x1a7c53e86a90ca6 0x248a031c6bd085e 0x18c1fc83fb142a 0x1af434f807f113e)) (q (w 0x8343284063885e 0x8f418087e3059a 0x285435b857b13ea 0x10bc35586a10cf6) (w 0x26942a786b50ca6 0x83635e80630d4a 0x161c4ef89650bb9 0x2c04611869e87f7))) (q (q (w 0xfec2ce82870c46 0x191432786571362 0x13d460685070c1e 0x83427184e91576) (w 0x1a944d285590ab6 0x1ac44db865300c6 0x1a9c35e86ab0d42 0x72031c42f006a)) (q (w 0x18c35c420d893e 0xde422d898c80c7 0x12bc53b869e87f7 0x10dc35e80350d4e) (w 0x267a322c4590d5a 0x1af455d84af19aa 0xfec2dd86b90d5e 0x16cc2e889550d5a)))) (q (q (q (w 0x1432285b90572 0x33cc47d45b380c6 0x193e0168a568c8b 0x194652781e91841) (w 0x195e2a382111641 0xd146718889131d 0x1bcc59286af0586 0x1ab40dc81b7133e)) (q (w 0xc41d783ad1642 0xd420886bd0d66 0xc603185b30cee 0x18bc34f81890bed) (w 0x7143568b9f0cfa 0x11b42a5838b1492 0x255c35b80310f72 0x1ae435e86b30a9a))) (q (q (w 0x194435284110c9e 0x1a9c03185b30cee 0x16cc33b88e5006a 0x3a434f403180c6) (w 0x1a9c35e84af091e 0x18bc55543ad806a 0x2aec288890f0312 0x19143ea849308aa)) (q (w 0x1ae41d6801d0822 0x16cc33b802f072e 0x22c433e402f80c6 0x1ae435e80f311d2) (w 0x11b621a86bc875b 0x35423683ad0039 0x2aec28643ad8066 0x128c4af846d894e))))))) (q (q (q (q (q (q (w 0xbc1d680270822 0x16cc33b80310d6a 0x1a8c49443ad80c6 0x1ae435a854f0a7e) (w 0x10bc249c6bd095e 0xc435c83ad0d5a 0x128c22a846c875b 0x10bc249801d0c8a)) (q (w 0xc401783ad005a 0x1ae403185b30cee 0x128c25388ee805b 0x152c35a8493003a) (w 0x940118021085e 0x16cc33b86b9005a 0x1582011c0630d7a 0x2d7a012c3d50426))) (q (q (w 0x192c4ef858712ca 0x12f449185990aae 0x1ad42a788ef0ca6 0x1aac35086b10a3e) (w 0x1a9c01185150d7a 0x322a016c42f006a 0x259430086ad0b8e 0x159c1eb824b0e76)) (q (w 0x138c55d8c0d1142 0x255c33d81fd0ab2 0xb435b857d10da 0x1ac401a86a7085e) (w 0x145435e86ab0d42 0x832011c6b90046 0x19da016c4a7095e 0x17a2017c0ef01e6)))) (q (q (q (w 0x1a7c2bb843d0b26 0xd43538c111576 0x19dc22b86af0d72 0x1af435586a10d62) (w 0xc603180230d76 0x83628884f51309 0x1aac35889570aee 0x1ae435e854f085e)) (q (w 0xe5c018871b0d6a 0x74017802d0946 0x12bc55584b7097a 0xc625386bd00c6) (w 0x16b4168896d12a5 0x127c21b89c112d6 0x142c283801d005e 0x1ae425784b7097a))) (q (q (w 0x1aac3508aab1822 0x1af401186bb00c6 0x17ca017c031094e 0x25e44b24031886e) (w 0x243c3298c0d13ea 0x17642ac8313085e 0x14342c9896a80c7 0x93c208859c8427)) (q (w 0x30344fa89650bd6 0x17642ac821309e6 0x304435c88950626 0x1aec01780350d4e) (w 0x1a8435886bd0046 0x84c2ec40238d56 0xb4623b8572805f 0x1f343e08b331835))))) (q (q (q (q (w 0x21340e143ad8442 0x17e40d786111666 0x2f8c1d682890516 0x14942db43ad8442) (w 0x63436943d59396 0x10f630388e68823 0x11b61b5836d0019 0x2a2c42285490a45)) (q (w 0x1bea1fbc23b07ee 0x11de0cf81a31156 0x182a249c0810cf1 0x15940cf804d1302) (w 0x184430e81c30ace 0x153c14686250c52 0x255c12781fd0a56 0x159a026c57d10da))) (q (q (w 0x2d9a2a5c19f0346 0xa6459a456183d2 0x2fdc2918b9b082a 0x195c016858e8acb) (w 0x25140f6879d0a3a 0xd41888713065a 0x7b412b80b083db 0x7dc3cc40b18332)) (q (w 0x208c14e88931602 0x36c3ae869b04ae 0x7b601a87350d36 0x1a6c06d8a710e3d) (w 0x7b40c480350e6a 0xad406180b50162 0xa7c00280bf0176 0x4c53840b18db2)))) (q (q (q (w 0x1b6401a873501b6 0x204439041ed8e3e 0x1a6c0cc837d050e 0x1c7436c871f03da) (w 0xd405882c705b2 0x1c7c0098c168163 0x22da058c0b10db2 0x34a0f6c71f0026)) (q (w 0x1ecc261888f08ae 0x1d9406a81210232 0x4c3c28177030a 0xec4188ac100ea) (w 0xdc41b9812d0ee6 0xd8c20a836106ea 0x20241a4834d0d76 0x2c401a81ed024a))) (q (q (w 0x1f9439a40b18db2 0x2c436c869b006a 0x1c7c20280b1009e 0x2c60a38808809f) (w 0x11ac1fc83b90dd5 0x29cc44f88bb14fa 0x1c443cc807f085e 0x4c0c280e50306)) (q (w 0x1d5c38186d900fe 0x1d2401a87350f06 0x227a027c71f009e 0x1352069c4e312d2) (w 0x5de09981810152 0x13820f6c1930cc9 0x26a0fbcc5b1086 0x26e1f984090806)))))) (q (q (q (q (q (w 0x13b21b8c4b51195 0x123a1bac44101c6 0xfce28981850836 0x2542202c1c30ad5) (w 0x255c3ce85d3009a 0x144c02782690f2a 0xd4c3a4404d8026 0xd3c1278b35035e)) (q (w 0x1c0c0fe85950bd6 0x1e72204c04f0f06 0x1d245e982a113ea 0x161c01a85650e6a) (w 0x1d5c381859d0bce 0x10562b1804f04d2 0x105420485d30f39 0x1884026851308d6))) (q (q (w 0x4c288875711a2 0xa845e944098f06 0xd42b287350e92 0x10562b1804f04d2) (w 0x1054300896d0f39 0x167c2f382510bc2 0x303431084090b32 0x1e0c3ab870311a2)) (q (w 0x13602680130a22 0x144c02684bd0f39 0x208a026c7990026 0xa4414a879919a6) (w 0xa1c02787570e06 0x144c026851108d6 0x1e62009c79d0026 0x82a009c013085e)))) (q (q (q (w 0x115448a404d8cc2 0x2702128c013009f 0x145c1ec440986b2 0x142c562841e87b3) (w 0xe8446d8491095a 0x139427386ea882b 0x139c215850c896b 0x139611088f28987)) (q (w 0x2132276c89f0d31 0x1fc17f8187066e 0x15041cb84a501aa 0x145428f8695039e) (w 0x1a2434380051472 0x1fc276454188aa 0x1a0c0a0886b07ae 0xeb2276c0350a82))) (q (q (w 0x139415482a1054e 0xeb651a80128543 0x26f413dc3d704f5 0x150634285ab0a2a) (w 0x624654832f06f9 0x9ec2ba432f806a 0x1a1412082a10d2e 0x1a2414c8145018e)) (q (w 0x2c41be88b502f2 0x6f416f82e505d6 0x1a1c348868b0d02 0x2b42120c699006a) (w 0x9ee22a899b08f6 0xd412085cf0ba2 0x173a120c1890cfe 0x9041b5871704f6))))) (q (q (q (q (w 0x17ec2764241806a 0xa64342890d0d2e 0x173416f837d0162 0x149434c85d10fae) (w 0x16ec12084e309f2 0x205a120c1890cfe 0xd422a85b711ea 0x115c451427b89c6)) (q (w 0x1d7216fc9190596 0x32c5bb82ed01aa 0x32e27d869308ae 0xb7c065894f15a1) (w 0x4c27c86890552 0x32e34384e311ea 0xd2414f894f102d 0x16f447a80cb028e))) (q (q (w 0x1a7434c827b0026 0x2852065c4e3006a 0x142c28384b713ea 0x9ee2de88950bb6) (w 0xd7c19882a90a81 0x94c56e860d0c76 0x24344e085e90d2e 0x1a1c0ab86910d02)) (q (w 0xa6430a85bd006a 0xc4418a837d050e 0x1a64345868104f6 0x4c01a86870312) (w 0x1a14276889c85bf 0xdf40bc829900de 0x2bc43f4814505ba 0x11544cd84db0b6e)))) (q (q (q (w 0xd434e80cb05be 0xb340c482410cfe 0x266c57887e88197 0x27c4af80fa85bf) (w 0x13ec5bb87a503d6 0x11542db881705be 0x25c42a341eb8d26 0x16f413d87a90546)) (q (w 0x84410781eb0026 0xa741be8311040a 0x1a64065869d065e 0xd4343868b0d02) (w 0x32e12081890cfe 0xf5427d80bb16ed 0xd3c22a804f0b6e 0x16b40928b0e809f))) (q (q (w 0x16f4154885d1382 0x1a2434e804f0026 0x904065834f06ca 0x32b401a86870d26) (w 0x35424e8a7c809f 0x243c0c38437094e 0x19fc03f842f09a2 0x19fc027868f0272)) (q (w 0x2ffc00940cb8d32 0x90609c885d03d7 0x1ea4146854f0bc5 0x182455186270d2a) (w 0x7d4108820515c6 0xc4434286910d02 0xa344628ba6851b 0xc44417827b0026)))))))) (q (q (q (q (q (q (w 0xd3c1ab835306fa 0x13a426884370482 0x1a0434282990d32 0x19fc09c83310d16) (w 0x1a1c34e804f0d1e 0x32a120c189006a 0x13c347824109d2 0x90621f801c8197)) (q (w 0x4a146c003147d 0x99419c42df8b72 0xd44152833a85d7 0x7c41018ac8854b) (w 0x7c600188811702 0x80e3cb8ab50ee9 0x1f4c1a58ad5079d 0x1c720f8c34d03e2))) (q (q (w 0xcbe00281f1006a 0xd2a1a8c86f0509 0x286433c432f865e 0x1b0435e43d5865e) (w 0x1e6a24ec6db1152 0x2ae43ba43d987b2 0x19e40618797093a 0x26bc25f449d865e)) (q (w 0x1d421383a10ece 0x15ec1318b2d05c2 0x2b3450583d307ae 0x7c42918791093a) (w 0xd3c1978679056a 0x2fdc3cb426387aa 0x4c291877507b2 0x2282170c1f10f22)))) (q (q (q (w 0x10dc3cd886909be 0x59c3cb85170b5e 0x98c1a5834f05c2 0x148c0098791053e) (w 0xd2a0b3c34d03e2 0x59a0f8c23b079e 0x7c611d81f1171e 0x4fc35e818d0305)) (q (w 0x49403a80830cf2 0x7c60f886db00ae 0x3a435e818d0309 0x115c06187671012) (w 0x2ae401a87370292 0x1b6c03a81490012 0x20c249426383e2 0x2734009426384c6))) (q (q (w 0x1d40e9820285c3 0x143a0e9c1f104c6 0x24dc00941f188ca 0x11d438b8a0e84c7) (w 0xcbe16083790b6a 0xf3e19d85a509a1 0x1d1a133c3df04cd 0xbfa1eac7451812)) (q (w 0x17a21ecc1a1033a 0xdd223ac4ef0b0a 0xd9c5a943758266 0xaa413782fe86cf) (w 0x1154009426f83ca 0xace159801288ab 0x4a15bc2b70025 0x172c00942b98572))))) (q (q (q (q (w 0x12762da80128927 0x4a25fc5b70025 0x168c2e644df8a3e 0x13be3e9801289db) (w 0x4a28ec5a30a39 0x168c163451f8b62 0x11862d18460858f 0x4a227c44f0025)) (q (w 0x116c009445188a2 0x116622c801288b7 0xb12165c5a30595 0xb0400942c58b46) (w 0x150643580128583 0x4a291c5a30a45 0x22fc00945479112 0x163e48380128acb))) (q (q (w 0x4a2c9c5a312e5 0x21940094595910e 0x16c63fb80128b4b 0x4a2d9c9e10025) (w 0x266c00945b5940e 0x16e651c80128b6f 0x1c822e5ca370025 0x269c00945cd8b46)) (q (w 0x17862d18a9a8b9f 0x4a2f1ca0f0025 0x1bcc00945e7953a 0x181e5b180128bef) (w 0x2d3a304cb610025 0x168c5ac460b8b46 0x18462d18b508c1b 0x4a30aca2d0025)))) (q (q (q (w 0x24d40094627974a 0x18be5e280128c53 0x4a31dc9f10025 0x338c00946659442) (w 0xc762d1831c8cef 0x4a194c5a30651 0xde40094327864e 0x4ee09d801286f3)) (q (w 0x4a33cc8190025 0x15b4009467d8f5e 0x1a0e39d80128adb 0x4a342c7f90025) (w 0x168c121412f825e 0xc8e2d183228487 0x1fca345c74d0025 0x168c4ce46938b46))) (q (q (w 0x1a9640580128d37 0x21da355caa30025 0x168c18646ad8b46 0x1aee2d18bde861b) (w 0x4a36cc5a3139d 0x184c00946f38f86 0x1c0e2d189048c27 0x4a389c8df0025)) (q (w 0x24c400947179216 0x17ee2fd80128e3b 0x4a38fc8a50025 0x264c00947219292) (w 0x15262a480128e6b 0x4a39dc9430025 0x26440094749932e 0x1d5e4aa80128e9b)))))) (q (q (q (q (q (w 0x4a280c5010025 0x168c4134765928e 0x191632280128b47 0x4a1fdc3fb0025) (w 0x3004009476792be 0x4e19780128ee7 0xd2a197c3df0b4d 0x2bba2d3c5e3057a)) (q (w 0x115455c478389e2 0x1e5628b85668f0b 0x1e664248bb50acd 0x5d23cec4af0ee9) (w 0x1d1a0aac0b302aa 0x63436a47a994e6 0xaa408747af8d6e 0x1f0e43086a68f73))) (q (q (w 0x1f0c3e9c18d0d89 0x13dc20447c38d4e 0x84c2718af08813 0x17cc39985d9086e) (w 0x1cdc058829f16b6 0xba3e1c7c3094e 0x129c39984e916b6 0xbe3e187290e6e)) (q (w 0x7fc1ab83530c61 0x2d6c44a89c10bb2 0x1cdc25386e10e56 0x138c3e1c50f031e) (w 0xbc39186c5094e 0x1f0e25387c28fab 0xd5c2f585870e65 0x144c1df864b0c02)))) (q (q (q (w 0x1b84395818f0632 0x129c2ec81ff0e4a 0x195431b81ac8633 0x1ccc3da85590c96) (w 0x13cc2ec81ff0632 0x1f0c5ad889509ea 0x129c39286e10e56 0xbc39186c50e6e)) (q (w 0x6b63e986a6805f 0x7fe1c7848105d1 0x1ccc3858c371605 0x129c3d9801d0532) (w 0xa1c0c4872d0246 0x12060668b068633 0x26404f806f0632 0xdf218cc1ad0312))) (q (q (w 0x18060d6818902d2 0x1ca41be8165168d 0x1cdc1ca899f08e2 0x48c3d983cb003a) (w 0x10a40c4872d0c02 0x24604881ad081e 0x174207c36b160d 0x62439681230f4a)) (q (w 0x24404b8481035a 0x1760d681890632 0x1ca421b8cf10e61 0x157c34184a50b66) (w 0xf3419289c9005e 0xac01382150242 0x6b4508872d0052 0x18a2014c18906fa))))) (q (q (q (w 0x1ca427481391382 0xa4371805b09ba 0x58439189cb0e6e 0xdf4449834f02d6) (w 0x23406780c90d8a 0xa60c481ad00ba 0x15c05c80270dc5 0xa407881190057)) (q (w 0x6b40c4872d0122 0x103c0f3402980ba 0x2360d681890142 0x1ca4362802f03d5) (w 0xd3c0b6872309b6 0x234044837d1126 0x6b437180bd0172 0x46401381230052))) (w 0x44c05d0312 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(9,124257364500594),(14,1753174),(15,1053959970750283865),(17,1277980),(18,1908873),(20,63173163296422753441595425),(21,819740354467192886),(22,115458788237401),(23,119309226369078),(24,116006597845042),(26,183),(31,7674696811760306995336),(38,123314639863712781514752018),(39,986406526094942232),(46,55617303006244589753778209),(49,2454458798286810478802465016176674),(51,8486159875327285461048),(56,507612242114560930430376452250),(57,111611974221965),(68,455616946227182701965730037793),(74,936845489785110664),(77,8633990553986980200584),(88,120409074057373),(89,8117414157133615882380),(98,64987511238522682488291475),(99,1941645),(101,968357486728060952),(104,8117544776917985763467),(105,986372988373540878),(107,1819518574713471015),(108,1058470170803527819),(110,70726329902555008782991400),(111,117659959230487),(117,118477903405421912725274630),(118,62129588363334),(120,37887237359087562859652910133361606792),(122,102816485187731),(124,102816619552880),(126,6789108968389319221384),(135,481917599077490714),(143,102815948316811),(147,1012654901440759694338514198542),(148,990912328102273181),(151,62678270173213),(157,121510666362994),(158,1825580289944514897476308764278790),(166,10469965856),(168,544759510679549847462585991314),(169,12081045616),(170,544759510679549847462585925770),(173,284756435538732513787516280861),(174,4624936612328584705021965742735496),(175,65289668897444495090720903),(177,1035927977369919527),(179,8486344543255389225080),(187,409868250168680467),(197,409857804741091353),(200,85772108431393),(205,80273610948643),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(214,100066027552801),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(228,103366643605651),(233,102816082419832),(234,10847144907794660253702),(235,62129319895054),(236,981886980864598043),(239,63225878265885),(242,517946396431958042),(243,6936682921528952782988),(245,513460389326315551),(246,544759209185919669107931947148),(247,1040455771018895529),(248,50583239811104),(249,1035927981531652239),(251,8080619704189144260622),(255,68916926138282329018409110),(256,544998783004876829),(257,1053962167625842702),(260,128104447197230),(261,102158438020456770957393938),(262,2150183033198864495654485403123744),(265,4464630041924313251928),(275,128657490796574),(276,10994736874783114616842),(277,14905446625006609326090),(279,277331515939597768003812868140),(280,71032878224385271357874344),(288,117655462436947),(289,70730241085226080816947315),(290,1053937981860438154),(291,8633913992795529773222),(296,73752592550291335404814395),(298,1026919682966642856),(299,102816686645408),(301,1058470170803470504),(303,810742502202245148),(304,277331515939561726010775109666),(305,1035946121862733938),(306,2028404386284037923462673126735878),(307,3948017612972710174751),(310,842274297200484505),(311,34758794277445106273533967),(316,1053962721878720659),(317,299616250293637376137941499937),(326,8523413684433464967307),(329,102816081518622),(331,56826413324833400894414988),(336,2292177234606626555610944575389727),(338,517946396297633818),(342,282270278373146871828672757766),(343,7969898749689559433364),(344,129202415288454),(345,100617462112370),(347,102816485367922),(348,99517816004722),(350,842269349062525062),(351,8053817376),(352,102816350888050),(353,837769598330101906),(354,837769598330101875),(355,819754100241612915),(356,7718191139),(357,837769598262722675),(360,129207784415402),(363,2434171435411844410366175868420162),(367,124258908258418),(368,842266599142613106),(371,121508719665298),(372,564567458592767445992035500180),(373,16616688734915927820970547124394606598),(375,50029859676182),(384,129207784300683),(385,53199119357155449502810247),(386,126454038577185),(387,15704326174),(388,8080367507011749019670),(389,517970588104056854),(390,8486484121852985401366),(391,981870488190181398),(397,103366442352689),(398,1053968764360327218),(400,14629994526),(401,70730241085215083955568755),(403,80273610948722),(404,981902925864427635),(407,4243233072144527474714),(424,7933045803835532099719),(429,66526628208672),(435,8375673092609590755485),(440,544983388365709337),(442,50033617788947),(444,124255217016946),(445,126458670014677),(449,2332724718724998253256490438705158),(450,29922832695026112912244742),(451,14794739153262386675778),(454,118210990121095),(456,1035927977369919530),(457,96768432914478),(461,1053892896446726170),(467,126449676247070),(469,1035946124077547667),(470,1017933926738837618),(472,463918595878346783),(478,409875398806208543),(483,517972787932479526),(487,4243165518150721036314),(489,1062978719843836079),(490,128655343173680),(492,3691274262),(497,1425454),(498,517972787127312415),(499,12175328519691929477130),(502,8486322025807343861928),(504,15638077608),(505,396364598112149526),(507,8671005667914660831374),(509,124259511984242),(512,58830449516621),(514,13060808273374600577066),(516,66528171483165),(520,126450682568733),(521,6107537440),(522,255045874595977955635219316742),(538,66527366406166),(540,2028466291749516060052333485178886),(542,1035946675981140177),(545,127005338443791),(546,15369650290),(547,12470404365078758055954),(548,2454453842597238586166346861051922),(549,12470512453668838203410),(551,118211795902578),(552,120410819158130),(553,1053963273782313099),(554,120410953375858),(556,118211661160562),(557,120410684416114),(559,120409073991837),(560,981901281160478835),(561,66528037535831),(566,1026924630164873363),(567,164716107841344853558048101618971715108898),(570,63779258458189),(571,15704219683),(574,1053962721878532243),(577,10201276503),(579,8633923006042299809964),(581,1035927975759634514),(585,134704470073458),(587,16616972718363054732572632045404143622),(588,11879653422),(590,134155586650226),(602,14315123812294747291714),(605,2454419176951112886146214660423705),(607,134154512908402),(608,1035927976699158551),(609,6107627597),(612,2028471242300489109506482273075206),(619,121510397894811),(623,129208120270962),(626,2170465435548038798584885272657951),(630,16443408499),(631,842271545871089778),(638,256731570193645609),(639,1026922431410020487),(640,986407080079573106),(652,194620672491619),(653,194621209395299),(654,15705333875),(655,124808731189362),(656,15705358563),(657,15436898419),(658,16443482301),(671,66526628208720),(672,986406529451376754),(675,1017933926604423282),(676,102816485294194),(677,7248633891),(680,62129655570505),(682,1044962120431689863),(683,544992186337779753),(686,13282160193960348811304),(687,15638249672),(688,1058472918575865991),(690,124259042738290),(694,1053963273782337650),(699,6107562016),(700,3772810454139510841060427502469138),(704,36574175471417937810096175),(708,50582702751789),(709,117660227149882),(710,127008761258150),(711,8671010171515966210162),(712,15906472108),(713,8043753311868605218931),(714,124259646742642),(720,66526628192288),(721,950359589014364275),(722,1062978720179503218),(723,6936818041062712983666),(724,7181254691),(728,986407080079966322),(729,8671010171515160805490),(730,1058472920589443186),(731,990912325082046578),(732,68312389450507019835555954),(735,67128468243458542767206983551720685602),(737,63228495716405),(740,13724918087124272185396),(741,1017933926738862194),(742,6899902032168378056819),(743,559615093345517799776568885302),(744,16443408564),(752,121510196109427),(753,846779544618819698),(755,124257230536818),(760,14351864145614343323654),(761,66528171671602),(762,14499438098204019736582),(763,124256894992498),(764,14315123789751604543522),(765,8670956121169920614514),(766,14942159955973048975366),(767,15089733908562725388294),(768,55617303109831229809541153),(769,1450030),(770,1040455768535548038),(771,986407080079450226),(772,1099002568590942322),(773,15368888435),(774,66528306159728),(775,14499591248083033849922),(776,810742502201925747),(777,15369388146),(778,8338874179505261527154),(781,954879131560116373),(782,3186987),(783,222108463186019),(785,96768768565387),(787,986406527370879090),(788,6567554351181762887706),(789,963869287847886934),(790,14630715485),(791,8412701704137785655410),(792,247605237042488134778759692312),(796,247606446115881701997610811420),(797,1058472919582457970),(799,80273610948709),(800,8053817432),(801,3187015),(802,1017931727379685490),(803,3219787),(804,2353036844632617677339224235900994),(805,15052993570294320398402),(806,3318099),(807,127008760848519),(808,127008761045127),(809,8121098325),(810,14942313105852063088706),(811,127008761127078),(813,3187027),(815,80273610948638),(817,118761685377159),(818,990912327095312498),(823,12027736550504988753992),(824,14362214489),(825,80273610948720),(827,8670956114024571551858),(828,6936818041062914310258),(829,66528037658716),(830,68312278770055771986509938),(833,990912328974811250),(834,68915708536074926610923634),(837,68916815462319288170643570),(838,129204428857483),(841,6936818046562150465651),(845,6936818044912748806259),(849,526983285789401168),(850,1058472920119394418),(852,66528037380167),(853,1058473471284396146),(854,8634058074442594238490),(861,16443449459),(864,102815746990234),(865,66528037625904),(876,981904029939548275),(878,16443318452),(879,842269898684211353),(881,819735405792378934),(883,837749804301860922),(884,25840603840534),(885,14315123807345938333762),(887,981864992377716826),(889,70730241089731879131857010),(890,7822338331537795268742),(892,15704367134),(894,481941791085092944),(896,14832845001),(897,8080637785666051260531),(898,1026919683100868776),(900,19276098118592977042564909442877825058),(902,17044175265814),(903,544998784414605404),(904,117570471193471488694116358),(905,69823509700893181634535454),(906,12482912314),(907,8670960626972531286130),(908,11677196303),(909,1040450275608019079),(910,995413728706117746),(911,1017931725836279922),(912,8671010164368401842290),(915,8486475169636828995731),(922,102816485163122),(924,15638003893),(925,1058472916428152946),(932,8671010171516301705330),(934,71031291772857637833588850),(935,7516463129),(937,62129655324743),(939,8338896712343852466290),(940,70730646931632087343439962),(941,11744403471),(942,101708516966422),(943,14630469713),(946,968391028141899890),(947,986406525491798130),(953,8671010163816297185394),(961,58829979230234),(962,8634062633022300176498),(967,118207567044691),(970,517973337956999210),(972,8486484121854327742506),(974,119852807954519),(975,7583907910),(976,119856968728666),(977,103915324923954),(978,125359158403281),(979,127008962429102),(980,102260487438368),(981,10201464921),(982,409860003831472150),(983,128653330300961),(984,14362542169),(985,1026940026482163865),(986,544999334170386520),(987,8486484160886587252763),(988,4243233054552609906714),(989,1026940026280878283),(990,663582),(991,3732409073848838952774638649884808),(992,463901001410535466),(994,119857237327965),(995,819740904289927259),(996,1040450275608043655),(997,119859250438202),(998,481917598943272974),(999,66526292607008),(1000,1044962121572802695),(1002,995414826875248694),(1003,16443408569),(1004,66527701721141),(1005,544998784414605372),(1006,118211527385238),(1007,544997684231733304),(1008,4464630041924447559718),(1011,30238650343438),(1012,837771247731761298),(1013,117570471175457090184601610),(1014,32438948716573),(1015,247715573771911175),(1016,2176963522319282823190),(1018,33853022344527157685223464),(1021,1040432131183337622),(1022,117659958714422),(1023,297135834677144667480610062360),(1024,12617851033),(1025,103366643826827),(1026,1026919682631073959),(1027,12550791341),(1028,102816283861146),(1030,63778855542829),(1031,544997684231585830),(1033,1053905541636317214),(1034,963869287847886937),(1035,7969961829223347151000),(1037,50579682607129),(1038,1058470171877408940),(1039,247723820176367641),(1040,127005405601927),(1042,1022419930287661190),(1044,15906513068),(1045,481918149437284378),(1046,14563549216),(1047,101717040799896),(1048,792727553399939208),(1049,8486484158686758821927),(1050,102816753819802),(1051,2028448957264014187361744988487686),(1052,116004651491402),(1053,2170465435547780508135207559380998),(1054,66528238559257),(1055,7852679198),(1056,481917598876090382),(1059,8633913992245169733770),(1060,59380809293866),(1061,684613667639451678),(1062,463901001343385614),(1063,7785512989),(1064,129207784136843),(1065,544965794837422121),(1066,129207784038539),(1067,16624574905800796888358939),(1068,990912328639144083),(1069,8043600154838469697559),(1070,517946946456313882),(1071,995408228329308296),(1072,14562885661),(1073,463901551636135983),(1075,128649974743072),(1076,62129588371516),(1078,62129588273200),(1080,972878684850667668),(1081,134704738697353),(1082,7969822195093433688212),(1084,85218325913682),(1085,8633918497494601515146),(1086,6383294111765882896523),(1087,1040455773166362759),(1089,102815948423322),(1090,70730204047590304023756826),(1093,15052993573043837698114),(1094,85214298890262),(1095,120410617782426),(1096,842259452384034928),(1097,102816686669981),(1098,66528171720760),(1099,6107578442),(1100,517964540790104090),(1101,247615514018863101733507317766),(1103,7583907854),(1104,62129588420682),(1105,968390482211307670),(1107,981886983751221391),(1110,8120770592),(1111,265729972281516054),(1113,6107512858),(1114,990895282651873428),(1115,25840670990362),(1116,111061144649821),(1117,7584055328),(1118,7584186472),(1120,66528171884635),(1121,98410049232918),(1123,282270278373169389826809610246),(1124,396364600662482975),(1126,391843406298734618),(1127,1035891143797571614),(1128,1824012830908153922),(1129,66526627758105),(1130,6107627552),(1131,16443449524),(1132,702623121702346783),(1133,56630755123222),(1134,5905842205),(1136,7932928700348475007112),(1137,6789122479188201341063),(1139,1035946675981140168),(1141,6241755206),(1142,7584047136),(1143,66528037625944),(1144,17044175241223),(1146,14563549276),(1147,7516577807),(1148,544983387359035417),(1149,118761685926023),(1150,409875398537764893),(1151,1058466873409683661),(1152,1058449279075721355),(1153,8117490733720645378202),(1156,56630755123282),(1158,63779258589276),(1159,7584055384),(1160,262473514905490751869279600710),(1161,1837523629454671904),(1163,53199193202680189032800391),(1165,986403780672577675),(1166,13355319310),(1167,7969808679346279465096),(1168,391843957598208031),(1169,7584153677),(1170,8043618185727237677083),(1171,8597119583839509921932),(1173,47833453879321),(1174,1012661248707141040763291418634),(1175,2028456387322249135360833805762570),(1177,12507189738243388162054),(1180,1040449725516660871),(1181,284756435575738605669514952710),(1182,8120926281),(1183,58830046847058),(1184,129207784677578),(1186,129205167038618),(1189,544999332492271641),(1190,118761684885527),(1191,116006262300722),(1192,63779258589244),(1193,279807395206457740615961870370),(1195,62129588469840),(1196,118761685434451),(1197,517963990765395997),(1198,8634112156672665083962),(1200,14462706768234112671750),(1201,127558852821031),(1202,123617129618052973334986786),(1203,123615616849935886723506194),(1205,66528171884636),(1206,544999334170198057),(1207,8634112154473641828406),(1210,116004651491354),(1211,102158438020457321854566470),(1213,3948067134974747607087),(1215,1026942225773822109),(1217,8412566572510404124811),(1219,12175328519692197920838),(1220,5368971293),(1221,8560329705972183711912),(1226,391843406231584793),(1228,5369339936),(1231,66526561099856),(1232,7584178280),(1233,517970588104065111),(1236,247715573772009497),(1237,6936696433977169445003),(1238,8412701700842472407194),(1241,98410049232934),(1242,6494033124652764741768),(1246,8670987639222433071242),(1247,7785373756),(1248,66528171753532),(1249,391843406298734606),(1250,14564376781),(1251,14026506328),(1253,851282596369686674),(1257,517963990832963606),(1258,544997684231667760),(1261,1765437995051483176),(1263,299616854756740847033538379810),(1266,481918149437308975),(1268,7748452263954849112118),(1270,1058448728716075162),(1273,11745411214),(1274,299615645683329272013247643682),(1275,123615100291544634567647238),(1276,50581561876533),(1277,122407096840658888262115334),(1278,102816485294234),(1279,819754099772031030),(1284,1044962122311000233),(1285,8670987648018593210506),(1286,100059182276633),(1288,851280396406726710),(1293,101716369547318),(1294,409845160357371918),(1298,69823878784448976383066262),(1300,98416425255046),(1305,1035946125889290374),(1310,788210208669253766),(1312,833253901524369544),(1315,517946396499173414),(1317,13060772240176380764199),(1318,1058470169796755610),(1319,127008760782983),(1321,1040450275608436886),(1328,32439284441130),(1329,1026924630164873355),(1332,129207784546474),(1333,262474119626695491017844785186),(1334,56630687957006),(1335,119854284341280),(1336,25840670990358),(1337,7584022560),(1338,14630453280),(1339,396364601467789343),(1340,7674768869354546372744),(1341,14831984728),(1342,43985163116575),(1343,8053784608),(1345,783682963769843762),(1347,56630687907854),(1350,8412526043962652614802),(1351,837768498281513018),(1352,8412526042313250930856),(1353,98967590600734),(1354,846779546095444138),(1355,846779546095444141),(1356,56826413414915840278855710),(1359,986399381686542483),(1360,1040455773099180166),(1364,995415378779332754),(1367,224308023312483),(1369,58829979648070),(1370,58829979648014),(1372,1053962723422060682),(1373,14631010397),(1376,53199082463666751589662856),(1378,247615514129579596624601300998),(1379,6789163015433339715732),(1380,102816149790859),(1385,96768768680071),(1386,96218677321863),(1389,10201276446),(1394,544997684567400496),(1396,972888030699503764),(1397,103915124400158),(1399,58830046847002),(1401,15638143144),(1402,486447590205251631),(1403,14630494238),(1405,129208119345182),(1406,70730536080009972552138919),(1409,4169360525257544687630),(1410,12214476854),(1411,100067639173174),(1412,65288783476248604570755208),(1413,977391082450165909),(1417,96768767614991),(1418,224308023345251),(1420,10469744721),(1422,62129588420650),(1424,127008760987814),(1426,129207784276138),(1430,98967590600824),(1433,122406174417886809864421391),(1434,1058449279075877039),(1435,8412566580757278351528),(1440,702623118480785439),(1441,85768148811808),(1449,124806650757288),(1453,100063410806838),(1455,544999334170386488),(1458,1058466323049701515),(1467,8412710711340798935190),(1469,995413729242972310),(1473,129207784317098),(1474,120410617364555),(1478,63228093104158),(1479,127005338452137),(1480,8080516174183870578843),(1481,950361788171845811),(1482,12685107230),(1484,127001244287006),(1485,1058472918575866025),(1486,20106926475568271488631507921637015586),(1488,517946396499173398),(1489,8375664084311025746090),(1491,810742502202212376),(1492,1053941280395296874),(1494,1026919682631098536),(1501,8633913996085943459883),(1503,1035926881885814886),(1505,111611906719851),(1507,40686628233247),(1508,391843957598109727),(1509,103365905481785),(1512,101166882226237),(1516,968367938397724810),(1518,12349448349),(1520,65894279435249244284600468),(1531,129207784399023),(1537,517976086736068650),(1538,517972787932512298),(1539,90068884532268669761585190),(1540,7584178224),(1542,1837523629790265410),(1547,85215305531423),(1552,1040455770481934478),(1556,96768164479022),(1558,10469244958),(1559,5839069206),(1560,95659659354138),(1561,95659659354134),(1562,7896026202245907611679),(1563,100059182391311),(1564,68916815340722098231640220),(1565,463901001410535438),(1567,981870488190181403),(1569,3154403342),(1570,265729972281516046),(1572,2250768515762013560846),(1573,8121000024),(1574,8043744286519219970071),(1576,94011398602766),(1577,8117414164280642871450),(1578,6494015110253986824332),(1580,4381530368342877992106098368331910),(1581,85214298890254),(1584,963870385950048399),(1587,56631426211878),(1589,851283145185796126),(1592,98967590600816),(1593,539769061058762446553242501160),(1594,128657491050589),(1599,2176945510119796596750),(1601,66528171802674),(1602,837755296490463263),(1603,4243233079294842822703),(1604,25841342136351),(1606,17044376600598),(1608,8523413675636835025030),(1612,102258474082319),(1613,7583563805),(1615,32437673631766),(1619,981883686357368922),(1622,10470228001),(1623,126451354099783),(1624,981886981401468955),(1627,10469900381),(1632,10201301024),(1643,981888633891168346),(1647,47831910178841),(1659,117657945645088),(1660,7583875086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc0b887d50e39 0x24032805b00ae 0x48c08c80270112 0x17602e81ad0312) (w 0xa40c486010141 0x1740668b0700ba 0x5740bc4029835a 0xcac1968b071422)) (q (w 0x4340d681890e5a 0x6b450d806d022a 0x1b450d405d8052 0x5ba044c029035a) (w 0x2c1c50880970056 0x6b40c4832b065a 0xae0148089020a 0x177414584f508dd))) (q (q (w 0x2c0c329853f0bbe 0x1ff439286e10e56 0x245c331870b003a 0x286c12487370622) (w 0x25c03a84290052 0x247c58380a10e66 0x1740c4802b0112 0x14fc00e408d835a)) (q (w 0x5d41ca84e30fba 0x1b8c02c805700e2 0x28404b8429011a 0x286c58387371422) (w 0x247c06780c9065a 0x174044802b0236 0x6b40c4872d0052 0x1b8c02c80708053)))) (q (q (q (w 0x5bc06780c9072a 0x28440d681890e5a 0xdac0f3402b835a 0x6b401589ff019a) (w 0x12fc23f85d08057 0x27a43fe85dc80b3 0xdf41888117093e 0x2e406080bf1422)) (q (w 0x1cdc01580570dc6 0xdc01e81ad0312 0xa4043808b0076 0xec50881ac8057) (w 0x30dc0c3405d8052 0xa640b7870b024a 0x424081837d011e 0x1740c486c501aa))) (q (q (w 0x1432038c029035a 0x27424f84290ffa 0x178408e8a1b0536 0x1c4271802b0faa) (w 0x62402e81ad02de 0x209405f87e8810f 0xe5423f8595097e 0x286c14d809d0816)) (q (w 0x2260d681890e5a 0x22443881ff098d 0x6b40b7872d09ae 0xdc043813b0312) (w 0x6b44bf805d0056 0x1c4014803d0e5a 0x1b450d82e88057 0x624396802b00de))))) (q (q (q (q (w 0xdf2015c071035a 0x6240668111160e 0x286c1be4071835a 0xac0bc806d011e) (w 0x624014805d00e2 0xa7c25f4029835a 0xa450686868057 0x17626f8bf68053)) (q (w 0x48a038c12510b9 0x2a043c4ff006e 0x1f7a044c32b065a 0x9bc0c3408b895e) (w 0x2460c686ae811b 0x17e40e3828b04e9 0x16aa08dc17d0fd6 0x16aa0b8c51901ae))) (q (q (w 0x2ec31741ad9496 0x7fe2dc83ad06f2 0x9262ca84550ac9 0x129c137cb050a25) (w 0x136c0a585cf0c0e 0x1cb401481ff0492 0xa4137424988aa 0xc6630384a704df)) (q (w 0x1d461b88470e15 0xe541f486f3084e 0x12fc1cb83c508f6 0x2e405f84a50a02) (w 0x17c18c86e30cca 0x1cb434184db07ae 0x16ec015431988aa 0x129c014850e8057)))) (q (q (q (w 0x1a9a192c31909c6 0x17ec39186c5115e 0xa405c86e316ca 0xc9428080d50c0e) (w 0x12e4324437988aa 0xf16288850f1176 0x138c01487250e56 0xecc1da85630632)) (q (w 0x3bc34385b109be 0x12fc2dd82490356 0xde42a083ef1452 0x115419286070a02) (w 0xd6427185ec86f3 0x14841d4897f0d4e 0x1cb419285b10492 0x1fb436243cd8632))) (q (q (w 0xf342dd84bf053e 0x25fc35384550e46 0x16c412485210752 0xde418c872d064a) (w 0x29c4142870a8633 0x1b8c48d862700b6 0x150c18c847d0d8a 0x115401483790a42)) (q (w 0x3542d886070492 0x832124c3250a02 0x1cac28984a9095a 0x7426580290e4a) (w 0x1ccc2b1842f0492 0x74244826e841b 0x14ea106c20d0492 0xb1a18cc3bf073e)))))) (q (q (q (q (q (w 0xd240b982dd016a 0xb6e16d82c4864b 0xde601a869306f9 0x11121cfc13910b9) (w 0xefe0e086131726 0x1de42a2839701d9 0x1602076c5330a62 0xd7a1e6c64b12ca)) (q (w 0x4b412786550c7a 0x2a4c572855107ba 0x10dc076889709a2 0x1c3c2e385c5088a) (w 0x1dac274890d10d2 0x1e2419887510a4e 0x7040df81bb0afa 0x205453b86d081db))) (q (q (w 0x111430484370c56 0x1cb429b85310e1e 0x7040df81bb006a 0x2f0c1a5412d8f12) (w 0x1acc1b281470252 0x15f409684e309ee 0x1aa41e640ed81da 0x248c407842f0ca6)) (q (w 0x1f042a781cf0512 0xf8c3d38217177e 0x3b43be83d30ae6 0x1bc429a85270a62) (w 0x6ec01a872d0ea2 0x1e043c481c1037e 0x149c031889481db 0x1e2439687510de2)))) (q (q (q (w 0xd407683bf0c16 0x254c45e412d8f02 0x1d4437883130bae 0x182c4b686530e5a) (w 0x10bc01a80ed077e 0x1e2409684bd0f02 0x291c4b18778825b 0x1e24305812d16be)) (q (w 0x1e040768741077e 0xd439685330a62 0x4b6407874a81db 0xa439487ad0e45) (w 0x260c0a841bb8d8a 0x26404b840b053a 0x51402b806b17ba 0x1ecc0ca80ed0286))) (q (q (w 0xa7404a41bf81da 0x3c41b5836d0016 0x1ecc03581bf02de 0x3fc083810d0216) (w 0xd400180fb032a 0xec07d406b81da 0x298a083c0350006 0x118409d410b81da)) (q (w 0x41c08589aa837f 0xd400180fb032a 0x48c43e8088820f 0xc07d8195020e) (w 0x41e076806b006a 0x4145ee88010015 0xc07d8107019a 0x17da0e0c0ed006a))))) (q (q (q (q (w 0xd7e21e852108c2 0x2ac12583370af1 0xbfc13b82750626 0x1d12055c3d905fa) (w 0x9ac144852d05d6 0x15342cf859912ae 0x2ac0e281cd042a 0x76410184230702)) (q (w 0x14540fa8713030e 0x6ec4e5834f0bee 0x164a055c03506ca 0x15d41af80ab123a) (w 0x1d41b280351396 0x20a42148195012e 0xf8c1b6829d012a 0x25c02d808109ba))) (q (q (w 0x5ac0b4829d1062 0x33406781c10216 0x35408381050206 0x3ec0ca80ff0082) (w 0x10603580350006 0x42c0b0808910e9 0x2ae076819506da 0xb2c176847f09d9)) (q (w 0x40c00581510276 0x27404c829b06ee 0x20040288057032a 0x1040a281430156) (w 0xc07f80fb00d6 0x2a04cc0ed006a 0xdf45ee80931612 0x2902049c0ed032a)))) (q (q (q (w 0x65404c80930212 0x2ac400805100ae 0xc07d806b0082 0x3b41ca4051806a) (w 0x24e07687ba80d7 0x163a04cc0ed0f65 0x3b400640ab81da 0x2e076800a801b)) (q (w 0x1e92003c0ed000d 0x3b44bf410381da 0x42607685b2820f 0x1c12085c0ed1359) (w 0x3b4512416b81da 0x7060768a8c8377 0x2cda101c0ed1521 0x3b45bb42eb81da))) (q (q (w 0xe56076862e86bf 0x1a121dfc0ed1759 0x3b40ae43cd81da 0xf4e076868a82bb) (w 0x3c21eec0ed1871 0x3b412a40f181da 0xba607682e884ab 0x13fa205c0ed1009)) (q (w 0x3b43a4440f81da 0x1116076846c887b 0x21a1fbc0ed07ed 0x3b4044408781da) (w 0x3b607681fe8113 0x119405689330895 0x1f41d088db0922 0x2b60c281810086))))))) (q (q (q (q (q (q (w 0x153c28a8a090da5 0x1be418385670a9a 0x2a5410b86d50dae 0x2e5459a8a971526) (w 0x93c3ed83cc83ff 0x1a7c0d78c6b028e 0x156c27b8af711a2 0x255c436867b0ab2)) (q (w 0x1b5436486cf0d7e 0x1b5c0ff82cd0372 0x149425f41ff8f7a 0x41c0a081728897) (w 0x11be2c6806a88db 0x1d541c0837f0f3d 0x137c02e80ec86ff 0xe0622e80aa80bb))) (q (q (w 0x137c0dc82b31315 0x96c0f082c28567 0x78626f86ab0566 0x96e03c81370305) (w 0x6ea159c3670799 0x3de1d5845701ee 0x1d432f8a3d0e31 0xeae40d867e86cf)) (q (w 0x1232118c1b70461 0x10c463445d8992 0x23344e182ff1792 0x10f4529447b86fe) (w 0x1c84084447d80d6 0x1d7a084c003075e 0x1206287851309d6 0x2422c87570155)))) (q (q (q (w 0x1ce40f040ab89be 0x6e464844b98586 0x101c11e84b90bee 0x113c23e838914d2) (w 0x2ac15884df0c2a 0x113c24f43898212 0xe2223ec43d08fa 0x137c158840701b2)) (q (w 0x36608480ab08fa 0x2c0f081ef124d 0x78626f88550bee 0x6e459081c51911) (w 0xf8c06c8afb03c2 0x8fc2d2840d00a6 0x69c030823d046e 0x29a410b81090156))) (q (q (w 0x20da06cc4df08fa 0x133c26a804311d6 0x12cc255889b084e 0x1bda0f0c37f087e) (w 0x7be0ce81a318ce 0x12d211bc7cf0db5 0x143c216825b0fd6 0x2aca1c4c37f0a26)) (q (w 0xdfc28284b50772 0x17d42168960880f 0x6140728423084e 0xdfc497442786fe) (w 0x44c0a980a088fb 0x4449d41139616 0x5e409288910276 0xd94037811303ce))))) (q (q (q (q (w 0x10a436b818d0d72 0x1bfc274893d0a1a 0x131425387710efe 0x23540c4879b0132) (w 0x2932089c4a70ee2 0x8fc31d84df00be 0x5240a5867280bf 0x1ae43f686d68957)) (q (w 0x5240a087470552 0x131e01a84b98e66 0x1d8a275c0b904c5 0x1b5c09284eb119a) (w 0x131e26380350e66 0x13ae35c818d0dad 0x12e2263c141098e 0x131c05f80b90ff6))) (q (q (w 0x13b64f983e28973 0x1d437984ff91ee 0x6040748c450ec6 0x1d1c36b80b9024a) (w 0x50427586b90292 0x131c39d80350e66 0x12e461844c7817e 0x13ac36b8125098e)) (q (w 0xd439944b98282 0x21ea282c0e9098f 0x1d3c1e240f981f2 0x1ac1da8ab90ac6) (w 0x1a6425f85bb08fe 0x241ca80ef0176 0x136c271888f0efe 0xed61bf845b0972)))) (q (q (q (w 0x48c05d87d7097d 0xf40648197055e 0x31c4036815c855f 0xcac196810d02a6) (w 0x235c25f43c5832e 0x98459987cc88ff 0xc542f68357035e 0x14fc2ee85e907fe)) (q (w 0x16ec143829907c6 0xb341b582ed06fa 0xf1417480bb08fe 0x28c064803d055e) (w 0x1e6c271877f0dfe 0xc22130c37f032e 0xabe36b80e90e9e 0x41c15782610d31))) (q (q (w 0x12e426d888f09f2 0x1d8c36b874708b6 0x22ba130c3b50ce2 0x984157c6b909d6) (w 0x1d8c36b80e90e8e 0x98601a8733076a 0x13bc16f856f0699 0x116c2708261000a)) (q (w 0x2455c80090972 0x144a130c45b0972 0x1ae21dac48f0836 0x64e0c48193115e) (w 0x46401e846d055d 0x2451480b50326 0x1b5c07486d7000a 0x1ccc16d82c505b2)))))) (q (q (q (q (q (w 0x1d8c1308747006a 0xa7c47c879a8327 0x1d8c0c987330d32 0x6ec5194193806a) (w 0x2451484b90326 0x17f20c9c0c3000a 0x248417f80d703a2 0xd7a157c37f01d2)) (q (w 0x223c42c80051452 0x64c25c80c30012 0xc440c4831a858b 0x23dc49089c304e6) (w 0xd0411d83e30dae 0xaec399829f042e 0x12e406180091572 0xc6e27589c285b7))) (q (q (w 0xd7e1f186d711ee 0xd7c2b98b9b0a45 0x31c42c882db0d82 0x223c15a8261128a) (w 0x2455c82bb0e66 0x270a16dc4b90186 0x64a1afc6d711ee 0x64e162876305b6)) (q (w 0x3e2162c0b109d5 0xd2207cc0090576 0xe4215dc4b90326 0x6ec07b834d042e) (w 0x1d8a07bc2690972 0x29c406a80f70a0a 0x2ae207bc2c50dae 0x2407b83e313da)))) (q (q (q (w 0xc6c39940f78972 0x23dc36b803506ca 0x1d8c4f683e30576 0x6ee25c80f708ae) (w 0xaec1b1836118e1 0xb6e22183e28577 0x1b5c074835f030a 0x124465782bb058a)) (q (w 0x6ec07c873301d2 0x115c3b184370dae 0x3de0c984b901ee 0x144207cc5170f25) (w 0x75421583a111d6 0x17f42ff86191116 0x61409a807d076a 0x6ee1bf8a710302))) (q (q (w 0xce215dc07509fd 0x1e8c1be42c5869e 0xd7e14c831b84fe 0xe0c2158c0d0a19) (w 0x1bfc247848d0732 0x27dc338837f0efe 0x4d41af83e3039a 0x6ec0c482bb030e)) (q (w 0xc4417f81c503f2 0x1dfc37f80a305f6 0x98407b87470552 0xdfc36b876301d2) (w 0xcb41958c708147 0x28e05184c68377 0x36c17d83170f35 0x1ccc15486d70d32))))) (q (q (q (q (w 0x3140648b408577 0xd439982a90576 0x98407b87470972 0x28c22b81930dae) (w 0x11fa062ca6f0147 0x3f409180bd0176 0x6e40ca80c90076 0x4744e2887281ef)) (q (w 0x124c5f080b901fa 0x111463882b905da 0x1ae40ca80c901ee 0x1ccc051877111fa) (w 0x2f7436b8763006a 0x28c3b888fd0d72 0x1b5c3b180350e66 0x2fc06080588327))) (q (q (w 0x1114036817902de 0x64c196832b0376 0x23f435c80c9032a 0xd439980a30ee2) (w 0x1a620c9c6d70ec6 0x1b5c3b18193132a 0x2ca0c9c0350e66 0x26403780a30276)) (q (w 0x64c22c80ef093e 0x63435c818f0d32 0x98606281890dae 0xdb422281bb01ed) (w 0x63434c86b904c2 0x31636b80c5031e 0x1eac07bc0ef093d 0x64c22c80c5094e)))) (q (q (q (w 0x64e3868698818b 0x20ddc37f1075 0xdfc2fe400186fe 0xae61bf85fe84c3) (w 0xe1a15dc37f1259 0xdfc32a438386fe 0xed61bf86ea870f 0x183a1e2c37f0c95)) (q (w 0xdfc2f8441b86fe 0x11661bf85f48887 0xb5a23fc37f12cd 0xdfc4a942d786fe) (w 0x12e61bf89f48927 0x277a263c37f13f5 0xdfc4fb44f986fe 0x14161bf870889ff))) (q (q (w 0x2e72117c37f045d 0xdfc468452586fe 0x14c61bf8c0c8a4f 0x1faa299c37f1665) (w 0xdfc132453586fe 0x14de1bf871084cb 0x192209ec37f0279 0xdfc0ad453b86fe)) (q (w 0xab61bf82ac82b7 0x49a24bc37f092d 0xdfc445412786fe 0x12ee1bf84ba8a83) (w 0x18a2a1c37f1225 0xdfc150406386fe 0x12d61bf84b48543 0x139213dc37f04f5)))))))) (q (q (q (q (q (q (q (w 0xdfc08d44e586fe 0x2b61bf80ac8237 0x1ccc1f1816305f9 0xf8c1b2867886ff) (w 0xf7c26a8bc7187e 0x140424f8771086e 0x15163c983af072e 0x153615e81c104fd)) (q (w 0x15341f184eb14e1 0xd439982ff038a 0x10406a86d7053e 0x6a415b84ab072a) (w 0x2b22020c2c1075e 0xf7c5e383e30382 0xe5c15b80410ee2 0x1b5c16083af0352))) (q (q (w 0xfac48d40418f26 0x6a402f80408a9b 0x1dc2020c2c1075e 0x26424a82ef0a9a) (w 0x1041a642ef81aa 0x115424d84ab0c4e 0x126e61f8c8c892b 0x3ec35c82ef092a)) (q (w 0x1b5c01a800900a2 0x202461f42ef81aa 0x2e405180c5092b 0xbbc2a6c67309de) (w 0x189c1a642ef8dae 0x1ae406a849b0956 0x1b5c2a6800900a2 0x24028830e8937)))) (q (q (q (w 0x140a187c0d50a9a 0x12ac26d888f06f6 0xc3c160805108aa 0x1b5c177849b0a9a) (w 0xc3e255839485df 0x1dc461f87c509a1 0x1b040a9883086f7 0xecc1e4837b032a)) (q (w 0x28cc08984370946 0xf261778735061e 0xdec0c6878f0a1d 0x58c17f449b8f8a) (w 0x20242d3829f07c6 0x36c0c586b906ca 0x1dc439983c90d32 0x58e01a82ef061e))) (q (q (w 0x58c448849b0d71 0x12520b1c2ef061e 0x19cc27780c5024a 0x34422781be8317) (w 0x202402084a3094a 0x62c0b1800906ca 0x1e4c46c82ef061e 0x1dc40c5816300be)) (q (w 0x10636b82ef061e 0x1ccc34c81911351 0x128a068c6d7006a 0x17c06881130a8a) (w 0x3140a786d702c6 0xc3c02081251122 0x13ac430404185de 0xc35c814f0c0e))))) (q (q (q (q (w 0x64a062c041000a 0x34602080d501e6 0x13a4089895909a1 0x36c0c9414f8ee2) (w 0x51c068814f0d32 0x49401a8733018a 0x65448140c58dae 0x10dc09d837b06ca)) (q (w 0x1d940358113093e 0x3141c680f30dae 0x230c40440d18082 0xc5c06d8193187e) (w 0xd439986990f36 0x34606880c50dae 0x138c34c874f0a1d 0xe5426d84a701e6))) (q (q (w 0x31406884550c0e 0xac17d40418082 0x24028402b8bba 0x3160df8aa880a3) (w 0x1a7a068c0350b99 0x115426d41139312 0x58e38f80ec829f 0x62e2d88397101d)) (q (w 0xcea0c8c8eb0a81 0x17e20c9c3390092 0x243c34c41bf8886 0x1852177c68f09d2) (w 0x10bc0fb430f89be 0x274c283889883ef 0xdc219dc17d02f6 0x27ca1b8c699195e)))) (q (q (q (w 0xf2603a837b838a 0x10ac21183f90a21 0x10ae2158998892b 0x641dc84430969) (w 0x4cc266841f0846 0x15dc394441f84b6 0x12ae2d083b48937 0x14d41c484b70769)) (q (w 0x3214363438984b6 0x1a740c786da899b 0xd941cf86888a8b 0x20fc4a5439f869e) (w 0xc5c44a454d95b6 0x15b22b9c0350052 0x228c5bd83050b6a 0xa7c40b80d51506))) (q (q (w 0xa422a84bf0056 0xa1c0ff86c68aeb 0x167457d82510aea 0xc1427185e515ee) (w 0x194c2dd85c70972 0x252c2ef88ef121e 0x151418b8adb0d7e 0x63c3de86d70052)) (q (w 0x63c2a28adb0ae6 0x87c08d41ff806a 0x23442e81e506a6 0x217208dc0350052) (w 0xd4014811b06ae 0x1a22128c1390237 0x2f720f5c34f03d6 0xdf218bc035105e)))))) (q (q (q (q (q (w 0x1a3c14e889303d6 0x15ec2d2869683d7 0x227c2ce8ab507ae 0x1b0c34a807f085e) (w 0xa641f182870d1e 0x2e9c1b5869906fa 0x13c33f869d03d6 0x7fc65683170312)) (q (w 0xb9416c84be83d7 0x5cc21b887885b3 0x2f8216cc2e305b2 0x113c30d84d1024a) (w 0x1b7425f42e3886e 0x1aac171881711ce 0xb645d38211040a 0x129c28582670d2e))) (q (q (w 0x19fc0c4813b05de 0x7ac6568317006a 0x7fc027868f09d2 0xd94065868883d7) (w 0x32e65681ff03d6 0x12dc5af83870b7d 0x22542c382a3097a 0x2434460827b08ea)) (q (w 0xc4434c84e90b7a 0x1a7406586810d22 0xd4014804f0d1e 0x32b418b8ba703ea) (w 0x2e9c14e837d03fe 0x32c1cf83170312 0x13c3478cad0cfe 0x7ae01a802903fe)))) (q (q (q (w 0x230418a85870c71 0x1a44274827b1382 0x32b434c81570d02 0xf8c12880350052) (w 0x6241be82990d32 0x19fc1cf86810d22 0x81601a8029195a 0x814188868104f5)) (q (w 0x1a3c34e80cb059a 0x7fc34c81eb009e 0x110c29785f8809f 0xaa410c821f0b56) (w 0x13c401140cb833e 0xb7440141eb9382 0x7fe1b5806502de 0x61a102c4df1315))) (q (q (w 0x6c2108c08d1932 0x2bda10fc0f300a2 0x2041f189c114fa 0xca425281b1072e) (w 0x10a4201810b0db2 0x26403780970142 0x1902040c03b098a 0x20625380810c5a)) (q (w 0x31ca0d8c62d0a19 0x2c7412587d90ea6 0x169463a8c090afa 0x1dc427988ef0eda) (w 0x143421287cb09d2 0x235c24e85150362 0x42c1fa80750102 0x25c214840d0806))))) (q (q (q (q (w 0x7b425384c50132 0x58409082e702d2 0x2384161821f0232 0xec19686df069e) (w 0x6e40fa829d1002 0x2060c48035009e 0x103c03787dd0de9 0x26d404b809f0112)) (q (w 0x5440678111020a 0x2cc02b810b86fa 0x329c036817502aa 0x13a466b837d0656) (w 0x138c0408189009e 0x5e408a86628363 0x19a0dcc06d0366 0x103c20583110cae))) (q (q (w 0xdf419581b916a6 0x19ca033c1450282 0x66c13e83e30236 0xefc20580ed0c7e) (w 0x2a4c5a9840f151e 0x494027832b006a 0x6ca0f6c1450282 0x141c03381ed0606)) (q (w 0x138c0408141028a 0x13c0c4837d0362 0x27c13f808480cf 0x102c03584a30786) (w 0x444082840f077e 0x1b403280cf022a 0x19c0ba88b500de 0x624027837d0656)))) (q (q (q (w 0x16b2033c4e30102 0x41621b82a90c22 0x3b4082807109b5 0xdac1b68b53151e) (w 0x138c0d88067069e 0x19e04080350052 0x2d4c07689c11659 0xd41a7836b06da)) (q (w 0x2532038c0670102 0x177417d85ad094e 0x3b454782a90b7a 0xd40148b53165a) (w 0xdf419583110102 0x416027818900e2 0xe344da81070371 0x2820d8c1b3006e))) (q (q (w 0x5bc08381110fba 0x6c4028814502ea 0xdf4027810500da 0x2ba2082c18900e2) (w 0x3bc064846d098a 0x6240278071020a 0x30408b849e80e3 0x1b40aa81e702ba)) (q (w 0x2407780c9001a 0x127c23980c4820b 0x40c53c415582a2 0x5440aa8099022e) (w 0x229c6298b5282a3 0x1184062810b0bee 0x5440678115093e 0xdf419581050fd2))))))) (q (q (q (q (q (q (w 0x25d433e40c5806a 0x80c09c83e30236 0x6ac31f819b18e2 0x1bbc0d986e70cbe) (w 0x3140798051021a 0x13c1be832b020a 0x19c0408189006a 0x4e41e740c580e2)) (q (w 0x272c54781390c52 0xdb4575844519ae 0x1c4062834f06d6 0x19e040803500ce) (w 0xefc0b583790bcd 0xca44da407196a6 0xde411981a7006e 0x4ec0dc40c586ca))) (q (q (w 0x3140d98037136a 0x6c41b2811f04da 0x1c4036811f052e 0x19c13683650656) (w 0x19e0408189009e 0xa6c12a816b068d 0x31607988e280e3 0x3140da814303fd)) (q (w 0x624038832b019a 0x1c602780670102 0x20403880f50019 0x4ea038c0670536) (w 0x5bc05f82ed0d76 0xf4047846d0166 0x33407788e1023a 0xb2c35d82ec807b)))) (q (q (q (w 0x5bc0bc81450276 0x6d40288065023a 0xcac06680c5007a 0x2e0c007403d806a) (w 0x2a3c01a80290542 0x66c31f8b5304aa 0x196003800d0016 0x1c401e81531526)) (q (w 0xa6c0408189009e 0xf6033829907c6 0x54a038c43705bd 0xd941b58aeb00ca) (w 0xa6414d83e3007a 0x2a4a01ec08100ce 0x8a032c25f031a 0x8c2033c18d007a))) (q (q (w 0x102443486d51732 0x13dc54c84cd06b2 0x129c0c540818d3e 0x31609787df0d9a) (w 0x1b1c11a89b3068d 0x2bec36981cf018a 0x80413d40f58db6 0x19ec3d7410589ee)) (q (w 0x2041f1810501ea 0x1afc18886d709ee 0x1b6c01a80290d3e 0x624033829b06fa) (w 0xf4027880100ca 0x1b4c0e780c48103 0x4141ac88691732 0xe52062c6bf09ee))))) (q (q (q (q (w 0x12fc4e580bf01de 0x1b342f684550b76 0x2e3407ac34f025e 0xd41b184cd09ee) (w 0x1a7c040834f009e 0x2e541b74105807a 0x206040803d020a 0x202082c18d0045)) (q (w 0x10cc249406780ce 0x171406289d5062a 0x2e642f785ed0da6 0x1afc36d88690812) (w 0xa641f184f706b2 0x77c07a837d050e 0xa40c486c709ee 0x19c19582cd006a))) (q (q (w 0xf401184eb009e 0x20601e8023031a 0x85c57d87c10da5 0x6f415b8549090e) (w 0x6b2062c3e306c2 0x19a430e8c0705e2 0xd7418a89650bf2 0x16f44e0827b0e1e)) (q (w 0x1afc36d84f7018a 0xb3401a80290d9e 0xf8c01182870662 0x6241b0837d0532) (w 0x19c195808109d6 0x16aa027c03d009e 0x13a033c85314d6 0xf601e8023031a)))) (q (q (q (w 0x17da027c3a900d5 0xbfa040c1ab0352 0x3bc13140c583f2 0x142412785ee81eb) (w 0xe1c2cc859b035e 0x42e2e2892309f2 0x42c21986a30a7d 0x177c18a83130bb2)) (q (w 0x63c36a410b895e 0x2e4078410d8d2e 0x243a078c0c901fa 0x24c3c984dd18ea) (w 0x129c08180cf02c2 0x3c463081210232 0xf401a80970142 0x2ea4196829d0076))) (q (q (w 0x24e0c4836d06d6 0x136c25f89d30edd 0xf2c0358471019f 0x744e58c61007e) (w 0xa741b28035007a 0x129c1b6836b1752 0x2f4067403f81aa 0x35446b803f0176)) (q (w 0x1bc0918119094e 0x24c0b6816902ca 0xdb45d4832d0076 0xf400e818906d6) (w 0x1be2538a7a807f 0x5cc049c1250dd1 0x46406a86d500de 0x23c1f187931612)))))) (q (q (q (q (q (w 0xcac066837d0532 0x20040c4806d1752 0x21c62c406d807e 0x138c47a8bdd006a) (w 0x2ea4066879302f2 0x200401e818917ba 0x252037c06d007e 0x3a043c103022e)) (q (w 0x271c04e815f00ae 0x79c0bc84e3010e 0x1e5c257806d0312 0x2ea414d803d003a) (w 0xfc400806f0656 0xe5c2aa800e810f 0x138c0ba842500ae 0xfc4045890f0f16))) (q (q (w 0x28403a84290f26 0xa6c0438111136a 0xcac3cb8ba9095e 0x740c4806f0622) (w 0x1b401f8801007a 0xcac44c805880af 0x79c09284d709c6 0xba44e2811c80b3)) (q (w 0x2fc05c876f00b2 0x32405981e70282 0x62401f806d00ae 0x1ebc086803d003a) (w 0x6044a684d0807f 0x3bc028800e80af 0xc402cc49f11f6 0xd439887450552)))) (q (q (q (w 0x1884429822880db 0xd5429a82610bf2 0x79442e82a5008a 0x311409580e501c2) (w 0x1ada037c2a9193e 0x1bec3a2806f00da 0xd4398803f0ef6 0x8ba036c7970daa)) (q (w 0x12dc1ff82531176 0x15dc4df85e9097a 0x1dbc63a85bd11aa 0x164018829f0162) (w 0x1660368797007e 0x12e4036c3150bb5 0x12f425b853b01ba 0x23744c4884f09ee))) (q (q (w 0xfc3bd86fb0b7a 0x16435b84f70402 0x1663cb80350e62 0x1be01f8a730f25) (w 0x1ada02cc059094e 0x3bc00780511936 0x3e3c9803f01e6 0xfc007882d0a01)) (q (w 0x602007c0590f26 0x1444273841f0712 0x1bec539842f097a 0x1dbc3c9803f0ef6) (w 0xd43988797001e 0x31d4433400f8daa 0x16241c14059807e 0xc7c3ff863306ae))))) (q (q (q (q (w 0x21c16989f8810f 0x10ec254848c810f 0x1d840748c2e8117 0x1b5401a8731001e) (w 0x23c0628086811f 0x1d14154808b0202 0x1b54007876101d2 0x1bec3bd80350e62)) (q (w 0xfc007876106b6 0x3a43a282a905f6 0x1d8436a80350e62 0x642644087801e) (w 0x1e5a045c513076e 0x23e0078761095e 0x4d453b808b091d 0x3a401f808f119a))) (q (q (w 0x1bec36a800f0ec2 0xd439887450ef6 0xfc4e1808709ea 0xd4398800f0ec2) (w 0xfc46640878daa 0x1b5401a87310ec2 0x23c287408b801e 0xfc287409d807e)) (q (w 0x6541b283248167 0x27427184f70d6e 0xd4043808b024a 0x91414a86de810f) (w 0x5d412c80531752 0xd940a382b70696 0xdf2029c1950162 0x9fa045c32d052a)))) (q (q (q (w 0x9640d983ed03d2 0x22c5d4829100d2 0x3246198195006a 0xfc0b98175019a) (w 0x1cc4007876101d2 0x1adc0ca86d5006a 0x30ca034c4e309ee 0x22e3b080e9007e)) (q (w 0x16dc57e89cb0bed 0x2ea40458295048e 0x1cc4034836d06d6 0x14c00786d5006a) (w 0x21c27184f70d6e 0x3a401f888d00b2 0xd4398800f0ec2 0x3e04780b30daa))) (q (q (w 0x3ec00180210135 0x115c3cf83970946 0xa6426e84db07ae 0x1f9c0c08075024a) (w 0x144427186d501b6 0x1cc401f8793085e 0x1a5c00f84a7006a 0x1f427f401f801e)) (q (w 0x16400f806e8043 0xfc40f86d4803f 0x3c34b80350e62 0x602007c01f07c6) (w 0x641e3401f8266 0xaa417f4053802e 0x1a60fd84fc80b3 0x1be071848908fd))))))))) (q (q (q (q (q (q (q (q (w 0xf8a043c80707c5 0x19441f1408b845a 0xacc1b483cc811f 0xae458a83188137) (w 0x18c44a409d958a 0x10c1fe845c80c7 0x61428783b70032 0x1da4289848f0302)) (q (w 0x1b32059c9d30dda 0x2fe36586d31346 0x10b44bb865b0769 0x143c28988eb09e6) (w 0x32620e88a0818b 0x33601a82910461 0x33e0ea82610c31 0x116403c8135030d))) (q (q (w 0xbfc18a81d50c2e 0x16206dc2a91742 0x64445d405981d2 0x10cc28940dd80de) (w 0x3be3fe826e81c7 0x42a078c8cd1109 0x10bc37e40fb8a9e 0x1dd43cd87910f2e)) (q (w 0x406074820c81fb 0x1c1c081c0ad0f21 0x43425783f2821b 0x1be0378540821b) (w 0xfca086c0e90219 0xae4334411181d2 0x312c3c341158a36 0x466150876e822f)))) (q (q (q (w 0x46e288841909a5 0x1d2c39188ad0711 0x46a08fc4130e7e 0x24fa08dc18309d2) (w 0x1d141ad893d0892 0x13a446a873f0e96 0x48e09c81330826 0x4be4598419133d)) (q (w 0x35407480d90039 0x46e09c811a81b3 0x4ce11482610c41 0x1f4216839d0841) (w 0x146433382610a4e 0x137421b83d70b5e 0x4ee2b184e309b6 0x1f427f842b0a81))) (q (q (w 0x5060c283f30302 0xc3a088c4af0221 0x137c2a384510e76 0x1cdc0748140828b) (w 0xafa0a8c7870e0e 0x15042a1415386b6 0x10ac09a817f0576 0x14b445e41558282)) (q (w 0x12dc2a1415d8a56 0x57e21588ad078a 0x16dc22981ab0ac9 0xe5400e41618ada) (w 0x604092830882cb 0x614010818082d3 0x39407082b88043 0x3a40b4416d8042))))) (q (q (q (q (w 0x720b7c01d095e 0x1da42fc4173829e 0x60a0bac1390a6e 0x12dc29d417980f2) (w 0x13a42bb88d5115a 0x160c2b3418b8b7a 0xc426d4191843a 0x25ac2f584e30666)) (q (w 0x22ea0cac1250b7a 0x5920cdc42f083e 0x3ba0b2c0d501d2 0x7dc3cd41a9919a) (w 0x129c2718716835b 0xf8a0d8ca731176 0x47c39e40838106 0x129c02b41b38dca))) (q (q (w 0x17aa02bc4e911aa 0x7820dac52f0a5a 0xe841ba830b01ce 0x12cc21c41b99346) (w 0x5f403e807911b6 0xf400e84d5150e 0x2bbc1ef88eb03ab 0x77e01e801d0742)) (q (w 0x29b20f0c075030d 0xf840be80e7013a 0x11040f781df11b6 0x13204ec03d003a) (w 0x124403c80af0572 0x752026c18711e2 0x6e42618909013a 0x27601e801d095e)))) (q (q (q (w 0x261a057c5770e79 0x106c1dc83c112ae 0x1f43f740e78c8e 0x5dc12d844282fb) (w 0x14441ef8407074a 0x1c543a285131566 0x5de39f86e50e86 0x72057c715015d)) (q (w 0x250426e41b980ae 0x77e27188ba83ab 0x55637f877f02a9 0xe8405680dd14e5) (w 0x1cfc3a187470e2a 0x2c7437d40ad83de 0x1ba06ec19f0346 0x9bc58281410856))) (q (q (w 0x1be39587230dc2 0x67406741e7803a 0x840af40cf83f2 0x1eb43b486ed0043) (w 0x6020f6c7ad0eea 0x106441c41238246 0x6142bb84e90c2a 0x137c084873d0156)) (q (w 0xd40f6873d0246 0x5b427f81788157 0x1dd4376876902be 0x5e607281238236) (w 0xd405581b30156 0x1bb43b481408157 0x162c1f941418f5a 0x2ac00e80e90282)))))) (q (q (q (q (q (w 0x1ca408d87228157 0x2ae01a80ab0237 0x4c4376801701b5 0x1eb453882ff1962) (w 0x5e415481850302 0x12aa055c0ab0a72 0x47c00f8443096a 0x22b4209817d04b6)) (q (w 0x1cfc372874b0e7a 0x46a00fc0350156 0x60a00fc01f006a 0x2ae1f181e50eb6) (w 0x14bc21685c10769 0xb242d684250a6e 0x127c2518437072e 0x1bfc27f853081b7))) (q (q (w 0x144c2878117085a 0x125406d84a714e6 0x39406a80ab02fe 0x57415040ab8552) (w 0x1f340e3824f051e 0x109c1f389e51082 0x14dc09a86590c4a 0x310c45b849509fe)) (q (w 0x14e415480ab00fe 0x39407080e90996 0x60c38a84968157 0x1cfc0af82b900f2) (w 0x39407088ad0dca 0x7405580db8e96 0x13a055c01f01d2 0x13e24f84a3089a)))) (q (q (q (w 0x1d41f1837b05fd 0x46e154818514e2 0xbfc15582b902bd 0xf8c14c8283038a) (w 0x29c403a807900fa 0x1d2c372873f030a 0x32da055c0ab0236 0x143c53984e302c2)) (q (w 0x12941d78501094e 0x7c06c80d508aa 0x366074801d0156 0xe5402e80511571) (w 0x54202ec03508aa 0x17400e83f3095e 0x604092812b0046 0x162a02ec01f006a))) (q (q (w 0x144c09284e3029e 0x17438a81810a22 0x3640558c33003e 0x2ae257816880bb) (w 0x2e8409880cf05fd 0x13ec26e40cf8552 0x188c20480d98d4e 0x46e1f580350532)) (q (w 0x22dc622812501b1 0xfac08d83e3186e 0x13c24f84570dc6 0xd439b802f0e36) (w 0x1c8c00f80ef01aa 0x1cdc010805d006a 0x17437087230e56 0x9240774021806a))))) (q (q (q (q (w 0x7c02e8021009f 0xae4557401f806a 0x8611085a90ad6 0x20f202ec9c50879) (w 0x3663ba868f0b7a 0x9cc3e685190195 0x9ac162837c8197 0xb542d5411b850e)) (q (w 0x46c3e680cb0a32 0x7340e384ff0cd2 0x4c418883d900b2 0xaa410882fb02f6) (w 0xa407481890a72 0x7c01e801d006a 0x29dc1fc84c88197 0x232448783990746))) (q (q (w 0x227c2c5811f8096 0x1d1c64c82110283 0x3a4065873f0dca 0xf400e80350052) (w 0x7141af40cb803e 0xaa417d831100b2 0xd401480e90312 0x18a0a8c03d003a)) (q (w 0x1d1c3a5858b0b7a 0xf40a8873f0dca 0xf8c01a801f0052 0x19a40b840638196) (w 0x4c427f821904c2 0x21744f281930672 0x32e0e6819d0552 0x32c046817b1891)))) (q (q (q (w 0xbec18881890236 0x7402c82a901d2 0x23601a8029007a 0x7641ec87690231) (w 0xf400e80e90272 0x46618889208197 0xf6c29684a90769 0x10dc57a839914ee)) (q (w 0x198427081c30416 0x14dc27f83d70cd2 0xf6442081cd0042 0x4940bd81350262) (w 0xf400e803f01d2 0x7407486e90996 0xf8c0318539007a 0x8601a801f0052))) (q (q (w 0x7407480cb0dd1 0xd40148021007a 0xbfa010c3e3003e 0x1ac2c681c518fe) (w 0x4940bd81d507d2 0x1ba401e801d01d2 0x7426f83e301d2 0x7c0a28029007a)) (q (w 0x1ae01a80630042 0xf5c1cb828d1379 0x7643af889f14fa 0x1ba41f1817b0272) (w 0x7401a802901d2 0x137c1f1801f007a 0x8603580630042 0xccc338850710d1))))))) (q (q (q (q (q (q (w 0x71421b82ff14ee 0x19441fd8aa10c2a 0xf400e802901d2 0xc440e2831a80d7) (w 0x11f2065c2fb05fe 0x10dc2488a770952 0xf5c1ed852d09c2 0x68419b856b0ace)) (q (w 0x4c409a812501d2 0x7401f806b0a2a 0x2f42035c029007a 0xbf419e811b8622) (w 0xa0c14081c5042e 0x3a40c4818700ea 0xd4014803d003a 0x3a403580ca828b))) (q (q (w 0x7414c81450312 0x18c01a8029007a 0x47a035c01f0042 0x7643b4889f0f3a) (w 0x5140bd813900d6 0x62414c80cb0342 0x7401a802901d2 0x1ae010801f007a)) (q (w 0x2dc53b811d0f61 0xc443528437017a 0x71417f82fd053e 0x17432887730562) (w 0x8403584df0602 0xd401480e90312 0x18c00f803d003a 0xf40a0801c8043)))) (q (q (q (w 0x1b9439f80350052 0x32640c3801f0042 0x7401a802901d2 0x7c1f18021007a) (w 0x175421b802a80d7 0x1d2c2c5810b14ee 0x74372873f01d2 0x1ac3a3402b807a)) (q (w 0x46c2ee406b8042 0x6243a2802b12a2 0x1d1c14c80350052 0x1ac2c5874b00c6) (w 0xae00f803d0042 0xfec39e8715133d 0xac26f868d0dce 0x1ac14c88210e96))) (q (q (w 0x7c01e801d0042 0x2eec58e401f80c6 0x864b787310e66 0x6740e7877709c9) (w 0x8415487b910ae 0x73c02c40218442 0xf400e8029011a 0xd4010402b806a)) (q (w 0x79a010c00f003e 0x14841f1802101da 0xa82031c035003e 0x6d4132406b8eee) (w 0xa2c14482ff0666 0x374035897b039e 0x12c418f408d826a 0x2ac0348a610c6a))))) (q (q (q (q (w 0x1bfc1bf85330612 0x3c1108035011a 0x2334098812501d2 0x2361f189c300f6) (w 0x2de145828904c9 0x3b400e808d00c5 0xd429083e30042 0x1ac3c64063803e)) (q (w 0x88442683d9011b 0xa1c5e582fc817b 0xd3c046897b039e 0x5ec087882b0342) (w 0xd40148189017a 0x18c046c02901d2 0x148401a80ed003a 0xf8c010800f003e))) (q (q (w 0x1ca41de81b88043 0xd4010892500c7 0x1bb43b482a0817b 0x14f208dc13903b2) (w 0x1ac05b852b0a52 0x1ae11082710342 0x1ac08ec0570ee1 0x7407282f700ee)) (q (w 0x23340c0810f0306 0x3c00f80bd0236 0x72010c02107c6 0xf8c010803d011a) (w 0x86007801f006a 0x3c4d0854f0e6d 0x7c01a87330e5e 0x15f40ca879080d7)))) (q (q (q (w 0x11a4223408d803e 0x145c05ec5af0b56 0x39427f8661011a 0xaa4098813901d2) (w 0x8743ca408d81ba 0x145c2d580d70afe 0xbfc00b8261019e 0x37404681851742)) (q (w 0xaa4098813504d2 0x23600f82a9063a 0xb5a067c01f0f21 0x137427185110862) (w 0x2c742b4852907ae 0xabc4a840d78afa 0x35c19b8335043a 0x12b40558131026a))) (q (q (w 0x37409280e90612 0x2ac0678155001e 0x234076801d01d2 0x840078521006a) (w 0x22ea046c01f00d6 0x35e3b480cf8a62 0x61400c880f1961 0x35c27f80e503a2)) (q (w 0x764376857d0aa2 0x3c09c808d0f6e 0x1b2046c01f00d6 0x17e43c885bd0ab6) (w 0x145c3c6877706a6 0x110c000865d017a 0x794126819f044a 0x132c076885d0552)))))) (q (q (q (q (q (w 0x1db2000c01d006a 0xae4067406d80ae 0x11c0228568819f 0x15c2a88769019e) (w 0x3c06e81830afa 0x35e0c080e501c2 0x394000806d023a 0x23340c0801d01c2)) (q (w 0x1ac0078521011a 0x1c453b4001803e 0x32c2578195053e 0x1e342be82990f22) (w 0x62400785210eda 0xa400e80e90042 0x7c01a8001007a 0xf5c602406b8272))) (q (q (w 0x10dc15784e1043a 0x1642d785ab033a 0xf400e82a90a2e 0x4d409280350052) (w 0xe8400e40718262 0xd4c2e4408d807a 0x12bc33a890d10d2 0x232432685070952)) (q (w 0x74074808d0416 0x1c409881390052 0x1e6a038c035007a 0x3a40078071086a) (w 0x401e8029003a 0x32c2038c06b006a 0x764376876901f6 0x740358071011b)))) (q (q (q (w 0xd4000803d0052 0xa640a2406b8272 0x6010800100d6 0x494154813b1175) (w 0x1bdc3bb8131026a 0x6c40b740218f1a 0x7c01a872f0f22 0xd4397878d0042)) (q (w 0x86000801f0f6e 0x1ae1eb817f113d 0x1ac0c283c905fd 0x148c09281d50552) (w 0x1e6a035c001003e 0x1bfc3bf816d02be 0x1762035c13500d6 0x16f45ec8437005a))) (q (q (w 0x32c406c854f0be6 0x40668b25047a 0xaa400f85230042 0xb609c806b03b2) (w 0x1642568017019d 0x7462680b31386 0x7643768769005a 0x4c409a813900d6)) (q (w 0xee40674017806a 0x9bc44f807d0f3e 0x1ccc49281d507ae 0x148c00b872b0dc2) (w 0x494000801f006a 0xd9a00bc131026a 0x614660838d01ea 0x35402884e3020e))))) (q (q (q (q (w 0xb61ca814f0046 0x7c016810d0039 0x61400c880e805b 0x32c409180e503a2) (w 0x4ac092802d03b2 0x6600b80210272 0x5c00c804f1249 0x9340994017806a)) (q (w 0x794070819f008a 0x3aa00cc01510ba 0x12dc25d84bd0836 0x153c2ec8b5f1246) (w 0x1b84395873716b6 0x29c1ab806f006a 0x2c9410b833f067a 0x1cbc00a8523019a))) (q (q (w 0x6040c180190e66 0x158c1348017003e 0x28ca00cc0350002 0x138c341856f06a2) (w 0x115428084a70a1e 0x40400e402181da 0x3540c180750042 0x7c01a80190302)) (q (w 0x48c00cc001002e 0x5c0c08183002a 0x6400b803500c6 0xb544a781ac802b) (w 0x8640fd83850626 0x73c4268c3b148e 0x19a433080bd0a32 0x4c40bf8c4309fe)))) (q (q (q (w 0x3942658563026a 0xaa40008a7101d2 0xf8c45b801507c6 0xb441be4017802a) (w 0xc440cc8c3b050e 0x291c0bf885b042e 0x1edc41982ff10ae 0x148c1f180350272)) (q (w 0x5c45b82a9003e 0x600a83e30002 0x5e19b80b70f81 0x22dc092816514e1) (w 0x5d41898cb08033 0xcdc10c828b05f2 0x5fc072884d1876 0xd400f88330f6e))) (q (q (w 0x5a010c1390dda 0x840c282ff00f6 0x1edc0ec88330ed2 0x7c01a8139026a) (w 0x860d18114802f 0x400c8017116d 0x22ea000c01507c6 0x4944928c3701a6)) (q (w 0x12f4071401787c6 0xf8c00b88b68033 0x400a80350e66 0x5614c80ca8003) (w 0x5e0a8802b07c5 0x1e44257811f113d 0xb63bb86f70f1a 0x11601e81d70039)))))))) (q (q (q (q (q (w 0x114027c67111b5 0xa400e80e9005a 0x1160bd8035007a 0x119c15384f508f9) (w 0xa64464848d0196 0x1e44257890f00f2 0x6243bb86f70f1a 0xf4014801d01d2)) (q (w 0x1340654051806a 0x62438382990742 0xa401e801d01d2 0x3ec00e404d806a) (w 0x14421a804c80b3 0xf400e80e9030e 0x114026c0350052 0x7c00080170996))) (q (q (w 0x73c3f8884c802f 0xa4016801c808b 0x5ec00f8035007a 0x74074817b008a) (w 0xf400b83e30052 0x1ba2016c0350002 0xf8c016804581d2 0xa401e801d002e)) (q (w 0xf8a00bc0350002 0x624154802b002a 0xf4014801d01d2 0x1eda00ac0350002) (w 0xa400e8139011a 0xd4000803d002e 0x23c420a4017803e 0xf400e87070f0e)))) (q (q (q (w 0x61c0268051086a 0xa401e801d01d2 0xf402c402b806a 0xac02283e2805b) (w 0x7400f8015002e 0x401a8029007a 0x61458982fe8003 0xf4022801c802b)) (q (w 0x154c4ed40178052 0x300c4d080e70496 0x1d1c3a2873f07aa 0x22ec23584010e2a) (w 0x25743a381770f52 0x7c00087430e8a 0x2b40b9402b84d2 0x22ec0cd84e30e7a))) (q (q (w 0x1d1c372873f14e6 0x7c0158045824a 0x3b4057404d8002 0x233400e802b00a3) (w 0xd42908723009a 0x1d2a015c001003e 0x1c8c0e787450fc2 0x13600f8743006a)) (q (w 0x148407480510039 0x13401a8723003e 0x43a3802b07c6 0x1dc16782ac80a3) (w 0x61417f82fd00f6 0x73c02680510302 0x1c8c3a1802b07c6 0x43a3801f006a))))) (q (q (q (q (w 0x1cfc016874a8057 0xd439187430dca 0xac026c747003e 0xe5c096402b8002) (w 0x4dc02b4051894a 0x14f422a80210e7a 0x13e445e402180a2 0x840e582f516be)) (q (w 0x743a580190a9e 0x35407480e501c2 0x158c39187430dca 0xd400087470056) (w 0x1140c04021803e 0x134000801f0042 0x98411540218002 0x213461d80490496))) (q (q (w 0xae07080e502fe 0x11615c815f0e95 0x401a80db0e45 0x60c025889e8093) (w 0xaac022404b80f2 0x5f41f18299002a 0x6040c280431932 0x1c8c372873f0092)) (q (w 0x5601a80010042 0x74074858b11b5 0x7c3a18015007a 0x600080350e46) (w 0xc4c18a84931179 0x1b6c46788ad0a9e 0x1ef4539851108d6 0x435f86d30dae)))) (w 0x2b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523743),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1917034),(9,124257364500594),(10,1035930176594567200),(11,819680972919529498),(12,66528037380128),(14,1753174),(17,1277980),(18,1908873),(20,12214255649),(21,2150190451166623591223145204506647),(22,36574175471428931785343009),(23,119309226369078),(24,116006597845042),(26,183),(30,1761313),(31,15704342561),(32,118210050277488),(37,62124554706955),(39,963831899821367318),(41,517972787932028935),(46,1058472920589451378),(47,1058472918575571058),(50,810742502202245153),(51,1349352994639156642906103900454243700136312866),(52,31339235852329),(54,69521278376587312035520538),(57,111611974221965),(64,810728206537638002),(65,9597673518),(67,12550774830),(68,101716369547403),(69,102815948431406),(71,127008760717358),(72,981870486713802783),(73,85215305523222),(74,936845489785110664),(76,119311441690777),(77,68613440133636077340803186),(78,4665253821462920873272096546086938),(81,14698045552),(85,8080218887670598983702),(88,120409074057373),(95,8486484176280622923806),(98,34458075613204024203460640),(99,1941645),(100,508965588342202383),(102,129208052736173),(104,842266599142604915),(107,4746623654095551537351489654874138),(111,117659959230487),(119,14362787894),(120,579421831557859770561139564570),(122,1035946122064060530),(123,972895731106128019),(124,1053905542240329827),(126,1053968771272605783),(129,4665251348907019353555904210657302),(130,10469253151),(131,121510733349021),(132,1058472920454586482),(133,299615645498839314926544371745),(136,544983387358887967),(137,85767275937822),(139,827480),(140,833213763510747167),(147,123614694350583922761637902),(148,990912328102273181),(151,544985588529577999),(158,222846737750257574251306500102),(166,10469965856),(169,6174728224),(173,34760307072588737579048989),(174,925797),(175,224308493058080),(177,8338914727844826472562),(179,8486344543255389225080),(181,98968060395688),(197,36574249298940924825133088),(200,58830449238061),(210,91819019944070),(211,94018043199622),(212,7896026166510773067802),(213,124804368777350),(215,14905419600110310195234),(216,8670956121167034720288),(221,264949393471234821048244518918),(223,247603725516224686323537100806),(224,810746351097077906),(225,194621209362531),(228,103366643605651),(233,102816082419832),(234,1058470171944501402),(235,62129319895054),(239,14831984672),(240,78617161973782),(245,702628070041542716),(248,50583239811104),(249,1035927981531652239),(251,8080619722331086118926),(258,71032952232041246404968562),(260,128104447197230),(265,4464630041924313251928),(275,128657490796574),(283,47834124779550),(288,117655462436947),(289,70730241085226080816947315),(290,1053937981860438154),(292,986406528108871734),(299,102816686645408),(304,1823976541990764550),(316,1053962721878720659),(329,102816081518622),(344,129202415288454),(347,102816485367922),(350,842269349062525062),(352,102816350888050),(355,819754100241612915),(365,127004934782991),(368,842266599142613106),(373,851283145722814632),(386,126454038577185),(387,15704326174),(389,517970588104056854),(390,8486484121852985401366),(395,11611119768),(398,1053968764360327218),(400,14629994526),(401,70730241085215083955568755),(402,544750443698991235197847158899),(403,80273610948722),(407,4243233072144527474714),(413,4243161012350258241551),(429,66526628208672),(435,80273610948623),(440,8486186887577724444727),(444,6936818041613542752371),(448,71032915280023898566049906),(451,1824012830304206920),(456,1035927977369919530),(457,96768432914478),(461,1053892896446726170),(467,126449676247070),(469,83569057988638),(470,1017933926738837618),(472,463918595878346783),(479,98967590625448),(483,517972787932479526),(489,8043744285425212391538),(494,8043622688235273388188),(497,1425454),(498,517972787127312415),(504,15638077608),(507,1058472368820052110),(509,124259511984242),(514,13060808273374600577066),(515,14315155341340563955801),(519,101716369547399),(520,126450682568733),(527,2028471244718820400110454425509915),(533,630816),(538,66527366406166),(547,12470404365078758055954),(549,995410979054829682),(553,1053963273782313099),(554,120410953375858),(557,120410684416114),(559,120409073991837),(561,66528037535831),(567,1040455772965273766),(571,15704219683),(573,2312410113914579781912430284816390),(576,119852673269789),(577,10201276503),(579,8633923006042299809964),(581,1035927975759634514),(585,34156176172663297475412002),(588,11879653422),(589,981884779694047264),(605,299611715936415142285970522137),(608,1035927976699158551),(611,14942272545964605792262),(623,129208120270962),(629,10469900321),(630,11141234734),(631,842271545871089778),(642,2353039321117306767891224297152546),(652,194620672491619),(654,15705333875),(655,124808731189362),(656,15705358563),(657,15436898419),(658,2454458798287142515702087429718050),(659,222657816272968),(675,1017933926604423282),(676,102816485294194),(677,7248633891),(678,5608355197188225351705),(683,544992186337779753),(686,13282160193960348811304),(687,15638249672),(688,1058472918575865991),(699,6107562016),(710,127008761258150),(714,124259646742642),(721,950359589014364275),(737,63228495716405),(741,1017933926738862194),(742,6899902032168378056819),(744,16443408564),(753,846779544618819698),(761,66528171671602),(763,124256894992498),(769,1450030),(770,1040455768535548038),(771,986407080079450226),(772,1099002568590942322),(774,66528306159728),(783,222108463186019),(787,986406527370879090),(790,14630715485),(792,247605237042488134778759692312),(801,3187015),(802,1017931727379685490),(807,127008760848519),(811,127008761127078),(813,3187027),(815,80273610948638),(818,990912327095312498),(823,12027736550504988753992),(827,8670956114024571551858),(828,6936818041062914310258),(829,66528037658716),(845,6936818044912748806259),(853,1058473471284396146),(854,8634058074442594238490),(864,102815746990234),(879,842269898684211353),(884,25840603840534),(892,15704367134),(896,14832845001),(897,8080637785666051260531),(903,544998784414605404),(907,8670960626972531286130),(909,1040450275608019079),(911,1017931725836279922),(915,8486475169636828995731),(922,102816485163122),(934,71031291772857637833588850),(940,70730646931632087343439962),(942,101708516966422),(947,986406525491798130),(961,58829979230234),(962,8634062633022300176498),(970,517973337956999210),(972,8486484121854327742506),(976,119856968728666),(984,14362542169),(986,544999334170386520),(990,663582),(991,3732409073848838952774638649884808),(992,463901001410535466),(995,819740904289927259),(996,1040450275608043655),(999,66526292607008),(1000,1044962121572802695),(1004,66527701721141),(1005,544998784414605372),(1008,4464630041924447559718),(1018,33853022344527157685223464),(1022,117659958714422),(1024,12617851033),(1028,102816283861146),(1030,63778855542829),(1031,544997684231585830),(1033,1053905541636317214),(1038,1058470171877408940),(1039,247723820176367641),(1044,15906513068),(1050,102816753819802),(1055,7852679198),(1060,59380809293866),(1061,684613667639451678),(1062,463901001343385614),(1063,7785512989),(1064,129207784136843),(1068,990912328639144083),(1069,8043600154838469697559),(1071,995408228329308296),(1073,463901551636135983),(1076,62129588371516),(1085,8633918497494601515146),(1087,1040455773166362759),(1089,102815948423322),(1095,120410617782426),(1097,102816686669981),(1098,66528171720760),(1104,62129588420682),(1110,8120770592),(1114,990895282651873428),(1115,25840670990362),(1116,111061144649821),(1117,7584055328),(1126,391843406298734618),(1127,1035891143797571614),(1129,66526627758105),(1134,5905842205),(1142,7584047136),(1151,1058466873409683661),(1152,1058449279075721355),(1159,7584055384),(1160,262473514905490751869279600710),(1165,986403780672577675),(1168,391843957598208031),(1173,47833453879321),(1180,1040449725516660871),(1184,129207784677578),(1186,129205167038618),(1197,517963990765395997),(1205,66528171884636),(1207,8634112154473641828406),(1220,5368971293),(1221,8560329705972183711912),(1248,66528171753532),(1249,391843406298734606),(1270,1058448728716075162),(1278,102816485294234),(1285,8670987648018593210506),(1294,409845160357371918),(1305,1035946125889290374),(1318,1058470169796755610),(1319,127008760782983),(1336,25840670990358),(1337,7584022560),(1338,14630453280),(1342,43985163116575),(1343,8053784608),(1359,986399381686542483),(1372,1053962723422060682),(1373,14631010397),(1376,53199082463666751589662856),(1379,6789163015433339715732),(1380,102816149790859),(1385,96768768680071),(1386,96218677321863),(1389,10201276446),(1401,15638143144),(1403,14630494238),(1410,12214476854),(1420,10469744721),(1434,1058449279075877039),(1441,85768148811808),(1449,124806650757288),(1453,100063410806838),(1455,544999334170386488),(1458,1058466323049701515),(1469,995413729242972310),(1474,120410617364555),(1479,127005338452137),(1480,8080516174183870578843),(1482,12685107230),(1484,127001244287006),(1489,8375664084311025746090),(1503,1035926881885814886),(1520,65894279435249244284600468),(1531,129207784399023),(1537,517976086736068650),(1547,85215305531423),(1552,1040455770481934478),(1556,96768164479022),(1558,10469244958),(1562,7896026202245907611679),(1563,100059182391311),(1565,463901001410535438),(1569,3154403342),(1574,8043744286519219970071),(1576,94011398602766),(1578,6494015110253986824332),(1581,85214298890254),(1601,66528171802674),(1603,4243233079294842822703),(1613,7583563805),(1622,10470228001),(1632,10201301024),(1647,47831910178841),(1659,117657945645088),(1660,7583875086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x22ec1d0815d1221 0x7e25684a9085e 0x20fc293861f0b55 0x1ef415480190a22) (w 0x1b3c36386db0dae 0x542b185390002 0x10e3de82368043 0x54c31684af14e9)) (q (w 0x12622b80f6808b 0x199c29381f1070d 0x20fc2f985ab0a32 0x10ac36786db115a) (w 0x14600086c6809b 0x89c20386430cdd 0x114a02bc6cf0d9a 0x15c024865f0062))) (q (q (w 0x129c56d84e30f92 0x1b6c53988bb0032 0xaa429c86d70f7a 0x540288001090a) (w 0x7200ac021001e 0x5600080150086 0x15dc0d8801f0039 0x1b5c3de8a730642)) (q (w 0x542b18b990da6 0x20340d740158002 0x156c2e985270fb2 0x29cc45688bb0afa) (w 0x1b1c36b86db060e 0x3c00086cf0d7e 0x199c2024015802a 0x31429384170742)))) (q (q (q (w 0x22b43e784af06b6 0xd400a86c48033 0x153436d40158002 0x2e142b5401f8cfe) (w 0xdc2010c5af086e 0x6ac3024031901e 0x12611d83e28087 0xf8a028c1e907c5)) (q (w 0x9fc1f1405783b6 0x18e134824480b3 0xf8a035c28507c5 0x9a4042406f8472) (w 0x1de0ee83e280e3 0xf8a03cc2691315 0x2b541f1407d8382 0x23650583e2810b))) (q (q (w 0xf8a056c2eb07c5 0x2e441f140af9746 0x2de56483e28167 0x21ea05ec67907c5) (w 0x21fc1f140c584d2 0x33e3e883e28197 0xf8a069c2690485 0x2cd41f140d993da)) (q (w 0x37613481f281b7 0xf8a071c26904f1 0x2b4c1f140e78526 0x3b63a683e281d7) (w 0xf8a07bcbf707c5 0x15841f140fb87ee 0x4360b383e28203 0x121a087c1d307c5))))) (q (q (q (q (w 0xaf41f1411584d2 0x47661083e28237 0xf8a04dc09b07c5 0x9a4102411f971e) (w 0x33606683e28247 0xb2095c03d0039 0x1b4c36b86cf0d7e 0x54000812d8db6)) (q (w 0x24ac018869c8263 0x320a018c12b0742 0x14e45cc85190552 0x203441f81c28267) (w 0x15f43ec81af0322 0x156c29386670266 0x14e4487810b0ab2 0x12bc36b86cf0d7e))) (q (q (w 0x4363812b0db6 0xd43628131002a 0x14a42d540018002 0x81c03c40158a5e) (w 0x4c626f80250d56 0x128a07cc0f90f19 0x1fd2099c4a7072e 0x11540fb41358b06)) (q (w 0x4e61988000826f 0x42e68c5b0cbd 0x429180f68277 0x3641f786768283) (w 0x164059805701da 0x21c2a48b530932 0x50400080f70092 0x138c1eb812880af)))) (q (q (q (w 0x1e442be896b0ad2 0xa7c18e80210a2e 0x8600081470162 0x39a059cc030f21) (w 0x106409340e7831a 0x3e40af89890ad6 0x1ccc37f877f0dae 0x2cc3cd40ed9936)) (q (w 0x49c07380ec824f 0x85c00780210046 0x117c00040218002 0x39e07380008253) (w 0xa8c42784b70269 0x10ac45688dd0aae 0x1e3407c831d0c1a 0x53409acc9b0e66))) (q (q (w 0x3c094802301ce 0x2010c0570042 0xadc0004141856a 0x5361b08000828b) (w 0x20a7c2350001 0x1240004151847e 0x55627780008093 0x20a5c14b0001)) (q (w 0x51c00041498292 0x57e1a28000828f 0x20a1c1430001 0x4fc000416186ca) (w 0x5961a38000827f 0x20b3c34b0001 0xd3400041698692 0x22e045800082db)))))) (q (q (q (q (q (w 0x2037c06f0001 0xb04000416f86c6 0x5ce1a0800082e3 0x20bac2330001) (w 0x240400041778686 0x5ee4a2800082f3 0x20bec8590001 0x2934000417f85c2)) (q (w 0x64e48d80008323 0x2068c0d10001 0x220c00041958bc6 0x23604680008337) (w 0x20cfc8350001 0x2b400041a196ca 0x68e54f8000815b 0x20d6cb950001))) (q (q (w 0x199400040af815e 0x2de05b80008363 0x209ec1390279 0x95c00041b39126) (w 0x2f605e8000836b 0x20dcc6df0001 0xf7400040c5818a 0x70e34d80008383)) (q (w 0x206cc0d90001 0x202400041cb8d82 0x36e06d8000839b 0x2071c0e30001) (w 0x21c00041c98392 0x7462e68000810f 0x20e9c71f0001 0x152400041d98e6a)))) (q (q (q (w 0x3de07b800083b7 0x207dc0fb0001 0x40400040b18162 0x4e00980008203) (w 0x2086c10d0001 0x43c00041dd93fa 0x45608a8000821f 0x208dc11b0001)) (q (w 0xc9400041e586f2 0x26e04d800083cf 0x20f4c13908f5 0x104000405f80be) (w 0xae09c802a8003 0x29c054896f0b5d 0x57c3c2404181c2 0x126407540a7875a))) (q (q (w 0x2ac0ce81028153 0x2ae26580e903d2 0x1b3c36d80190da9 0x6c40d380110156) (w 0x85c265815309c6 0x29c00e80ef0023 0x15c010852100de 0x172c32280808033)) (q (w 0x114a053c45502c6 0x115405385d10b2a 0x1484053c5cb0c12 0x6b2055c02100ae) (w 0x3ae08681670222 0x4940a388cd1859 0x2ac00e80ef01d6 0x6e435e40198032))))) (q (q (q (q (w 0x122c24c8483095e 0x2ae40ec8437077e 0x8a055c06f0116 0x39c09580ab028e) (w 0x86010801900ae 0x1ad435086b10059 0x4a407384eb0d7a 0xd400c80290042)) (q (w 0x1b6c1d887908033 0x7424587fd095e 0x15e05483be8043 0x2702055c4370041) (w 0xcb41df40eb9576 0x300c39741038656 0x4e62be87988223 0xa7c0b44163863a))) (q (q (w 0x3b4011816102c6 0x3b6093852301ee 0x10fc05f8c4d0619 0xf40958021095e) (w 0x3c09380ed017f 0x6410b852301ee 0x6760e5802281db 0x43429180f7026a)) (q (w 0x148c07b800f017e 0x2fe00c80ed021a 0x3b604581d900ad 0x46a086cb050935) (w 0x11400e81d301da 0x640248521017e 0x12640dc802281db 0xc1406f8434834f)))) (q (q (q (w 0xefa0f4c12b007a 0x7a404581d9034e 0x3b409580e701fa 0x3b605f80190092) (w 0x70404280b70101 0x640e5819b00fa 0x3b40b681dd02fe 0x233400e407d817e)) (q (w 0x20636b87330002 0xbdc19787e10ee1 0x60400e816300da 0xc84093810d008a) (w 0x6403e8125001e 0x232042c049042e 0x180c0f2408d90a2 0x4d40118161032e))) (q (q (w 0x1e6c31688ba817f 0x234042800f017e 0x21600c807d0a46 0xc840c1807501f5) (w 0x2fe03e81250032 0x11400e80d700d9 0x2fc0408321021a 0x1f40928019010a)) (q (w 0x2343ac877080db 0x7a2040c523087e 0x76c0878b53034e 0x12404680cd01f6) (w 0x4ac010808101ce 0x4bc3b64021807a 0x61c2be854b005a 0x1b4a040c12b01d2))))))) (q (q (q (q (q (q (w 0x20604086bf005a 0x1e3436b809d0ee1 0x12bc08b80810dfe 0x494010803f01fa) (w 0x6403680290256 0x11dc20f401980fa 0x5742178a731176 0x584075810e8043)) (q (w 0xd400c403f869e 0x46c22b8ab88033 0x287442d406d8092 0x300c36a407d830a) (w 0x300c3b740818da6 0x2122042c7710eda 0x27636a86cd0df2 0x2fe39881110e65))) (q (q (w 0x1cca040c0810dad 0x33639b87310fb6 0x15e04580570235 0x21418583e50f15) (w 0x2ce0598796810b 0x3341df82db1385 0xd3c045814d035a 0x35e0738022819b)) (q (w 0x73401140eb8162 0x23c08d40ed81ce 0x6406c851d01f7 0x1b401f811c81fb) (w 0x3341df801d00ee 0x1474037808b029a 0x1406c81690032 0x7201fc0ed01fa)))) (q (q (q (w 0x22e40a988bb0002 0x1454073856b07ae 0x7342fb8023001e 0x85c01f80d903b2) (w 0x3ec00c403f82da 0x8a036c0490a3a 0x37c03e8b7b116a 0x30a403a81851002)) (q (w 0xefc04e80770932 0x2d40a080bb1572 0x12410b806d0186 0xfc0b9806f0116) (w 0x5c402b406d8032 0x15e01f806d028a 0x1dc24c865706f9 0x23c08d8141077e))) (q (q (w 0x1b60b9808b0032 0x147404d80a902a9 0x624073802300da 0xfc037804900ae) (w 0x744043800c80af 0x15c00c811f03ba 0x14405b81a480db 0x9740bf801900b2)) (q (w 0x166036805702ce 0x51402c811f02d5 0x6402b806d007e 0x47c1b980ac807f) (w 0x116c22581b080af 0x1b6c466873680b3 0x30b40d4801c80db 0x51c0a4811b0196))))) (q (q (q (q (w 0xfc28e81250032 0x129c240406f8092 0x1de0608023093e 0x32c08d80b9027e) (w 0x12428e803f0032 0x3c4356407d80de 0x494037807d003a 0x3aa037c049007e)) (q (w 0x180c0d9407d82be 0xcec011868f0206 0x4ac04580e7031e 0x1f435680e9030e) (w 0x494037812b0052 0x2bca037c049007e 0x181c3b380cf0412 0x60c03a803280fb))) (q (q (w 0x46a019c18101aa 0x1f600c814900fa 0xebc01280330139 0x12410b8051019e) (w 0x2f405c8076804b 0x49403e80250236 0x1bc00c803f02ee 0x54c2578b42804b)) (q (w 0x49400e806d028e 0x74022803f004a 0x51c06b4025804a 0x2f402884ec8067) (w 0x61c03a801902ee 0x274092812b01d2 0xfc0198029042e 0x124037802501ae)))) (q (q (q (w 0x52c0a482b0804b 0xce00c8101007e 0x116043814d16a5 0x940468019023e) (w 0x36a019c033007e 0x4ea019c0330c06 0x20c035404986ce 0x5240a5804900a2)) (q (w 0x126012803f0032 0x6409f81430085 0x1d4301839280a3 0x9401f81250306) (w 0x32c028869e80d7 0x1b34356801d0f06 0x1474024806b0daa 0xfc09280190066))) (q (q (w 0x114301837c8067 0x47c04380f7015e 0xcc01281890032 0x640478050808b) (w 0x114019851d01ae 0x5ac0b24033807e 0x47c0ed808700ae 0xd401280330032)) (q (w 0x1a7c278839a8033 0x1f1c3ba40258d9a 0x1c9c12084ce8067 0x1c0423c87a107ae) (w 0x22d45f084e31282 0x344008523032e 0xfe0b480b5029e 0xeac3d0868102b5)))))) (q (q (q (q (q (w 0xcc55d8cad11a6 0x34400803f0046 0x5a414f8015029e 0x1162498504807f) (w 0x2b0421480750845 0x12603983d70142 0x1466608b191311 0x12601180490332)) (q (w 0x20a455d80951981 0x1242b881d5018e 0x8c29181ad031a 0x54414e80390093) (w 0x5a40e6814f077e 0xe616381510562 0x1e2c3ed834f02d1 0xe4403f80b3109a))) (q (q (w 0xb1c01c80bf0102 0x143201cc2170032 0x27c51984290f62 0x79c10785a309c6) (w 0x6e40d981cd0392 0x240388161032e 0x53c006829d000a 0x63401d805080af)) (q (w 0xa7400481ad0092 0x15c0a7800d0046 0x33da004c0190072 0x11e41c583b30942) (w 0x28c0be888f0a06 0x15c002803f195a 0x7240a7800d1002 0x6400481690b46)))) (q (q (q (w 0x4e43c540058072 0x38c1c8807f109a 0xe400280bf0102 0x642002c2170032) (w 0x2b1a004c0050a46 0x1dba006c32d0332 0xc7401987db03d6 0xa7c05a80bb001a)) (q (w 0x5b40b5834f01c6 0x72c0cd81c303a2 0x1600280190012 0x260c2802b0305) (w 0x22015c21702cd 0xce03f80099886 0xe6151831305f1 0x9842ab852b035d))) (q (q (w 0x88c10d8517190e 0x2134004804101ca 0x73c01c81851886 0x196c26384468013) (w 0xf042ae866b0cda 0x22542ed85ad08ca 0x16f40e382f505ee 0x7f42ed403f81ca)) (q (w 0x9d413b81bb062a 0x6fa01cc03f0072 0x15ac0298583008e 0x1060dd884d0f2a) (w 0x156423383fd070d 0x16742cd896b0cce 0x16ac14485870a32 0x542de85f300ce))))) (q (q (q (q (w 0x1bdc3c68791002b 0xce1668033008f 0xa1c1be8199003d 0xa7c01986d30f82) (w 0x7740cf8169042e 0x158c00c8005029a 0x161c25d86308067 0x1a423285050b0a)) (q (w 0x153c2f98b5f0f6a 0x1cac370873716b6 0x7740b48217053e 0x1cbc39982cd029a) (w 0xce00c80050066 0x772024cc03001d 0x1260248051842e 0x155c155807b0081))) (q (q (w 0x3e43c9831d0012 0x12437f877f0f36 0x13743cc4009859a 0x138c2be856907ae) (w 0x1443c6878b0e1e 0x1b6a004c0090f22 0x1b5c36a81cf0fc2 0x2fa004c0090da6)) (q (w 0xcc004814d0056 0x11a004c0050032 0xdf414f82870f82 0xb340a6819f02d2) (w 0x140ee82170ac6 0x6400480290312 0x20407480848057 0x6f40ee821701a6)))) (q (q (q (w 0xf409580290056 0x1600c80050012 0x12004c8b70d89 0x112015c019182e) (w 0xc543da83b9096e 0x20fc467854f101e 0x1b1436b81cf0db6 0xac35f86cf0da6)) (q (w 0x233a019c2cd0032 0xefc40086db1096 0x10636b8177029e 0x1b1402081ad0385) (w 0xce00280330056 0x30ec2cb85270a21 0x6bc0e783c70776 0x170c36780810436))) (q (q (w 0x1b5c2a986bf1026 0x1b4c01986d5190e 0x1b5c06480190056 0xcc36a83c71026) (w 0x6401586d3039e 0x6400281250012 0xae3de87ce8013 0x10a019c9c30039)) (q (w 0x127c22b80d102a2 0xbcc00a40418e36 0x34200ac8950626 0x54051803f18a2) (w 0x49402084a714fe 0x3540708c430306 0x158c29c8485030a 0xce00480330032)))))))) (q (q (q (q (q (q (w 0xfe251839719f1 0xfc253801514fd 0x310c0c280d50ac6 0x1e6c0c58770802b) (w 0x3a400e80150efe 0x158c29c8033030a 0x2c200ac0090032 0x1ef40268113053e)) (q (w 0x14e400a80338642 0x6403f80090ac6 0x158c29c8032802b 0x4f200ac0150012) (w 0x8664d80210096 0x61407280e11886 0xe2019c0190306 0x1dfc3c9879b0c1a))) (q (q (w 0x38462185390066 0x60c4e1818501ca 0x54004807f0032 0x51c0f340158032) (w 0x138c0b081970067 0x1ef445d83210226 0x1a7a00ac0150dae 0x7c42781990066)) (q (w 0x104077401f835a 0x49408680d5005e 0xbe00c88b714e2 0x294010801b14f9) (w 0x1b845828a710306 0x1ca200dc7330032 0xbc00d402191da 0x1b140048019186e)))) (q (q (q (w 0x3540994009802a 0x10bc5388a7314fa 0xd400440158032 0x1384030816c8013) (w 0x68c381401b9572 0x41c0e2858d0ade 0x58414f81e705fe 0x6240a380b10252)) (q (w 0x3a40828029007a 0xbe004812b0052 0x4ac048895b0045 0xa1c18881b28067) (w 0x85c14f827305f6 0x1ba4092819d039a 0x55c09580e900fe 0xbc019c0290066))) (q (q (w 0x34a017c0190012 0x51c094832302ea 0xbc01e810501c6 0x2401980190012) (w 0x5c004402f8032 0xbc00281250032 0x149400f4005806a 0xc4c2718af709e6)) (q (w 0x42c44a82130ab6 0xd401486cf0d7e 0x4ac36d84af107e 0x1600480050dae) (w 0x1a3a004ca710031 0x1fc00288ed026e 0x92401040178032 0x1400c8cdf003a))))) (q (q (q (q (w 0x5a00fc6870e66 0x640028001103e 0x7c01a8019186a 0x2b6c5394017806a) (w 0x66a00bc0170dae 0x78c237401f82ea 0x19dc0b5854707d2 0x137c0588147028a)) (q (w 0xe3c1c04021800a 0x4c1938021103a 0x5c01e800509be 0xc2010c16102f2) (w 0x640108305039e 0x32b418b80350052 0x1d740d94021802e 0xa7c0a2816b053a))) (q (q (w 0x1400c8021022a 0xd401e80df0052 0x5c656831702c2 0x4240d08154802f) (w 0x1426f8455075a 0x140ef87168043 0x260748008805f 0x540004031803a)) (q (w 0x43200ac321000a 0x5619080150062 0x137c08481d30561 0x3cc49c4031800a) (w 0xe61f8809e8067 0x48419683770246 0x1409880170332 0x193c52780350032)))) (q (q (q (w 0xfec01fc32700ba 0x1426f805f0042 0x5ac1b98c548043 0x59c0cd805b00aa) (w 0x189c0c981d90036 0x29c01981ab0296 0x38c002803508aa 0x6e00b81990032)) (q (w 0x140a581d90015 0x340b087be8017 0x2c04488010076 0xc9c0a581d9003e) (w 0x66401a800501fe 0x293c04b400b802e 0x2ae40cd851f04b2 0x66400c8005018a))) (q (q (w 0xa6c00b80370006 0x1b4466802a801b 0xa740948ac08057 0x147c0b58063149e) (w 0x7640628ab9001a 0xc0cc80050032 0x3ba006c017006e 0x2c00681250056)) (q (w 0x38c01a801b003a 0x118a019c0210032 0x248426c86db09c6 0xf5c0b2829f0a3e) (w 0x14542b388a1042e 0xcc275857d0052 0x38c005800d028e 0x1400c801d001e)))))) (q (q (q (q (q (w 0x5bc010801b006a 0x5c0cc81b50622 0x293c01c80788077 0x6640db829b0076) (w 0x6c01a800b006e 0x5c00c802101c6 0x2b0407481e08073 0x194400829d035a)) (q (w 0xa401c806303b6 0x3409281470066 0x740058003006e 0xd400b81990036) (w 0x6401080e3000a 0x26442f88fe801b 0xc9c0178767006e 0x115407a81a10002))) (q (q (w 0x6640068005007a 0x1640ca4001802e 0x157a00dc00502e2 0x9c10a812107a2) (w 0xd400b801901ba 0x840d98ac08043 0xdc2078007053a 0xe00b81990006)) (q (w 0x1e001801b0015 0x6e002817b03b2 0x1b5c1d381cf101d 0x6436286d30db6) (w 0x3ba010c035001a 0x400e80210012 0x218c2604009806a 0x594010c29f05f6)))) (q (q (q (w 0x5bc0da814f0622 0xa400b81990032 0x1f042084027806a 0x76c1be8217050e) (w 0x2c2078003029a 0x51c0a480270046 0x66400c80050036 0x400e800d002e)) (q (w 0x601a80090052 0x49400f80110335 0x29c00e80ef0056 0x4002800d0a42) (w 0x4940ec8007006a 0x29c00e80ef0056 0x4002800d0a42 0x2ac55c4009806a))) (q (q (w 0x1429080a7003e 0x1c01a800d0002 0x3429080a703b2 0x1e01a8001000a) (w 0x6d42fb83110041 0x6640028019037a 0x76a008c035002e 0x2c008800300c6)) (q (w 0x2401480070296 0x29c00e801901c6 0x4002800d0a42 0xc401f4001806a) (w 0x1426f805f0026 0xd400080148007 0x1b4c01686da800f 0x8c0c686bf0d9e))))) (q (q (q (w 0x2601a802909d6 0x75c0bd81d9177d 0x3a40028187024a 0x2c027878c8017) (w 0xf400c80e900fe 0x4b401a80290256 0xa400481611002 0xd40018017000e)) (q (w 0x5640c680248007 0x2aec27588690046 0x40018007001e 0xa7c08c81b48013) (w 0x140ec816907a6 0x24c00b88010332 0xf4014812b01d2 0x400c8035000e))) (q (w 0x19ea002c00902c2 0x1436d86d715ee 0x8003001e 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h31 h39 h48 h55 h59 h61 h62 h72 h79 h95 h96 h97 h103 h112 h119 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z995 u148 148),(R u34 Z1922 34),Z3328⟩,⟨(R u72 Z329 72),(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3920⟩,⟨Z565,Z1369,(R (R Z2379 u112 112) u126 126),(R Z4010 u120 120)⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u34 (R u1 Z1666 1) 34),(R u62 Z2761 62),(R Z4146 u120 120)⟩⟩,⟨⟨(R u65 Z116 65),Z1038,(R (R (R u39 Z1980 39) u47 47) u167 167),Z3524⟩,⟨(R u72 Z405 72),Z1236,(R Z2220 u123 123),Z3941⟩,⟨Z616,(R u96 Z1421 96),(R Z2537 u97 97),(R Z4032 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1763 39),(R (R Z2885 u64 64) u184 184),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z194,Z1070,Z2077,Z3632⟩,⟨(R u65 Z450 65),Z1280,Z2243,(R Z3962 u79 79)⟩,⟨Z651,Z1478,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4058⟩,⟨(R u82 Z914 82),(R u34 Z1813 34),(R u62 Z2971 62),(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1119 82),(R Z2115 u97 97),Z3706⟩,⟨Z524,(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3983⟩,⟨Z703,(R u96 Z1527 96),(R (R Z2699 u120 120) u124 124),Z4119⟩,⟨Z952,(R u39 Z1867 39),(R u62 Z3194 62),Z952⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1000 82),(R u98 Z1938 98),Z3488⟩,⟨(R u72 Z382 72),Z1186,Z2179,Z3924⟩,⟨Z599,(R (R Z1389 u95 95) u123 123),(R u48 Z2450 48),(R Z4014 u124 124)⟩,⟨Z777,(R u98 Z1735 98),(R u62 Z2773 62),(R Z4150 u124 124)⟩⟩,⟨⟨(R u65 Z126 65),Z1046,Z2011,Z3547⟩,⟨(R u1 Z421 1),Z1248,(R u48 Z2224 48),Z3945⟩,⟨Z620,Z1428,(R u34 (R u18 Z2551 18) 34),Z4040⟩,⟨(R u82 (R u65 Z864 65) 82),Z1780,(R (R (R Z2933 u59 59) u61 61) u185 185),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1076,Z2088,Z3639⟩,⟨Z486,Z1286,(R (R Z2275 u112 112) u124 124),(R Z3967 u79 79)⟩,⟨Z663,(R (R Z1496 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z4062⟩,⟨Z924,(R u98 Z1829 98),Z2989,Z924⟩⟩,⟨⟨Z281,Z1129,(R u34 Z2125 34),Z3774⟩,⟨Z531,(R u82 Z1332 82),(R u62 (R u48 Z2332 48) 62),Z3995⟩,⟨Z714,Z1534,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4125⟩,⟨Z962,Z1886,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z962⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1011 82),(R u98 Z1948 98),Z3495⟩,⟨(R u72 Z395 72),(R u96 Z1210 96),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3932⟩,⟨Z605,Z1394,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z4023⟩,⟨(R u48 Z790 48),(R u98 Z1740 98),(R (R Z2805 u120 120) u126 126),(R Z4156 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z1053,(R u48 Z2025 48),Z3582⟩,⟨(R u65 Z434 65),Z1264,(R u48 Z2230 48),Z3953⟩,⟨Z630,Z1447,(R u98 (R u82 Z2577 82) 98),Z4045⟩,⟨(R u82 Z901 82),(R (R Z1794 u97 97) u103 103),Z2958,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1089 18),Z2096,Z3651⟩,⟨(R Z509 u66 66),(R u18 Z1293 18),(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z3974 u79 79)⟩,⟨(R Z667 u79 79),Z1506,Z2653,Z4088⟩,⟨Z937,(R u98 Z1839 98),(R (R Z3017 u124 124) u126 126),Z937⟩⟩,⟨⟨Z293,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2145 98),Z3816⟩,⟨Z546,Z1343,(R u62 Z2339 62),Z4002⟩,⟨Z719,(R u128 (R u96 Z1645 96) 128),(R (R Z2747 u119 119) u125 125),(R Z4129 u120 120)⟩,⟨Z967,(R (R Z1900 u97 97) u103 103),Z3317,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1025,(R u39 Z1962 39),Z3505⟩,⟨(R u72 Z401 72),(R u96 (R u72 Z1216 72) 96),Z2211,(R Z3936 u120 120)⟩,⟨Z612,Z1410,Z2511,Z4028⟩,⟨(R u96 (R u72 Z820 72) 96),(R u39 Z1751 39),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4162 u120 120)⟩⟩,⟨⟨(R u72 Z173 72),Z1063,Z2065,Z3601⟩,⟨(R u65 Z443 65),Z1271,(R u48 Z2236 48),(R Z3957 u120 120)⟩,⟨Z634,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2594,Z4051⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R (R Z2964 u123 123) u125 125),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1108 82),Z2106,Z3670⟩,⟨Z517,(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),(R Z3978 u79 79)⟩,⟨Z674,(R u62 Z1510 62),Z2664,Z4114⟩,⟨Z948,(R u39 Z1854 39),(R (R (R Z3092 u59 59) u64 64) u188 188),Z948⟩⟩,⟨⟨(R u39 Z315 39),Z1156,(R u98 Z2154 98),Z3866⟩,⟨Z558,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2362,Z4006⟩,⟨Z723,(R u128 (R u96 Z1651 96) 128),(R (R Z2752 u119 119) u125 125),Z4142⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z3323,(R u18 Z972 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z997 82),(R u98 Z1932 98),Z3352⟩,⟨(R u72 Z332 72),(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3921⟩,⟨Z593,Z1370,(R (R Z2381 u112 112) u126 126),Z4011⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u34 (R u1 Z1668 1) 34),(R u62 Z2762 62),Z4147⟩⟩,⟨⟨(R u65 Z117 65),Z1039,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3525⟩,⟨Z406,Z1239,(R (R Z2221 u111 111) u123 123),Z3942⟩,⟨Z617,Z1423,(R Z2538 u97 97),Z4034⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1764 39),Z2912,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1071,Z2080,Z3633⟩,⟨(R u65 Z452 65),Z1282,Z2253,(R Z3963 u79 79)⟩,⟨Z652,Z1481,Z2636,Z4059⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),(R u62 Z2972 62),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z244,(R u82 Z1120 82),Z2117,Z3756⟩,⟨Z525,(R u82 Z1328 82),Z2329,Z3984⟩,⟨Z704,(R u96 Z1528 96),Z2700,(R Z4120 u120 120)⟩,⟨Z953,(R u39 Z1868 39),(R u62 Z3195 62),Z953⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1007 82),(R u98 Z1942 98),Z3489⟩,⟨(R u72 Z385 72),Z1189,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3926⟩,⟨Z600,(R (R Z1390 u95 95) u123 123),(R u48 Z2453 48),Z4017⟩,⟨Z778,(R u98 Z1736 98),Z2776,Z4153⟩⟩,⟨⟨(R u65 Z127 65),Z1048,(R u48 (R u39 Z2013 39) 48),Z3559⟩,⟨(R u1 Z423 1),Z1251,Z2226,Z3947⟩,⟨Z621,(R u96 Z1432 96),(R u34 (R u18 Z2557 18) 34),Z4042⟩,⟨(R u82 (R u65 Z866 65) 82),Z1781,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1077 18),Z2089,Z3641⟩,⟨Z491,Z1287,Z2276,(R Z3970 u79 79)⟩,⟨Z664,(R (R Z1497 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),(R Z4063 u124 124)⟩,⟨Z926,(R u98 Z1836 98),Z3001,Z926⟩⟩,⟨⟨Z282,Z1130,(R u34 Z2128 34),Z3793⟩,⟨Z536,(R u82 Z1334 82),(R u48 Z2333 48),Z3996⟩,⟨Z716,(R u96 Z1538 96),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4126⟩,⟨Z963,Z1887,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z963⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1012 82),(R u98 Z1949 98),Z3496⟩,⟨(R u72 Z398 72),(R u72 Z1211 72),Z2198,Z3933⟩,⟨Z606,Z1398,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z4024⟩,⟨(R u72 Z814 72),(R u98 Z1742 98),Z2871,(R Z4158 u120 120)⟩⟩,⟨⟨Z139,Z1057,(R u48 Z2028 48),Z3585⟩,⟨(R u65 Z437 65),Z1265,Z2231,Z3954⟩,⟨Z631,Z1453,(R u98 (R u82 Z2583 82) 98),(R Z4046 u120 120)⟩,⟨(R u82 Z902 82),(R (R Z1795 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1094 18),Z2100,Z3661⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z3975 u79 79)⟩,⟨(R Z668 u79 79),(R u62 Z1507 62),Z2654,Z4093⟩,⟨Z938,(R u98 Z1840 98),Z3085,Z938⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2148 98),Z3823⟩,⟨Z547,Z1344,(R u62 (R u48 Z2341 48) 62),Z4003⟩,⟨Z720,(R u128 (R u96 Z1647 96) 128),(R (R Z2748 u119 119) u125 125),Z4130⟩,⟨Z969,(R (R Z1901 u97 97) u103 103),Z3318,Z969⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1027,(R u39 Z1965 39),Z3506⟩,⟨(R u72 Z402 72),(R u96 (R u72 Z1222 72) 96),(R (R Z2217 u111 111) u123 123),Z3937⟩,⟨Z613,Z1414,Z2512,Z4029⟩,⟨Z830,(R u39 Z1752 39),(R (R (R Z2881 u55 55) u64 64) u184 184),(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z184 72),Z1064,Z2067,Z3602⟩,⟨(R u65 Z446 65),Z1273,Z2239,Z3958⟩,⟨Z637,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4054⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),Z2965,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1109 82),Z2109,Z3697⟩,⟨Z518,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),(R (R Z3979 u79 79) u124 124)⟩,⟨(R Z694 u142 142),(R u62 Z1519 62),Z2665,Z4116⟩,⟨Z949,(R u39 Z1855 39),(R (R (R Z3093 u59 59) u64 64) u188 188),Z949⟩⟩,⟨⟨Z317,Z1167,(R u98 Z2157 98),Z3868⟩,⟨(R Z559 u79 79),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2364,Z4007⟩,⟨Z726,(R u128 (R u96 Z1652 96) 128),Z2753,Z4143⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),Z3324,(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z998 82),(R u98 Z1936 98),Z3424⟩,⟨(R (R Z352 u79 79) u103 103),(R (R Z1181 u95 95) u119 119),Z2170,Z3922⟩,⟨Z594,Z1375,(R u48 Z2446 48),Z4012⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u34 (R u1 Z1669 1) 34),(R u62 Z2767 62),Z4148⟩⟩,⟨⟨(R u65 Z118 65),Z1043,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3545⟩,⟨(R u1 Z417 1),Z1242,(R (R Z2222 u111 111) u123 123),Z3943⟩,⟨Z618,(R u96 Z1425 96),(R Z2539 u97 97),Z4036⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1765 39),Z2922,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1072,Z2083,Z3635⟩,⟨Z455,Z1283,Z2258,(R Z3964 u79 79)⟩,⟨Z653,Z1490,(R (R Z2641 u119 119) u123 123),Z4060⟩,⟨Z917,(R u98 Z1827 98),(R u62 Z2977 62),Z917⟩⟩,⟨⟨(R u72 Z275 72),(R u82 Z1121 82),(R u34 Z2119 34),Z3765⟩,⟨Z529,(R u82 Z1329 82),(R u48 Z2330 48),Z3985⟩,⟨Z705,(R u96 Z1529 96),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4121⟩,⟨Z960,Z1872,(R u62 Z3196 62),Z960⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1009 82),(R u98 Z1943 98),Z3491⟩,⟨(R u72 Z389 72),(R (R Z1203 u8 8) u32 32),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3929⟩,⟨Z601,(R (R Z1392 u95 95) u123 123),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z4018⟩,⟨(R u48 Z781 48),(R u98 Z1737 98),Z2789,(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z128 65),Z1051,(R u48 (R u39 Z2016 39) 48),Z3560⟩,⟨(R u1 Z424 1),Z1260,(R u48 Z2228 48),Z3950⟩,⟨Z622,(R u96 Z1437 96),(R u34 (R u18 Z2560 18) 34),Z4043⟩,⟨(R u18 Z894 18),Z1782,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u18 Z894 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1081 18),Z2091,Z3642⟩,⟨Z497,Z1288,Z2285,(R Z3971 u79 79)⟩,⟨(R Z665 u79 79),(R (R Z1499 u95 95) u125 125),Z2647,Z4081⟩,⟨Z934,(R u98 Z1837 98),(R (R Z3012 u124 124) u126 126),Z934⟩⟩,⟨⟨(R u72 Z287 72),Z1135,(R u34 Z2131 34),Z3799⟩,⟨Z541,Z1337,(R u62 Z2335 62),Z3997⟩,⟨Z717,(R u96 Z1540 96),Z2736,Z4127⟩,⟨Z964,Z1888,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z964⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1021,(R u98 Z1950 98),Z3498⟩,⟨(R u72 Z399 72),(R u96 Z1213 96),Z2200,Z3934⟩,⟨Z607,Z1403,Z2488,Z4026⟩,⟨(R u96 Z815 96),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2872,Z4159⟩⟩,⟨⟨(R (R Z163 u2 2) u8 8),Z1058,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3586⟩,⟨(R u65 Z440 65),Z1267,Z2233,Z3955⟩,⟨Z632,Z1455,(R u98 (R u82 Z2586 82) 98),Z4047⟩,⟨(R u82 Z903 82),Z1799,(R (R Z2960 u123 123) u125 125),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1103 82),Z2102,Z3663⟩,⟨Z512,(R u18 Z1303 18),(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z3976 u79 79)⟩,⟨(R Z670 u79 79),Z1508,Z2655,(R Z4095 u120 120)⟩,⟨Z940,(R u98 Z1841 98),Z3086,Z940⟩⟩,⟨⟨Z300,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2151 98),Z3848⟩,⟨Z548,Z1349,(R u62 (R u48 Z2343 48) 62),Z4004⟩,⟨Z721,(R u128 (R u96 Z1648 96) 128),(R (R Z2750 u119 119) u125 125),(R Z4131 u124 124)⟩,⟨Z970,Z1905,Z3319,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1032,(R u39 Z1971 39),Z3517⟩,⟨(R u72 Z403 72),(R u96 (R u72 Z1225 72) 96),(R Z2218 u111 111),(R Z3938 u124 124)⟩,⟨Z614,(R Z1415 u32 32),Z2513,(R Z4030 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1753 39),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4165 u124 124)⟩⟩,⟨⟨(R u72 Z185 72),Z1065,Z2070,Z3603⟩,⟨(R u65 Z447 65),Z1274,(R u48 Z2240 48),(R Z3959 u124 124)⟩,⟨Z643,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4055⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),(R u62 Z2966 62),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1113 82),(R Z2112 u97 97),Z3703⟩,⟨Z519,(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3981⟩,⟨Z701,(R u62 Z1520 62),Z2670,Z4117⟩,⟨Z950,Z1860,(R (R (R Z3094 u59 59) u64 64) u188 188),Z950⟩⟩,⟨⟨(R u39 Z318 39),(R Z1176 u95 95),(R u98 Z2158 98),Z3918⟩,⟨(R Z560 u79 79),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2376 u112 112) u126 126),Z4008⟩,⟨Z729,(R u96 (R Z1653 u95 95) 96),(R u62 Z2755 62),Z4144⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),Z3325,(R u18 Z983 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z999 82),(R u98 Z1937 98),Z3445⟩,⟨(R u72 Z380 72),Z1182,Z2174,Z3923⟩,⟨Z595,Z1381,(R u48 Z2448 48),(R Z4013 u124 124)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u34 (R Z1729 u2 2) 34),(R u62 Z2768 62),(R Z4149 u124 124)⟩⟩,⟨⟨(R u65 Z125 65),Z1044,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3546⟩,⟨(R u1 Z420 1),Z1247,Z2223,Z3944⟩,⟨Z619,(R u96 Z1426 96),Z2541,Z4039⟩,⟨(R u82 (R u65 Z862 65) 82),Z1770,Z2932,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1074,Z2086,Z3637⟩,⟨Z459,Z1285,(R (R Z2270 u112 112) u124 124),(R Z3965 u79 79)⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),(R Z4061 u120 120)⟩,⟨Z922,(R u98 Z1828 98),(R u62 Z2978 62),Z922⟩⟩,⟨⟨(R u72 Z276 72),Z1126,(R u34 Z2122 34),Z3773⟩,⟨Z530,(R u82 Z1331 82),(R u48 Z2331 48),Z3986⟩,⟨Z711,Z1532,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4122 u124 124)⟩,⟨Z961,Z1877,(R u62 Z3197 62),Z961⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1010 82),(R u98 Z1944 98),Z3493⟩,⟨(R u72 Z391 72),(R (R Z1208 u8 8) u32 32),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3930⟩,⟨Z604,(R (R Z1393 u95 95) u123 123),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z4020⟩,⟨(R u48 Z784 48),(R u98 Z1739 98),(R (R Z2800 u120 120) u126 126),Z4155⟩⟩,⟨⟨(R u65 Z129 65),Z1052,(R u48 (R u39 Z2019 39) 48),Z3581⟩,⟨(R u1 Z426 1),Z1262,(R u48 Z2229 48),Z3951⟩,⟨Z628,(R Z1444 u124 124),(R u34 (R u18 Z2561 18) 34),Z4044⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1087 18),Z2093,Z3644⟩,⟨Z498,(R u18 Z1290 18),(R (R (R Z2297 u47 47) u61 61) u173 173),(R Z3973 u79 79)⟩,⟨(R Z666 u79 79),Z1500,Z2652,Z4083⟩,⟨Z935,(R u98 Z1838 98),(R (R Z3013 u124 124) u126 126),Z935⟩⟩,⟨⟨(R u72 Z288 72),Z1141,(R u34 Z2134 34),Z3813⟩,⟨Z542,Z1341,(R u62 Z2337 62),Z3998⟩,⟨Z718,(R Z1551 u126 126),Z2745,Z4128⟩,⟨Z966,Z1898,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z966⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1023,(R u39 Z1959 39),Z3500⟩,⟨(R u72 Z400 72),(R u72 Z1214 72),Z2205,Z3935⟩,⟨Z611,Z1404,Z2499,Z4027⟩,⟨(R u96 (R u72 Z817 72) 96),Z1746,Z2878,(R Z4160 u124 124)⟩⟩,⟨⟨(R u72 Z172 72),Z1059,Z2064,Z3587⟩,⟨(R u65 Z441 65),Z1268,(R u48 Z2235 48),Z3956⟩,⟨Z633,Z1464,(R u98 (R u82 Z2587 82) 98),(R Z4048 u124 124)⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1107 82),Z2103,Z3665⟩,⟨Z513,(R u18 Z1306 18),Z2309,(R (R Z3977 u79 79) u120 120)⟩,⟨Z671,(R u62 Z1509 62),Z2656,Z4097⟩,⟨Z941,Z1852,Z3091,Z941⟩⟩,⟨⟨Z314,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2152 98),Z3854⟩,⟨Z554,Z1355,(R u62 (R u48 Z2345 48) 62),Z4005⟩,⟨Z722,(R u128 (R u96 Z1650 96) 128),(R Z2751 u125 125),Z4141⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),Z3321,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1037,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3521⟩,⟨(R u72 Z404 72),Z1235,(R (R Z2219 u111 111) u123 123),(R Z3940 u79 79)⟩,⟨Z615,(R Z1420 u32 32),Z2525,Z4031⟩,⟨(R u18 (R u1 Z836 1) 18),Z1754,(R (R (R Z2884 u55 55) u64 64) u184 184),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1069,Z2076,Z3613⟩,⟨(R u65 Z449 65),Z1277,(R u48 Z2242 48),(R Z3961 u79 79)⟩,⟨Z650,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4057⟩,⟨(R u82 Z912 82),(R u34 Z1811 34),Z2969,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1115 82),(R Z2114 u97 97),Z3704⟩,⟨Z522,(R u82 Z1323 82),(R Z2327 u125 125),Z3982⟩,⟨Z702,(R Z1521 u32 32),(R (R Z2694 u120 120) u124 124),Z4118⟩,⟨Z951,(R u39 Z1866 39),(R (R (R Z3096 u59 59) u64 64) u188 188),Z951⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),(R Z3919 u79 79)⟩,⟨(R Z564 u79 79),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2378 u112 112) u126 126),(R Z4009 u120 120)⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),Z2757,(R Z4145 u120 120)⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z3327,(R u18 Z985 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
