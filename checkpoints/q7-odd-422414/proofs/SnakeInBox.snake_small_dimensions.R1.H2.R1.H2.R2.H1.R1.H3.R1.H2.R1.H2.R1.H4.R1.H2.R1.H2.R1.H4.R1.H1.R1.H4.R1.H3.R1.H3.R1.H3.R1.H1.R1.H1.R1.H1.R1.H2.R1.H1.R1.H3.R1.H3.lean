import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2521673 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14228750536) (lf 16645005524) (lf 141838208024582)) (node (lf 29139004497941) (lf 101553901350691461298487368) (lf 3350935) (lf 29139004497941)) (node (lf 56628003266567) (lf 136904298930391) (lf 3359083) (lf 56628003266567)) (node (lf 32439284424723) (lf 136905372803303) (lf 1277980) (lf 32439284424723))) (node (node (lf 40133852274697) (lf 5973352521) (lf 136905641238745) (lf 40133852274697)) (node (lf 12282159251) (lf 1522263958689046546) (lf 3408175) (lf 12282159251)) (node (lf 1908921) (lf 68725718491165) (lf 3252619) (lf 1908921)) (node (lf 1107986675685179542) (lf 1126029664987136170) (lf 131953610063926) (lf 1107986675685179542))) (node (node (lf 112160656171146) (lf 7315497035) (lf 14020102025498287898684) (lf 112160656171146)) (node (lf 1269787) (lf 52232775721043) (lf 3522875) (lf 1269787)) (node (lf 4094042157) (lf 106390194929471084095537232) (lf 3383707) (lf 4094042157)) (node (lf 11584834533905444192282) (lf 139104127639757) (lf 128656685744206) (lf 11584834533905444192282))) (node (node (lf 13892968591) (lf 114912858267791) (lf 210015311609918) (lf 13892968591)) (node (lf 990895282651873420) (lf 1777753) (lf 3424599) (lf 990895282651873420)) (node (lf 96218677297294) (lf 57731273252903) (lf 131951059927056) (lf 96218677297294)) (node (lf 16980091067) (lf 132506990543024) (lf 2064508) (lf 16980091067)))) (node (node (node (lf 9799024774) (lf 118211393167559) (lf 16712130743) (lf 9799024774)) (node (lf 116558434312338) (lf 123709085573265) (lf 3547567) (lf 116558434312338)) (node (lf 15503646887) (lf 136904298930389) (lf 3309933) (lf 15503646887)) (node (lf 11289668611578937106450) (lf 16712081641) (lf 131951865233436) (lf 11289668611578937106450))) (node (node (lf 5033287691) (lf 14564335817) (lf 1121531563521802424) (lf 5033287691)) (node (lf 14429905047) (lf 1744981) (lf 3522863) (lf 14429905047)) (node (lf 32438747488267) (lf 123709890863261) (lf 3449251) (lf 32438747488267)) (node (lf 66524279136309) (lf 1941613) (lf 117660227125306) (lf 66524279136309))) (node (node (lf 43433863553039) (lf 14027432139) (lf 139105067180221) (lf 43433863553039)) (node (lf 12550627475) (lf 52232641470487) (lf 3195205) (lf 12550627475)) (node (lf 34637770743847) (lf 106390194929469984315408416) (lf 3506559) (lf 34637770743847)) (node (lf 102816351084699) (lf 138554573168844) (lf 1753174) (lf 102816351084699))) (node (node (lf 936828446616682632) (lf 936862535504150670) (lf 8658067569) (lf 936828446616682632)) (node (lf 1261718) (lf 53332287348761) (lf 3408225) (lf 1261718)) (node (lf 1450159) (lf 1612345298024710182) (lf 102264782405656) (lf 1450159)) (node (lf 4228341807) (lf 203417436569682) (lf 136354475212896) (lf 4228341807)))) (node (node (node (lf 9597689991) (lf 127008023109831) (lf 1117028512710705334) (lf 9597689991)) (node (lf 30238247673863) (lf 132506252353737) (lf 3375385) (lf 30238247673863)) (node (lf 1035927981531652230) (lf 123709622395033) (lf 3441009) (lf 1035927981531652230)) (node (lf 34638441930803) (lf 1630362445917470762) (lf 123156980039726) (lf 34638441930803))) (node (node (lf 10403045515) (lf 58829040082955) (lf 16980598971) (lf 10403045515)) (node (lf 31338296188951) (lf 14832804051) (lf 3424567) (lf 31338296188951)) (node (lf 129205167055019) (lf 1135030266232471756) (lf 3187075) (lf 129205167055019)) (node (lf 16711622839) (lf 68727060930637) (lf 128655343566906) (lf 16711622839))) (node (node (lf 13892722831) (lf 15906513101) (lf 1139548161054703836) (lf 13892722831)) (node (lf 103914386186389) (lf 119311441649815) (lf 3162439) (lf 103914386186389)) (node (lf 11142112670088899641358) (lf 15101296848) (lf 100065222246416) (lf 11142112670088899641358)) (node (lf 1126003273486450842) (lf 13577380161132188991568) (lf 131955757547606) (lf 1126003273486450842))) (node (node (lf 10134659219) (lf 1712209) (lf 8657969249) (lf 10134659219)) (node (lf 18143888220177) (lf 53332287332377) (lf 3514795) (lf 18143888220177)) (node (lf 16174686383) (lf 1044962122311188646) (lf 123155503644696) (lf 16174686383)) (node (lf 12617973936) (lf 2007157) (lf 136354877866086) (lf 12617973936)))) (node (node (node (lf 11208417415) (lf 963883583378350214) (lf 13872528070710125199416) (lf 11208417415)) (node (lf 10268893331) (lf 8855378520966094717072) (lf 3309861) (lf 10268893331)) (node (lf 1515697) (lf 9150562459341049888920) (lf 3539313) (lf 1515697)) (node (lf 11437260579116744491030) (lf 138004481728715) (lf 113261912113206) (lf 11437260579116744491030))) (node (node (lf 13624369291) (lf 113263389532298) (lf 68727329366109) (lf 13624369291)) (node (lf 972861642219094152) (lf 14564368533) (lf 3359035) (lf 972861642219094152)) (node (lf 128654538793098) (lf 6510338127) (lf 3416479) (lf 128654538793098)) (node (lf 16711622809) (lf 13429788191944845393964) (lf 117661569302606) (lf 16711622809))) (node (node (lf 113811198697611) (lf 12322848423588720623686) (lf 1139544861982818492) (lf 113811198697611)) (node (lf 121508719730837) (lf 972895731106496662) (lf 3457359) (lf 121508719730837)) (node (lf 792729753094504590) (lf 194620672491619) (lf 1179664) (lf 792729753094504590)) (node (lf 68723570860061) (lf 132507057856721) (lf 1884262) (lf 68723570860061))) (node (node (lf 14161207443) (lf 62128917192781) (lf 3219847) (lf 14161207443)) (node (lf 19596214316) (lf 123709622509781) (lf 3424615) (lf 19596214316)) (node (lf 1466419) (lf 66528037642343) (lf 136349643374616) (lf 1466419)) (node (lf 178126521466952) (lf 8389566517) (lf 138554169589866) (lf 178126521466952))))) (node (node (node (node (lf 1138823) (lf 1630279) (lf 16913440980) (lf 1138823)) (node (lf 46731190542357) (lf 123709085573325) (lf 3416479) (lf 46731190542357)) (node (lf 1324114369164140550) (lf 123709622509721) (lf 3391851) (lf 1324114369164140550)) (node (lf 3959873587) (lf 16175145191) (lf 123155772080156) (lf 3959873587))) (node (node (lf 10268778631) (lf 14027399367) (lf 136904835801273) (lf 10268778631)) (node (lf 14429642899) (lf 118211795902611) (lf 3440943) (lf 14429642899)) (node (lf 1400875) (lf 139103322218709) (lf 3375481) (lf 1400875)) (node (lf 1107986125593821334) (lf 1062978719843958954) (lf 136351656640566) (lf 1107986125593821334))) (node (node (lf 1171471) (lf 6241787981) (lf 139105067245789) (lf 1171471)) (node (lf 10537361555) (lf 52232775720983) (lf 3350935) (lf 10537361555)) (node (lf 7315365933) (lf 106390194929471084095537184) (lf 3408255) (lf 7315365933)) (node (lf 138001394393267) (lf 139104396091597) (lf 131955220676686) (lf 138001394393267))) (node (node (lf 7600842263877932630150) (lf 113813078204559) (lf 2056439) (lf 7600842263877932630150)) (node (lf 990895282651824268) (lf 53332287348821) (lf 3490135) (lf 990895282651824268)) (node (lf 1450033) (lf 1612345848116297798) (lf 136349106503696) (lf 1450033)) (node (lf 16980091037) (lf 132506722107568) (lf 126458870415456) (lf 16980091037)))) (node (node (node (lf 1105927) (lf 127007486189767) (lf 16577781975) (lf 1105927)) (node (lf 116558702747794) (lf 132505178595473) (lf 3383707) (lf 116558702747794)) (node (lf 127005875364007) (lf 123709622493337) (lf 3342701) (lf 127005875364007)) (node (lf 12215279762) (lf 16175145161) (lf 136349911810076) (lf 12215279762))) (node (node (lf 2885902347) (lf 15638077641) (lf 1121531562716496056) (lf 2885902347)) (node (lf 118209782145159) (lf 7852433491) (lf 3162419) (lf 118209782145159)) (node (lf 58827831894059) (lf 139103322218653) (lf 3473785) (lf 58827831894059)) (node (lf 66524279136281) (lf 68727060930667) (lf 1523770) (lf 66524279136281))) (node (node (lf 9731956875) (lf 14832738507) (lf 139105067049149) (lf 9731956875)) (node (lf 12550627467) (lf 47834326425623) (lf 3227973) (lf 12550627467)) (node (lf 34637770711055) (lf 123709890961617) (lf 3539327) (lf 34637770711055)) (node (lf 138001260044443) (lf 1974385) (lf 123159664394326) (lf 138001260044443))) (node (node (lf 936845489248256140) (lf 114363102478478) (lf 8658067553) (lf 936845489248256140)) (node (lf 1261710) (lf 48934106505241) (lf 3440993) (lf 1261710)) (node (lf 11879702673) (lf 135805189808295) (lf 113259898847256) (lf 11879702673)) (node (lf 4228309039) (lf 203417436569650) (lf 138553498501216) (lf 4228309039)))) (node (node (node (lf 10134610055) (lf 118211393151111) (lf 2039929) (lf 10134610055)) (node (lf 47832447000599) (lf 123709085524113) (lf 3490073) (lf 47832447000599)) (node (lf 1450151) (lf 136904298930329) (lf 3457393) (lf 1450151)) (node (lf 11437260579666835947558) (lf 1630361895557480490) (lf 126455514972206) (lf 11437260579666835947558))) (node (node (lf 11476787339) (lf 129206509478091) (lf 16846250171) (lf 11476787339)) (node (lf 84628054252200188107210772) (lf 16443416787) (lf 3473719) (lf 84628054252200188107210772)) (node (lf 129204361715851) (lf 1008927826794610844) (lf 3219847) (lf 129204361715851)) (node (lf 1515673) (lf 68727060930605) (lf 131953878499386) (lf 1515673))) (node (node (lf 113811198713999) (lf 14027432077) (lf 1139548161054703804) (lf 113811198713999)) (node (lf 121506572230805) (lf 118211661586583) (lf 3211591) (lf 121506572230805)) (node (lf 11142112669538808283150) (lf 15101264080) (lf 102264245534736) (lf 11142112669538808283150)) (node (lf 1126003273486385306) (lf 13577380161132188991536) (lf 136353804124246) (lf 1126003273486385306))) (node (node (lf 10403094675) (lf 62128917192783) (lf 3162371) (lf 10403094675)) (node (lf 53328528777241) (lf 66526426865689) (lf 3309923) (lf 53328528777241)) (node (lf 1450129) (lf 1108013067185733798) (lf 126454038577176) (lf 1450129)) (node (lf 1540280) (lf 8389599349) (lf 138553901154406) (lf 1540280)))) (node (node (node (lf 13355901063) (lf 1035941177416278150) (lf 13872528070710125068344) (lf 13355901063)) (node (lf 10268893319) (lf 1728595) (lf 3326245) (lf 10268893319)) (node (lf 1450121) (lf 1810525) (lf 3359091) (lf 1450121)) (node (lf 828762948696850582) (lf 129207851638955) (lf 1490998) (lf 828762948696850582))) (node (node (lf 13624500363) (lf 128656552321162) (lf 14020102025498824900700) (lf 13624500363)) (node (lf 972878684850667668) (lf 16443482325) (lf 3391803) (lf 972878684850667668)) (node (lf 128655344099466) (lf 6376054863) (lf 3441021) (lf 128655344099466)) (node (lf 11584834534455804051498) (lf 13429788193594314162220) (lf 1687630) (lf 11584834534455804051498))) (node (node (lf 11745222791) (lf 12322848423588720590862) (lf 1056863) (lf 11745222791)) (node (lf 846763051944411276) (lf 1108004270019068054) (lf 3490127) (lf 846763051944411276)) (node (lf 96768768688294) (lf 1884387) (lf 123154966773776) (lf 96768768688294)) (node (lf 68723570810909) (lf 132507057660081) (lf 1917034) (lf 68723570810909))) (node (node (lf 12013756563) (lf 62127843418129) (lf 3285391) (lf 12013756563)) (node (lf 1368103) (lf 136903762043093) (lf 3457383) (lf 1368103)) (node (lf 32439284441139) (lf 66528037642313) (lf 102265050841116) (lf 32439284441139)) (node (lf 1679561) (lf 68727597867093) (lf 136355548954736) (lf 1679561))))) (node (node (node (node (lf 1204359) (lf 56630687948871) (lf 16712130791) (lf 1204359)) (node (lf 117108257235091) (lf 123709085573321) (lf 3449251) (lf 117108257235091)) (node (lf 15503581351) (lf 136903762043081) (lf 3457387) (lf 15503581351)) (node (lf 3691405331) (lf 136904835915977) (lf 126454307012636) (lf 3691405331))) (node (node (lf 13490135177) (lf 14564270279) (lf 1121531563521933528) (lf 13490135177)) (node (lf 12282159239) (lf 14228807826) (lf 3457327) (lf 12282159239)) (node (lf 32438747504683) (lf 123709890928797) (lf 3408249) (lf 32438747504683)) (node (lf 1515577) (lf 1126029664986939562) (lf 138550679928886) (lf 1515577))) (node (node (lf 25839664226315) (lf 7315529805) (lf 139105067245757) (lf 25839664226315)) (node (lf 10537361547) (lf 48934106488855) (lf 3547567) (lf 10537361547)) (node (lf 1433647) (lf 106390194929471084095471648) (lf 3441023) (lf 1433647)) (node (lf 103916399583387) (lf 131957302051020) (lf 136353267253326) (lf 103916399583387))) (node (node (lf 44533509398543) (lf 114363102478534) (lf 2048246) (lf 44533509398543)) (node (lf 10403111055) (lf 53332287348809) (lf 3318163) (lf 10403111055)) (node (lf 26941189365777) (lf 1612345848116297766) (lf 138548129792016) (lf 26941189365777)) (node (lf 138551150198940) (lf 1085497268139327664) (lf 128657893703776) (lf 138551150198940)))) (node (node (node (lf 1543626759) (lf 127008023060679) (lf 16577781943) (lf 1543626759)) (node (lf 1237015) (lf 132506252353741) (lf 3522833) (lf 1237015)) (node (lf 127005338427527) (lf 136903762026649) (lf 3375473) (lf 127005338427527)) (node (lf 12483715218) (lf 1925227) (lf 138548935098396) (lf 12483715218))) (node (node (lf 9597722763) (lf 15638143177) (lf 1121530463204868280) (lf 9597722763)) (node (lf 7896026202252887867526) (lf 6241853525) (lf 3359031) (lf 7896026202252887867526)) (node (lf 58827026554891) (lf 139103053717661) (lf 3506553) (lf 58827026554891)) (node (lf 1515703) (lf 62129722712141) (lf 123157785346106) (lf 1515703))) (node (node (lf 9731956871) (lf 15906480331) (lf 139104664395965) (lf 9731956871)) (node (lf 837755303000948874) (lf 12617996333166656897046) (lf 3293509) (lf 837755303000948874)) (node (lf 11142112670088899674150) (lf 123709823844560) (lf 83572547584016) (lf 11142112670088899674150)) (node (lf 846779546229620890) (lf 70926084186217) (lf 126458199326806) (lf 846779546229620890))) (node (node (lf 1204243) (lf 114363102445710) (lf 8658034801) (lf 1204243)) (node (lf 1228942) (lf 66526426882073) (lf 3473761) (lf 1228942)) (node (lf 16174686383) (lf 1108013067185963206) (lf 117657945423896) (lf 16174686383)) (node (lf 12685090993) (lf 203417436438578) (lf 128658296356966) (lf 12685090993)))) (node (node (node (lf 11208351879) (lf 127007486173319) (lf 66528306077753) (lf 11208351879)) (node (lf 47832446984211) (lf 132506252353681) (lf 3522841) (lf 47832446984211)) (node (lf 1515687) (lf 136903761928345) (lf 3482023) (lf 1515687)) (node (lf 11437260579666835947542) (lf 130307900334283) (lf 136351119769646) (lf 11437260579666835947542))) (node (node (lf 13624270987) (lf 113813212455051) (lf 138555311341754) (lf 13624270987)) (node (lf 84628054252200188107210760) (lf 14832836821) (lf 3506487) (lf 84628054252200188107210760)) (node (lf 129205167022219) (lf 1135028616360984732) (lf 3375485) (lf 129205167022219)) (node (lf 2039993) (lf 62129722466349) (lf 136351925076026) (lf 2039993))) (node (node (lf 11745222795) (lf 15906611405) (lf 1139548161054572732) (lf 11745222795)) (node (lf 103914386186381) (lf 135804116066455) (lf 3260743) (lf 103914386186381)) (node (lf 97318524510351) (lf 1859683) (lf 113259361976336) (lf 97318524510351)) (node (lf 1126002723126591642) (lf 13577380161132188794928) (lf 138552827412566) (lf 1126002723126591642))) (node (node (lf 10403111059) (lf 53331750412305) (lf 3187075) (lf 10403111059)) (node (lf 53328528777233) (lf 66526963769369) (lf 3342691) (lf 53328528777233)) (node (lf 1974449) (lf 1108012517094375590) (lf 128653061865496) (lf 1974449)) (node (lf 1540272) (lf 8121131093) (lf 131957099724906) (lf 1540272)))) (node (node (node (lf 13356032135) (lf 1035945575462789254) (lf 13872528070709319761976) (lf 13356032135)) (node (lf 12282175639) (lf 5704933395) (lf 3211559) (lf 12282175639)) (node (lf 1908913) (lf 68725987057693) (lf 3391859) (lf 1908913)) (node (lf 1107986675685277862) (lf 138004481532075) (lf 123157516910646) (lf 1107986675685277862))) (node (node (lf 112710479093899) (lf 1679437) (lf 14020102025498824900668) (lf 112710479093899)) (node (lf 972878684850667656) (lf 14832803989) (lf 3440955) (lf 972878684850667656)) (node (lf 3288703019) (lf 1843297) (lf 3539325) (lf 3288703019)) (node (lf 11584834534455804051482) (lf 139104396091627) (lf 123159127523406) (lf 11584834534455804051482))) (node (node (lf 13892706439) (lf 114912858300615) (lf 1056831) (lf 13892706439)) (node (lf 990878240020267148) (lf 1108004270018969750) (lf 3211601) (lf 990878240020267148)) (node (lf 96768768688270) (lf 1917155) (lf 126453501706256) (lf 96768768688270)) (node (lf 68723570745373) (lf 132506990739664) (lf 1966192) (lf 68723570745373))) (node (node (lf 14161240211) (lf 62128917192777) (lf 3293443) (lf 14161240211)) (node (lf 30239724199943) (lf 119311441764505) (lf 3178857) (lf 30239724199943)) (node (lf 3691421747) (lf 1621361843598311496) (lf 113260167282716) (lf 3691421747)) (node (lf 1745097) (lf 68727597867061) (lf 138554572243056) (lf 1745097))))) (node (node (node (node (lf 1204363) (lf 12027664488512367419398) (lf 16712130775) (lf 1204363)) (node (lf 117108525703317) (lf 132506252353743) (lf 3482023) (lf 117108525703317)) (node (lf 12282290311) (lf 119311441666201) (lf 3244397) (lf 12282290311)) (node (lf 3959840787) (lf 16712016103) (lf 128653330300956) (lf 3959840787))) (node (node (lf 1138699) (lf 15638012103) (lf 1121531563521933496) (lf 1138699)) (node (lf 14429642887) (lf 14363025554) (lf 3506479) (lf 14429642887)) (node (lf 58827026571307) (lf 139103322218701) (lf 3424633) (lf 58827026571307)) (node (lf 31339772813337) (lf 1126029114627145898) (lf 113262180548666) (lf 31339772813337))) (node (node (lf 25839664226311) (lf 7315628109) (lf 139105067180253) (lf 25839664226311)) (node (lf 12550643867) (lf 52232641470535) (lf 3178821) (lf 12550643867)) (node (lf 26941189349391) (lf 106390194929471083827036192) (lf 3473791) (lf 26941189349391)) (node (lf 138001394393259) (lf 138554371817676) (lf 138552290541646) (lf 138001394393259))) (node (node (lf 82209907429036952849072140) (lf 936862535504150670) (lf 8658067577) (lf 82209907429036952849072140)) (node (lf 10335993998) (lf 66526963769431) (lf 3375457) (lf 10335993998)) (node (lf 62125695688721) (lf 1612345848116068390) (lf 85772107743256) (lf 62125695688721)) (node (lf 4228341815) (lf 7852417075) (lf 131956428636256) (lf 4228341815)))) (node (node (node (lf 4764917767) (lf 118210990497927) (lf 16577650871) (lf 4764917767)) (node (lf 30238247673875) (lf 123709085556881) (lf 3277079) (lf 30238247673875)) (node (lf 127005875298439) (lf 136904298930377) (lf 3408241) (lf 127005875298439)) (node (lf 1499191) (lf 59930565173291) (lf 1425454) (lf 1499191))) (node (node (lf 10403029131) (lf 14564270217) (lf 16980599019) (lf 10403029131)) (node (lf 1253401) (lf 14564368595) (lf 3408183) (lf 1253401)) (node (lf 102816082649227) (lf 139103053652125) (lf 3539321) (lf 102816082649227)) (node (lf 12416639129) (lf 62129722712109) (lf 126456320278586) (lf 12416639129))) (node (node (lf 11745239183) (lf 14832771277) (lf 139104127525053) (lf 11745239183)) (node (lf 51129237020685) (lf 12617996333166656798742) (lf 3342661) (lf 51129237020685)) (node (lf 11142112670088899674126) (lf 15101296856) (lf 85771570872336) (lf 11142112670088899674126)) (node (lf 1126003273486450858) (lf 62129454063665) (lf 128657222615126) (lf 1126003273486450858))) (node (node (lf 1812111379) (lf 113813011087502) (lf 8658034785) (lf 1812111379)) (node (lf 10335993998) (lf 66526963769429) (lf 3490145) (lf 10335993998)) (node (lf 11879702673) (lf 1108013067185963174) (lf 1245208) (lf 11879702673)) (node (lf 12617973936) (lf 203416228479026) (lf 131956831289446) (lf 12617973936)))) (node (node (node (lf 13355835527) (lf 127008023044231) (lf 13872528070710125199448) (lf 13355835527)) (node (lf 10256777027746147745798) (lf 8265082710607389065360) (lf 3178789) (lf 10256777027746147745798)) (node (lf 1908903) (lf 8265118743802991411352) (lf 3506545) (lf 1908903)) (node (lf 11437260579666835849238) (lf 130307900137643) (lf 102266795671606) (lf 11437260579666835849238))) (node (node (lf 11476885643) (lf 129206509461643) (lf 2072701) (lf 11476885643)) (node (lf 828746454143238280) (lf 16443449557) (lf 3522871) (lf 828746454143238280)) (node (lf 102266259726474) (lf 6510338135) (lf 3391869) (lf 102266259726474)) (node (lf 16711622809) (lf 13429734148749316948012) (lf 138550948364346) (lf 16711622809))) (node (node (lf 13892706443) (lf 1695823) (lf 1139548160517701820) (lf 13892706443)) (node (lf 121508719730843) (lf 1108004270019068102) (lf 3359055) (lf 121508719730843)) (node (lf 97318524477583) (lf 7181492323) (lf 117657408552976) (lf 97318524477583)) (node (lf 1548349) (lf 13577380161131920359472) (lf 1835104) (lf 1548349))) (node (node (lf 12013723795) (lf 62127843434513) (lf 3195139) (lf 12013723795)) (node (lf 53328528744465) (lf 66526426767385) (lf 3359079) (lf 53328528744465)) (node (lf 16174686353) (lf 1908841) (lf 131951596797976) (lf 16174686353)) (node (lf 1507504) (lf 8121131061) (lf 136355146301546) (lf 1507504)))) (node (node (node (lf 13745036271623) (lf 7047028807) (lf 136905775325369) (lf 13745036271623)) (node (lf 14429659287) (lf 5839151123) (lf 3359023) (lf 14429659287)) (node (lf 1515657) (lf 68725718556701) (lf 3424627) (lf 1515657)) (node (lf 1107986675685277846) (lf 1126029664987136202) (lf 128655075131446) (lf 1107986675685277846))) (node (node (lf 112159850864778) (lf 6241755211) (lf 14020102025498824769596) (lf 112159850864778)) (node (lf 972878684850651272) (lf 1761367) (lf 3473723) (lf 972878684850651272)) (node (lf 4094009387) (lf 53332555735073) (lf 3359103) (lf 4094009387)) (node (lf 11584834534455803985946) (lf 132507057873101) (lf 126457662455886) (lf 11584834534455803985946))) (node (node (lf 113811198697607) (lf 114912858300559) (lf 778303) (lf 113811198697607)) (node (lf 990895282651873428) (lf 1108003719927611542) (lf 3162451) (lf 990895282651873428)) (node (lf 96768768655502) (lf 1892455) (lf 128652524994576) (lf 96768768655502)) (node (lf 12685107357) (lf 132506990739632) (lf 2031736) (lf 12685107357))) (node (node (lf 15944596496403) (lf 62128917192721) (lf 3326211) (lf 15944596496403)) (node (lf 56628540203047) (lf 123709622509769) (lf 3309929) (lf 56628540203047)) (node (lf 3959857203) (lf 1621361844068098120) (lf 117658213859356) (lf 3959857203)) (node (lf 1745101) (lf 139104933028053) (lf 138555109113976) (lf 1745101))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18062ad81670b21 0x9aa301c2290401 0x13da302c26f0446 0x14a425146078a82) (w 0x17a2305c4f90c13 0x15ca306c5e306f2 0xbd42bb460f85ea 0x178a308c5fb0bce)) (q (w 0x149a307c5f10c1e 0x14a428846138a52 0x10641eb86158a4e 0xc1e18382008c2f) (w 0x105a30cc541093d 0x14fc230461b86f2 0x1504291461d8916 0x1214293841a8c3f))) (q (q (w 0x188e2a0853e8c43 0xd1c312c46109ce 0x18a62a084b88c4f 0x18ae2f7827f0ab9) (w 0xda4316c48709f5 0x188e31185228c5f 0x187c256463188c2 0x18ce009826c8c3f)) (q (w 0x143231ac2490c05 0x14fe29f86378a82 0x141a31cc2350401 0x7e41dc84cb0a42) (w 0x132e09881608773 0x1432283c0ff0299 0x1182290c14d0c32 0x26c07645498a92)))) (q (q (q (w 0x175c19b85c88c33 0x18f6095814e8c77 0xb72255c5310955 0x13da31fc2230452) (w 0xef41ee44f78c6e 0x190618883528c6f 0x190e29b853909d1 0x1192322c28706a5)) (q (w 0x27c07446478816 0x192e04f80ec8c93 0x2e2326c06101d5 0x22327c303013e) (w 0x122c29a465180aa 0x195627884ee8ca7 0x7da26cc51509b1 0xa441a9465782ea))) (q (q (w 0x136e27884da8cb3 0x121425844a7894e 0xcac0f180e28cb7 0x197e29c84ba8cbb) (w 0x22330c6490c75 0x7ca331c0c3018a 0x1204267466583ca 0x802333c49b03f2)) (q (w 0xd4c1938323050a 0x8441324669869e 0x15162a284608cd7 0xc9c336c28306a1) (w 0x19a4188830b0402 0xc9c19182008cdf 0xbf617e83068ce3 0xc1e2c780610b75))))) (q (q (q (q (w 0x16ea339c33b0b91 0x129233ac00900ae 0x15c2de4677890e 0x15c00446798012) (w 0x19e419b85b90cf7 0xce419d85ca8cfb 0x3a404c809f0cfa 0xa0c100467d81d6)) (q (w 0x1a062a084ac8cff 0x67a341c61f032d 0x14a42704685881e 0x1004128845089c3) (w 0x122428c46878402 0x14542a3468987ae 0x544252c461094a 0x6bc04e80b68d17))) (q (q (w 0x1a3e24484a88d1b 0x1a1c1a8469182a2 0x1a4e29c85368d0f 0x32c34ac05701d5) (w 0x3e4240849a8d2f 0x126e21884648903 0x3a234cc05501d5 0x1a76064869b8132)) (q (w 0x2234fc1e103a1 0x1a8e06586a18192 0x1a9621981310749 0x12ba353c06101dd) (w 0x1aa60cc81bd0cbe 0x6f21a4c6430691 0x150426b46438306 0x1aae148867089af)))) (q (q (q (w 0x1ab623584670bd1 0x1abe23684710bd1 0x10a2304c6090961 0x36404546b1834a) (w 0x92c10040d9857a 0x1ace141835104ca 0xd3c06cc07101b1 0x22a35ac0bf017a)) (q (w 0x3a415c807301a2 0x7cc04e868d0d6a 0x42c0b040d1835e 0x13de27b83d68217) (w 0x1cc15e80d30115 0x1ad61ab85e481a7 0x1abc2f3846f0bf5 0x8a411683e28d5f))) (q (q (w 0x144e24385128d6f 0x7d235cc2510791 0xfcc20d46bb8232 0x1af628884850a4e) (w 0x1072280c5410a01 0x9b230ac3d10c2a 0x4ac0df46bf842a 0x14a428f46c183b2)) (q (w 0xf7c12883c68a3f 0x18342f386c387c6 0x122c291841906ee 0xd5c22d83eb0a36) (w 0x17ac1f985e50bc6 0x92411d46c58bd2 0x1b26136826f0d8f 0x1b0a2a0c5410a35)))))) (q (q (q (q (q (w 0xfcc21f46cb8242 0x1b3e00280cc8d9b 0x166c368c0ff0bb1 0x1b5617e82d88da7) (w 0x14e425746d784c6 0x194c28d46d98a3a 0x7641f58653887e 0x9ba36dc45b0306)) (q (w 0xce433a46dd8426 0x3a236fc05d0bae 0xc7436d85ab0192 0x17642c083f306ae) (w 0x103c2eb85db0b36 0x1b8636f80a30816 0x1b84371c0c301d1 0x107236fc6df0146))) (q (q (w 0x18a429146e18a46 0x10fc242853a8dcb 0x1b7c31d45278a4e 0x1b7e2eb83390b76) (w 0x22373c3390b75 0x1bae05386e98146 0x116c1d583790c29 0x10ec34985248c2b)) (q (w 0x29c35146ed8832 0x16ac377c0ed01d6 0x122c28d83eb0306 0x1bc617a841b0a46) (w 0xd5c1f9864b0ade 0x103c205859b0bb2 0x116c36f863b0bb6 0x177c2f085d7034a)))) (q (q (q (w 0xfbc16383688dbf 0x120c243851d09f6 0x117c0c984af0966 0x1bce09c81d4858f) (w 0x1b7e36f84070c75 0x15c02e86a30de5 0x14c423946f588c6 0x3e400084970a63)) (q (w 0x49e093812d0def 0xdfa1fac3f50835 0xbc41fa80f9075e 0xe441c9823103f2) (w 0x123c0008097025a 0x125c26384fd08ee 0x135423a847908f6 0x3c10384d109a6))) (q (q (w 0x65c1b28369043e 0x148c28184b109f2 0x128c2458483090a 0x117c22d849f0942) (w 0x3e1ab83370672 0x3c0a8816303ed 0x1b7c22f818502fa 0x16c2007c5d70086)) (q (w 0xce40c185c10dea 0x5e40a2800f0bca 0x25e17a841a801f 0xd5c20382c70b95) (w 0x58c2f2835f0d8a 0x12c424284a302a2 0x117c021800f0326 0xfdc1fc85fe825b))))) (q (q (q (q (w 0x137c23a849701f2 0xfbc1f582ab0542 0x7540c5806d06ae 0x101c231805d0d46) (w 0x14740c7863b0b76 0x4f409184af0906 0x4b419b833902a2 0x12c424284a302a6)) (q (w 0x10c22f800f0326 0x54c2ed812b0b56 0x64c25884850946 0x3e021845f001e) (w 0xc1a096c5390a39 0x3c09ec5d70672 0xfac36c8194801f 0x3fc09e418588be))) (q (q (w 0xb0c0ca400f801e 0x120c29184af0836 0x116c28d851d0916 0x187c20d420788be) (w 0xfb416482c1032a 0x81e22f845b040e 0x3c31d840b0bb1 0x8c6207859a801f)) (q (w 0x4ac0a9400f801e 0x3e007863a8543 0x2dc05e82b90115 0xb0e08d80b68583) (w 0x17400481f700e6 0xc42dd856f01ca 0x6ac2eb83390dbe 0x19f42b740e5801e)))) (q (q (q (w 0xb1c00980e8858f 0x3e00781ab01ca 0x3c31d84070bbd 0x396118863a801f) (w 0x11cc000400f801e 0x88c10e423188ea 0xb26310853a858f 0x9b2178c6930a1d)) (q (w 0x6ac10343f58036 0x9aa1fcc18307e6 0x1282163c26f058e 0x11d625d84738a72) (w 0x65223cc13b02c1 0x7940f8447b8306 0x16d40958594891f 0x134e37385d689a3))) (q (q (w 0x192c2b781ab0de1 0xfcc207859b08b6 0x17641ab84070bbe 0x7ca26ac40b0bb6) (w 0x84c36444df83ae 0x178426a85d689fb 0x702007c63b001e 0x54a26ac45f0306)) (q (w 0x1224260453b81fe 0xc740ec843e8913 0x29c07644c188b6 0x30c2e0c0090b2b) (w 0x177c1f984c10b02 0x14d431d85e1080e 0x12e601b84b90916 0x27c2ef81ab0add))))))) (q (q (q (q (q (q (w 0x2340ca863b080e 0x60c22f84b901de 0x12e625d8483095e 0x117c183853b0bb1) (w 0xce420586218086 0x12ec24184a10246 0x6ac04b44b98972 0x12e625c863a812f)) (q (w 0x3a4019805d0dd1 0x30431d84d301d6 0x12e609184b909aa 0x19f6351805d0ddd) (w 0x65c362c08d01dd 0x122c24f84ad0c42 0x15bc0d580970a46 0x163c07f867d0cc2))) (q (q (w 0x17642d583f30262 0x102c2f084d30bbe 0x116c25c863b080e 0x48c19c800f08be) (w 0x18a429a449f81ca 0x15bc36b864a8973 0x14941f680970536 0x14dc24584830a36)) (q (w 0x177c1f9845b0a6a 0x19f42d58183080e 0x146e02e80ec87db 0x13042c080c30012) (w 0xfcc33e85ab07da 0x3a437584070bbe 0xe9c12682370dd6 0x394205835b0742)))) (q (q (q (w 0x127c31d85e109a6 0xe9a007c00f08c6 0x118c1f6c0370072 0x3e00785d6893f) (w 0x13060198035074d 0x60c310c3f3040d 0x9fc0b383d68cc3 0x1b5e1bc841c8cfb)) (q (w 0x48c2f383bd0741 0x128c0a881530c02 0x3fc0c984b1090a 0x3c22f84630b22) (w 0x60c34f85aa8b23 0x177234fc46302f2 0xddc1bc816307c6 0x148c251841d02a2))) (q (q (w 0x12b4258848b090a 0x8dc37580e88db3 0x135236fc63b09a6 0x60c2d644bb8976) (w 0x14402e85910d46 0xd6c076804300c2 0x102c2f1840f0b3a 0x18ec36f80390dd6)) (q (w 0x46c05e459189a6 0x6ac0fb857105fa 0x134c1198591034a 0x103c2ce85e90dd6) (w 0x1b7c01c863b080e 0x1f436a856e85fb 0x3942ef80090356 0x101c119805d04c6))))) (q (q (q (q (w 0x134c36f80390c76 0xe431d86eb01da 0xb8436c45918dbe 0x1f40c182d90326) (w 0x1a8c00480ff0b56 0x3942ef85d9060e 0x116c02e825f04c6 0x1644205840708be)) (q (w 0xce437580ed0086 0x18ec36f803905fa 0xcc075426389a6 0xd6a2c8c03705fb) (w 0x10341ad46d5880a 0x18435181368db3 0x1bac07686df80ba 0x15c37546e7806e))) (q (q (w 0x134c37380eb01d2 0x18ec205835b074e 0x1b7a131c26308c6 0x1b7e07480ed006e) (w 0x100229dc45f0a75 0x11cc28e46e7856e 0x141628a850488e7 0x5760ae811302c1)) (q (w 0x145623c803702c1 0x114216ac2d501d9 0x92c126851d8802 0x3c231823b03fe) (w 0x3ac01c840704c6 0x140e29c8502801f 0x9bc26946ef895e 0xf12007c2d5001e)))) (q (q (q (w 0x3c31d42d587b6 0x1bc624481ba801f 0x18ec37ac0a301d1 0x1be435185aa8df3) (w 0x17433a46fb800a 0x3c37ec4d304ae 0x176c09586fb8df6 0x120c25d426384c6)) (q (w 0x1764072853b0942 0x3c02186f90182 0x1bec131863b0816 0x3c09e800f0dfa) (w 0x396143834c801f 0x115209ec05d0c31 0x116c36b426383c2 0x120e1d58440869b))) (q (q (w 0xb6c10482f90401 0x89410d44bb85be 0x1b5e16f82db0c33 0x1be617f820905b9) (w 0x13e237dc3ab07a9 0xad410044f98a52 0x93c31f82db0a53 0xd941c783d28c7f)) (q (w 0x4741f0438f829a 0xbfc10046ff87ba 0x18240a6470185f2 0xc3c1004609832e) (w 0x1c1611282008e07 0x802383c70106a5 0x100c21247098562 0x1a46348852e8e17)))))) (q (q (q (q (q (w 0x68c386c07b01d1 0x128c27d838e8e1f 0x122c24284870a1a 0x65c25684b10966) (w 0x117c22d81ab06f2 0xac4152438f81fe 0x10940908428890b 0x122e0b3838e890f)) (q (w 0x19fa256c13302c1 0x18413744b1850a 0x3fc348834c89f7 0x1a24254467f88be) (w 0x68c08a819e8953 0x1a2605080e900f6 0x1aa348c6150bb5 0x14c4263471182e6))) (q (q (w 0x8400f81f90002 0x2cc05a808300fe 0x60437b408381e2 0x13dc1b2417b82f6) (w 0x60622d837901fe 0x7ca263c1670cfd 0x80227bc1f50232 0x12c07545318522)) (q (w 0xabe15782a48cff 0x1c5616f871385ba 0x29c0768717802e 0x93c1a74719800a) (w 0x7fc18c871b86a6 0x19cc2dd471d83f6 0x99e10e82668e3f 0x3ac390c07501d9)))) (q (q (q (w 0x199e33380f88e47 0xd3a372c6e50699 0x1142392c3510452 0xe3c2ef4451856e) (w 0x15bc2ec85dd0bb6 0x89410c438f8b1e 0x1ca613f83468e4f 0xd4228bc4f10a2d)) (q (w 0x188c20d472b851e 0x1cb61f9862388c2 0xd6a397c6250685 0x9541e347318816) (w 0x1cd60ba83de8e67 0x109a39bc38107c5 0xc2c1004739880a 0xc24381473b8622))) (q (q (w 0x14c614685308e07 0xe8a39ec73307b9 0x8a431a820104a2 0x1d0610882de8e7f) (w 0x1d0e01c803104d5 0x1d1611983c1073d 0x13ba3a3c05101d9 0x5cc0fb44ef8a2e)) (q (w 0x1d260f181f28a2f 0x7ca3a5c54308c1 0x14e42a1474d83be 0x10ec29bc4610a6e) (w 0x133e26781f88a73 0x2ea2a1c5350879 0x138a042c0850616 0x12242a544e389e2))))) (q (q (q (q (w 0x70623081c10e9f 0x152c25bc4c5096d 0x6ac3a8c461032a 0x6c16d47538126) (w 0x5c132475585ae 0x6940fb475784d6 0x1d6e09081f68eb3 0x86c16b475d87c6)) (q (w 0x1d5c10e475f8eaa 0xc04243475784ca 0x18c6318861a8ec3 0xd8a29fc53f08c1) (w 0x454215476386f2 0x10ea3b2c38706de 0x1da61e8876785e2 0xdb41b7801d0431))) (q (q (w 0x1db608b83748ed7 0xe04212476f86da 0x1dce11987568ee3 0x1d7a266c4cd03f1) (w 0x1d3c23047758602 0xe7c01d82388e9f 0x1d3c0de47778742 0xd4415a83528e9f)) (q (w 0x1dee10882d68ef3 0x3b23bec38107b9 0x1dc23bfc0e90062 0x102c3a04771880a) (w 0x186e236861a8e83 0x12b204bc46f012d 0x11c439444ad80aa 0x1d9620287648e53)))) (q (q (q (w 0x1aa23c0c325069d 0x7ec35946a983ce 0x11f623e80008d67 0x223fc47f0001) (w 0x125c07c400188ee 0x3e624c80f888ef 0x11820fcc4c903f1 0x151c23044978a96)) (q (w 0x124e278849288c3 0x1252246c4c50919 0x14cc0004495898a 0x7e629981f88003) (w 0x133223ec4e508f9 0x130c23f449989ca 0xb5612882d488ff 0x4e2261c1e90d81))) (q (q (w 0x4540d144c5806e 0x77c06380de8993 0x146425b819481bf 0x13961e186fe899b) (w 0x8ea278c0c101d5 0x14ce1368265006a 0x3b22a3c3c707b9 0xb406e454b8036)) (q (w 0x222360c0c501d6 0x1e0e07480dd00e2 0x4e23c2c3290e55 0x85c16f47878066) (w 0x58c0eb81f48f13 0x10fc0eb84f68f17 0x73c064818a8f1b 0x1014232478f83a6)))))))) (q (q (q (q (q (q (q (w 0x1d8620387608f23 0x223c9c40708c9 0x3b23cac0a50142 0x149c20d4797811a) (w 0x13fe24c84fe8a4f 0x11923ccc1ad03ed 0x1264284479b881a 0x3b20a1c143076e)) (q (w 0x1d400443b7809a 0x1e760c6819c8a13 0xece1d983b10ccd 0x10540fb816307ad) (w 0x1434291841d034a 0x3a220ac523082e 0xf42333c0c1011a 0xffc243453f8a7e))) (q (q (w 0x6bc08d81f68f3f 0x27c16d40d181a2 0xcb41978200835f 0xcbe0d981f6865b) (w 0x120428547a182c6 0x114615a84508a17 0x78c22c47a38a3a 0x1e9e1d5843a8f4b)) (q (w 0xa923d4c7310eed 0xb7416b87ab80f2 0x11923d7c20d0f5b 0x5dc0fa47b18866) (w 0x1ed61ac83ea8f67 0x1ede113822307b9 0x1ee61f0822b07bd 0x8fe121823f04b1)))) (q (q (q (w 0x964014800d08fd 0x5dc0fb402984b6 0x96605587888487 0xdba23fc3f30f4d) (w 0x74a113c375044e 0x62c0ea478983c2 0x8a411686368f4f 0x1ef629883508f77)) (q (w 0x7cc05e80d9017d 0xec61d883d081b3 0x1efe3de82f9069d 0x1f060fe82230f59) (w 0x1ebe0fe840b0f5d 0x2f405f80710115 0xe7c12a83c8817f 0x1f1605382dc8f87))) (q (q (w 0x68a312c6250689 0xbec10041a3831a 0x8943b542fb860a 0xc34100430586da) (w 0x6dc0fb430d862a 0x1c2e15d870a862b 0x1dae1c084050ee2 0x180e15a824f0c05)) (q (w 0x10aa3e3c3bf07b9 0xddc1b341b98372 0x1f2e21787908f93 0xe241ef81190855) (w 0x6d421547cd877a 0x1f46338834e8f9f 0x1f1a3e9c42f08c9 0x14407547c78a62))))) (q (q (q (q (w 0x8023ebc0c10fab 0x8441b647d9877e 0x994112875686db 0x1b8e05186e28fb7) (w 0x18ce109863305b9 0xd121ffc3ff0401 0xf523eec27f01ea 0xf0428e47df89de)) (q (w 0xdb228ec42f0402 0xb7a1b6c2110eda 0x6cc28b429b8536 0xd8e10183628a2f) (w 0x14a23b6c1b103e5 0x9341ee45298496 0x1f86119826487bb 0x8023b9c1fb0ee5))) (q (q (w 0x1f8e1de87bb08a2 0x9bc3f2c03901d5 0xf761ee85468fcf 0xd1a2a3c3830e69) (w 0x1e43bd47e985ce 0x1fae108840b05ba 0x1d0603e80750e81 0xf5a1b6c40b06d9)) (q (w 0x13be13f872909de 0xd423f6c0a101d1 0x14723f7c30f0ce2 0x894299451d8ce2) (w 0x8943dd85328fe3 0xaec10047bb83f6 0x1fd60da81f68fe7 0x7da3f7c7ef06a5)))) (q (q (q (w 0x12240df47f7823a 0x1c0c338866c8ff3 0x60c354466d861e 0x1ff614187028ff7) (w 0x1ffe21482bb0805 0x109c400c2b70805 0x9fc3ef87289007 0x684050818c8fbf)) (q (w 0x6440c44805833a 0xd641f483eb053a 0x120423b84f50956 0xfcc29341898766) (w 0xfec1d9419188ba 0xdec0c4429d87fa 0x186c0ee81db03b2 0x11fc21d841b082e))) (q (q (w 0x150422e83f3087e 0x184c274869309ce 0x1024215418989d6 0xfa6091814e83bb) (w 0x752240c37b0765 0xc9410044ab826a 0x5c40ad44eb8652 0xc243e3870289eb)) (q (w 0x201e082836e8a4f 0xe9c1d0824d0471 0xa241a8480988c6 0x9b412587049017) (w 0x4140ad470584d6 0x203e12a86fe901b 0x6fa408c03f01b9 0x12e4241481383ae)))))) (q (q (q (q (q (w 0xd3225cc1d90986 0xd921a6c0ff0d06 0xd2424144c389f2 0x1c2c212434984fe) (w 0x1c2e20184868d07 0x2240ac3a907a9 0x61240bc0770026 0x53a0c2c3f30356)) (q (w 0x12a40a848198d1e 0x134a254c45f08b6 0x48c26a481b80c2 0x207603b800889ab) (w 0x57240fc0a70c75 0x20860ae80370276 0x1b1e27d86c704d9 0x572411c81b01d9))) (q (q (w 0x24412c0eb006e 0x18ec411881f0146 0x15c3f3481b9036 0x3a43a086fc8fcf) (w 0x8443f386eb01da 0x64a3a0c63b09a6 0x1324342481f8306 0x3a437e807b0993)) (q (w 0x18ec00780a901da 0xf8c26385dc8d0b 0x6d408c81210bbe 0x11140f243e3834a) (w 0x177c213846503e6 0x59c254837706f2 0x195c2ee444584fe 0xb8407f83e3088a)))) (q (q (q (w 0x1f416f82db04c2 0x156407486a30186 0x1bf4028805d0dd6 0x134c007804300ae) (w 0x206c2c785d70c76 0x1a142cd87410bb2 0x11160f281f487c7 0xda41aa83a7085e)) (q (w 0x58c2ed87e70406 0x31429d81510256 0x16ac0758039006e 0x65c259862d0cee) (w 0x117c076808d034a 0x204c0fa44a981fe 0x51e22f8163028e 0x10bc35c83db0889))) (q (q (w 0x53409585db0746 0x16ac22f8465028e 0x1f9c101836906aa 0x18b432f84a90e86) (w 0x65c25984af0cee 0x163c07f845f034a 0x31406080ed011a 0x51e0758039006e)) (q (w 0x51c0f981d70ff5 0x1bac06086a30b56 0x3b4075808d014e 0x1a142cd80ff07c6) (w 0x3c2c787410bb2 0x3e31d84d31036 0x18220a3c60d0bcd 0x11d40dd43e388be))))) (q (q (q (q (w 0x4dc1d34475829e 0x131e11683728953 0x67a106c20d0401 0x68e0d18115031a) (w 0x154a080c1010ded 0x11c09344d382ce 0x11e22f814d02a2 0x60229dc35b0745)) (q (w 0x1a3c0a6418182ce 0xb6c00b86188c13 0x5c1ba42df85be 0x117c23a460d802a) (w 0xfa61f481d488eb 0x186600180070159 0x49431dc1290ded 0x6f4040806f003e))) (q (q (w 0x197c05980b50376 0x65425a84af0926 0x674052881c80df 0x3fc2f146858342) (w 0x1d061c0836e8dfb 0xd3c1a983250961 0x26404d80088ff7 0x21c25883529037)) (q (w 0x21e40d800f0176 0x1cec258832906a1 0x3c04388238616 0x209e02180ec810f) (w 0x3ac136801b0a11 0x109a414c71f01da 0x177a415c1f7023a 0x10fc1f8882b0d9a)))) (q (q (q (w 0x119422585e103ae 0xd4418d845b03e6 0x5442508693001e 0x58c22f88290086) (w 0x1a040cb444b83ee 0xde404981ab082a 0x1ff439d85df0ade 0x9c422f845b05c2)) (q (w 0x3c14385dd0506 0x6ac348482d8e3e 0x7942b782ed0866 0x178419280d90bbe) (w 0x20b4334834f0856 0x12c413881f308ca 0x1c7c00782870bba 0x3b428480ea8d23))) (q (q (w 0x8561b98261042a 0x47408d86910bb2 0x1c7c0fb844b0226 0x7dc08e821486e7) (w 0xe6411d42158e3e 0x3fc10a85d88733 0x21210ac37301f6 0xc241a940859036)) (q (w 0x2142b781ab0bbe 0x100c4154085801e 0x6ac2ef87ef0897 0x1a743324509801e) (w 0x14242b7866f010e 0x21638f800f010a 0xd42284c05d0d7d 0x9b410583530a52))))))) (q (q (q (q (q (q (w 0x177a348c00f04d6 0x1a7418985ab0cc2 0x17642848009010a 0x178438f837301fe) (w 0x3c10a83510ce2 0x4a424980828d7f 0x60c0ca8475096a 0x20be0b3845f03b2)) (q (w 0xd741b784211055 0x119441785ab0866 0xc64049877d0bba 0x9542c086bf0ade) (w 0x8042f0823d0652 0x10c07d80850ce2 0x2434880510ab2 0xdcc07f85d90a12))) (q (q (w 0xd4415a82e10e3e 0x131a042c215001e 0x176407d80850416 0xd4c38f837301fe) (w 0xa02042c00f042a 0x19c1d981f909ba 0x20c0678021008a 0xc8418f80b3016a)) (q (w 0x3941d985dc8043 0xcf401082e105d6 0xc6c38f8673001e 0x1c340cf4021863e) (w 0x6407640678142 0x19c004805d019f 0x1c7c042859b0d0a 0xd4c3bc8704810b)))) (q (q (q (w 0x39602882891016 0x8cc1e4419f801e 0x4dc23183a10952 0x1b540c285de83f3) (w 0x4ac2ed81f906aa 0x17840a2818308ea 0x58c38f804302ea 0x177a0c2c0930b56)) (q (w 0x35c1a787fd07f2 0x17840c280eb1052 0x77c0f1856f0b56 0x75c38f800f010e) (w 0x2142cd81f303ee 0x3a435181e4810f 0x3c337881b027a 0x3aa06bc1f30e3e))) (q (q (w 0x61600480cd00ba 0x3c0fcc66d0cd1 0xa060c1806e842b 0xb8410a85df0356) (w 0x117c2d581e50cd2 0x15bc07881d7001e 0x1c7c0cf85590b02 0xc7e22f834c85d7)) (q (w 0x1a4c36680210879 0x14bc292848d092a 0xfcc310841b02fa 0x24c078845b0356) (w 0xd4412587da8643 0x177c20287fd0e06 0x156400782e10642 0xc821a6c71f033e))))) (q (q (q (q (w 0xaec21685df05da 0xd341a9834f0962 0xbac0f085e1023a 0x160406b856f0126) (w 0x7dc0eb8163010e 0x1564007859b03e6 0x21638f8085033e 0x1ec0cd811303ed)) (q (w 0x17433a87ed0142 0x1e54076871f0ce6 0x21e0d68085810a 0x10bc06bc3f30bc1) (w 0xc86105867085d7 0x1ec41a6c1830b55 0x144144882886e7 0x1e021fcc71f001e))) (q (q (w 0x17640c280ff105a 0xe6411d83750f62 0x2400c801b04de 0x20a403a82830962) (w 0x166c38f80ed01d6 0xe660078465010e 0x10bc1b986210bc1 0x17643b7835d0843)) (q (w 0x15bc2ef8093063e 0x694170830b0ffa 0x177425884650b36 0x11d638f800f050e) (w 0x110407e81db024d 0x1a3c3498151029e 0x1bec1d585190a1e 0xf5a093c45f08b6)))) (q (q (q (w 0x15bc1bb8093099a 0x10842ef81b7084a 0x160409385db06e6 0x178418d82bb064a) (w 0x59c23a8669069e 0xa1c25882610bba 0x69422f845b04e2 0x10c00784650b36)) (q (w 0x174339867500da 0x20bc2ee406d8e3e 0xca43e380930b02 0x1c0c211856f047a) (w 0x17842d585df0626 0x3c21787b10842 0xad41708465034a 0x16ac06084b8824f))) (q (q (w 0x1c7440d869d01d2 0x116c2c08335036a 0x1c7c02e86730cea 0x49c2ed82b50636) (w 0x10c036835306a2 0x3c1fc85590732 0x178404280870b36 0x234105838e847b)) (q (w 0x1cec38182010a66 0x8f4061832901d2 0x19d40a283cb02ce 0xad438f805d0ce6) (w 0x1b41a98351024e 0xfe42ac83990086 0x214043859b001e 0x1774090873c8417)))))) (q (q (q (q (q (w 0xd44093820b047b 0xe64021806d06a6 0x166c00783f90ab2 0x19c2105c085010e) (w 0x82c193838f8fe2 0x1b41a98351024e 0xfe42ac83990086 0x166c042871f001e)) (q (w 0x180c1c7406d810e 0x1142105c00f024f 0xd4414384b1078a 0x19a410a871d0416) (w 0x82e38f800f0cde 0x17740b386bd0df5 0x107c13882870bbe 0x116c1a7835105c2))) (q (q (w 0x67c2ac81a5001e 0xb2423f438f8e3e 0x177c11e845b07e6 0x694170841f0c06) (w 0x176c2f0838f0636 0x11040eb86ba847b 0xeac37d850f0d26 0x9c414385dd02ce)) (q (w 0xe3c18d823d06a6 0x116c2ed820b0bc2 0x67c2ac8463001e 0x12041eb420b8e3e) (w 0x1a4c289843b047b 0xb2622d85250a56 0x1064240876707a9 0x18841f9817d0592)))) (q (q (q (w 0x20541d042c988b6 0xf8c25981230a26 0x3fc076808d032e 0x10143e185d904be) (w 0x59c16485df0daa 0xa1c25885dd0552 0x3c22f845b04e2 0x1c7c0cf855908c6)) (q (w 0xfa21c7c31b0bc2 0x16ac29786a30d1e 0xfcc33081790836 0x116c0b383998c42) (w 0xe621f1c46308be 0xb84231845f08b6 0xf8435b87d88733 0xf8c2ee839902c6))) (q (q (w 0x1c142ef804300ba 0xd4c3bc82e1083e 0x15640d2800f071e 0xe3e2f0871f033e) (w 0x16041ea80f10041 0x37c24684950a26 0x106c2d5852f0a56 0x18841f9866102fa)) (q (w 0x59c2b782c90126 0x177439d82a90572 0xa1c14184b10bbe 0xd44170841f04e2) (w 0x116c2f0838f069e 0x15642cd81a5001e 0xa02010c71f033e 0x7842c085ab01e2))))) (q (q (q (q (w 0xae422a865d03ae 0x117c258834b056e 0x5f6170871f001e 0x75c0f0806f0b55) (w 0x3ec1b8839508a6 0xfc4259867702a2 0x24c22f8207032a 0x3242d5406f81e2)) (q (w 0x99403781830d3e 0x19d42c08225045a 0x142419586710086 0x17640be83511052) (w 0xfc2ee8167063e 0xb842ef80930fc6 0x19a410a856f0e3a 0x156410580210cde))) (q (q (w 0x166c0368463033e 0x1c7c339800f010e 0xd42010c085034a 0x1b6007834f0ffa) (w 0xf5411883b508ed 0x9ec00f808100fe 0x116c04180b50166 0x9bc142821c80df)) (q (w 0x8dc041c00f04d6 0x8d413340858006 0xc0078703061e 0x212043c71f00ae) (w 0xddc2ed8425080a 0x12c41eb86fb0576 0x1784036835304e2 0xb8417686690bbe)))) (q (q (q (w 0x8402b800f08b6 0x1ff421540858e3e 0x204c22c417d8362 0x176c2f0812b0646) (w 0xdec17583f1053a 0xea40be85df0836 0xf5c1ea846506ee 0x9c425885ab081a)) (q (w 0xe43a186a30106 0x3b407586190182 0x124424986290a5a 0x117c22d808500de) (w 0x2bc0138003001e 0x1c7c01080570f2e 0x40a037c16701e2 0x7c0238001093a))) (q (q (w 0x2d42ed808100fe 0xbb420d82eb0166 0x10a2000c0f108b6 0x6c400fc7fd0576) (w 0x119400085df00da 0x20c258835f081a 0x186401c8743031e 0x125430980ed01d6)) (q (w 0x1bc28c85110d1e 0x2bc0138003001e 0x1c7c01080570f2e 0x7c258400182ce) (w 0x9ac11a8702803f 0x1b4202801f06a6 0x21c1a9401f801e 0x8743f34027801e))))))))) (q (q (q (q (q (q (q (q (w 0x3c00f8027050a 0x7e38f80570006 0x1a8c041840d0f39 0x7dc07581130072) (w 0x7c2ef81ab0b36 0x1c0018001034a 0x638f802100ae 0x9ac15a82250c71)) (q (w 0xa1c136835306a2 0x42ee4027801e 0x1c7c0108057004e 0x156414487108003) (w 0x3c075802f0002 0x638f802100ae 0x1c7c013c0570fc9 0x69400f85de805f))) (q (q (w 0x196c29a81950d9a 0x60c0de84bd0c52 0x1a8c2cd85ab03b2 0x3ac046809d0182) (w 0x116c1a7831b01da 0x19bc2f0800308be 0x3c141873b00ae 0x15bc017826b0e3e)) (q (w 0x1c7c01080570002 0x7e06280ea8003 0x8402b80010b02 0xdcc21a40018e3e) (w 0xdac0ec86a908ca 0x5842c085ab01f6 0x314065859b043a 0x2742f087e7006e)))) (q (q (q (w 0x234337881b0136 0xc1c07580c101da 0xa14000858f0ce6 0x872010c71f001e) (w 0x1f9c01b86190216 0xbe07580ed0006 0x75c2ec86e5037d 0x177c07183710356)) (q (w 0x1b417082b9023a 0x61401f8325069e 0x48c098839b0b56 0x5840af84fb0d8e) (w 0x242cd80190036 0x842b7802f0f2a 0x3ac03a80c108be 0x4183858f01da))) (q (q (w 0x12c414182890ce6 0x3c14385dd050a 0x6c00440218e3e 0x1d4010826d0e86) (w 0x19cc18380ed01d6 0xfaa000c71f0002 0x9341d3402186ae 0x81412d402f8742)) (q (w 0x11e37e859c8073 0xbe01783c90741 0x1872036c6f1092d 0x181c12d83670296) (w 0x3b2037c20509ae 0x166a03fc09b00b6 0x62c0e6408183ce 0x114c15d84008107))))) (q (q (q (q (w 0x89c10c408588ae 0x46408a815a810f 0x86c0fe82a48167 0x9fc2e140b585ba) (w 0x32c00440e384ea 0x42e12c82de8207 0x159a05ac2af0169 0x15ba0a5c58b05ea)) (q (w 0x19420bec5df05ea 0xef41ef418580b6 0x67e08a815e831f 0x1bd20dfc51501d5) (w 0xa8c10041e78192 0x12c0268008840f 0x5c389810a8417 0x42e065800900ba))) (q (q (w 0x163c112c1eb0b35 0x160418e85e0844f 0x8c61f98564845b 0x32c075803303a5) (w 0xd3c38d8334846b 0x3ac40b81d0849b 0x6ac176819084b3 0x8d611a82588323)) (q (w 0x8e04d80230581 0x5660fa81c502b1 0x96623281cb02c1 0x3b400c816902b1) (w 0x89c02d80eb02b3 0x99e06580ea84cb 0x264073427b8012 0x9ee13d82818192)))) (q (q (q (w 0x1a74151c185044d 0x996132856f04f6 0x7d213dc0c901d5 0x5540e942a982d2) (w 0x61407542af83ea 0xa8e15180ea8593 0x89c004805b02b1 0xdc20acc2a30196)) (q (w 0x78427b42a386ba 0xbae08a81f685bf 0xcd2183c27b02b1 0x7d218fc1fb03fa) (w 0x7843c4836b82aa 0xabe06482ae86e3 0x177a1b9c22d0bad 0x166c2e481b50322))) (q (q (w 0xc7c39241918bc2 0x80414c8778863f 0x1c741e383df063e 0x79c0c8826486f7) (w 0x32415781d706e2 0xc1c0aa81f702b2 0x6d41bd4191844e 0x7dc0c883730242)) (q (w 0x994057813102aa 0xdc4030804f03ce 0xc1c15781df0192 0x56a057c22702b2) (w 0x1dc074415585d6 0x56406480af03aa 0x89c0b48154815f 0x5540e3836a82ab)))))) (q (q (q (q (q (w 0x2be1138307015e 0x55617a80f70fbd 0x8020acc10d02bd 0x57a0c8c28f0526) (w 0xcca0e3c0130032 0xaec196824f0ce2 0xabe08b842684cb 0x100c15b81170855)) (q (w 0x7fc14b42af855e 0xc1e139834485d7 0xcb60af80330275 0x2ce08c81150166) (w 0x115a199c37907a5 0xf7a132c45304ca 0xaec12643718702 0x1410d437b869e))) (q (q (w 0x14fa1c7c2a50f5a 0xe421cac4690756 0x129c0a843998256 0x17ac23785fe8737) (w 0x18bc23043b58d5a 0xbb42b443c786ae 0xbb42ef43e38b6a 0x5a40fb43e98ade)) (q (w 0xd4c11587ce87f3 0x106615d84868803 0x1c6c1a784010402 0x107e3fb842a8803) (w 0x15c20eec1b103b9 0x17a2210c2e705da 0x1086210857905d2 0x108e2e582f50ad9)))) (q (q (q (w 0x1c3a228c1690f31 0x8ac3f940a18142 0x114e1a9871b069e 0x11d60fe81ff0531) (w 0x108e21084230ba5 0x11de2b582e90b71 0xfe2240c07d05b5 0x70c0ce43f98366)) (q (w 0x18120cec463100a 0x1b0a0e1c1fb0476 0x32c07743898712 0xb3c10285d8891b) (w 0x123435080e68923 0x12360db874c81cf 0x2249c2f90961 0x1f42424001857e))) (q (q (w 0x121623486fa857f 0x120a24ac4670d99 0x26c1db448388d2 0x129e11487c0893b) (w 0xc1a114c2290f75 0x7fc359430788e2 0x131e20387748953 0x1322266c42f0fc5)) (q (w 0x11a425c44c9881e 0x135e15a87048973 0x1cb226ec46d0c61 0x11a43b444fb88ce) (w 0x144623887de8a13 0x5521a4c4710691 0x11b420a415588de 0x1466205877a882b))))) (q (q (q (q (w 0x11fa183c339060d 0x14011433988da 0x11fe03086c68047 0x96a037c33b00dd) (w 0xcdc10282750092 0x100618084008a5b 0xd9229fc19f03ed 0xc367456d86ae)) (q (w 0x2063cc80808b97 0x18162e382750ac9 0x15f62a782750af9 0xd4a196c32d02b5) (w 0x8141b346138e06 0x4c0c6819a8c43 0x30c3f64629800a 0x17cc1bc85fe8c5f))) (q (q (w 0x18e602a801e8c63 0x2012328c04f01d9 0xec09b465d8212 0x137a1d0c3a1073e) (w 0x44c4024661834a 0x143c34983388cdb 0x10d42324339890a 0x19ce089819c8a1f)) (q (w 0x163a33ac1130335 0x5a404041e983d2 0x9dc2de408183d2 0x21c1ba41e98ab6) (w 0xc11b82c6810f 0x14461d58510858f 0x772348c3f30ba9 0x10c404241dd9006)))) (q (q (q (w 0x1a7e1948700810b 0x17f2159c2b30805 0xd5c3b1440387e6 0x117c22e87dc8d43) (w 0x41e083819a8d53 0xbc624182f10909 0x68600a80130341 0x14de23385370929)) (q (w 0x10aa356c1691019 0x10141c387391002 0x46c06c46b3836a 0x1ab235ec1f7069e) (w 0x1fac00441318262 0x1b3618083528d7f 0x16662df80ff0b31 0x532367c431039d))) (q (q (w 0x1762239c3eb08e6 0x5d43fa46e586ae 0xe6437781928de3 0x60c0f5835701fe) (w 0x1b3e0f086ce8733 0xdfc12082ab09fd 0xe4c1f783eb043e 0x4ac1cc836506d2)) (q (w 0x12cc282862d06ae 0x60c0c984af025a 0x56a0c9c1eb01fe 0x1d5210fc0fb0246) (w 0x3cc2a642ab8e12 0x20440f437f81ea 0xf7e22483de8733 0x7c20f6c6bb03da))))))) (q (q (q (q (q (q (w 0x7b60ba81ed07be 0x17c20f8c609092d 0x11821efc5a301fe 0x1d3a224c08108d2) (w 0x3fc2f646098102 0x54431e859f0d77 0xd3c221837a8ddf 0x110e0b781f486f7)) (q (w 0x3a237ac3f30879 0x1bee0638235846a 0x1bd213cc2790761 0x30c34d43b18756) (w 0x91e12383b88187 0x21a1dcc5050721 0x1a4426e460d8c1a 0x1a46062867e89bb))) (q (q (w 0x1ce237ac1df0df5 0xee422446fb8702 0x1fe424b44498756 0xd3c19281908dfb) (w 0xc7413a86248e0b 0xa0c39d457f8afe 0x1c36040861c8e13 0x1c3e3de8309069d)) (q (w 0x642321c0810c85 0x1c461a783510616 0xb52389c1830c11 0xd4422a8459085e) (w 0x4840c780b288b3 0x1cb613f8624831f 0x80239cc1690fe9 0x1cf61f086b704aa)))) (q (q (q (w 0xd423a1c3f10f69 0x1b23a6c7790e7a 0x1c0a036c0810256 0xca61a883530652) (w 0x1d36143874d0c89 0x1d3e07587230199 0x3e41ac83f707d5 0x58c0fa475589e6)) (q (w 0xf861de83e08ecf 0x1cf23b4c29506a1 0x5d4197473d856a 0x1dee09581ba8eeb) (w 0x63a224c3570891 0x142c1dd418f82da 0xa3c381834e8777 0xa4c338428f86a2))) (q (q (w 0xc9429883288a17 0x190614986408efb 0xd1417382750b89 0x17c0ac47818686) (w 0x56613f85fc80bf 0x158a3c4c05902b9 0x1e063c0834305ce 0x15f62c5857d0fd1)) (q (w 0xc742ff86050fd1 0x15822bec7810afa 0x38e071855504e6 0x155618e81890d51) (w 0x16ea302c2e70bbd 0x1e761a3878184ea 0xf1a345c0ff0d15 0x189a3d6c0ff040a))))) (q (q (q (q (w 0xe6c01c47b584e6 0xe04215439b81fe 0x10fc12281428f77 0x13442fb41438876) (w 0x10ee2528152848b 0x1422252c0ff0c41 0x3fc2b644d18756 0x155c2bf85d48a13)) (q (w 0x17d437885f68aff 0x188629685528bab 0x1f062d9812b0be9 0x16ca2bfc57f0b71) (w 0x19b40fb44d389a6 0x1f1e13f86268b73 0x17122a3c3bd0a8d 0x16d23ecc56b05ea))) (q (q (w 0xbd42a647db85ea 0xd143ec82750ac6 0x3dc2a747dd8686 0x15a21bfc37f0ace) (w 0xc742c545678fb6 0x17f418e85888fb7 0x1f6e3ed85fe8fbf 0x18423f1c1730fe9)) (q (w 0xd0c1a287d904e6 0x6b432b47d9867a 0x17ec1a485f68fcb 0x1242ac43498ac6) (w 0x59c0a847e98b76 0x1fa62ee85590fd2 0x1fae2ac80f70add 0x16042f081890bb9)))) (q (q (q (w 0xaf404441898bbe 0x1442044c0db01c2 0x15642ed85dd02ce 0x3861de83a081b7) (w 0x1ec2288c4c1058d 0x1b6432e47f1881a 0x5f43ce46d986b6 0x36c0ac479d8ab2)) (q (w 0x173206dc3470ab2 0x174c21185d109ba 0x137627d85fc82b3 0x17dc12284490bf5) (w 0x11262da85ff0be2 0xa6a2e9c40d0cb9 0x186a14dc08d0406 0x158c31585610462))) (q (q (w 0xb7610882dc8c37 0xde432ec61d0dc1 0xe0e1c186c28dc3 0xb4439347f382ea) (w 0x8f41ea47278036 0x1f6c3968562847b 0xabc402472d8bf6 0xde433e42af8812)) (q (w 0x123e0b9848e8cfb 0x157c2b083ab0665 0xec42f647db8aca 0x13ba1d8c5ef0be6) (w 0x15f42bf47f982ce 0x1f7a2bfc61d09ce 0x1cbc313861b04fe 0x55230dc61d0a46)))))) (q (q (q (q (q (w 0xba42e841558756 0x9fc2c447df8aee 0x31434a454f8a9e 0x15943e385fc8d2b) (w 0x16d40b381548f8f 0x15a42a985b10b66 0x4de2c8813682ab 0x80c00487e70b85)) (q (w 0xb3c3ed867d0a5a 0x136434984e10762 0x11843a585450a26 0x112419e842302b2) (w 0x5542db4159828a 0x4dc01781590102 0x67404680a50152 0x1b64089819b055e))) (q (q (w 0x6340eb81630ba6 0x51431781f303ee 0x19f42a641558cae 0x183c308851305ea) (w 0xabc30d84610e5a 0xdfc32b833d0ba6 0x159c2aa415982aa 0x772157c0810b6a)) (q (w 0xf5c1bb82af0812 0x59c35484ed0a26 0x15ec2d9831d04fe 0xabe04085b70aa6) (w 0xec62b287f90bf9 0x195c0aa82af02b1 0x189c18e854e82ab 0xfcc1a441598e5e)))) (q (q (q (w 0x68400442af887e 0x17f431883b08343 0x5660ac87c6863b 0x43e004810f0d09) (w 0x221a4c0a5076d 0x55431783490d22 0x19d20aac155091e 0x27431781f7031a)) (q (w 0x19e03381a08763 0x5560aa83b10cc9 0x5520d0c0310199 0x1242e24155835a) (w 0x2040de43b18ac6 0x6ee04081ba837b 0xe2247c0810c79 0x5431440398676))) (q (q (w 0x13b60d986bc802b 0xcca13cc46904f1 0x10bc070433388da 0x153e236867c81c3) (w 0x1a2a2aac4310de5 0x2040e0456783d6 0x1646219802e8383 0x13ba30dc0810ddd)) (q (w 0x20437e44ef88e2 0xcee19d87ac8c53 0x15f2235c46b0e5d 0x119c11e4337866e) (w 0x11ee040847a847b 0xcea2bec0810ef5 0x7ac1cd433b83d6 0xbae0fe82ea8737))))) (q (q (q (q (w 0x79c074810b01d9 0x43e206810e8217 0xbc0e481070011 0x562083c7f106b6) (w 0xdcc21183430312 0x62406d41c9867a 0x3a404e842302b2 0x7220acc33d06e6)) (q (w 0x137c15741c98fca 0x1a4c08787e5063a 0xdcc3f280db09d2 0x4400440db867a) (w 0x3b406d82e1017a 0x32c06481c9013a 0x36e3f2815502b2 0x77c075878703a5))) (q (q (w 0x44160410f818e 0x3a407680cb0012 0x5661bf809d0d3a 0x5540a2810f01b6) (w 0x7cc33981f681b7 0x10243fb81dc821f 0x36e08780db0393 0x3ac074804b0f29)) (q (w 0x36c0eec3490d46 0x6242bf40db82aa 0x108c1a1879500ae 0xdcc07580e9013a) (w 0x2940834189867a 0x32406584330d46 0x5543f280db0312 0x62621986f4820f)))) (q (q (q (w 0x6240ac81c9020d 0x5540ee815501b6 0x42c0aa40db835a 0x36e06d80a9081e) (w 0x189c2ee827f0ab1 0x7840d681f2820f 0x13ba0aac0db0217 0x16d42a9816706f2)) (q (w 0x2042e985b30b5e 0x7dc0aa8173020e 0xc403980cc820f 0x27407480ed0176) (w 0xcf408382e10846 0x41e06d874902aa 0x3a40cd80730319 0x46c1bf868d013a))) (q (q (w 0x7dc3a481730226 0x2760aa80db020e 0x41e2a980f70ad1 0x2763f281ad0139) (w 0x2740d884090b71 0x59c247409d82aa 0x1e620aac5cf0ba2 0x153c2ee415982e6)) (q (w 0x6262ec85590bbe 0x2a420786890345 0x103c033410b8216 0x2a407480ed0062) (w 0x36c085809c80cf 0x36e1d585e4813b 0xd5c1c8814906c9 0x1f040b3855e8217)))))))) (q (q (q (q (q (q (q (w 0x42c30e41498256 0xccc28686070a02 0x2742eb410b8756 0xde408585da8347) (w 0x42e2ef85d90bba 0x1ddc09a87950dbd 0xf241ad810b005e 0x7dc2f081630e3a)) (q (w 0x42e0d681a3021e 0xc62087c10f0f35 0x43a0eec3530ef2 0x68c068810b035a) (w 0x1c7414c81dc8217 0x77604085aa821f 0x1b0400442af8a6e 0xd3c39283190572))) (q (q (w 0xc6c15785e08633 0x66c22480a50632 0x674317818d0742 0x75c08983c903ca) (w 0x34438e81f303ee 0x5141ad810b0346 0xf8c2d440d1835a 0x3440d685d2831b)) (q (w 0x18a068c7e50216 0x54076410b8062 0x13ec3184015814a 0x1cec1a940a58cba) (w 0x68e36c83a08337 0xabe1a7830b0f79 0x3440e4c1b10391 0x5fc022810081a3)))) (q (q (q (w 0x123c1d781f1030e 0x68c2f2812b00da 0x143433b83330752 0x11842ad85e3033a) (w 0x5642e981130c3a 0x17a42f385ad0102 0x7cc0eb809d028a 0x1e8a04ec1f702c6)) (q (w 0x1c8a080c3c5024e 0x113c004835104be 0x4040d183a70a22 0x67436c85d30cd2) (w 0x4dc00a81f70226 0x1052080c1f303c2 0x1be1bc827700de 0xf8c03781010b4d))) (q (q (w 0x16d42a985b30b5e 0x5142e981590b52 0x1be0f981e10e3a 0x3a2093c2ed0add) (w 0xe2085c0ed0216 0xd4c2f883b104e2 0x49e24882e1024e 0x49c2ab804902a9)) (q (w 0x68c2dd810b011a 0x4040878725089e 0x6742e98159028a 0x5438e81f70226) (w 0x19dc26c81f303c2 0x2042a2846109c2 0x7cc0f0809d00de 0x19c4343401581a2))))) (q (q (q (q (w 0x5427683110616 0x2740fb8113033a 0x5606881f303c2 0x1be1a786e708b1) (w 0x563f281ad0029 0x1db40fb81e10cd9 0x34400a84090362 0x27605284dc802b)) (q (w 0x2962e682ed0ae5 0x13da068c4510b1d 0x54068410183be 0x3460b4858e802b) (w 0x560d680670029 0x1572033c6010bcd 0x6ea093c5ef02ce 0x179a0aac1d70246))) (q (q (w 0x5662fd85d105ce 0xcac0f1806f03e9 0x7d416a845680df 0x5fe19581e306a2) (w 0x1b5a0c3c05504cd 0x139410040b5816a 0x68e12f8238833b 0x1c7c00187950a35)) (q (w 0x6b405580ec835b 0xb56002871684cf 0x6b4055840f04ce 0x1be410384ba8157) (w 0x81e00085c8835b 0x243f6807b0991 0x99e10380a90156 0x2a4133805701d9)))) (q (q (q (w 0x1f43f64267840e 0x103c05486d7016a 0x2d605582670e3e 0x1912133c351001d) (w 0x8218cc7730e06 0x74c0bc81d70ca6 0x282010c45b03aa 0x3b401880090212)) (q (w 0x81c05480ab01d2 0x22050c0b5081a 0x1e8a054c07d0062 0x2ae180870104a2) (w 0x148424240b5869e 0x69423d410988be 0x8cc3804179811a 0x8ce20587d283a7))) (q (q (w 0x1bb218ec61f08f5 0x29c1db433388b6 0xd96050859a8693 0x106c29286930f19) (w 0xc0c2b781ab05c2 0x19c406b85e10636 0x99c22d83650bbe 0xeac2ed4267801e)) (q (w 0x29c07443658bba 0xebe04f86508743 0xd4a1d8c2bf01d1 0x15aa133c00f04ce) (w 0x79c00443b785da 0xf8e05382d8878b 0x28c0d6440d8426 0x99c10341ad801e)))))) (q (q (q (q (q (w 0x2410783e284cf 0x1c7c17f81fd054a 0xbfc1a9420f801e 0x42e48267001e) (w 0x106020806884cf 0xe22034c2130f89 0x84e1c0836f0226 0x14a410a86b30ead)) (q (w 0xc041a8871f061e 0x856133800f06a6 0x191c34c80cb0869 0x28c004875f0ce2) (w 0xaac10082b10c7e 0x93c007834b0e3e 0x19c43f94267842a 0x1c7c10082b10ebe))) (q (q (w 0x854127800f0696 0x32c25c85aa861f 0xa642ee867f0182 0x178418d85db061e) (w 0x2427585810ce2 0x804158863f0146 0x3c1a5871f0556 0x99c2c78215049e)) (q (w 0x85438f8267894e 0x193c08f80ba8557 0x854007834b013e 0x3b400b82d88177) (w 0x82187c0a7023f 0x2406580eb0066 0x1b6c2d581e7061e 0x178406b85810562)))) (q (q (q (w 0x166c33884eb0402 0x3c1a5831b0142 0x118c2ef8215049e 0x102c2ec85db06ae) (w 0xb62010c71f0556 0x854007834b0762 0xec602a88248713 0x27c2c7848b0add)) (q (w 0x234051820f0762 0x88c2ee85590712 0x176401082910526 0x1c7c2ef82ab0816) (w 0x3c050859b0bb6 0x101c1334021842a 0x8638f82150042 0x83e38f87bf001d))) (q (q (w 0x1212133c34f001d 0x1a4c289843d0f16 0xb8420d85250a56 0x9c422d81ab04ce) (w 0xaae050859b042a 0x192c07482d50151 0x2a6181809f035e 0xd9406b82ab0ade)) (q (w 0x177c38f800f0bc2 0x176c010820f0bba 0x201c08e880c8557 0x3a408580310276) (w 0x1dbc168821701da 0x1d8c14d83ee8277 0x1a04303854108f6 0x17641bc8357082a))))) (q (q (q (q (w 0x10c42d581830276 0xb8417c80ab0322 0x9c40d5835d069e 0x2842cd871f042a) (w 0x8410785dd0bbe 0x2ae00782ab0bb6 0x15bc09dc303069d 0x8438f800f0156)) (q (w 0x177417086148157 0x3c0d587bf069e 0x166c38f821504e2 0x83e2f085df0142) (w 0x1c7a09dc13b001d 0x2d4107429b8dd6 0x102c2ec813b0ade 0x85400780ab08c6))) (q (q (w 0x2ae01085db0e3e 0x2ac107c301069d 0x86010871f001e 0x119407581030869) (w 0x6b415882d704c2 0xd2c03482830962 0x19a40108215001e 0x8410a800f0696)) (q (w 0x854249800e80d3 0x3c010834f0157 0x1a600085c900d2 0xa0c38084eb069d) (w 0xaae10a800f050a 0x79c168c67b01d5 0x103436d85b30d46 0xc6c15885fd0806)))) (q (q (q (w 0xd5c13386690b12 0x17bc25887010556 0x2842d085fb0bea 0x3c10a82870506) (w 0x164c030819e8557 0xce40b1816703ee 0xa242f985ed0aba 0x102c138831b0556)) (q (w 0x2ac1338215001e 0x18441080ea833f 0x854138818086cb 0x3ac39181028303) (w 0x13421d8c06106ca 0x85413885650462 0x60419c85a487c7 0x2841ab83e302ce))) (q (q (w 0x6061bc821504e2 0x6ac0b383f30c2d 0x6042cf855f0bf2 0xa24050819f06f2) (w 0xaf405d856f0556 0xac420683b10b1e 0x99c18d84b108b6 0x1a420582710156)) (q (w 0x60610a800f0042 0x75c12286a30469 0x17fc0b382f10212 0x6041ef85f70ac6) (w 0xac420683b10b1e 0x2ac133831b0962 0x85414482710142 0x102c155800f08c6))))))) (q (q (q (q (q (q (w 0x19a2034c02100d2 0xa0c03480ab8e02 0x81c10a800f0042 0xd3c15d876080d3) (w 0xc0401082150962 0x572010c00f00d2 0x2b40764069825e 0x8410341098e46)) (q (w 0x11ec33386428043 0x125429e84b70912 0x178418d858103b2 0x1ea2097c0a10b36) (w 0xa4435c84a708c6 0x16ac0d5812f09d6 0x28438f859b0bbe 0x854127800f0042))) (q (q (w 0x3040de412f8ade 0x12c25780eb0cbe 0x23414d8299032a 0x764263863f0ee2) (w 0x80435885810562 0x129c0c1845309d6 0x166c2d584070d06 0x28422f85e10e3e)) (q (w 0x854127800f0696 0x30426a412f825e 0x2341aa80e90e7e 0x12242a0847b07d6) (w 0x106c2978523096e 0x60c13382e105f2 0x116c2ef81ab01ae 0x4bc0108215001e)))) (q (q (q (w 0x2842cd871f0ade 0x3c38f820f0b56 0x1304075412f825e 0x240cac49f0303) (w 0x177429882b1061e 0x1ddc1d4833306f2 0x119420587310bb2 0xc6c1a5824f03ce)) (q (w 0x842198215001e 0x2842cd81ab0e3e 0x53c14d8826833f 0x48c09a868f02ce) (w 0x14bc2ee85590b1e 0x64412886a5074a 0x1c0431a841b0a62 0x117c22d82e105f2))) (q (q (w 0x842198215001e 0x67c13380d70e3e 0x166c2ef81ab01ae 0x4bc05085e10ade) (w 0x2843c9871e8143 0x286010812f0866 0x33401b86b90a75 0xb5c130825d01d6)) (q (w 0x13ac0d682b10a32 0xa1c14180210962 0x42e48463050a 0x854007834b0142) (w 0x334380834e819b 0x85400780a10506 0x3ba066c0010b92 0x3be05380d780ba))))) (q (q (q (q (w 0x97c11b86e901d9 0x12c415887c3081a 0x3c1438021069e 0x8541418701042a) (w 0x3342328731001e 0x33600085c90142 0x79c00480a70a35 0x172405080cd0d2e)) (q (w 0xaf405d40a18002 0x3c10a85310f7e 0x3c054871e8177 0x1c6c11c87c28153) (w 0x2a423187310276 0x8407680e90062 0x2ec04f800f0606 0x4ea054c0a10e3e))) (q (q (w 0x3a413082d9057e 0x854181809f0c96 0x1724054800f0142 0x2d410a40a18002) (w 0x84050842f001e 0xe240ca829a8153 0x119433887310446 0x10bc10a800f0152)) (q (w 0x8638f80210142 0x28410a82830155 0x42e4800f0042 0x17f2007c61d0003) (w 0x17ea010c46d08ce 0x13aa050c46708d2 0x7f419840a98cb2 0x3fc21d40b583f6)))) (q (q (q (w 0x93c40740bb8002 0x4be0da841e819b 0x179a09ac0210bfd 0x9cc2ee40db81b6) (w 0xa4c1a9413b8b76 0x175c0be872e832b 0xef43dc417d8002 0x177c23685dc833f)) (q (w 0x7f623785d6835b 0xbfc33842078bbe 0x2860508134841f 0x4d62ae80ff0aa1) (w 0x17aa10ac0c70c91 0xad43af40db81b6 0x9163af838f0562 0x946275869f0f5d))) (q (q (w 0xd0a12ec001068d 0x41a2425f8002 0x99e000834084c3 0xb32142c001059d) (w 0x412d42898002 0xa4e000872e84b7 0x13ea14dc0010e51 0x43a842ab8002)) (q (w 0xaf600087528563 0x125a166c0010c45 0x42a242cf8002 0xc3e000874a85e3) (w 0x1182198c0010a91 0x401443338002 0x70600081c08053 0x1c3211fc001047d)))))) (q (q (q (q (q (w 0x431343398002 0xd0e00083948683 0x18921a2c001078d 0x429c43478002) (w 0xe3e00085368713 0x1b21cac0010c11 0x4235406d8002 0x7c600081f0874b)) (q (w 0xe6a1d8c0010acd 0x4314439b8002 0xf8e00087dc878f 0x1c4a201c0010fb1) (w 0x404e440d8002 0x103e00086e0813b 0x1e7220ac0010921 0x432e441b8002))) (q (q (w 0x560008014883f 0xa12000c0010f69 0x45c0ad443589c6 0x176401c85c88877) (w 0x1724252859a887b 0x4c16a44498bb2 0x114639e835285ab 0xb9c198865504cd)) (q (w 0x5d439e445388de 0xd3c06980b888af 0x32c21984aa8173 0x116609581c081a7) (w 0x6bc16c840b0435 0x68e12481a2835f 0x672073c10d01cd 0x6760fd81ff051a)))) (q (q (q (w 0x163a10dc3210a65 0x5842c7432182b6 0x3fc0c1847288b7 0xc9c1a8445f88ba) (w 0x11ae0ca87d088c3 0xd72239c6590fa1 0x122e20287650f9a 0x186c2d783b10b2d)) (q (w 0x9961de82648923 0x9261cf82490eed 0xd4a069c18b01a5 0xe7e14a876908ae) (w 0xeac234800f0a85 0xef600784e68757 0x19c222bc27f04c1 0xd6a249c7110c82))) (q (q (w 0x13c0af44958262 0x127e3ad86c2892f 0x73a255c1ab0599 0x134a0e7c1d1098a) (w 0x5260a881530292 0x74617182e5099d 0x3b4171c169038d 0x1c8432644af80c2)) (q (w 0x81421a83308973 0xe3e0ec838e886b 0x20441a8825301b9 0x12ee02d859481bb) (w 0x1eea120c2410775 0x113c39943bb880a 0x7060c181c08983 0x13162a681ab0ac5))))) (q (w 0x18da263c35b01c1 0xb72264c3e1023a 0xd40d142dd8816 0xc2c188851c8347) (w 0x9fc26485dc8623 0x130c17844c984e2 0x133e35a85e28987 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,38689795628726339617931296),(7,27717009470),(10,1499264),(15,10537255051),(16,138554572284025),(17,101165539991687),(19,13893197963),(20,123624987840968476690931730),(23,9298285045013624406186),(28,12322888959833724805134),(32,62871669594184056575180936),(35,8486511180284925698087),(47,1040445325188653191),(51,8855446057364291846193),(52,102816082411659),(54,4722848401019082522671),(55,139104865755293),(63,11745304711),(64,516155),(65,6936818044912077586578),(66,1139547061005811899),(67,74357461319992925412966534),(68,6936682921528885657740),(75,13872496542762679066649),(78,5111781310923741751129992828796984),(80,138555110064257),(82,8486466127797655748697),(84,1085491220087242909),(85,1139534415212961996),(87,12550848575),(89,128655344214191),(90,138553499295945),(92,8302007695911230292104),(93,38689426536200734379425806),(95,7969948304129068834952),(97,10537345171),(102,16175046861),(103,11208343687),(104,1450030),(105,1058448728984273035),(107,113809789468807),(108,995414277253963912),(109,9298240005718076661856),(110,68010194627865137105731722),(111,120958829699220),(112,9335137998015013798062),(113,1080977169931051089),(114,15101190289),(115,8523238031402606968974),(119,118211392782471),(124,27112407084),(128,1532061),(129,102814740267142),(131,6862873421734660751393),(132,963870386017124486),(133,927837190817448070),(135,614090803336724210853124178064),(143,972895731106103431),(147,8855473062466562695215),(150,3416435),(151,16712122584),(152,129208119943343),(154,8486322008206566809616),(155,12483674283),(157,131955220553809),(158,13892788359),(161,63140926257732844179407098236942032968),(163,9150666050929376960608),(164,6125881982250684735367682497757198),(165,9150287705671201398812),(170,1414234198319259698),(172,9150666047630171045977),(174,11745443982),(188,1396217599444344887),(189,2176963526717731848198),(190,74961665642069548989923360),(191,1139548160383525021),(192,1126029114626752651),(194,11745247375),(195,12550791307),(196,111230326070596808081154095),(198,9150548933144977547322),(199,1139543209359646895),(200,123709286916241),(201,297139463299507610567496359983),(202,123709555286161),(205,123709018439833),(206,139104395993293),(207,1139543212648112304),(208,837755303000948879),(209,14027415695),(214,16644964481),(215,534855084482648927517243785350),(220,1121531562716496025),(221,1414163272303001642),(222,1414163272303001626),(223,1053944579131490446),(224,576493191587774490),(225,1053956125748215946),(227,96768768532615),(228,16913473719),(231,9224425982534224330926),(232,1837521980254511180),(233,8670983143871089336523),(238,1523775),(243,14429937811),(244,8265069165717538734161),(246,139105067213032),(248,4722645732437975711782),(252,139104932864207),(254,15033442425),(259,16644833409),(261,9799082127),(262,1040449725651321031),(263,1139534415615697111),(265,76171514222288360552849634),(266,118210050629785),(269,626468390562259068385643585740),(271,96768767647783),(274,12214329391),(275,12215238719),(276,1139543211440201929),(278,138548934877277),(280,1134986279055695888),(281,139103993389271),(282,137451571470490),(286,911161652310523858267926855728),(287,1504253408134668358),(288,4575296993366651600940),(289,16174743697),(290,74357424403987879972946120),(291,37480722275694266527842348),(292,9224435015574619824334),(294,1135030815652741276),(296,1040455223813529757),(300,9076640353613826449550),(301,1504246261309030414),(302,12987084341976047943712),(303,12987084341976316444704),(304,12987084341976316379168),(305,1139548161054572731),(306,76473782548158866915918012),(307,12987084341976316444752),(316,13577366650333038387277),(317,12550561934),(320,102814606057614),(322,1540279456911376406),(324,1540279456911474710),(327,136904298954897),(329,4722803382616941117472),(333,12987016787981636993041),(334,4612231018311314153544),(336,91277847263391892178780174),(337,1053969871657287846),(340,1540271),(341,563016479780880440),(343,132506252443801),(344,4722645736836559159318),(345,16913440979),(350,38690090731581227435180057),(351,14832787611),(352,6789104464789691842696),(353,828759648484114580),(355,8671005660219421343883),(356,11745312914),(358,4722911482202137542712),(359,28992077886),(360,113809789436038),(362,135254359793799),(366,1040450275608486038),(367,2072763),(369,11745288327),(373,1008923428546789520),(376,28186771518),(381,136903762043084),(382,11476877451),(386,74357498236005668777279694),(387,12987016787981905813536),(390,136903761952921),(391,27918336062),(392,9335169523212338536601),(394,16711549081),(396,616566986015756824574745510095),(398,1697889498870243350),(399,138553566240924),(400,96768433111086),(404,136904298856605),(406,1053944579198673062),(407,1441945),(408,28723642430),(409,28455206974),(411,58491143595836943550005854831098126368),(412,27717009467),(413,38689574294818503111663663),(416,4722803380417380991008),(417,4612194984016132833342),(418,4722848424659320815654),(419,4722803382616404246560),(420,14429593735),(422,12482699315),(433,1612398074985767010),(434,128656753508527),(437,103365838463119),(438,127008761372879),(440,1121528814205984944),(441,138553498763357),(445,1130538211745661084),(447,702645114417979425),(449,1135039612953878704),(452,4722929496601989447742),(455,4612231004563995844637),(458,576493741612089370),(460,1396148323836420134),(461,255041945181199821217651351566),(463,16175079569),(464,14429667463),(466,4612122918174683807776),(469,4612208498113751007292),(471,118209245290641),(472,4722830383871055749134),(473,4612194985114302218292),(474,138555109933185),(475,7600743172038122463310),(476,1914089222441812010),(477,1121528813870317752),(478,23690477630),(482,118210050474118),(483,576493741612023834),(494,9298244509318241714379),(495,9150620988537844391975),(496,1139543212648169648),(497,7140022261010161706786314215194656),(500,136349643120727),(502,1126029114626760843),(506,936862532081139847),(508,1433753),(511,1139547611365736648),(512,136905708282071),(513,7140022271288023457899419850735648),(518,576493741612130330),(519,38690090848697359949873208),(522,12618608822715979259926),(524,1121531561978298581),(525,871584748658467005222938746912),(527,4722911475605067776056),(528,1117015863091470423),(529,1117015867252736089),(538,38689426653311919024750614),(541,128104917229738),(542,12323460986805389221902),(545,12617900177),(546,138550948790428),(548,108207347321653600325328943),(549,1135044011805540536),(552,1085491220087177392),(553,4464548965584940433470),(555,106390195001530327400448017),(556,4722848400468722704410),(557,93469629595694),(559,2616718072093635375570738139750442),(560,139103322112205),(565,139103322177681),(569,139104395993304),(570,1080981022584717456),(571,7896134288640320413774),(572,8633913992245169733770),(573,1396148323836420118),(574,222652312666118),(575,1053956125547159690),(576,9076770979992514510995),(577,14020088508102268911676),(578,13577366650333239574576),(579,136905708437720),(580,3547451),(581,1139547611097522392),(582,136901748301977),(583,11142315338119512449038),(584,6125867125761287662362824324538382),(585,139103321661585),(586,129207851507887),(587,96768768655505),(588,222656742391880),(589,16980558011),(590,10268844167),(591,138554640253104),(594,108202698242195238399959087),(595,135254360334537),(596,123708951339206),(597,38690090862199910749888537),(598,129204361674891),(599,13892968583),(600,123709286916303),(603,3547447),(604,113811198730382),(605,14429839495),(608,130307833176253),(609,4722834913862317752358),(610,9150269686871960772624),(611,9335137998015282233518),(612,1139539904851222545),(613,1058448728514674830),(614,1139543212648243404),(615,1053968771675086944),(617,8855274904080005603375),(619,995414828620832910),(621,3514703),(624,3449175),(625,3514711),(629,123709890822301),(630,15101264025),(632,1163291),(634,132502896591014),(635,188),(636,3449191),(638,8634044614224938877063),(639,198467486580808),(641,3416427),(642,3481963),(643,91277699689437103546294314),(644,13208350699117684908079),(645,1139534415615631505),(647,138554975797434),(650,8633913992245169840270),(651,1253521),(652,1040450275608510671),(653,13892763783),(655,3449203),(659,9187564045425740357849),(662,100949106403997718168330257),(664,132506252378321),(665,1053956675907190982),(669,1062978720112394410),(671,11812593806),(675,139104396075239),(677,13355827335),(679,111225640025575111036100625),(682,76473192009122789901680778),(694,1612347497450889254),(702,11585037196439035723823),(712,9298240006267967332522),(714,14429569159),(716,8486430115490425069607),(732,135252413972663),(736,118207299043466),(741,102265051635847),(746,128650914431082),(768,8264925050529462878257),(769,14832836817),(770,136345952133207),(773,2941231),(774,74357461319992925412966543),(775,9150621011629736509529),(776,9150666047626010296409),(777,136904298856652),(780,963870386017198219),(784,6774785364839402055363476773617711),(789,8855473062466563088465),(790,3481959),(793,9076770979996071747719),(796,11745337483),(797,17833574512392820748337158),(802,132506252411087),(803,16779108567),(804,14429667481),(805,14429659278),(806,13892968602),(808,11745280145),(810,3514721),(811,1974456),(812,132506252411081),(813,3449143),(816,499769),(817,10537361542),(820,139103322177743),(821,1040449725382910154),(823,139103322103961),(824,139103322218696),(827,3481903),(828,8264798949191549976654),(829,113809252540550),(831,10335953035),(839,3547439),(840,10537279627),(841,3416445),(842,13892821131),(843,13893066891),(844,11745312907),(845,10336018579),(846,12550611091),(847,1013431426757615773),(848,13208413754460539248710),(849,12550627462),(851,113811198787734),(853,1139543211977187537),(854,15503581354),(855,136355549806721),(857,16913473767),(859,132505715417264),(860,138554573168849),(861,8634112112688173015079),(863,8523368657784717525126),(865,1135039612953886896),(866,10335928343),(867,8634008580482332213386),(868,1053956125546889354),(869,1135039612953501872),(870,136904298914000),(871,139100771729578),(872,126447528566823),(873,126456051392551),(874,16712130787),(875,74357424376962983069401222),(878,968387732895285383),(881,14429692051),(882,15435915363),(885,14429642890),(888,2040049),(889,75566497644411818020651146),(890,16778748061),(891,234211371087118342),(893,1121530463808970936),(895,16175169744),(896,123709622509772),(897,136904298930380),(898,1013428677441200273),(899,123709488234700),(900,1013429227197423769),(901,1135044011805573332),(903,136905372737756),(906,1108003719121911954),(908,16510541959),(909,15101264077),(910,1117016417008984216),(914,15101296841),(915,119310837670039),(917,123709823754385),(920,16577749207),(921,138554371817693),(922,16175169768),(923,1121528813870252208),(924,2039983),(925,123709622419609),(928,9187586566722344992934),(929,13652185023510446129202),(930,9335178530411660304589),(931,13892763793),(932,16980050077),(934,132506252337328),(935,102265051529354),(938,122115158916685927587135532),(940,1441849),(942,16174940336),(945,13208413754460270772294),(946,136904701657304),(947,1540145),(948,132506252443793),(949,9298280541963484373208),(951,135255434215622),(954,1974425),(955,9224435015574619799756),(958,1121528813467705501),(959,1228939),(960,113256207884305),(961,8117522241875204046988),(962,123708816728209),(964,113811198918795),(967,1126003273486483626),(968,16779256039),(969,16779256023),(971,1163287),(975,1139547611432943829),(976,1253425),(978,1139544861982818461),(979,9224214310052061986962),(981,14228807831),(984,16510705851),(985,16174776465),(987,132506990485703),(990,132506252443860),(991,132506252443863),(996,1612416766616059942),(997,139104932946151),(999,136905708339416),(1001,16980558059),(1002,13892796561),(1003,13892722715),(1007,8855401009271242760281),(1008,1058460275534569670),(1009,2039953),(1010,1974455),(1012,91282754745880575511748646),(1013,83572548182049),(1015,139104932864208),(1018,2039984),(1019,1908920),(1021,123709555335325),(1022,1121520016837714127),(1023,9298280544711592313016),(1025,9298280544712330518712),(1028,9113750042583590322314),(1030,127005405601962),(1036,15975159617400802197518),(1038,98416425255046),(1041,1013429227062796441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521673,get4 s2521673 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521673 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x722268c7df0bcd 0x16ea0e4c4090936 0x136627184d5882a 0x38e07181e90bcd) (w 0x11da0f4c16f03ed 0xc5a23bc4d104e6 0x1cdc15b86b70a62 0x12e218bc6fb0776)) (q (w 0x8a433843bb80c2 0x8a6143866906a2 0x98a25cc2e704bd 0x7ac28342638862) (w 0x115e238845689a3 0x84a188c3130621 0x27c0d74213880a 0x34e00380d2835f))) (q (q (w 0x282010c0210139 0x11b4207409d836a 0x2ee0f580ba881f 0x992000c4710001) (w 0x104c01041eb885e 0x99602480388043 0x17821c5c38b07c9 0x2221f2c5df08ce)) (q (w 0x6b400a4089805a 0x7242dc40158fca 0x5600a84090362 0x6c62f184cf0985) (w 0x15ba0d1c1a30a75 0x102612e81c985d2 0x100a1c1c1130705 0x80c1b343bd877a)))) (q (q (q (w 0x3fc02183cf04d2 0x2ee13880bb09a2 0x6e2012c025017d 0xad420c40bf861a) (w 0x9a61f983aa8373 0x1e1438387010e09 0x1cec012867086cf 0xc9c191832b0366)) (q (w 0x1240b3839a804b 0xe6e10286a08657 0x17642ef82050ec5 0xf3e09583c68757) (w 0xa9a20cc1e309ed 0x1b942ed446780f2 0x1afa1d5c5c90756 0x18cc335826d006a))) (q (q (w 0xb9c1a0446d8816 0x133e09584d08987 0xe9e2318731074d 0xdc226ec4eb06a1) (w 0xd8a1b8c7410226 0x138c144436386ee 0xfd600983f489bf 0x1a2272c46f0ba9)) (q (w 0x4841b7405980b2 0xd44384834e80d3 0x61406285c089d3 0x14fa164c6e30592) (w 0x1092277c16f009e 0xaee1a7824d0576 0x200a212c0b303ed 0xc4c27644fb823a))))) (q (q (q (q (w 0x114622883508a03 0x132e00c80130995 0x7aa283c1ab032d 0x45c196419f833e) (w 0x67e0cf83e083d7 0x11ca1f0c2830fc1 0x104423244cd899a 0x22604480ea8a23)) (q (w 0x11b2289c1710d85 0xd3a236c2870422 0x129c14c451d8ed6 0xe52127c24f080e) (w 0x6ea0ecc46903b2 0x2210fc399043e 0xd2434883958dc6 0x15e437885768a43))) (q (q (w 0x11be2b8846f08e2 0x14962ee84710bad 0xa12294c40506dd 0xa6c2ac43e987d2) (w 0x139623884e48a57 0x14be239820f0f7d 0x14de21881e10f1d 0x3ac30c801300c5)) (q (w 0x2b229cc01501d2 0x14e42e5810b00ea 0x4ac2d5453d802a 0x48c00a85370bb6) (w 0x2840ba86ca8a6f 0x150629b81b50a7f 0x11a62ee84690bc1 0x2822a1c5370de2)))) (q (q (q (w 0x15040fb854302ea 0x5d424f45378a6e 0xd3c04e87fe893f 0x139627285e4813b) (w 0x1506268860b0a11 0xda420382cb0b91 0x15041bb842707de 0x13e4250812d06ae)) (q (w 0x1344251865b0332 0x1002096c0ff08ba 0x1bc429f42cb880e 0x14421b4c17503ee) (w 0x86c10487b7088e 0x19c437880150a66 0x1aac2dd8369064e 0x8a41b4420986d2))) (q (q (w 0xb7c39d853c8437 0xa540bf852f08e6 0x7b410d8351051a 0x5fe1b48209028a) (w 0xadc1ec87a50a79 0xd443de82df0616 0x5143b4852f08e6 0x8a40bf83690412)) (q (w 0x177a0bfc1fd06d2 0x7840e741ed8de2 0x5fc0f641cf8862 0x7b6378820682ff) (w 0x130433885310715 0xda40ba81ed0646 0xcbc3df853c83fb 0x95c0a281750ed2)))))) (q (q (q (q (q (w 0x78c0f081ed02fe 0x5d40fa836903fa 0x16cc23885ac82ff 0x6941f8812c83db) (w 0xe441e6819308be 0xd5c2a084a10a06 0x4b60c1841309a2 0x7f62f184710bdd)) (q (w 0xa3a103c1130a51 0x166a104c7ef0a16 0xc0429e421b802a 0x10b2146c34f0626) (w 0xd2c115853d036e 0xa342268671049e 0x7e43f781e303c2 0x6de27b817f028a))) (q (q (w 0x3404780450ded 0x6640a98165034e 0x14a407d814d0732 0x60c29b845d070e) (w 0x5940d38240801b 0x4b40c983930722 0x158400681fd06ae 0x1394209817f0a6e)) (q (w 0x4b400681fc808b 0x11423886010ab6 0x13940bf8537028a 0x7f43d0812c801b) (w 0x116272817f0a6e 0x1141c38207065d 0x141432d800d08de 0x6ec25f84bd0cee)))) (q (q (q (w 0xd740db81ed0306 0x75c21b817f0a6e 0x1f8c10d84f703c2 0x5fc234817f035a) (w 0xddc17082ba801b 0x138c3be8449050a 0x12cc25a870f0c5a 0x117407f82050332)) (q (w 0x24c006842f08c6 0x17642dd80150b92 0x16ac00a859b0306 0x1472022c00d0866) (w 0x3421783810a4e 0x1141438318825b 0xd3a022c12d001a 0xc043228659048a))) (q (q (w 0x116231812d008a 0x27418481b50895 0x34231842f008a 0x27622784f6808b) (w 0x9241e08703069e 0x1141ad87ef03f2 0x1bc4234800d0f96 0xb841a940458ade)) (q (w 0x53602283e4825b 0x151c022c0450359 0x131a0b2c00d029a 0x1140ba819f03c2) (w 0x340a2814d02ca 0x94188834e808b 0x3402280a1029b 0x11428080450eea))))) (q (q (q (q (w 0x2863788525008b 0x1abc00685470769 0x67a0b2c0450142 0x2841da86af02ea) (w 0x3820bfc00d008a 0x340a2817f03c2 0x11405083b50d5e 0x163a006c16506b6)) (q (w 0x6b2022c00d0552 0x63c2c740a18fea 0x28402281e1001a 0x674266404583ee) (w 0x163c0b480448143 0x340684045801a 0x1fd402283e4801b 0x9dc195400d801a))) (q (q (w 0x5960068330808b 0x154a0bfc20307d1 0x1242cc418f8092 0x1f242154049826a) (w 0x676006825c8327 0x10720cfc00d04bd 0x3420b41a7801a 0x6de00683d4835b)) (q (w 0x11020f6c00d07a1 0x341e941fd801a 0x90600682608457 0x10fa12ec00d04cd) (w 0x341eb425f801a 0x99e006829284c3 0xaf213bc00d0561 0x340074285801a)))) (q (q (q (w 0xa3600682cc801f 0xbc2147c00d059d 0x341874293801a 0xaa60068332852b) (w 0xd02158c00d0671 0x341a242b7801a 0xaf600683468577 0x1b2166c00d0711)) (q (w 0x340f8406d801a 0xb3e00683b083e3 0xf1a0a1c00d0285 0x3419b42f1801a) (w 0xc3e006833a8613 0x100a188c00d07c5 0x342064313801a 0xcae006841a8633))) (q (q (w 0x5f2198c00d083d 0x34248417d801a 0x70600681c08667 0x12e219bc00d0869) (w 0x342044339801a 0x6c600681b08677 0x2ea1a0c00d0779 0x3422c40bb801a)) (q (w 0xd1e00684aa868b 0x130a1a5c00d079d 0x1541e2400d801a 0x40a1b4c4bb01d6) (w 0x40e1b480c90976 0x15602a813302b9 0x4ce07480c10381 0xee20aec18304ed))))))) (q (q (q (q (q (q (w 0xa3a1b4c2a906ae 0x10c419643898d1e 0xde42b6438b885e 0xe2e0b1838a8723) (w 0x165a08ec11d03d5 0x7ae2d885af0a12 0xb621a2c1830689 0x3c2734393857e)) (q (w 0x80412987828763 0x5ae0b584968403 0x198c1684253820a 0xed6061813d05a3) (w 0xca619487fd0ff5 0x178a1dcc043059d 0x342ef43bd899e 0x102c106876e878f))) (q (q (w 0xd361a68276841b 0x102083c1070b59 0x106328804f0c32 0x6ac11380930699) (w 0x177c02085c905be 0x644104822f0e02 0x10642b7867108d6 0xc9c19180150b36)) (q (w 0x1604078856e8083 0x106402081918ab2 0x8be0b987588083 0x175c20c80f30b01) (w 0x160a020c56f0082 0xdfc2ad857101e2 0x30418c85aa8647 0x38c1d8825c864f)))) (q (q (q (w 0x3ac04c800900ae 0x364170832701d2 0xfe408d8175044e 0x7dc0eb81e10046) (w 0x166c020831b03e6 0x154a06cc5d7002a 0x362113c57b01ea 0x10206cc0410366)) (q (w 0x163a012c0d9004a 0xa0400440d987f2 0x177c0d582aa84bb 0xa062b7859b0bc2) (w 0x87a193c09308f5 0x4340b0421f8306 0x67c2eb434d80b6 0x5a402f43b18caa))) (q (q (w 0x17c1dd800880bf 0x9ec056405f830e 0x540af810d01ce 0x61c0af810d04ba) (w 0x5fc15140e782d2 0xa4c046812109c2 0xcbc05780e903ee 0x4c4082880d038a)) (q (w 0x5a400a85c90d66 0x118c3c7410d85be 0x12541ae4131802a 0x21c0ab81f482d3) (w 0x4c20abc05b02d2 0x39c086815706d6 0x2202fc58f00be 0x58c16740e78186))))) (q (q (q (q (w 0x6940eb821e821b 0x55e16984668263 0x1eac0ff80270475 0x9c11b86ea804f) (w 0x19ec137402788ce 0x9c0ab82a7014e 0xe24199402780f2 0x1e62c7835d041a)) (q (w 0x5d436583bf0e69 0x12440c41218242 0xa02024c1f1051e 0x13ac3de4157844a) (w 0x1b20b4c1ff03f6 0x13c41a2406d8306 0xa3c347814f0086 0x58c0b8858f0256))) (q (q (w 0x542ce80810bca 0x24c283417f8b5a 0x75c060834a830f 0x7d40eb806c83f7) (w 0x542ce85e50b1e 0x7dc0bf85ad0166 0x2040ae406d82fe 0x5760b884248103)) (q (w 0x5fe28c802705b9 0x57a0ffc3e10e01 0x74c335416d82da 0x83616f85ea83a7) (w 0x5b210fc4b10491 0x1cac3804105820a 0x5405781dc82db 0x69e1bc81a6815f)))) (q (q (q (w 0x776057800d0b89 0xa3a0b2c0af02c9 0x2bc0074225815e 0x8de05782b6801f) (w 0xa5211dc0af04ed 0x2bc133425d815e 0x2bc07f818684cf 0x9ee41187fa84ef)) (q (w 0x542140c4610e0d 0x2bc0a74151815e 0x54e0578152829f 0x6620cbc0af032d) (w 0x2bc1554199815e 0xa160578284851f 0xa4a146c0af0519 0x2bc1544293815e))) (q (q (w 0xa8e0578342852b 0xaf2153c0af0575 0x2bc16642a9815e 0xade05783a48557) (w 0x1fa20f8c0af03e1 0x2bc01042bb815e 0xaf6057840e8043 0x2166c0af0661)) (q (w 0x2bc0be4001815e 0xb3e057845282fb 0xcda0a4c0af0291 0x2bc0d842d3815e) (w 0xb7605783408363 0x32198c0af068d 0x2bc134400d815e 0xcde05783c684d3)))))) (q (q (q (q (q (w 0x1e2024c0af0091 0x2bc1c74079815e 0xd0e05783688683 0x61a150c0af0541) (w 0x10141b840af815e 0x42600a8108830f 0x222088c3830221 0x1a3c1124007800e)) (q (w 0x4d4153855c8113 0x8fc0e842a78abe 0xa604a82c50052 0x6dc1d684ff06f9) (w 0xf9c26f41d184c2 0x24c198823b02ca 0x75c18c423f8356 0xa1c1ed8248858b))) (q (q (w 0x6ec01581bc868f 0x157407b85728057 0x17140d5856a8697 0xdc60b8875c86d3) (w 0xdaa067c0cf0011 0x3040dd80eb03ae 0xdae09181c10306 0xcc21bec13b04b5)) (q (w 0x8c62b1823105ea 0x8c217ac3f30661 0x542cd84190a42 0x4fc31d423181ee) (w 0x3042c783190382 0x23c07680e9009e 0x15ec23d808d0122 0xfc41fb804104c6)))) (q (q (q (w 0x894146858d096e 0x52c2c581ab051e 0x166c079823106fe 0x6ac0404041802a) (w 0xe640588198809f 0x7a42c7408f8306 0xc64330823a8123 0x23406080b18306)) (q (w 0x52e3f18040827f 0x7a6076801f0dd5 0x41c3598135011d 0xc400381df03c6) (w 0xb541128009096e 0x6142c78407067a 0x52c1bf81e90dc6 0x542cd80f70082))) (q (q (w 0x19fc00440078ade 0x1e00385d68083 0x23e235820f02d9 0x52e2da82f50b6d) (w 0xd9c04781730889 0xd241e24173800e 0x2c42d5417382e6 0x304065808d030b)) (q (w 0x5cc025867f01da 0x15ea025c0150b36 0x2c40b9c55301e2 0x31401880ed011a) (w 0x15bc00a859b0182 0x3c42ac41e98096 0x162a107c04b0ade 0x60c11d81ab0596))))) (q (q (q (q (w 0x8c600a859b02e6 0x98e17c869f0f05 0x1e40a480ff024d 0x13ac29884a7074e) (w 0x1c6c1a98251064a 0x8943478263069e 0x542cd820f0462 0x23402581450ade)) (q (w 0xcc021800701d2 0x7a40758035005a 0xa1c0ba8450805b 0x15840788588806b) (w 0x131415e855c80f3 0xb84180866b0ac6 0x1c1c1a883530496 0x1114021810c8293))) (q (q (w 0x2ac0bf874f0aba 0x524258828305f2 0x1d3c1dc8584821b 0x52625882f902fe) (w 0x16140f4c1ab0579 0xb84180866b0b16 0x1c1c1a883530496 0x43407881670292)) (q (w 0x542cd803500f2 0xb402580070ade 0x18c2e583a0821b 0x12c0a2810d0e9e) (w 0xfec11e410d805a 0x5ea0a4c5b307fa 0x6f417881250252 0x5220bdc2250912)))) (q (q (q (w 0x2c0bd85b709a6 0x13dc0eb83310012 0x5ea0a4c00f0a1a 0x52400485b50016) (w 0x13dc06081d703c6 0x13740b482710402 0xbfc18087010d3e 0x2e37182e105f2)) (q (w 0xa9411186eb05b1 0xd3c1a9832509d6 0xb408686e30016 0x1c2b780150b36) (w 0x77c0c8400b8096 0x2e025800b09ee 0x2c2c782c90321 0x157c0788586805b))) (q (q (w 0xd9c04781e48097 0x163c081802d0886 0x110a003c0070016 0x652005c36703ca) (w 0x5b41a7402d85fe 0x2dc08d81ee81e3 0x6cc161410d8366 0x2208dc073065e)) (q (w 0x19243258031027a 0x6cc3a480228293 0x27c08d814900c6 0x1c324864b0062) (w 0x52608d80088047 0xc404f802300fe 0x8e00386490c96 0x27c01183490291)))))))) (q (q (q (q (q (q (q (w 0x1c324864b0062 0x52636982ba8047 0x30c03981e50219 0xc404f800903ce) (w 0x1c01186490c96 0x20243d083328047 0x10c00a8215026e 0x27c28d86490062)) (q (w 0x102c325805b0b1e 0x6cc16040318e62 0x1404f82d50062 0x8c044864b0022) (w 0x202416a4007800e 0x4640af40238006 0x1ce170817e8063 0x13aa044c0c10589))) (q (q (w 0x436380834f094e 0xc0c062803d04c5 0x3160868706807b 0x7f2086c2170e29) (w 0x8ac07c833f0282 0x9e414e849903da 0x10e40f640f987f6 0x6b407c827d059e)) (q (w 0x1a4c28685230352 0xb9c12e800f059a 0x101c08b87ce81f3 0x6941018192822f) (w 0x234013819705ae 0x4941234027880e 0x5061b8858e8233 0xa4c04984e109a9)))) (q (q (q (w 0xde407c41698b36 0xa1c0e9846c81f3 0x1ce03985c882db 0x5ee0bf821103fd) (w 0x50a0c8c42f0e89 0x50e120819f0442 0x17120c9c13b0339 0xfcc2ef4195876e)) (q (w 0x25a0cec3eb0bc2 0x17841f981ab063a 0x15a20d4c5df0ade 0x1c9414c41ad847e) (w 0xacc24341d386a2 0x78e20382db0f3e 0x3e600380f90b91 0x9c0f141ef8b6e))) (q (q (w 0x78e0d58196804f 0x17141b48195034d 0x16d20cac5c30b7e 0x2be07f8569015e) (w 0x16bc2d380450aa5 0x69e0bb8444808b 0x16d20fec1710889 0x16bc2d9856903d2)) (q (w 0x57c08a809083d3 0x14e0a2805302de 0x65a0b7c1290381 0x2342d780ff045e) (w 0x14e029858f0e8e 0x1d1c04687d70309 0x163c0598090830b 0x99c19c80728123))))) (q (q (q (q (w 0x1452039c1650caa 0x193403083bb019e 0x1b403383bc8167 0x5e40f9406d8b5a) (w 0x15f406081d701d2 0x22067c183068a 0x1e220bcc05505c6 0x3b40bc80b3006e)) (q (w 0xde32680610776 0xd6c07081890b1d 0x6dc172811882f3 0x59c14d82ad09a2) (w 0x15642ee827f08ae 0x5e43c985c90bb2 0x59432a835b01c2 0x3c28682250d1e))) (q (q (w 0x10bc21b838d0b1e 0x1564264800c81c3 0x191c3e585c90bbe 0x10bc01b85ab01c2) (w 0x22407440e18bae 0x6640d2808d03e6 0x1b4c044c1830732 0x89425b80150b56)) (q (w 0x39a0bcc58f0233 0x25c34a856f027a 0x178403983f3045a 0x1acc00785230bbe) (w 0x614070803702f2 0x33c2d540738bae 0x163c03985db012f 0x89424484b7006e)))) (q (q (q (w 0x163c03685da806f 0x3ac0fd81f480db 0xa840f8804302c6 0x1ce09582250d1e) (w 0x3861dd80550011 0x3840b881c701d9 0x184082418580c2 0xde01b821a820b)) (q (w 0xb7415483af01c5 0x66607f80888313 0x2405181330b55 0x1f4c25d88090246) (w 0x1652099c35b00aa 0x1f436b41b78046 0x6dc00480a301d2 0x60203ec35b1012))) (q (q (w 0x4dc03e818187da 0x4ce1ad842f0266 0x5aa0dbc3950459 0x62417080e3022e) (w 0x12ec0db82670552 0x45c09b807c822f 0x5e203ec0370266 0xcda03ec07d00aa)) (q (w 0xfe419d41178276 0x22407d816b01c6 0x89425b81650caa 0xdc03e85ab0b92) (w 0x1f62eb81190b1e 0x7dc0fa81310b55 0x89424484b702e2 0x4ce36880888263)))))) (q (q (q (q (q (w 0x1f603e813102f1 0x11f422a84f30e85 0x6f404a812903ae 0x89424480b10382) (w 0x4c60c182930a3e 0x5c427a815503e9 0x1f2c08b85c88277 0x4dc40441178466)) (q (w 0x45c2eb41558302 0xb842408648822f 0x2413383130146 0x6260b28655036e) (w 0x6a6046809f0351 0x16ac0d4877f0311 0x1f408b840b0e32 0xb9c0c94189806e))) (q (q (w 0xac427341a98bbe 0x6242e485ab0352 0x1f408b86b3006e 0x50a08bc5d7006e) (w 0x177c2f083f305de 0x59432a81b704ce 0x90a0a1c00f0a6a 0x27c11d832b034a)) (q (w 0x1c640a1877f011a 0x60c0b286550816 0x151c1c683cb0b56 0x6260c1819c8287) (w 0x4ee231813b02a9 0x1834043854b06e9 0x6241aa813b02ab 0x60c04480fb0286)))) (q (q (q (w 0x16ac25b84890a3e 0xdc2a382250526 0x1bc42eb807d022e 0xd842ec407d822e) (w 0x10c0b1837d04c2 0x9cc07d8479065a 0x3c286816509b6 0x4fc34c41178bba)) (q (w 0x163c2dd81170efe 0x12dc2d580cf0112 0xdc2ed82250912 0xe40e8411780fa) (w 0x7dc07581630086 0x11ec05881a50182 0xc1c15682e50052 0x195426d800104e6))) (q (q (w 0x143411284b702ca 0x45c2eb4001801e 0x3ec08e836e8053 0xd7406780890b1e) (w 0x102c1128489096e 0x1f42ed80290b56 0x340008158822f 0x5ac07181dd046e)) (q (w 0x33c044858f01f6 0x16ac1128489096e 0xdc08b85c90bb6 0xe2c2e3400180fa) (w 0x362e182a304c2 0x3412d8043037d 0x5ac1bb820301c6 0x3ec3c8852906ea))))) (q (q (q (q (w 0x176c06780890b1e 0x12dc0b284db06ba 0x3c28682250912 0xdc00085ab080a) (w 0x62eb802900fa 0xcb2006c15d0b1d 0x2242c780fb02e2 0x12dc2ed85ab019e)) (q (w 0x403e82250912 0xa60b180488003 0x1ca01bc0ff00e5 0x1f600a85a70b32) (w 0x45e32481a10c95 0x600a80010b35 0xc9a09fc52b0bb9 0x50e2ef856f0356))) (q (q (w 0x566170817f0c1d 0x45c324809f0235 0x16cc2498044822f 0x5ae20887d28237) (w 0x5fe00a806f022e 0x1dda055c1910155 0x1c6c13881ed0752 0xde415e82e106a6)) (q (w 0x10bc0d585dd06b6 0xd6c055817f0ade 0x177c2ec800f0a1a 0x5fe176823e8157) (w 0x2ae00a80ab02d5 0x64607085cb0c99 0x2220cec0ab0001 0x122425b80cf0d76)))) (q (q (q (w 0xb8433441a1844a 0x163c33781a103d2 0x68402241b786ca 0x163c0d0811a837b) (w 0x1bc08b85c907f2 0xde42ef406f836e 0x3ec0ad816304c2 0x12dc2d5808906d6)) (q (w 0x3c28682250912 0x176414082710bba 0x16d41bc81ea822f 0x540d085b30b5e) (w 0x65208dc29309f2 0x45c2e485dd0756 0x148c037811b0b1e 0x6dc14984f9001e))) (q (q (w 0x45e0c681e880df 0x56e000819d00dd 0x23c0cac24f069d 0x87a047c6cd0602) (w 0x11d421781d30782 0x10bc04e8248833b 0x1fbc0fc835b033a 0x10c0b0409d8412)) (q (w 0xdac2dd80fb087a 0x6f42c785ab0112 0x23c13885c90bba 0x136c10481f90fde) (w 0x89424484b702ca 0x40ad808f813a 0x169c1bc84a4813b 0x56e2d985af0b6a))))))) (q (q (q (q (q (q (w 0x6760bc84af01c1 0xd4c1c982230531 0xc0c324834f0e36 0x9c4096409f813e) (w 0xde40d58261059a 0x177c2ec800f0a1a 0x15bc164844502c6 0x5e42ee800b013e)) (q (w 0xf2411c853a825b 0xfe408b871d06d6 0x45e112848900aa 0x45c2c7819902b5) (w 0x12dc09685c90bb2 0x67414984f9044a 0x4b604e8001022f 0x56e1b2811b0b1d))) (q (q (w 0xb41a482bf035d 0x27c181864901e2 0xe6c0c485b4805b 0x17742ed85bb06ae) (w 0x147c27c809f8b92 0x17640ad802d0526 0x1c6c14c835281e3 0x6ac01082e10333)) (q (w 0x2c164831f0bbe 0x27c2ec400b8ade 0x13e408d858f0016 0x3c40ad82930a3e) (w 0x274000812d0017 0xca40c88178813f 0xc040ca86cc81e3 0x56e35c81a2825b)))) (q (q (q (w 0xd4412a824b0745 0x3ec0b0815b0c26 0x12dc2d5808906d6 0x56e1ad82250912) (w 0x1f8c09680450b91 0x163c07f80890b66 0x3c411284b702b6 0x1ce42c740458bb2)) (q (w 0x1142d581a101e3 0x3ac2e5810882b7 0x2740ad809e8213 0x24c2b4409d8002) (w 0x27e2d382d30eea 0x5862fb82770ae9 0x12dc04f80370eea 0x27e0ae858f044a))) (q (q (w 0x163c04f81a10b5d 0x8a417085c902ba 0x405084730a5e 0xd1c222415d813a) (w 0xa4412284eb08c6 0x334383870106b6 0xae406e41798f7e 0x13ac02d834f0cc6)) (q (w 0x14c408a81e502be 0x11440fb81f50522 0x3761cf817100aa 0x57e07f8089015d) (w 0x9942a941918b1e 0x66c13880890b4e 0x17240c882af019a 0x8940bc84db096e))))) (q (q (q (q (w 0x3fc01a839f02ca 0x3762ec80dd0b1e 0x5e60ae809d0002 0x2a63df869f0151) (w 0x58c0d0818f0665 0x7f422281a70b1e 0x89434780a90b76 0x5820c7c015006a)) (q (w 0x12dc07f80af00e6 0x47428940af844a 0x63c2e480af0b1e 0x5e408ec5d90eea) (w 0x1bc40ae809d0002 0x6b42da409d813a 0x89425b814302bb 0x1724337866905c2))) (q (q (w 0xd042f0416182f6 0x9ec18d85810bbe 0x16ac0a1817989d2 0x5842e48225096e) (w 0x6340ae417b82f6 0x12dc0a1818d8b92 0x5340a1c5c9044a 0x76c1d9414d8466)) (q (w 0x944155825f0b02 0xbcc17b834f0636 0x16d40a583f305c2 0x14d40a685b30b6e) (w 0x5ec016856f001e 0xd3c01e80088297 0x102c12886e3018a 0x17740ec85e0807b)))) (q (q (q (w 0x11ec04680e90182 0xf42c085df0356 0x1c642b7814b0306 0x5340bd840b005a) (w 0x21a016c225096e 0xf6001818108c6 0x552062c36b026d 0x3ec01e80c51012)) (q (w 0x16ac0c4808906aa 0x12dc244851f005a 0x5340bd82250526 0xf602d858e805b) (w 0x163a02dc14500c5 0x51409c406382e2 0x186030858e8273 0x163a0a5c5150b1d))) (q (q (w 0x11fc2c7414d895a 0x5c60a2855482ab 0x163a03fc07f0b1d 0x1a9c2c7418184b2) (w 0x42e0a2810a831f 0x163a0c8c1450de5 0x1b1c2c741958876 0x686326858e8337)) (q (w 0x163a088c1450221 0x1642c741a389de 0x69e31c858e80b3 0x73a0d6c4cb0b1d) (w 0x51429c41af828a 0x6f6129858e836f 0x163a02ac0550b1d 0x40c2c741bf869a)))))) (q (q (q (q (q (w 0x706196858e8207 0x163a033c14500cd 0x1ab42c740318062 0x416082858e838f) (w 0x1b209bc145026d 0x2cc2c7406d828a 0x386070858e8167 0x163a0a2c3650b1d)) (q (w 0x1c2e44185830a 0x1c00a8510839f 0x6c22d826f073a 0x18407080ed0032) (w 0x14c2a940198002 0x89428684b70a9e 0x14e2d785ad001e 0x16ca0e8c0c305a1))) (q (q (w 0x14e00c85b500a6 0x5aa02bc057058d 0x5ae0008007002a 0x74e11284b70265) (w 0x16ca00cc0530032 0x14e2d685b503de 0x24169809b0841 0x76e06c834a83b3)) (q (w 0x3b4046807503b1 0x73c01c804301d6 0x15cc049804e8073 0x13e2f885af039e) (w 0x170c2e280f90b8d 0x38c01c40758b7a 0x1d40e980550346 0x5ac0b284db00a6)))) (q (q (q (w 0x662ec80190002 0x1ecc03580d503c9 0x1443ea828b02ee 0x2406182268073) (w 0x15c3f5813d0112 0x12dc07f8039000e 0x5ac00c8185044a 0x4cc2d640518002)) (q (w 0x61411284b700a2 0x39c2c240518032 0x15741a580f5027a 0x15c01c80510bc6) (w 0x5ac00c8001000e 0x12dc3ba815e8073 0x40e781a3044a 0x2d43c140518032))) (q (q (w 0xf414b82eb0cc6 0x4840188141007e 0x7d40f280d9022a 0xc6031805503ee) (w 0x136c2dd81d30c41 0x16b201ec1cf02ca 0x144018803d03a6 0xe40b580190002)) (q (w 0x46407840198bb2 0xe6c2dd40198032 0x76c14984f90bba 0x176c0e785df0122) (w 0x400681450bae 0x46a018c0f10032 0x13a01cc0310032 0x73c01c8775015e))))) (q (q (q (q (w 0xe600c80310002 0x136c29680370aa5 0x1dd40c6403d82ca 0x122425b80cf0236) (w 0x1f8c01c403f844a 0x4ac0148314809f 0x1f401e85af0696 0x89a014c1cf002a)) (q (w 0x161201ec107076a 0xd2c07a813d03a2 0xf40398037026a 0x1a3c027806d0052) (w 0x400a8039044a 0x6600c85db0062 0x1fc06181a70011 0xa62d68107044e))) (q (q (w 0x53403f80e70b01 0x156407b80f50ade 0x89425b808901f6 0x400c81bd0052) (w 0xa1406c85708063 0x60c0e780310bd2 0x6400081bd0052 0x3440e0403181e2)) (q (w 0x89425b808901f6 0x6401881bd0052 0xffc21440298002 0xc605f830d070a) (w 0x145c0d98749044d 0x400385ad031a 0x175c1738288806f 0x2343aa847d053e)))) (q (q (q (w 0x6ec01580e9024a 0x4c40eb80c10bbe 0x145c0d9802503e6 0x22407e84190286) (w 0xd7c21780370306 0x122425b838d0052 0xa4c28f84e1044a 0x40e78019000e)) (q (w 0xdbc03487f6804b 0x5ba015c02f08c6 0x254074847d0182 0x69432b402f811a) (w 0x13cc017802b0102 0x3ec07e835506b2 0x942d580890312 0x89414984b70a3e))) (q (q (w 0xa409b835f039e 0x600c838d0002 0x4012c7cb0d65 0x122404b40018032) (w 0x42ed8225096e 0x101428740018052 0xa61aa81888033 0x600a80010b35)) (q (w 0xae00081f902c1 0x27401586b30059 0xa7c14440378002 0xd64279802f08fa) (w 0x3f42d581890252 0x135c0218151029e 0xd442e482e102c6 0x1bc4322874d020a))))))))) (q (q (q (q (q (q (q (w 0xac01b828702da 0xa4c271868f0a3e 0x41c68165044a 0x682015c09d06be) (w 0x176c06780610296 0x12dc244808901f6 0x422015c02b044a 0x7e03080b3003e)) (q (w 0x2aa015c02b0b55 0x40fc8229005a 0x40bd819c805f 0xe60b98568806f) (w 0xbc0ce86b3006d 0x17dc11f8574805f 0x7c170815d019e 0x1c0fc866f0cd2))) (q (q (w 0xbc1128489096e 0xde01581cf0002 0x176c0678179003d 0x89424484b7000e) (w 0xdc0158001005e 0x12c2ba40378b56 0x59c03c8576807b 0x10c01e8559091e)) (q (w 0x1404084801f0072 0x39401b83290de2 0xbc112868f000e 0x200fc02b0002) (w 0x45c000402b8156 0x28406e402b8056 0xb2015c0010056 0xbe01580010eea)))) (q (q (q (w 0x63405481750889 0xac000802d0a8e 0x18c1904037805e 0xf60d585de8073) (w 0x1c64085808d08f6 0x12e00f840b0ade 0x4ec30687970161 0x12c0db80290182)) (q (w 0x60c04480fb0072 0x147c0178037018a 0x89414984b70912 0xac0168547073e) (w 0x112014c001003e 0x9400086f1011e 0x403780298052 0x3401f85ec8057))) (q (q (w 0xac23982e1013e 0x1c0008029003e 0x2a006c09d039e 0x340008029023a) (w 0x33c2ed400b838e 0x122425b80c50016 0x2e2d58029044a 0x176c06781bf010d)) (q (w 0x16ac04480c501f6 0x4b411284b70912 0x824047840506ba 0x2c0008029003e) (w 0x3400c815a801b 0x1bc401480010016 0xc2000c21b0016 0xc143b2400b880a))))) (q (q (q (q (w 0xc5a006c405070e 0x122c08a800b05f6 0x14a40c382070786 0x70c10e400b8702) (w 0xf7413540198336 0x177c0528414803f 0xa61f485bb040a 0xfa420a82050149)) (q (w 0x13640b2402b8b76 0x178c06d8342805b 0x2018c5e5005f 0x32c00040378866) (w 0xfe06380008073 0x2022c1cb0001 0x77c000404b8192 0x1462188000809f))) (q (q (w 0x2029c1d50001 0x7840004055839a 0x1a60e2800080af 0x2035c69d0001) (w 0x126c000406d8d46 0x1ce06f800080df 0x203ac7b10001 0x5c400040798b22)) (q (w 0x1fe11a800080fb 0x2040c1810001 0x79c00040838106 0x23e24680008113) (w 0x2042c0850001 0x1bd400040918d9e 0x2560c880008127 0x204bc0d30001)))) (q (q (q (w 0x404000409d8f4e 0x16602c8000813f 0x2050c1ad0001 0x6bc00040a585be) (w 0x2ae08180008153 0x2057c6970001 0x834000405f80be 0x16ec1d585dc8003)) (q (w 0x2ce0ca86c28163 0xd5c00f836304d9 0x6c040818e803f 0x1640aa8019003a) (w 0x152c00c401d80c2 0x2ac030805902aa 0x6405080e08033 0x5a200cc06101da))) (q (q (w 0x156202cc56f05d2 0x18613a856f093a 0x167c2d282690b41 0x36401540818b46) (w 0x2ac074808d0bbe 0x18b400c80b08057 0x2ac2088075052a 0x76055801c8033)) (q (w 0x138c00e802b0b91 0x2ac208807502ca 0x11403180b2803b 0x1044037846500ea) (w 0x3c400c801d0156 0x66055805f002a 0x7614a8677029d 0xae054807b0315)))))) (q (q (q (q (q (w 0x3ac074801300b5 0x16e0c58094808b 0x64a026c04d01d5 0x172432a833b08ee) (w 0x18e18785e480bf 0x84a037c0370d91 0x1642eb400b8016 0x178a03dc0370f22)) (q (w 0x18e2de859d00c6 0x22050c0970011 0x21a054c09d05fa 0x21e02884630222) (w 0x1f2055c42302ad 0x1ba03ec019103a 0x17406b805b0036 0x102c0864005800a))) (q (q (w 0x182037c0a70096 0x67c2e485bb05d2 0x59432a85d70482 0xce019809c80c3) (w 0x2c600a80890141 0x1ac01280a50155 0x2c400c80150142 0x1d403d8410804b)) (q (w 0x1ac05885c9004a 0x1212012c0150142 0x6d427d406780ce 0x1fa03dc7f5025e) (w 0x3aa03fc05100ae 0x101c03d40b18416 0xcac2eb40b380fe 0x59432a80b10166)))) (q (q (q (w 0x2059c0890c92 0x8b2000c5e700ce 0x17c0d482a9011e 0x29402080e30002) (w 0x3c28684e702ca 0x2a2000c5db0b92 0xd7400a8019010e 0x27c37883088083)) (q (w 0x4058804100c6 0x172400784e7014a 0x9400c80150166 0xd7400680628003) (w 0x29403580ab0b92 0x162006c019002a 0x2ac006805f0016 0x17240b2800100d6))) (q (q (w 0x941ae80b3014a 0x112000c0150032 0x640008003009a 0x122001c06d0003) (w 0x202409180690ece 0x641ad803900ea 0xd2400a800100de 0x54015400b8006)) (q (w 0x80c3c082a6801b 0x6cc05e40258e2a 0x101c188864b0022 0xadc15482e1004a) (w 0x341b985e10bae 0x59432a83490016 0x5400c806f014e 0xc000804b007e))))) (q (q (q (q (w 0x3615485d68017 0x2c052837300c1 0x6000803f0006 0x1e4c001c37302f9) (w 0xdc04980a5006e 0x2ec2b0400b8c92 0x7c41548065024e 0x48c369802f02a6)) (q (w 0x2741b9859b0076 0x89434780930012 0x642ed829309f2 0x9600087d5002a) (w 0xb8431580270e15 0x59432a813f0552 0xa4c27c8225096e 0x48c0eb8082804f))) (q (q (w 0x17ac01885e70906 0xdcc0078535004e 0x542ed859b0da6 0x115c1c88562801f) (w 0x9e09f81590c22 0x3c01381470361 0x59432a83730da6 0x542ed829309f2)) (q (w 0xdb403f802508c6 0x2c324801906ba 0x407782d10faa 0x7a012c6f1001f) (w 0xaa40ac82710cf6 0x7e14984f904ce 0x17a42b886c503c5 0x7c2ce8679008e)))) (q (q (q (w 0xb441b9800f004a 0x176c11284b704ae 0x641ae836d00fe 0x2c32480ef002a) (w 0x212005c0890002 0xc02b8091072e 0x17432586dd0316 0x5401b879300da)) (q (w 0x2c025803f0002 0x1b402e84fc8007 0x400580390006 0xdcc1d881648007) (w 0x2c0e485d68017 0x28434d85c90017 0x24c00a8003014a 0x9c4006400f806e))) (q (q (w 0x3c06b83f506e6 0x29400080370126 0x3e0578008801b 0x1c4074401f8002) (w 0x9618d822d00e6 0x942e481c904cd 0x29400f869b0bae 0x3405780050006)) (q (w 0x1600080150032 0x4f4005400d80da 0x1724002803f001a 0x60008003014a) (w 0x11403587e30155 0x5400c80970142 0x3ac0098007014a 0x112001c00101d2))))))) (q (q (q (q (q (w 0x5430c80ab0fc6 0x160748007014a 0xcba005c03300b5 0x1ec302400d8226) (w 0x343068063005a 0x1404c800b08c6 0x5400c800306ba 0x2340e78007014a)) (q (w 0xe00080e901d6 0x22002c09f0645 0x2bc3ea80050132 0x3a407580130006) (w 0x3d42ac40038002 0x12742b740058b02 0x175c2c0800501e6 0x4001803f00da))) (q (q (w 0x9340dc834e8003 0x1dbc014802d05c2 0x594271831f0432 0x5fc2ef40038b92) (w 0x72002c59b0ade 0x1400c87f502c6 0x1dc2e480530246 0x5401b80a10112)) (q (w 0x3a407580130086 0x13c3758002800f 0x4e404a805508c6 0x1f5433f881d00fa) (w 0x3ac009808d0032 0x1c1ae800101d2 0x65c01083de8007 0x1dbc01e8225096e)))) (q (q (q (w 0x2040cc82e10e4e 0x127c00a835d011a 0x13dc0eb804f063e 0x118c028856f00f6) (w 0x3ac07480a30016 0x64051800f002a 0x407480eb0026 0x121a004c003000e)) (q (w 0x874254870306f6 0x4052831f0d66 0x27c04a800508c6 0x2b430c81b700ee) (w 0x1c00180090b92 0x3ac00980150032 0xb84276400381d2 0x118c1ae860d005a))) (q (q (w 0x3c00a85c90016 0x1ac324800d0142 0x3ac04680130006 0x400c801501d2) (w 0x15ba003c06d0007 0x6642e482e102d2 0x1acc18f8015025a 0xc05287e3007e)) (q (w 0x1722004c6f10002 0x1c1a48005800a 0x3b2005c009002a 0x191c053835b0046) (w 0xdc27b810f00d2 0xcd415a811e801b 0x1efc05382bf019a 0x3e0008003007e))))) (q (q (q (w 0x3c009c0150009 0xc7c0058007001a 0xc01f8001014a 0x24009400b8012) (w 0x1a3c00a81488013 0x180c37f400d844a 0x343df87330726 0x29c03780ed002e)) (q (w 0x2c03680090692 0xc0008019014a 0x22c0d980b68013 0x3b400880b90616) (w 0x12c01f80070136 0x2600080090006 0x1e2005c06909ed 0x1b22006c0750daa))) (q (q (w 0x1c02e851b0036 0x2c0048039001a 0x2400080350006 0x29c0024001814a) (w 0x400a80070a36 0x4f403640018012 0x180090002 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h57 h59 h61 h79 h80 h84 h95 h96 h97 h109 h111 h119 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have good : Claims4 f s2521673 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z3015 u90 90) u114 114) u121 121),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z471,Z2032,Z3328,Z471⟩,⟨Z936,Z2255,Z3801,Z936⟩,⟨Z1247,Z2678,(R (R Z3951 u45 45) u109 109),Z1247⟩⟩,⟨⟨Z159,(R u34 Z1810 34),Z3111,Z159⟩,⟨(R u79 Z550 79),(R (R Z2086 u33 33) u45 45),Z3538,(R u79 Z550 79)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2349,Z3854,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R Z1392 u95 95),(R Z2748 u119 119),Z4046,(R Z1392 u95 95)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u34 Z1911 34),(R Z3201 u61 61),(R (R Z298 u66 66) u86 86)⟩,⟨Z618,Z2171,Z3596,Z618⟩,⟨(R u18 Z1087 18),Z2456,Z3881,(R u18 Z1087 18)⟩,⟨(R Z1473 u61 61),Z2787,Z4109,(R Z1473 u61 61)⟩⟩,⟨⟨(R u79 Z346 79),Z1991,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u79 Z346 79)⟩,⟨(R Z721 u80 80),Z2223,Z3719,(R Z721 u80 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2604,Z3914,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u96 Z1530 96),(R (R Z2909 u119 119) u128 128),(R (R Z4132 u45 45) u109 109),(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1777,(R u127 Z3051 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z509 u66 66) u90 90),Z2046,Z3339,(R (R Z509 u66 66) u90 90)⟩,⟨(R u84 Z952 84),Z2261,Z3816,(R u84 Z952 84)⟩,⟨(R Z1256 u17 17),(R u84 Z2691 84),Z3957,(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1836 98),(R Z3120 u128 128),(R u1 Z207 1)⟩,⟨(R u79 Z557 79),Z2117,Z3543,(R u79 Z557 79)⟩,⟨Z1037,Z2370,Z3861,Z1037⟩,⟨Z1398,Z2753,Z4054,Z1398⟩⟩,⟨⟨Z310,(R u98 Z1932 98),Z3212,Z310⟩,⟨(R u79 Z656 79),Z2183,Z3633,(R u79 Z656 79)⟩,⟨Z1140,Z2461,Z3885,Z1140⟩,⟨Z1490,(R (R Z2805 u86 86) u114 114),(R (R Z4114 u45 45) u109 109),Z1490⟩⟩,⟨⟨(R Z401 u80 80),(R Z2007 u119 119),(R u63 Z3266 63),(R Z401 u80 80)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2230,Z3759,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z2620 u55 55) u59 59),Z3924,(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u63 Z1568 63),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4139,(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1789,(R Z3068 u121 121),(R u65 Z115 65)⟩,⟨Z520,Z2054,Z3432,Z520⟩,⟨(R Z969 u81 81),Z2267,Z3828,(R Z969 u81 81)⟩,⟨Z1342,(R (R Z2722 u55 55) u61 61),Z4025,Z1342⟩⟩,⟨⟨(R u65 Z231 65),Z1862,(R u127 Z3154 127),(R u65 Z231 65)⟩,⟨Z571,(R u98 Z2148 98),Z3575,Z571⟩,⟨Z1064,(R Z2376 u109 109),Z3866,Z1064⟩,⟨(R u96 Z1427 96),Z2767,Z4060,(R u96 Z1427 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1943 98),(R Z3224 u128 128),(R u79 Z335 79)⟩,⟨Z703,Z2205,Z3642,Z703⟩,⟨(R Z1154 u55 55),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3901,(R Z1154 u55 55)⟩,⟨(R Z1496 u95 95),(R Z2880 u55 55),Z4120,(R Z1496 u95 95)⟩⟩,⟨⟨(R u65 Z434 65),Z2011,(R u63 Z3272 63),(R u65 Z434 65)⟩,⟨Z788,Z2236,Z3763,Z788⟩,⟨(R u96 Z1217 96),(R Z2643 u119 119),Z3931,(R u96 Z1217 96)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2965,Z4156,(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1794 u97 97),(R Z3093 u59 59),(R u65 Z128 65)⟩,⟨(R u79 Z539 79),Z2060,Z3495,(R u79 Z539 79)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2273,Z3832,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R Z1367 u59 59),Z2743,Z4038,(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1900 u97 97) u109 109),Z3194,(R u65 Z238 65)⟩,⟨(R Z613 u80 80),(R u98 Z2158 98),Z3589,(R Z613 u80 80)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u63 Z2390 63),Z3875,(R (R Z1072 u81 81) u86 86)⟩,⟨(R u84 Z1440 84),(R Z2778 u50 50),Z4103,(R u84 Z1440 84)⟩⟩,⟨⟨Z342,(R Z1979 u55 55),(R Z3229 u128 128),Z342⟩,⟨Z716,(R Z2218 u111 111),Z3684,Z716⟩,⟨(R Z1176 u95 95),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3908 u45 45) u109 109),(R Z1176 u95 95)⟩,⟨Z1510,Z2897,(R (R Z4127 u45 45) u109 109),Z1510⟩⟩,⟨⟨(R u65 Z447 65),Z2025,Z3320,(R u65 Z447 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),Z2250,Z3787,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1235,Z2652,Z3938,Z1235⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u57 Z2972 57),Z4161,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1746,(R (R (R Z3016 u90 90) u114 114) u121 121),(R u65 Z24 65)⟩,⟨Z472,Z2039,Z3331,Z472⟩,⟨(R (R Z941 u17 17) u20 20),Z2256,Z3803,(R (R Z941 u17 17) u20 20)⟩,⟨(R u57 Z1248 57),(R u84 Z2680 84),Z3952,(R u57 Z1248 57)⟩⟩,⟨⟨(R u84 Z175 84),(R u98 Z1826 98),Z3117,(R u84 Z175 84)⟩,⟨(R u79 Z551 79),Z2094,Z3539,(R u79 Z551 79)⟩,⟨Z1023,Z2367,Z3858,Z1023⟩,⟨(R Z1393 u95 95),(R Z2749 u119 119),Z4048,(R Z1393 u95 95)⟩⟩,⟨⟨Z300,(R u34 Z1916 34),Z3209,Z300⟩,⟨(R u79 Z645 79),Z2177,Z3613,(R u79 Z645 79)⟩,⟨(R u18 Z1094 18),Z2458,Z3882,(R u18 Z1094 18)⟩,⟨Z1480,Z2793,Z4110,Z1480⟩⟩,⟨⟨Z349,Z1997,(R u127 Z3253 127),Z349⟩,⟨(R Z723 u80 80),Z2224,Z3722,(R Z723 u80 80)⟩,⟨Z1182,(R (R Z2615 u55 55) u59 59),Z3916,Z1182⟩,⟨(R u96 Z1542 96),(R (R Z2910 u119 119) u128 128),Z4135,(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨Z88,Z1778,(R u127 Z3061 127),Z88⟩,⟨(R (R Z510 u66 66) u90 90),Z2047,Z3341,(R (R Z510 u66 66) u90 90)⟩,⟨Z961,Z2262,Z3817,Z961⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R u84 Z2692 84),Z3959,(R (R (R Z1285 u81 81) u90 90) u121 121)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1837 98),(R Z3122 u128 128),(R u1 Z211 1)⟩,⟨Z558,(R u34 Z2125 34),Z3553,Z558⟩,⟨Z1038,Z2371,Z3862,Z1038⟩,⟨Z1404,Z2755,(R (R Z4055 u45 45) u109 109),Z1404⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1936 98),Z3213,(R u79 Z328 79)⟩,⟨(R u79 Z658 79),Z2185,Z3635,(R u79 Z658 79)⟩,⟨Z1146,Z2472,Z3886,Z1146⟩,⟨Z1493,Z2859,Z4115,Z1493⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z2008 u111 111) u119 119),(R u63 Z3267 63),(R Z403 u80 80)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2232,Z3760,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u84 Z1214 84),Z2640,Z3928,(R u84 Z1214 84)⟩,⟨(R u63 Z1571 63),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4140,(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1790,Z3071,(R u65 Z125 65)⟩,⟨Z522,Z2055,Z3437,Z522⟩,⟨(R u84 (R u82 Z997 82) 84),Z2268,Z3829,(R u84 (R u82 Z997 82) 84)⟩,⟨(R Z1363 u59 59),(R (R Z2726 u55 55) u61 61),Z4028,(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z232 65),Z1881,(R u127 Z3165 127),(R u65 Z232 65)⟩,⟨Z588,(R u98 Z2151 98),Z3577,Z588⟩,⟨Z1065,(R Z2377 u109 109),Z3868,Z1065⟩,⟨(R u96 (R u84 Z1437 84) 96),Z2768,Z4061,(R u96 (R u84 Z1437 84) 96)⟩⟩,⟨⟨Z336,(R u98 Z1944 98),(R Z3225 u128 128),Z336⟩,⟨Z704,Z2211,Z3644,Z704⟩,⟨(R Z1155 u55 55),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3902,(R Z1155 u55 55)⟩,⟨(R Z1497 u95 95),(R Z2881 u55 55),Z4122,(R Z1497 u95 95)⟩⟩,⟨⟨(R u65 Z437 65),Z2019,Z3317,(R u65 Z437 65)⟩,⟨Z790,Z2239,Z3773,Z790⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z2645 u119 119),Z3934,(R u96 (R u84 Z1225 84) 96)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u57 Z2966 57),Z4157,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1795 u97 97),(R Z3094 u59 59),(R u65 Z129 65)⟩,⟨(R u79 Z543 79),Z2064,Z3496,(R u79 Z543 79)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2329,Z3833,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R Z1388 u95 95),Z2745,(R (R Z4040 u45 45) u109 109),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1903 u97 97) u109 109),(R Z3198 u61 61),(R u65 Z239 65)⟩,⟨(R Z614 u80 80),(R u98 Z2160 98),Z3591,(R Z614 u80 80)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u63 Z2399 63),Z3876,(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z1469 u61 61),(R Z2779 u50 50),(R (R Z4104 u45 45) u109 109),(R Z1469 u61 61)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1983 u55 55),(R u63 Z3235 63),(R u79 Z343 79)⟩,⟨(R Z718 u80 80),(R Z2219 u111 111),Z3686,(R Z718 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3909,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1519,Z2901,(R (R Z4128 u45 45) u109 109),Z1519⟩⟩,⟨⟨(R u65 Z449 65),Z2027,Z3324,(R u65 Z449 65)⟩,⟨Z917,Z2252,Z3789,Z917⟩,⟨Z1236,Z2664,Z3945,Z1236⟩,⟨(R u98 Z1735 98),Z2977,Z4163,(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1763,(R u127 Z3049 127),(R u65 Z25 65)⟩,⟨Z489,Z2042,Z3333,Z489⟩,⟨(R u84 Z950 84),Z2257,Z3806,(R u84 Z950 84)⟩,⟨(R u57 Z1251 57),Z2681,Z3955,(R u57 Z1251 57)⟩⟩,⟨⟨(R u84 Z187 84),(R u98 Z1827 98),(R Z3118 u128 128),(R u84 Z187 84)⟩,⟨(R u79 Z555 79),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3540,(R u79 Z555 79)⟩,⟨Z1025,Z2368,Z3859,Z1025⟩,⟨Z1394,(R Z2750 u119 119),Z4049,Z1394⟩⟩,⟨⟨Z303,(R u34 Z1917 34),Z3210,Z303⟩,⟨(R u79 Z646 79),Z2179,Z3620,(R u79 Z646 79)⟩,⟨Z1129,Z2459,Z3883,Z1129⟩,⟨Z1481,(R (R Z2802 u86 86) u114 114),Z4112,Z1481⟩⟩,⟨⟨Z363,(R (R Z2005 u111 111) u119 119),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z363⟩,⟨(R u79 Z761 79),Z2228,Z3756,(R u79 Z761 79)⟩,⟨Z1185,(R (R Z2616 u55 55) u59 59),Z3917,Z1185⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z2911 u128 128),Z4136,(R (R Z1551 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1780,(R u127 Z3062 127),(R u1 Z99 1)⟩,⟨Z512,Z2051,Z3399,Z512⟩,⟨Z962,Z2265,Z3826,Z962⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),Z2700,Z3960,(R (R (R Z1286 u81 81) u90 90) u121 121)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1839 98),(R Z3123 u128 128),(R u65 Z221 65)⟩,⟨Z562,(R u34 Z2128 34),Z3572,Z562⟩,⟨Z1039,Z2374,Z3863,Z1039⟩,⟨(R u96 (R u84 Z1425 84) 96),Z2756,Z4056,(R u96 (R u84 Z1425 84) 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1937 98),Z3222,(R u79 Z331 79)⟩,⟨(R Z669 u109 109),(R Z2193 u59 59),Z3639,(R Z669 u109 109)⟩,⟨(R Z1151 u55 55),(R (R Z2482 u111 111) u128 128),Z3895,(R Z1151 u55 55)⟩,⟨(R Z1494 u95 95),Z2870,Z4118,(R Z1494 u95 95)⟩⟩,⟨⟨Z406,(R (R Z2009 u111 111) u119 119),(R u63 Z3269 63),Z406⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2233,Z3761,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u84 Z1215 84),(R Z2641 u119 119),Z3929,(R u84 Z1215 84)⟩,⟨(R u96 Z1643 96),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4153,(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1791,Z3086,(R u65 Z126 65)⟩,⟨Z528,Z2057,Z3439,Z528⟩,⟨(R u84 (R u82 Z998 82) 84),Z2269,Z3830,(R u84 (R u82 Z998 82) 84)⟩,⟨(R Z1364 u59 59),Z2732,Z4032,(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z233 65),Z1882,(R (R Z3175 u109 109) u121 121),(R u65 Z233 65)⟩,⟨Z590,(R u98 Z2154 98),Z3578,Z590⟩,⟨Z1069,(R Z2380 u109 109),Z3873,Z1069⟩,⟨(R u96 (R u84 Z1438 84) 96),Z2769,Z4063,(R u96 (R u84 Z1438 84) 96)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1948 98),(R Z3226 u128 128),(R u79 Z340 79)⟩,⟨Z705,Z2216,Z3647,Z705⟩,⟨Z1158,Z2488,Z3906,Z1158⟩,⟨(R Z1499 u95 95),(R Z2883 u55 55),Z4123,(R Z1499 u95 95)⟩⟩,⟨⟨(R u65 Z443 65),Z2020,Z3318,(R u65 Z443 65)⟩,⟨Z792,Z2242,Z3774,Z792⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z2646 u119 119),Z3935,(R u96 (R u84 Z1226 84) 96)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u57 Z2968 57),Z4158,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1796 u97 97),(R Z3096 u59 59),(R u65 Z130 65)⟩,⟨(R u79 Z544 79),(R u57 Z2074 57),Z3500,(R u79 Z544 79)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2345,Z3835,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R Z1389 u95 95),Z2746,Z4041,(R Z1389 u95 95)⟩⟩,⟨⟨Z282,Z1905,(R Z3199 u61 61),Z282⟩,⟨(R Z616 u80 80),(R u98 Z2161 98),Z3593,(R Z616 u80 80)⟩,⟨(R u18 Z1077 18),Z2435,Z3879,(R u18 Z1077 18)⟩,⟨(R Z1470 u61 61),Z2781,Z4105,(R Z1470 u61 61)⟩⟩,⟨⟨(R u79 Z344 79),Z1985,(R u63 Z3236 63),(R u79 Z344 79)⟩,⟨(R Z719 u80 80),(R Z2221 u111 111),Z3690,(R Z719 u80 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3912,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1520,(R (R Z2906 u119 119) u128 128),(R (R Z4129 u45 45) u109 109),Z1520⟩⟩,⟨⟨(R u65 Z450 65),Z2028,Z3325,(R u65 Z450 65)⟩,⟨Z934,Z2253,Z3793,Z934⟩,⟨(R u57 Z1239 57),(R (R Z2671 u20 20) u50 50),Z3949,(R u57 Z1239 57)⟩,⟨(R u98 Z1736 98),Z2978,Z4164,(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1768 u33 33),(R u127 Z3050 127),(R u65 Z28 65)⟩,⟨Z498,Z2045,Z3335,Z498⟩,⟨(R u84 Z951 84),Z2258,Z3813,(R u84 Z951 84)⟩,⟨(R u57 Z1254 57),(R u84 Z2682 84),Z3956,(R u57 Z1254 57)⟩⟩,⟨⟨Z194,(R u98 Z1828 98),(R Z3119 u128 128),Z194⟩,⟨(R u79 Z556 79),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3542,(R u79 Z556 79)⟩,⟨Z1027,Z2369,Z3860,Z1027⟩,⟨Z1397,(R Z2752 u119 119),Z4053,Z1397⟩⟩,⟨⟨Z306,(R u34 Z1922 34),Z3211,Z306⟩,⟨(R u79 Z647 79),Z2181,Z3632,(R u79 Z647 79)⟩,⟨Z1132,Z2460,Z3884,Z1132⟩,⟨Z1482,(R (R Z2804 u86 86) u114 114),Z4113,Z1482⟩⟩,⟨⟨Z377,(R Z2006 u111 111),(R u63 Z3265 63),Z377⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2229,Z3758,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1192,(R (R Z2619 u55 55) u59 59),Z3918,Z1192⟩,⟨(R u63 Z1566 63),(R u57 Z2922 57),Z4137,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1781,(R u127 Z3063 127),(R u1 Z103 1)⟩,⟨Z515,Z2052,Z3427,Z515⟩,⟨Z963,Z2266,Z3827,Z963⟩,⟨Z1341,Z2707,(R (R Z4024 u45 45) u109 109),Z1341⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1840 98),(R u127 Z3152 127),(R u65 Z225 65)⟩,⟨Z565,(R u98 Z2145 98),Z3574,Z565⟩,⟨Z1063,Z2375,Z3864,Z1063⟩,⟨(R u96 Z1426 96),Z2757,Z4059,(R u96 Z1426 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1942 98),Z3223,(R u79 Z334 79)⟩,⟨Z689,(R Z2195 u59 59),Z3641,Z689⟩,⟨(R Z1153 u55 55),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3896,(R Z1153 u55 55)⟩,⟨(R Z1495 u95 95),Z2878,Z4119,(R Z1495 u95 95)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z2010 u111 111) u119 119),(R u63 Z3270 63),(R u1 Z411 1)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2235,Z3762,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u96 Z1216 96),(R Z2642 u119 119),(R (R Z3930 u45 45) u109 109),(R u96 Z1216 96)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4154,(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1792,(R Z3092 u59 59),(R u65 Z127 65)⟩,⟨(R Z534 u15 15),Z2059,Z3488,(R Z534 u15 15)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2271,Z3831,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R Z1366 u59 59),Z2736,Z4034,(R Z1366 u59 59)⟩⟩,⟨⟨(R u65 Z237 65),Z1894,Z3177,(R u65 Z237 65)⟩,⟨(R Z612 u80 80),(R u98 Z2157 98),Z3579,(R Z612 u80 80)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u63 Z2388 63),Z3874,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u96 Z1439 96),(R Z2776 u50 50),Z4064,(R u96 Z1439 96)⟩⟩,⟨⟨(R u79 Z341 79),Z1958,(R Z3227 u128 128),(R u79 Z341 79)⟩,⟨Z707,(R Z2217 u111 111),Z3680,Z707⟩,⟨Z1161,(R u57 Z2499 57),Z3907,Z1161⟩,⟨Z1500,(R Z2884 u55 55),(R (R Z4124 u45 45) u109 109),Z1500⟩⟩,⟨⟨(R u65 Z446 65),Z2021,Z3319,(R u65 Z446 65)⟩,⟨Z795,Z2243,Z3784,Z795⟩,⟨(R u96 Z1228 96),Z2647,Z3936,(R u96 Z1228 96)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u57 Z2969 57),Z4160,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨Z146,(R u34 Z1802 34),Z3107,Z146⟩,⟨(R u79 Z545 79),(R u57 Z2080 57),Z3536,(R u79 Z545 79)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2348,Z3837,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R Z1390 u95 95),(R Z2747 u119 119),Z4045,(R Z1390 u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u34 Z1910 34),(R Z3200 u61 61),(R (R Z296 u66 66) u86 86)⟩,⟨(R Z617 u80 80),Z2170,Z3594,(R Z617 u80 80)⟩,⟨(R u18 Z1081 18),Z2450,Z3880,(R u18 Z1081 18)⟩,⟨(R Z1471 u61 61),Z2782,Z4108,(R Z1471 u61 61)⟩⟩,⟨⟨Z345,Z1988,(R u63 Z3246 63),Z345⟩,⟨(R Z720 u80 80),(R Z2222 u111 111),Z3697,(R Z720 u80 80)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2594,Z3913,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u96 Z1529 96),(R (R Z2907 u119 119) u128 128),(R (R Z4131 u45 45) u109 109),(R u96 Z1529 96)⟩⟩,⟨⟨Z460,Z2031,Z3327,Z460⟩,⟨Z935,Z2254,Z3799,Z935⟩,⟨(R u57 Z1242 57),(R (R Z2673 u20 20) u50 50),Z3950,(R u57 Z1242 57)⟩,⟨(R u98 Z1739 98),Z3003,Z4167,(R u98 Z1739 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
