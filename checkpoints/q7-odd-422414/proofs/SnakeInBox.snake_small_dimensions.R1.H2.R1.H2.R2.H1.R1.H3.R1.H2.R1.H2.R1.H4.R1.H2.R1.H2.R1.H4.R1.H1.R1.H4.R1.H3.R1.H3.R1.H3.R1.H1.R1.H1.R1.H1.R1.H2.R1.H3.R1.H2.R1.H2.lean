import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2514689 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351119769646) (lf 90119) (lf 90119)) (lf 1450033) (lf 1761367) (lf 3162371)) (node (node (lf 11745222791) (lf 16108003440) (lf 11745222791) (lf 11745222791)) (lf 100617260679318) (lf 12987084340327049003088) (lf 3277119)) (node (lf 12550627467) (lf 1876181) (lf 138004616012003) (lf 3506539)) (node (lf 3825606697) (lf 14832771277) (lf 8389566517) (lf 12214255640))) (node (node (node (lf 2617434119) (lf 117660227125306) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 999917328870719638) (lf 3211535)) (node (lf 3422773267) (lf 11584834534455803985946) (lf 958565) (lf 3162443)) (node (lf 319523) (lf 127008023060679) (lf 68726792478797) (lf 3473779)) (node (lf 90068884532267570048622626) (lf 113813078204559) (lf 66527500640313) (lf 12214255644))) (node (node (node (lf 5033287691) (lf 16107044931) (lf 5033287691) (lf 5033287691)) (lf 7852171315) (lf 136354006204616) (lf 3309861)) (node (lf 1237015) (lf 1126002723126591642) (lf 127008761233574) (lf 3490135)) (node (lf 1482925) (lf 99135754527527676485877768) (lf 8855504637150434525356) (lf 3416479)) (node (lf 3288703019) (lf 7583965201) (lf 68727329366109) (lf 12215148598))) (node (node (node (lf 11543879818) (lf 128657222615126) (lf 11543879818) (lf 11543879818)) (lf 34638441930775) (lf 8389369885) (lf 3506485)) (node (lf 31337759301653) (lf 4228341807) (lf 136904835915977) (lf 3162467)) (node (lf 127005338443943) (lf 113813212455051) (lf 132506990739632) (lf 12482723856)) (node (lf 26941189349391) (lf 118211795902611) (lf 1139548161054703804) (lf 16107462768)))) (node (node (node (node (lf 9518817198302440800262) (lf 113261912113206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695639569) (lf 12617996333166656897094) (lf 3260675)) (node (node (lf 927837190347636870) (lf 16913309820) (lf 927837190347636870) (lf 927837190347636870)) (lf 66524279136297) (lf 1585337443887546448) (lf 3178821)) (node (lf 10478020865789331144716) (lf 56630151028807) (lf 138004481728715) (lf 3309933)) (node (lf 11879653543) (lf 1695823) (lf 112434676557187076642734132) (lf 14362001432))) (node (node (node (lf 11208351879) (lf 126456320278586) (lf 11208351879) (lf 11208351879)) (lf 92484965266054652776169490) (lf 8120901719) (lf 3490065)) (node (lf 10403094675) (lf 103916399648923) (lf 2007269) (lf 3408207)) (node (lf 1368227) (lf 127008023044231) (lf 110016382146554406048989228) (lf 3309941)) (node (lf 129204361732267) (lf 999913480378695822) (lf 13872528070709319761976) (lf 14362001436))) (node (node (node (lf 10403029131) (lf 13825163342) (lf 10403029131) (lf 10403029131)) (lf 7852236853) (lf 12765570287955624935450) (lf 3162411)) (node (lf 47830433718279) (lf 68723570860061) (lf 62129454243881) (lf 3391835)) (node (lf 1368103) (lf 14564335817) (lf 62129722695761) (lf 3383707)) (node (lf 7315267629) (lf 131955422773452) (lf 14020102025498824769596) (lf 13825064995))) (node (node (node (lf 25839664226315) (lf 827482) (lf 25839664226315) (lf 25839664226315)) (lf 30239992635415) (lf 1826911) (lf 3473719)) (node (lf 10330573028832560988180) (lf 1540272) (lf 136904835670185) (lf 3408231)) (node (lf 127005875364007) (lf 1679437) (lf 7852548179) (lf 737296)) (node (lf 11142112670088899674126) (lf 1744981) (lf 1056863) (lf 16912769148)))) (node (node (node (node (lf 1204363) (lf 15369420854) (lf 1204363) (lf 1204363)) (lf 11879702697) (lf 119311441748167) (lf 3416479)) (node (node (lf 26939175837705) (lf 138553901154406) (lf 26939175837705) (lf 26939175837705)) (lf 11511025036863824265240) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 10478164998020038557708) (lf 47834057990151) (lf 1126029664987136170) (lf 3408241)) (node (lf 32438747504683) (lf 12322848423588720623686) (lf 139104664330421) (lf 15435874328))) (node (node (node (lf 13356032135) (lf 138550948364346) (lf 13356032135) (lf 13356032135)) (lf 102816619585683) (lf 5973385241) (lf 3244315)) (node (lf 12013756563) (lf 102816351084699) (lf 1612345848116068390) (lf 3162451)) (node (lf 335907) (lf 1646665) (lf 132507057873101) (lf 3424633)) (node (lf 129205167055019) (lf 5436465225) (lf 16712106200) (lf 15435874332))) (node (node (node (lf 11476885643) (lf 128656685744206) (lf 11476885643) (lf 11476885643)) (lf 16443154611) (lf 6241869901) (lf 3408175)) (node (lf 10256777044238822162438) (lf 12685107373) (lf 66528037642281) (lf 3318163)) (node (lf 30239724199943) (lf 50033081294923) (lf 13577380161132188991536) (lf 3506559)) (node (lf 12684992683) (lf 50033618231379) (lf 139105067180253) (lf 737315))) (node (node (node (lf 43433863553039) (lf 16107044954) (lf 43433863553039) (lf 43433863553039)) (lf 11437233557518980268054) (lf 6376087639) (lf 3277113)) (node (lf 32437539397651) (lf 811075) (lf 1925227) (lf 3539303)) (node (lf 8486322024707362447522) (lf 7315529805) (lf 203417436569650) (lf 15704342544)) (node (lf 97318524510351) (lf 102762974726248130400632852) (lf 2056415) (lf 113261375242286)))) (node (node (node (node (lf 4764803079) (lf 136351656640566) (lf 4764803079) (lf 4764803079)) (lf 16174686377) (lf 999917878962176198) (lf 3547567)) (node (node (lf 10035389090457605734408) (lf 136355548954736) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 34638710399003) (lf 1876069) (lf 3342663)) (node (lf 1237135) (lf 98531217785703672605851654) (lf 1941613) (lf 3506545)) (node (lf 58827831894059) (lf 114912858300615) (lf 2039929) (lf 16912449560))) (node (node (node (lf 1138699) (lf 827459) (lf 1138699) (lf 1138699)) (lf 837768498751226002) (lf 103972048106303450790821912) (lf 3178789)) (node (lf 15944596496403) (lf 846779546229620890) (lf 127558852821190) (lf 3359063)) (node (lf 1482915) (lf 4899528713) (lf 130307900154029) (lf 3187075)) (node (lf 8633913991695816810658) (lf 7583965261) (lf 16980598971) (lf 16912449564))) (node (node (node (lf 1155085) (lf 14362034262) (lf 1155085) (lf 1155085)) (lf 1499191) (lf 8389369941) (lf 3522863)) (node (lf 12282159239) (lf 16980091061) (lf 108807751488355205353373736) (lf 3473761)) (node (lf 88858040197222780681601030) (lf 50033081278475) (lf 132507057856689) (lf 286736)) (node (lf 15906250925) (lf 6107619411) (lf 139104664527037) (lf 15436374118))) (node (node (node (lf 9961593089371192508422) (lf 15436914790) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 100617260679318) (lf 1827031) (lf 3473723)) (node (lf 50031738724379) (lf 1745097) (lf 1630362445917470794) (lf 3359083)) (node (lf 1384489) (lf 100344827939109294114947084) (lf 8389599349) (lf 229400)) (node (lf 96768768688294) (lf 14832836821) (lf 1056893) (lf 15369355310))))) (node (node (node (node (node (lf 286727) (lf 138550143057966) (lf 286727) (lf 286727)) (lf 26941189365777) (lf 48934106587207) (lf 3187075)) (node (node (lf 13892706439) (lf 16643981413) (lf 13892706439) (lf 13892706439)) (lf 31339772813337) (lf 1585318752055656528) (lf 3309887)) (node (lf 102264984453258) (lf 125358554317000) (lf 130307900334251) (lf 3539307)) (node (lf 7046832169) (lf 15906513101) (lf 68727597867093) (lf 12482723864))) (node (node (node (lf 4764917767) (lf 12482986042) (lf 4764917767) (lf 4764917767)) (lf 32439284424723) (lf 1777753) (lf 3326223)) (node (lf 5570256915) (lf 11584825526706189451290) (lf 1876195) (lf 3342667)) (node (lf 352291) (lf 127008023109831) (lf 68726792478765) (lf 3506547)) (node (lf 90068884478223274941366282) (lf 999913480378728646) (lf 13872528070710125199448) (lf 12482723868))) (node (node (node (lf 2885902347) (lf 16643981379) (lf 2885902347) (lf 2885902347)) (lf 4094107701) (lf 50033349713947) (lf 3326245)) (node (lf 30238247673875) (lf 1548349) (lf 1908841) (lf 3539287)) (node (lf 1876141) (lf 14027399367) (lf 9298226494919463764140) (lf 3506557)) (node (lf 4094009387) (lf 132505178595533) (lf 68727329366077) (lf 12482723875))) (node (node (node (lf 13691363466) (lf 131955757547606) (lf 13691363466) (lf 13691363466)) (lf 31339772698647) (lf 14832795852) (lf 3359031)) (node (lf 31337759301641) (lf 4228309039) (lf 136904835915945) (lf 3309923)) (node (lf 100616656707719) (lf 129206509461643) (lf 132506990543024) (lf 548880)) (node (lf 26941189316623) (lf 14363033811) (lf 1139548161054572732) (lf 16643981347)))) (node (node (node (node (lf 1138823) (lf 117659958689846) (lf 1138823) (lf 1138823)) (lf 11215841098488869093392) (lf 12617996333166656897046) (lf 3293443)) (node (node (lf 9346855575561) (lf 128658296356966) (lf 9346855575561) (lf 9346855575561)) (lf 66524279136281) (lf 1585337443753328720) (lf 3195205)) (node (lf 10478164980977407000588) (lf 43435608825863) (lf 138004481728683) (lf 3342701)) (node (lf 15637749927) (lf 44535523139655) (lf 139104933028053) (lf 737304))) (node (node (node (lf 13355835527) (lf 128655343566906) (lf 13355835527) (lf 13355835527)) (lf 102816619602099) (lf 5973401625) (lf 3522833)) (node (lf 10403111059) (lf 138001394393267) (lf 1892455) (lf 3440975)) (node (lf 1400995) (lf 963883583378350214) (lf 110016824868412175078228012) (lf 3342709)) (node (lf 102815948431499) (lf 999912930287337614) (lf 136905641238745) (lf 737308))) (node (node (node (lf 10403045515) (lf 13825253454) (lf 10403045515) (lf 10403045515)) (lf 7852171285) (lf 12765570287405265141786) (lf 3244331)) (node (lf 47832447000599) (lf 68723570810909) (lf 66527500755017) (lf 3473755)) (node (lf 30239724216359) (lf 15638077641) (lf 62129722695729) (lf 3408255)) (node (lf 7315365933) (lf 131955422773448) (lf 14020102025498287898684) (lf 13825761358))) (node (node (node (lf 43431850270731) (lf 1876058) (lf 43431850270731) (lf 43431850270731)) (lf 34638307581975) (lf 778331) (lf 3506487)) (node (lf 10330573028832560988168) (lf 581699) (lf 8855486620552901755048) (lf 3424615)) (node (lf 127005338427527) (lf 5436448843) (lf 7852417075) (lf 827408)) (node (lf 11142112670088899641358) (lf 7852433491) (lf 1056831) (lf 100067235512366)))) (node (node (node (node (lf 1335435) (lf 126456051843126) (lf 1335435) (lf 1335435)) (lf 132503030849705) (lf 119311441748119) (lf 3449251)) (node (node (lf 10035244958226898321416) (lf 131957099724906) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 11511308765289616048152) (lf 1053968771944571042) (lf 3342661)) (node (lf 1269911) (lf 56630151012359) (lf 1062978719843958954) (lf 3441009)) (node (lf 58827026571307) (lf 12322848423588720623630) (lf 1135043461982748852) (lf 15704342552))) (node (node (node (lf 13745036271623) (lf 13825065027) (lf 13745036271623) (lf 13745036271623)) (lf 6863008549520194945170) (lf 8120901705) (lf 3391773)) (node (lf 14161240211) (lf 138001260109995) (lf 1612345298024710182) (lf 3293523)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 132507057873069) (lf 3449251)) (node (lf 129204361715851) (lf 7583965263) (lf 16712007896) (lf 15704342556))) (node (node (node (lf 13624369291) (lf 131955220676686) (lf 13624369291) (lf 13624369291)) (lf 16443220149) (lf 8389369947) (lf 3440943)) (node (lf 12282159251) (lf 16980091067) (lf 62129453998121) (lf 3375457)) (node (lf 56628540203047) (lf 43435877294091) (lf 13577380161132188794928) (lf 3539327)) (node (lf 15906218155) (lf 6107603027) (lf 139105067180221) (lf 1335386))) (node (node (node (lf 43433863536651) (lf 16643981402) (lf 43433863536651) (lf 43433863536651)) (lf 11437260579666835849238) (lf 6376087631) (lf 3359035)) (node (lf 50029725442067) (lf 630857) (lf 59930565173323) (lf 3211625)) (node (lf 8486285992611741450374) (lf 5436448781) (lf 203417436438578) (lf 16107044880)) (node (lf 97318524477583) (lf 14564368595) (lf 2048222) (lf 117659421818926)))) (node (node (node (node (lf 1543626759) (lf 138550679928886) (lf 1543626759) (lf 1543626759)) (lf 1080961229026328744) (lf 999917878962176150) (lf 3383707)) (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (lf 32439015923739) (lf 827491) (lf 3424585)) (node (lf 1826967) (lf 98531217821732469624815622) (lf 68727060930667) (lf 3359091)) (node (lf 58827026554891) (lf 114912858300559) (lf 70926621122617) (lf 286748))) (node (node (node (lf 5033271307) (lf 1876035) (lf 5033271307) (lf 5033271307)) (lf 837769598262853778) (lf 136903762043093) (lf 3195173)) (node (lf 29139004497941) (lf 1126003273486450858) (lf 127558852821158) (lf 3408215)) (node (lf 1417385) (lf 5973352521) (lf 139104396091597) (lf 3219847)) (node (lf 8633859947400709554314) (lf 5436448785) (lf 16846250171) (lf 11677319203))) (node (node (node (lf 15944059559947) (lf 14362124374) (lf 15944059559947) (lf 15944059559947)) (lf 34638441930803) (lf 6241820701) (lf 3211569)) (node (lf 14429642887) (lf 16980091053) (lf 136905372803303) (lf 3490145)) (node (lf 88859811084653856798556166) (lf 58829979607051) (lf 132507057660081) (lf 1335312)) (node (lf 15906349229) (lf 50033618214931) (lf 139104664395965) (lf 15704342563))) (node (node (node (lf 11745222795) (lf 15704342629) (lf 11745222795) (lf 11745222795)) (lf 12282380454) (lf 1827023) (lf 3506491)) (node (lf 50031738707979) (lf 1876169) (lf 1630362445917470762) (lf 3391851)) (node (lf 3288670247) (lf 14027432139) (lf 8121131093) (lf 286744)) (node (lf 96768768688270) (lf 16443449557) (lf 8658034801) (lf 126455514972206))))) (node (node (node (node (node (lf 548871) (lf 102266795671606) (lf 548871) (lf 548871)) (lf 62125695688721) (lf 48934106587159) (lf 3195139)) (node (node (lf 113811198697607) (lf 16644874360) (lf 113811198697607) (lf 113811198697607)) (lf 66524279136309) (lf 1585337443887579224) (lf 3350935)) (node (lf 33537051025429) (lf 1630279) (lf 138004616011947) (lf 3178861)) (node (lf 7046897705) (lf 15906611405) (lf 68727597867061) (lf 548888))) (node (node (node (lf 79187223900077411688054791) (lf 12483076154) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3959873587) (lf 5973401685) (lf 3375377)) (node (lf 5570453523) (lf 11584834533905444192282) (lf 1908965) (lf 3457357)) (node (lf 417827) (lf 118211393151111) (lf 68727060930637) (lf 3539315)) (node (lf 102816082665643) (lf 936862535504150670) (lf 13872528070710125199416) (lf 548892))) (node (node (node (lf 5033385995) (lf 16912449603) (lf 5033385995) (lf 5033385995)) (lf 3825639445) (lf 12765570287955625001034) (lf 3162407)) (node (lf 47830433718291) (lf 33539064504349) (lf 66528037642343) (lf 3211609)) (node (lf 1876149) (lf 14564270279) (lf 9298240007367613317292) (lf 3539325)) (node (lf 7315234859) (lf 132505178595529) (lf 14020102025498824900700) (lf 12483584058))) (node (node (node (lf 13691617421) (lf 136353804124246) (lf 13691617421) (lf 13691617421)) (lf 34638307680295) (lf 16913244372) (lf 3408183)) (node (lf 48932092846103) (lf 1432179320012849198) (lf 136905372803273) (lf 3342691)) (node (lf 127005875314855) (lf 113263389532298) (lf 132506722107568) (lf 13825064976)) (node (lf 11142112670088899674150) (lf 14228807826) (lf 1139548160517701820) (lf 16644333688)))) (node (node (node (node (lf 1204359) (lf 12214550582) (lf 1204359) (lf 1204359)) (lf 11879702701) (lf 12617996333166656798742) (lf 3326211)) (node (node (lf 26939175854089) (lf 131956831289446) (lf 26939175854089) (lf 26939175854089)) (lf 66524279119897) (lf 1859683) (lf 3227973)) (node (lf 10478164998020038606868) (lf 56630687899719) (lf 138004481532075) (lf 3285391)) (node (lf 15637815465) (lf 44535523139599) (lf 139104933028021) (lf 827416))) (node (node (node (lf 11208417415) (lf 131953878499386) (lf 11208417415) (lf 11208417415)) (lf 100617462112403) (lf 66526426882073) (lf 3277079)) (node (lf 12013723795) (lf 103916399583387) (lf 1612345848116297798) (lf 3457359)) (node (lf 1466531) (lf 1035941177416278150) (lf 110016824881924623227781164) (lf 3252619)) (node (lf 129205167038635) (lf 1712209) (lf 136905574121688) (lf 827420))) (node (node (node (lf 11476787339) (lf 15369617486) (lf 11476787339) (lf 11476787339)) (lf 93091568025198314593337364) (lf 1810525) (lf 3309867)) (node (lf 47832446984211) (lf 68723570745373) (lf 66527500754985) (lf 3490139)) (node (lf 56628003282983) (lf 15638143177) (lf 62129454063665) (lf 3441023)) (node (lf 7315234829) (lf 131955422757064) (lf 139105067245805) (lf 14362001443))) (node (node (node (lf 25839664226311) (lf 15435874394) (lf 25839664226311) (lf 25839664226311)) (lf 11437260579666835947558) (lf 778327) (lf 3522871)) (node (lf 10330573028832560971784) (lf 614467) (lf 9150634525732254580904) (lf 3457383)) (node (lf 127005875298439) (lf 6241755211) (lf 6644457523) (lf 1875984)) (node (lf 11142112669538808283150) (lf 6241853525) (lf 778303) (lf 102266258800686)))) (node (node (node (node (lf 1335443) (lf 128655075131446) (lf 1335443) (lf 1335443)) (lf 16174686383) (lf 119311441649815) (lf 3482023)) (node (node (lf 10035389090457605750796) (lf 136355146301546) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1531963) (lf 126459139874978) (lf 3162439)) (node (lf 1269903) (lf 56630687883271) (lf 1126029664986939562) (lf 3457393)) (node (lf 58827831877675) (lf 12322848423588720590862) (lf 1117027413064843444) (lf 16107044888))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 837769598330101922) (lf 5973286937) (lf 3490077)) (node (lf 14161436819) (lf 138001260109979) (lf 128108608643239) (lf 3391829)) (node (lf 1384611) (lf 5973286983) (lf 139104127639757) (lf 3506553)) (node (lf 129205167022219) (lf 5436465169) (lf 136905574121688) (lf 16107044892))) (node (node (node (lf 13624500363) (lf 136353267253326) (lf 13624500363) (lf 13624500363)) (lf 16443154581) (lf 6241869853) (lf 3457327)) (node (lf 14429642899) (lf 139100906021045) (lf 108807456308923179341512744) (lf 3408225)) (node (lf 56628003266567) (lf 58829979623499) (lf 13577380161131920359472) (lf 196624)) (node (lf 12685025453) (lf 50033483997203) (lf 139105067049149) (lf 1876003))) (node (node (node (lf 43433863536647) (lf 16912449626) (lf 43433863536647) (lf 43433863536647)) (lf 11437260579116744491030) (lf 6376054863) (lf 3391803)) (node (lf 32437539397643) (lf 11953940565911115726914) (lf 59930565173291) (lf 3309929)) (node (lf 8486322021408760414342) (lf 7315628109) (lf 203416228479026) (lf 16643981328)) (node (lf 96218744414351) (lf 14832804051) (lf 8658067577) (lf 11677679662)))) (node (node (node (node (lf 2617368583) (lf 12482797626) (lf 2617368583) (lf 2617368583)) (lf 1466419) (lf 972895731106496662) (lf 3424519)) (node (node (lf 1812127763) (lf 138555109113976) (lf 1812127763) (lf 1812127763)) (lf 11584834534455804051498) (lf 860261) (lf 3457353)) (node (lf 1826959) (lf 118211393167559) (lf 62129722712141) (lf 3391859)) (node (lf 58827831861259) (lf 114912858267791) (lf 66528306077753) (lf 1335324))) (node (node (node (lf 1812062219) (lf 15435874371) (lf 1812062219) (lf 1812062219)) (lf 1482805) (lf 136903762043081) (lf 3227941)) (node (lf 46731190542357) (lf 1126003273486450842) (lf 1044962122311188646) (lf 3424599)) (node (lf 1482921) (lf 7047094345) (lf 139104396091565) (lf 3375485)) (node (lf 8633913990596238000266) (lf 7583965257) (lf 138555311341754) (lf 11678277678))) (node (node (node (lf 24740957921293) (lf 15369683030) (lf 24740957921293) (lf 24740957921293)) (lf 31339772796951) (lf 8389369933) (lf 3162419)) (node (lf 14429905047) (lf 1135011022429913260) (lf 132506789404873) (lf 3514795)) (node (lf 100617059377319) (lf 99740291179273090748661770) (lf 132506789224625) (lf 11677319184)) (node (lf 8707709976289488486540) (lf 6107586579) (lf 139104127525053) (lf 15704809578))) (node (node (node (lf 13892706443) (lf 15705350250) (lf 13892706443) (lf 13892706443)) (lf 12282380438) (lf 6241853521) (lf 3522875)) (node (lf 10404224881745549475850) (lf 1745101) (lf 1630362445917274154) (lf 3441003)) (node (lf 3825541159) (lf 14832738507) (lf 8121131061) (lf 1335320)) (node (lf 96768768655502) (lf 14564368533) (lf 1056889) (lf 128654538260526))))) (node (node (node (node (node (lf 548875) (lf 12214362166) (lf 548875) (lf 548875)) (lf 62125695672337) (lf 47834326425623) (lf 3227907)) (node (node (lf 13892968591) (lf 16912449637) (lf 13892968591) (lf 13892968591)) (lf 31339772715033) (lf 1585337443887579216) (lf 3547567)) (node (lf 51131384569883) (lf 47834058006599) (lf 130307900137643) (lf 3244397)) (node (lf 7046766601) (lf 8707854109071898132620) (lf 68727329169461) (lf 13825064984))) (node (node (node (lf 10134610055) (lf 15369453626) (lf 10134610055) (lf 10134610055)) (lf 3691405331) (lf 5973401673) (lf 3457297)) (node (lf 10134659219) (lf 103916399648939) (lf 1941733) (lf 3359055)) (node (lf 811043) (lf 127007486173319) (lf 68727060930605) (lf 3277173)) (node (lf 96218878664843) (lf 999913480378728590) (lf 13872528070710125068344) (lf 13825064988))) (node (node (node (lf 80396297311661228071944203) (lf 117661569302606) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 7852204085) (lf 12765570287955625000986) (lf 3211559)) (node (lf 30238247673863) (lf 33539064438813) (lf 62129454243913) (lf 3359067)) (node (lf 1026919682631073954) (lf 15638012103) (lf 1974385) (lf 3359103)) (node (lf 4094042157) (lf 114912791199944) (lf 14020102025498824900668) (lf 1335363))) (node (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (lf 34638307680279) (lf 16913244364) (lf 3424567)) (node (lf 10330573011789929414664) (lf 1548465) (lf 136905372803241) (lf 3359079)) (node (lf 100617059360903) (lf 128656552321162) (lf 1085497268139327664) (lf 14362001424)) (node (lf 11142049619144025096206) (lf 14363025554) (lf 1139544861982818492) (lf 16912449571)))) (node (node (node (node (lf 1335431) (lf 12214640694) (lf 1335431) (lf 1335431)) (lf 132503030849709) (lf 12617996332616565440534) (lf 3350935)) (node (node (lf 44533509398543) (lf 136354877866086) (lf 44533509398543) (lf 44533509398543)) (lf 66524279021593) (lf 7181492323) (lf 3260741)) (node (lf 10478164998020038606860) (lf 56630687948871) (lf 1126029664987136202) (lf 3375473)) (node (lf 1400875) (lf 44535523106831) (lf 136905641074869) (lf 1875992))) (node (node (node (lf 13355901063) (lf 136351925076026) (lf 13355901063) (lf 13355901063)) (lf 102816485367955) (lf 8120901717) (lf 3522841)) (node (lf 14161207443) (lf 138001394393259) (lf 1612345848116297766) (lf 3490127)) (node (lf 1859747) (lf 1035945575462789254) (lf 139104396091627) (lf 3375481)) (node (lf 102816082649227) (lf 5436465229) (lf 16712106216) (lf 1875996))) (node (node (node (lf 13624270987) (lf 126457662455886) (lf 13624270987) (lf 13624270987)) (lf 12685058227) (lf 6241869909) (lf 3326251)) (node (lf 47832446984199) (lf 12685107381) (lf 66528037642313) (lf 3539291)) (node (lf 56628540153895) (lf 1663051) (lf 13577380161132188991568) (lf 3473791)) (node (lf 11879686315) (lf 1728595) (lf 139105067245757) (lf 14362632278))) (node (node (node (lf 43431850270727) (lf 15704342618) (lf 43431850270727) (lf 43431850270727)) (lf 11437260579666835947542) (lf 778319) (lf 3211577)) (node (lf 1269787) (lf 680003) (lf 9150666052578913616040) (lf 3506535)) (node (lf 6715398561535624495238) (lf 7315497035) (lf 203417436569682) (lf 15435874320)) (node (lf 97318524510375) (lf 7852433429) (lf 210015311609918) (lf 11677491246)))) (node (node (node (node (lf 89070240874630) (lf 131953610063926) (lf 89070240874630) (lf 89070240874630)) (lf 16174686381) (lf 118211661586583) (lf 3514795)) (node (node (lf 10035389090457605750792) (lf 138554169589866) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 34638710399027) (lf 128658163130530) (lf 3211591)) (node (lf 1826971) (lf 98530627489893313900199942) (lf 1126029114627145898) (lf 3482023)) (node (lf 32438747488267) (lf 12322848423038629232654) (lf 1135041811574325428) (lf 16643981336))) (node (node (node (lf 40133852274697) (lf 737347) (lf 40133852274697) (lf 40133852274697)) (lf 819754100241744018) (lf 8120901657) (lf 3522845)) (node (lf 7748434236364146507923) (lf 138001260044443) (lf 128108608413863) (lf 3424597)) (node (lf 1417379) (lf 7047028807) (lf 139104127639725) (lf 3539321)) (node (lf 6862972516324592599178) (lf 62127843434513) (lf 16980599019) (lf 16643981340))) (node (node (node (lf 7453250302387237781643) (lf 138552290541646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1098981675319574676) (lf 68725718605853) (lf 3506479)) (node (lf 118209782145171) (lf 139100906021037) (lf 108807751456828358694338600) (lf 3440993)) (node (lf 56628540137479) (lf 58829979639883) (lf 132507057856721) (lf 229392)) (node (lf 11879686285) (lf 5704933395) (lf 139104664527069) (lf 15435874339))) (node (node (node (lf 9961448974183116652550) (lf 15435874405) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 100617327796375) (lf 14967038159) (lf 3440955)) (node (lf 50029725442059) (lf 1679561) (lf 59930564976683) (lf 3342697)) (node (lf 8486322024707295297670) (lf 7315496973) (lf 2007157) (lf 16912449552)) (node (lf 792729753094504590) (lf 16443416787) (lf 8658067569) (lf 11677769774)))) (node (node (node (node (lf 4764852231) (lf 113262180548666) (lf 4764852231) (lf 4764852231)) (lf 3691421747) (lf 999917878962077846) (lf 3358987)) (node (lf 5570224147) (lf 11584834534455804051482) (lf 893029) (lf 3539273)) (node (lf 122056126677134) (lf 127007486189767) (lf 62129722712109) (lf 3424627)) (node (lf 90067113590792198824411146) (lf 122609573945487) (lf 70926621024313) (lf 11677319196))) (node (node (node (lf 2885804043) (lf 15704342595) (lf 2885804043) (lf 2885804043)) (lf 3825639475) (lf 119311374647496) (lf 3260709)) (node (lf 14228299922) (lf 1126003273486385306) (lf 127558852591782) (lf 3473751)) (node (lf 1876137) (lf 7047028745) (lf 9298240007368016167084) (lf 3391869)) (node (lf 1417261) (lf 5436416017) (lf 2072701) (lf 12214255651))) (node (node (node (lf 42333143965709) (lf 126458199326806) (lf 42333143965709) (lf 42333143965709)) (lf 34638441930791) (lf 6241755165) (lf 3309875)) (node (lf 963870385950048390) (lf 4228341815) (lf 132506789404841) (lf 3539297)) (node (lf 96218610196615) (lf 129206509478091) (lf 132506990739664) (lf 12214255632)) (node (lf 1433647) (lf 102157552558725185994768402) (lf 1139548161054703836) (lf 16107044899))) (node (node (node (lf 113811198697611) (lf 16107044965) (lf 113811198697611) (lf 113811198697611)) (lf 12282282134) (lf 8657805393) (lf 3162431)) (node (lf 12550627475) (lf 1876173) (lf 1630361895557480490) (lf 3457387)) (node (lf 7046766631) (lf 15906480331) (lf 8389566549) (lf 11677319192)) (node (lf 96218677297294) (lf 16443482325) (lf 1056881) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe42295c49f0a55 0x22861d9889f88de 0x228e17582f10959 0x22960908127095d) (w 0xe9a453c3490605 0xd0c1d348a9875a 0xc1420c48ab8756 0x22be3a486e6915b)) (q (w 0x1bac458c7330ca5 0x1e4245ac1e51167 0x10dc3ca48b7886e 0x22dc44748b99132) (w 0x22ee3998730916f 0x1b5a45ec3490881 0x1cc639888bf8e66 0x230e2d388c18912))) (q (q (w 0x17ba462c4c50b45 0x1b4a463c61b0e8e 0x1d243a348c98e92 0x23362f786d31197) (w 0x1d2433948cf8912 0x1dba468c6d30ce7 0x1bb2469c88d0782 0x235e25988d58c2a)) (q (w 0x17bc465c8cb0e5d 0x236e0c584ee91b3 0x229a46ec0270751 0x23861d488df86f6) (w 0x1d1c471c7490e1d 0x18a636e862891cb 0x792473c1b103fd 0x11543da48e982a6)))) (q (q (q (w 0x1d442f748eb90e2 0x23be1e0848891db 0x2162478c08703f9 0xeaa479c46b08da) (w 0x59440b48e191c2 0x6640f448f5911a 0x23e621b878891ef 0x23f624488fb8852)) (q (w 0x23fe42c832310d9 0x47a32ec7390cb9 0x12dc276490181ba 0xd841d14903868e) (w 0x241e2f883c3120b 0x24262b283830ac1 0x242e1a18349083d 0x2412373c8e30dcd))) (q (q (w 0xf0c18149058be2 0x1452486c343065a 0x157a487c1fb009e 0x136c2b049118a5e) (w 0x24561f988de9227 0x1b5248bc52f0a1d 0x5a48cc73f0e82 0x21c404491b8f9e)) (q (w 0x1ec00b491d8fd6 0x1cf248fc7eb0f82 0x1b7436d49218c36 0x1ab638b86ac9247) (w 0x199a357c6dd0d5d 0x1d2436349258c26 0x19ea493c6d30d8f 0x1d0433a49298c2e))))) (q (q (q (q (w 0x24a649486cc9257 0x5a3e9c7d3002d 0x1f1400b492d8fd2 0xbd430786928f8b) (w 0xc8c1d1492f8c86 0x1d363a685ee9263 0x24ce3fa80871091 0x24d63e9807d1091)) (q (w 0x21aa49bc6150ca9 0x11ac43a493988d6 0x24f63a486629277 0x177a30bc6170cd5) (w 0x1af249fc4a70952 0x1d2435c49418e66 0x5a4a1c72f0d73 0x1c5c3a747c18f82))) (q (q (w 0x7ac32ac5ef0caa 0x196630c8658928b 0x7ea355c9410d55 0x89413a4947834e) (w 0x252e35c86d29293 0x51a4a6c7410e7d 0x1f3c3f982cf0422 0x253e0ea882110ba)) (q (w 0x200c4a8c20d028d 0x7ea4a9c8890fd2 0x8444014955810e 0x1f3c0a3495392a6) (w 0x1a2417a47cf90ba 0x129c25485e092af 0x22243f4814692b3 0x4cc30786428fd3)))) (q (q (q (w 0x184438e85728c1f 0x256e02581fe8c87 0x25424aec5b90be5 0x73c15d49518422) (w 0xaf24afc2d105d2 0x14415d496185a6 0x11ac3e94963857a 0xb4c2dc82be92cb)) (q (w 0x1f403d87f092cf 0x4a4096828092d3 0x40407f87d292d7 0x25be0d881f892db) (w 0x4044b8c07b023d 0x21c23d811e92e7 0x25de10a82e892eb 0xa7c4bcc92b0cc9))) (q (q (w 0x2464245497b84ea 0x25fe112829e92fb 0x1a9a4c0c46d090d 0x261636989838e92) (w 0x1d043644987872a 0x111c4c4c6bb0d93 0x200c10a889a9317 0x263e2fe8818931b)) (q (w 0x199a4c8c8d50d7d 0x174c2f948b19162 0x26560b484be9327 0x21b24cbc16903fd) (w 0x6bc0ff499987b2 0x267626284b09337 0x17c40d7895b057d 0x1ef63de801692b7)))))) (q (q (q (q (q (w 0x5a4b5c96b002d 0x17f444747cb8f96 0x26860d781fa933f 0x4a40b949a380fe) (w 0x15841a584ec82e7 0x94411c49a58ac6 0x57410881fc934f 0x1d4636e87509353)) (q (w 0x26ae2ff85fd1131 0x26b6167822b0575 0x26be25284a90b5d 0x15924d8c23104f9) (w 0xf324d9c349069a 0xea41d5834906f6 0x1c5630a8714936b 0x26de17c82fd0799))) (q (q (w 0xea237cc7490df1 0x1ccc38f49b9864e 0x15c44dec6771377 0x27061bd8366937f) (w 0x1c6a4e1c3a90756 0x14642b049c58e92 0x27262bc85c8938f 0x40a308c6110e7e)) (q (w 0x54c43649cb801a 0x271438749cd901a 0x1c743a08664939f 0x2486490871a93a3) (w 0x24d24e9c7310915 0x1cbc2d449d588d6 0x11bc235884893af 0x150e253854293b3)))) (q (q (q (w 0x7b2468c8d10915 0x1ce430049db9162 0x4cc004863913bb 0x66e0c9819b13bf) (w 0x169a4f0c46b1045 0xe6c2b249e3886e 0x279e235886e93cb 0x15c24f4c7410e39)) (q (w 0x87438dc61b0e36 0x27b60cc81ec93d7 0x17b42b889d104e9 0x1c743a086e893a3) (w 0x27c62ba84b313df 0x24ea4f9c2c30b8d 0x180400449f58af2 0xd0c19746018c06))) (q (q (w 0x27de49586e88c07 0xea24fcc94d0e21 0x15e42b949fb805e 0xa744bc827493fb) (w 0x180c1d349ff844a 0x123c27f46038756 0x280633c86150dfe 0x1942501c1cf0379)) (q (w 0x19d633a8a058e82 0x280e0ff8a0303f9 0x7fa503c22504dd 0x280e50181290256) (w 0xba20b8c12902e1 0x4f410c8a0985ba 0x6644004a0b8276 0xf141814a0d905e))))) (q (q (q (q (w 0x17b411282a4941f 0x284e0a981ec9423 0x172230cc6190cf9 0x17a433ec4610592) (w 0x278e14589e2942b 0x12ca4e9c43713a6 0x128c24a4a1782a6 0x19cc39e4495825e)) (q (w 0x286e23085c49433 0x145a50ec6150cd1 0xf1a50fc05100a6 0x28862b085630696) (w 0x288e026804f0a2d 0x122c512c7310b51 0xf041028554944f 0x28ae26285a89453))) (q (q (w 0x1a9a516c52f0a21 0x6c40fd46a791c6 0x15dc16185e291c7 0x28c61e08554945f) (w 0x177a519c97904d9 0xa2c3c54a358a5e 0x28e61128574946f 0x284a51dc9cf0ae9)) (q (w 0xfec2ca4a138bda 0x1c76502871c947b 0x177a37fc7170dfd 0x7ea51fc5e504a6) (w 0x7ea520c1d103aa 0x28743764a438312 0x12cc4fb8a10943b 0x291624781530332)))) (q (q (q (w 0x1994523c7410df5 0x292e14587889493 0x1792526c55b0a81 0x1ccc37e4a4f8a32) (w 0x186414e471f8e3e 0x294e26e855e94a3 0x1bea52ac1490979 0x11ac43646fb940a)) (q (w 0xe2404189d4940b 0x3fc4f049d593b2 0x29661ff85e494af 0x289a358c7390d61) (w 0x1a82513c3c1098a 0x15e442b46a18e72 0x20c04387bc94b7 0x297e16985e294bb))) (q (q (w 0x172a515c5e91455 0xb408f4a618a36 0x47a532c08314c7 0xd141964a6788d2) (w 0x29ae210841b14d3 0x154a536c00d07c9 0x1ccc3754a6f8a36 0x29c645984b28dd7)) (q (w 0x1082539c3230755 0xc0a53ac02d0062 0x242c20d8a7787f2 0x21c1d34a798702) (w 0x29f638e857494f7 0x154248ac915083d 0x29fe0f284af09ea 0x157c2b1818d09d9))))))) (q (q (q (q (q (q (w 0x2a0e19284209503 0xc0a458c8b103c9 0x11a42f94a85868a 0x15e421685a6950f) (w 0x2a2e1cc84189513 0x2a3626185770b59 0x29fa547c4c30b65 0x185438786530dda)) (q (w 0x199c334861b0c26 0xa2c26282730cc6 0x184e0a985ed0bd2 0x17a42aa86e70961) (w 0x186e0d981fe8c2b 0xeaa331c6ff09f9 0x1df400b4667810e 0x244ee86888dcf))) (q (q (w 0xdc019868985ea 0x3a407580bd0172 0x4d609a80168ddb 0x107c3bec3f307c9) (w 0xac53fc42113bb 0x2a4e26185ae9523 0x4ca54ac2d1057d 0xfec2ef492f925e)) (q (w 0x21bc3098872952f 0x1fd43c5886d10e2 0x216407c87a88c27 0x22c645882749533) (w 0xcaa249c4a30925 0xbf42334a9b868a 0x1b7438c446588ca 0x2a76116827c88cf)))) (q (q (q (w 0x232c2d3495192a2 0x2a7e2bc88cb8bde 0x1d2a550c8cd0909 0x17bc2228aa38d92) (w 0x11ac2fc8453154b 0xd414780ea954f 0xd441ac86889553 0x2ab610c85609557)) (q (w 0xecc1c989850901 0x2ac628d84f8955f 0x1222559c4db0ac9 0x1a2255ac40d1296) (w 0x15921edc3db07a2 0xe0c2894ab78986 0x2ae61a488df0606 0x2aee12882530575))) (q (q (w 0x230621b88c10b51 0xc8c2104abd898a 0x114c2244abf88ee 0x290e52181fe9583) (w 0x2b0e029804b074d 0x2b1622389270909 0xd7430686850d45 0x119c36d4ac78012)) (q (w 0x12244c2839088cf 0x9bc30b86c08db7 0x1af445f84848c2f 0x22fe1d9854e8d7b) (w 0x2b260b284df0975 0x5ca565c4370909 0x1d443604acd8312 0x1d2c2f747518bde))))) (q (q (q (q (w 0x2b462308aa0959f 0x2a82569c4550f3d 0x1d043a54ad588a6 0x171439fc5ef0e7e) (w 0x1a4e34982f48e97 0x2ad256bc73d0b8d 0x23242404ad98196 0x1b7436047478e8e)) (q (w 0x232630c87528d83 0x172a56dc5ef054a 0x2866164829f1432 0x1d4c336c6870cd9) (w 0x106a56ec5ef04de 0xe8a56fc419005e 0xa7a570c3a70056 0x8641744ae38592))) (q (q (w 0x2b9e336827495cb 0x2b7e56f832d0831 0x2ba61d18ae1065d 0x2bae23b832f0749) (w 0x5ca46cc8d91189 0x2bb613d827d005a 0x111c577c927090d 0x239647285ee95e3)) (q (w 0x102a579c4c50959 0x16ca57ac6d71282 0x59425d4af789c6 0x1a3417a4af989c6) (w 0x153c4fc85c48d1b 0x12ec018832a95f7 0xc9c2604afd8972 0x12e446d84c0864f)))) (q (q (q (w 0x2bfe26d85ac91b7 0x2ba2580c0dd0841 0x62c2754b0386be 0x10344a58480960b) (w 0x2de12a80b6960f 0x168a12ac69105e9 0x5fc26c46918e62 0x17ba0bfc4ad0966)) (q (w 0x261424347478e8e 0x261c2444b098726 0x1b3636e86cc930f 0xd92464c8c90bdd) (w 0x2c2e288850f00aa 0xba2464c8c9053d 0x2a8c2234b0d8586 0xc3c1c84aa38bde))) (q (q (w 0xa9c0e881b6961f 0x2c4e19184189623 0x12ba58ac4db0abd 0x4bc2494b178292) (w 0x8e609682388927 0x5da0b7c12902dd 0x12a42ca41778252 0x165e25485968b2b)) (q (w 0x8da24bc12f092d 0x4ac0db4237825a 0x6e609581b8836f 0x6ea0dec12b0379) (w 0x4a40ba41bb8256 0x8ee096823a82eb 0x164a481c4a51205 0x4b411a45938952)))))) (q (q (q (q (q (w 0x8ce0968232846b 0x13aa2a0c4a70a81 0x129427744eb894a 0x1516253854489df) (w 0x13b229fc4a70a7d 0x4b44d344ed894a 0x29ee23d8a7a934f 0x2972498c4771261)) (q (w 0x12a451e4a5d80fa 0x199e23d8666947b 0x68a588c12d1621 0x48c0d041a38246) (w 0x23162fd88c48343 0xc6a26ac49d09a9 0xbb41ae431b85d6 0x135e24e84d686bb))) (q (q (w 0x162226cc49d09b1 0x49411445898942 0x5660908158824b 0x14a2114c49f0a59) (w 0xbbc1ef4529893e 0x67e091819e87bf 0xc620adc12102b5 0xbac18b431985d6)) (q (w 0x12460938490862f 0x2992296c4771505 0x17f44f14a6588f6 0x29362538a4c93c7) (w 0x2b0230dc07b0c35 0x17fc4774a8388d6 0x2b0623c811e91df 0x254258cca4b10c9)))) (q (q (q (w 0x17fc5574951802a 0x2b1e1768ac6955f 0x25ea47ec8f311f9 0x17f44e9497b85be) (w 0x66e091819a93a7 0x2aaa55ac46d1569 0x11bc36d4aab85da 0x2b562358ad48db7)) (q (w 0x2c1a1edc2ef07b5 0x11ac5624b0788da 0x2af62fe8abc958b 0x289a56cc42b15b1) (w 0x182c0044a278bfe 0x183630680088c17 0x22302c6050011 0x182400446078c0e))) (q (q (w 0x9630e80248013 0x4ca023c61f008d 0x18ec09946098c72 0x187e31e81328c3b) (w 0x4ca31cc63f0265 0x198412641338c82 0x18ee34082e4849b 0xb9231ec68305c9)) (q (w 0x1a2c17a42e58cfe 0xbd634782f48c7f 0xd02320c69d0681 0x1a7c1a046618d36) (w 0xde635283788683 0xfc233fc6b507e1 0x1d4c2f743f18d6e 0x17be3a785ee8d03))))) (q (q (q (q (w 0x19fa319c7410c65 0x1ccc012467f8e82 0x19863998660804b 0x189a1f8c73307e1) (w 0x1c5c32046278e2e 0xde638b83788c83 0x18d2023c749008d 0x1a1c31546358dba)) (q (w 0x18be343862e8c57 0x1b8231bc6870c6d 0x1ce434a46838e72 0x191639c86448d0f) (w 0xb92324c7390c91 0x1cec30242e58e72 0x187639d861c8c0b 0x181a31fc73b0c7d))) (q (q (w 0x1cb430f46078e5a 0x1a2e396868c8c3f 0x18e2004c70d0011 0x1c3417a46398e1a) (w 0x1a3636886b285eb 0x952305c6d10c15 0x1a1431142558da2 0x193e342864e8c47)) (q (w 0x5a306c6850c19 0x4e400b41298252 0x4be09780168273 0x5a095c12b002d) (w 0x4dc00b412d825a 0x1a163e38016826f 0x5a347c7d9002d 0x1e7400b46958fc2)))) (q (q (q (w 0x1a763f280168d37 0x5a34fc7dd002d 0x3c0a340178eb6 0x4e0098146801f) (w 0x124200ac015028d 0x125a0a3c49b05e2 0x62c48144918946 0x1a961c18a4c892f)) (q (w 0x23f2359c46f155d 0x17e456a46b58bfa 0x1b4618283a28d6f 0x2c3a36ec0310251) (w 0x1b2435446e186ae 0x4ec27685648e1b 0x2b8a38bc54303b2 0x3743f5472d81f2))) (q (q (w 0x3c096473385be 0xe142b147398026 0x132c266892e8e77 0x133602881ba8997) (w 0x6ea3a0c0af04f9 0x1d2616082bd03a2 0x197a3a7c8e50aa5 0x250c205465f8c16)) (q (w 0x13c1b347538b4e 0x150a3adc3a90746 0x1e762af856503b2 0x1ffc55886ff0bdd) (w 0x1b2456747c78ffa 0x1f761e78abe8fb3 0x6ea3f0c60d0dc9 0x3c3de47e5809a)))))))) (q (q (q (q (q (q (q (w 0x179247ec013002a 0x146c3a7490385a6 0x250e0c4827a8e9f 0xe52526c0d50255) (w 0x2aaa557c06f0626 0xc141c84ad587ba 0x2c3e4a686e895c7 0x1d4a58dc73f0b91)) (q (w 0x3fc11b47538196 0x171258ec2bf0576 0x2534222856f09e6 0x1cce39987ec89e7) (w 0x1724396856b088d 0x1cf449586c9163f 0x3e416488c7159e 0x2c8e2b585c89643))) (q (q (w 0x2c9606c80d30f79 0x4a2593c0cb0815 0xa2c3a94b298052 0x2cae2bb856e8ea7) (w 0x1c2237ac2550de9 0x72c596c52904aa 0x1f863f08146965f 0x24ba598c5791005)) (q (w 0x153a599c5270a4a 0x146c2a748e591ca 0x2cde1ec87f2966b 0x106a59cc4db15f9) (w 0x14cc2b04b3b879e 0x2cfe2bb85b0967b 0x2c7e22b80f9163d 0x17923a0c0b50e81)))) (q (q (q (w 0x94c2ca4b4184a6 0x1cdc31786ec9687 0x2a961ab8aa48e6f 0x2d0e2ef8b430bc9) (w 0x23f25a2c37d0a1d 0xe2c24048fd8ff2 0x1b244918409088a 0x1d3456788ed1282)) (q (w 0x2d1e00f831a8717 0x2d261d983931142 0x1d1a5a5c4790be5 0x61426a47478766) (w 0xe2e1ec838a89ab 0xf400f860d0d31 0x22841c98b4907ba 0x2d261d984450892))) (q (q (w 0x1c2a5a6c48d0ae9 0xfe454b4b4f8c1e 0x15540c085a4952f 0x146c2e24b5189a2) (w 0xc141e7841896a7 0x106405783e496ab 0x1c1c2944b57883e 0x200421b877e96b3)) (q (w 0x17ca5aecaa116b7 0x51c2b84b5f8b76 0x2d8e5698b5c96c3 0x15825b2c3210971) (w 0xe425b3c5630696 0x18325a3c393168e 0xe541c880410036 0x168c26a85a696d3))))) (q (q (q (q (w 0x154c0e385c689ab 0x15bc05283de96d7 0x2d8c3fa4b6d8ae2 0xdd41b684f896c7) (w 0xdd617984d486db 0x121226ac60f0ded 0x2dc62e48b6f9232 0x12ea5a9c57916a5)) (q (w 0x6ea5b9c4c1068e 0x12125bac2c105ae 0x93c11b4af595ea 0x2de616082bf16ef) (w 0x2dee1a4834d1221 0x10225bec0b104f9 0x73c2664b7f861e 0x6b415f4b81857a))) (q (q (w 0xd0c5ab4b8385a2 0xc845ab434385f2 0x13743ce432185f2 0x15dc2d74b8585ee) (w 0x2e2606d841e970f 0x135a5c5c8cd090d 0x24642e54b8d8dea 0x118416484871233)) (q (w 0x12e4018816e971f 0x5b413f4b918976 0xf1c2af4b9381b2 0x2e5e298850e972b) (w 0x2e6621e843b0605 0x2d925cdc4e10971 0xd1457e44e189c2 0xe044534b658972)))) (q (q (q (w 0x13942d948a787f2 0x2e7e2cb85b0973b 0x16ba5d0c1831719 0xb542f14ba38b1a) (w 0xd2c2d94ba58b1a 0x1824324819e974f 0x1d344dd856e9753 0x2eb61d984869757)) (q (w 0xc144504baf8ffe 0x2ec61e784430832 0xc441d98b69081d 0x28457f8aab0ffe) (w 0x51c2b785750aee 0x1a4c1ec87bb0956 0x1fdc1a882550dc6 0x130c25840a18fde))) (q (q (w 0x15dc01085ad04ab 0x146404e85c51556 0x1254187850f081e 0xd3c22380a10ff6) (w 0x1b0436686eb1376 0x1d34553873d0d5e 0x109c21288c711da 0x1eec3fb83d90716)) (q (w 0x200c22984f116c6 0x2a342a74aff8fea 0x253436c87150b8a 0x94c2cb4a8d8daa) (w 0x2bfc23c87f296d3 0x2bdc47e4aff8be6 0x2c86590879e9767 0x1fb43fa880308a6)))))) (q (q (q (q (q (w 0x28257fcaff0b76 0x111c2228427084a 0x1b344dd8ad30716 0x23b43a686af0d82) (w 0x13c43fa8b6307b2 0xe2e2db85f28143 0x2843f9847915fe 0x2ed627385b28143)) (q (w 0x23f25dbcad30fe9 0x28d40e78bb98b1a 0x14441bd837d0ac6 0x14bc5da850f1616) (w 0x1b4c5db8baf0b6e 0x2bfc0508495118e 0x47a050cb630712 0x4f42cb4aff80ce))) (q (q (w 0x32c3f54baf89d6 0x15a457d4bbb8efe 0x1ffc3e383b30a36 0x1fd42298aa506ae) (w 0x148434447c78ffa 0x13e418983090086 0x1fec24784ad09fe 0x291c54187c709b6)) (q (w 0xf4c1ee86cd0dd6 0x2a94476874d159e 0x2d8c3dd87ef0fee 0x1fd422987fd06ae) (w 0x16cc5b147c78986 0x1f1e05088030f8e 0x1d1c1ec83351691 0x1ffc4508ad3154a)))) (q (q (q (w 0x1eec3f784ab09b6 0x1b34357835716c6 0x1fd405087fd11da 0xf3c23c84189693) (w 0xc3c3f98ad3154a 0x1fec24784ad060a 0x1ff43a686eb1692 0x2d2626187f50142)) (q (w 0x112422284791761 0x2ece29e8bb29763 0x154c2a783371741 0x2ecc3ff83b31142) (w 0x16643f787f70a32 0xeb45714ba18956 0x2ec43ff855f0972 0x138418183691742))) (q (q (w 0x1b341ec83d30fe6 0x23b4552870f0d5e 0xd5c24887f9118e 0x2edc3fa80a10ffa) (w 0x2d242d6858d0b16 0xb02571c7c716c6 0x87414d87ed0b72 0x63c2d685770ae2)) (q (w 0x291c22484ff01de 0x1d3456786cd1376 0x2b8c3fd848f11da 0x2d8c3e38b49176e) (w 0x1fd405087fd06ae 0xa6e2b485c48143 0x1ada3e3c3d315a9 0x2d41f24ad58846))))) (q (q (q (q (w 0x1214493844895c7 0x2d8e1ec8b7e9693 0x231c3698ad30909 0x28605087f50846) (w 0x2d8a569c4231541 0xd245c247518ea2 0x2e160ed85e296ff 0x178259ac3b31669)) (q (w 0xb441744ba18a7a 0x1b461a786d09763 0x111258fc2c9163d 0x1ae436384090da2) (w 0x2ece29883028da3 0x2ba25dec3230971 0xc625dfc3a3068a 0x1834563869905e6))) (q (q (w 0x111c0118045013a 0xbce2058409088a 0x12b25e0c1d3036d 0xc143fd8bc3891e) (w 0x2f1e1d18931178b 0x10625e1c3051785 0x2f161e78b13178a 0x2f265e3834f154e)) (q (w 0x2c862dd8b210fd9 0x1fc45e487fd0be6 0x1d3437584c30142 0x2f2e2c785b09793) (w 0x237619288dd083d 0x1ff25e4cbc91005 0x1ffc2f9851b1642 0x1cf42e285190abe)))) (q (q (q (w 0x2f242d68577118e 0x162c2d84b219006 0xd3c5e284449793 0xe2c3fe8a8f178e) (w 0x1b3459080a10fe2 0x2c863a686eb11da 0x2b4c59083ad1715 0x255c350835c95a7)) (q (w 0x139c26d81728d43 0x15d412085889643 0x162c1814bc58ade 0x2a84215877e979b) (w 0x2f4629b85e0979f 0x2b4e5698bcf0fe5 0x121a593c42b164d 0x2b4c3fa4bcf8782))) (q (q (w 0x2f4e05682bc95a7 0xc625eac4670aa5 0xc6620584090046 0x2d5a179c3d905e5) (w 0xe9a5ebc2f9063a 0xd7c5cb4bd9809a 0x1cc63988484972f 0x2d7234bc63f0d2d)) (q (w 0xb6447e4ad395a6 0xbe42314b5d85b6 0x2f762b5826e97b7 0x178a368c3d90da1) (w 0xc142564bdf96ba 0x2f8e014816e97c3 0x112253bc37d14ed 0xe9a5f2c8ed0d9a))))))) (q (q (q (q (q (q (w 0xdfc2af4be786c6 0xf0c26d893117d3 0x2fb61af83a297d7 0x1e725f7c3c3141d) (w 0x2fc618183c509ca 0xc0a581c2f71605 0x2a5e2978b7b152e 0x1c5a5bdc31d0eb5)) (q (w 0x93c119471786fe 0x2fa65f4879c8467 0x2ab238bc7171501 0x1b1c1794bf389be) (w 0xbce24286d30d72 0x2843f8847b15a5 0x2b4e23384888143 0xcf42564bf58a9e))) (q (q (w 0x2fe622987f497ef 0x2afa5fdc189097d 0x2825fec0b30156 0xd3446d40a1976e) (w 0x1a442444bff8972 0x30061de84cf0d23 0xea2601c6c10e45 0xcc0734c0588f6)) (q (w 0xbf429d8b42980f 0x2e6e18f8b9a9687 0xe8a604c18902dd 0xbf42a04c0b86fe) (w 0x303e2338554981b 0x304e1e08c1191de 0x102260ac3d90815 0x26242074c1787b2)))) (q (q (q (w 0xa8260cc3d9088a 0x10b44004c1b9252 0x307e1a2875a983b 0x307a610c21d04f5) (w 0x179a54bc2f7152e 0x158c2af82e70b56 0x308e2ac82e8983f 0x17362e685d30b5e)) (q (w 0x1b4c07c86c70891 0x307c22684830f3e 0x17342dc87ed0846 0x17f440085f91006) (w 0x16c2612c5ff0ffe 0xed46128c278b1a 0x63410b88fd0eba 0xd5c2e685630abe))) (q (q (w 0x17f440085b70ffa 0x17e440185ff0ffe 0x16ac5ae85e0984b 0x2446488852f09ce) (w 0x2f7e27385ab17bd 0x23f45ae858d0bc5 0x157c2b2853d0432 0xe142f04bdf97be)) (q (w 0x139c2d5830316ba 0x30a61fc87f9069a 0x30a42af85d70b5d 0x1ffc2fe880117be) (w 0x30942fc88030bfe 0x178c29d8bcc9857 0x13942738b5d0bca 0x16342da4bcd8ff2))))) (q (q (q (q (w 0x159429e821911fa 0x85c5dc4c2d8abe 0x308c5ae85630bc2 0x2ee661684e716ba) (w 0x17f44008c251856 0x17e440185ff0ffe 0x139c5ae82e8984b 0x16342f34c2b8aba)) (q (w 0x2ab410b8b5d11fa 0x1fe44538c2b0ac2 0x30ac2d94c2f8b9a 0x2ab45ae4c2b985e) (w 0xfec2d74c318bca 0x2f34618853b0606 0x20043fc8349114e 0x200c2ff87ff0bfa))) (q (q (w 0xc0a453cc250bf2 0x2d741c085e107fe 0xd2c2ab84e7179a 0x16342f04c318ff2) (w 0x2ab410b8b5d11fa 0x17641744c338ac2 0x30cc2ad85b5186b 0x309461588a71862)) (q (w 0x1ffc2fe88010fe2 0x229e2fc88030bfe 0x85c10c8ba311f9 0x309461a85ae984b) (w 0x229e45387f4984b 0x282615c6af0e01 0x186415048a7914e 0x2f7c2e68c1e986b)))) (q (q (q (w 0x24462db891097bf 0x30a418183850abd 0x2f7c1fc87f9152e 0xbd43938588952f) (w 0x8941e983bf0ae2 0x27a43f584470906 0x3e413f86cd1246 0x5cc20a86ef0dd2)) (q (w 0xe8c5df8bc70f3e 0x123c1b4837d15c2 0x1d743fd8303047a 0x130c26d84e511fa) (w 0x158c2af818d042e 0x2a5c2dc85cd0fda 0x11341fc89110ffa 0x1fbc3fb87f917be))) (q (q (w 0x200c2fe88010fea 0x108c2ff87ff0bf2 0x30c42c585ae9223 0xf0c1e28c2f0606) (w 0x17f440087f91222 0x17fc3ff85f91006 0x85c61388fc9223 0x30b42e684e70ac6)) (q (w 0x2f2418145cd9772 0x24442e683c3078a 0x17e440087ff1006 0x2843fc85fd0bfe) (w 0x136c25c48a7914e 0x1ca630587289223 0x2f3254bcc251865 0x1ffc4018a971852)))))) (q (q (q (q (q (w 0x17f42ff85f91002 0x2ee645385f10142 0x2825e3c1d90bc1 0x17e40504bcd8bfe) (w 0x30c454b4bdf9006 0x2f343ff8bdf0b9a 0x173645385f11772 0x2842e685fd1001)) (q (w 0xd640d182a28143 0x111c22486490ad6 0x160410480f90c12 0x114c2e4875d0f3e) (w 0x7242dd87f50fda 0x2cd42aa854f0ffa 0x18643638715129a 0x1b7c36986d90daa))) (q (q (w 0x1eec3fb83b30912 0x2c122e6c0a10bd6 0x1ccc1af827f1262 0xb7c3f987eb1732) (w 0x1ff42dd87ed0da2 0x1b544a685cb0a36 0x1fe422984850da6 0x108c3ff80a10bd6)) (q (w 0x8041744733869a 0x1554498c2c3114f 0x1b6438a83b30b9a 0x17ac3fa8453090a) (w 0xf043ae45cd8142 0x80459ac555152f 0x2ee62f582c305d2 0x43c351805b06b9)))) (q (q (q (w 0x82407c860f0892 0x1fb42c0875d0f3e 0x14942aa87fd0b76 0x17241d6851b0a4e) (w 0x1fc45dc87330b96 0x1b1c38a894d0b9a 0x1b4c36c86d50c6e 0x1fd422984850dbe)) (q (w 0x2842f587bb0fee 0xd7626184230ffe 0xe54320808d0415 0x2ccc30e83090cb6) (w 0x1fbc3fb857f0b02 0x153c2aa81c90f76 0x23605085eb0e2a 0x173623089190909))) (q (q (w 0x17ca046c08d0ff5 0x23f21aec80306ba 0x2b12320cbb1059e 0x1fb407c8479166e) (w 0x138c04646a38bd6 0x260c351864102f2 0x1e7c23085c90da6 0xba416186d5129a)) (q (w 0x1b6438a85550402 0x130c2f583b30912 0x1fd421187f10142 0x200c3ff835d08f6) (w 0x121430886d4811b 0xb0c3cf846106bb 0x2004277818d05d2 0x108c40180a10bd6))))) (q (q (q (q (w 0x165a046c08d069a 0x19062d7861187f6 0x1a8e1e08bd511dd 0x8e2399c2530b5d) (w 0x2cde13d827f01a6 0x1e7c5b8c46116e1 0x2ee616180a10bd6 0x2f3609e81410435)) (q (w 0x16bc1fd82e90b2e 0x2f7c399859697bf 0x23604685af07f6 0x2842f586a30eb9) (w 0x15e45dc4bdf8402 0xf5c12d8124983f 0x19740a3856f0ae2 0x2ccc30786090dca))) (q (q (w 0xb2c16484d107af 0x17242d188c50b4e 0x1b5c4e2894d1176 0x118424286d30daa) (w 0x1fdc2bc8c010f3e 0x2842f587bb0fde 0x2f7c32ec5270a36 0x307c21187ff05d2)) (q (w 0x200c04688010846 0x16142c18b32811b 0x134426783d697bf 0x231416682cb0592) (w 0x2d4c2e285a70b46 0x27142f585790b92 0x22ec36a894d0da6 0x19742e243d78dae)))) (q (q (q (w 0x197605085eb0af2 0x17ac268828f0b51 0x197632e88009803 0x1d741e08a8f0aa9) (w 0x17ac24286d90e2a 0x197405082e90402 0x121436a894d0ffe 0x200c04680a10bd6)) (q (w 0x307e07c8446951f 0x2ee42bb85b10cb9 0x121436a894d151e 0x2343ff80a10bd6) (w 0x130c2aa465d9006 0x121c36c85b30e2a 0x2842f5875d0782 0x2a3e1748b5b0402))) (q (q (w 0x2cfe2f58b3f0b91 0x1d0c4918a97090d 0xb0c05085eb167e 0x1ffc32e8b5b151e) (w 0x200c5fc8803011a 0xb40578128811b 0x2a3e0d782be8cbb 0x1e0259fc3d91589)) (q (w 0xb025adc819086e 0xb242e54bb98362 0x107c1f988e097f3 0x2cca612c52d064a) (w 0x2a82614c4cf09a2 0x15e440c4c2d886e 0xafc12782c0985f 0x5400987c09863))))))))) (q (q (q (q (q (q (q (q (w 0x15e42b74c339022 0x30e61da875e986f 0x302601481f31811 0x2b1261dc21503f1) (w 0x3c6194c3d88aa 0x30fe0d882be9867 0x15740fe4c418b76 0x311610781fa9887)) (q (w 0x108406d80d50f81 0x312603f83aa988f 0x312e521817503fd 0x262a626c24f0bc5) (w 0x7e24c5cc1707b2 0x14142f94c4f837a 0x22ec2d14c518ac6 0x315604383a898a7))) (q (q (w 0x315e24289270889 0x316608080ff0f81 0x145c288837f06c9 0x31764c2839298b7) (w 0xdc24486610dad 0x30ce4088c3298bf 0x1e82630c18b02e9 0x7e2631c48708c2)) (q (w 0xb3c6194c6582c2 0x2c415d4c6785a2 0x30e448e4c69857e 0x1b4c35c8c1498d7) (w 0x19240d14c6d8906 0x15ac29482a30e0a 0x7341bb803b05c2 0x112458f85cb0b92)))) (q (q (q (w 0x1864363894d021e 0x1b7c36986d50c6e 0xb2407c8ac5090a 0x16dc40d880d08d6) (w 0x68e40a85bb100a 0x7aa294c4910981 0x25f453046498292 0x8942b8497d8782)) (q (w 0x16cc5d785b098df 0x31c61e283a2975f 0x15ba639c51909f5 0x94411b4c7593de) (w 0x106432e841e98ef 0x287650e84b28cbb 0x31e609d820f1349 0xf1a63dc65903d1))) (q (q (w 0xf1a63ec5651212 0xd841e64c7f86f6 0x320e056812c9903 0x312c0ba813b0379) (w 0x312c0288c859406 0x199c4e083a8990f 0x322648a83a89383 0x322e192852d0cce)) (q (w 0x2de2646c1c313bd 0x10dc5134c8f835e 0x32460b4827e944f 0x324e095812903fd) (w 0x322e04380db1915 0x3216286827d1909 0x2546625895103f5 0x2ff40588a87190a))))) (q (q (q (q (w 0x47c4b680530fa6 0x11b442c8c8b010e 0x11a44ec846b10d6 0x1f4c5be811e990b) (w 0x11b442c84691916 0x2764043846b10d6 0x284423088d0992b 0x203464385b71276)) (q (w 0x17a44a8818f192a 0xc8c4b6882301de 0x321453d83ad0cce 0x2cc20d84230f56) (w 0x47c4358c8b0fa6 0x11ac42c89d9010e 0x11a42f9846908da 0x13ac2d7844091a3))) (q (q (w 0x9f44d38215136e 0x290c008831d12da 0x322c33383231896 0x11ac435846d10b2) (w 0x47c468805103f6 0x27640438c8514f6 0x8544db495188d2 0x29ec0fd801107ca)) (q (w 0x47c4688051190a 0x254420d89d9010e 0x11a4236846b10b2 0xc8c02a8c4a91a3) (w 0x28aa4a8c3a9074e 0x21cc14584370e6e 0x21c427583690b66 0x84410a87ab079a)))) (q (q (q (w 0x154333831d082a 0x1f444348a051896 0x20343c580c1106e 0x1f4c4a887690072) (w 0x322c46880dd01aa 0x21c236885910d6 0x1cde235846913b2 0x8541e689b50685)) (q (w 0xd8404380dd12a2 0x1f4c39b83230cce 0x216464588d101aa 0x11a4235886b08da) (w 0x287413a473793b2 0xc1447f8225091e 0x6cc02a886f0cce 0x7f40fd88230292))) (q (q (w 0x21c2f687371346 0x1f4c06e880d0182 0x216464588d101aa 0x2764235886b08da) (w 0x3543e9473788d2 0x62c0b748d181b6 0x9b24d1c4b90982 0xfcc20f4a11844a)) (q (w 0xa7a50ec3250a5a 0x19d414e4a2b9466 0x145c5e0850e9467 0x321619184c09783) (w 0x286264ac3231345 0x16dc28c893b08c2 0x291443785170a26 0x1fd42f685e9044a)))))) (q (q (q (q (q (w 0x9f250cc73708d6 0x5cc09e8c978472 0x28644068c9984fe 0xc1447f8323092a) (w 0x3bc20084690756 0x208c3d5805300a2 0x44c4b2810108d6 0x8143b44a198e6e)) (q (w 0x5540a689de9937 0x21bc234838a993b 0xcf40c2892e993f 0x92c1f78373039a) (w 0x122c13685c90b96 0x1cf4258810d021e 0x235431a8923124a 0x19e433d86770ce6))) (q (q (w 0x11841648225053e 0x17b42f48c9f1276 0x20dc3e8886901de 0x1cdc23587f502a6) (w 0x1fd43d5880d148a 0x106c182842308d6 0x2cc502827d0842 0x28645fe8a570162)) (q (w 0x11a408980ef0e6e 0x29bc233848a839b 0x17841c284628497 0x2874536433d8bc6) (w 0x11a408981cd0a5a 0xdce1128572839b 0x7940f5806d0335 0x73453343ef8bda)))) (q (q (q (w 0x28664d788848917 0x130c50a89f90aa9 0x17a42d885b30aee 0x105421d88e0948b) (w 0x2d7c28d886e94af 0x15dc261882315f6 0x295c2d885b3148a 0x1eac3b484610782)) (q (w 0x291623585e908d2 0x2912533c4950a25 0x289a522c46b1936 0x29144394a278516) (w 0x1eac3b48461144e 0x24e43fa88750f16 0x11a408f846b0e6e 0x1a5c18b4a27839a))) (q (q (w 0xe041e6469785d6 0x29b6235880c948b 0x11a40e68901144e 0x7344808a6c944f) (w 0x326c3094afb88d2 0x12ac2a3873708d6 0x2f241f2461389e2 0x19641f74bfd8826)) (q (w 0x1324378821f044e 0x15dc30a84b313a2 0x11a420c85b1060a 0x3045fe848f02a6) (w 0x354235883710d2 0x185632c81e487df 0x289c57d88a907dd 0x11ac3b443ef88d2))))) (q (q (q (q (w 0xc0c1b083ee9153 0x184c52b8bc917ae 0x814513893908d2 0xfbe57d80c11152) (w 0x11a41f7838b13cd 0x11ac3c543ef944e 0x274623587f48c27 0x36c4b2873707de)) (q (w 0x734234811f01aa 0x12945de887887df 0xd8c2484a278946 0x36c4d180d512ca) (w 0x1cdc19181cd1202 0x11a41f78a0514e6 0x274639b89d094af 0xea452b8915157d))) (q (q (w 0x289c502832314e6 0x2afa1f7c46907de 0x24561918a731912 0x21ca52bc46b10e1) (w 0x241c5074afb88d6 0xd841d349078752 0xc8c18e890d0606 0x126c4ef4907920e)) (q (w 0x19b44a4490d85e2 0x54c4a4c4b10de2 0x17b41828323140a 0x11a40e6890114da) (w 0x130c24580c113a2 0xb0c500829c941f 0x268c2f38225140a 0x279c24885bd0332)))) (q (q (q (w 0xd8c2ab83f707ea 0xeac1d48419069e 0x1cdc2f68295141e 0x27440e6890114da) (w 0x3544b285f3120e 0xfbc52b848b01b6 0x2ec21fac4691272 0x163c0098a01842e)) (q (w 0xa2c57d84e70b62 0x12bc46a866904e6 0x32545028153091e 0x27842dd89e70922) (w 0x1cdc2f684c307ea 0x27440e6890114da 0x17cc48386130182 0x122c06d80d512ca))) (q (q (w 0x11a449c83ef14ae 0xa2c2d98afa87eb 0x278450a87aa941f 0x24ec24789e716be) (w 0x11ac4f188730b16 0x23544a6872f0966 0x9cc3348665127a 0x1064502830502a6)) (q (w 0x17b42bb83f71626 0x17cc48380c113a2 0xfbc52b80d512ca 0x184c1fa8a0f1272) (w 0x2404536848b01b6 0x27d250ac1cd08d2 0xd3c27f49f58b6e 0x278418281990756))))))) (q (q (q (q (q (q (w 0x24ec24785b90966 0x12445de8579140a 0x2ff64f389d108d2 0x1bfc39789e313ea) (w 0x9cc334893d11aa 0x283c2f980c10bda 0x734234890114da 0xfd450a85ad15f6)) (q (w 0x12fa507c48b0c26 0x5240a98a0511fe 0x24045368401141e 0xfd44e88469039a) (w 0x130c5fe43f588d6 0x1bfc39785a70b52 0x9cc334893d11aa 0x27442f685e902a6))) (q (q (w 0x2bec14584230182 0x24e42f989070876 0x7344808a6d0c26 0x3544b283ab06c6) (w 0x122c1fa841501b6 0xfbe1f78a5708d2 0xfbc50284911929 0xfd420a83ab06c6)) (q (w 0x11a40e689010e6e 0x122c06d80d512ca 0xd341a3841e839b 0xfd62ed8b6887df) (w 0x29a20e6c1cd13b1 0x122e210841b0056 0x23fe64c802904fd 0x1302483ca3303d9)))) (q (q (q (w 0x7324b2c0290056 0x110420d49d593aa 0x285608c827e941f 0x29c45094a33839a) (w 0x242c5bd4a6982a6 0x9fc5364a7185ee 0x28141828a6916f7 0x73408c806713a2)) (q (w 0x284c1128a7c97fb 0xf3c05a827d14da 0x19c2348bfd0842 0x28144ea81cd0232) (w 0x123c4f389d10332 0x7aa53ec9e7140a 0x12cc3788659114e 0x29b42108153060a))) (q (q (w 0x11a41558231016a 0x274408c80670bda 0x15e457d4bfd839a 0x146400a85c709ce) (w 0x15942b182cf05a2 0x7ac100820514ae 0xae432c894d0586 0x12cc0c786f10dd2)) (q (w 0x17a4182839d14d2 0x24e408a80670bda 0x24ec0e689d91152 0x27440a98bfd0b72) (w 0xf0c60585628dd3 0x11a4100820514ae 0x16bc57d4a6993a2 0x12bc2bb85790986))))) (q (q (q (q (w 0x194c4f486eb0ade 0xc0c53481eb0ca2 0x108420f83cf07e6 0x9f453681530dd2) (w 0x16e449d848f17fa 0x279c5388a7d13c2 0x24e44e888a9140a 0x11a408c80670bda)) (q (w 0x2a1c4ea81cd13b2 0x295c4d983028dd3 0x24e4100820514d2 0xfcc4ec88a913a2) (w 0x73408c841f0842 0xeb404b493b88d2 0x2e643098bed01c6 0x9b413a89f515f6))) (q (q (w 0x27a449286290ae6 0x7ac32886530cae 0x29b40a982251276 0x107c1e780b504fa) (w 0x46403385ed0842 0x274449c89d508d2 0x28140e689d91152 0x2da534c5bb13c2)) (q (w 0x11042d7859704a2 0x27540e68119022a 0x10444ec831d0b6e 0x2de54386e914d2) (w 0x27d42d3828b16f5 0x108c05b843b15f6 0x22ec0e681190bd2 0xc1437584b10986)))) (q (q (q (w 0x1ba43098a0514d2 0xa2c13640b7950e 0x16cc5368afb044a 0x17b430980b71466) (w 0x130c49285bb13c2 0x29a418286eb0962 0x2de54386e9140a 0x194c05b815316f5)) (q (w 0x73450289d10232 0x9b41458afa816f 0x1bc420d866d1732 0x130c18184b107c2) (w 0x144c52b85650a62 0x7ac0c78201040a 0x17b40a982251426 0x24e4234811900ce))) (q (q (w 0x184c0e688a913a2 0x28144ea811916f6 0xc142dd89e1092a 0x29a41d0839d063a) (w 0x7344ec8a870dd2 0x28ec2aa40b7816e 0x27845368a57044a 0xa0449d83ad0786)) (q (w 0x124405a8bed0b76 0x4bc26183ef0606 0x107c1e783f3091a 0x2afc26084bf144e) (w 0x2a1c05b84ab0646 0x1f423481190bd2 0x2de0e689d90106 0x10464ec83231275)))))) (q (q (q (q (q (w 0x15d41128b5f13c1 0x9644d1848d0922 0x2afc1e783230e6e 0x11a408c89d90106) (w 0x10440f5865113d2 0x17b44e880b70292 0x29b2208c1cd00ce 0x2afc05a841104fa)) (q (w 0x20c03e80b70252 0x10460e689d90232 0xbf457d85970b5d 0x159452b8545098a) (w 0x279c5e085130b6e 0x52425984b1091e 0x6240c5822d140a 0x5cc09d8231036e))) (q (q (w 0xe841ce8305092a 0x5dc13e80b50842 0x2dc09487370822 0x464234808300fa) (w 0x295a1d0c1cd13b2 0x19640f582050aca 0x10841ce83a10de2 0x9f40c58189016a)) (q (w 0x22a4208817702e6 0x19c39b85ed13a2 0x1f405b81290292 0x73408c89d90106) (w 0x34c48d40b788d2 0x2dd415e417781b2 0x2c00880de839b 0x10460bb811e8743)))) (q (q (q (w 0x79414e81491841 0x320a234c6590c32 0x17a613f827b01b2 0xf143ce83470751) (w 0x1ba626d84ba8c27 0x282239bc14903c9 0x5cc09e813b0312 0x22a613e827b01b2)) (q (w 0x2ada49cc3c5065d 0x2dc479493b875a 0x23ce04189b8816f 0x6644dcc48f09f5) (w 0x2eca4eac86f13a3 0xd1c19749d99366 0x279e127823893c3 0x277a4fac345065d))) (q (q (w 0x43202ec05b00ba 0x15c2502c0f30172 0x13942af4a09891e 0x14441bf85169427) (w 0x28ee18783949467 0x2fd252bc3b70aa9 0x1212534c5ff0766 0x17dc2a74a6d88c2)) (q (w 0x29f61d9839294e3 0x1a0245fc5ff117d 0x2bbc2244a5194a2 0x2a1e2f685eb08aa) (w 0x19360cf860b0c99 0x3a481c5b91205 0x1ce255bc211041a 0x1f1257dc211041a))))) (q (q (q (q (w 0x2dd64138013001e 0x2dee009800f0fa5 0x2ece3e082df0f89 0x2f0641182df1019) (w 0x3c095812903f1 0x11544064bed8026 0x7e40258b2897eb 0x545ba404b83f6)) (q (w 0x2ff611b82b89653 0x2fb2605cc690095 0x302c15f4bed802a 0x17841ff85949817) (w 0xe0c2a14c898bca 0x7e264fc5610aca 0x2045204ca1855e 0xd5c1da8a869947))) (q (q (w 0x47c2f882bc994b 0x32a607c8ca4994f 0x2c22398c7310b4d 0x17b42f583b506ae) (w 0x32ae5b9832a9613 0x32b624788af095d 0x1652657c2d71639 0x6a45014a5994b2)) (q (w 0x11545844cb183fe 0x31e629e8c789967 0xafa4c3c3b5130d 0xf9265ac1a51482) (w 0x32de20f832d05f2 0x2b1265cc4550fe9 0x29642c94cbb879e 0xed41e088528b27)))) (q (q (q (w 0x114c22a87b894b3 0x32fe0b381fe997b 0x1d843d18ca51045 0x404660c82b103e) (w 0x3fc6604cc381de 0x32944b64cc181de 0x1a7c3e5869b0f8a 0x3bc6618cc1002e)) (q (w 0x330e2f58c3c9983 0x1de265bc77d196d 0x1e2a662c7b7086e 0x29aa663c873086e) (w 0x37423c816914f6 0x332e65287fc9993 0x13b2666c3b71579 0x17ac4c343ef87de))) (q (q (w 0x108c18289878bda 0x330a667c41b0842 0xf1c2b14cd181f2 0x334266ac2fd19a7) (w 0x1fd43cf877f086e 0x8e2668c2e11002 0xf0455e4cd7816a 0x20403d8bb299b3)) (q (w 0x2dd416f8c3299b7 0x337e24884ba99bb 0x209a670c4550f45 0x338e00a8c3305be) (w 0x2f0407c845515e1 0x1e846358ccf079e 0x35423c85ed0bd6 0x2bc616f891d00ce)))))))) (q (q (q (q (q (q (q (w 0xb7c0ef81fb0ebe 0x333c66d81fa999f 0x33964c18392999f 0x247a673c52f0ac1) (w 0xb7c3af82e115e2 0x33a606386ec923f 0xe4a675c3570721 0x1ec00b4ced86ae)) (q (w 0xc44ee4cef8102 0x20408f4cf194ea 0x274a679c47901b6 0x3744b54cf58af2) (w 0x316e2dd8c5a99ef 0x33c60808cf112d5 0x17ca67cc2ab0be5 0x11e45af4cfb856a))) (q (q (w 0x33fe015811e99fb 0x1fd43f88ccb0f3d 0x22408f4ccb8eba 0x36c67f4d019906) (w 0xf945074cff88f2 0x340e17b82fd141f 0x34163fa82e31019 0x283e17d8301141d)) (q (w 0x341e3de82e30f81 0x32f43d5846110e9 0x34262bc8776997b 0x342e2f685eb0e61) (w 0x2d2a686c3f908c5 0x33dc6834d0f8b72 0x341e2dd81ba99ef 0x344640b82e30ffd)))) (q (q (q (w 0x344e40582e30fe5 0x345615c80ad17f9 0x330a35ec6bd1829 0x17ac57a4d1787b2) (w 0x16bc40c4af58bda 0xe5419b85549a33 0x189431489830e32 0x17b42f58037012e)) (q (w 0xb8c3af4625876e 0xd441ed4d1b8eba 0xadc0ff4d1d86b2 0xe142a04d1f8be6) (w 0x348e16a82ba9a43 0x316a692c22f0571 0x6c428b4c5b8362 0xbec2528afc9a4f))) (q (q (w 0xd72695c4a31a53 0x34b62f685eb086e 0x23bc2c18c29181d 0x160e1e08b710d46) (w 0x1784690cd210bc5 0x34c621b86a29a5f 0x337a699c16b03f9 0xb40fe4cdf8b76)) (q (w 0x34de6418d35804e 0x34e61ff838108c5 0x16bc2d8834d1609 0xbe458285b29a77) (w 0x34f669d859707f6 0xf261e482f70795 0x6f21e5c2fd078d 0x154269fc1fd009a))))) (q (q (q (q (w 0xb4c1744d41898a 0x14bc5a08a349a87 0x178469c85e4946b 0x23b435783929683) (w 0x7ea69cc47306ae 0x14bc2f04d4580ce 0x35261ab84489a8f 0xcb263acc750959)) (q (w 0x352e1f28b57001a 0x23962fb851b11c9 0x12ea6a6c19909f5 0x10b43a94d4f89c6) (w 0xdc01a892e8ea7 0x17e42fe889c9aa3 0x16e413d8bb29aa7 0x2ece09681290be6))) (q (q (w 0x235e24788d70bdd 0x2f9617080f917c9 0x355640c842d0f01 0x318a6abc3d9183d) (w 0x155440d87191246 0x205c61983c10b1a 0x8041088215041a 0x173c2f94c638ebe)) (q (w 0x94c23c82dd1ab3 0xb7c14a880b0b62 0x2c018865c9ab7 0x356c0e88cce9abb) (w 0x16cc2618c6305d2 0x108c215880b0b62 0xb843f585ed0bd6 0x13ba631c2df052a)))) (q (q (q (w 0x10dc40c4ccf8696 0x318e16f878118c6 0x1e5a6adc1290bd1 0x2cda6afc4290856) (w 0x94466b4d61827a 0x13ac2ae81fa99af 0x57459b4d638696 0x23e44324d65827a)) (q (w 0x2df40814d679abe 0x45408981fb00a2 0xf045778c1e9ad3 0x17b42f587b708aa) (w 0x26dc53d832c95df 0x106c20f83e505f2 0x357c45c8aef11f2 0x40c4d380530b62))) (q (q (w 0x9f40b481670162 0x108c089811704fe 0xa546318d69042a 0x269c2d88d6691f3) (w 0x45c13e841b0162 0xf3c6b4c4230226 0x23e614a8c6311f2 0x335c21b85b10ee9)) (q (w 0x1d540898d6904fa 0x318c14a842311f2 0x35a61ab889691f3 0x35ae3c3842b108d) (w 0x9f26b6c25104f5 0x16c46b7c41b19ae 0x10dc215887310b2 0x23e43c58113022e)))))) (q (q (q (q (q (w 0x23e663182950846 0x35c613e80b1134d 0x2b7a490c9210b8d 0x33526b9c419068e) (w 0x16cc69e859709ca 0x2c3c2574cd58b62 0x35d62158792961f 0x9f403d80b512d5)) (q (w 0x11e44808cf30836 0x76c66a4cf381ba 0xba42f98bed0b9e 0x7cc0ae816904a2) (w 0x47c13f827d010e 0x2fb266ac5b1135e 0x34f410a89771482 0xc3c60c4d77935e))) (q (q (w 0x10ac6b5878b0f22 0x2a1a6bcccbd0bda 0x1ea43b38a9914b2 0x15c1a78d7910b2) (w 0x2e9c09480650752 0xba458281ef05ee 0x35dc0a0825312ee 0x16cc4f0815d0182)) (q (w 0x269c13d816901b2 0x34c08c8295135e 0x33cc6b385b119aa 0x2c162118c6311f2) (w 0xba410680131765 0x16344d785f30b9e 0x269c13d815d160a 0xa5466a80d301b2)))) (q (q (q (w 0x23e46798d670b62 0xba2582c42318c6 0x545d3c20d05b6 0x9446bb82510472) (w 0x26a413f827d02d2 0x16c4582811d0236 0x108c6798d67135e 0x23e647c8c63052a)) (q (w 0xf92582c04d03f1 0x2b411c4cf387ee 0x37423c8d6e9aef 0x10ac40087f30b62) (w 0x318c47c877f086e 0x23e617082950846 0x243a4a8c07f12a1 0x2c140fe490f8366))) (q (q (w 0x16bc1fd89d8960b 0x9ea4ecc5b3193e 0x15d2631cb370556 0x35be1ec8c151806) (w 0x35e60c6818b03f9 0x25aa6bdc0d51925 0x374480810101fe 0x27846b183a89afb)) (q (w 0x184e17b86129aff 0x360617b83671155 0xeb422489271301 0x21c33383a9069e) (w 0x327a4c0c47108f6 0x34c4d84d8389ce 0x268603d89a09b0b 0x329e07f822f194d))))) (q (q (q (q (w 0x6bc08f85f1057d 0x7bc15f4d878202 0x362608f85f105d2 0xb3c6538d870251) (w 0x36361878ab49b17 0x215c3b2897d10a5 0x25f44314d8f90a2 0x3646430876710ce)) (q (w 0x102c206830f1331 0x363c6c880cb1b27 0x17ac24286d30d72 0x16cc6b34d8f8bda) (w 0x25f43cc4d918846 0x36563c987550f2a 0x1d7c40b897d1035 0x36446ca8d8f102a))) (q (q (w 0x2fb26c7c5eb18c2 0x363a6cac1611a52 0x363e6ca8c61193e 0x128c249816117d9) (w 0x7ec65e81b11b1e 0xb0c17382d105a6 0x47c6c4847908f6 0x4a46c580ff1b0a)) (q (w 0x361c17389a08927 0x10fc2d644938926 0xbec2548301094a 0xbac1838b8c9b0f) (w 0x293c2a94b8d893a 0x231c3a3870f089a 0x85c6194a4f8766 0xecc4044d898432)))) (q (q (q (w 0xbf421f4d8b902e 0x1a960ec86a49b1f 0x2e0a1fac3ff07e9 0x16e45d24b838b76) (w 0x5de06e8176974b 0x29ca480c4791201 0x11ec4794a7388ee 0x2c4e23b8b1291e7)) (q (w 0x1ce2537c5f714dd 0xf145094739802a 0x287623b8a1c9b2b 0x29824e4c5f51391) (w 0x11c460a4a618bee 0x31e60a18c78982b 0x28d2622c1a91889 0x338c66e4a358b6e))) (q (q (w 0x1b8623986e099bb 0x2d8a1a1c3490685 0x11dc46e4b6388e6 0x2f5e23b8bd691bb) (w 0x322a046c0b70119 0x11bc5344c8b88ee 0x1046480841094d3 0x29fa486c1271219)) (q (w 0x17fc5d64a7f8be2 0x2b662368ad8975b 0x1d42350c2ed0d41 0x11e4623475188e6) (w 0x25460058950988f 0x193248ac4771229 0x26bc69d464d8246 0x34ee09d8d8299c7))))))) (q (q (q (q (q (q (w 0x23625c6c30f1719 0x17d454f48d98bf6 0x1d1e2ff8746953f 0x2cca5a8c5fb16a1) (w 0x17fc3514b33893e 0x30a624e8c288d47 0x2f7a6c1c5f916e1 0x11ec4e04bdf893e)) (q (w 0x317e1df8c5e9b2f 0x25f264ec1211939 0x1274265497d8bfe 0x92e2fb824a8997) (w 0x34c2348c5fd0d21 0x17dc5464d318bfa 0x11a61708468951b 0x293a179c46b05e5))) (q (q (w 0x11b45934a4f88de 0x305e2388c16964f 0x29f25ebc43d17ad 0x11bc5d64a7d88de) (w 0x2d4e2fd8b52975b 0x323a4a8c47712a1 0x11e46be4c8f8022 0x11be23787469afb)) (q (w 0x2e3a3a3c4731549 0x11c44c54aa58bf2 0x2e3e0438d969317 0x309262fc43518bd) (w 0x11c460c4c2588ee 0x35fe5218d7e9833 0x293a6ccc4710da1 0x74c2a04a4f8bfe)))) (q (q (q (w 0xed403883949b37 0x197a236c46d061e 0x3241208125008a 0x15bc2238445013a) (w 0x123c1ec8c150aea 0x209c59441258bda 0x17b42f584888483 0x146c40d465f91f2)) (q (w 0x3676369865e9653 0x20346cfc0f91a2d 0x368e1918c4a9b43 0x17b403783110729) (w 0x115407c8b3e9b4b 0x367e47c8d9e9b4f 0x3e45628d1d0891 0x17b42f5880d08aa))) (q (q (w 0x1b1c40787bf11f2 0xb7c3af8da50f42 0x305a68ecd9d1306 0x34741838d9d0d72) (w 0x347614a8bc111f2 0x31f26d4c383078d 0x131c40b8c7d842a 0xe2418486610986)) (q (w 0x94c5f646618662 0xba40b081d11b57 0x206a6d6c1fd03f6 0x337433ec58d0cfa) (w 0x15dc6d6820d0422 0x205c26788190b5e 0xcdc4c3806718fa 0x1e8440885eb0986))))) (q (q (q (q (w 0xcc41c486d5129a 0x1e0401b86611026 0xa5432f86d70ebe 0xb7c17087eb11f2) (w 0x205416c8b289b5f 0xba40e8850b17da 0x29a448f820103f6 0x205c0b581610aaa)) (q (w 0x204463e84bf0972 0xcc41c486d90e2a 0x347440584790be6 0x1b5c01b86611026) (w 0xb843f588f90cbe 0x17ac6d78c5f060a 0xa543c0875f0bda 0x3e465d491f85be))) (q (q (w 0x17ac0d9880d188e 0xb843f587a111f2 0x272440c4b2985be 0x146c40b8c4789b6) (w 0x2a942308b29102a 0x29045f682d91036 0x1e844088d7903f6 0x198440986d5129a)) (q (w 0x23e432f86d7006e 0x317c18282e10fd6 0x1d7c2f685eb1b5e 0xba4161891f0f02) (w 0x198616f8d1d1016 0xb843f58af119b5 0x247e16f82950ebe 0x80410a8a57102d)))) (q (q (q (w 0x17ac6d7891f0cc2 0x1c543af82e10fd6 0x3474405865f0db2 0x2f4074466185be) (w 0x18b44ab818501a2 0x201c004860100ba 0x16c02f880f0f7e 0x27c6618bc081a3)) (q (w 0x34407880b901ce 0x23e404c809700de 0x18ac3d0875f0f02 0x198468e86df0c5e) (w 0x80410a88170aaa 0x197c36c87150bd6 0x8441068cdd047a 0xa5416f82e10fd6))) (q (q (w 0x117c0e5892e81a3 0x2e4085810908b6 0x16dc40d410981e2 0x116e28f8527102a) (w 0x1ac04581090c01 0x1824343831b130e 0x344019803508b6 0x201c47c84ab0be6)) (q (w 0x1d7c3c0880f0f7e 0x11e436f86370f42 0x154c3308d1d1016 0x1c541008215102e) (w 0x8f42f5865f0db2 0x1fac108820d19ba 0x22e14a82df05c2 0x20642d785770cf9)))))) (q (q (q (q (q (w 0x130c0458813098a 0x84440b8cdd0aaa 0x17ac1008215041a 0x1c543d082e10fd6) (w 0x197c36a894d0db2 0x206a045c29505be 0x16bc2bb8d831ab2 0x17b426184c51032)) (q (w 0xb0c23c87a111f2 0x3474405808b05d2 0x11e46ac40d185be 0x3474405808b05d2) (w 0x35e42d7445b85be 0x17b4348881908b6 0x2e9c66e891f11f2 0xba416c82e10fd6))) (q (q (w 0xb7c68e880b0116 0x35e466e445b852a 0xb6417087eb174e 0xa5416f808b05d2) (w 0x123c1c588148c5b 0x18243228159095e 0x16bc40c8ccd051a 0xb8422d85770c5a)) (q (w 0x1e04457880f0f7e 0x3474405891f08f2 0x36744c185ed155e 0x1c5452b8209040e) (w 0x1d7c2f5865f0db2 0x56616f881301a2 0x2f7c40c8ce303f9 0x206c23085c90aee)))) (q (q (q (w 0x295c534820902b2 0x23e42f5881301a2 0x1efc40382e10fd6 0x1b6438a87a10ebe) (w 0x198432f86d5129a 0x151c04582e90586 0xb7c68e880b123e 0x12dc4e48d1881a3)) (q (w 0x118428d88151652 0x337416c881b154a 0x7f40fd8a4102c2 0x17b448f80d11b5a) (w 0x1e8440882e10fd6 0xb0c32f86d5129a 0x3474405808b05d2 0x2fb2068c2df052a))) (q (q (w 0x174c16c85611af2 0x311c0ba41599482 0x158427881bd0016 0x118409e85190346) (w 0x56440d82dd154a 0x17cc0fe81fb1482 0xb0c0688817123e 0x202c23c808b05d2)) (q (w 0x23e42f685eb1a3a 0x1e8440882e10fd6 0x197c36a894d05be 0x1540de408b852a) (w 0x5d41918a731652 0x7ec52082dd027a 0x202448e82e903fa 0x118417087eb0116))))) (q (q (q (q (w 0xb7c14a87a11036 0x130c2c18d1881a3 0x205c66e8555047a 0x80410a820d0422) (w 0xb242e4857701a2 0x17b42f5881b08c2 0x203c3df880711f2 0x1b6438a87a10ebe)) (q (w 0x322c32f86d5129a 0xa5440882e10fd6 0x34616f808b1012 0x85440c84c5102d) (w 0x52426181fd0b66 0x47c25984ad082a 0xc144098c87091e 0x11241a783ab14e6))) (q (q (w 0x203440a845501f2 0x17b464580d10b6e 0x367445786c71022 0x11ec2f9891d0f42) (w 0x1fac0458809052a 0x3682045c2df05c2 0x22c40587a111f2 0x123c257408b85be)) (q (w 0x68e00589ca81a3 0xf0440b445b823e 0x18b610a85838ebe 0xb7c17087eb03fa) (w 0xb7c61c46458116 0x12dc630465f8116 0xf043af46618062 0x19842b285828cfb)))) (q (q (q (w 0x11ec04583ad0752 0x191416f865f1012 0xb7c17087eb0c5a 0xb840458c6b0116) (w 0x2fb447e408b85be 0x15942b184a503b6 0x18b649184848b07 0x17362f685eb0b99)) (q (w 0x1734322c9931005 0x1fc423d82e90586 0x23e43ae879f076a 0xeb417085630a32) (w 0x57403d8c4e8cbf 0xb64174491f9352 0x247c4e5cbed1327 0x1dda578c53d0a5e))) (w 0x1e9a594c857076a 0x61cc757076a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(18,127242025229758921382625287),(35,124824321182498850242396171),(37,792729753094414482),(46,16616688715103144019930474951534026758),(69,12214329403),(70,138554572652590),(80,95663820357678),(91,95),(104,1612347497450889254),(132,25942869589361757876199195588723330678209330176012),(146,2268352339660362682511913623595129562200166366323748913177),(148,91819019944070),(149,94018043199622),(150,98416089710726),(151,124804368777350),(153,14905419600110310195234),(154,92918531571846),(155,95117554827398),(156,99515601338502),(163,194620672491619),(172,626473528865940805238375440526),(173,10847144907794660253702),(183,819750800968704134),(184,1035927981531660455),(185,1035923583082487942),(186,1035927981128999046),(187,100615448510550),(191,7302553858654636807934968194465862),(205,2170465435547780508135207559380998),(207,10994520702001000833034),(208,10994736881380318609451),(209,12483518599),(219,837765199746654346),(220,1053944579064430763),(221,1053937981860438154),(222,1053944578930204810),(230,626473226376046830916977508490),(276,13429788193594314162220),(281,851282596369686674),(282,102266796671155),(283,100067639189650),(284,102266662445202),(285,102266796662930),(288,837768498281513018),(293,37783101309053563637989424),(294,129359342613637189834522644),(298,1612416766616059942),(333,114852675792881974936043603),(370,1751934893556154414),(377,21269798120544217709298349939899252770),(378,14794739153262386675778),(395,12027664488512367419398),(396,6937391252185562137352696987500616),(397,12027736550504451858438),(400,1040453574210543817),(403,1040455772629418119),(414,1139548161054507196),(416,130567825837508035028238344),(417,122060220801225),(430,38690238458673799111573564),(438,1630361895557636173),(441,1666395639304904759),(442,7627077366491404415415201427030093),(444,128452353245149422426865676),(453,16980467934),(464,117659959222411),(484,16107839694),(485,117112015798472),(491,480499473734250616438069772547065448251421),(493,2028466291749516060052333485178886),(495,12470404365078758055954),(503,74961998034795331998515350),(504,127243722573444371188432916),(506,16443482301),(520,8191178612130775646294),(557,999901381925126279),(562,2064605),(563,3023201),(564,130872971751863002314694698),(566,12322888959833657434129),(567,508957341333971006),(581,69521425950599287017750671),(584,1917155),(585,56523739179593322934091839),(586,1884387),(587,136355079839911),(613,2454431560583041301546289728946210),(614,1053937981860438171),(618,13318999609771288756258),(619,13282196222757367775272),(620,13282196226605859799080),(624,1121523315976626377),(629,1080992019110232232),(630,1117020816129196200),(631,1117024664621220008),(633,567652471836961082712777659827956138860626),(660,128658364219558),(661,13429788191944845393964),(662,968389382498336903),(671,1135039063399415980),(672,1080994218401956012),(673,1135037413930401964),(674,1135039063399170220),(705,72845455328595368381579310),(708,13724936103172250435636),(713,9224489064268377325748),(714,136355885252788),(715,138554908508340),(742,4612172455569883889693),(756,12282282122),(759,233105055793214),(768,14351864145614343323654),(769,69521425946094037854437510),(770,14499438098204019736582),(771,14647012050793696149510),(772,14315123789751604543522),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,138554908549300),(777,76171219020329538498928782),(778,15975159617400802197542),(779,12654745688531666354198),(780,3547451),(781,129204361674891),(782,14499591230488700059682),(783,14647165183078376472610),(785,3350799),(786,279798327856941718981478326286),(787,3481873),(788,3514641),(789,3547409),(790,1932114615195107416),(791,3547417),(793,3416349),(794,3514653),(795,3547421),(796,14794739135668052885538),(797,1801474489457229870),(798,1819488887966711854),(799,14499591248083033849922),(800,1135044010866057396),(801,229255959691314),(802,8744756593971130499118),(804,11142585555746422120462),(806,163425616307353245215308726278),(807,3350827),(810,166584602312766),(812,3547439),(814,8191327264457341853834),(815,8892123372725369036859),(816,128106460790951),(817,1914089222441615402),(819,113813011087535),(822,3547447),(825,3383611),(826,2580783),(830,100063142092854),(831,126034796753829742013726740),(832,237503102304318),(833,3187043),(834,80273610948675),(835,3187015),(836,2028448957264014187361744988487686),(837,14647165200672710262850),(838,3318099),(839,1035908187906162790),(840,4464634540575400067152),(841,15052993570294320398402),(842,1080944184179867760),(843,247614002861602096447494873094),(845,80273610948636),(846,1116972981198831736),(847,1053922586415644778),(848,262473514573395310948597170186),(849,4169450601101067157521),(850,130307833077937),(851,3023183),(853,2810191),(854,3481935),(855,3514703),(856,3187027),(857,4169378540207890579470),(858,193528408776784),(859,68725584363582),(860,3383639),(862,38689094629935190389743638),(864,3514711),(867,3383643),(868,3416411),(870,3514715),(872,8377184874557362589328451446702167),(877,4722762843622621134918),(878,109412615340170),(880,100949254004974105169363023),(883,80273610948632),(884,1121528813870399654),(885,3449191),(886,3122240455364105195389349438561857214248787978),(890,13318999627365622546498),(892,3383659),(893,2973999),(895,3481963),(902,2842959),(906,3481969),(907,5111781311226121239412233716981960),(909,227056936566834),(910,3039535),(911,3039595),(916,13761568335255637671942),(918,94905288935628472513347613),(920,38690090862203211298308152),(921,136904768463029),(923,11142585555746422120490),(924,1026919683100868776),(925,1085489020191482032),(927,209465555796030),(928,14161469587),(931,38689574245281106435366974),(932,75566497644411818020651146),(933,38690238436163497690366014),(934,230906032537662),(935,316950433158366405036788400176),(936,38689426666823268199686206),(937,316949224343168704206558650393),(941,8634076139976448901318),(958,14564352146),(974,9298244509318241714380),(990,783706608773414958),(992,819735405792378934),(994,837749804301860922),(995,247615513981987629636415406086),(997,927821796849270862),(999,963869287847886934),(1001,80273610948698),(1004,190773858123838),(1006,1040449725315334227),(1008,262474119589653374185372729350),(1010,1053937981860438159),(1012,1135006073687965820),(1103,1504246261309063238),(1104,1504264403250921542),(1105,196819561537603),(1106,196819561537571),(1107,1540145),(1108,9298194943330772992174),(1109,999912930287362190),(1110,999917878962176071),(1111,3383655),(1112,153521189446297461233054695446),(1113,2941231),(1114,13245041494491788558374),(1115,136354877718617),(1116,136355548889177),(1117,3449209),(1118,136354006204625),(1119,1657386792527921231),(1120,38690090808160014964293657),(1121,38690090862203211029807160),(1122,13872496542763753201752),(1123,227057741840446),(1124,38689094494810157191938074),(1125,38690090862203211029659704),(1126,194072393007166),(1127,576512435256164414),(1128,118207634554970),(1129,131956831207505),(1130,3481959),(1131,38689574294822350798438438),(1132,36574286196931022201487422),(1133,74962256293719262832951494),(1134,972895730972352647),(1135,1026940026280878283),(1136,68916963049800271264268430),(1137,1058448728581857422),(1138,37783101309060161110409278),(1139,1058448728514674830),(1140,91277699689437103546294314),(1141,16107044957),(1142,235304079048766),(1143,1585329197550338065),(1144,113811266068646),(1145,127007553347719),(1146,8855198355534348337206),(1147,91277847263391892245962766),(1148,5973205051),(1149,14362288217),(1150,810743601982406702),(1151,69520097640890996886749327),(1152,118209782169742),(1153,139104060407995),(1154,9261202387537900388491),(1155,153522700935622380045549748238),(1156,132506722082992),(1157,999917328803635350),(1158,29922832695026112912244742),(1159,9224435015571264102539),(1160,1121528813870399686),(1161,1121528814205984944),(1162,8523422700980246069390),(1163,9335178533710799323338),(1164,13023977845517972111420),(1165,963850593868234838),(1166,819733752497750062),(1167,70729023460506727251017897),(1168,13688060632172052971580),(1169,3514721),(1170,3449143),(1171,2892123),(1172,2842939),(1173,3416379),(1174,1134987379708313724),(1175,2028448957264014187371642338213922),(1176,499761),(1177,78621121822766),(1178,657604169670803534),(1179,3481903),(1180,72846267097940547285344390),(1181,132502963167313),(1182,3383607),(1183,139105000005852),(1184,3449175),(1185,100617260769449),(1186,38689094494803559316766734),(1187,792729753295634571),(1188,257522660594037599815785037846),(1189,2892119),(1190,3416445),(1191,7896057741189812011054),(1192,7933036814229268979851),(1193,1135006074023149614),(1194,113811266068650),(1195,14315123807345938333762),(1196,139105000005820),(1197,8228094636420488282251),(1198,16980361403),(1199,137451504287917),(1200,1139548157229023386),(1201,1126003273486450827),(1202,127008760782983),(1203,139100771664026),(1204,78624410157102),(1205,824241204979908742),(1206,102814740168794),(1207,1058448728581857446),(1208,999895334879674507),(1209,999901933358727307),(1210,113811198787734),(1211,16174776495),(1212,2580791),(1213,18136064257745605194104854),(1214,37783101309053563637825553),(1215,11584834534455804092442),(1216,512567024549155295086674370586),(1217,3383631),(1218,2892111),(1219,3246982779830578323470),(1220,2842967),(1221,3394610785512998879258),(1222,1135004421198839854),(1223,136351656714294),(1224,2941271),(1225,16980025520),(1226,1044962120432017583),(1227,1040432130981970062),(1228,126450683011155),(1229,842269348726947979),(1230,13208413754460270542886),(1231,136354877939814),(1232,102816149790859),(1233,8523413684433464967302),(1234,74962293209726508034556072),(1235,134702658117778),(1236,100617059377294),(1237,16644964481),(1238,1126002723462226090),(1239,2040037),(1240,102816619348115),(1241,132505715417264),(1242,8855437073808765796494),(1243,16107872465),(1244,1630362445917511722),(1245,3449203),(1246,3039547),(1247,173180866805810),(1248,70730351734178520023285898),(1249,8634076139426088599690),(1250,3383667),(1251,132506721845357),(1252,1711436585998450748),(1253,9335079418780842295464),(1254,1035927975893524519),(1255,3039601),(1256,13355929156956256165935),(1257,4464634533977390506009),(1258,109416420237795827026190383),(1259,15200693644016407478328),(1260,623997044324500793413625839788),(1261,11474154062865580212238),(1262,8191322758658691088530),(1263,2028404384168011861222355525255174),(1264,1049465171377447046),(1265,1693419988129865753),(1266,8892375592454631850127),(1267,103916332540050),(1268,3416435),(1269,227061164572770),(1270,91277847263391892178780174),(1271,3039591),(1272,3800470677032324710438),(1273,14020376746725965987948),(1274,1035947225669755014),(1275,2941243),(1276,3121521),(1277,8191291231259122057351),(1278,1666400589724663858),(1279,18740564079058214757646358),(1280,16174768301),(1281,8633913992245169733770),(1282,85837127803408787347546131),(1283,11437260581316170539030),(1284,1666395640982986802),(1285,138554639859881),(1286,9150422825756194070571),(1287,9150616506934825762962),(1288,11437260581316170539046),(1289,1121528814205796553),(1290,12282282127),(1291,13208332681418425950255),(1292,1876088),(1293,14020102025498824900637),(1294,968391031765778567),(1295,1126029114626760843),(1296,1085497266394464432),(1297,1126029114626662539),(1298,13023977843318680387640),(1299,125908511481958),(1300,13577380161131920089105),(1301,153522700935649406041897353242),(1302,9335178533710799323306),(1303,1139548159443116093),(1304,13577380161131920097297),(1305,1126029114627170474),(1306,1139543212648267957),(1307,66526493745207),(1308,1666385743700254775),(1309,100949106390486919353589774),(1310,136355885293748),(1311,1139548160517701813),(1312,103915594293390),(1313,96218677321870),(1314,131956228104392),(1315,3416427),(1316,2974007),(1317,963836846482595895),(1318,968367938263400582),(1319,626473224678613060278873997360),(1320,38689094494810157191938090),(1321,1085497268072218825),(1322,1044962122311188519),(1323,111225898279992691517685777),(1324,131955220422673),(1325,1135020363916157006),(1326,113809252540462),(1327,1139548161054572731),(1328,14020088508102268911676),(1329,999890936833097863),(1330,113810661916807),(1331,1062978720112394410),(1332,508966138500808783),(1333,69521425950599287017750662),(1334,12987084357369613451293),(1335,13577366650333239574576),(1336,13577366650333306880080),(1337,1040449725315760270),(1338,999917328870465671),(1339,1026942225639629000),(1340,68916963067816319242608790),(1341,114363102478511),(1342,1504264403250921486),(1343,1130521717258764434),(1344,74962293209726508034818248),(1345,1558314196654440474),(1346,1026940026280837319),(1347,3357667750071486357530),(1348,113643749973274491781316633),(1349,67103352950441144355512523),(1350,874060931337305936670510252112),(1351,9224218816400803971211),(1352,8191322725120096723079),(1353,16712106089),(1354,1126002722791047322),(1355,95665095581742),(1356,117653516017691),(1357,977398780709625990),(1358,100617461874835),(1359,4612231005665252327480),(1360,576512435524665406),(1361,38689094629935189986885658),(1362,4612172458869559615517),(1363,562999986703908926),(1364,84629271881429188815798289),(1365,2028466290842674116885172300431366),(1366,132506990739625),(1367,100949106390483070995275783),(1368,13356005721448725102666),(1369,1121528813870252208),(1370,4722762847470978908182),(1371,1026919682966675591),(1372,71032804635589902595661994),(1373,1126034609567867050),(1374,36574175471425634928361497),(1375,1040449725517127830),(1376,118207835979918),(1377,999913480378343563),(1378,4722780864069048614938),(1379,262466865186225991416331452422),(1380,1085494518957400233),(1381,12987084355170590228505),(1382,1035925232752582790),(1383,228707009282110),(1384,4722929484506019119133),(1385,1661898637552844880),(1386,119305400967230),(1387,15200693646216236204092),(1388,4722758340022389628953),(1389,38689094494809606832078874),(1390,38689094494807957900247062),(1391,69521425955105635693084872),(1392,999913480378728583),(1393,14228807859),(1394,16174776489),(1395,15975159621249294188566),(1396,69521425946094587946287304),(1397,569519823360496332880223518854),(1398,1035928531555958952),(1399,614054531429511088533861261329),(1400,626470506403817814426964590767),(1401,13208413754460270772294),(1402,3394597274164025352214),(1403,136904701575337),(1404,1121523315976364201),(1405,8412526043962652614802),(1406,8560329705974331457736),(1407,122056126677007),(1408,999917328870719671),(1409,71032878404550149388493005),(1410,96768768655499),(1411,38689020824942297481789462),(1412,32342160285471894008897550),(1413,9224435015574619799756),(1414,1441853),(1415,1715928639545819174),(1416,851278747542053002),(1417,1040450275608510671),(1418,1121528814205984976),(1419,1612380482799722594),(1420,1117010361103884343),(1421,38690238436155800974508092),(1422,9224218816401273946282),(1423,63145348290971402350453408706802966557),(1424,9187564044322335940742),(1425,114852675792873177769017395),(1426,824254399454986286),(1427,1540278906819895321),(1428,138552290541649),(1429,203426093613138),(1430,2271899778577775247328590166507564),(1431,2271899778577775247328590166507581),(1432,1135002771730112558),(1433,2535581007851665260734022372622370),(1434,111227595448006416687038510),(1435,102266863780006),(1436,75264524642109967228846280),(1437,999917878961684563),(1438,1085496718383251629),(1439,4722780864069048655898),(1440,1139548160517611708),(1441,9335178537559492624589),(1442,9224435015574619922637),(1443,6775131975356348764950071230414920),(1444,38689094629935190389637146),(1445,2048215),(1446,203424885522482),(1447,13466573562360965169186),(1448,113652604392412726822567977),(1449,14020088512500718198876),(1450,999917878961135687),(1451,999917878962192582),(1452,14610325769466728251436),(1453,136351656386614),(1454,1139514621251878958),(1455,15772401851),(1456,13652184952591946137650),(1457,12618036867212637823055),(1458,8560329705974532849870),(1459,132506990485680),(1460,138554908508349),(1461,7708226811946787237148528652976173),(1462,111838108835818465202454612),(1463,1715941833081323608),(1464,38690238436155800706056221),(1465,127008761258150),(1466,6862999537922155364410),(1467,103916064104594),(1468,9224214310052061986962),(1469,8412526040113757700186),(1470,100615717044371),(1471,9298244509318174679241),(1472,619040748739955635969806680235),(1473,129205167038618),(1474,9335178535360200933549),(1475,16712007797),(1476,999917878962077831),(1477,576512435524599870),(1478,297137346941367964621597106216),(1479,1053956125547159690),(1480,8560329705972183711912),(1481,15503646855),(1482,8892393620597238235336),(1483,9224457533572756660429),(1484,1121521666105204940),(1485,1121523315976560841),(1486,136905372664009),(1487,1135044009792274612),(1488,9335178535360469106861),(1489,139104932921525),(1490,1139547609687875765),(1491,16979976365),(1492,2028384577127457100133599765872650),(1493,4722888954308798857278),(1494,193521630543951),(1495,76171514195260714266558664),(1496,12550799533),(1497,9335052380687920316479),(1498,136905372663977),(1499,11677704238),(1500,9224430485583491883162),(1501,819750795531894807),(1502,1044962122311327951),(1503,69521425959608685430431946),(1504,102266795933759),(1505,1612398075187101799),(1506,112443752373287389384835154),(1507,9335178535356912246957),(1508,139104932790485),(1509,136903694917813),(1510,131953543487662),(1511,12987084350772543717393),(1512,9335178535360066453677),(1513,9224218816399394660499),(1514,13023977838920902246448),(1515,136903627759817),(1516,8191291231262544846987),(1517,14832730313),(1518,93696067932079866765565974),(1519,2535600817311215543840439949131810),(1520,1612398074985767010),(1521,819750800968704143),(1522,316941063208429071974319644701),(1523,8670969628123867496587),(1524,9298244509318241714379),(1525,9187564043225576104141),(1526,8412526042313250930856),(1527,1085492868750647503),(1528,623997044324487280414646984908),(1529,132506990731433),(1530,100061799694365),(1531,13208332681419164295238),(1532,114852675792881974466011165),(1533,1044962120431968425),(1534,56826413423925238221193362),(1535,74962256293719262833090758),(1536,113643491664796120766554137),(1537,3039575),(1538,114363102445710),(1539,84628054112583101765001223),(1540,100067437764751),(1541,9224218816400871252138),(1542,1080994218402029740),(1543,13023977838920633810992),(1544,316946806048807617728801538065),(1545,38689795660254836148273169),(1546,1540281106246066198),(1547,1540281106246066246),(1548,3394610784962370650134),(1549,12802319643320634392602),(1550,9150368735829206351897),(1551,104575551798932480008347677),(1552,12282282035),(1553,132507057856700),(1554,8412683685340961161351),(1555,139104932790453),(1556,2535600816102142132265419658395682),(1557,2974031),(1558,4722911470107778072601),(1559,1116992771535577142),(1560,1126002723327918234),(1561,819754099772031030),(1562,15975159623998677270554),(1563,1666400589724794962),(1564,13825089564),(1565,132502896591014),(1566,4722776358819750715418),(1567,9224430486133851676826),(1568,1058449279075868826),(1569,8892380097151891718286),(1570,1085496714558021774),(1572,8191286724913870004363),(1573,8486322025257252274310),(1574,9335178535359059763379),(1576,8892389111500186714283),(1577,15532735037343984844888),(1578,999913480378695855),(1579,38689094629935190389702730),(1580,842273196279382070),(1581,8670987641421523443850),(1582,13023824698389683585038),(1583,38689463573813967022399505),(1584,1049465169229701254),(1585,1130507422601216166),(1586,1040428282691272873),(1587,851283146125410358),(1588,1126003273486385299),(1590,28413151371729298604556310),(1591,1666395640378646583),(1592,8892330556458291241158),(1593,1630433364417462314),(1594,4280113056093288677446),(1595,134702389682322),(1596,9335169526511208620205),(1597,15975159617400802197518),(1599,114912791191752),(1600,8855378521515783422091),(1601,98416425255046),(1602,1040455773166624934),(1603,579425458483194356600140841094),(1604,9335178537559156818100),(1605,1026938926433427591),(1606,16616688737389691836617105506075492358),(1607,9224214310052397531275),(1608,127005875363990),(1609,788210208669253766),(1610,69823804979453883109982342),(1611,837770148085678226),(1612,69520097640890996886749318),(1613,62128447168559),(1614,2089335797133173826439968242941962),(1615,9298244509318241452204),(1616,9261116808147917725862),(1617,103915594293383),(1618,32342123337931752686698513),(1619,6936818044360979538062),(1620,32342123337931754699989009),(1621,69823804974949734867583110),(1622,1860045476956266534),(1623,76473782304935348033396906),(1624,6862977020473640075402),(1625,32342123337931752686624782),(1626,9224214306203972616334),(1627,569519521387313862849040892038),(1628,95663753117725),(1630,2064477),(1631,824254950485901447),(1632,8634004053240452735034),(1633,3357703783266551832602),(1634,16643727388),(1635,16643735641),(1636,532377693172998648643257163910),(1637,8634004063681048330266),(1639,1117024664621293736),(1640,1116988370602942523),(1641,8892393606303452823728),(1642,75263823598257529737658518),(1643,134704335896755),(1644,36574175471425633317494801),(1645,6863008546769201127487),(1646,6863008549519725232191),(1647,1130531065322496166),(1648,102260823253050),(1649,1121530463741853863),(1650,15237433987234829778958),(1651,1139543212648366256),(1652,25577393810342749760629556947743772732714110763015),(1653,100949253964441708053258310),(1654,100949253964441708053258254),(1655,96217066496016),(1656,549710364105419662492156739730),(1657,16443400338),(1658,4612231004565203771417),(1659,7932883658303880609855),(1660,122058475790515),(1661,122058341507227),(1662,15772344507),(1663,118210855911559),(1664,67102983853410288678289542),(1665,9150584977888472383634),(1666,100067235807295),(1667,9261107793801568936074),(1668,138546586230800),(1669,4464634533977927442488),(1670,14832836812),(1671,16980304059),(1672,1080963977804906559),(1673,963870387493060671),(1674,56826413423925238221193367),(1675,3357703786015330902042),(1677,100067235586064),(1679,8191196638075767971982),(1680,626473226745220435611039006892),(1681,9335178504020361101482),(1682,6936818044362321772691),(1683,9224430507025579335855),(1684,1040457423172321486),(1685,127008962691278),(1686,4612231004564062961689),(1687,76473782561672416254722220),(1688,36574175493943630917476369),(1689,1040428282691043463),(1690,96768768532615),(1691,806241102067851402),(1692,38689574240771459292577806),(1693,9298280541963685331113),(1694,76171514195260715071602855),(1695,70729023428980979902275750),(1696,111225898316026438285582384),(1697,16980074672),(1698,96768768688143),(1699,9335178535360469491900),(1700,104576031423286146071388186),(1701,569519521424225368697598492872),(1702,13355929156955920621615),(1703,1121523315976249510),(1704,16617053857904990317674203731435069449),(1705,16913465473),(1706,1116992769119412278),(1707,104575551798932480343891997),(1709,100615112966278),(1710,999917878961823879),(1711,16643727447),(1712,102266863689894),(1713,70428415436174596618125454),(1714,102266863739049),(1715,16644751449),(1716,9298212923638247186507),(1717,117661569327182),(1718,134702456807590),(1719,29622150978320222617223190),(1720,1103484175569346710),(1721,70428415494743934782554318),(1722,128649974718551),(1723,102266662445207),(1724,128104850071694),(1725,7932888164652555518086),(1726,968376736503939206),(1727,4726370957172189611122971573862534),(1728,8634076139426289926282),(1729,4612208487667115458589),(1730,12550856851),(1731,16711983318),(1732,1085467577835462710),(1733,1080977172481056822),(1734,38689426653311919091998742),(1735,119311374590152),(1736,15571009625),(1737,103371643502711450154688534),(1738,1121528814205788361),(1739,8634008580482332213386),(1740,1022605575507490549355554472023),(1741,1080994218401956011),(1743,409875399074865181),(1745,532376786146502467953674535046),(1746,100948516031621766676881415),(1747,4722776358820086505501),(1748,130306155331784),(1749,74055119017970746848018600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514689,get4 s2514689 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514689 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30e4623c2c90b99 0x6f2627c8f91652 0x141c02a8c6b83a6 0x31f60438a7b03f6) (w 0x13b4480843f0b61 0x6f417b82fd00a2 0x12c265dc1d30a86 0x31f46274ccd915e)) (q (w 0x129428c865f15e2 0x22c14a85650ac6 0x23e4623465f875a 0x7e45828c6a95e3) (w 0x313e17b8542988f 0x34661d68c5103f1 0x2a7268ec30f0961 0x5240fe4a9d81a6))) (q (q (w 0x1ae45b14d5980ce 0x17b42f584810da6 0x29ec49c86669b3b 0x36862f58ab49273) (w 0x327c36984c31999 0x368442e81590912 0x7f40a485ed0bd6 0x33360fd81a70366)) (q (w 0x327c36984c31959 0x217443081590912 0x17b42f58ccd061e 0x7f40a4865f11f2) (w 0x32b60fd81a70366 0x2d9c2d88d8f078d 0x32ec666c9a50ac6 0x2fb40ac8253193e)))) (q (q (q (w 0x46c2f98cad10f2 0x26a414a80c105d2 0x6cc04581fd02d2 0x21b20acc1fb034e) (w 0x222c3b787b11952 0x32ee127827c995b 0x15926d0cbed05d2 0xbec17f84a5078e)) (q (w 0x24040d381591b42 0x56604589a903f6 0x128c17f84a71615 0x36be0de8da11b5b) (w 0x36ba6d8ca4105d1 0x1a3a6d7c5f10236 0x104406080d31b1a 0x5646d88daf023e))) (q (q (w 0x7ec4d4816902ce 0x23e414a85eb03fa 0x1e7a0acc65f0116 0xb843f987f51b3e) (w 0x36ce04589011b5f 0x1464666415982b2 0x94c42b87a715e2 0x5a45f682e905b2)) (q (w 0x21340fe89a91b62 0xb8448081590fe2 0x2d453541598116 0x8e2578c27d12d6) (w 0x9f4174824f0162 0x56404582950226 0x33362bc8d8282b3 0x23e416182db1006))))) (q (q (q (q (w 0x36d617088010bda 0x20041748b5d1661 0x62c59b4db785c2 0x36dc6ddc13d1b73) (w 0x36de04582950ac2 0x191628c8aa50c89 0x1e7c23d85a31b6e 0x122436b88bb05d2)) (q (w 0x17b432f85eb11f2 0x2a96170880102b2 0x19162f682e10c89 0x36de11c800d02e5) (w 0x2d74454824f18c6 0x2a9426d84e70be6 0xba432285610986 0x11ec32f82950f3e))) (q (q (w 0x2a96170808b02b2 0x37464980551271 0x26a40fd8da1153a 0x7f40b381691b62) (w 0x36866d882dd028a 0x36f625284a70ac1 0x2fb417482d91b41 0x2a944d48db11b7a)) (q (w 0x566045829502b2 0x22c17481191975 0x363c66a4aa582b2 0x45408c83c715e2) (w 0x2d9c0b484ed023a 0x7440ed81f90ac2 0x21c04582e10b06 0x2fb40ac807b0102)))) (q (q (q (w 0x22422c1cdbd154a 0xba2552c857061e 0x57450a45838b06 0x160e0ac808b0b06) (w 0x36860458a1502b1 0x23f40c586450ac1 0xba4170879f0cbe 0xba4170879f1b6a)) (q (w 0x174c0c585608c8b 0x5ca32fc2dd11fa 0x197c09d81db1226 0x46465d86450be6) (w 0x36841748029023a 0x22c17082950b06 0x313c276415982b2 0x17b42f58b708b07))) (q (q (w 0x197e0b48ce28c8b 0x197c5b8ca1503f9 0x32ee6b8811e989f 0x526b8c0550c05) (w 0x93c58881d11352 0x7ec6d94b118022 0x9f412782391622 0x22c14a81170236)) (q (w 0x29046d58c4e9623 0x166450c82e91352 0x2cdc0c585ae9b43 0x2345ae82d90b9e) (w 0xa5458885f31b42 0x2864174815905c2 0x338a588c08b0b32 0x9fc5ae85cf02ca)))))) (q (q (q (q (q (w 0x47408c808d0be6 0x18426d0c08b05c2 0x17cc66a82530b9e 0x47408a8119189e) (w 0xba45888da105d2 0x279a588c08b02b2 0x279e13f827b015a 0x25aa627c65f04fd)) (q (w 0x2c40b3804b00a2 0x12a4b5c27d04fe 0x142c2484cd580a2 0x12ec5b984ee9b43) (w 0x36ae069812a89df 0x22a6d8c6d311dd 0x21b250ac1fd142a 0x36fe3d88db59b3e))) (q (q (w 0x18226c6c5eb1b19 0x2a7400a4dc18a3e 0x2244262889c9b87 0x371e22a87689b8b) (w 0x12c43778923090a 0x131423d8c55060a 0xf043ba87650eae 0x17b42f588d30766)) (q (w 0x524588815911f2 0xeb40458a1502d2 0x34c4b589748ddf 0x7ec02a86951b93) (w 0x1dcc52c808714f6 0x59c0ac83ad0dde 0x218a377c08b142a 0xf3c1a78cc91b3a)))) (q (q (q (w 0x3e46618455150e 0x5a4446816711f2 0x214c4388d9d8116 0x28546e48dcb8792) (w 0x1bbc0ac87b50116 0x22ac480832e9b93 0x373602a80510756 0x1ec6e5847b03f6)) (q (w 0x5643da8dc90d2a 0x22c50a816902ce 0x11ec6e64dc98dde 0x34c4b5811e9b97) (w 0x21c0fd8dcb0252 0x28540b3816908f6 0x11e45784dcd8116 0x2662578c0d30022))) (q (q (w 0x22bc35c8409133a 0x17b42f584890da6 0x17b41648ccc9b9f 0x367c4244ccd91f2) (w 0x23e46e78db5061e 0x21545b188729b9f 0x1b4c35c8dcf111e 0x5a46e48dcd0912)) (q (w 0x2c4450a81490116 0x1bbc2f685eb11f2 0xe4c1a9852a9b9f 0x183c035870b091e) (w 0xa340e48bdf121a 0x2abc25785550a9e 0x13144ce8abd0612 0x21943b38c01118a))))) (q (q (q (q (w 0x216c3c4885f108e 0x22ec6e787cd106a 0x1b5c4c188af0e2a 0x2bc424486d30db2) (w 0x23e42f685eb0136 0x5a40b381491622 0x3724377808b142a 0xddc08443539b9a)) (q (w 0xe42bd860b0d26 0x29aa385c4a11236 0x59c23c80dd13ba 0x2abc38549dd82d2) (w 0xa444ee88470612 0x187432d866f0416 0x60412381330c1e 0x153c2d483050392))) (q (q (w 0x267445188a50aaa 0x260c45787151176 0x1b6436b84a10c6e 0x122434886df0da6) (w 0x23e417085ed0bd6 0x22c0b3814905be 0x25ac480420b898a 0x1a3c42f807b01ba)) (q (w 0x22c50a816902ce 0xf3c57788728523 0x1dd423c80dd14d6 0x2c44148820b10ca) (w 0x22c50a816902ce 0xd4c6e68dc90dde 0xa466cf88728417 0xe430580c50815)))) (q (q (q (w 0x1e1c3e581330ad2 0x12840e48181048e 0x228c452830f062a 0x12bc2aa854f0b52) (w 0x17ac262899d118a 0x1b4c45786b90bda 0x1b5c45d86d90e2a 0x17b42f584891b6a)) (q (w 0x5a40b3814911f2 0x2c4410582910116 0x37346e486ef142a 0x244073420b86a6) (w 0x182c05c8109018a 0x16a412381c90266 0x18bc34885550a9e 0x1b6438a86df0c6e))) (q (q (w 0x122436b88bb1802 0x4262f685eb11f2 0xc3c3d48af113b9 0x1b4c457899d060a) (w 0x1edc3d887a70912 0x1bbc6e48dcd0416 0x2c4447c85ed0bd6 0x28540b481670292)) (q (w 0x24408841c98116 0x4746d9409181da 0x82e0e48111822e 0x422148c165166d) (w 0x2ad401c8315061a 0x23e42f580c1164a 0x1e7c3f787f70f76 0x22c3ae83c10efe))))))) (q (q (q (q (q (q (w 0x1ffc5888801098a 0xb7e17081590392 0x13d408480f50545 0x26742578315061a) (w 0x9fc13e8149043a 0x1fbc3fb87bb05be 0x186417482c30f3e 0x153c36988af0dbe)) (q (w 0xf045888801098a 0x23bc36c87150bd6 0x17b43bf88f90eba 0xb8404581590ffe) (w 0x52406841098392 0x4243f980dd04fe 0x1d7447786d3115e 0x131404585ed11f2))) (q (q (w 0x7243ff8b111002 0x182a084c2e102b2 0x4243fd42df80d6 0x318c2db81650ffa) (w 0xb64045820b0be6 0xb840e482e916ba 0x143c02a81b68213 0x424046420b8a22)) (q (w 0x42617081590392 0x90c304868316c1 0x29bc29385c9052e 0x12ac17087f70f76) (w 0x17ac08482010aa6 0xdbc22487f482b3 0x1fd20e4c5ed0a56 0x1a4c05e867f07a6)))) (q (q (q (w 0x1e7c3bf81c90a3a 0x90c30f860f0e0e 0x1eec47c82990396 0x72617087ef0fee) (w 0x43414680bd125d 0x1fdc3dd879f0efe 0x1bc04b41cb8fde 0x1e7c07c87f4852f)) (q (w 0x147428f81cb05c2 0x72417086df0c6e 0x16744e2894d02b2 0x1c542a984d1099e) (w 0x1b1c08482010db2 0x17b424086d50da6 0x1e7a0e5c8f90bd6 0x11e43f987f51aae))) (q (q (w 0x72c3fe85b70be6 0xb842ce81591006 0x253436989c50d8e 0x120436c87150daa) (w 0x13442f588f90bda 0xb1c0e282a282b3 0x1a4c2be856b0c1e 0x307c22483eb06de)) (q (w 0x1fbc3fb87bb0bda 0x1e7c3fa80f905c2 0x1b4c36386df0c32 0x154c36b88bb0b4e) (w 0x17b424086d90e2a 0x17ac084820111f2 0x1344267815905c2 0xb1405d824c82b3))))) (q (q (q (q (w 0x135426b41cb8442 0x16c00d8688849b 0x25c05e80b906ee 0x61c07680eb0132) (w 0x39a0c3c1cb049a 0x181401980970036 0x15cc08680a301ea 0x9343798221048a)) (q (w 0x61c0c281c909ae 0x1fdc3dd820111f2 0x16fc2bb84ab0fde 0x23f43ae81bf0f3e) (w 0x2cdc0b2877f0212 0x22c2618ba30b5e 0xa544008547011a 0x19c65d418785c2))) (q (q (w 0x10fc04b847901ba 0x1d740c38331067e 0x20042d985af07f6 0x271438a855302b2) (w 0x18ac31786370d8e 0x1b4c36c86d51246 0x17b42f584810dbe 0xa54084820111f2)) (q (w 0x566261808b05c2 0x5620c3c189166d 0x5661708a97176e 0x16bc4a689c91001) (w 0x360c24285770daa 0x17b42f582c908c2 0xb843cf84c311f2 0x3e45de8cca8393)))) (q (q (q (w 0xe2c24887f51b5e 0x72e170879f0986 0x5640e581c91319 0x56608882e10212) (w 0x42410085eb1669 0x2a5c569815905c2 0x23e42f685eb0ffe 0x1f74665415985c2)) (q (w 0x36bc07c8ac501ba 0x23e42f5838b0fea 0xb84045879f1972 0x136c2d741c98222) (w 0x15dc66688010397 0x23e42f682c91b06 0x886170879f02b2 0x151c11081c91319))) (q (q (w 0x566170810902b2 0x10fc1f283051601 0x130c27283f9095a 0x2a745d1858d0b62) (w 0x42410b821911fa 0x5643fd848f0116 0x726170838b0ffa 0xf3c64c8a7915c1)) (q (w 0x7246d78cd101ba 0x2a7445781590ff2 0x85c10c88fd052a 0x1b1c224834f0116) (w 0x17b447c84850da6 0x3e4665844d0bd6 0x4243cf838b0fea 0x9fa0e4c46505c2)))))) (q (q (q (q (q (w 0x36bc06e852d02e6 0x3e45628ccb079e 0x17ac51a87f508aa 0x23f43cf815911f2) (w 0x42404582170432 0x9fa0e4c1c905c2 0x2b1406e8569162e 0x22c3fa8daf01f2)) (q (w 0x22bc3cf81590ff6 0x17b447c84850da6 0x16bc26182e10bd6 0x19142bb8ccd1002) (w 0x72440182c908c2 0x444170879f11f2 0x4445e681868223 0x72614a808b0212))) (q (q (w 0x5cc01884791601 0x2b141e78b371b5e 0x1e7c07c81c908aa 0x2f343fa88f90bd6) (w 0x22c08481590222 0x4a2088c29505c2 0x2d220acc5e902ce 0x88607c81c988aa)) (q (w 0x91606980d91925 0x17ac3ab82210ed1 0x29ec1a788f90bda 0x4441e083b30eca) (w 0x370c0ac4221875a 0xa6604289fa849b 0xa8e2d7825104f9 0xb8636986b91829)))) (q (q (q (w 0x1512186cc530e25 0x2cca1a9c5111466 0x546494377898e 0x84455b80130903) (w 0xa3466c44d1841a 0x17ac186855489ab 0x884084820111f2 0x59c06c8278861b)) (q (w 0x4c00a869c8a3b 0x9fa32dc885001e 0x32ac260466f81b2 0x1c1e0698b7c8ddf) (w 0x1c2e00583630c05 0x564122870712e9 0x22141264713810e 0x1f744d7824c8fbb))) (q (q (w 0x444108820d0116 0xfec21f424d8212 0x1f7606e85b30b5e 0x1f742618ad30aa9) (w 0x80447c85ed0bd6 0x1f7604581090442 0x14943e483db1091 0x2664552830f062a)) (q (w 0xc562f6840b081a 0x1ea454c8a8710b1 0x15c4da834f062a 0x9444ca827b03de) (w 0x16cc2d78ba3068a 0x15542a9849d0986 0x1b4c36c86b90e2a 0x23e42f685eb0912))))) (q (q (q (q (w 0x1ec01c82210402 0x22c2a380dd0182 0x1f7417b80650662 0x84412689af0026) (w 0x44c0848111041a 0x6145c643158236 0x2604376855510aa 0xc141b7862f0e2a)) (q (w 0x115454386df0db2 0x23bc55a86a301f2 0x219457787b707a2 0x220c3ba88730f2e) (w 0x37418a87e31086 0x23e42f685eb0182 0x42411082010116 0xc5612680390222))) (q (q (w 0x332420d89b71179 0x2a1c432834f08f2 0x1edc1e783d901f2 0x2c110854715de) (w 0x934439877504fe 0xf4604583150222 0x26bc32f82510025 0xc5413f827d07a2)) (q (w 0x22c1068211049a 0x9362a381110212 0x15542628dbf10bd 0x17ac35a86d90e2a) (w 0x93411081090402 0x29e4664431588f2 0x16f442f83cf0bce 0x21b45338d9f1986)))) (q (q (q (w 0x154c26285190f62 0x122436c87150aaa 0x47c2f980ef00a6 0x7bc128824f062a) (w 0x514648827f04fa 0x23e414a85ed0bd6 0x88408482010116 0x44403d800b049a)) (q (w 0x22c14a8c9687a3 0x47a1e8c3d10022 0x5640f98707062a 0x4440458c9104fe) (w 0x2a740ac43158212 0xc561e883148d6b 0x22bc0a48569095d 0x30438786b90816))) (q (q (w 0xc3447c85ed062a 0x23bc3b7430d849a 0x4440b4830d07a3 0x17b438c89230116) (w 0x13141e8430d91f2 0x17b438c8923061a 0x4440b4824d11f2 0x13144cc430d8116)) (q (w 0x102c35c8db087a3 0x1554262876f07a2 0x23e42f685eb061a 0x30412682210402) (w 0x22c088810902d2 0x1314608430d862a 0x5a4186876710be 0x80447c85ed0bd6)))))))) (q (q (q (q (q (q (q (w 0xc5406e824d0442 0xc3608481110116 0x12221e8c57910cd 0x1c6449188f90bda) (w 0x88408482010aaa 0x186c24842218bd6 0x213c30d8cac8e0f 0x1ec18681ff1b96)) (q (w 0xc5406980d90d1e 0x884262808b0222 0x1c1c0974221849a 0x844186822109de) (w 0x166418a80d301b2 0x4240458547049a 0x26dc21f42218222 0x1bbc2d88a7b049b))) (q (q (w 0x9442488b7309de 0x154028827b1202 0x1ec30d801303fe 0x22042f481690016) (w 0x5a410a820d0422 0xc561ab84fe861b 0x444084830d0115 0xed46c6430d8442)) (q (w 0x17b42f581c88fbb 0x22c38981108393 0xf3432f8d029147 0x180c06e827d04a2) (w 0x14c56188ab03fe 0x228c005801100a2 0x21c268847b061a 0x44411082151102)))) (q (q (q (w 0x722451c08b0212 0x1ed41a7887101f2 0x240408f80d90c06 0x23e423d80871146) (w 0x85418682210116 0x186a0e4c1090222 0xed465488931b3a 0x1dcc43883c90f6a)) (q (w 0x44410a81c910a6 0x13420e4c2210212 0x854440808b0d6a 0x72411081090222) (w 0x541168278861b 0x2040f9869501a6 0x83404581c9061a 0x44410a88810422))) (q (q (w 0x302a045c2210212 0x10dc68541098362 0x7261fb841a8223 0x2302110c43b0b61) (w 0xc362f685eb076a 0x186e16882cf17d9 0x1ad62b1839b0a1d 0xaf2451c6410b65)) (q (w 0x4405582b91a0e 0x26b426682bc917b 0x240a460c2cf0282 0x10dc2e648f98a5e) (w 0x25ae21b8644925f 0x17924c0c5b91911 0xf642b749958a7a 0x14f42c98ba0933b))))) (q (q (q (q (w 0x10dc2308d0a93bb 0x123c58785c693f7 0x4ca2e3c5eb0a36 0x15e44444a15859a) (w 0x15e44964889910a 0x3c00980150d3a 0x540974a799112 0x2a5e251800f0026)) (q (w 0x4a255bc22b0e71 0x2bbe0098ad3802a 0x165a578c20d1761 0x15e444d4b0187ee) (w 0x1edc22b8872961f 0x2cd60ae861a9623 0x13142b889cf0aa1 0x2ea24e7c5eb091e))) (q (q (w 0x84417441c38386 0x2d7626285a49693 0xea2084c5bb0211 0x2ec02e4b618062) (w 0x436087810d0172 0x2dce2f685eb179d 0x27e653089f914dd 0x58c5becab704f9)) (q (w 0x119c5374b8d805a 0x2ede2dc85e09743 0x2eda5efc5bb0a21 0xf7430045938b26) (w 0x17b42f58aca9803 0x2b2e2168c148bdb 0x30462dc8d21176d 0x16e42c98c0d0b29)))) (q (q (q (w 0xfe42d845939822 0x9c13f4c0d8b16 0xd242d94c538052 0x754582434b8696) (w 0xae4055827c992f 0x288c4734ca98462 0x15e426285c69957 0xd4c0ec85108b8f)) (q (w 0x160e2c18c9e995b 0x2ada65cc16904f5 0x32ee13e827f02ca 0x33262fa873f1391) (w 0x228a665c21118c9 0x6c46654ccd89c6 0x334606e8c909997 0xaf2490c9210ae1))) (q (q (w 0x1b9a16ac5b905aa 0x1b9a683c0d301b2 0x3c3c78013002a 0x3c34f4d0b8f1e) (w 0x348643e80150026 0x355e00a800f0255 0x54009800f0f95 0x54c4044d9d909a)) (q (w 0x31742414d9f909e 0x12ba62ec07106ae 0x8940a982a513ee 0x123c07c81990f82) (w 0x1f4c3478bb3166e 0x1ef45ba869b0d3e 0x1c440f4b758272 0x6640338761074e)))))) (q (q (q (q (q (w 0xa925d9c1e503d6 0x1ec40cc822501f2 0x24ac37580d11052 0xb8c5d986510ca6) (w 0x2ecc45984ae9b5f 0x2014409808b091e 0xb1c64e4bb39b5e 0x18dc47b810f00d2)) (q (w 0x55402e808b0cb2 0x1a5a0a6c121029a 0xf641e98357077e 0x307c2248483095a) (w 0x53436786df0de2 0x204c07c848f02aa 0x2014403880f0ebe 0x213a0a6c0b70f42))) (q (q (w 0x23dc0338071074e 0x3e41528679126e 0x1dbc43b819b044a 0x52c41487b1107a) (w 0x534171815302a2 0x8b413d414d9766 0x54c45a84ae82ab 0x21b4406848f0332)) (q (w 0x5360a68d051046 0xf4c1da83bf0d41 0x307c2248483032e 0x24ac3648923054a) (w 0x22c07c86510cae 0x1c41d38850877f 0x54c1df81eb00ce 0x2054437808b044a)))) (q (q (q (w 0x1dc4445887b1056 0x53605b814d0f66 0xefe050808b0fd9 0x3c367c0bf04ad) (w 0x5c60b88b750476 0x26c00a823d0299 0x2dc1df842302e2 0x545908154829b)) (q (w 0x298c2f44171801a 0x2c845ba487798a6 0x5340b8810310ee 0x11342db85f10402) (w 0x29dc26d855d0986 0x16bc272830306d2 0x85c60685991432 0x179c2f085b115ca))) (q (q (w 0x5364bb8bb705d2 0x32640b8c0dd087d 0x21dc11d86ce90ef 0x53400580110026) (w 0x16bc2d884e509b6 0x2edc2f38c0d1432 0x2b9417482170b32 0x15642d7414d92ee)) (q (w 0x15c20a6c2e9029a 0x1b3e2478d4d0e3e 0x362238fc5b71459 0x89436748b584f6) (w 0x28b62dc82ba8d9f 0x792531c4db1721 0x54c38ec5710e3a 0x894531868f091e))))) (q (q (q (q (w 0x2a5c10088b504b2 0x85c47e81990252 0x348451687c50116 0x4c007812b0e3e) (w 0x163454b8739002a 0x25dc0a685770952 0x536174821715ca 0x12bc2b884c3170d)) (q (w 0x123c0a988d51376 0xa7434786790cee 0x22c0ef819914c6 0x23f245ac22504b2) (w 0x1c7c69088b51876 0x4ac16982410586 0x4c0078129152e 0xb6c2cc8a19002a))) (q (q (w 0x30ca45ac14d05b2 0x3c09488b504f6 0x28640098739002a 0x53416c82db0b32) (w 0x16bc2ec8aac916b 0x53645a814d09ce 0x317245ac0cb12f5 0x208c3b0881f08aa)) (q (w 0x29de05b882b0f46 0x20125bac48f10d9 0x9b25c3c08b05c6 0x123c0a98d4d1492) (w 0x28b2524c22505c6 0xfac37a4a2d85a6 0xcdc0c184d906de 0x12cc27f85750ae2)))) (q (q (q (w 0x66452481e5095e 0x1bfc46a8937091e 0x9b433289e90cd2 0x19961718153044a) (w 0xf1a37ac2d3176d 0x63c0fc4a49810e 0x10ac6364bb38292 0x2052619c0b70196)) (q (w 0x2e2a61dc8050332 0x17f46164c5d8bfa 0x2a82636c0b70f06 0x353605b88b7133e) (w 0x36be34d84550fa5 0x28426d8c5fd119d 0x17c46ae4a118116 0xa40de81fa9abb))) (q (q (w 0x33b44044db38016 0x174c2b04ced902a 0x36fe00980169b6b 0x4c00a800f0d1d) (w 0x36d41744dc990f2 0x28442ce84ae9b6b 0x27a449286eb0ae2 0x54c0f286510ca6)) (q (w 0x21b40cc8225091e 0x21bc411880d10e6 0x3054423459d970e 0x36406e86031b22) (w 0xd5c25d827f0182 0x11240338149069e 0x1b0436688f703ca 0x2dc33c867b126e))))))) (q (q (q (q (q (q (w 0x21926e5c1990116 0x248c24285fd081a 0xc1432986571282 0x52425c8d9103ca) (w 0x9ec57680c101ba 0x372c152821d04fa 0x372e0cc808b016e 0x87432c873704f5)) (q (w 0x1edc2fe8adb0d02 0x22c05b8dcb08aa 0x2b2c3bc47378332 0x240408f87a90182) (w 0x250432c88f700ce 0x1edc2fe874d0d02 0x2dc39b80ef01f2 0x185434047378116))) (q (q (w 0x1ec42fe81530c2b 0x372e05b87b70f42 0x17bc1528225131d 0x2dc32889371256) (w 0x54c4474dcd8116 0x26e46a64dcf9032 0xb1c30587090452 0xd6c22382a1014a)) (q (w 0x24ac52382ed06aa 0x2b3c5f28adb0d9a 0x746e785fd11da 0x373447b81e50242) (w 0x2e446e5845501f2 0x2dc2a381990e6e 0x30b43c9401d8116 0x22543d985fd08aa)))) (q (q (q (w 0x5342df808b003a 0x8042db84910be2 0x16e405b83bf0432 0x29da00ecdb5042a) (w 0x2963b0881f076a 0x2ef41828c171041 0x309464c41218972 0x49441080dd11fe)) (q (w 0x271405281211052 0x1b4c54e86b90d8e 0x10dc2f682e3170e 0x3384120878318da) (w 0x20ac3e1881d105e 0x12440a6801d104e 0xefc10b82190b6e 0x36d410a85b9016e))) (q (q (w 0x2b6c0788c9c803b 0x11a410e82c7058a 0x12ec2ce8aed10da 0x23dc0f280690292) (w 0x22c2fe86810cb2 0x1da443987ab0332 0x21bc411883710d2 0x16dc248814d003a)) (q (w 0x2dc1df82190402 0x766da82150b72 0x7ac0f2803f1919 0x11a604588c886b7) (w 0x9d22cec18f03c9 0x1c26045809d0446 0x9f239bc0d302b1 0x26e612888c98236))))) (q (q (q (q (w 0x16b21b9c3d906e5 0x222a53bc4a9094a 0xe541c9830f06ae 0x26846c2815897cb) (w 0x306e60d8448985b 0x1a4a636c2251015 0xc9a22ec45d08b2 0x714295432782d6)) (q (w 0xee62aa85510772 0x14ae25d8d7909dd 0x323614482850c1d 0x13ea64ec45518b9) (w 0x114c2434d4d8dfe 0x372e03f81fa9b6b 0xc6a6e6c9650ddd 0x1ea218dc60d0d32))) (q (q (w 0xb0c530869988c2 0x246e561891a9ba3 0x2d626a7c1611a9d 0x74c64f4b598c3e) (w 0x30d43404dd39226 0x84c10787ce986b 0x375e26189c69bab 0x376606080ef12e9)) (q (w 0x36d62fb83c11b69 0x2dc1e084611715 0x37763d48ddb8bee 0x37726efca9908d1) (w 0x85443187670116 0x31f42b14ddd9042 0xeb41da8863108e 0x17e42308b8b1bb6)))) (q (q (q (w 0x22c05b87670f52 0x25da63ecddd1042 0xa46304ddd849e 0x378e04588c69bc3) (w 0x16226f2c455183d 0x3ec56d4de787d6 0x25fe045897e9bd3 0x8942344deb9532)) (q (w 0x37be6b38aa09bdb 0xe9a64ecc9d10b1 0x1ea2522c8ab148a 0xf0405b8865193a) (w 0x854431808b0ece 0x11543164c9d9042 0x359c6f588590cf6 0x2dc41082c30f52))) (q (q (w 0xba440588650bfa 0x17ec5ae462d993a 0x327605b86a296bb 0x179c28c85b10846) (w 0x1d9c3e782d90b1a 0x218c1008211041a 0xf045c54deb829a 0x22c22a8b8a9be3)) (q (w 0x217c0ab82749be7 0x63c3068c65018e 0x25fc14e80f501e2 0x10c422f8693044a) (w 0x2e2c4958925086a 0x20d4567874d119e 0xf0404587cd10b6 0x1f3c3d487890ece)))))) (q (q (q (q (q (w 0x17fc16182d905b6 0x2dc174814d10c6 0x219c3168deb1016 0x25fa6f5c82118fa) (w 0x37c43b34df58cf6 0x218c04580b70bfe 0x18b46f5844d029a 0x18b64108c7d10ce)) (q (w 0x12bc259833709b1 0x88c384846898fb 0x88e04586810cda 0x9b2384c5210995) (w 0x27e26f5c2890296 0x114c2e449f9840a 0xa740c88b2c9bef 0x10d421883bb0b96))) (q (q (w 0x2a845c5873d1256 0x13c44638acf1bb6 0x2dc045885b106a 0x29426fcc4610bf2) (w 0x1e22528c08b0332 0x21843b387a91bf2 0x89405b85f914a2 0x37e416487a89bf3)) (q (w 0x18b43f9880b1042 0x22c5154df990ce 0x37ee67388629457 0x51c2b88de70ae9) (w 0x183c3418de78e56 0x65c6f44dfd8c12 0x15ec04f83df0c16 0x2b3c4f485710aea)))) (q (q (q (w 0x37ea1efc68d0116 0x12c410084c3098a 0x1a3600d802303d6 0x22c0cc8a990541) (w 0xa1434689de9bd3 0x9b413a81970322 0x216c41a829d1bd6 0x8940a9808b0f9a)) (q (w 0x19b43758de910c2 0x1d34111892b0cb2 0x22c0a98acf0d02 0x1a365258a108447) (w 0x4cc0a3857d0ae1 0x3c43d446e38dc6 0x1a340a886e30c16 0xa746f581970322))) (q (q (w 0x19b4112897f14a2 0x2b3c340892b13d2 0x1f3442d88350446 0x1fcc40588210116) (w 0x17f405b8df90c5a 0x17fc6ef422390ca 0x2dc4058821044a 0x37e4111814d10c6)) (q (w 0x71c0c881e48447 0x2a6456d41c78116 0x2842525c08b0d1b 0x17f4340866d1632) (w 0xc5a6efc08b10ca 0xecc1de87050d0e 0x17fc25885550772 0x19c40618292862f))))) (q (q (q (q (w 0xc5c264863906b6 0x90c0a981eb0036 0x9d45258199114e 0x1bac38781c71422) (w 0x1d3446386590cda 0x53443185ff0d02 0x54c1128ddf0b32 0x22c3e6885b106a)) (q (w 0x18b43f9880b1042 0xb0c05b8df90b7e 0x2dc6ef42938446 0x1a3218bc8211016) (w 0xd6e2fe808b044a 0x15cc372857d0c1d 0x1b8c1ef809f028e 0xee60458acf13d2))) (q (q (w 0x182c1dc8b1915b9 0x6640cb81910dc6 0x5440a5822506b6 0x17f456789e9062e) (w 0x1f3442d883510ca 0x1fcc40588210116 0xc5e14980b70c5a 0x1e21adc6e51bcd)) (q (w 0x15541d983c10036 0x183c0c0818503d6 0x6640cb835b0c46 0x9b413a82431496) (w 0x27a43e6885b038e 0x1a043368659159e 0x17fc04588c70e1e 0x22c636868c80f3)))) (q (q (q (w 0x90c04f8a068303 0x15cc0a386e50c1a 0x6446fe82490ae2 0x52c0c08199032e) (w 0x19b4636807902a2 0x20d4567868113d2 0x208404587cd10b6 0x88c05b85bf1016)) (q (w 0x18b43f982930b32 0xc5c0a688630bfe 0x14bc2b140799bf2 0x64603888468303) (w 0x65e31f86c50871 0x71e0e781d90a29 0xa72111c64904fd 0x2c1469b42938332))) (q (q (w 0xc5e0b48c9104f6 0xd6e67182511a79 0x21621dcc48f0ae9 0x113455043bd88aa) (w 0x16c21efc5e31ace 0x2e8c2c684eb069a 0x15f603883928873 0x17ca114cb4f0451)) (q (w 0x93c13d462388f6 0x18e64ec85608c5b 0x192626d821515d9 0x27f2338c5790c89) (w 0x1adc406468d87b2 0x1b8e588889c8d8b 0x1a82372c3d90ae5 0xc1425f4045808a))))))))) (q (q (q (q (q (q (q (q (w 0x276616189c88e0b 0x292e4668cbd0909 0x2d3e17582ef081d 0x5240f181fd0141) (w 0x34ca0f1c20100ce 0x6c469d4c6d810a 0x34de03f8a429a67 0x18e229cc5390a29)) (q (w 0x7544894ddf89ce 0x2140ff4de783b6 0x377e10c8dde9bd3 0x29643b283b30ee5) (w 0x2ec40e78a9494b3 0xf5c5b94deb8be2 0x17c44b14df988c2 0x37ee27184be92c7))) (q (q (w 0x114c6fec3b51091 0x35aa6ffc4850912 0x38065c58aa1076a 0x16bc1fc834d087d) (w 0x114c35e4e038b62 0x2c6e2298b1a9c0b 0x9fa703c1490e09 0x4c6ab4e0982ba)) (q (w 0x382e4f486e49aaf 0x383625484a7176d 0x2512274c4e90605 0x6245c8494582a6) (w 0x1f6c22a82f29c1f 0x9ea708c7b3107e 0x258c0dd4e138316 0x233a4b1c5f10576)))) (q (q (q (w 0x29644674e158766 0x265616b89949c2f 0x3c009812904f5 0x386e231893e9c33) (w 0x17c470ec2ff0602 0x38862f88b1c9c3f 0x388e5d68467117d 0x38961d98c0f1759)) (q (w 0x389e44d845310e1 0x38a63bb84530ed1 0x121a196c32d0839 0x28c300441d889a) (w 0x1cc1c68449088a 0x26f41b9438d80ea 0x3e43d349bd92fe 0x12742d14e2b9092))) (q (q (w 0x100c2414e2d8942 0x1abc4918de5072a 0x115432886570d92 0x38be26d85b28807) (w 0x17142e48371165d 0x38c655b8aec965f 0x225443784291c21 0x4c55b82d49c23)) (q (w 0x3c00a8dbe9c67 0x38d612887389b7f 0x38626dccdb90b65 0x283444a4e198e72) (w 0x1161b58044941b 0x9d232ac65503d9 0x11ec42449db93b6 0x188630286209c6f))))) (q (q (q (q (w 0x3f6303863101f9 0x1f1c22346078146 0x11b444746318892 0x34760a98d1c9c73) (w 0x38ee428851b10a5 0x4c00780150d35 0x3c00a86949c7b 0x76c64f4e3f8026)) (q (w 0x114c4374e418ac2 0x7441054e43912e 0x27c2722c5f10a22 0xf6a4f8c30f091e) (w 0x1cc03a83af0762 0x1ce1cb8391088a 0x7b203ac21d0dc9 0x73c6ab43918cea))) (q (q (w 0x54c0684675831a 0x391e16d89dc8dcb 0x225c449814d1129 0x392e038876e9c93) (w 0x3936445846d0ee1 0x393e414846d0ec1 0x394616d82d9152d 0x196a729c5550ee5)) (q (w 0x34ba72ac2db05b2 0x226a72bc14105b2 0x224a72cc5ff0bf2 0x1e7272dc82d0332) (w 0xbec17f84a5078e 0x386600a8e189cbb 0x9fa20ec41d0bc9 0x6644834e5f8312)))) (q (q (q (w 0x39860388766920f 0x1d9a731c4611759 0x218c3d488671bb6 0x387c71a85e09bb7) (w 0x1ec2732c5f10a5e 0xf0446749d193a2 0x39a60c68d429ccf 0xba2735c18d1145)) (q (w 0x380c2f14e6d842e 0x2dee00a8b7a9cdf 0x38fa738c52f17e5 0x10dc42a4e3f9102) (w 0x21ac5bd4e738f0e 0x39d621b882e96f7 0x10760ec8a590839 0xed43ba84370ea9))) (q (q (w 0x39de24284871ce6 0x277616d85f113b9 0xba408d82010445 0x277452c84888447) (w 0x107417449dd9ace 0x17c416d89dd029a 0x38f220ec47b08f2 0x12142268455127e)) (q (w 0x342c5bd87cf0856 0x11e42f888cd083a 0x9440a683de883b 0xba408d827d179a) (w 0x77c2f8841d05b2 0xdf429c43df88f2 0xffc2158463014a 0x17942f088210f06)))))) (q (q (q (q (q (w 0x45c0ec81cf1bd6 0x11e42f882db05d2 0x28b220ec08b08f6 0x383455b85399aae) (w 0x22c20e824105a6 0x5346b380a4883b 0x9f45e6822b1cca 0x50416c82e90236)) (q (w 0x11e40ef808b083a 0x46c72f441d88f6 0x2a6414f49dd85d2 0x11547004a999042) (w 0x11e471b87a70eca 0x371c61c4e0188f6 0x233473b8489076a 0x385a700c47b1c02))) (q (q (w 0x380623d8e01029a 0x38042118db91acd 0xf7c09e89dd05a6 0xa4441443df88f2) (w 0x1c42158987061e 0x1d8440f88210f06 0x107409e89dd05a6 0x11ec23c83df0116)) (q (w 0x10763b68dbe87bf 0x1f3a6dfc11b04fd 0x2272700cd9d08ee 0x39da70bc799086e) (w 0x39d43c148cd919a 0x1e9c23088569c6f 0x12142298b289cbf 0x94470c4e658912)))) (q (q (q (w 0x16cc4d782170c92 0x114c70b46498b62 0x10ac4334e759cee 0x39d47324e798f32) (w 0x1de473187949ccb 0x218c65e8bac9cc7 0x398e73c8e630856 0xd6a735c13d1cd5)) (q (w 0x4ec6ef4e759976 0xecc45c4ddf827e 0x39ee24284871ce6 0x225273eccbd1bdd) (w 0x39fe3ba889912fa 0x92e44c824b1129 0xbf416e81d519a5 0xd34454843f049e))) (q (q (w 0x14642d885af0396 0xb0c2e485cb0aee 0x3a06215879099a7 0x1924174873f19a5) (w 0x77c52584231cf2 0x192665e847b08f2 0x19245008ab71191 0x32f423c8def135e)) (q (w 0x212403887688c93 0x3a0e71d88568e7f 0x8040388a591ca5 0x172416182e90446) (w 0x1b5432c8715129a 0x398c2bb86df0db2 0x35ac73c85b10986 0x11e452584231b22))))) (q (q (q (q (w 0x88e23d8649197a 0x46c08b8deb1975 0x11e41118dee8c93 0x34f413f4223997a) (w 0x4f46ef811b0c92 0xb746f78e53827e 0x88c09e813b13ba 0x1f12111c479197a)) (q (w 0x16402b81c71b86 0x79c04a834f031e 0x5b41da80710726 0x2943b08e4f0292) (w 0x47408b820104fe 0x1662f882e90236 0x10ac23d881f135e 0x71e23c88210f06))) (q (q (w 0x391427584b513cd 0x16c42d7882b069a 0x20b42bb85190a36 0xb0c66986450b9a) (w 0x18ac4c1894d038e 0x1b7c36986d50cb2 0x20843d1842b090a 0x22c0ef88310f06)) (q (w 0x88c65e847b08f2 0x37ac5c68172838f 0x46c08b864904fe 0x71e0ef81c7135e) (w 0x11ec40f882700b1 0x359c4ec84791042 0x1b7c315865908f2 0x1b544a686d31306)))) (q (q (q (w 0x208c41884530bda 0x88c045882f0f06 0x2c2c72e4059838e 0x1ce454b82ff094e) (w 0x9f46f5821b0456 0x17c4174811b022e 0xf5c43849d988f6 0x21cc3d588750fa2)) (q (w 0x336442743d7906e 0x1e1c42a876510a6 0x1dd471c886499a7 0x1640ef89d899b3) (w 0x196c65e8d2c93b3 0xb3c16887e91a16 0x71c02c89d90586 0x4f416e40598446))) (q (q (w 0x2a9403941c78276 0x221c43a886710ae 0x14641a785cb0fce 0x1ce64f85610a2e) (w 0x276642b8e3b0b95 0x39345f286e11c95 0x218c6e888608dc3 0x38b41eb86e110ce)) (q (w 0x29641a989d919b2 0x62c153849500e6 0x46c324827f04fa 0x4fc09d85f105ce) (w 0x1b4c36389830586 0x1b5c45d86d5129a 0x394c6b38cbd090a 0x277423c847b038e))))))) (q (q (q (q (q (q (w 0x172202cc22300b2 0x1ce433886507a2 0x296202cc3df00b1 0x163c21f41c7842e) (w 0xf7e50c87388447 0x82a324c1411c8d 0x381443846e18a5e 0xa4424a4aa59136)) (q (w 0xc45354be5827a 0x37fa66cc27f0842 0x39947148875198e 0x12dc2104dff9cee) (w 0x38e615188a29c0b 0x2184723c1990c29 0x66444b4e4b9042 0xc8446d4e4d9062))) (q (q (w 0x12ac1918a2717fe 0x23fc5b08c988643 0xc464c48db84fe 0xa423a0c74104fe) (w 0x28047184291827a 0x8ac46048ff935e 0xbe41a68b9e9183 0x2d8611588a309d6)) (q (w 0x34244624b9f95da 0x23163ba88d30ee6 0x4f40b28c630be5 0x318a5ffc21905d2) (w 0xed46724c998316 0xc8c20f4ce58da6 0x393e16d8e6c9c63 0x2b4e009800f15a5)))) (q (q (q (w 0x724ebc8c713ad 0x9442f185e70ab2 0x34ba72ec2d905d2 0xb6c5e84bc7978e) (w 0x10841a2844097a3 0x13144eb44418836 0x3a1619188e09cc7 0x2d466b822107c9)) (q (w 0x2bb400682388443 0x163459b818b02e6 0x208a66bc5b30b62 0x7242ca4e8799c2) (w 0x137c64f41c9947a 0x28f609d82190b2b 0x2a6a744cddf11fd 0x86a54dc02f082a))) (q (q (w 0x94c1744e8b83b2 0x37c43ba4e8d979a 0x2cda6f8c8990dc6 0x28a2747c9af1a7a) (w 0x36dc59b4a29898a 0x146c6a04db795da 0x35063bb87710ee6 0x2c3e4498b0f1411)) (q (w 0x1d2a748c2051825 0x63425d4e938a36 0x11845a94e9582ca 0x24b434a869b0d3e) (w 0x38f63d78e3c9d2f 0x233c46283c11c4d 0x389e463872f1542 0x166471384291bb5))))) (q (q (q (q (w 0x3a664698a6e9bb7 0x2c62981030821 0x294c28089109d37 0x37421f834b068a) (w 0x136c0e58e3907f6 0x305449a4a539c5e 0x24d620683050756 0x1642f98a531cf9)) (q (w 0x107c1f98ae29d3b 0x23341f9c323157e 0x32f474e80dd04fa 0x233602c85f314a6) (w 0x183c5ac86f706e9 0xa3c14682cd0b8a 0x27ec322894d1176 0x17b42bc86d50dae))) (q (q (w 0x20c43d1882f1c6e 0x22c3c187c3104a 0x13c465e8a53119a 0x1642f984ab0a8e) (w 0xfec20a843e851b 0x24445bf8e3906eb 0x124471784db0396 0x17cc14685bc8def)) (q (w 0x236c66c428d80b2 0x207a466c0dd0442 0x208c410846d0da2 0x292c04587611052) (w 0x12143698983119a 0x16c42d784230aba 0x93c4d38cbd05d2 0x377c6db8aed153a)))) (q (q (q (w 0x1b4602c828d03be 0x36dc0b98a9d1d35 0x233606e827f0802 0x20bc41089c50d19) (w 0x22c36988311046 0x23346b38e7d090a 0x22a465e821d1416 0xa3402c81df0da2)) (q (w 0x2ca42308c38851b 0x1b4655088cf0d1b 0x39dc70b84611989 0x233646386d30da2) (w 0x294e3ca842b10c5 0x2b8e3ab83c10f69 0x296266cca6110e1 0x218273ec3ad0752))) (q (q (w 0x10ac4104d759aea 0x399c44d4e9b8f06 0x10ac3d44e678eee 0x8847024e9d8ef2) (w 0x37413e827f1c72 0x3816215878a8443 0x9f410e872d1532 0x248c2438e7d0232)) (q (w 0x17243a287430c32 0x12dc74e8e9b0592 0x16c42bb8e8d166e 0x292c2118e791b22) (w 0x77c14680590442 0xfcc4664221997a 0x16411080dd04fa 0x88665e82211bde)))))) (q (q (q (q (q (w 0x22a45e6824f05d1 0x28a43aa43f39d1e 0x22dc45c8715086e 0xfcc71385ef1be2) (w 0x88614681df0442 0xfce4518e8d0b5d 0x1f0c4178e371bf1 0xfcc045881d104a)) (q (w 0x1b6438a85550986 0x11841e0820516e6 0x20c43b087a3105a 0x226a3a2c1df0116) (w 0x882454c7771d22 0x2b8a110c28d0e8a 0xa3655088cf08c2 0x1d162e485791cfd))) (q (q (w 0x233644d8dc51151 0x17a2146c28d1ccd 0x27ea2f4cd5b02da 0x20c441787a30af2) (w 0x21ca514c08b0f06 0x20bc44e87b7163e 0x3a245af86f69497 0x5dc35e87d28def)) (q (w 0x21520bbc0d30182 0x1d9a54cc77500e2 0x64639f86bd0322 0x182c1ee80f31589) (w 0x2aa403682cd0266 0x216c432885900e6 0x1ea443387cd106a 0xe2449a87890ece)))) (q (q (q (w 0x63c02a81e70322 0xba415c81490402 0x8f411582cf04f6 0x1ae436f862f0cb2) (w 0x121436a894d0da6 0xe408980d30182 0x1bdc6b380d902ee 0x77c02c8221197a)) (q (w 0x196c5658b7a80e7 0x1cc39fcd0b0f9e 0x1b4c35c8bff0182 0x77c37b8d67090a) (w 0x8845008059197a 0x2174444807480e7 0x1cc65d827d10d6 0x121436989c51402))) (q (q (w 0x32f40ef86f71ace 0x47a039c22100b2 0xad408f407580fa 0x1f360b689650502) (w 0x9f465d8231141d 0x1cc42ec0dd1402 0x77c02c82210dee 0x1f24092884880e7)) (q (w 0x266418788510f0e 0x24d657a840d169e 0x218442c8cb3108d 0x64449a87670f52) (w 0x1b4c4e286c70d72 0x37413e4191890a 0x283e2db8bd0926b 0xa8214fc08b053d))))) (q (q (q (q (w 0x22c15242a18116 0xa76045829c854b 0x18ea31ec08b0c79 0x22c172463b8116) (w 0x1cb6045872c85cb 0x315247bc08b11ed 0x16ec6554acb88f6 0x28ee23a8a3a97a3)) (q (w 0x379262ac47319d5 0x5343244cab88d6 0x22f605688bc8c93 0x286a666c13d1999) (w 0x11ac6da4a1b8bf2 0x1b862db86e099d7 0x3a126dac14d1bbd 0x36f44d24dc588ee))) (q (q (w 0x7362dc81cc934b 0x70a5d4c1231751 0x127c59641c38246 0x306e0458c1a965b) (w 0x25125acc49f16b1 0x127c114494585c6 0x2b6e0458ada8453 0x304a461c5fd1185)) (q (w 0x17e458d4c138bfe 0x30d60458c349637 0x276a35ec46b0d79 0x22c58f49db85c6) (w 0x33060458cc0963f 0xd6a69ec9af1a79 0x17e4550435b935e 0x18e66de86389bbf)))) (q (q (q (w 0x100a1c6c4730719 0x21a41eb440388ea 0xc8623b832087af 0x281a092c08b0249) (w 0x17e46fb44758116 0x35262398d48940f 0x3892149c08b0525 0x4f46dc4de58bfe)) (q (w 0x11c62388d6e9b73 0x2c6a3a7c5f70e9d 0x17c43e6446b88d6 0x11ce23986308f9b) (w 0x1cfa318c0590be5 0xba415c82190456 0x384c4d2473f9402 0x1cfc17382ab193e))) (q (q (w 0x1ae402a83610a86 0x12140c886d30c06 0x16ec65e81771542 0xa5412c8a010c62) (w 0x88437b8d6700e6 0x46406081df00b2 0xe4a0c8c0d90226 0xed451d46f7876a)) (q (w 0xaec25387388e7f 0xf2a58dc9ad0a22 0x8640b942f985f2 0xaac08f82e918a6) (w 0xf2e13f827d056a 0x1cc0c88d6f8c62 0x6460ef80590442 0x1cc0c880dd1add)))))))) (q (q (q (q (q (q (w 0x1ce0ef80590442 0x341c208842b02ed 0x2a94431417781b2 0x38f428d8a1a8323) (w 0x348471f87e914f2 0x2a9606c8daa8823 0x2c3e44c8b0f1119 0x92e3ba83c10495)) (q (w 0x222a462c3c11189 0x23145378555098a 0x494449424b8496 0x21043ef8863111a) (w 0xba4100824b0f2a 0x253445d87450586 0x1ae436389c50e2a 0x1b6436a86d707ae))) (q (q (w 0x1214466828d0da6 0xba2125ccbd1ace 0x4f4735818b18c6 0x96412583f3173e) (w 0x18c42dd81df00e6 0x594208424b8442 0x16ec16882cf18c6 0xc141ca8e828823)) (q (w 0x15542a984c30972 0x224c58488528e8b 0x231652c87450ee6 0x231403e8e970d39) (w 0xae413b811f00ce 0x13bc0e7816d1952 0xba41008e950436 0x260c38a894d0822)))) (q (q (q (w 0x1b4c36c86d507ae 0x12446b38485051a 0x1dc20b6ccbd0b76 0x3a442a8828d8a36) (w 0x22a436c87150322 0xf041464191890a 0xf5e2aa8551051b 0x2534243828d0b89)) (q (w 0xf5c38c87111246 0x39e452985b10aee 0x1cc2dd81910846 0x4a0c8c221197a) (w 0x8045d882e9059e 0x30408c81770322 0x124457c8d87197a 0x5b41f984c30b76))) (q (q (w 0x1cc02c82210496 0x23120bbc1df0c62 0xf5c438869500fa 0x19644c1871503d6) (w 0x22a436f86d30db2 0x1d6a0c8c067090a 0x165c6b582fd136e 0x108c52985b11bca)) (q (w 0x12dc5d882010322 0x32ec11582310292 0x47c13e827f0f9a 0x361c1f984c302ee) (w 0x1cc2dd849102da 0x18c465e81df00b2 0x9f20b6c24b0442 0x18c40b68113056a))))) (q (q (q (q (w 0x305c41a416d8442 0x4c2f4417785d6 0x5cc3a288528323 0xc141008189072a) (w 0x17cc1558a7f05d2 0x1b4c36c89830e2a 0x1f452c80670922 0x9f41188c530252)) (q (w 0x37fc48080dd04fe 0x2404629812900fa 0x37413e823104fe 0xa3606e8cf08497) (w 0x2e0c28a8d030a89 0x134027824b0b76 0xa344808c530252 0x37413f827d0462))) (q (q (w 0x17cc25b8a7e8497 0x8c412583f31a7a 0x37413e827f0456 0x1cc110805903be) (w 0x16e4318407382da 0x11543ab416d80e6 0x74c6ab42218ed2 0x2b8c1e08dc68497)) (q (w 0xa3655088cf11d6 0x30f21ebc7390a71 0x369c12043f381f2 0x10465bd87cf1c7a) (w 0x20844118d990149 0x121455086d30116 0x14e64e887b2814b 0x14e422a89d510d9)))) (q (q (q (w 0x1ae409088228a73 0x1b4c04583c9199e 0x12442428aa1014a 0xecc0cc8e108243) (w 0x22c46786151c96 0x12ac09088eb1d0e 0x2cdc0a481891b6e 0x48610081df179a)) (q (w 0xea40f585a31531 0x4640a486591176 0x15dc340874d096e 0x22c576827d04f6) (w 0x11347438e5d0bce 0x130c2ac855d014a 0x393c10c801d0822 0x1640ef86310242))) (q (q (w 0xba41008d6702da 0x1a8c3b040a580e6 0x22c1464121905a 0x1641c580a4896f) (w 0x131460940a580e6 0x20bc3b082050a8b 0xa442f4c82d1052 0x18c614684110116)) (q (w 0x1ae436389c50249 0x208c74385ed0da6 0x20a43e1882f0f06 0x22c4158821103a) (w 0x146429c41259ace 0x3a1c52383ad0ac6 0x4945508acf119e 0x12445648d6704b2)))))) (q (q (q (q (q (w 0xb6416d863105ce 0x1cc0b68d67014a 0xb646b3816d0822 0x29603980a505b6) (w 0xe2a208c4b70bd1 0x158a29cc07300b2 0x14e405245e98a7a 0x15bc1ec8822814b)) (q (w 0x23bc24786d3138a 0x208441687611052 0x15dc21184b71056 0xa4459b8ce319ae) (w 0x64229cc14d027a 0x13dc0f341919b86 0x2e6c40f80710726 0x16bc2d9858b087e))) (q (q (w 0x1b4c26186591306 0x23bc1e08e910dbe 0x20ac41687610242 0x5240a68491096e) (w 0xb6c1748201166e 0x5b429c8db70322 0x1cc05289af03be 0x22c7238d748243)) (q (w 0xba410081211d36 0x36dc0a4819105b6 0x29429c89af166e 0x4860ef807302da) (w 0x5b616c8bcd05d1 0x77c0b6838b0241 0x1cc052814d00b2 0x4860e781ba814b)))) (q (q (q (w 0x164039895d0821 0x2d455f8d0083cf 0x104611c80110162 0x3740f38b93126a) (w 0x1cc052895d02da 0x39ea0f3c1df00b2 0x331c22a8cab124e 0x106c1e787410646)) (q (w 0x108c6628e37083e 0x2944ae80dd03ce 0x79e0ef805900e6 0x17ca1f7cdbb07dd) (w 0x25741f784b7803a 0x1cc05280dd03ce 0x343420f44f780b2 0x64472e84971a06))) (q (q (w 0x9f4727827f1b86 0x742528bff01ba 0x1640f384f70be6 0xba20c8c0a500e6) (w 0x36dc0c485f30b9e 0x8e4006841119c6 0x37413f827d12ba 0x77c0c8814d02da)) (q (w 0x166052807300b2 0x29636489e909e5 0x11c20c8c1490975 0x22c3ec41e7891e) (w 0x104607c87b88473 0x13ce41184570f45 0x20bc1ec8239183d 0x1edc44e88731622))))) (q (w 0xb44167865a8473 0x14e65a7883489ef 0x1bba2f6c1db06a5 0x3c00980150252) (w 0x2b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,571997215260455925765106925736),(11,80273610948624),(14,139105067213032),(18,127242025229758921382625287),(34,262473514573408822846990909467),(35,124824321182498850242396171),(37,792729753094414482),(44,100613904646191),(46,16616688715103144019930474951534026758),(57,1135007720002011183),(58,999912927065718923),(60,117660227911766),(69,516155),(70,138554572652590),(72,386607293668238145668766643469147292467217),(80,95663820357678),(82,8458081755156015613655483637522514),(91,95),(104,1612347497450889254),(126,163425615864559321056148537350),(132,1058449279075877039),(134,3166841946425577600608726120151796729356886022),(136,4464634533976249663513),(144,1053939631262097546),(146,74962034928279079424090166),(148,91819019944070),(149,94018043199622),(150,98416089710726),(151,124804368777350),(153,14905419600110310195234),(154,92918531571846),(155,95117554827398),(156,99515601338502),(163,194620672491619),(166,16980582641),(170,100617462005907),(172,100617059188874),(173,10847144907794660253702),(182,139104328523950),(183,819750800968704134),(184,977397680795213975),(185,1035923583082487942),(186,1035927981128999046),(187,1540348726412509251),(191,7302553858654636807934968194465862),(192,1139543212648169648),(195,837770148085899433),(200,127558852821031),(203,2434136767347830231678982132613144),(205,2170465435547780508135207559380998),(207,10994520702001000833034),(208,10994736881380318609451),(209,12483518599),(219,837765199746654346),(220,1053944579064430763),(221,1053937981860438154),(222,1053944578930204810),(225,247606446115881703097323814922),(227,113261577347153),(228,9150688564528863936662),(229,136905574195431),(230,76473192009122789901680778),(241,423372453121941519),(243,32342566113846465032241174),(261,75566571647587284057178284),(272,761872),(273,9187582049927437025461),(276,307042983687456028022492430370),(281,851282596369686674),(282,102266796671155),(283,100067639189650),(284,76171477058522105433014359),(285,102266796662930),(288,837768498281513018),(290,824254949210833034),(293,1067478468093370536),(294,1080983221943541960),(298,1612416766616059942),(326,1080934285622050878),(328,127006076756137),(329,11585037196439035723823),(331,82209907568657337390530567),(332,8191291231260732743815),(333,114852675792881974936043603),(334,1414163272303001642),(335,1414163272303001626),(336,1414163272302936090),(337,1121523862846480534),(338,1414162721943142426),(362,1139513522210095258),(367,1002755310541218761608228102150),(368,1589820702147141654),(370,213859239903278),(377,21269798120544217709298349939899252770),(378,14794739153262386675778),(380,14295900366),(390,36573843321928873058443281),(394,13355924648408021327914),(395,127005875372207),(396,6937391252185562137352696987500616),(397,2069018727022511956627962493747206),(400,9150666051479267893455),(403,1040455772629491847),(406,569517707998579937309006938246),(414,1139548161054507196),(416,130567825837508035028238344),(417,122060220801225),(421,16711819465),(425,76171551088751611135492266),(429,9298280541413661106343),(430,38690238458673799111573564),(438,1630361895557636173),(441,13651113082135461191735),(442,1103501219140788375),(443,20771479616327189820265293140361281570),(444,128452353245149422426865676),(453,16980467934),(454,64640729236572871077548868048787881999),(456,11621728015455256625166),(464,117659959222411),(476,1666390692912054322),(478,117653986000925),(479,102266259095598),(484,16107839694),(485,621518745988394855247425945750),(488,1135024761962668118),(491,9335079424828491792552),(493,2028466291749516060052333485178886),(495,810746350761476216),(503,614088687901043359733045977238),(504,127243722573444371188432916),(505,4722776358819750961181),(506,16443482301),(513,750219170079430479632914423822),(520,1134975281925677083),(526,98967590600720),(540,9335174029561080225960),(544,9150584977888942637206),(557,999901381925126279),(558,15053106169082238533698),(562,2064605),(563,3023201),(564,4722789854223926706202),(565,563013731203137596),(566,12322888959833657434129),(567,508957341333971006),(568,3615971714397513334806),(569,7017961338679986557122570189225990),(570,1396148323836420118),(576,564555066033151200969620537478),(581,69521425950599287017750671),(584,1917155),(585,56523739179593322934091839),(586,1884387),(587,136355079839911),(603,139104396050654),(613,2454431560583041301546289728946210),(614,1053937981860438171),(616,1026919682966675598),(618,36574175471425633116168209),(619,13282196222757367775272),(620,13282196226605859799080),(624,1121523315976626377),(628,9187528012779088347305),(629,1080992019110232232),(630,1117020816129196200),(631,9150666051479267508390),(633,102262970753082),(635,1116996623987441784),(654,100617260753031),(660,128658364219558),(661,74962256293718159898493070),(662,968389382498336903),(668,1540348726613663766),(671,1135039063399415980),(672,1080994218401956012),(673,1135037413930401964),(674,36574175471425635465166865),(702,100948774286038799349047313),(705,5111781311226231937892171847663784),(708,13724936103172250435636),(713,626472622134709627167821955244),(714,76171219020334484220641449),(715,138554908508340),(718,11142603570144931602470),(739,309521583996834513704880406566),(742,4612172455569883889693),(756,1139543210835968173),(758,623997346519062210572633743530),(759,233105055793214),(768,14351864145614343323654),(769,69521425946094037854437510),(770,14499438098204019736582),(771,205517995937372217347250667526),(772,14315123789751604543522),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,138554908549300),(777,76171219020329538498928782),(778,38689094494803559316799526),(779,12654745688531666354198),(780,3547451),(781,8412566580757278351528),(782,14499591230488700059682),(783,14647165183078376472610),(784,9998432544218889142278),(785,2048207),(786,279798327856941718981478326286),(787,3481873),(788,3514641),(789,3547409),(790,103916131229862),(791,3547417),(793,3416349),(794,3514653),(795,3547421),(796,9298280541963551113388),(797,219906553856046),(798,222105577111598),(799,14499591248083033849922),(800,1135044010866057396),(801,229255959691314),(802,4612208484366902853661),(804,139105000104109),(806,163425616307353245215308726278),(807,3350827),(810,38689094494803009225408526),(812,3547439),(813,1116991675178483832),(814,8191327264457341853834),(815,9187577558970112794791),(816,128106460790951),(817,1914089222441615402),(818,19940691831599649017217128282678812719),(819,113813011087535),(822,3547447),(823,12282282119),(824,4612231002365039706141),(825,3383611),(826,1049464069583937707),(830,100063142092854),(831,126034796753829742013726740),(832,237503102304318),(833,3187043),(834,80273610948675),(835,3187015),(836,2028448957264014187361744988487686),(837,14647165200672710262850),(838,138552290287697),(839,1035908187906162790),(840,4464634540575400067152),(841,15052993570294320398402),(842,1080944184179867760),(843,247614002861602096447494873094),(844,117656133541974),(845,80273610948636),(846,1116972981198831736),(847,1053922586415644778),(848,262473514573395310948597170186),(850,130307833077937),(851,3023183),(853,2810191),(854,3481935),(855,3514703),(856,3187027),(857,4169378540207890579470),(858,619042866131243591819385503887),(859,68725584363582),(860,3383639),(862,4722780864069048655894),(864,3514711),(866,819723857564254262),(867,3383643),(868,3416411),(870,3514715),(871,35062833747485956266975279),(872,9298086825047905468478),(877,4722762843622621134918),(878,109412615340170),(880,76473450479738993033724076),(881,138555109081181),(882,13208350699117684908079),(883,80273610948632),(884,1121528813870399654),(885,3449191),(886,3122240455364105195389349438561857214248787978),(887,8523413693231168536710),(890,139104597409979),(891,12322848423038628798478),(892,3383659),(893,2973999),(895,3481963),(898,127558852329543),(899,124806315163787),(900,170161290244953076288807293888605725229090),(901,71032878404550149320851595),(902,2842959),(905,113811735830666),(906,3481969),(907,5111781311226121239412233716981960),(909,227056936566834),(910,287231710084410253704163573798),(911,1139543212648317098),(916,13761568335255637671942),(918,11585118278274758623261),(920,38690090862203211298308152),(921,136904768463029),(923,100617059229834),(924,1026919683100868776),(925,1085489020191482032),(927,12322888959833657188366),(931,38689574245281106435366974),(932,75566497644411818020651146),(933,38690238436163497690366014),(934,230906032537662),(935,37783101309054662612598832),(936,38689426666823268199686206),(937,316949224343168704206558650393),(941,8634076139976448901318),(958,14564352146),(974,9298244509318241714380),(990,783706608773414958),(992,819735405792378934),(994,837749804301860922),(995,247615513981987629636415406086),(997,927821796849270862),(999,963869287847886934),(1001,80273610948698),(1006,31133086873890276648337425),(1008,262474119589653374185372729350),(1010,1053937981860438159),(1012,1135006073687965820),(1070,74962293187204110978867383),(1083,4665491538897382027522151778762886),(1092,138555109974133),(1103,1504246261309063238),(1104,1504264403250921542),(1105,138555177107636),(1106,196819561537571),(1107,1540145),(1109,999912930287362190),(1110,999917878962176071),(1111,3383655),(1112,153521189446297461233054695446),(1113,2941231),(1114,215419702899913913437641719833),(1115,136354877718617),(1116,136355548889177),(1117,3449209),(1118,6936818040514165268627),(1119,1657386792527921231),(1120,9224425981984200106158),(1121,4464634535077439209528),(1123,227057741840446),(1124,14966775986),(1125,38690090862203211029659704),(1127,576512435256164414),(1128,118207634554970),(1129,131956831207505),(1130,3481959),(1131,38689574294822350798438438),(1132,36574286196931022201487422),(1133,4665503917089107316127303529054354),(1134,972895730972352647),(1135,1026940026280878283),(1136,68916963049800271264268430),(1137,1058448728581857422),(1138,37783101309060161110409278),(1139,1058448728514674830),(1140,91277699689437103546294314),(1141,16107044957),(1142,235304079048766),(1143,1585329197550338065),(1144,113811266068646),(1145,127007553347719),(1146,8855198355534348337206),(1147,11142315338119512449038),(1148,1139543212648267963),(1149,14362288217),(1150,810743601982406702),(1151,75264524637584925044097192),(1152,118209782169742),(1153,139104060407995),(1154,9261202387537900388491),(1155,264937908971150434294726705166),(1156,132506722082992),(1157,999917328803635350),(1158,29922832695026112912244742),(1159,9224435015571264102539),(1160,1121528813870399686),(1161,1121528814205984944),(1162,8523422700980246069390),(1163,9335178533710799323338),(1164,13023977845517972111420),(1165,549710062648836089724047245398),(1166,819733752497750062),(1167,70729023460506727251017897),(1168,38690238436163497958539314),(1169,3514721),(1170,3449143),(1171,2892123),(1172,2842939),(1173,3416379),(1174,1134987379708313724),(1175,37783396461446397820117017),(1176,499761),(1177,78621121822766),(1178,14429905074),(1179,3481903),(1180,72846267097939447437975686),(1181,132502963167313),(1182,3383607),(1183,139105000005852),(1184,3449175),(1185,100617260769449),(1186,38689426680315922522431502),(1187,792729753295634571),(1188,257522660594037599815785037846),(1189,2892119),(1190,3416445),(1191,7896057741189812011054),(1192,7933036814229268979851),(1193,1135006074023149614),(1194,113811266068650),(1195,14315123807345938333762),(1196,139105000005820),(1197,8228094636420488282251),(1198,16980361403),(1199,137451504287917),(1200,1139548157229023386),(1201,70730388542092227409985708),(1202,127008760782983),(1203,139100771664026),(1204,78624410157102),(1205,37783396497475194839080985),(1206,102814740168794),(1207,1058448728581857446),(1208,999895334879674507),(1209,999901933358727307),(1210,113811198787734),(1211,16174776495),(1212,2580791),(1213,18136064257745605194104854),(1214,37783101309053563637825553),(1215,1414163272303042586),(1216,9335169523759611076788),(1217,3383631),(1218,2892111),(1219,3246982779830578323470),(1220,2842967),(1221,3394610785512998879258),(1222,1135004421198839854),(1223,136351656714294),(1224,2941271),(1225,16980025520),(1226,9335178533709792370861),(1227,1040432130981970062),(1228,126450683011155),(1229,842269348726947979),(1230,1666395640378908759),(1231,136354877939814),(1232,102816149790859),(1233,8523413684433464967302),(1234,9150670557827942449320),(1235,134702658117778),(1236,100617059377294),(1237,16644964481),(1238,1126002723462226090),(1239,2040037),(1240,102816619348115),(1241,132505715417264),(1242,8855437073808765796494),(1243,16107872465),(1244,134705141178549),(1245,3449203),(1246,35062206468091818094813210),(1247,173180866805810),(1248,70730351734178520023285898),(1249,8634076139426088599690),(1250,3383667),(1251,132506721845357),(1252,1711436585998450748),(1253,9335079418780842295464),(1254,1035927975893524519),(1255,2454458798287105712296378656768048),(1257,4464634533977390506009),(1259,38690090808160015501213752),(1260,7707939643711617773674649356976188),(1261,16624574905800796888285198),(1262,122608164462761),(1263,2028404384168011861222355525255174),(1264,1049465171377447046),(1265,1693419988129865753),(1266,8892375592454631850127),(1267,103916332572838),(1268,3416435),(1269,227061164572770),(1270,91277847263391892178780174),(1271,3039591),(1272,32342566095828767451004966),(1273,14020376746725965987948),(1274,1035947225669755014),(1275,2941243),(1276,309519165923766788923020664849),(1277,37783396497475194570645529),(1278,1666400589724663858),(1279,18740564079058214757646358),(1280,16174768301),(1281,8633913992245169733770),(1282,85837127803408787347546131),(1283,1711436585662898236),(1284,1666395640982986802),(1285,138554639859881),(1286,9150639005139001606187),(1287,139104597401773),(1288,1396148323836420134),(1289,1121528814205796553),(1290,1000293334364073782189368819741),(1291,13208332681418425950255),(1292,1876088),(1293,1711436585663037469),(1294,968391031765778567),(1295,1126029114626760843),(1296,1085497266394464432),(1297,1126029114626662539),(1298,13023977843318680387640),(1299,125908511481958),(1300,1135043458021974072),(1301,18136064262251954405949466),(1302,139100771729578),(1303,1139548159443116093),(1304,13577380161131920097297),(1305,1126029114627170474),(1306,1139543212648267957),(1307,66526493745207),(1308,1666385743700254775),(1309,12322888959833724805134),(1310,1135039612953878697),(1311,1139548160517701813),(1312,103915594293390),(1313,96218677321870),(1314,8855437076007789084814),(1315,3416427),(1316,941364485729673359),(1317,63145348291008883589174855854344355902),(1318,968367938263400582),(1319,626473224678613060278873997360),(1320,38689574254271261716135983),(1321,131955757547609),(1322,1044962122311188519),(1323,111225898279992691517685777),(1324,16107814993),(1325,1135020363916157006),(1326,113809252540462),(1327,1139548161054572731),(1328,14020088508102268911676),(1329,75264524642109965081100456),(1330,113810661916807),(1331,1062978720112394410),(1332,508966138500808783),(1333,69521425950599287017750662),(1334,12987084357369613451293),(1335,13577366650333239574576),(1336,13577366650333306880080),(1337,1040449725315760270),(1338,999917328870465671),(1339,16711983320),(1340,9298276004824792498293),(1341,114363102478511),(1342,1504264403250921486),(1343,1130521717258764434),(1344,74962293209726508034818248),(1345,1558314196654440474),(1346,1026940026280837319),(1347,3357667750071486357530),(1348,113643749973274491781316633),(1349,67103352950441144355512523),(1350,874060931337305936670510252112),(1351,9224218816400803971211),(1352,8191322725120096723079),(1353,16712106089),(1354,1126002722791047322),(1355,124806650757288),(1356,1117005965338992655),(1357,119310837670039),(1358,12282405011),(1359,4612231005665252327480),(1360,576512435524665406),(1361,38689094629935189986885658),(1362,100616790794378),(1363,562999986703908926),(1364,84629271881429188815798289),(1365,2028466290842674116885172300431366),(1366,132506990739625),(1367,100949106390483070995275783),(1368,13356005721448725102666),(1369,1121528813870252208),(1370,4722762847470978908182),(1371,8412557571359201657000),(1372,71032804635589902595661994),(1373,1126034609567867050),(1374,36574175471425634928361497),(1375,1040449725517127830),(1376,118207835979918),(1377,999913480378343563),(1378,4722780864069048614938),(1379,262466865186225991416331452422),(1381,114363102445743),(1382,1035925232752582790),(1383,228707009282110),(1384,4722929484506019119133),(1385,1026919682631073959),(1386,119305400967230),(1387,15200693646216236204092),(1388,4722758340022389628953),(1389,4722789853673566847002),(1390,38689094494807957900247062),(1391,69521425955105635693084872),(1392,999913480378728583),(1393,16106790940),(1394,16174776489),(1395,15975159621249294188566),(1396,69521425946094587946287304),(1397,569519823360496332880223518854),(1398,1035928531555958952),(1399,8412526040113757872262),(1400,12550791341),(1401,13208413754460270772294),(1402,3394597274164025352214),(1403,136904701575337),(1404,1121523315976364201),(1405,8412526043962652614802),(1406,8560329705974331457736),(1407,122056126677007),(1408,138554908500148),(1409,71032878404550149388493005),(1410,96768768655499),(1411,38689020824942297481789462),(1412,32342160285471894008897550),(1413,9224435015574619799756),(1414,1441853),(1415,916151800548483178192161341490),(1417,1040450275608510671),(1418,1121528814205984976),(1419,1612380482799722594),(1420,1117010361103884343),(1421,5071184301042627360988025748537512),(1422,9224218816401273946282),(1423,7708172398800220013483082117505053),(1424,9187564044322335940742),(1425,114852675792873177769017395),(1426,824254399454986286),(1427,1540278906819895321),(1428,138552290541649),(1429,203426093613138),(1430,277331515939597768003812868140),(1431,4237315833064222388369022851401518292576829506),(1432,1135002771730112558),(1433,2535581007851665260734022372622370),(1434,68915745429567472613580967),(1435,102266863780006),(1436,75264524642109967228846280),(1437,999917878961684563),(1438,1085496718383251629),(1439,4722780864069048655898),(1440,1139548160517611708),(1441,9335178537559492624589),(1442,9224435015574619922637),(1443,6775131975356348764950071230414920),(1444,12617900201),(1445,2048215),(1446,203424885522482),(1448,113652604392412726822567977),(1449,14020088512500718198876),(1450,999917878961135687),(1451,999917878962192582),(1452,277331515939561726010775109666),(1453,136351656386614),(1454,13872496542763753201720),(1455,15772401851),(1456,623997044287575755326783643816),(1457,12618036867212637823055),(1458,8560329705974532849870),(1459,132506990485680),(1460,138554908508349),(1461,7708226811946787237148528652976173),(1462,111838108835818465202454612),(1463,1715941833081323608),(1464,100617126535334),(1465,1585329197415915537),(1466,126451018653786),(1467,103916064104594),(1468,9224214310052061986962),(1469,98967590600794),(1470,8412557571358731862166),(1471,9298244509318174679241),(1472,619040748739955635969806680235),(1473,129205167038618),(1474,9335178535360200933549),(1475,102266795712559),(1476,999917878962077831),(1477,576512435524599870),(1478,8412557571358731853959),(1479,1053956125547159690),(1480,8560329705972183711912),(1481,15503646855),(1482,8892393620597238235336),(1483,9224457533572756660429),(1484,1121521666105204940),(1486,136905372664009),(1488,13023964328121953026096),(1489,139104932921525),(1490,1139547609687875765),(1491,16979976365),(1492,247605539200129040543652315146),(1493,4722888954308798857278),(1494,193521630543951),(1495,76171514195260714266558664),(1496,12550799533),(1497,96768767647783),(1498,136905372663977),(1499,1139544861982556347),(1500,9224430485583491883162),(1501,819750795531894807),(1502,1044962122311327951),(1503,69521425959608685430431946),(1504,102266795933759),(1505,1612398075187101799),(1506,112443752373287389384835154),(1507,76473782561672416254722225),(1508,139104932790485),(1509,136903694917813),(1510,131953543487662),(1511,12987084350772543717393),(1512,8670987630975357599883),(1513,9224218816399394660499),(1514,13023977838920902246448),(1515,136903627759817),(1516,8191291231262544846987),(1517,14832730313),(1518,93696067932079866765565974),(1519,1062978719843836074),(1520,1612398074985767010),(1521,819750800968704143),(1522,124807053500585),(1523,8670969628123867496587),(1524,9298244509318241714379),(1525,9187564043225576104141),(1526,8412526042313250930856),(1527,1085492868750647503),(1528,623997044324487280414646984908),(1529,132506990731433),(1530,100061799694365),(1531,13208332681419164295238),(1532,114852675792881974466011165),(1533,1044962120431968425),(1534,56826413423925238221193362),(1535,1085494518688964777),(1536,117571393638779157615820806),(1537,3039575),(1538,114363102445710),(1539,84628054112583101765001223),(1540,100067437764751),(1541,9224218816400871252138),(1542,139104932831445),(1543,13023977838920633810992),(1544,76473561182725831608721580),(1546,1540281106246066198),(1547,1540281106246066246),(1548,3394610784962370650134),(1549,232760536037143348928926007322),(1550,9150368735829206351897),(1551,104575551798932480008347677),(1552,12282282035),(1553,132507057856700),(1554,8412683685340961161351),(1555,139104932790453),(1556,2535600816102142132265419658395682),(1557,2974031),(1558,102816619561135),(1559,1116992771535577142),(1560,1126002723327918234),(1561,3394610784962773180441),(1562,4722789854223926640666),(1563,1666400589724794962),(1564,13825089564),(1565,8633913996085943459883),(1567,9224430486133851676826),(1568,1058449279075868826),(1569,8892380097151891718286),(1570,1085496714558021774),(1571,8744810635517526139046),(1572,8191286724913870004363),(1573,8486322025257252274310),(1574,9335178535359059763379),(1575,9187577558970112794774),(1576,8892389111500186714283),(1577,12282093703),(1578,12322906976431257542726),(1579,38689094629935190389702730),(1580,842273196279382070),(1581,8670987641421523443850),(1582,544987238133006398),(1583,38689463573813967022399505),(1584,1049465169229701254),(1585,1130507422601216166),(1586,1040428282691272873),(1587,851283146125410358),(1588,1126003273486385299),(1589,1067481767030907018),(1590,1040445325188653191),(1591,1666395640378646583),(1592,8892330556458291241158),(1593,1630433364417462314),(1594,4280113056093288677446),(1595,134702389682322),(1596,9335169526511208620205),(1597,15975159617400802197518),(1598,891425031574052344718489354278),(1599,114912791191752),(1600,8855378521515783422091),(1601,98416425255046),(1602,1040455773166624934),(1603,579425458483194356600140841094),(1604,9335178537559156818100),(1605,1026938926433427591),(1606,123617129618052973334986786),(1607,9224214310052397531275),(1608,127005875363990),(1609,788210208669253766),(1610,69823804979453883109982342),(1611,851276548451647627),(1612,9261314967631503458473),(1613,62128447168559),(1614,508966137426739217),(1615,9298244509318241452204),(1616,9261116808147917725862),(1617,103915594293383),(1618,32342123337931752686698513),(1619,6936818044360979538062),(1620,846779546565165203),(1621,1558295504352665629),(1622,76171551088751611135533226),(1623,76473782304935348033396906),(1624,6862977020473640075402),(1625,32342123337931752686624782),(1626,9224214306203972616334),(1627,569519521387313862849040892038),(1628,127005875388591),(1630,2064477),(1631,824254950485901447),(1632,1053955572905328703),(1633,3357703783266551832602),(1634,16643727388),(1635,16643735641),(1636,4612231005665520762940),(1637,1058472918575866025),(1638,138555177099433),(1639,1117024664621293736),(1640,127008022913199),(1641,74962256289203559718305848),(1642,792729752087707787),(1644,114856807863553935650013244),(1645,6863008546769201127487),(1646,6863008549519725232191),(1647,1130531065322496166),(1648,102260823253050),(1649,1121530463741853863),(1650,13023824697839591759886),(1651,1139543212648366256),(1652,25577393810342749760629556947743772732714110763015),(1653,1585335795895197713),(1654,6774904225824438227951665614864398),(1655,96217066496016),(1657,16443400338),(1658,4612231004565203771417),(1659,7932883658303880609855),(1660,122058475790515),(1661,122058341507227),(1662,15772344507),(1663,118210855911559),(1664,67102983853410288678289542),(1666,100067235807295),(1668,138546586230800),(1669,98967590600728),(1671,16980304059),(1672,1080963977804906559),(1673,963870387493060671),(1674,56826413423925238221193367),(1675,3357703786015330902042),(1676,72846451601391937310212177),(1677,100067235586064),(1678,108202698242195238399959087),(1679,8191196638075767971982),(1680,1053941280395296874),(1681,9335178504020361101482),(1682,6936818044362321772691),(1683,9224430507025579335855),(1684,1040457423172321486),(1685,127008962691278),(1686,4612231004564062961689),(1687,76473782561672416254722220),(1688,36574175493943630917476369),(1689,623997044324275582642374926505),(1690,96768768532615),(1691,932341341543014539),(1692,38689574240771459292577806),(1693,9298280541963685331113),(1694,9298280541413661114535),(1695,70729023428980979902275750),(1696,7464550728467797377302663853899792),(1697,16980074672),(1698,96768768688143),(1699,9335178535360469491900),(1700,12765628834750780792858),(1701,569519521424225368697598492872),(1702,1914089222441812010),(1703,1121523315976298665),(1704,16617053857904990317674203731435069449),(1705,16913465473),(1706,1116992769119412278),(1707,1026919682631098536),(1708,96768767614991),(1709,100615112966278),(1710,1130522268155568263),(1711,16643727447),(1712,102266863689894),(1713,70428415436174596618125454),(1714,102266863739049),(1715,16644751449),(1716,9298212923638247186507),(1717,117661569327182),(1718,134702456807590),(1720,569519521350402341061121892486),(1721,70428415494743934782554318),(1722,128657222615129),(1723,102266662445207),(1724,128104850071694),(1725,7932888164652555518086),(1726,968376736503939206),(1727,4726370957172189611122971573862534),(1728,8634076139426289926282),(1729,4612208487667115458589),(1730,12550856851),(1731,16711983318),(1732,1085467577835462710),(1733,1080977172481056822),(1734,31133086873890827478229014),(1735,119311374590152),(1736,15571009625),(1737,103371643502711450154688534),(1738,1121528814205788361),(1739,8634008580482332213386),(1740,1022605575507490549355554472023),(1741,1080994218401956011),(1742,927840490828922958),(1743,8486430115490425069607),(1744,16846184619),(1745,532376786146502467953674535046),(1746,100948516031621766676881415),(1747,4722776358820086505501),(1748,130306155331784),(1750,137454725931214),(1751,80273610948701),(1752,544987237864570942),(1753,70729023428980979902242951),(1754,16712081577),(1755,8486340044054479618216),(1756,1121515066954801321),(1758,16175112368),(1759,14966775974),(1760,960675626661731354803788120098),(1761,1026921331898515603),(1762,69823878775441777262977166),(1764,1035926881885814886),(1765,932341891634380939),(1766,8523413693231168536719),(1767,9150620988537844391975),(1768,114855848921102375919116374),(1769,623997044324487282614945054891),(1770,8892294512816187367510),(1771,132502963200105),(1772,113811197747223),(1773,623994323835474650903157129278),(1774,132503299317935),(1775,563001636642553918),(1776,1049465169229701263),(1777,227057741840443),(1778,508963938672173104),(1779,1121528813870096557),(1780,932341341542989959),(1781,122608097271962),(1782,4722789854223926747162),(1785,4722789871267766296605),(1786,1927573629823279130),(1788,20771641885506027637153819976041472017),(1789,1121523314097201318),(1790,113255738122257),(1791,12987642871350889021534),(1792,8228058599376661692494),(1793,136905574031574),(1794,6040526935),(1795,127558851551271),(1796,100617059377302),(1797,1878064822395527218),(1798,139103590383803),(1799,70126220951324129169359015),(1802,4722875441310490812478),(1803,138555109113945),(1804,1026921332435419304),(1805,1139548160047874252),(1806,16980590821),(1807,16980418783),(1808,8228094636420958159018),(1809,508966138500841551),(1811,623996742056120819227923513406),(1812,16912195600),(1813,113254932635675),(1814,1693423836756484184),(1815,136905372786904),(1816,8523395679932774998166),(1817,626466575550026989830371754123),(1818,1103507265045233832),(1819,136351924822074),(1821,8855491110951476633678),(1822,98967590600732),(1823,1080962878159519856),(1824,9298244509318241558704),(1825,138554169442397),(1826,71335294344913888814252206),(1828,1053910490579599466),(1830,9298212957725321977899),(1831,16980517037),(1832,139103456174248),(1833,9298280532064926621865),(1834,1139547057851531384),(1835,9335178535360402374837),(1836,16913399937),(1837,8855491099955487432747),(1839,138552290287694),(1840,963817604559265807),(1841,316949224232528776009641082936),(1842,106394770402106482864406619),(1844,139103858811049),(1845,138555176657065),(1846,16174776493),(1847,9335178538109449715900),(1848,1139543212648358057),(1849,136353266999374),(1850,41875732781496293791012591795954835606),(1851,12987624833857400586332),(1852,138552827412569),(1853,106394622792125096169029724),(1856,126450683027543),(1859,12483010618),(1861,1080994214576505000),(1862,134706282012846),(1863,76171514195260712253055156),(1865,316950433269073898224575283262),(1866,1040455771018895529),(1868,911196412949282046065641308208),(1869,117660227149882),(1870,14362026012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514689 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c63d880f910d9 0x7da351c2110119 0x9ec13f82a70232 0x4f4046815d166e) (w 0x1a8e02c86a305d2 0x123c0a48c211241 0x1fec2e385790a36 0x28440087fd1006)) (q (w 0x46413c47118ffe 0xac44ba4741854e 0x7bc0d78aa504f2 0x40413b82b88e8b) (w 0x32a40b381290926 0x21c3a287cd83fe 0x9e4158811e8e8b 0x7bc0d781f1048a))) (q (q (w 0x1a7c0338b0883e3 0x33bc04087d30f96 0x7c465487cd00f6 0x389c12c81250e8a) (w 0x4b2092cd67197a 0x49417441f18462 0x13ba092c059011a 0x1244092824582d2)) (q (w 0x49602c808d0d46 0x9e62dd81b11635 0x20b441485450ec1 0x359c71345458116) (w 0x20823a2cd670a8a 0x1f3604585450852 0x1d1617482010e89 0x22c1e08d5f119d)))) (q (q (q (w 0x20bc43288990eea 0xba410682790e8a 0x16404686a3092a 0x4646484279824a) (w 0x17cc277850b132e 0x234092827902d2 0x376a092c6a300b2 0x38f453c87e90c8a)) (q (w 0x359c16182cf05a2 0x1d846fc87a284f3 0x20b4412881d0f86 0x9e46ed808b1062) (w 0x146c2e642799ace 0x226444a87b71c4e 0xb0c6b38279113a 0xb440d883528e8b))) (q (q (w 0x8e443247d38b76 0x12543a287d304f2 0x17cc3168c628473 0x23411c827982d2) (w 0x49609286a300b2 0xefc16782d111f9 0x182414789fa8473 0xb343fb87bb0af2)) (q (w 0x360c05082e50596 0x200c3bf879f0af2 0x25dc400825912ee 0xa3e02c81251ace) (w 0x28440186710f3d 0x26a43a081f88ce3 0xb9c6de861b02ba 0x1a8c33888008d47))))) (q (q (q (q (w 0xb0c09280591ace 0x160c4d24671851e 0x20c42e687a28b07 0x24e436846a38116) (w 0x141e02c83bf0a0e 0x141c0fd80870da1 0xefc28e8059077e 0x37742c186a300b2)) (q (w 0x269428c81db05ba 0x1641df82e70586 0xa3c3388a0b1ace 0x19c41df8279024a) (w 0x1c2a092c28f00b2 0x2c5c13d427980fe 0x273c387821d115e 0x15e4247851b0aa2))) (q (q (w 0x200c3fd87fd098a 0x1643ff80a11002 0x2c34388428f8402 0xa3e5af828f00b2) (w 0x81644682050edd 0x5640b3807b1af9 0x37449a823104fe 0xa3e14781250a0f)) (q (w 0x146c2bc848f1241 0x19c61e08e288a3b 0x1d841e08c0f19d5 0x38dc32246a38402) (w 0x1a8c17482c31992 0x13142bc84611046 0xa3c414882d0f46 0x342423587688c8b)))) (q (q (q (w 0x22c57183c10592 0x231c3698cbd090e 0x21c2235c6450116 0xb243da8cc908ae) (w 0x1914045846b0f6a 0x1ddc65e8bce88d7 0x22c44d88c70da6 0x11ae147846b1062)) (q (w 0x1cf434086191495 0x22c56786c9118e 0xa3e235828f105e 0xc5a235c0590119) (w 0x124423582451d2a 0xefa235c28f16be 0x3344235864580b2 0x17ca147c28f024a))) (q (q (w 0xa3c09280dd0796 0x11ae2118b3a8797 0x4921e5c3cb0c89 0x191414783cb10ba) (w 0xf2c10a8c2c8797 0x141463546a3851e 0x25d404381fb00a2 0x1594484890b078e)) (q (w 0x17cc10a80dd07de 0xf2c10a8a0b134a 0xc5c3518125051e 0x49614783cb042a) (w 0xf2e322828f92ba 0x20ba1f7c94315d9 0x1822322c08b0f9a 0x1d84103820909aa)))))) (q (q (q (q (q (w 0x20943e188290f06 0xb94322882f105a 0x359c14644d58116 0xa3c1e581df09aa) (w 0x34fc0fc44d584b2 0x1a8e108891e8c8b 0x1b463e784290cb5 0x9022a2c2010a89)) (q (w 0x20bc2a28993174e 0xa3c6b281250116 0x1e4a146c28d0796 0x131406e841f1786) (w 0x1d3437584370846 0x10dc3c188b70116 0x49426a838b051a 0x117c17a470b851e))) (q (q (w 0x10d45e28b8b0e4e 0x1e5c1e783c10862 0x37420d87750f6e 0x27a444188430846) (w 0x20bc247808b159e 0x16fc385888f112a 0x49426a838b051e 0x249c6a444d5851a)) (q (w 0x1c2e07c8455175a 0xa3614684d51171 0x1ad42878b6718fd 0x1a8c631852f0302) (w 0x25dc24a815d1352 0x31e46de899317da 0xa3c14683cb042a 0x3594122428d824a)))) (q (q (q (w 0xe2c1e5895d0922 0x1102147c125051a 0x35c14080b505f2 0xac09b839d0656) (w 0x130458281fd0bd2 0x8540b4899317da 0x124425284dd0796 0xa3c2f9801d17fe)) (q (w 0xae092828d0716 0x2adc13d81ef0575 0x13145188d4081af 0x224474c888a851b) (w 0x4ac1a9428d851a 0x36144b98694851f 0x1f6c41f8b328657 0x11061218b328797))) (q (q (w 0x13562298b6f140d 0x38ca2f4c3b318a9 0xb5e2dc82bf05ae 0x38ca388c4550d79) (w 0x4aa16bc2d70356 0x1d0615f82bd0462 0x1d1608080ff0d35 0x1f3608080ff0d29)) (q (w 0x112422383eb0d41 0x1f6603d89008fa7 0x217607f81010d39 0x2f62032c3c300c9) (w 0xf641dc48a980aa 0x231665b8a6a8773 0x2a02466c0c112e1 0xe8c17b82ff06fe))))) (q (q (q (q (w 0x5740fc49098eb6 0x1b82490c2131217 0x1d0249cc71f03a2 0xed43b04741951e) (w 0x26961288c4c9287 0x1da24e7cbef0745 0xe6c1b249d19bfa 0x341f2852c93ab)) (q (w 0x3454843e5943a 0x28760438c928a5b 0x4a518c1af0581 0x16f24a3c4d1128e) (w 0x12945f44a4b94ce 0x129c2af47178e2e 0x1f45f34a81894a 0x2a464f382e8951f))) (q (q (w 0x2b2607680bd0d25 0xf2a024c04900c1 0x467443cb8a36 0xa3e09b828e8003) (w 0xa3a584c00b06cd 0x2ec074428f825e 0x3ac05d8d509623 0xc945c44b1781d2)) (q (w 0x2d3e5b485b09637 0x2fc25b4c4db16c9 0x62469d4a819502 0x2dbe53184db0976) (w 0x2b025c4c1af1895 0x143a560c0db0106 0x231a5cdc4a3094e 0x17d444d48c7816e)))) (q (q (q (w 0x352443a4b9f8bf6 0x21d25e1c89710ae 0x336443744118822 0x17d42fb8898979f) (w 0x1c4672848697b3 0x1dda5f3c0b7076a 0x2dc42b8b290afa 0x2dc0a986548afb)) (q (w 0xe061c0873a8cab 0xcb600680ad0659 0x5a39dcb9f1139 0xecc4384b9f80e2) (w 0xd5c5584bf19092 0x2dc6638aa097ff 0x4fc2528b90981f 0x14bc5b34c138946))) (q (q (w 0x2f6e17b8bda9843 0x196a616c5fd10a9 0x17f45064c3d8bfa 0x31ae2fe8872989b) (w 0x1cea550c0b71541 0x139c47f473b97b2 0x54c3af4bd98b66 0x4ec2ca4ca98ede)) (q (w 0xf403786068b2b 0x1b1c1c984451a92 0xed424386d31306 0x215a303c0b706ae) (w 0xecc4494cb78bf2 0x33260b08dfa9977 0xe5c1ca83571975 0x2eb44164cbb816e))))))) (q (q (q (q (q (q (w 0x1676100859c99a3 0x335e4468153102d 0x2ec2669c0b719a5 0x33661698d2f178e) (w 0x2152551c0b71545 0x2dc3984ce594b6 0x102605b84088e63 0x1212244c0b70911)) (q (w 0x2dc4774485816e 0x112605b844891df 0x1112223c0b7088d 0x2dc2434445816e) (w 0x120e05b8482890f 0x103a206c0b70819 0x2dc205440f816e 0x112e05b844a8817))) (q (q (w 0xe521c9c0b70725 0x2dc1cb4395816e 0x2a7e05b8a9e872f 0x2b7255ec0b71579) (w 0x2dc4654add816e 0x1a0605b86809197 0x2b3a3a6c0b70e99 0x2dc4764acf816e)) (q (w 0x17be05b85ee91db 0x1d4a5a3c0b7168d 0x2dc56d4753816e 0x2c7e05b8b1e95b7) (w 0x378a557c0b7155d 0x2dc0504ce9816e 0xc6605b83188143 0x317a677c0b71b05)))) (q (q (q (w 0x2dc4674c5f816e 0x307e05b8c1e919f 0x235a472c0b711c9 0x2dc5d548d7816e) (w 0x1a4605b86909757 0x34c2461c0b71185 0x2dc5c54cf1816e 0x236605b88d89717)) (q (w 0x1d2a676c0b719d9 0x2dc1df474b816e 0x11a605b8468877f 0x36c260dc0b71835) (w 0x2dc62e4d03816e 0x294605b8a5098bb 0x37ca3a7c0b70e9d 0x2dc6ef4d07816e))) (q (q (w 0x185605b86149a13 0x78a4a2c0b71289 0x2dc61a41e3816e 0x343605b8e76986b) (w 0x39ea698c0b71cc9 0x2dc6f64d3f816e 0x16605b80589a83 0x398a039c0b700e5)) (q (w 0x2dc7494d51816e 0x35be05b8d929abf 0x29b237bc0b70ded 0x2dc6ff4a6d816e) (w 0x8e605b82389afb 0x2b424ebc0b713ad 0x2dc29c4ad1816e 0x29605b80a48a73))))) (q (q (q (q (w 0x492015c0b70055 0x2dc1ae4125816e 0x135605b84d486bb 0x1f4a6c1c0b71c29) (w 0x2dc62b47d3816e 0x2de05b854498af 0x7fa2a2ce0916f9 0x8c413b812d004e)) (q (w 0x32fe0138cbe9b0b 0x23b24adcc9712b5 0x19045da4c978d9a 0x1b04206464189ce) (w 0x17ac30b840a9b27 0x36ae10a80a08c2f 0x306a4edc15313b5 0xb244144c1b81f2))) (q (q (w 0x93c6db4db18f62 0x5d26ddc8ff15da 0x36da6e3c1fb0052 0x38bc2d88aed04a2) (w 0x24a64948c1e9bb7 0x377e0fc8de103f5 0x32ba296c0270a59 0x10d43494caf8b72)) (q (w 0x381c1ca4de18862 0x2f646ed4de383d6 0x35b42d84ddb976a 0xcb423b841a9bdb) (w 0x35b66b681ca865b 0x37be58a81d91565 0xaa6f8c4771c61 0x4466a4df38b66)))) (q (q (q (w 0x37de0cc8ada99ab 0x1c426fdc42b1a2d 0x1fc0964dff8856 0xe4a704cde91c0f) (w 0x19402b470d8e1a 0x8c40944065874e 0x384613f827d02ce 0x4a5dcc5bb1771)) (q (w 0x384e0d78cb51486 0x385635d86c90889 0x10ac536894b0819 0x261437b4e258bd6) (w 0x239a4c2c3b5090e 0x1aac5b14e27822a 0x5ac24946ab9476 0x2d8e68f811e9477))) (q (q (w 0x16ec714c11d0be5 0x38ce01889c09c63 0x2d2a71ccb5f1a3e 0xf645514e3d94fe) (w 0x392e1ec844a9c8f 0x12021b2c37d06c9 0x3114007c013001e 0x2c03f8d708903)) (q (w 0x2c0a622c1b9037a 0x36545f78303162a 0x35c66e381f89607 0x2e644fa8b09177d) (w 0x1b346a4475b8eb6 0x2efe1ee844a9613 0x17ac0a982250e39 0x440588d008e3b)))))) (q (q (q (q (q (w 0x12bc4c88c149b2b 0x18b413e81490182 0x89430b4991849e 0x371e1ec840e8c2f) (w 0xf8a6b9cd730b59 0x2c408f43e39a96 0x397623d83a29a97 0xb5a731c5b90c45)) (q (w 0x2b0c03a4e658202 0x39de67486d29ccf 0x2c2a73dc52f1681 0x1d32287c50f06f6) (w 0x231c3874b0b9376 0xc661ec83189cfb 0x13bc6e68d790975 0x190e3218ace9cff))) (q (q (w 0x17c45a480d705d1 0x51416780d795e2 0x48c09384fe9d07 0x3a2624a8c5a9d0b) (w 0x1f3a748c6ad0bdd 0x7e463284b5167a 0x17ba25ac1b11baa 0x114c24246638cc6)) (q (w 0x3a4e1ab86f69bab 0x159271cc0851c71 0x108c5464e9589be 0xb441068c0a951b) (w 0xb443e74e97834a 0x1bfc2f74e99859e 0x2b5e4638ad69d3f 0x1ea2750c4551715)))) (q (q (q (w 0xf042ff848708aa 0x3a9646386d29d47 0x21643b385ff1d46 0xd1421f4ea39a26) (w 0x3aa61e084869d4f 0x1122755c30511ad 0x5ac6f44ead88aa 0x3ac675487669d5f)) (q (w 0x23b449187a9077a 0x219458c81109d67 0x34bc2bb858d077a 0x4463c487a90b72) (w 0x118453784671d51 0x8343e7811110ce 0xa541008211129e 0x1ea443081df0a8e))) (q (q (w 0x17fc17487670782 0x44603c880b1d46 0x11843a189231d51 0x44416988671ba2) (w 0x17fc75987a90ece 0x1252088c86100f2 0x3a641a983bd9996 0x16ec74b81b105a6)) (q (w 0x253e08b85f28e87 0x7fa6e8c5bb187e 0x1d0c6e84eb39476 0x1e42a38ea30222) (w 0x1d0e08b8b5e8223 0x34bc1288b491aad 0x16346974ea3834a 0xb4c4bb4eb58282))))) (q (q (q (q (w 0x3ade03c811110c6 0x1564605ce991815 0x3ae6088886300f2 0x156c4718a2313a9) (w 0x6c42888a330a2e 0x85443149d58b76 0x27542b24ebb8222 0x144475d8c651d72)) (q (w 0x218c03c85bb0362 0x3a644bb49d58222 0x2e3c24b81fc98cb 0x16546324eb9810e) (w 0x218c03c89d51d76 0x38a24eaceb70222 0x62c6bc82e91942 0x6c40d28583193e))) (q (q (w 0x327a2c1c2150b32 0x377c0fd813b1c62 0x160c632c2151ae2 0x3adc088886300f2) (w 0x3a64174458393aa 0x8540d88d3b1943 0x1e42c1886518ca 0x275475b811110c6)) (q (w 0x4f475d8c0a8b07 0x218c24a84b50b76 0x160c24881b10222 0x45c1c544b580f2) (w 0x1bd44c0825105aa 0x1e4297814d05a6 0xb5608888630922 0x171415d89eb0e79)))) (q (q (q (w 0x16ec24685190a06 0x232e14588ca8b07 0xf442fa87891ace 0x344c4058b1510ca) (w 0x12540888863096a 0x160a4c0c2d510ce 0x21941e885f5197a 0x218c2818abb0396)) (q (w 0x12442dd84950222 0x160e03c82d510ce 0xf4434c89d30f11 0x38ba4eac3ad10ce) (w 0xd2c2d782238446 0x26044ea886509b6 0x444431880b0b06 0x1f3a2c1c2d5092a))) (q (q (w 0x2c740d6850317e6 0x125408888630b06 0x6b603c84910b76 0x21941e885f515ad) (w 0x3a645f98ccd0a32 0x344c03c81ad0586 0x12540888863096a 0x38ba0d6c2d510ce)) (q (w 0x233a16ac1cb0c22 0x5346b34583875a 0xeb434c8b8a8c23 0x1846431861110ce) (w 0x233a34cca5510bd 0x12d468981110c22 0x39840f44611875a 0x6040c789818402)))))))) (q (q (q (q (q (q (q (w 0x344c08888630e3e 0x275625a87f3035a 0x219417483d113e5 0x27ae4338ca109ce) (w 0x27ce2b185190aca 0x1964463873d1302 0x218c03c818f0d02 0x1a0432c89d50222)) (q (w 0x211c25a87f31a26 0x15644f54a558c22 0x251434c49eb8a32 0x39841cb830503d6) (w 0xd3c4f585650402 0x275452a85170a22 0x23b439e86590d5e 0x1e42dd88c70d02))) (q (q (w 0x344c08888631016 0x1fcc4238611035a 0xf7442c4699896a 0x298c113886513fa) (w 0x52c0a8885f0336 0x1c411e81eb128a 0x8644c087670f9e 0x20d442d8201042e)) (q (w 0x6b408888631016 0x1d344dd86810cb2 0x27cc25a87f31a26 0x1844088886310ce) (w 0x1a64463873d10c2 0x1e425a88471a26 0x11346a4885893ab 0x2aec4b38a5f01de)))) (q (q (q (w 0x8644c087cf031e 0x27542dc86491a86 0x2184088886300f2 0x23b436686810cb2) (w 0x1fcc4238d130d32 0x31a448d4699896a 0x1f946048cdf057e 0x11ec1d38ae115d2)) (q (w 0x2fa417b82191d32 0x1a6425a80790f3a 0x218c2b2855f03b2 0x76627886110222) (w 0x12f625e8c090751 0x1a640ec8e6300f1 0x21842dd862283b3 0x76634c807903b2))) (q (q (w 0x218c0ec84df1941 0x169234cc0790222 0x2194463872f1632 0x15dc37a83d08f3b) (w 0x1e434c85590f3a 0x130c25a8d131016 0x218c0ec84db10ca 0x1bac3a643d18222)) (q (w 0x1c7a34cc8610dca 0x14423cec1810b3a 0x1e744f585630b3a 0x231c340873d0cb2) (w 0x217c0a986990b76 0x18440ec84c307a2 0x444431880b00f2 0x6b425a87f31a26))))) (q (q (q (q (w 0x5342fe886480f3 0x44443185f910ce 0xd5c331407980f2 0xaf426682ba835b) (w 0xf465128a6c83b3 0x320a25ac46106b9 0x13364738bb9005a 0x27022cec14d1035)) (q (w 0xb842444611899a 0x11845c542e18856 0x3e475646638bf2 0x1e766c988ec8d33) (w 0x1b623a5c5790e95 0x25604a84890c4e 0x189e16582cd0c11 0x5fe379848f02fd))) (q (q (w 0x2df248dcb3b088d 0x2606168815d1102 0x59c3a085f10655 0x9fc0b387cd1302) (w 0x1d063668e4a8657 0x28c2114c36f0451 0x34c06c86950f9a 0x1ec6c246958656)) (q (w 0xcac34a827703fe 0x16e439d81248d2b 0x2a92092c6950be2 0x4961958125035e) (w 0x197a34ac7370655 0xae416b8d3d04a6 0xcac440827702ba 0x265c00587cd024a)))) (q (q (q (w 0x7fc34a81af00f6 0xcae34a81af00f6 0x1a5660b83d91c29 0x7ea39dce9f09fd) (w 0x2ef4539855d00aa 0x1f3603d80dd12a2 0x2b6a4c0cae70d01 0xa2c3ba49d5844a)) (q (w 0x1446b149eb8eaa 0x27ce043847b1586 0x9e46bf81af1889 0x1c4c00589f31202) (w 0x50409e808708f6 0x22a46308c4284f3 0x2406043847b0016 0x27840de80d516c5))) (q (q (w 0x15741d38acb0a1a 0x21c630812b03fa 0x2786480847b0be6 0x14343308b630379) (w 0x21c1d38acb0532 0xd9a14cc47b0be6 0x7f433083ab0a1a 0x278414c83c30aba)) (q (w 0x11ec2f980871202 0x358c3308aca8533 0x136c13c829903fe 0x14360a0813d010e) (w 0x208c3c180cb05c1 0x27861a483cc9203 0xbb417884f9107d 0x27f61a684ea93e7)))))) (q (q (q (q (q (w 0x289674785af027a 0x145e1b181b30a2d 0x239a055c0ab17a5 0x28c60d881fb0312) (w 0x2af252acbd5090d 0x29f442b4aa58766 0x83e107873894fb 0x2aee115892103f2)) (q (w 0x2b4247fcdb511fd 0x10ac3aa4abd8856 0x2b2e1878dc69587 0x2aea56bc0d903e1) (w 0x28244374abb835e 0x1fec0f387f49413 0x23fa0f3c7f30ffa 0x26bc55d822b05aa))) (q (q (w 0xb560a68ad704ee 0x16247fc07d1335 0x11ec4ae8abb9cb2 0x23fc06e81e705aa) (w 0x874060827715ae 0x2b6e4b38aba83cf 0x26bc55d8e691cc9 0x108c16a8ad70b66)) (q (w 0x10ac3f94abb83ce 0x3740f38abb0efe 0x79e13b8ad711fe 0x6ac0808adb0119) (w 0x2be42528e650e72 0x8ac47f81e70976 0x124456b82d504ee 0x39943778b6083cf)))) (q (q (q (w 0x37416a800b04ee 0x33e417448ff95ae 0x257424888ff1cd6 0x394c16989dc9577) (w 0x124447f8abb15b7 0x79e06e8d8703ce 0x212247fc51f1751 0x2d7a55dcc151ade)) (q (w 0x79c5c183df15b6 0x2b5c080822b0b32 0x7dc0c68b6083cf 0x8ac451807b132e) (w 0x2b5c0d782d504ee 0xb562ff805883ef 0x1df63be8cf30b61 0x9fa56bc415065d))) (q (q (w 0x8ac39c86411cea 0x45c6f5464183ce 0x38344ee873895b7 0x2b8656d822b05a6) (w 0x2b84573cd5300e5 0x248c675886a95d3 0x21e426285550e32 0x221420e82450782)) (q (w 0x35c10881250946 0x8ac574808d12a6 0x8045708d5315b6 0x16447e40d785d2) (w 0xba406b8ae5042a 0x2b846a98adb0456 0x2004598896a81af 0x284401877f0f3e))))) (q (q (q (q (w 0x15561618ae115d2 0x8544908dbd0c35 0x34822aac2a70aaa 0x9141a988790a3a) (w 0x1ce43f48a9707be 0x242a122c21d0be2 0x8ac09282450422 0x1ce039808c824b)) (q (w 0xb0c1538555024a 0x2b846a98adb01ae 0x4960d88bde81af 0x35c2cc8a190c81) (w 0x386206bcadb15c2 0x4e2115ce8302ba 0xb3c46081b5117a 0x8ac2f88e19135a))) (q (q (w 0x1620dac5991432 0x35c464422b8bfa 0x32e471b80b681af 0x94405bc08b01ae) (w 0x2e9c120899312ee 0x17845a480d70116 0x3ac443142458be2 0x296421486d308ee)) (q (w 0x25dc62e8aa1118e 0x17c42f2844d0bfa 0x5745b84245848a 0x387c70c42a78422) (w 0x91416d82d9054e 0xb646b28e18848b 0x342a28ec4a705b6 0x85471f841d19e2)))) (q (q (q (w 0x295220ecbed0402 0x1af4438455594b2 0x242e54e8d5a9183 0x29642a980b71cf9) (w 0xe0c1bf8aeb134a 0x17f42f882f7070a 0x7cc0b481670402 0x10744bb89931b7e)) (q (w 0x147425385191692 0x121a05bc24501ae 0x145c2aa438588ce 0x23244d28495089a) (w 0x17f42f880b70a82 0x25dc48581690402 0x10744c98dbf02ce 0x147425385191692))) (q (q (w 0x2e2a05bc24501ae 0x1254226851714b2 0x22c2f888c9134a 0x119c4dc8e5688cf) (w 0x5a448580b7105a 0x10744bb8dbf02ce 0x146425385fd0be2 0x35c122851d1692)) (q (w 0x74c08e81fa816f 0x91405b841d841a 0x10740a08c88816f 0x3aa2122c2db0be2) (w 0x26ac44c87751cee 0x35c05b882f12ee 0x119e1538e54883b 0x107422689a51191))))))) (q (q (q (q (q (q (w 0x119c5a4865b0be2 0x369a05bc0b7048a 0x21cc23c88651ace 0x35c41787b71aa6) (w 0x10dc5504245816e 0x1fa4229808b1a16 0x2a82120cd650482 0xd7220ec08b1c2e)) (q (w 0x11e447d87a90592 0x119e05b82451aa6 0x107423384291541 0xefc05b8d53048a) (w 0x2dc65e808b01ae 0x243220ec0d7077e 0x15bc04e80c9030a 0x2a242d182cd158a))) (q (q (w 0x15e41ae83d9182a 0x22ec36989c50d72 0xe422984850dae 0x56441087a30f06) (w 0x5146b284791b86 0x354c1228241047a 0xefc05b841d1062 0x35c20e8e3701ae)) (q (w 0xba408e8a40813b 0xefc04e80c9841a 0xecc6b5409d81ae 0xa34587415994a6) (w 0x17bc3a687151376 0x90404588228483 0x26ac10081ef06a6 0x125405b8245013a)))) (q (q (q (w 0x9441278c4f05d2 0x9f4648821d1bba 0x77c06b85f104fe 0x386205bc11b0192) (w 0x9062cc8a19054e 0x90404e8d6516f5 0x2dc06481df01ae 0xba406b82dc813b)) (q (w 0x166450c8e191cd6 0x32606b8b36816f 0x224c14e848f137d 0x17fc416888d1cb6) (w 0x46c13e821d00b2 0xa440a6809d077e 0x391406b82e90586 0x338c2bb85d917ca))) (q (q (w 0xa440c382e90192 0x27470c80b7029a 0x2de2cc8a1901ae 0x85c1748de71b6d) (w 0x2dc06b809d0276 0x52420181ea8193 0x214c13f820100e2 0x1ed44318871038e)) (q (w 0x11ec08d82e90ee6 0x396441682db08f2 0xefc02c85eb05aa 0x2dc06480d7013a) (w 0x27457383be816f 0xe041e340c981ae 0x14f45b385630bca 0x85c2f8847b0192))))) (q (q (q (q (w 0x71c16d80c8838f 0x21cc54c86aa838f 0x267c6168d0310ca 0x15941d680590bd6) (w 0x46c13f818b02ca 0xb7470f8e190432 0x359c23d80d7077e 0x2dc04e81c708f2)) (q (w 0x2774115865a8483 0x2741df81c70482 0x1620e3c0b701ae 0x2741df81c71356) (w 0x15f205bc0b701ae 0xd5c5e186cb0d5a 0x20c443a88970822 0x32f402c85f9196e))) (q (q (w 0x35c04e83bf08f6 0x21941ec89f0838f 0x30b44cf8873112a 0x156457e80590bfa) (w 0x26942f0849117b6 0x9f40a4821d04a2 0x53408d847904fe 0x11ec0e382d91326)) (q (w 0x27406b83bf0be2 0x26e46a341c7816e 0x8ae2f880b705b2 0x12546dd8c230415) (w 0x4f42f881cb0b5e 0x8ac06489b90282 0x2dc04e80d7038e 0x30b40a68cb68193)))) (q (q (q (w 0x2740b68e58838f 0xe5205bc0c9016e 0x2594658422b876e 0x9060b486ef0016) (w 0x38bc1fd89b3087d 0xcdc2a7428d8396 0x32c71242918666 0x6bc4688974854f)) (q (w 0xc8c1928c4b12da 0x2b6403c4353810e 0x22c411878b06a6 0x199c18282590bd6) (w 0x10321a9ca7b075a 0x4446c884038196 0x312c4168661157e 0x3354028821503fe))) (q (q (w 0x1e0c182808704b2 0x100a088c1130116 0xddc5ac44038856 0xb2c166836f050e) (w 0x15b467785c504e2 0x17ac25984b10ad2 0xb341b48b1686df 0x55c514810d1732)) (q (w 0xf4c1b7825f029e 0x209c412881d0f86 0x20c421187830f46 0x10404a414f8116) (w 0x2b1c416854b0076 0x15a41b483c30b8a 0x28a425984b11732 0x53c13080c704d6)))))) (q (q (q (q (q (w 0x106c211838b1062 0x18bc3b088270f86 0x22bc36f866d0c6e 0x100c03c86d5129a) (w 0x2a1c12c87830d72 0x1b1c22383cf0f46 0xeb42f584870da6 0x26c64384f10116)) (q (w 0x111c1e781110206 0x21c07781130346 0x20a4363835308f6 0x1ae420180790646) (w 0x17ac74384870da6 0xc143c18a7b075a 0xee045866704b2 0x130c37685b31c6d))) (q (q (w 0x123c25984ad04be 0x1e0c412881d0f86 0x18bc3d187610116 0xc8c41488af0dbe) (w 0x1b4c35c840300f2 0xeb42f58e87090e 0x964182878314f6 0x106045882b0cce)) (q (w 0x13f410a8299138d 0x1041b48355079a 0xe40d381b31056 0x30406a84151926) (w 0xc946258975031e 0x100c03c83230076 0x121c36986b90df2 0x17ac0458e870f06)))) (q (q (q (w 0x11ec04388ab04b2 0x29ec1d68667060a 0x368c1d0403b86a6 0x103a020c02f035e) (w 0x121c36983d90d72 0x1e455a8e9d08aa 0xbc0208c9301aa 0xc1404385eb0182)) (q (w 0x29bc3cc409584b2 0x1c5420187930f2a 0x121c36986d90d72 0x1a9452285e5197a) (w 0xab415b8201042a 0x1e40ff81fd11ce 0x3fc64983250062 0x17ac04a811f12e6))) (q (q (w 0x199c182847b010e 0x9641a98a7b075a 0x26e30d82e8812b 0xf3201dc0950075) (w 0xd844a882150686 0x11ec64980df1342 0xbc3084095810e 0x21c23d80950016)) (q (w 0xa9c43a40958226 0xc1460c87ab0f16 0x2ac2dc8b8f197a 0x44c00884cd0182) (w 0x96406a8079010e 0x7ec15786228207 0x21c04a810305ce 0x324a04ac259069e))))) (q (q (q (q (w 0x47c4b980ff1c72 0x256043847b012a 0xd8c3e281a314c9 0x278420c41038116) (w 0xd844a88323079e 0x324c06f8175088a 0x1b4c4ba8a650d8e 0x3a1c543848701de)) (q (w 0x21c23d85eb1046 0x20b41e087a3069e 0x84412c808b0ec2 0x240403c4111842a) (w 0x25d41e080db029f 0x7fc02a87c50346 0x21c12c85eb0222 0x22c3b08215105a))) (q (q (w 0x3bc54388228223 0x3540a741578116 0x1e8c1e0815712ea 0xd3c12c85eb0222) (w 0x22c3b08215105a 0x1f140188b8e8223 0x1540fe808b0206 0x40e043811103f6)) (q (w 0xea441686610ac9 0x24020a7c3ad0782 0x35403c85eb0116 0x1e8c0a7815712ea) (w 0x4440fe81030ec2 0x21c01d834f012a 0xee12c808b08f6 0x38ec2e680d51ad5)))) (q (q (q (w 0xb0c42b87cb0926 0x2d246a1815f1462 0x213404d89a103fa 0x29ba04ac08b103e) (w 0x215c72f8103870a 0x4442dc8eb48223 0x84410682e71b3a 0x44642888530402)) (q (w 0x1b544a68b0d13b1 0x4446a18e5f090e 0x2964045881f0bd6 0x1e9c71480948223) (w 0x256045881f0b76 0x44404a82e71ba1 0x239a04ac08b103e 0x45408981119476))) (q (q (w 0x36741678c3f029f 0x207c2dd8ccb1d2e 0x37e442b41578116 0x22c40f884b19b2) (w 0x214c3d387c91066 0x1e1c14588c30aee 0x296a0afce7310aa 0x334c0ab815f0b72)) (q (w 0x2154739828b1186 0x22c40f8a59012a 0xf4204ac7870eca 0xb4442b8c9f0986) (w 0x22c40f85eb05a6 0x2154739828b12ee 0x25410a87870f4e 0x57e30d897682af))))))))) (q (q (q (q (q (q (q (q (w 0x55c0a681a39a76 0x22c40f8215109a 0x38a40fd4157812a 0x8540ab81b10b76) (w 0x22c01d881f012a 0x146449788008077 0xb0c2b2856309ce 0x10dc1e840958472)) (q (w 0x130c27388010516 0x25342e585190ac2 0x2541d684870daa 0x1dfc2f582c30472) (w 0x1e7c174846105c6 0x2cc44fd409585c6 0x2d7c3f641578516 0x69e23d82e30116))) (q (q (w 0x200c3cf81570efd 0xdc075415785c6 0x97c01bc0010d2e 0x366425784ad04d6) (w 0x1b7c369862f115e 0x108c3ad8a6d06d2 0x16bc2d884c30aba 0x11842f585770afe)) (q (w 0x148401b84b28473 0xf4c132825b04ce 0x2942b88a1b07b2 0x18bc45789c5129a) (w 0x29b436f86d30daa 0xde24784610bd6 0x3541d3836119ed 0x31d41e7841b0232)))) (q (q (q (w 0x2a045ab88dd060a 0x2f2c68984c30aba 0xdc211842b0b66 0x1fec24787f50472) (w 0x86447e849114c6 0x20040468095042e 0x1fe43dd880302ae 0x1dfc23d87f70fde)) (q (w 0x1ff412c879f0eba 0xde17187f1034e 0x309c2d986751639 0x108c21b880105d2) (w 0xb4c2dc877f0ff2 0x1fb204ac08b0fda 0xdc0abc08b1cc6 0xde171803b0fe2))) (q (q (w 0xee0778d170f3d 0x270a0abc1570fe1 0x16ec15a82810062 0x2c943de8a5d0c46) (w 0x22c3f6810101fe 0x29720d3c47b0fd6 0x8e623d811f1362 0xb0c3ff85c71001)) (q (w 0x62c15c8c9f1146 0x5cc13b813d0276 0x1ff44018149159a 0x1fec04587ed0b76) (w 0x374301805504f6 0x2c940698a5d08f6 0x22c3f6823901b2 0x79c60e847082e7))))) (q (q (q (q (w 0x1fcc3bf8173043a 0x123c11c80c101ba 0x1fd42dd87fd0ff6 0xaa0b9c08b0fda) (w 0x8c4096807503ce 0x11ec04587ed0bd6 0x5cc5c9827d0473 0x3046ff879e84cb)) (q (w 0x24d43f9877f04ca 0x1fd40b98b930472 0x55c0d386230bd6 0x55e01b87eb0fe2) (w 0x206a0b9c5eb00b1 0x259c33e8cbd0206 0x8046c48121102e 0x2a32081c81505d2))) (q (q (w 0x25f428d8b730cfa 0x36d440d8cbd102e 0x40c1618c6705a6 0x22c40285eb045e) (w 0x69e40a80110ebe 0x205c11cc67d13f1 0x1d7c1618c671b6a 0xba2132c7a108c2)) (q (w 0x206c13282b90242 0x22c40281a7039a 0x11ec5af88150022 0x34920d3c08b100a) (w 0x17ac17481030242 0x40e008808b100a 0xb0c16984b51035 0x206421b8b5f0206)))) (q (q (q (w 0x1e843c085eb034e 0x22c402880908f6 0x40e0ab8173006e 0x1e8423082390ebd) (w 0x20645ad835c834f 0x11840d38d111a76 0x319c17382d31036 0x20543d085eb0586)) (q (w 0x11ec045880516be 0x2b5c2ae8904839b 0x8e62d885af1732 0x9445f788a90571) (w 0x34b440c82390b1e 0x8640b78491190a 0x34442f986131b12 0x1e04408881b034e))) (q (q (w 0xba45af881500fa 0x201423d8075039a 0x1d406f895d0116 0x22c402847b0f82) (w 0x22c4ae8804834f 0x19f45d08b7284cb 0x94415c42678ebe 0x2d6c1d685b11152)) (q (w 0x17ac53684870846 0x22c4028bf508f6 0x1c5c63b823884d7 0x184c45483a70572) (w 0x163c11c428196be 0x1a4438485c48473 0x8e440c8b5b185e 0xa041d68bef07d2)))))) (q (q (q (q (q (w 0x204c13586d5129a 0x8640b78491190a 0x34442f986131b12 0x206c16582cd04ce) (w 0xba410081a704ca 0x17ac5af8815039a 0x1f43df88071022 0x2fd423d807501be)) (q (w 0x22c40287a10f82 0x55c0b988090206 0x1c444064103806e 0x30406d880b0856) (w 0x17ac0818083023e 0x1e84404847b0f02 0x40e0ab8173006e 0x20446128dfb1015))) (q (q (w 0x454089880d0f42 0x1e0408180ef18b2 0x55c0b988051012 0x2b12081c0370116) (w 0x10ac1ec86bd1bb2 0x1f3464041738bd6 0x254462586670686 0x3543e081af0082)) (q (w 0x1e46458c5912ea 0x77c48e881102e6 0x206c2298b5f0922 0x40c2f9880d0b72) (w 0x22c402880908f6 0xde01b8781006e 0x16bc4fa83fb11c1 0xa8c64882788083)))) (q (q (q (w 0x9e40208df282e7 0x1c4c00589af010e 0x932020c47b0056 0x22a46f68d6d1156) (w 0x1044cb816900aa 0x1c4c4a3817301ba 0x17ac4d4802b135e 0x40c043847b006e)) (q (w 0xdc708810282e7 0x69e0458173103e 0x25cc249895b0a89 0x77c0d3800b12d2) (w 0x207c42680370206 0x207a0d3c08b02e6 0x1f2c4b4808b1336 0xdc0d380d901a6))) (q (q (w 0x7360b9810303be 0x108c21685b110a9 0x2943998ce48473 0x30544c886bb0986) (w 0xf6412984570472 0x123c4248d9d0f4e 0xae442b88511482 0x57413b82d71772)) (q (w 0x6bc4cb884f039a 0x1f2c3c389690202 0x69c06080d901a6 0x213440f8507108e) (w 0x40c0ef803702e6 0x17ca01bc5eb0116 0x57455b40a5813a 0x40e13f827d15e2))))) (q (q (q (q (w 0x9441ef8ba706b5 0x9f46278c9102ba 0x5ce015859904fe 0x8345d383171d1d) (w 0x1e9a0d3c02b0282 0x3744238787157a 0x197c6ce858d10ae 0x5cc015803702ba)) (q (w 0x4644cb41a7834e 0x13ac26085f31b42 0x94454d85af069a 0x26bc1088afb1bda) (w 0x2a44015827b015a 0x2fb20d3c173034e 0x94c74741cd923e 0xba44f3865f0b9e))) (q (q (w 0x296052802b062e 0x5a474780dd0081 0x93445440418056 0x26d401783230256) (w 0x9c703423983fe 0x16bc512834d0472 0x2cdc0568ded04a2 0x9e015804104f6)) (q (w 0x10627580870471 0x2b46f68ba3069a 0x8e6015827b166e 0x197c0f9858d09a1) (w 0xac4d780270472 0x5cc0d380a50422 0xeac1bd83a8804f 0x5ce5e68b36814b)))) (q (q (q (w 0x9c0d3c0590141 0x29c05f4027806e 0xb64613825707fa 0x17fc01342398b1a) (w 0xe941a78c1a849b 0xd2c1a2887111d6 0x1ed441688770232 0x26fc149426581a6)) (q (w 0x123c132827d043a 0x396c16185770b16 0x2841748ce30b66 0x6240b2818b11ea) (w 0x224c6b0815d02c6 0x934429882d0716 0x9a0b1c259006e 0x9c4d581631cb2))) (q (q (w 0x5964d5802682c7 0x197c1a681550081 0x16345d18c27189e 0x374431404182da) (w 0x32ac10e83d904fa 0x24ac36480f9054a 0x396c0f286510f6a 0x52417480a10402)) (q (w 0x38fc59b82db174e 0x20b41c588710082 0x9c01b88531cb2 0x9c2ff816502c6) (w 0x46456b83a8804f 0x18b4174855d0cde 0x13942d881cb0083 0x9fc05689a70b5e))))))) (q (q (q (q (q (q (w 0x354c59b802704f6 0x13940208d7682ab 0x269c0e585b10b5e 0xac13d827f015a) (w 0x236a020c02702aa 0x94415181cb0aba 0x10fa0aac277045a 0x46406e8a8f0c26)) (q (w 0x34c4d78bef1ab6 0xb471781cb0b1e 0x34e0aa827d07de 0x93c12981cb15d9) (w 0x2bba069c0d305d2 0x9f4576802d1bce 0xf7c6f38dba82ab 0x26bc2cc82e902aa))) (q (q (w 0x55410b8ad282ab 0xaa069c0d3135e 0x10406981559aa6 0x1060138a0b004e) (w 0x2832069c5fd0ee9 0xea20b1c14d0716 0x7408c84970aba 0x5342f9827d04f6)) (q (w 0x3e4439416585d2 0x59410e82a502db 0x8040f486511256 0x5960a68e5505d2) (w 0x30406e8c1910c9 0xc1424b834f04fe 0x157422a83a9074e 0x19c2f9801d10e6)))) (q (q (q (w 0x17f472a82e902ca 0x720b2c14d0056 0x17cc572813d1932 0x20bc3db816302ca) (w 0x53401580a10bfa 0x1060138041006e 0x28402081c700b1 0x9f2020c027006e)) (q (w 0x63c10e81fb0232 0x1f4a0b1c2a1053e 0x281c02d805f086a 0x248c39e810f14da) (w 0x19ec33986350d9a 0x1e1c3d38e2b02c6 0x2124229884b0eca 0xb0c0a6885709e2))) (q (q (w 0x8540e3802b05d2 0x5342f9881f0b7a 0x9c0e3802b0082 0x17e5d389ca80b7) (w 0xc5c4bb82790e65 0x292a087c155042a 0x29040ed85630736 0x17cc0878bed03a2)) (q (w 0xc5c4bb8dbd00be 0x14bc35a405f842a 0x1254631802b1aa6 0x5744d481cd1b6a) (w 0x36f402f813d0276 0x16c10a831712ee 0x69a013c0270082 0xdc013809d016e))))) (q (q (q (q (w 0x10606b895c804f 0xdc0d3405b804e 0xae202fc05b1cb2 0xb3c17481ef0226) (w 0x9ec0ae816715de 0x17c57881030c82 0x35c02d8155135e 0x79c13f405b804e)) (q (w 0x2dfc1ba405f84f6 0x124471781cb1222 0xba45af897707de 0x36d457781b5059e) (w 0x28043208b8d04fa 0x9c4d7814d00be 0x25740aa405b80b6 0x9c06b805b004e))) (q (q (w 0x16e0a08cae804f 0x47a081c4290909 0x139c2b2410f8106 0x2ae055811e82c7) (w 0x12120b2c4a70495 0x55c05041a7889a 0x6d62dc8a5e82af 0x349a0e6c5b71a8d)) (q (w 0x369401b41db8b76 0x8b62fc8a6c83cf 0x23a203ac47b00e9 0x17fc754424b85c6) (w 0x9962fc8dd4849b 0xda087c47b021d 0x32cc01b4267994a 0x9e64c3803684d7)))) (q (q (q (w 0x241a140c30d006d 0x17e426a42998116 0xa8e09d86a28543 0xda153c625006d) (w 0x38bc5ec42ad9b1a 0xc362fe8730856b 0xcb21a1ce2f1bb5 0x17dc6af432d816a)) (q (w 0xd4e2fc8ad0868b 0x21aac1011c25 0x36d46dd40018006 0xd6e0d88ea28007) (w 0x2821aec47b151d 0x17ec6a84095812a 0xdd6171865486df 0x1d2a196c0ad0659))) (q (q (w 0x17fc6c143778bea 0xe6e2db8e7a870b 0x21aac07b06a9 0x16e41ad4001800a) (w 0x69e36981a6800b 0x6d21adc4db0c71 0xa2c18643a58aee 0x2c6e2865c861b)) (q (w 0x325464289650646 0xf4606485f2879b 0x2741f4c059077d 0x26aa201c02b01ae) (w 0x7221e8c40307a2 0x9042f38b050e6e 0x72663c853d02d2 0xf442f885fd0055)))))) (q (q (q (q (q (w 0x8541c08a208483 0xac4d580270712 0xf462f881550ba2 0x1aa436486990f6d) (w 0x17f437b87748807 0xe242018a9906ae 0x2fb2201c3570bfa 0xf4472a89930392)) (q (w 0x100c05082a3042a 0x17f44398e49105e 0x16dc00e8491094a 0x17ac2ff85f91356) (w 0x17c4015815512ba 0x3242f980270712 0xac122880082ab 0x55444c89ab05aa))) (q (q (w 0x1c3422441558482 0xb4c70683d68393 0x61e09e81868483 0x28641ef8ad304f5) (w 0x1302122c1550b32 0x1c43b942a39b42 0xb56013832b0142 0x313c54d82a3132d)) (q (w 0xb6421c8eb50cbe 0x359471f858d184e 0x1c40508ba70716 0x19c0aa80270712) (w 0x17ac05b877305aa 0xd5c52c81c88547 0x392443888eb01f2 0x9c1c480b70716)))) (q (q (q (w 0xa8c2df81550b32 0x17ca151c5ff105a 0x396415185b9016e 0xa8e2ff87b4816f) (w 0x2a6c29440b7816e 0xe2409e8c270872 0xb560aa827f004e 0x32fc260850b1405)) (q (w 0xba416782448657 0x2e9c6db43d19762 0x5540c38439048a 0x350c05b83e887af) (w 0x350c16d82451aca 0x9121efc2e91326 0x5a404e838b05aa 0xf7c1eb8187174e))) (q (q (w 0x10602080b707d2 0x61e02080b700e5 0x320c629802f0655 0x32e4648805f0be6) (w 0x16ba16ac15502d2 0x35941288ded13fa 0x27416a80411d1e 0x55402f827b030e)) (q (w 0x34f454e81288657 0x55404e82d50082 0x2760c3832b02ce 0x182c1ee80f3088d) (w 0x208c4c186c7155e 0x1e8c3e1881d0ec2 0x121c045863d0da6 0x96402c8a591716))))) (q (q (q (q (w 0xe405b80270712 0x4a60208cbd013a 0x20a4469808b0cc5 0x10409487b11122) (w 0x39e43318e9c8253 0x3a3469e4187919e 0xae417383d085ab 0x25cc0d781f702ba)) (q (w 0x35c0aa805f0082 0x338c16a809d0202 0x1040aa812900be 0x55402f817281af) (w 0x4a60aa805f1522 0x37b454d87070981 0x9fc094831715f6 0x2864013838904f6))) (q (q (w 0x27400881550b32 0x5a4039409d81ae 0x2dc02080d7013a 0x150c1f785668083) (w 0x53417b834b16fe 0x25da039c1550082 0x166450c8215166a 0x2760aa805f0082)) (q (w 0x16bc03983fb02e1 0x9f404e82b51642 0x28045c68b5f0c82 0x5342cc8a1900be) (w 0x1ce02080c902aa 0xa3204ec0710eed 0x10413e8aed01ba 0x379c00140b782aa)))) (q (q (q (w 0x282c05b824f05ba 0x53403982e903be 0xd6a001c1550082 0x17e402c40b79bce) (w 0x1f1c65587b881af 0xe5400c833910ea 0x18a435780970dee 0x7ac32886570d92)) (q (w 0x20c404e87771652 0x35c2f587e7110e 0x524001820100b2 0x1040aa814d0712) (w 0x219a001c02700e6 0x224404e86ab01ba 0x21d40e584231652 0x77c1c489a70686))) (q (q (w 0x9ec13f80ad004e 0x53403980d70006 0x144a001c1550082 0x14cc0d4856318fe) (w 0xe24451824509ca 0x12546da814d004e 0xefc0208215062e 0x660aa80730006)) (q (w 0xbe462885430ac5 0x16c406e843f05fa 0x1ccc129827d09ca 0x7ec5208d571bba) (w 0x166450c80270712 0x85450589770192 0x5340398003077e 0x16f2013c04102aa)))))))) (q (q (q (q (q (q (w 0x46413e8ddd0032 0xc1df85f3004e 0x1040a680c900e6 0x1a34550400382aa) (w 0x114c3c54019919e 0x1224243842b1cf2 0x288c51840278802 0x1664d287388083)) (q (w 0x7ea020c04118b5 0x19d42af4073995a 0x28cc298850f0ac6 0x5bc0c485948193) (w 0x3765c285de81af 0x17e4094cd6910e9 0x29f20aace59038e 0x5be42b889b0252))) (q (q (w 0x34fa0b8c01f0c01 0x30ac1c941739d4a 0x9161458aa483ef 0x9ee44e8e550bc5) (w 0x7fa107c213041d 0x90c50a427d9c12 0x10cc2208a06856b 0xc1425842d5885e)) (q (w 0xd3c1828694862f 0x1b72195c3a70752 0x1e219cc8e701fe 0xecc41643438006) (w 0x58e109816286b7 0x1d4a109c0ad0475 0x1c40e443d187b2 0xf7e1ab839287af)))) (q (q (q (w 0xd921f4c51b14e1 0x86474a404f809e 0x25fc517837287df 0xf9a201c9e91256) (w 0x262460f43e7815e 0x274220ec3d9182a 0x2a844678c3908aa 0xe346d58ab28873)) (q (w 0x10dc36689570eea 0xeb41d783b10862 0x1d8c5c58aa111da 0xe363aa87590ed6) (w 0x3cc0e081e10c99 0x13f4537801f01ee 0x1be438a8c551a92 0x1b4c36c89830d8e))) (q (q (w 0x1dcc52c851b175a 0xd5c23083890ec6 0x235431f817e8383 0xec41c78431086e) (w 0x2e2c55085ef075e 0x7042a3838d0ede 0x17e414a876b0ec6 0x22b20bfc75508c2)) (q (w 0x1abc3b3839708f2 0x2a8447684230856 0x1a641e7876102fe 0xd5c23085f9088a) (w 0x5fe2fc8c970eaa 0x1b4c0e0898307bd 0x1dcc52c8bad0e16 0x1da0e0c4610712))))) (q (q (q (q (w 0xe4c62a801f0c42 0x3dc07986d31306 0x1de1ab8a87090e 0x2534222829b09f1) (w 0x1b4c36a86c70df2 0x58c0af41e186ae 0x158c28c81e11a62 0x1d8410a8077075a)) (q (w 0x5fc04582e31a36 0x1d8c3b680030ebe 0x17e42df83890eb2 0x102a03bc1c108c2) (w 0x57e35c893d17ba 0x58e1b5837109f1 0x5fe48983831565 0x706415848f1051))) (q (q (w 0x273a0f0c1990495 0xc24555429b86be 0x10c189868886d7 0xccc1ee83d3062a) (w 0x123c6a4839702c6 0x1ab41ab83df0e8e 0x23b436685ef0dfe 0x244c0c48a6282c7)) (q (w 0xf7418d43718dd2 0x111400f803d07b2 0x1b1c1ef889f1a92 0x233a18dc3571306) (w 0x1cac2c4438d876a 0xec62618be0875f 0x126c434899d10b5 0xdc46744418942)))) (q (q (q (w 0x102e360840a88cf 0x11c62fe85f91c91 0x125e005807f1711 0x18e40058c611609) (w 0x34ec6b881d1037a 0x11ba24dc977042a 0x3232217c459085e 0x10bc22e8c2916d6)) (q (w 0x1c3c14283b308de 0x1cbc2d184cf0e7a 0x17b42884459918e 0x12be1ec861688bb) (w 0x1ba225ac577140d 0x3092267cad3152e 0x321464a8be3005a 0x13560528302805b))) (q (q (w 0x141e51380871b89 0x13561918a2709a9 0x17cc08e811b1d65 0x1bba285c5bb0362) (w 0x7fc01781af149a 0x9dc249450f8982 0x2c2f882c103fe 0x4044b881af00f6)) (q (w 0x1a4c2c3813284ef 0xefa249c4c70992 0x15fc33f4513970e 0x3cc5558517817a) (w 0x79c18383db1986 0x1efc40786d50856 0xd641a887a10f02 0xb8c038839517ce)))))) (q (q (q (q (q (w 0x32f424386d31306 0xdc68d83b50bd6 0x145a0f3c0030b7e 0x1f1c0798aab0862) (w 0xed4557830908e6 0x79c5a5807887b7 0xb8c0388ced0b76 0x121c36989830712)) (q (w 0x32f401b8d1b076a 0xc28985bf0bd6 0x174290837883cf 0x169c2c28aa90dda) (w 0x17221bcc5eb0516 0x1bb41f58287056a 0x20045cc83690d26 0x1064060842306f2))) (q (q (w 0xf3c305860d023e 0x3cc03383050612 0x315422280ef01ee 0x1ff41ab8d4907be) (w 0x18bc36c8aaf16be 0x1b4c36389830dbe 0x1fe428986d5129a 0x1e7c3dd87ef0fee)) (q (w 0x79c3f5877f08f2 0xed424386d71176 0x17ac65e80371a36 0x268a15ac5bf0006) (w 0xc1408f80db0922 0xf7c62a80ef00ce 0x1b1c4c187fd1a92 0xed424384790da6)))) (q (q (q (w 0x17ac65e80371a36 0x1e415a87fb0b7e 0x11e45af81e70006 0x30cc001851300f2) (w 0xed40f387eb0efe 0xdc2df8cbd1a36 0x32c57a41e78006 0xf643c182b58856)) (q (w 0xc0458517900a 0xb9c30d451d88a6 0x14a40a782be8a53 0x16ec0d88ccb1b5a) (w 0x79c01b83890a3a 0x1e444cc82b4829f 0x114c001814f1026 0x20144e987828a3b))) (q (q (w 0x20bc2bc89430006 0xe522a0c08b006e 0x153e03381f30e0a 0x124543834f070d) (w 0x96c2b8404981de 0x12e401c848d0dda 0x35406d8a9b0272 0x153c024811f0182)) (q (w 0x130c2d984231732 0xf246f28cdd0a4a 0x25dc100820d105a 0x1714161851905d2) (w 0x11e423283890b92 0x2014413881d104a 0x79c2a08ccd0006 0x260c36f862f0f06))))) (q (q (w 0x1b544a686d3138a 0x16fc3b083b5090e 0x17ac22980370116 0x182c07b810c8093) (w 0x2ccc5028c5f0616 0x81c10485c30266 0x20b42618a571c46 0x16042bf81cb0b5e)) (q (w 0x18dc38a80490aee 0xed424386df0db2 0xdc2f587610f06 0x1504045881d104a) (w 0x1e467e882908a6 0x126001808b0a3a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,183),(2,626470203840141374007291535531),(4,14794586003383372562438),(7,8412526041763293757582),(9,1026919682631073931),(10,571997215260455925765106925736),(11,80273610948624),(12,1135020364385681470),(14,139105067213032),(18,127242025229758921382625287),(19,1585405615890161744),(21,136354341511296),(22,571997215260460429914624344232),(27,639039),(29,52593992053775169502044206),(32,75566534713555744942579881),(34,262473514573408822846990909467),(35,124824321182498850242396171),(36,71029004047795085400883229),(37,792729753094414482),(39,121509860958351),(44,76473782489603823409397928),(45,1139513522277163178),(46,16616688715103144019930474951534026758),(47,136901748514982),(50,4888610422426859705388785952997515),(57,623997346519053198422153969806),(58,113809789468811),(59,4612167953620597448720),(60,14362787926),(69,516155),(70,138554572652590),(72,386607293668238145668766643469147292467217),(74,1139510772960534574),(77,1026923531190263976),(78,1134975281120272399),(80,11677450286),(82,999912930488664206),(85,75566054927062595078873230),(91,9298280541963484111024),(100,619042866094318578474507935924),(104,1612347497450889254),(105,16644055056),(107,623994626214580098034163835014),(110,1139548161054572717),(126,163425615864559321056148537350),(129,1585337445699518551),(132,1058449279075877039),(134,3166841946425577600608726120151796729356886022),(135,113809789468807),(136,71032915140390865480040511),(144,1053939631262097546),(146,1062978719843836079),(148,1135035757279961163),(149,94018043199622),(150,98416089710726),(151,124804368777350),(153,14905419600110310195234),(154,92918531571846),(155,95117554827398),(156,99515601338502),(163,194620672491619),(166,16980582641),(167,8671010114882996199487),(170,1135035762783297611),(171,11677581358),(172,1080981572138246225),(173,10847144907794660253702),(175,1022573836776966639199118090262),(177,174242352377299921535678531524588044828686),(178,130304208887976),(182,1116958682245210139),(183,100954604177827252956790798),(184,117570655692437422308712458),(185,9150666037728794869822),(186,1035927981128999046),(187,1540348726412509251),(191,1121528813870227632),(192,1139543212648169648),(195,1135024762432127038),(200,127558852821031),(203,2434136767347830231678982132613144),(205,2170465435547780508135207559380998),(207,10994520702001000833034),(208,10994736881380318609451),(209,623997044324487280412969009327),(211,226514227429464),(214,38689611206323248063561770),(218,139104597278907),(219,837765199746654346),(220,1053944579064430763),(221,1053937981860438154),(222,1053944578930204810),(224,1053968769124950074),(225,247606446115881703097323814922),(227,132504976629838),(228,27808651518889292021841934),(229,136905574195431),(230,1139544862318485692),(236,75566497648920365718945964),(237,1058470170803527855),(240,91277847448039477437923375),(241,34088149114895),(243,95665900970047),(248,842273747645841542),(251,1634850650502807566),(258,1080990361251618863),(261,75566571647587284057178284),(263,8892357563211104788655),(265,102266796662935),(272,761872),(273,75264672261101301957984437),(276,307042983687451524422865059874),(277,12322933991431280402446),(278,193522435817501),(281,851282596369686674),(282,102266796671155),(283,100067639189650),(284,1139547607070556311),(285,102266796662930),(288,1139513522142937256),(290,4464621029225755238425),(293,11142297321521979711530),(294,193521630543889),(298,1612416766616059942),(306,193522435842136),(307,3948013093976497405969),(309,3948013093976497332238),(315,6899906538516516003903),(316,396355254343573518),(317,75567014409974149989499000),(318,7637758287067730985106),(320,4464580474837332598801),(326,1121528813870301360),(327,76171551088751605766504582),(328,13577380161132188737607),(329,11585037196439035723823),(331,82209907568657337390530567),(332,32340979549720044529565710),(333,596758131740170865256349409478),(334,1414163272303001642),(335,1414163272303001626),(336,563013731203350588),(337,16107184156),(338,1414162721943142426),(339,34154847912501202261254158),(342,3800425643785501270038),(346,3394592767814343778329),(362,4237311749011205341691789795334883080027832354),(363,76472970648196653763477643),(367,1002755310541218761608228102150),(368,4722776358269860651030),(370,213859239903278),(377,21269798120544217709298349939899252770),(378,14794739153262386675778),(380,14295900366),(390,4464634533977927376921),(394,13355924648408021327914),(395,1612398074985766950),(396,846849518089044367295929499720),(397,68623565752791449333130867214169686050),(400,9150666051479267893455),(403,1040455772629491847),(405,549708249222920411018779361367),(406,8486475169636828995731),(412,71031734548770148404281482),(414,1139548161054507196),(416,130567825837508035028238344),(417,1753174),(418,4612208498113751253054),(421,16711819465),(425,68725382823965),(426,9224398960386234507403),(429,1080966170586767418),(430,129206576603275),(434,121509860958346),(437,17115838912021634537753400523654053894),(438,1630361895557636173),(439,4464621029226359275576),(440,75264524664630714949877934),(441,13651113082135461191735),(442,4722830383870988599310),(443,563016481123303486),(444,6450964474754342832662849329512058871797711620547793715702243963663611585091640311814),(448,132505983885488),(450,62128313196606),(453,16980467934),(454,576509136117153809),(456,11621728015455256625166),(457,1504246261309063182),(458,1504246261309030414),(459,1504245711217672206),(461,1139543212648177852),(464,117659959222411),(466,139102986395765),(471,15053101676479338151988),(472,1612416773058781282),(476,13651072556336153288754),(478,1058470719552610473),(479,12483674158),(485,579393721486876025016562384936),(486,4685801187413950132322926469759150),(488,38690090862201561695051801),(491,227808473242741080244338507793),(493,2556461500612599675925947429491438836067526339046404202513),(495,12322906976431257542670),(497,69521425955103986492752072),(498,118211392749703),(499,14363025559),(500,13577366650333239771216),(503,132506654998697),(504,127243722573444371188432916),(505,4722776358819750961181),(506,16443482301),(513,8458391277948605672387257171370010),(516,1540279456911474758),(517,1932092624492707862),(518,1540279456911376406),(519,1540278906820018198),(520,138546787082267),(526,27808651554922486080708630),(535,4612231016110411604030),(540,113258288316478),(544,24832032869),(546,1558296054712647754),(547,1558296054712647706),(548,1558296054712582170),(549,1558295504352788506),(556,11693407059938073197408822060331468197362728886306),(557,999901381925126279),(558,76171551088751611135631530),(562,2064605),(563,70374650413134),(564,576493741612089370),(565,999917324843294803),(566,12322888959833657434129),(567,508957341333971006),(568,128651518410858),(569,7017961338679986557122570189225990),(570,1396148323836420118),(576,72846451628415734097707150),(577,193520221225040),(578,193522637176920),(579,193522637176912),(580,193522637144144),(581,69521425950599287017750671),(584,1917155),(585,4549901937576752113299368082287969705744760866),(586,1884387),(587,8486434621845811880075),(589,623997044324487281512413577391),(599,319416036445043146317512499222),(602,1711502556964544572),(603,139104396050654),(606,4706091024657837483500576341147825),(613,2454431560583041301546289728946210),(614,71031291772857638706069642),(615,75264524642111064458494120),(616,1026919682966675598),(618,571995401465889127551577735270),(619,13282196222757367775272),(620,13282196226605859799080),(624,1121523315976626377),(628,9187528012779088347305),(629,1080992019110232232),(630,1117020816129196200),(631,9150666051479267508390),(633,102262970753082),(635,1116996623987441784),(643,69823472938063306794852454),(645,1058472918575865919),(646,9187564044324550647983),(647,571996610059554741268828577934),(649,102266796621887),(651,56221765641304286236762170),(660,1026924631440089256),(661,74962256293718159898493070),(662,122060220260487),(668,188030850195478),(671,1135039063399415980),(673,1135037413930401964),(674,8412557571358933221526),(705,114907555758142),(708,13724936103172250435636),(713,626472622134709627167821955244),(714,9298244509318174343337),(715,138554908508340),(718,1121528810581229622),(742,4612172455569883889693),(756,12322934006825852985414),(759,28455206974),(768,14351864145614343323654),(770,14499438098204019736582),(771,21269818378194717900985311825171283985),(772,14315123789751604543522),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(777,76171219020329538498928782),(778,4722645732437975711782),(780,3547451),(781,8412566580757278351528),(782,14499591230488700059682),(783,14647165183078376472610),(785,2048207),(787,117270416639030957860732957),(788,3514641),(789,3547409),(791,3547417),(792,126450682781723),(793,3416349),(794,3514653),(795,3547421),(796,9298280541963551113388),(797,219906553856046),(801,576524529481269298),(802,8633913992795529773222),(804,139105000104109),(806,163425616307353245215308726278),(807,3350827),(812,3547439),(813,1116991675178483832),(816,128106460790951),(817,68724845953053),(818,19940691831599649017217128282678812719),(822,3547447),(824,138546049163345),(832,28992077886),(833,3187043),(834,80273610948675),(835,3187015),(836,2028448957264014187361744988487686),(837,14647165200672710262850),(839,1035908187906162790),(841,15052993570294320398402),(843,247614002861602096447494873094),(844,1558295503815794717),(845,80273610948636),(846,1116972981198831736),(847,1053922586415644778),(848,262473514573395310948597170186),(851,3023183),(854,3481935),(855,3514703),(856,3187027),(857,4169378540207890579470),(858,619042866131243591819385503887),(859,68725584363582),(860,3383639),(862,4722780864069048655894),(864,3514711),(866,819723857564254262),(867,3383643),(868,3416411),(870,3514715),(871,35062833747485956266975279),(872,9150548929847785488473),(877,4722762843622621134918),(880,76473450479738993033724076),(881,138555109081181),(882,13208350699117684908079),(883,80273610948632),(884,1121528813870399654),(885,3449191),(886,3122240455364105195389349438561857214248787978),(887,8523413693231168536710),(890,139104597409979),(891,1504245711217238030),(892,3383659),(893,2973999),(895,3481963),(901,4169446095851568455709),(904,4722776358820086259734),(906,3481969),(909,227056936566834),(910,2616718072093635375570738139750442),(911,1139543212648317098),(916,13761568335255637671942),(918,11585118278274758623261),(921,136904768463029),(925,4722848421910810181674),(927,12322888959833657188366),(928,1932094273760083994),(929,15772115099),(930,102814740168732),(931,38689574245281106435366974),(932,75566497644411818020651146),(934,28186771518),(935,4612194984014522073136),(936,38689426666823268199686206),(958,16711835794),(974,4722762847470307754006),(992,819735405792378934),(994,837749804301860922),(997,927821796849270862),(999,963869287847886934),(1004,968374536943911051),(1006,31133086873890276648337425),(1008,262474119589653374185372729350),(1010,1053937981860438159),(1012,1135006073687965820),(1070,1116995522328051832),(1092,138555109974133),(1103,1504246261309063238),(1104,1504264403250921542),(1106,196819561537571),(1107,1540145),(1108,999913480378474635),(1112,153521189446297461233054695446),(1113,2941231),(1114,215419702899913913437641719833),(1115,136354877718617),(1116,136355548889177),(1117,3449209),(1118,6936818040514165268627),(1119,1657386792527921231),(1120,72540272047814361834250262),(1122,69521425950597084236365958),(1123,27717009470),(1125,38690090862199910749888537),(1126,999895334879584279),(1127,70374650413118),(1128,118207634554970),(1129,131956831207505),(1130,3481959),(1131,4722848424659320815654),(1132,4464634545523806371902),(1135,1026940026280878283),(1137,1058448728581857422),(1138,4612194984016132833342),(1139,1058448728514674830),(1141,16107044957),(1142,28723642430),(1143,193521630511121),(1144,113811266068646),(1145,127007553347719),(1147,11142315338119512449038),(1148,1139543212648267963),(1151,18777556488058128429460754557214982154),(1152,6862765304006381617207),(1153,139104060407995),(1156,614091105900292574227858055366),(1158,29922832695026112912244742),(1159,9224435015571264102539),(1161,1121528814205984944),(1162,8523422700980246069390),(1163,9335178533710799323338),(1164,13023977845517972111420),(1165,856721610538433558381347954714),(1169,3514721),(1170,3449143),(1171,2892123),(1172,11621863147636018077725),(1173,3416379),(1174,1134987379708313724),(1176,499761),(1177,78621121822766),(1178,14429905074),(1179,3481903),(1180,76473450479738993235148974),(1181,132502963167313),(1182,3383607),(1183,139105000005852),(1184,3449175),(1186,4722830383871055749134),(1187,8412526041763025109131),(1188,257522660594037599815785037846),(1189,2892119),(1190,3416445),(1191,2048155),(1194,113811266068650),(1195,14315123807345938333762),(1196,139105000005820),(1198,16980361403),(1199,137451504287917),(1200,1139548157229023386),(1201,70730388542092227409985708),(1203,139100771664026),(1206,102814740168794),(1207,1058448728581857446),(1208,999895334879674507),(1209,999901933358727307),(1210,113811198787734),(1211,16174776495),(1212,2580791),(1213,18136064257745605194104854),(1215,1414163272303042586),(1216,4722645736286467702806),(1217,3383631),(1218,4722780857471038791694),(1221,3394610785512998879258),(1222,1135004421198839854),(1223,136351656714294),(1226,9335178533709792370861),(1227,1040432130981970062),(1231,136354877939814),(1232,102816149790859),(1233,8523413684433464967302),(1237,16644964481),(1239,2040037),(1241,132505715417264),(1242,8855437073808765796494),(1243,16107872465),(1245,3449203),(1246,35062206468091818094813210),(1248,70730351734178520023285898),(1250,3383667),(1252,1711436585998450748),(1254,1035927975893524519),(1255,72846193346994698733568198),(1258,576493191587774490),(1259,4722911475605067776056),(1261,31131869222130632009891854),(1263,2028404384168011861222355525255174),(1265,1693419988129865753),(1266,8892375592454631850127),(1268,3416435),(1269,136343267500048),(1270,91277847263391892178780174),(1271,3039591),(1273,199027308986435),(1275,2941243),(1279,18740564079058214757646358),(1280,16174768301),(1282,85837127803408787347546131),(1284,13651644520636460253234),(1285,138554639859881),(1287,139104597401773),(1288,1396148323836420134),(1289,1121528814205796553),(1291,13208332681418425950255),(1292,1876088),(1294,932341339932147846),(1295,1126029114626760843),(1296,1085497266394464432),(1297,1126029114626662539),(1299,125908511481958),(1301,18136064262251954405949466),(1302,139100771729578),(1304,1058448728514699406),(1306,1139543212648267957),(1307,66526493745207),(1308,1666385743700254775),(1309,69822365953250156289835071),(1310,1135039612953878697),(1311,1139548160517701813),(1312,103915594293390),(1313,96218677321870),(1315,3416427),(1316,941364485729673359),(1319,626473224678613060278873997360),(1320,4722848401019082522671),(1321,131955757547609),(1323,111225898279992691517685777),(1324,16107814993),(1328,14020088508102268911676),(1329,75264524642109965081100456),(1331,1062978720112394410),(1332,508966138500808783),(1333,69521425950599287017750662),(1335,13577366650333239574576),(1337,1040449725315760270),(1338,999917328870465671),(1339,16711983320),(1340,9298276004824792498293),(1341,114363102478511),(1343,1130521717258764434),(1345,1558314196654440474),(1346,1026940026280837319),(1347,3357667750071486357530),(1349,67103352950441144355512523),(1353,16712106089),(1354,1126002722791047322),(1355,124806650757288),(1356,1117005965338992655),(1359,563016479780880440),(1360,70374918914110),(1361,4722780864068645797914),(1363,562999986703908926),(1365,2028466290842674116885172300431366),(1366,132506990739625),(1367,12322888955985366491143),(1368,13356005721448725102666),(1369,1121528813870252208),(1370,4722762847470978908182),(1372,71032804635589902595661994),(1373,12618608887587232473110),(1375,1040449725517127830),(1376,118211392782471),(1377,5973401616),(1378,4722780864069048614938),(1380,555387347823282905212107462991795080863752),(1381,12618036867212570648598),(1383,27918336062),(1385,1026919682631073959),(1386,119305400967230),(1390,4722645736836559159318),(1391,69521425955105635693084872),(1393,16106790940),(1394,16174776489),(1400,12550791341),(1401,13208413754460270772294),(1403,136904701575337),(1407,122056126677007),(1408,138554908500148),(1409,5050916749743495842775906939207887),(1411,38689020824942297481789462),(1412,15827788350986566361114),(1413,24898437182),(1416,84628054252211733247762454),(1417,1040450275608510671),(1418,1121528814205984976),(1419,25577393810344079191474197003519500690074068238353),(1421,999917878962151559),(1422,9224218816401273946282),(1423,940939013525417482114432458781),(1425,114852675792873177769017395),(1427,1540278906819895321),(1428,138552290541649),(1429,203426093613138),(1430,277331515939597768003812868140),(1431,4237315833064222388369022851401518292576829506),(1433,2535581007851665260734022372622370),(1436,75264524642109967228846280),(1438,1085496718383251629),(1439,4722780864069048655898),(1440,1139548160517611708),(1441,9335178537559492624589),(1442,9224435015574619922637),(1443,827042477460455760500823244872),(1444,12617900201),(1445,2048215),(1446,203424885522482),(1447,1135044009792274621),(1448,113652604392412726822567977),(1449,14020088512500718198876),(1450,999917878961135687),(1451,999917878962192582),(1453,136351656386614),(1454,13872496542763753201720),(1455,15772401851),(1457,8191196638075767931022),(1458,8560329705974532849870),(1459,132506990485680),(1460,75264524642109967430238414),(1462,111838108835818465202454612),(1463,623997044324487282064853745838),(1465,1585329197415915537),(1466,126451018653786),(1467,103916064104594),(1468,9224214310052061986962),(1469,98967590600794),(1472,619040748739955635969806680235),(1476,69520134529876093897367686),(1477,70374918848574),(1479,1053956125547159690),(1480,8560329705972183711912),(1482,8892393620597238235336),(1483,9224457533572756660429),(1484,1121521666105204940),(1485,137454725931210),(1486,136905372664009),(1487,5387070839944347246607),(1490,1139547609687875765),(1491,16979976365),(1493,576524530555174974),(1494,193521630543951),(1495,76171514195260714266558664),(1497,96768767647783),(1498,136905372663977),(1499,1139544861982556347),(1500,1058448728716075162),(1501,819750795531894807),(1502,1044962122311327951),(1503,1558295503815524371),(1504,102266795933759),(1505,104581381609634144050708506),(1506,112443752373287389384835154),(1507,76473782561672416254722225),(1508,139104932790485),(1509,136903694917813),(1510,131953543487662),(1511,114856808354456190638047292),(1512,8670987630975357599883),(1515,136903627759817),(1524,9298244509318241714379),(1525,9187564043225576104141),(1526,8412526042313250930856),(1527,1085492868750647503),(1528,131955220496465),(1529,132506990731433),(1530,100061799694365),(1531,13208332681419164295238),(1532,114852675792881974466011165),(1533,1044962120431968425),(1534,56826413423925238221193362),(1535,109412398870107956041179215),(1536,117571393638779157615820806),(1537,3039575),(1538,114363102445710),(1539,84628054112583101765001223),(1542,139104932831445),(1543,1116963082506813502),(1544,76473561182725831608721580),(1545,127008962429102),(1546,1540281106246066198),(1547,1540281106246066246),(1548,3394610784962370650134),(1549,27808651491857247890653213),(1551,12765561280206010277917),(1552,1139543212648112304),(1553,132507057856700),(1555,139104932790453),(1558,136353267327054),(1560,1126002723327918234),(1561,3394610784962773180441),(1562,576493741612023834),(1563,1666400589724794962),(1564,13825089564),(1565,8633913996085943459883),(1566,1116991675178483841),(1568,1058449279075868826),(1571,8744810635517526139046),(1572,8191286724913870004363),(1573,8486322025257252274310),(1574,9150639005139001679915),(1578,12322906976431257542726),(1579,4722780864069048614986),(1581,8670987641421523443850),(1584,1049465169229701254),(1588,1126003273486385299),(1589,16644055130),(1590,1040445325188653191),(1591,1666395640378646583),(1592,8892330556458291241158),(1593,1630433364417462314),(1595,134702389682322),(1597,15975159617400802197518),(1598,891425031574052344718489354278),(1601,98416425255046),(1602,1040455773166624934),(1605,1026938926433427591),(1607,9224214310052397531275),(1609,788210208669253766),(1610,69823804979453883109982342),(1613,62128447168559),(1614,508966137426739217),(1615,9298244509318241452204),(1617,103915594293383),(1619,6936818044360979538062),(1620,1035927973007777808),(1621,1558295504352665629),(1622,76171551088751611135533226),(1626,9224214306203972616334),(1627,138552290582606),(1629,100954161428869262558674958),(1630,2064477),(1632,1053955572905328703),(1633,3357703783266551832602),(1634,16643727388),(1635,16643735641),(1636,1121523314097250473),(1637,1058472918575866025),(1638,138555177099433),(1639,1117024664621293736),(1640,12987588794062849302586),(1643,8855473083357954695207),(1645,6863008546769201127487),(1646,6863008549519725232191),(1648,102260823253050),(1651,1139543212648366256),(1652,27717009467),(1653,1585335795895197713),(1654,827014676003959742973000204302),(1658,4612231004565203771417),(1661,122058341507227),(1662,15772344507),(1663,118210855911559),(1664,67102983853410288678289542),(1666,100067235807295),(1667,576510785451679773),(1668,68725651472446),(1669,98967590600728),(1670,1585403422101733468),(1671,16980304059),(1674,56826413423925238221193367),(1676,72846451601391937310212177),(1677,100067235586064),(1678,108202698242195238399959087),(1679,8191196638075767971982),(1680,1053941280395296874),(1681,9335178504020361101482),(1682,6936818044362321772691),(1684,1040457423172321486),(1685,127008962691278),(1687,76473782561672416254722220),(1688,12987642871350889021531),(1689,623997044324275582642374926505),(1690,96768768532615),(1691,932341341543014539),(1692,38689574240771459292577806),(1693,9298280541963685331113),(1696,576493741612130330),(1697,16980074672),(1698,96768768688143),(1700,12765628834750780792858),(1701,999897533634470030),(1702,1914089222441812010),(1703,1121523315976298665),(1705,16913465473),(1706,1116992769119412278),(1707,1026919682631098536),(1708,96768767614991),(1710,1130522268155568263),(1715,16644751449),(1717,117661569327182),(1719,12618608822715979259926),(1720,8486322025807343861928),(1721,616567892525618061064776859854),(1722,128657222615129),(1724,128104850071694),(1725,7932888164652555518086),(1726,1585405623944200320),(1728,8634076139426289926282),(1731,16711983318),(1733,1080977172481056822),(1735,119311374590152),(1736,15571009625),(1738,8191282208668248072326),(1739,8634008580482332213386),(1741,1080994218401956011),(1742,927840490828922958),(1743,8486430115490425069607),(1744,16846184619),(1748,130306155331784),(1751,80273610948701),(1752,1035930177266040893),(1753,70729023428980979902242951),(1754,16712081577),(1756,1121515066954801321),(1758,16175112368),(1760,960675626661731354803788120098),(1764,1035926881885814886),(1765,932341891634380939),(1766,8523413693231168536719),(1767,9150620988537844391975),(1769,623997044324487282614945054891),(1771,132502963200105),(1774,132503299317935),(1775,8597218666330316988586),(1776,15052993573043099418649),(1777,55501394686194537144536039476798283790),(1778,508963938672173104),(1779,1121528813870096557),(1780,932341341542989959),(1783,1121528813870252205),(1784,1040450275608486038),(1786,1927573629823279130),(1787,4722848400468722704410),(1790,113255738122257),(1792,8228058599376661692494),(1793,136905574031574),(1794,6040526935),(1797,1878064822395527218),(1798,139103590383803),(1799,70126220951324129169359015),(1803,138555109113945),(1805,1139548160047874252),(1806,16980590821),(1807,16980418783),(1808,8228094636420958159018),(1809,508966138500841551),(1811,1058448728514674843),(1812,2048143),(1814,1693423836756484184),(1815,136905372786904),(1817,579423041406286848841282044039),(1818,1103507265045233832),(1819,136351924822074),(1822,118210788769938),(1823,1080962878159519856),(1824,9298244509318241558704),(1825,138554169442397),(1826,71335294344913888814252206),(1827,4722780864068981342234),(1828,1053910490579599466),(1829,1558295504688332826),(1830,9298212957725321977899),(1831,16980517037),(1832,139103456174248),(1834,1139547057851531384),(1835,9335178535360402374837),(1836,16913399937),(1837,8855491099955487432747),(1838,114363102478534),(1841,16980238523),(1843,999913480378302603),(1846,16174776493),(1847,9335178538109449715900),(1848,1139543212648358057),(1849,136353266999374),(1852,138552827412569),(1855,614090803558139187331616596134),(1856,126450683027543),(1858,199018785882147),(1859,12483010618),(1860,8671005655820032925834),(1861,1080994214576505000),(1864,22482518078),(1865,12322906976431189925902),(1866,1085494517749383337),(1867,137451504263341),(1869,117660227149882),(1870,14362026012),(1872,576510785451704349),(1874,23690477630),(1875,119311374647495),(1877,7342380660919489773606),(1879,1040445325121503367),(1882,76473782584190414391574709),(1884,74962034941786029345333386)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2514689 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5c67e814f00f1 0xc04580490f86 0x1e8461987788093 0xc01b83891872) (w 0x124229800300f2 0x53c67e87a2829f 0x116a024c08b0092 0x1f120a7c47901b6)) (q (w 0x336c0a78c4b0366 0x29aa103c0030116 0xdc1c4811f0166 0x2ce06a800d08f2) (w 0x1b1c1ca83db0f05 0x121c36986d51306 0x1f0c22985eb130a 0xdc1da808b104a))) (q (q (w 0x2cc03387610f46 0x12ac0f3808b040e 0x32c58340b38092 0x17ac04587831d36) (w 0x22c4028453076a 0x1240598079061e 0x22c3b08003006e 0x85424a80728167)) (q (w 0x1ce0d885bb11c6 0x2cc039807b1d11 0xe242df80490956 0x295a024c1e7006e) (w 0x24645b940738d4e 0x13cc17480770586 0xdc2f5820d0f46 0x124415851b03ce)))) (q (q (q (w 0xb745a440b38116 0xba2103c00319ba 0x248c5b942dd8e66 0x80453780770e32) (w 0x20ac01b83b305ba 0x2cc10387a30092 0x13cc04585bf03ce 0x39044bb40b38116)) (q (w 0x2cc4168207842a 0x1240f3808b0b7e 0xc26d849a8167 0x146c2798e2285bb) (w 0x2cc26182dd105a 0x20ac0f385bf006e 0x1732059c08b0092 0xba416187a31c6e))) (q (q (w 0x146c05982dd8116 0xc2e04580491056 0x1c6449184f316e5 0x8043b083b714de) (w 0x22c024882b0616 0x130c140430b806e 0x1e0c2b083b78516 0x85416e87610a32)) (q (w 0x20140f3830b105a 0x22c059882f0006 0xd42698ac88167 0x193c30f8de1050e) (w 0x1a2216ec49d0c96 0x3b403580c3017a 0xd4269809701d6 0xb7a04bc49d0002))))) (q (q (q (q (w 0xf2c58b82a70186 0x4cc2928001006e 0x1ac02342a78a4e 0x182c02e835901ee) (w 0xa9c05e80e90186 0x127400080970266 0xb740d0862b0da6 0x8441068d21047a)) (q (w 0x20fc3d987710f26 0x149402488150fb6 0x149c6f286df0c5e 0x22c0f381df0aa6) (w 0x121c36c871514de 0x296410085eb197a 0xc01b83890a8e 0x131c1e540478b7e))) (q (q (w 0x15c42b9814707a6 0x225434185af0aee 0x96c143828b0c12 0x27146f284c3093a) (w 0x20542a985270da6 0x348411e87930fb6 0x121c36c871514de 0x296410085eb197a)) (q (w 0xc01b83890a8e 0x844024820d0b7e 0x16cc44a40e983ce 0x11c099c423086e) (w 0x1c54537879301d2 0x379424384c30db2 0x32f402485eb0402 0xdc1c4854714b2)))) (q (q (q (w 0xb2c0e140478b7e 0xfc05180fd0306 0x13f42a985cb003e 0x35242228e8513e6) (w 0x1c544a68c5507be 0x1b544c186c70df2 0x17ac04586d30db2 0x32f402481e703be)) (q (w 0x16fc1c4854714b2 0x146c01b8357093a 0x4cc074cbad007f 0x32f402480370986) (w 0x146c71140fd8b7e 0x51e2df8037197a 0x253416584b50b61 0x82436a88950796))) (q (q (w 0x10dc21884351c46 0x1ecc3b88b731bca 0x32f40248037028e 0x3f607e84230b7e) (w 0x1e4c243803f028d 0x296465e80490bd6 0x16fc01b83890a8e 0x18040638c06807f)) (q (w 0x32f407480368343 0x3dc0b840e98b7e 0x1b6c3598c570146 0x28e01b85eb150e) (w 0xcdc65d806f1801 0x12742a383eb0d26 0x3cc08281a082e3 0xd441ac81711986)))))) (q (q (q (q (q (w 0x60c304860f0146 0x32742e282cd0596 0x151c52c85eb0b9a 0xfc07e80370712) (w 0x20fc3ed8815093a 0x1b4c4c186df0c5e 0x1ecc5b986d5129a 0x32f402480e90ee2)) (q (w 0xa5a051c5bf0006 0xcfc26b41058066 0xa8407684930b0a 0x182431382830176) (w 0x1804305860d0de6 0x2cca076c49d0c0a 0xb2c07383d5067e 0x281405c80c3088e))) (q (q (w 0x205401f80fd01e6 0x18dc317883f0fb6 0x2dcc36986c70dbe 0x12407487710f66) (w 0x28c2df8003197a 0xd6407b8a868173 0x2e407640e7806e 0x20fc3ed881501fa)) (q (w 0x41429285270c5e 0x1b7c31580a30a96 0xfc3b88cbd16e6 0x12407487b301ce) (w 0xdc1c4854714b2 0x25a05cc0030b7e 0x14942a580b9050e 0x1b7c315862f0146)))) (q (q (q (w 0x20fc3d9877116e6 0x12407488150fb6 0xe242a38a59197a 0x3f42df8003006e) (w 0x2ec0484097807e 0x30c30086090c4e 0x3322000c0010dda 0x2abc012888b060a)) (q (w 0x2814300803300de 0x2bc416182cf1a42 0xa2c304889505d2 0x412f82610506) (w 0x82431786371306 0x1b4c36b85270a4a 0x29a40738de50dbe 0x21ec3d9877116e6))) (q (q (w 0x51c40a87db107e 0x11c01f80fd012e 0xdc1c4854714b2 0x2cc65e804903ce) (w 0x14a2000c5bf0006 0x964bb88951a76 0xce10a887d0516 0x9201fc52912ed)) (q (w 0x224c10a80330502 0x3a012c87d0ee2 0x148c4868d79047a 0x69427e8315193e) (w 0x8546de81fb031e 0x2cc02481e70b7e 0x1e2019c03706ae 0x304065811f08f2))))) (q (q (q (q (w 0x11c1418b10808f 0x189c2e685230c12 0x3cc300803310fe 0x3524033801f01de) (w 0x39c0128c5507be 0x32f402481e7006e 0x1b7c31780010b7e 0x1b4c37c86c71306)) (q (w 0x24600180b304ca 0x12401b80770ee1 0x7c502803280ef 0x33b43138c5500ce) (w 0xb944078817102a 0x18dc4c186f90122 0xe2413286df0da6 0x32f402481e703be))) (q (q (w 0xed407380010b7e 0xce001803700ee 0xd5c62a8b550889 0x139c01f409188f2) (w 0x21f40998893112a 0x10dc21580790122 0x1b1c4c180370846 0xc2f584870da6)) (q (w 0x1dc1da8033012f 0x2cc65e8001006e 0xce2df81e70092 0x48c09383150fb5) (w 0xbac62a883e8147 0x1be405180330173 0xed424386d31306 0x12401b85eb00ee)))) (q (q (q (w 0x1eca019c5bf197a 0x1e6c3d287570c0e 0x11c14380ea8177 0x3bc07980090c76) (w 0xf7c6a48067003e 0x26098803718aa 0x77c00480251029 0x22c05d80e7006a)) (q (w 0x1b1c4c186df0c5e 0xdc1da84870da6 0x2e400185eb197a 0x121c04b86d31306) (w 0x2ec03b8033076a 0x79c01b85eb0116 0x16fc0598cbd0092 0x35e401f40258002))) (q (q (w 0x19c0fd81a5193e 0x1e543bc826b042a 0x943c787930eaa 0x16fc059804903ce) (w 0x2bc464f40258002 0x2205cc5bf0067 0x1bcc1bc84d9006a 0x3cc19b8605008e)) (q (w 0x25c033806f01de 0xd5c135826718aa 0x210444988170f2a 0x127400081e703be) (w 0x18bc36c80e7004a 0x22ec36389830dbe 0x1b4c37c80a30dae 0x2ec03b83b5090e))))))) (q (q (q (q (q (q (w 0x17ac2df8cbd0116 0xdc02480030166 0x410a80b88003 0x130c059804903ce) (w 0x3a946984001804a 0x268475c80010b7e 0x68c2df80331aa6 0x1082004c5bf1b7a)) (q (w 0x5b43db40258232 0x1fc34e4033905e 0x48c09384fa8093 0x1174656810880ef) (w 0x258204bc5bb0362 0x20c0a740a38b72 0x2ee10a81fc8173 0x327a004c2150011))) (q (q (w 0x62c32240e983de 0x113455040eb8276 0xeac02a89c081db 0x41626d8dd281fb) (w 0x4260fe86610751 0x1592093c39b0301 0xe7425c41098212 0x2792098cab309b6)) (q (w 0x238c0ed802918c2 0xc7c638402992de 0x51e0c68bfa8267 0x8aa0b6c5591bbd) (w 0x43c5407380e6 0x390417441718f32 0x686755841e8307 0x2ffa0d1ce9118a9)))) (q (q (q (w 0x2ecc14e41c3891e 0x89433686191422 0x113c228895683cf 0x1e5c0a687948413) (w 0x1e64115c5fd0bfe 0xce41d4425b8bf2 0x45408b833d136e 0x16e450f81db06ca)) (q (w 0x97e0da82d31882 0x98616981011881 0x984096816b1c4d 0xaec634825f092a) (w 0x16e46978c410362 0x253a12fc21505a6 0x944130c2bd0b72 0x90412f85b905a6))) (q (q (w 0x97e16982e90422 0xc12f81a500b5 0x99e2ff881684bf 0xba2140c0cb04b5) (w 0xc02d82d3039e 0x51c7538af6852f 0x16341ff82411a86 0x51e14b84951c06)) (q (w 0x350c0c683f90b69 0x16e41698241067a 0x4f47458d428543 0xa860a686f50542) (w 0x440dd8b4508c5 0x762153c3ff18ee 0x2c7415382bd0e86 0x51c150858d0bae))))) (q (q (q (q (w 0x97c16985b90006 0xf644e64147852e 0x21c2150c6430c2a 0xec05042a78bfe) (w 0xee00187f5012a 0x2563aa8c9d0f29 0x98616985b904c1 0x205c43888eb1865)) (q (w 0x119c68d8a4e8597 0x25416585ff193a 0x1e423d8d9114b2 0xa9c7058650812b) (w 0xdc0ab82a103d2 0x47c68080670712 0x12ec03c8095043a 0x4445e81bb0a06))) (q (q (w 0x98463b82b1001a 0x6340c4818f0402 0x14641208b1d1a86 0x6d44818ba50aee) (w 0x16e4001814d028e 0x25614b825f05a6 0x51e3ca80cb102d 0x55e3fd82e31025)) (q (w 0xed40388bbb0559 0x55c1878d1b04f2 0x233a0abc003006e 0x2546b381570456) (w 0x62612f800300f2 0x6241da86230f0d 0x20220c4c5b90eaa 0xc2dc83b50c46)))) (q (q (q (w 0x32c4c7875f119e 0x2546b381570312 0x626001825f00f2 0x1ab4139846d13d5) (w 0x103436186bf0cda 0x2152130c153061e 0x9e62dc828b0c46 0x169c150c44d0749)) (q (w 0x398c6168855090a 0x19ac49e89230e5e 0x54c130827904e6 0x2546b381570142) (w 0x62412f800300f2 0x398c1c6884e84f3 0x55c13c899f0ede 0xc03c80951ace))) (q (q (w 0x398c3c3427984be 0x9e43c8818904c2 0x2546b381570142 0x55e12f800300f2) (w 0x98618783b51569 0x1d7c1308e631011 0x6240ab898f1026 0xc04a80791ace)) (q (w 0x164c1288c1082af 0x2a820c4c5b903b2 0x20343d0898f08aa 0x1e404a8d55006e) (w 0x15ec1f842618006 0x3142038aab017a 0x11541708311060e 0x203c3df8079101a)))))) (q (q (q (q (q (w 0xe5440c84890dae 0x1bdc24486d31306 0xed424486d31306 0x1e46aa87a1131e) (w 0x1fac0388781012a 0x2f6130825f0006 0x1d7a062c5fd0911 0x16205ec003017a)) (q (w 0xa8435e405981da 0x1edc3d585fd07a2 0x57c0d381b481db 0x21cc14588cb0aee) (w 0x8bc095415f8e22 0xcac4b380a300fa 0x111c23d88f301de 0xeb41da86c9185a))) (q (q (w 0xf6460a8c330d76 0x17f43ba887308aa 0x34140af41a781da 0xc07681a70e22) (w 0x1de4388878a81db 0x97c03c80ed0456 0x359c05e81570006 0x2b9412040ed812a)) (q (w 0x3b614b82d301da 0x57e115858307dd 0x38342dc805903b1 0x3bc59f878a80b3) (w 0x7342268251057a 0x57c120805911f2 0x32c3bf822b05c6 0x16e403c8d6701da)))) (q (q (q (w 0x25414b825f05a6 0x16605e81570006 0x3b63c5842d10e5 0x57e206840f07b2) (w 0x69e47782210909 0x8ae491848511d6 0xaf401d82e311d9 0x230201dc2d30b72)) (q (w 0x303a0a3c14711d6 0x3dc3f042619a0a 0x33c066877b0ef2 0x5dc5938ac50aea) (w 0x1e413083d9182a 0x278c43940f79ace 0x15dc2b983d90f16 0x1ae407b844d036a))) (q (q (w 0x55c25581a70da6 0x97c14b818909e2 0x8ac391873505a6 0x359c4d58147017a) (w 0xc03c8059012a 0x1e4115803b043a 0x359c05e800304be 0xee02c80951356)) (q (w 0x31340a685ff1cb5 0x17fc2384095877e 0xb4c75a8b1c817b 0x17e472640f78b72) (w 0x66a04ac1df012a 0x52c0a88227043e 0x55e2f5827304de 0x26aa0bbc5f90fd1))))) (q (q (q (q (w 0x3de0018e5901ee 0x22420c4c095031e 0x17e4422419b8bf2 0x17e444341b5829a) (w 0x1bcc11f861c844f 0x123c13a818518fa 0x2dbc44881530dca 0xc2f5849102ae)) (q (w 0x2f40c9812303be 0x53411385990a8e 0x12445b741578312 0x64e6a981858006) (w 0x5da11fc5f90eed 0x17e42ce4261859e 0xea139c003131e 0x2546a982799a1e))) (q (q (w 0x11e4245811e852f 0xaa615482e88543 0xac66188a9502ed 0xaa415882ab05d1) (w 0x53404a818f1b6a 0x982154c189052e 0x23540ab426185a2 0x305436186bf0cda)) (q (w 0x96c06581b510ea 0x5342008e7904e6 0x55e2fc8189052e 0x7ac13a8067008d) (w 0x1b9437886590cda 0x5dc12885af0986 0xc2f58201042e 0x33ec10e825b029a)))) (q (q (q (w 0x1e423c80950552 0x66c0a9800302ae 0x6241398297029a 0x5541eb4273817a) (w 0x24b41f28cb71652 0x3bc07f81130202 0x55c03c823f0572 0x63c43a8cbd0006)) (q (w 0xa5c0a685f9012a 0x86413941578312 0x982139c1890552 0x6240a680951b6a) (w 0x64c1394095852e 0xa5c0a6809502ae 0x1b9204ac1df0312 0x206a0abc24b1166))) (q (q (w 0x55a0c4c0030bf2 0xa040c441939526 0x66c0c9818884e7 0x354c0bb82510396) (w 0xa5e10b82190402 0x11fc02380ef0215 0x174049809900ce 0x31c07180e1050e)) (q (w 0x220c3f187b70186 0x17f412d89eb1086 0x18cc492862904da 0x79432886530cae) (w 0x5344c782010bd6 0x365202ec23d0006 0x2edc2f0823b0be2 0x2e4426085590652)))))))) (q (q (q (q (q (q (q (w 0x267c049c491190a 0x77c02e814902a6 0x5344c78219043a 0xc04a80bd052e) (w 0xa044c7409984a2 0xc04c80790006 0x2f414b814d187a 0x26610c8217012a)) (q (w 0x11ec11d82131a95 0x38600180671532 0xb1c07a80f113bd 0x19444958293054a) (w 0x52c0a880e103d2 0x220c421821d0bd6 0x3860a6882f0fc6 0x1eda071c5eb1161))) (q (q (w 0x38c11e80bd01c2 0x874001814d131e 0x80401d85fd012a 0x2f414b814d187a) (w 0x26410c8217012a 0x944001809281c3 0x86410b814d187a 0x5240a9899f01c2)) (q (w 0x5344c7809901c6 0x77c00180bd052e 0x24e100821d012a 0x396204cc4a91c69) (w 0x4409040e18126 0x2f1c75a8b1d18ee 0x8d207ac0030b72 0xc4d580f5179a)))) (q (q (q (w 0x24e070809303be 0xba2070c4790835 0xb4c11a40938126 0x42e127800301eb) (w 0x20c20a5c5fd105d 0x3d472c42358bf2 0x96a07ac24f0006 0xa6413a8067008e)) (q (w 0x5da11ec0030bd6 0x9b66a98a3d1bce 0x2c414e89790479 0x8740018233046a) (w 0x34ea119c1890586 0x8cc130823d8432 0x624136819b02a6 0x2f407a810b1aa6))) (q (q (w 0x24e04a8093049e 0x390207ac23d1aa5 0x19e446a86e50986 0x2541738225053a) (w 0x8d40c482c3017a 0x9b207ac0f504c2 0x3d40cd84db0e66 0x273c0aa40f59aa6)) (q (w 0x163c38e823512c6 0x50404985af0aee 0x1bac2598305028a 0x13fc1a781530ca6) (w 0x194452380bd091e 0x77c0c2819b0496 0x3d46a982e90402 0x55a085c0950312))))) (q (q (q (q (w 0x6140cd810b0986 0x2540ef82e90402 0x3d40c48d53017a 0x36d473681768217) (w 0x3d608580f51aa6 0x24fa085c5f90f71 0x178a0aac4a5003a 0x30f418182d90b22)) (q (w 0x5540a6853d0a76 0x28fc0ea8c3c82af 0x6160a685e50ac6 0xc7c2b284910979) (w 0xfbc0c2815709ba 0x27dc14e41858006 0xb0c119c22501a2 0x137c25b423d8296))) (q (q (w 0x1bfc639424f88f6 0xa7426186790ac2 0x89417482c30466 0x263c05e8219091e) (w 0x762119c14d0006 0x52c136c5b905a6 0x93c4cf8dcf0466 0x77c001813b0bfa)) (q (w 0x5340e38093012a 0x26540ec423381ea 0x1464367424f8b72 0x16fc13d85e50aee) (w 0x53472a8003131e 0xd1c1e2890884f7 0x267c13d801d09da 0x52c0e3847b017a)))) (q (q (q (w 0x24c1198e55049e 0x9ee07a814d03be 0x115407c8d671315 0x1e40a688730f6e) (w 0x23cc4d183050006 0x5560018155005a 0x740aa855d05d1 0x55a0aac14d1caa)) (q (w 0x5540c285e5078a 0x93c0a5827b0922 0x53404981df1caa 0x8cc0e3847b01ea) (w 0x32c14584ae82ab 0x1e44c7825b1ace 0xb6461e41578006 0x17f40aa418585b6))) (q (q (w 0x80402e80e282ab 0x54c72782e9187a 0x77c05c8c95133e 0xa540c281c7012a) (w 0x3d40a6898f044a 0x1eda02ec4910006 0x32c6b38157083a 0xc4c7825b00f2)) (q (w 0x113402e8c6b0173 0x17607a814d02aa 0x52c2dc895f03b1 0x61404981df00ba) (w 0x76202ec0f5029a 0x8f2071c5b90c92 0x267c5a08d4302a6 0x2ab45f985630986)))))) (q (q (q (q (q (w 0x8640a68003131e 0x5542e8862282af 0xba20ecc0f5038e 0x8640ec81570baa) (w 0x25405e815500ba 0x1c4069405d81ea 0x54c112829902ab 0x2fcc4cf8003131e)) (q (w 0x2b94169814b0586 0x3d40a6805d017a 0x7660fb84fc82af 0x123c0f686fb09f5) (w 0x31aa0fbc5eb02a6 0xeb40a681d906ae 0x5540fb899f1d2a 0x25410c81570a32))) (q (q (w 0x5344c780bd00ba 0x31aa0abc00301ea 0x53406980bd1d26 0x8040f486570d5e) (w 0x1740aa80950bd6 0xba202ec0f5029a 0x55c02e814d030a 0x2e04516405d81ea)) (q (w 0x3d62ff882c81a7 0xa8c0aac0f9054d 0x7662ff8e3e82af 0x34a0f4c2d91d69) (w 0x15dc0c940d38b72 0x22320c9c48f0e3a 0x383c25d41f78bfe 0x8f62ff88528467)))) (q (q (q (w 0x24c069815701e9 0x120a0abc05d03be 0xb452c85ff11d6 0x16c42118c1700f2) (w 0x124411984e3054e 0x17400181df1826 0x296462a823c849f 0xa9c1b98079005a)) (q (w 0x15dc0018c130922 0x5242608305049e 0x1b0449189bb03ca 0x19ec33b89370d5a) (w 0x138c0ab82a50cf2 0x8940c981f70466 0x25400185eb01ea 0x34c02e84910402))) (q (q (w 0x2f417481df0126 0x24e02e800304ce 0x34e02e800304cd 0x6c06180691219) (w 0x7b42b882030506 0x15dc0f28a1104ea 0x138c25d85af0292 0x5e411280950bd6)) (q (w 0x80c14182288037 0x64c33284ff09f6 0x1dcc00d81f7091e 0x2543ef887f1082) (w 0x5e405e859900ba 0x24944dd825b0bfe 0x19e433b89370dfe 0x3d40ec8225053a))))) (q (q (q (q (w 0x16fc02e80950922 0xb4c16c82db0586 0x1744d580d30126 0x19aa00dc05d1cb2) (w 0x5042cb405d8e82 0x2f2c5ce830280d3 0x38bc54284be8127 0x6240a481530336)) (q (w 0x253c15e4095829a 0x89411a80d38b76 0x6c2f5892504ea 0x55e129814d0312) (w 0x30640c9c5f910e9 0xd3c182831d00f2 0xe9c1d48303197a 0x19c03881c708f6))) (q (q (w 0x17ac0ab865303d6 0x14c4254814d0006 0x2b7a0abc58f0036 0x7447228a671516) (w 0xfdc1748a01092a 0x2d9c48985630606 0x24c0bb82170a66 0x6c0ef8b99176a)) (q (w 0x26f20f2c4a9029a 0xb0c2fc88750822 0x85c50082e9046a 0x624273809302ee) (w 0x1e42548577029a 0x2cf20f6c00303ca 0x30cc43a4203842e 0x7b60f685b28453)))) (q (q (q (w 0x5dc04c809502ad 0x8640658a13047e 0x18e412d834b0402 0xfec2d5843f0406) (w 0xc0f2807903da 0x12a40a681890036 0xbf417b843e812b 0x235468e4157812a)) (q (w 0x9d45818669196e 0x8d410582250be2 0xbf425481df0bd6 0x1e400d80950a62) (w 0x5340c481530006 0x6c2d984c301a6 0x1e41398e2f0336 0x38bc24a814d0006))) (q (q (w 0x378a069c25302ae 0x1c9439086590d5a 0x2ae4533848d0ae2 0x237c1d6801b0bd6) (w 0x276c531819a82af 0x8940ab818f1b42 0x1c45a585bb046a 0x157c2d983c3196e)) (q (w 0x15dc0c481df0006 0x25429882fd0952 0xba411f82010036 0x5dc04c80d304a6) (w 0xc144a441e5829a 0x11e45af8b57046a 0x16ac26d819b02a6 0x6c2f581e50986))))))) (q (q (q (q (q (q (w 0x34c04a82fd0312 0x7960a681770132 0xf3c25889ef0ae5 0x7b65ab841b060a) (w 0x2d7c0f682250469 0x136c0cd815308f2 0x62400d84c30b56 0x25417e8577029a)) (q (w 0x2c00888c483db 0x55c6d081b714c6 0x17c42dd8235044a 0xf0c65b8b4b00e2) (w 0x3040f6855f0b66 0x80411f80d303ca 0x5dc04c825305d2 0x5340c481df0006))) (q (q (w 0x14c417e84a90aee 0x1a2069c01b012a 0x2ab2034c2fd029a 0x14c403480d309ce) (w 0x16bc034c01b012a 0x95c1fe843e812b 0x874112823504c2 0x3054361866d04ea)) (q (w 0x72c0cd81530bd6 0x5dc272818900d2 0x254211814d09ce 0x34e0a681930802) (w 0x42c65e80f908e5 0x64c11383130612 0x89413a866b0d9a 0x55e0c481530bd6)))) (q (q (q (w 0xc140ab829b038d 0x19a446a84b1114a 0x2d7c11a822504ea 0x66c0a985eb08f2) (w 0x129426181890396 0x6c034814d012a 0x34c03c8b990876 0x34e04a84a50006)) (q (w 0x55e04a84e51b1d 0xa7a0dbc071047d 0x2ae4161818f0722 0x6c2f5856305d2) (w 0x22941e9836a83cb 0x1bac60f84490962 0x7ac32886530d92 0x17ac0db81e50402))) (q (q (w 0x6241128153044e 0x1841c341b781f2 0x71c1af83c31cce 0x32f45af8235036e) (w 0x30c23c810b08ca 0x64c0ab825b018e 0x6c17e8531092a 0x1a40e5819b0312)) (q (w 0x2540a684a50986 0x1e2030c0d30182 0x34c0308b990502 0x12940a681890006) (w 0x18603485b1012a 0x3e403c88b504b5 0x8942d881931732 0x54c0a180690006))))) (q (q (q (q (w 0x280411a81890336 0xdec0a6810b0586 0x244c17481d114ce 0x85c00d85330ac6) (w 0xf64593406180c2 0x6c1c58e5880d3 0xa8a04ac47900c2 0xdcc39186cd183e)) (q (w 0x179422682a707b2 0xb6c50785370aee 0x1e400d85b704ce 0x25401d80f50006) (w 0x1072061c0611cb2 0x3052063c44d1b22 0x100c35d80d39b22 0x3e40c680cb018e))) (q (q (w 0x77c151821b04b6 0x1e400d85b704ce 0x25401d80f50006 0x30e03080c31cb2) (w 0x25fc33d86cd1955 0xc03c826707b2 0xba415180f90586 0x25401d80f50186)) (q (w 0x18603082a71cb2 0x11e401d80b90295 0x17942268c6b0716 0x39c40c2852f0b6e) (w 0x1846a9801b1356 0x3bc2248c6a812b 0x82c32880a30d92 0x85c10c824b0132)))) (q (q (q (w 0x49c0e6844d0402 0xc4c781df0bca 0x63c04a899f0a5e 0x26ac48b834f0e3e) (w 0x6c0308d530b6e 0x26416989388133 0x354c4d5801b03be 0x6e04a849500c2)) (q (w 0x6c05089771355 0x69407b40618bd6 0x2562f5801b0142 0x17ac00d8ba70141) (w 0xd5c22a81c88133 0x47c03380b9847a 0x2fc28380a914b2 0x95c11c83fd087e))) (q (q (w 0x6c050814d0546 0x12ac030858d0bd6 0x19c52c80b88153 0x8ec058811f12ea) (w 0xd3427580a90426 0x17c40aa85af054e 0x76475a858d184e 0x2d2400180f50132)) (q (w 0x2f42f5801b0142 0x266030814d0546 0x16e40f4809503b1 0x6c0508b490132) (w 0x256030814d0bd6 0x6c0508b4903b1 0x266030814d0bd6 0x18404a85b71cdd)))))) (q (q (q (q (q (w 0x2a45cc8c268153 0x2642c685e10a6a 0x2542db895900c2 0x17941be806280c3) (w 0x14dc0ee890f0a2a 0x16dc030820d0352 0x17ac00d80a1012a 0x16bc08e8d7880c3)) (q (w 0xe045f689ab0be6 0x28416c82db05fe 0x176c2db85eb0036 0x3034274406380c2) (w 0x21c51040958b5e 0x17ac00d80a11356 0xb6416d8bed012a 0x16dc2ee80631736))) (q (q (w 0x176c2f5801b0142 0x21c027409980c2 0x2642f5801b0142 0x3d460d82a2809f) (w 0xb4c161834f054e 0x5340c78061089a 0x2e6c04a8bec8133 0x16dc2ed82d905b6)) (q (w 0x1842f5801b0142 0x339a04cc09900c6 0xb6c61e89ab1af2 0x6c050806105b2) (w 0x13c04c80a98bd6 0x62c2b089aa809f 0x14442518a97012a 0x176c16c82db03f2)))) (q (q (q (w 0x6c05085b70bba 0x13c03180610bd6 0x125435a83c6809f 0x14bc0c085b71686) (w 0x2a44d58e711842 0x16dc027893f17da 0x17ac00d80a105b6 0x27fa031c06105b2)) (q (w 0x11c06940958bd6 0x45c03c82a71af2 0x1b0412d8479023a 0x6c050800304ce) (w 0x5546fa814d0bd6 0x17cc13380f50546 0x24fc5f68063029a 0xb6c1618003009e))) (q (q (w 0x28403082d305b2 0x13e2db85eb0036 0x13c10a821103b1 0xb6c2f5801b0142) (w 0x182027c06105b2 0x91c4ef406385ce 0x8c0ce8195013e 0x27cc2ba8571093a)) (q (w 0x34425984fb00ee 0x19dc46a86ff1376 0x25fc515897b0cf2 0x52428c81790586) (w 0x267c05e848f044a 0x3ac2b08c4702c2 0x18c02782d31356 0x6142f5801b0142))))) (q (q (q (q (w 0x167c019402380c2 0x18416988d501a2 0x91c30783ae8133 0x6541f584a10b36) (w 0xa742ba85710246 0x16fc04c86790e42 0x26624780610586 0x13e42ba844318d5)) (q (w 0x2640f387030e4a 0xb0c112848f0046 0x52428c8179017a 0x15846238161133e) (w 0x13c16989ab01d6 0x17ac00d80a100c6 0x16ba011c061030a 0x15c42bb82d301d6))) (q (q (w 0x123c11286771376 0x2f42488d4f03ee 0x284161804f12fe 0x5340ec85eb0036) (w 0x18416c82db0046 0x534151815500c6 0x53413340238046 0x8e0118003131e)) (q (w 0xb4c011814d01e9 0xb4c011814b00c2 0x13e6a9802380c2 0x284030c2151cb1) (w 0x18e01185eb0036 0xf1a04cc0231cb1 0x13c0bf8ab30696 0xf1c4d985b48153)))) (q (q (q (w 0x4f417c83830b2e 0x377c6b885650ac2 0x18c04c89550152 0x17ac00d80a10006) (w 0x5da031c04f0046 0xba42d88bb504a6 0x26410a804f0046 0x2a62f5801b0142)) (q (w 0x18c0118d3304c1 0x17ac00d80a1042a 0x74405440b1809e 0x28404c897700c6) (w 0x25da054c5eb0036 0x17ac00d80a103a2 0xc241a040b980c6 0x2abc0868aab006a))) (q (q (w 0x3e41e981c7047e 0x306c60f850d075a 0x32f42b18193140a 0x126c45285310216) (w 0x96c0bb84c30336 0x2e646da8639016e 0x36f405484230006 0x1ab430c8227036a)) (q (w 0x1b3431a867911aa 0x624112829d0cf6 0x8d41618063031e 0x28405c82e90162) (w 0x13c01185eb0036 0x52447881c6806b 0x66c2068095061e 0x1e412d828d0196))))))))) (q (q (q (q (q (q (q (q (w 0xa7433d86c1006a 0xb0c0588235044a 0x284001818905d2 0x13c01185eb0036) (w 0x2a42118063031e 0x6c05080610132 0x322a00dc0230bd6 0x3abc42e4023910a)) (q (w 0x235c0ed8894806b 0x31240a48305092a 0xdc03f805303fe 0x13e00d888f0712) (w 0x13dc15c80ad12e9 0x9f40a4898080a7 0x20641c4803700a6 0x13dc15c821d0006))) (q (q (w 0x38cc6f440538036 0x17413a4061810a 0xd3c15d8873043a 0xdc4e083ab0b76) (w 0xc40c84f70712 0x12c0f9814901de 0x2194018800b01fe 0xd462580530046)) (q (w 0x12c00181f308f6 0x7fa02ec05301fe 0x3fc02e8de90092 0x21c521404980a6) (w 0x47c060804880a7 0x3fc02985f1010e 0xb04641897480bb 0x3400880ff00ba)))) (q (q (q (w 0x372c042813680bb 0xafc32d81d51482 0x18e02e80531862 0x206402480cb0f2d) (w 0x7fc011816710ca 0x14c031808710ba 0x126030869c8047 0x16ec0248035009d)) (q (w 0xd602e80230be2 0xae00d802b092d 0x12e41d4855d199d 0x22640eb8064809f) (w 0xeb41cc874f00ae 0x13c1008389006e 0xac02984911b96 0x174024807f006a))) (q (q (w 0x16e444e85bb112a 0x2a9a01ac0230be2 0xf6401a83a7069e 0xac027832310ca) (w 0x1244024807f1b96 0x16e42dd889d10e6 0x14c02e80230be2 0x21ca011c389006e)) (q (w 0xae00d88951a72 0x2ddc06c8ca30a89 0x7fa01ac00d110a 0x21941e7852d14ea) (w 0x1d344dd83b90aea 0x2274439848f0002 0x31042f885b9112a 0x8744478035057e))))) (q (q (q (q (w 0x2c2c1dc40358036 0x227443988650002 0x38842dc889514d6 0x8c4478c691882) (w 0x2d41188c83043a 0x6c01a869d045e 0x13e01182a08093 0x22640b1820f1a89)) (q (w 0x220c42181c30b82 0x26ec2b888850fc6 0xd5c27c821d0e9a 0x6c2f786ff091e) (w 0xee4027886480a7 0xd434e80b51906 0x8743a689bb111e 0x316c44a88730036))) (q (q (w 0x21ca01ac4950046 0xb4c027c89d0002 0xd5201ac049006a 0xee2024c5bb1862) (w 0xc3c439815f1806 0x1f6413b88650182 0x223c0118855191e 0xd40248895043a)) (q (w 0x16e40274049910a 0x1bc3ba40498092 0x7142e0864d02c6 0x15c418a84f907ba) (w 0x1bfc1ab848f0aea 0x227443988951376 0x16e42dd874d0bde 0xa543f188831086)))) (q (q (q (w 0xe4011885503be 0x120404b40398036 0x14c44a8a230082 0x8c42a8885113a) (w 0x106439821d0072 0x22541dc87d910c9 0x10416b815d17a2 0x2214439874d1376)) (q (w 0xe46478c31092a 0xd4447821d0092 0x17045d540358036 0x17bc37f84f90e8e) (w 0xe600d83570002 0xc4c3458bf70345 0x1cec0cf864d0c96 0x6c3a686eb06ae))) (q (q (w 0x1040218a828083 0x148c01c83dd07a6 0x1b3437f84f90a42 0xd5c47685ef0e76) (w 0x123c44e88730002 0x2ee416088950b72 0x220c421888f006a 0x8c42a81df052a)) (q (w 0x3a5c32d40238036 0xd62dd81b11862 0x6c401a8ccb0045 0x8c040885c8047) (w 0x1edc13588728047 0x8c3ba889500ce 0x19c1da802a806b 0x8c0438855006a)))))) (q (q (q (q (q (w 0x1cf459140238eea 0x6c46384691546 0xd605988308057 0x124201cc08b1782) (w 0x10659c89130a66 0x23b2021c4911b99 0x2e7c3e540498036 0x32a40388d9e80a7)) (q (w 0x17612a85b280af 0x38bc34b8057109e 0x10d421586eb0776 0x1d3433184230862) (w 0x1e1c425803706a6 0x215c00d876500da 0x1860a680030f4e 0x38bc02b805d0edd))) (q (q (w 0x198c21186eb071e 0x346c3ab83530e9a 0x77c0308071013a 0x2f3400d814d0006) (w 0x39cc21c406183be 0x10e2031c01b006e 0x1c468d8755086e 0x6c54c81df00c6)) (q (w 0x1222030c0610006 0x6c24240638036 0x1b600d85a880cb 0x172a038c01b0b49) (w 0x6c2a8407f8036 0x25600d8486810b 0x1b6a04cc01b1541 0x6c56e409d8036)))) (q (q (q (w 0x2b600d8b068153 0x1a02058c01b118d 0x6c3a640b38036 0x2e600d8ace816b) (w 0x2c7a05ec01b0bdd 0x6c3a840bf8036 0x31e00d8ce88187 0x233a069c01b05e5)) (q (w 0x6c46b40d98036 0x3de00d8baa81eb 0x2942085c01b1715 0x6c683410d8036) (w 0x52e00d86148247 0x25120aac01b1c59 0x6c59741578036 0x57e00d8c3482bb))) (q (q (w 0x35020b1c01b1a19 0x6c1f941678036 0x5e600d8d7c82ef 0x2fe20bfc01b13ad) (w 0x6c1ba41858036 0x64e00d8c0e8313 0x391a0cdc01b1545 0x6c4ea419f8036)) (q (w 0x6d600d89008353 0x1cea0dbc01b05c1 0x6c0d641c38036 0x40e00d8102835b) (w 0x9a0e3c01b0f39 0x6c14840278036 0x61e00d81868393 0x190a00cc01b0031))))) (q (q (q (q (w 0x6c21c41d18036 0x5ce00d817283ab 0x232a0ebc01b1bed 0x6c4c241d98036) (w 0x77600d845883b7 0x3a820f2c01b0719 0x6c03941e78036 0x68600d81a080e7)) (q (w 0x69a0d1c01b0345 0x6c11541a78036 0x6e00d814683d3 0x24520a3c479083d) (w 0x2dc4bb41ed810e 0x53a05bc14d042a 0x63c0d441f78102 0x2d8c0188a7e8407))) (q (q (w 0x36c00684790be6 0x28b404b420b8102 0x12c096812f042a 0x12e0d880ff0202) (w 0x30c474b83bd152d 0x4be0d885bb0096 0x8541aa895518b5 0x4bc0928097094e)) (q (w 0x6c402589671862 0x1dda025c20b0b76 0xdc03f812903b6 0x1b4c36a80b1129a) (w 0x4a41c9407f82f2 0x158c01b89c9075a 0x14644c180b1129a 0x5e403f86d30daa)))) (q (q (q (w 0x8c0338087197a 0x186c7208d3b1af2 0x12c10a8dbd0586 0x1fe23c895d12ee) (w 0xb4c4ac80050145 0x1603f85b912ce 0x25e40680011035 0x21c4ba84971af5)) (q (w 0x33d40b741db8416 0x24b2011c0670046 0x83606a88d10002 0x260c011811f1712) (w 0x25c0b881790da6 0x76c52c8cbd02e6 0x12c001820b08f2 0x13a0b9c00500fe))) (q (q (w 0xae410e82710516 0x268428782e70292 0x47c023820d035e 0x1b4c33689830046) (w 0x25c0b881790dbe 0x2964001820b08f2 0x12440b98321197a 0x42c002807f0096)) (q (w 0x5cc1908a59197a 0x1403f804b0922 0x13e229810a8047 0x29ba0b9ccbd0215) (w 0x44388bcf1262 0xa1c1418dc0841b 0xda44ab86ed0392 0x108c5cc83d30c02))))))) (q (q (q (q (q (q (w 0x315422280f3008e 0x19c037806b0122 0x211443a81291786 0x1ddc44d87b902de) (w 0xdc10687e7110e 0x18bc4d78171012e 0x1b4c36389830dbe 0x1b544a686d90e2a)) (q (w 0x12c0018173012a 0x140118a59197a 0x444b404780fe 0x5cc023806b90de) (w 0x1fc0028a590096 0x26d45e58946808f 0xc8c6498a2709aa 0x124425584e1199a))) (q (q (w 0x21c4ba81db01aa 0x1fc0028023008e 0x12c001820b08f2 0x115c5848048800b) (w 0x4ac58e40238002 0x4e416985b90006 0x1d140778023125a 0x1f2c025869f12da)) (q (w 0x3fc1058101143a 0x1bdc3bb4005800a 0x1cb2023c8570252 0x6cc625404b9252) (w 0x2552037c00b00f6 0x21c5398a1d00aa 0x2f42478d4c80ab 0xdc427885100ff)))) (q (q (q (w 0x6b45ba84fa8123 0x3342094c0bd0dfe 0x1c0449189771d0e 0x208c0e085d3062a) (w 0x14140c781b90b7a 0x26320b7c08b03a6 0x25c174800105c6 0x16e400289351a0a)) (q (w 0x1bf44a08aca835b 0x427e889110ce 0x16cc07641b386ae 0x35bc25684230986) (w 0x13ec37e89410dd6 0x2164436830f091e 0x3b628c81290366 0x30408f89770fc9))) (q (q (w 0x14fc2a381ad01da 0x16e415b82af0566 0x14642f8812902de 0x2440e98505031e) (w 0x3b628c818f0a0a 0x108c094c3e315bd 0x4a20b7c5f10d6e 0x1ac0b741298be2)) (q (w 0xbdc076886f112e 0x74c2dc854305fa 0x35d4061416f8a0a 0x1ac437816f10c2) (w 0x14640c780910b72 0x5be28280ed1116 0xd0c43788cd1595 0x6f402881b90be2))))) (q (q (q (q (w 0x22c02486c103a6 0x1eca0d9c5051056 0x1f6440a81a901f2 0x20ac02881b310de) (w 0x222c0b781bd0372 0x63c28c809101da 0x412048c1d30a0a 0x12ea076c6e903de)) (q (w 0x14142de40e981d2 0x74c4bb81b882df 0x6ce0b785d30a0a 0xba20e4c41512e1) (w 0x74c0dc81db83de 0x82e282816f0ba6 0x13042f881c9184d 0x594005820b0dde))) (q (q (w 0x5bc04884911a9e 0x14428281d30372 0x1440ed852a80a3 0x13404884910366) (w 0x174c28281d30372 0x248c0bc404d82de 0x1bbc0d6804900a3 0x2442488b6f01ae)) (q (w 0x6bc15982af0016 0x1342dc853f0a8e 0x1fd2005c1d30a0a 0x13640180a10002) (w 0x1bba005c0030015 0x308c07440d783ea 0x14fc04884910376 0x2c0de82af0b72)))) (q (q (q (w 0x208a005c1d30a0a 0xd0a01ac08b006a 0x21c0dd4091883e 0xf0c1bf88a9074e) (w 0x74c28285f10a86 0x155c00e40e98016 0x3a42dc81bd1152 0x2c0e985050be2)) (q (w 0x16e445481bc81d3 0x3a46cd853f0706 0x17c428281d30016 0x16dc2dc86448017) (w 0x12ec0c682e881d3 0xa4c4e682c309de 0x2cc30c886f0922 0x2034112808b0b6e))) (q (q (w 0x5be0a485b91046 0x20341128a370151 0x16e4411808b10e6 0x6be0608003035b) (w 0x20320d9c4c501a1 0x28dc50841b98006 0x524001880d037b 0x22c43980b30cda)) (q (w 0x6f20e4c5b91046 0x22c43980b30cda 0x6bc0e4827f101a 0x2420dec5b91046) (w 0x15d42118405060a 0x17c4247836f15e6 0x3ac0b783be8123 0x21b427784bb031a)))))) (q (q (q (q (q (w 0x8940de82630122 0x72413f880d035a 0x2e446a89e9035e 0x21bc2488873017a) (w 0x208c04585b710e2 0x17c457f40918b72 0x23da0b7c0ef0182 0x19640eb816f1936)) (q (w 0x1eaa0d6c08b0166 0x191c14e861d058a 0x7e40ad81bf031e 0x1f44100817b01d2) (w 0x2cc30c822510d2 0x22c05081490956 0x1da2074c5b91046 0x17c408f893300e6))) (q (q (w 0xc1406080ef02de 0x1ca42c4407390e2 0x15d41f58249013e 0x59c27a819d0ae2) (w 0x3a404280730352 0x12ec26084c3035a 0x284413781490042 0x1f4441b84910b7e)) (q (w 0x2442cc887110de 0x1c54059866d044a 0x16dc05c89e9017a 0x862dc88230116) (w 0x2dec6138423034d 0x16dc2488d4f174e 0x22c024892300e7 0x75a04fc5b91046)))) (q (q (q (w 0x27c1df89ed02de 0x8942db886f04c6 0x208c04580b30cb2 0x3c43d5409f8b72) (w 0x21428f86090c02 0x1f4441b81e3007a 0x22c05e871510d2 0xf445388f6807b)) (q (w 0x75c14982c30486 0x5f430c865902a2 0x22c059866d04ea 0xf403980a0807b) (w 0x9d40a484bb0986 0x21bc2488021013e 0x19b4112809110e2 0x16dc02489230166))) (q (q (w 0x862dc88230116 0x13ac050818d01d5 0x16c4261834d0dca 0x2354048886f0b5e) (w 0x21b45048577017a 0x2e44f482250042 0x16e4411808b0b6e 0x1b9440240218372)) (q (w 0x26201ec82b1052 0x262039c5e7089a 0xecc04e40859d0e 0xdc415882d06ae) (w 0xe1440f40918116 0x8940eb409d905a 0x3a607c819e813f 0xec0458d0f1009))))) (q (q (q (q (w 0x3c604b808b100a 0x1e842118bf50131 0x250405a40f181e2 0x1ab405e4151982a) (w 0x5be743810a82b7 0x2efa0bdc3d903a1 0x85409340f381e6 0x22c12f882882fb)) (q (w 0x67626183e8831b 0x3a0d6c6c51035 0x294c00d41af9af2 0xe404d82011bca) (w 0x32f4200810b006e 0x11ec52c81728373 0x16bc26181b882e7 0x329c1718c77011a))) (q (q (w 0xd404b82cf057a 0x11ec2f88a5902e6 0x45c08e800300f2 0x4f423c8d870236) (w 0x3c41718098811b 0x136c717804d1b22 0xc65e808d016e 0xb64737408d88f2)) (q (w 0x11e42f8808d0b1a 0x36745348e3e811b 0x130c27184230a32 0x16bc2d885df01ba) (w 0x144c08540dd9c06 0x3760a680dc827b 0x176417484d11d15 0xb6c72880148373)))) (q (q (q (w 0x562f881b90bca 0x6d4246872318dd 0x108c0788b6503d2 0xc03c8af709c6) (w 0x134409e40f194b2 0x5422683f505d2 0x296406e857701e2 0x11ec2f8808d029a)) (q (w 0xec70f811d0006 0xf640bb401588f2 0x359c23d81d481bb 0x3a1c28b40f188f2) (w 0x54078808b1782 0x11e400180790076 0x3c601c81d4802b 0x39fa09ec00308f6))) (q (q (w 0x44451d84910176 0x46c08e847b08f2 0x5423d813d03aa 0x134404d80f08223) (w 0x4440468d87199a 0x474001847b08f2 0x296408540f1802a 0x7ec01c81651226)) (q (w 0x23400784d1196a 0x108c6b38a7715ee 0xc23d85f101e2 0x32f408b811d08f2) (w 0x85c02040f1802a 0x10666684cf173a 0x36a2088c2e3012d 0x10410b85610692)))))))) (q (q (q (q (w 0x5cc26784db1bde 0x11ec23c808d199a 0x3c402681111826 0x752020c003002a) (w 0x13408880411ace 0xc23d801501e2 0xa2c54f401588f2 0x32c0a8887510e6)) (q (w 0x2a7c12e81d08083 0x1e5c1ec81510af2 0x2363c0878b0f32 0x10604680410359) (w 0x1e2c3c1845501d1 0x32c23a408d8ef2 0x3340678aaa81d3 0x33e4dd80b4819b))) (q (q (w 0x1242078ca971a51 0x252c06241178362 0x46e4938094818b 0x476040816b03fd) (w 0x27209ec6c90171 0x248c03241519d36 0x5ce00a895c82cb 0x1bba0bbc0150be5)) (q (w 0x2aa0d6c52b010e 0x2ae07f8c6903ea 0x392c34f83570f95 0x4f407780ff12da) (w 0x3abc08b8326827b 0x6e61d08972822f 0x35d452983451cf1 0x355c12b8577038e)))) (q (q (q (w 0x8540f784ef1b0e 0x3f418282e90422 0x1e41c48037055e 0x12440538c830182) (w 0x32f407f811f099a 0x6e408b8a1d0be6 0x29e04380150006 0x29c0fd82e70571)) (q (w 0x287407f811f1906 0x21c00181b9022e 0x47414740a7802a 0x16ec0d888e70156) (w 0x5ac2878b628157 0xc0dc80ab0922 0x4f408f40fd802a 0x37a08bc0151476))) (q (w 0x7bc08b81131a4a 0x6e469586ef15a6 0x8440018079002a 0xb9c05580fd0922) (w 0x6e40b980a7042a 0x26a055c003002a 0x29c0fe81611a56 0x137))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8389353535),(1,183),(2,14429937839),(4,8892384588656890847323),(5,16846266539),(7,8412526041763293757582),(9,1026919682631073931),(10,1892575),(11,80273610948624),(12,138552290246718),(13,1080963973643960407),(14,139105067213032),(16,139105067204698),(17,4612167953620597448730),(18,999917328870719631),(19,193530958635088),(20,4888642615820090189410923829395631),(21,37782326473728379245256730),(22,571997215260460429914624344232),(25,136351925075995),(26,16912957503),(27,639039),(28,138550948839487),(29,16980295867),(30,886435798775119776134115835951),(31,1085492867072647336),(32,9298276005918666317886),(33,8634116675671562698895),(34,262473514573408822846990909467),(35,12323560077000763736078),(36,3506238),(37,37782326473739374294351901),(38,16912859182),(39,68725584298046),(40,235862157623502),(41,7600716159789226647567),(42,69823399115038421580660870),(43,8486430115488344629263),(44,139104395903163),(45,1139513522277163178),(46,13208990271837422796838),(47,136901748514982),(48,927841040919289871),(49,23623041104),(50,23623073880),(52,1540281106178695193),(53,138554169442367),(54,1693419987324829752),(55,1058472368484507787),(56,1693419988130267192),(57,9335151509361100783678),(58,113809789468811),(59,199018853261347),(60,14362787926),(63,486447590540820522),(66,102260487471162),(69,516155),(70,102260420362264),(72,72544183090823810928656447),(73,9187564041576375746741),(74,23623073872),(75,138550679429174),(76,6174736446),(77,623991603161963136830772969614),(78,8855364999164310569018),(79,481917599413035034),(80,11677450286),(81,139100771729562),(82,999912930488664206),(83,76170849995367824080887980),(84,279253966913945622),(85,69823362131478831370174606),(86,3394597274163891191830),(88,3383358),(89,3539006),(90,3440702),(91,136905372786863),(92,3407934),(93,132502896558222),(94,3473470),(95,114860719424487787185266717),(97,3800439155134609088574),(98,188574365057104),(99,3383355),(100,619042866094318578474507935924),(102,16617195862012337906097615702759587863),(103,3039294),(104,1612347497450889254),(105,2150187985563742837436975413739554),(107,571996610354788214841436921990),(108,5906235454),(110,409875950441291805),(112,118761685926038),(113,76473450475214502752567470),(115,409871550783922187),(116,11437373171306854801433),(117,8634125667475641458857),(118,623997044324487282064853688491),(120,69823915655414175849873576),(121,1558295503815548947),(122,481941789675601958),(123,63778251751486),(129,193522167414871),(130,76171514199766513923522731),(132,596754201993319784273983955086),(133,6174670910),(134,481918149437308975),(135,113809789468807),(136,138550679429167),(141,23287529552),(142,127005338452103),(144,1053939631262097546),(145,50033148256285),(146,1062978719843836079),(147,1139543212648005808),(148,75868581655987618347335880),(149,94018043199622),(150,98416089710726),(151,1058470719552610438),(152,75264524642109966758838415),(153,8892371097101610336457),(154,92918531571846),(155,95117554827398),(156,99515601338502),(163,118761685827734),(165,279249568330498086),(166,16980582641),(167,118209983398023),(168,8855401038963022479418),(170,206716307021912),(171,463901001410535438),(172,1080981572138246225),(173,2744382),(174,517249969260297448407461202620828797698114),(175,32989308600346),(177,193530691174492),(178,28790456408),(179,32989308706842),(182,72846525437937515333279914),(183,102259950600250),(184,16911949848),(185,16980435131),(186,1035927981128999046),(187,2048231),(188,193530959954126),(189,522467590393020466),(190,1139543212648005807),(191,544992735422562360),(192,1139543212648169648),(193,1135039612953886896),(194,14020088505352482938909),(195,138552827052094),(196,463901001343385614),(198,1139537161306816575),(200,127558852821031),(201,136345616597054),(203,2434136767347830231678982132613144),(205,414381199000584218),(206,13577853045690468229200),(207,414381199336128538),(208,549710667369743582500642865190),(209,3948013103325702045758),(211,23623245912),(212,32439284351002),(214,614090803558139187329536147590),(215,8597209658031483486350),(217,13208413754460539248678),(218,837717364815904823),(219,409875400215437334),(221,1053937981860438154),(224,1053968769124950074),(225,481939041164967978),(229,136905574195431),(230,1139544862318485692),(234,13825146942),(236,4464634531777159290905),(238,1393961290849851779343398601204040115268542498),(240,91277847448039477437923375),(242,48383813730321),(243,50033148280861),(246,8523422700980246274198),(248,842273747645841542),(251,118209983668359),(257,94012204048410),(258,1080990361251618863),(259,1135039612953886895),(260,14315123812294747291714),(265,102266796662935),(272,761872),(273,75264672261101301957984437),(276,76166901842630917818343449),(278,193522435817501),(281,8560329705972183736494),(283,100067639189650),(284,1139547607070556311),(288,1139513522142937256),(290,4464621029225755238425),(293,11142297321521979711530),(294,193521630543889),(303,16980074671),(306,193522435842136),(310,9335106446426121814188),(316,2072763),(326,1121528813870301360),(334,1414163272303001642),(342,3800425643785501270038),(346,3394592767814343778329),(357,8855256872091256487961),(362,4237311749011205341691789795334883080027832354),(378,14794739153262386675778),(390,4464634533977927376921),(395,1612398074985766950),(396,846849518089044367295929499720),(397,68623565752791449333130867214169686050),(406,8486475169636828995731),(417,1753174),(418,4612208498113751253054),(425,68725382823965),(429,1080966170586767418),(430,129206576603275),(438,1630361895557636173),(440,75264524664630714949877934),(443,563016481123303486),(453,16980467934),(459,1504245711217672206),(464,117659959222411),(472,1612416773058781282),(475,8596727708541870350353),(479,12483674158),(486,4685801187413950132322926469759150),(495,12322906976431257542670),(499,14363025559),(516,1540279456911474758),(517,1932092624492707862),(520,138546787082267),(535,4612231016110411604030),(544,24832032869),(546,1558296054712647754),(548,1558296054712582170),(549,1558295504352788506),(565,999917324843294803),(567,508957341333971006),(584,1917155),(586,1884387),(587,8486434621845811880075),(613,2454431560583041301546289728946210),(615,75264524642111064458494120),(616,1026919682966675598),(630,1117020816129196200),(645,1058472918575865919),(649,102266796621887),(662,122060220260487),(668,188030850195478),(714,9298244509318174343337),(756,12322934006825852985414),(768,14351864145614343323654),(777,76171219020329538498928782),(780,3547451),(781,8412566580757278351528),(785,2048207),(792,126450682781723),(802,8633913992795529773222),(804,139105000104109),(812,3547439),(817,68724845953053),(822,3547447),(824,138546049163345),(834,80273610948675),(835,3187015),(839,1035908187906162790),(844,1558295503815794717),(845,80273610948636),(847,1053922586415644778),(848,262473514573395310948597170186),(854,3481935),(855,3514703),(856,3187027),(859,68725584363582),(864,3514711),(867,3383643),(870,3514715),(872,9150548929847785488473),(880,76473450479738993033724076),(881,138555109081181),(882,13208350699117684908079),(883,80273610948632),(885,3449191),(887,8523413693231168536710),(892,3383659),(895,3481963),(901,4169446095851568455709),(909,227056936566834),(911,1139543212648317098),(918,11585118278274758623261),(927,12322888959833657188366),(930,102814740168732),(932,75566497644411818020651146),(958,16711835794),(992,819735405792378934),(994,837749804301860922),(997,927821796849270862),(999,963869287847886934),(1006,31133086873890276648337425),(1012,1135006073687965820),(1092,138555109974133),(1103,1504246261309063238),(1104,1504264403250921542),(1108,999913480378474635),(1115,136354877718617),(1116,136355548889177),(1117,3449209),(1119,1657386792527921231),(1122,69521425950597084236365958),(1128,118207634554970),(1129,131956831207505),(1130,3481959),(1132,4464634545523806371902),(1138,4612194984016132833342),(1139,1058448728514674830),(1141,16107044957),(1145,127007553347719),(1151,18777556488058128429460754557214982154),(1156,614091105900292574227858055366),(1161,1121528814205984944),(1162,8523422700980246069390),(1165,856721610538433558381347954714),(1169,3514721),(1174,1134987379708313724),(1180,76473450479738993235148974),(1181,132502963167313),(1184,3449175),(1190,3416445),(1194,113811266068650),(1195,14315123807345938333762),(1198,16980361403),(1203,139100771664026),(1206,102814740168794),(1210,113811198787734),(1211,16174776495),(1217,3383631),(1227,1040432130981970062),(1245,3449203),(1250,3383667),(1254,1035927975893524519),(1268,3416435),(1269,136343267500048),(1273,199027308986435),(1284,13651644520636460253234),(1285,138554639859881),(1288,1396148323836420134),(1291,13208332681418425950255),(1292,1876088),(1299,125908511481958),(1302,139100771729578),(1304,1058448728514699406),(1306,1139543212648267957),(1308,1666385743700254775),(1310,1135039612953878697),(1312,103915594293390),(1315,3416427),(1316,941364485729673359),(1321,131955757547609),(1324,16107814993),(1328,14020088508102268911676),(1329,75264524642109965081100456),(1337,1040449725315760270),(1339,16711983320),(1340,9298276004824792498293),(1341,114363102478511),(1355,124806650757288),(1359,563016479780880440),(1363,562999986703908926),(1366,132506990739625),(1368,13356005721448725102666),(1373,12618608887587232473110),(1375,1040449725517127830),(1376,118211392782471),(1377,5973401616),(1381,12618036867212570648598),(1386,119305400967230),(1391,69521425955105635693084872),(1393,16106790940),(1401,13208413754460270772294),(1403,136904701575337),(1408,138554908500148),(1417,1040450275608510671),(1418,1121528814205984976),(1421,999917878962151559),(1427,1540278906819895321),(1428,138552290541649),(1429,203426093613138),(1430,277331515939597768003812868140),(1433,2535581007851665260734022372622370),(1436,75264524642109967228846280),(1443,827042477460455760500823244872),(1445,2048215),(1446,203424885522482),(1447,1135044009792274621),(1448,113652604392412726822567977),(1449,14020088512500718198876),(1450,999917878961135687),(1451,999917878962192582),(1453,136351656386614),(1454,13872496542763753201720),(1455,15772401851),(1460,75264524642109967430238414),(1462,111838108835818465202454612),(1463,623997044324487282064853745838),(1467,103916064104594),(1468,9224214310052061986962),(1479,1053956125547159690),(1480,8560329705972183711912),(1482,8892393620597238235336),(1483,9224457533572756660429),(1484,1121521666105204940),(1486,136905372664009),(1491,16979976365),(1494,193521630543951),(1495,76171514195260714266558664),(1500,1058448728716075162),(1502,1044962122311327951),(1504,102266795933759),(1505,104581381609634144050708506),(1506,112443752373287389384835154),(1508,139104932790485),(1509,136903694917813),(1515,136903627759817),(1524,9298244509318241714379),(1525,9187564043225576104141),(1526,8412526042313250930856),(1527,1085492868750647503),(1528,131955220496465),(1534,56826413423925238221193362),(1538,114363102445710),(1547,1540281106246066246),(1552,1139543212648112304),(1555,139104932790453),(1560,1126002723327918234),(1563,1666400589724794962),(1565,8633913996085943459883),(1568,1058449279075868826),(1573,8486322025257252274310),(1578,12322906976431257542726),(1581,8670987641421523443850),(1584,1049465169229701254),(1590,1040445325188653191),(1597,15975159617400802197518),(1602,1040455773166624934),(1610,69823804979453883109982342),(1620,1035927973007777808),(1621,1558295504352665629),(1626,9224214306203972616334),(1630,2064477),(1632,1053955572905328703),(1634,16643727388),(1635,16643735641),(1637,1058472918575866025),(1638,138555177099433),(1643,8855473083357954695207),(1646,6863008549519725232191),(1648,102260823253050),(1651,1139543212648366256),(1653,1585335795895197713),(1663,118210855911559),(1668,68725651472446),(1669,98967590600728),(1671,16980304059),(1674,56826413423925238221193367),(1676,72846451601391937310212177),(1679,8191196638075767971982),(1681,9335178504020361101482),(1690,96768768532615),(1691,932341341543014539),(1693,9298280541963685331113),(1698,96768768688143),(1700,12765628834750780792858),(1703,1121523315976298665),(1707,1026919682631098536),(1708,96768767614991),(1710,1130522268155568263),(1715,16644751449),(1717,117661569327182),(1720,8486322025807343861928),(1721,616567892525618061064776859854),(1722,128657222615129),(1724,128104850071694),(1728,8634076139426289926282),(1731,16711983318),(1733,1080977172481056822),(1739,8634008580482332213386),(1751,80273610948701),(1752,1035930177266040893),(1753,70729023428980979902242951),(1754,16712081577),(1756,1121515066954801321),(1758,16175112368),(1764,1035926881885814886),(1771,132502963200105),(1774,132503299317935),(1775,8597218666330316988586),(1784,1040450275608486038),(1790,113255738122257),(1792,8228058599376661692494),(1794,6040526935),(1803,138555109113945),(1805,1139548160047874252),(1806,16980590821),(1812,2048143),(1819,136351924822074),(1822,118210788769938),(1825,138554169442397),(1828,1053910490579599466),(1831,16980517037),(1832,139103456174248),(1835,9335178535360402374837),(1838,114363102478534),(1841,16980238523),(1848,1139543212648358057),(1849,136353266999374),(1852,138552827412569),(1856,126450683027543),(1859,12483010618),(1865,12322906976431189925902),(1869,117660227149882),(1870,14362026012),(1879,1040445325121503367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2514689 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26a01fcdbd007d 0xae204dc1730156 0x16545f68ddd01ae 0x29c08a8c410922) (w 0x2ae10a8dbd0102 0x2ac30d8ccb1479 0x6b2055c2151b7a 0x333466581610922)) (q (w 0x3c45f640d78102 0xb3c05580a701ae 0x2ae0b9809b05ce 0xba206bc12f0921) (w 0x20406b86ef03e6 0x5cc053809b0156 0x2ce45b48b9c8137 0x5cc04d804c814f))) (q (q (w 0xdc1da80628137 0x2e2055c08b0ec2 0x21aa06bca61129a 0x13c43540df8002) (w 0x37e06f87e881e3 0x13a07ec88916b9 0x129c252855f075a 0x456229886a8227)) (q (w 0xf644a08b270f1d 0x387400e8021016a 0x337440884a50f9e 0x51400181430482) (w 0xc142f44117827e 0x21e451384b9109a 0x2212097c4a50946 0x2d5c53b830515e6)))) (q (q (q (w 0x12a4039413d8602 0x123c09e8423094e 0x21f405e86ad025e 0x2d437580210b6e) (w 0xc0a1824119ba 0x74440813f028a 0x1ce08b85f1094a 0xb0c0b380f90f5d)) (q (w 0x129400e802100e6 0x90441380031022 0x386c09f81450286 0x1e3a00ec2ff0602) (w 0xc4088a190516 0x45e56a8a7680e7 0x1fa40018cdd10d6 0x5140a1813f003a))) (q (q (w 0x4bc07e8884825f 0x28440a484bb1b92 0x204425284a300e6 0x209c063872f003a) (w 0x50c66e80b30cda 0x1ce09f81450006 0x22042af83ad01e1 0x129c2528cdd00e6)) (q (w 0x4fc00e87e90006 0x44a039c1450286 0x743f4886b0002 0x3c60a28143027e) (w 0x22041a2811714f1 0x21f4000845301e2 0x1fa403985bb10d6 0x5140a1813f003a))))) (q (q (q (q (w 0x2d7c5a9887c8003 0x29dc44286d108ee 0x2645d68423109a 0x50c09f801d0fd2) (w 0x2c439e86d3028a 0x4fc00e87e908a6 0x220443581450286 0x4fc00e80de80e7)) (q (w 0x1ce03981450286 0x22043f4811508dd 0x740a2814319ba 0x108c0398003027e) (w 0x38042f940df94ee 0x5146c3840101be 0x37e0008143027e 0x1cf4038828905a9))) (q (q (w 0x131446c83770e5e 0x20ec3ea8a27018e 0x337441388811022 0x1cc06f8889110a) (w 0x1fa443584530006 0x5140a1813f003a 0x1c40bd87ce80e3 0x5140a18cdd10d6)) (q (w 0x209c4088225027e 0x1cc00e80df1112 0x77454f40718006 0x204441d87d50932) (w 0x5140a18cdd0fd2 0x37c4448885027e 0x21340018073003a 0x22fa078c88100e2)))) (q (q (q (w 0x1f5414285a11666 0x1fa421788111076 0x4fc0a2814319ba 0x31c387872f16a2) (w 0x1cc00e8889104e 0x1c442683b30006 0x221407884331102 0x64443c407181be)) (q (w 0x19b40388b5d1422 0x222406380b30e5e 0x209c66e80df110a 0x128c0a2888100e6) (w 0x20442528143027e 0x2e5200ec01d0006 0x129c25282ff05f6 0x188a00ec389003a))) (q (q (w 0x600e884d0002 0x104c20b847716ad 0x105c1f3401d87ce 0x1e8422a824c80e3) (w 0x1ce40b875f101a 0x3312063c4450325 0x31c06c8cc708aa 0x1b341d483ad0b62)) (q (w 0x1f41c480370092 0x7417e83f706ce 0x104c1a7847b079e 0x24b200ec3e7082e) (w 0xd8c4688aa70716 0xdc1f380db003a 0x11ec05783cf0712 0x4641d5401d869e)))))) (q (q (q (q (q (w 0x7623d801d00e2 0x1a7c038c15301e9 0x322057c7c10d1e 0x31ea063cb970002) (w 0x15e0a580b300ae 0x4a020c1110081 0x45cc40138002 0x37e00089148193)) (q (w 0x1342078c00117dd 0x46ab40fd8002 0x3e000800e8227 0xb208ac0010799) (w 0x4267402d8002 0x24e0008092822f 0x6ba08cc00103d9 0x4140ba40018002))) (q (q (w 0x416001814d1a76 0x26ec17782f1186d 0xfa097c2e3016a 0x4bc3f7803f842a) (w 0x544ae8845147a 0x2441b412f89e2 0x28f412c849114c6 0x210c0a6884509e2)) (q (w 0x6640e1412f825e 0x22c17882ed077e 0xe7c419413d903a 0x14640338563072e) (w 0x291c0c789f303f6 0x12405c81c30d5e 0x13c417882ed05d6 0x207409e82150116)))) (q (q (q (w 0x314204413f825e 0x4141d688430852 0x21c4aa81fd0212 0x96410a82ef05d6) (w 0x2c4c00e8df0818b 0x46406a80548287 0x31b4062883500ab 0x35141cb40c5842a)) (q (w 0x1240e186af031e 0x4fc0628833028b 0x2074045813d042a 0xbc417682eb025e) (w 0xbac0a240c589e2 0x50a097c2f105da 0x28e209ecbeb0192 0x4fe06782ef05e2))) (q (q (w 0x16ec0bb41458116 0x31441f8145103a 0x5b410a8564818b 0x4fc40e81b1024a) (w 0x52e062849504b2 0x1be037847b18b5 0x227a0b5c13f1039 0x156c014883302b6)) (q (w 0x125417682eb024a 0x9640a5816b075a 0x235405e4029818a 0xa43f781530966) (w 0x31441e82f105d6 0x12cc6ac83968053 0x2d405e86eb0d5a 0x49617882ed05d6))))) (q (q (q (q (w 0x1e14065842b0fb9 0x1fbc00288350ec6 0x22c01b82e3103a 0xa6062883d0052) (w 0x1e143d284610569 0x1412f8835108a 0x20f4092814b85de 0x4ba092c215018a)) (q (w 0x854092881d0116 0x1582092c029107e 0x13e42618519042a 0x2f437586ff095a) (w 0xbac0928037016a 0xa441f82f105da 0x1c2092c0c5107a 0x20fc09287ef05c6))) (q (q (w 0xbac062883d0052 0x2f435688a08053 0x210417182ed05d6 0x2d7c41f40718052) (w 0xbb405e86ff1562 0xa442082e305e2 0x1fbc23d8e63108a 0x3140388832818b)) (q (w 0xb8c09f40718fde 0x1c6038881d0fde 0x20fc4f988ff0385 0x9a429c847716be) (w 0x12cc2ba84c9043e 0x1bac4dd86ff095a 0xa5405a80bd1282 0x20e417882ed05d6)))) (q (q (q (w 0x1c40ef82ef000e 0xe2401b80291082 0x20f41c4803702d6 0x3160a2881c800f) (w 0x19c2a488e713e5 0x12cc1cb889f0292 0x1bac35686ff095a 0xbb417580b5017a)) (q (w 0x210441e807105e2 0x31400388330052 0x4960a58070800f 0x2072003c0c5000e) (w 0x124092c08b024a 0x3bc2258836825f 0xbbc1768bb9027f 0x16c6918012828b))) (q (q (w 0x1a144228d370b72 0x63c37f8eaf1562 0x51441f81c3017a 0x210412c82f105da) (w 0x1b3400381250052 0x15d202dc071025e 0xbc402d821d019e 0x16e062812505de)) (q (w 0x14e4060813f12e9 0x1b0403882ef05da 0x37a062c12f0d9a 0x21c00380c501aa) (w 0x20ca003c05b00e2 0xbb417580071142 0x4bc35780291082 0x1c0018806800f))))))) (q (q (q (q (q (q (w 0x36c06a892c800f 0x32d4618800e8053 0x226a007c1b11462 0x18c35b80990ce2) (w 0x2b0a02dc0b10da6 0x16c0138a530782 0x2fc202dc0b10da6 0x1c604c80d908aa)) (q (w 0x53467383b7105d 0xd5c5e040c58116 0x58428c81c109f2 0x20ac32286f90ac2) (w 0x337406286d301d6 0x25dc16c87610156 0x393c3c18215006e 0x22c0a68e37100a))) (q (q (w 0x17ca055c0350006 0x38a2037c5bb00de 0x81c6ef8d79055e 0xc04d849500de) (w 0x97c002821503be 0xfc05589770276 0x444026403f8156 0x1be001803f009b)) (q (w 0xfc2898d0f00b1 0xc6a01fc06f0006 0x244036882b066e 0x38dc14582450716) (w 0x11e43e18805105e 0x1b4c3c1838914b2 0x33845d686d71176 0xfc41680371782)))) (q (q (q (w 0x1c04580030072 0x255c184818c80b3 0x32466e83691a9e 0x180410984190472) (w 0xc1408f83cf07a6 0x19c00f844501e6 0x33041ef835718aa 0x1641c5882b0922)) (q (w 0x2eb436989830d8e 0x1e8c52c8ce101ce 0x2f0423c81f7174e 0x20b43e188250072) (w 0xdc1c4808b0a26 0x7e003803f0006 0x14026403992ba 0x16423c803880b3))) (q (q (w 0x6d200fc003003e 0xfc01b838914b2 0x22c01d880500f2 0xd401cc01f0006) (w 0x1ac0ce84b8806b 0x1c64182850b0922 0x8a415680ad10da 0x10ac0db82cb02ca)) (q (w 0x25c0b88cbd0196 0xe401a8a59009a 0xdc1c4801f00f2 0x217a00fc03f0006) (w 0xed456140359d02 0xde00f81870032 0x2ca01cc01f0091 0x7c058403f803e))))) (q (q (q (q (w 0x1662158062809b 0x68a035c01f01b1 0x7c23e8209066a 0x62c02f406d800e) (w 0x7c054405f8b66 0x22e00f866280df 0x12a048c01f0171 0x7c04c404b87b2)) (q (w 0x26600f819e812f 0x6a054c8eb00c9 0x6e4318a530006 0x2afc64a83cf1699) (w 0x9d407280a88157 0x2840558cd71422 0x1b4c1128795001a 0x27a4059866d0162))) (q (q (w 0x2ae00f88170172 0x46407782031895 0x205c0558975010e 0x6e00d8003001a) (w 0x1b4c055ca530151 0x6c06a80ad8162 0x11e4235401b803e 0x21c405580a91956)) (q (w 0x294c03840ab8f6a 0x1b340554071803e 0x7c05880490da6 0x6c3da807101aa) (w 0x4400680888037 0x35407f8479023e 0x12600d882d000a 0x223466b81a11125)))) (q (q (q (w 0x2a42118df116be 0x96405886d30092 0x1405080d508f2 0x6e00f801b105a) (w 0x2b400d8003102d 0x7c0f5401b803e 0x1c600f82748093 0x1ada055c01f154d)) (q (w 0x7c05a40ad803e 0x2ce00f80bc8163 0x255a05ac00705e9 0x7c06140b9800e) (w 0x28600f80a0817b 0x132a061c00701a5 0x7c47240c5800e 0x34e00f80f4819f))) (q (q (w 0x42a06cc01f01ed 0x1c59640df803e 0x3ae00f8d0881cf 0x5fa079c00702b9) (w 0x7c1a940f5803e 0x42e00f819281ef 0x65a088c01f0335 0x7c0c34119800e)) (q (w 0x6600f8018824b 0x762097c01f03a9 0x7c0f2413b803e 0x51600f81e6827f) (w 0x822015c01f0055 0x7c0574007800e 0x15e00f8056815f 0x2120a5c01f02a1)))))) (q (q (q (q (q (w 0x7c04e4085803e 0x13e00f804e813b 0x23206bc01f01ad 0x7c03f408d803e) (w 0x54600f816e80ff 0x5ea02dc01f00b5 0x16ec007401f803e 0x56e6d98644801f)) (q (w 0x38a0aec5f11235 0x11dc08a40e385a6 0x5861d680de822b 0x1dc465480d30edd) (w 0x206c164815e81a7 0x57e61d87a1100a 0x34606888d50165 0x1bc01c856b0815))) (q (q (w 0x1be14580cb0276 0x20bc71b830d0f05 0x17e02f8db882d7 0x20bc41885790275) (w 0x5b61828e3c8277 0x21ba0b7c3291c79 0x244374145828a 0x7ea004c95d112e)) (q (w 0x3b610a80ed0262 0x3d6035893b01e9 0x21bc04b84550f65 0x17cc00485bc8263) (w 0x2644a8479029a 0x21441d981450f65 0x1e4c21b80091126 0x16ca0b8c1311aea)))) (q (q (q (w 0x5de0018d5d18c2 0x1dc46138ceb112d 0x21c0bb81fd01fa 0x50c2f9804d0da6) (w 0x2254004889302e2 0x108c6ba843708f2 0x2643787930262 0x50c21d84910229)) (q (w 0x69a07ec0090006 0x2844112807101ca 0x16fc4ae8e491056 0x54c23c85990f26) (w 0x13436988151116 0x24050803f0cda 0x172038c00301fa 0x11e400e8419060a))) (q (q (w 0x44402280aa803b 0x10d400e841b079e 0x2b402784230862 0x1bac03888971c86) (w 0x1e4c43d886f0162 0x222c0a984790712 0x205400480a101fa 0x53472140098006)) (q (w 0x25c3b883c11126 0x260048d7500d6 0x1ecc0a283b50ee1 0x25a004c00910a2) (w 0x225421b886f08aa 0x263c987b30012 0x562022c4790685 0x1762a3847908f6))))) (q (q (q (q (w 0x1e2c06f84550ef1 0x1924529405d80ba 0x11e473c85f100ba 0x1e24112801e80bb) (w 0x3a6a00fc78b08f2 0x17c3c0801f0076 0x342c23c84231ace 0x359c2bb858d00ba)) (q (w 0x359c2d884791cf2 0x2b2a00fc4790846 0x543c38035019a 0x10943bd878d08f6) (w 0x1e0423c8789084e 0x2ac01c86c10006 0x11e43c483d9003e 0x694050401f8f16))) (q (q (w 0x7c215804480bb 0x203405e8812803f 0x3c05040459012 0x2f400a8790801f) (w 0x1e1c23c8789003e 0x72a02fc78b08f6 0x1a1c00340718446 0x1b0460b83330632)) (q (w 0x1e01c809700d6 0x2c406589411575 0x11ec00a8045808a 0x11e40018079003e) (w 0x80407a401580be 0x17e0aa8882803f 0x3152056c0150715 0x5409940bd96aa)))) (q (q (q (w 0x127424f88be8197 0x3961ad881e819b 0x49a07acbc916ad 0x24e438f86e1039e) (w 0x45621e8b9c81fb 0x2b7c2d883cf1655 0x9945f84127802a 0x3b45b7413180c6)) (q (w 0x3b60a680030922 0x106c5e48b010b61 0x17ca099c0151796 0x4ca0a2c01502ee) (w 0x51468c4133803a 0x114c2118e37012a 0x25600a821504ca 0x6220a2cdb11121))) (q (q (w 0x23e0cc81e1011e 0x32a466b8ceb1121 0x2fa41d1415582a6 0x20a450b84c3060a) (w 0xf600a81c1007a 0x1d844188ceb1059 0x38dc04e41719046 0x54296814e82ef)) (q (w 0x5ee00a8d72829f 0xf3c26180cf1789 0x33e2cc817b0b5a 0x15dc06c80bd16d9) (w 0x2d43588727019e 0xdb409383310172 0x3945d6842307da 0x209441681c1013a)))))))) (q (q (q (q (q (q (q (w 0x26ec01c89230d5e 0x10040488a470162 0x1a1c5a3409d802a 0x2e61008056816b) (w 0x2032042ce370109 0x4ea05ec81b009e 0x2a2067c7831c6e 0x10ac04640a9834e)) (q (w 0xa2c074408d8686 0x42a06cc8730f16 0x1da2072ce170e5a 0x21c2074c7770e5a) (w 0x3a41e0889b0e5a 0x18645718171044a 0xe401f80df1246 0x50c45b410b997a))) (q (q (w 0x12c3c541278846 0x32f474e842b1cf2 0x1eac3cd80c28097 0x4ee056810a8187) (w 0x2820b8c4610309 0xeb404f834f14f6 0x331409180f90d32 0xe43668085198e)) (q (w 0x3a1c126876082ff 0x234c0914185905a 0x15c4247886d0f62 0x26ec0a185b10aee) (w 0x614112808d0162 0x248c054842302fe 0x23609d80090072 0x331a0a1c0151635)))) (q (q (q (w 0x331473988b90e16 0x4ec035800902ee 0x21220bbc08d14b2 0x296440f87a70246) (w 0x2740a54185811a 0x315418280f4813b 0x5421187ab1d3a 0x15dc1e7817a81eb)) (q (w 0x123c50483430aea 0x1c2c3c5886d00b2 0x1abc04e822501ea 0x2c44dd80391246) (w 0x54204ec06b0846 0x10d405a40f594b2 0x1de41ab806d00b2 0xe449186af0f56))) (q (q (w 0x17ca02cc06b01be 0x3d402c870b0042 0x24066809d0956 0x296409d804d0e1e) (w 0x540c28177011a 0x23452c80df11d6 0x31c52440218216 0x6046108ce70002)) (q (w 0x3f40be821505b2 0x393c24a80018b6e 0x118407240598042 0x18641128e17198a) (w 0x32f4032406d807e 0x1b4046c0391246 0x27602c806d819e 0x130c0a38153062d))))) (q (q (q (q (w 0x2542d680d50142 0x208c1ae85770f8a 0x11841d680f30286 0x20a404584350862) (w 0x20c43c187a31d36 0x248c2788547104a 0x1bac026873d0072 0x57204ac4230162)) (q (w 0x2d643a84110052 0x2fe3bc80bf0f15 0xf3c07d86a10155 0xeec06a841b02ba) (w 0x1eb43ab87ab0d36 0x71407340c7802a 0xb240b883bb053a 0x2fc21880c701d2))) (q (q (w 0xeb419d835d016a 0x17cc0a18cbd01be 0x1b341c484f10a8e 0x1cf401f86190072) (w 0x2d600a8423009a 0x89405a804b0685 0x164010808d012a 0x21c05d404b813a)) (q (w 0x1e640348874811b 0x4a41fb85b080d3 0x17cc00c842315be 0x164010809d022a) (w 0x35aa04ac0150096 0xd0c01bc019006e 0x12e02c804b012a 0x9202ac21500a9)))) (q (q (q (w 0x14242ba8a73079e 0x271402a8c95091a 0x53c65e80650da6 0xc2f98323024e) (w 0x362012c0150956 0x30c0b2866b01ba 0x89401283431ace 0xe2425584f1019e)) (q (w 0x8402580ad197a 0x85c0388116804b 0x142428080cb1226 0x33342f9813d1722) (w 0x2b401284db016e 0x54010804b0006 0x1b4c112871a804b 0x11342bb816302d6))) (q (q (w 0x39442468a35039a 0x5347388001152e 0x94010804b1c9e 0x2c52012c06d0003) (w 0x2e4465e850102c2 0x136c05b8ccd0be6 0xc0258001004a 0x212000c0150042)) (q (w 0x2552012c021029a 0x21c084404b842a 0x15600a8003042a 0x28404f808f0c61) (w 0x18c11083ad00aa 0x1964012817f00ca 0x2401c803f1246 0x1660008021029a)))))) (q (q (q (q (q (w 0x92c4f5801f0ee9 0x19640358199011e 0x154050401f807e 0x22c1d6803d00c7) (w 0x1bac00188310f46 0x184c276403d8162 0x5404382071416 0x15c42e18e1680db)) (q (w 0x26ec247801f00fe 0x89408681990162 0x1b4050810d028a 0x51a00fc03d044a) (w 0x34d401881250876 0x15408283ad01e2 0x12e10a808d0096 0x1b9403f82011bad))) (q (q (w 0x514036c19903c2 0x7c02580a1021a 0x84004803d044a 0x2c4375803f0cb2) (w 0x3da00fc00100b2 0xf641887a31c6e 0x1d8440f8e37027d 0x117c14280c48097)) (q (w 0xfb40ca803301a2 0x59c14e88b7198a 0xeb4161807700d6 0x2ab42b289770a32) (w 0x5240ba8c611422 0xc10a864502b6 0x18643368e4f0012 0x58c0488a47007e)))) (q (q (q (w 0x12c11280391246 0x7c0008021029a 0x1b408387b08067 0xcc050809f021a) (w 0x1bac01f86590012 0xe449181630162 0x840a6804b044a 0x1e9a019c01f0002)) (q (w 0x12e3ab8cc5027e 0xe9a02cc0150755 0x5408f406d802a 0x1de00a8ade80e3) (w 0x347a03fc01516bd 0x546c04085802a 0x23e00a8908811b 0x22a2048c0151189))) (q (q (w 0x540524095802a 0x207c1da808a802b 0x27641887610f46 0x4542ba83cf00ed) (w 0x108c3d88e9d091e 0x41c59480de814b 0x18640d4829d0592 0x35c205ac225007e)) (q (w 0x28410a80031416 0x29205dc18f0332 0x26ec00c8225016a 0x2740bc80bb0162) (w 0x7c01980391246 0x6600080090042 0x1eaa00fc1271acd 0x4341a18107000e))))) (q (q (q (q (w 0x1540508c95013e 0x25c03583ad11e6 0xc1c4801f00be 0x424884ab0012) (w 0x94112804d0e5e 0x1e0108019029a 0x58c22a8cc7025d 0x248c00380258096)) (q (w 0x1e010814d0072 0xc24880b716dd 0x41c03787788067 0x325404f810d0686) (w 0x15424882250142 0x1ac37183ad11e6 0xc00f803d012e 0x6400384ab0012))) (q (q (w 0x8407680210002 0xe200fc0010032 0x7c019803d80a2 0x400c8021000e) (w 0x1e04080a08003 0x6ea00cc1df0111 0x5a4050401f83be 0xce03d80a08043)) (q (w 0x86a025c0870141 0x2904050405183be 0x17e5c780a080ab 0x282035c1df1929) (w 0x25d4050406f810a 0x2064cb80a080f7 0x2dba042c1df14c5 0x77c3a4408783be)))) (q (q (q (w 0x2765dc80a08113 0x48204fcd970141 0x77c1b840a583be 0xb60ef802c816b) (w 0x38a05bc4970141 0x77c11940bb83be 0x30e0ef826c817f 0x282062c11d0141)) (q (w 0x97c0504005800a 0x115407c802a8143 0x2034056881b0592 0xc3d08805102a) (w 0x53440c402b8002 0x25c1e08437102e 0x203422a80030246 0x20143c0875f0f42))) (q (q (w 0x205a056c0030002 0x35c0af83ad00c6 0xb2401584f10116 0x3e4056881b08c2) (w 0x440287a1101a 0x46c6a440638006 0xed440680f908aa 0x1d7c01580631012)) (q (w 0xc00088050f42 0x2bdc064828c8003 0x2d404280bf0a76 0x234197402b89b6) (w 0x2fa40364063813e 0x1d5439f87908117 0x2b2c3c8408d8f0e 0x204fc7870f16))))))) (q (q (q (q (q (q (w 0x16ec00040ad859e 0x2fe0808000816b 0x2063c0ff0001 0xae400040c98b72) (w 0x17602e80008197 0x2066c2d10001 0x25b400040cf8356 0x35e13c800081a3)) (q (w 0x203fc07f0001 0x1bc00040d992ce 0x37668a800080df 0x2071cbfd0001) (w 0x1d1400040e5945a 0x226044800081cf 0x2074c1730001 0x2de4000409d813a))) (q (q (w 0x28e051800081db 0x205bc0b70001 0x2ec000403b8076 0x30e06180008177) (w 0x2002c0050001 0x284000409b8136 0x3c60f880008143 0x2f2000c00f0001)) (q (w 0xf4c08c400f9b16 0xd9c055836907b2 0xec460240ab869e 0x1ea045c48f0116) (w 0x18c018802f00de 0x1fc02580b700be 0x1b4c0124031800a 0x11546a44025809a)))) (q (q (q (w 0x34401187ca80df 0x31c05f80ef01ce 0x211c03787a88047 0x3c2037c86110b2) (w 0x404e80070066 0x17c0178062800f 0x12c05b807b0002 0x10ac0224001800a)) (q (w 0x1c4033808c8067 0x401980390d5e 0x27a022c00500f2 0xe436080450182) (w 0x1403c80010066 0x32f404c878a8003 0x3bc03c80330142 0xc00280310002))) (q (q (w 0xc65bb82e88003 0x372022c0cd01c5 0x156025807b00aa 0x402e80c5026d) (w 0xda02fc0c7017e 0x17c02a807901d2 0x1404d814100ba 0x12c02140558002)) (q (w 0x17402f8081000e 0x15401080050136 0x5544e640018002 0x30c1288e56800b) (w 0xba2003c1410192 0x2d45a54021815a 0x55c10081828087 0x2cc46a86e50986))))) (q (q (q (q (w 0x2ef40c5802c8097 0x50400f402d990a 0x7e04480ed046e 0x1c4014804f11a1) (w 0x4c2014c0010032 0x3c034802702b2 0x3e03c89230d82 0x5602c801506cd)) (q (w 0xac043404f816a 0xed4013402b8002 0x38f202ac7870eaa 0x16600680db19fe) (w 0x10603c8d670081 0x158a02ec16d015d 0x13a005c00b014a 0x20c087801f005e))) (q (q (w 0x31c0b7400d801a 0x264702401f81b6 0x248c366806500de 0x8dc051402f8072) (w 0x44a003c003000e 0x33c66680510042 0xc0a08044809f 0x1440108012808b)) (q (w 0xf4666804f008a 0x40038a590052 0xac012402980fe 0x1fc24880030052) (w 0x296465e80de804b 0x1e000807f000e 0x364018818f0171 0xa600180010176)))) (q (q (q (w 0x14c00b8e9311a1 0x80401040178f96 0x63c067811300ae 0x108c075402b8006) (w 0x1843be804700ee 0xac02280130042 0x36d40488017197a 0xe43578009022a)) (q (w 0x9403f80070052 0x1c01481790002 0x1fc01280391246 0x35400c8070800f) (w 0x1e00080070022 0xc01c803b001d 0x40538040801f 0x5e01d84910006))) (q (q (w 0x3c00b803300a9 0x1e402686d30076 0x16403f8003000e 0xec01b8078800f) (w 0x22003c003000e 0x3943f4802300fe 0x4ac09a8139026e 0x1c06380bf025a)) (q (w 0x5e0648b4a801f 0xf3c06981111bf9 0x108c71e80e1060a 0x32f45e180eb01be) (w 0xe4366807f002e 0xc000801f01b6 0x3c00380c701de 0x32f403f802e801f)))))) (q (q (q (q (q (w 0x1c077800f0076 0x234c0998bae800f 0x248c05480df0846 0x2f5c05886eb0072) (w 0x248c0398005197a 0x1dd2007c0030072 0x49c45c824d0366 0x1cc002800f0152)) (q (w 0x1bac01c8923197a 0x35c00180090162 0xc000849100d6 0x3e0038ac100fe) (w 0x4c03683610125 0x54c00e401380fa 0x2c4375805d0d1e 0x5e560849100d6))) (q (q (w 0x4e04a80450025 0xeb400980170f81 0x404b80df0846 0x32f46da80031582) (w 0x3c003807f01ae 0xc1403e80ae8027 0x49c1d6808f0116 0x2c4375809701be)) (q (w 0x3c009849100d6 0x406b8009197a 0x1c03f8ac10006 0x37c2a686e4801f) (w 0x1cc0028049040a 0x196401c89230036 0x32f405886eb007e 0xf845a780ca800b)))) (q (q (q (w 0x2d2c070832d0016 0x2d6a005c01117ae 0x23c2478305142e 0x108c1d6800b024e) (w 0x2c4375809701be 0x19c00280030012 0x3c06a8cbd00e2 0x1244004806b01ae)) (q (w 0xc0008ac100fe 0xeb472e4005800e 0x112406f8305069e 0x3bc0688daf015e) (w 0xe436680c7017e 0x52005c491005a 0x10c0058083064a 0xc0008005017e))) (q (q (w 0xe8403a4005800e 0x10ac373400b8006 0x1e401d8cbd012e 0x1c002800b0006) (w 0x934025801a801f 0x10ac56180350f02 0x134369803b012e 0x2600180790012)) (q (w 0x1e2c57b808500b5 0x25c21584231ace 0x124401d8cbd00f2 0xc002807f0002) (w 0x1b4055878a8023 0x19c73c842b084e 0x2404b8103075a 0x134369803b004e))))) (q (q (w 0x1e405889bb0882 0x3c0088cbd0006 0x2c000807f0076 0x2c0068007000a) (w 0x1c001800100fe 0x10ac1164001800a 0x1b4c43a87ab0f16 0x3bc65e804d0132)) (q (w 0x1401d80790002 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h48 h55 h57 h59 h61 h79 h80 h92 h95 h96 h97 h109 h119 h123 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2514689 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4032,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1182,Z2170,Z3317⟩,⟨⟨(R u79 Z343 79),Z4146,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2456 48),Z3610⟩,⟨(R u79 Z658 79),(R u98 Z1742 98),Z2731,Z3808⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),(R u57 Z2972 57),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1242 57),(R Z2222 u123 123),Z3384⟩,⟨(R u1 Z423 1),(R Z1471 u61 61),(R u34 (R u18 Z2561 18) 34),Z3661⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,Z2761,Z3839⟩,⟨Z1045,Z1997,Z3091,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4095,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1297 18),(R (R Z2275 u76 76) u112 112),Z3495⟩,⟨Z512,(R Z1499 u95 95),(R (R Z2646 u119 119) u123 123),Z3722⟩,⟨(R u82 Z910 82),Z1824,Z2802,Z3875⟩,⟨(R u18 Z1077 18),(R u48 Z2031 48),Z3194,Z3984⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4119,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,Z1347,(R u48 Z2345 48),Z3569⟩,⟨Z568,(R u63 Z1568 63),Z2681,Z3765⟩,⟨Z950,Z1882,(R (R Z2907 u119 119) u128 128),(R Z3902 u72 72)⟩,⟨Z1132,Z2094,(R Z3225 u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4038,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1201,(R Z2191 u59 59),Z3323⟩,⟨⟨(R Z349 u72 72),Z4152,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1403,(R u48 (R Z2460 u16 16) 48),Z3632⟩,⟨(R Z692 u16 16),Z1752,Z2743,Z3816⟩,⟨(R u82 Z997 82),Z1958,Z2991,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1256,(R u48 Z2229 48),Z3397⟩,⟨(R u65 Z437 65),Z1479,(R u98 (R u82 Z2587 82) 98),Z3682⟩,⟨(R u82 (R u65 Z859 65) 82),Z1792,Z2776,Z3848⟩,⟨Z1053,(R Z2009 u119 119),(R Z3096 u59 59),(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4104 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1306 18),(R Z2300 u61 61),Z3517⟩,⟨Z521,Z1510,Z2654,Z3735⟩,⟨Z917,(R u98 Z1836 98),Z2871,Z3881⟩,⟨(R u18 Z1089 18),(R (R Z2061 u72 72) u112 112),(R Z3200 u61 61),Z3993⟩⟩,⟨⟨⟨Z303,(R Z4125 u109 109),Z303,Z303⟩,Z1355,Z2382,Z3577⟩,⟨(R Z588 u16 16),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2693,Z3786⟩,⟨Z961,Z1905,(R u57 Z2920 57),(R (R Z3908 u72 72) u109 109)⟩,⟨(R Z1153 u55 55),Z2117,(R u63 Z3235 63),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4043,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1213 96),Z2198,Z3331⟩,⟨⟨Z365,Z4157,Z365,Z365⟩,(R Z1415 u32 32),Z2511,Z3639⟩,⟨(R Z697 u16 16),Z1764,(R Z2748 u119 119),Z3827⟩,⟨Z1025,(R Z1979 u55 55),Z3010,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1273,(R u48 Z2236 48),Z3445⟩,⟨(R u65 Z449 65),Z1490,(R (R Z2619 u55 55) u59 59),Z3697⟩,⟨(R u18 Z885 18),Z1799,Z2782,Z3860⟩,⟨Z1064,(R u48 Z2016 48),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4109,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1323 82),(R u48 Z2331 48),Z3538⟩,⟨(R Z538 u15 15),(R u96 Z1528 96),Z2665,Z3756⟩,⟨Z934,Z1854,(R Z2881 u55 55),Z3885⟩,⟨(R u82 Z1107 82),Z2065,Z3211,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z310,(R Z4129 u109 109),Z310,Z310⟩,(R Z1365 u59 59),(R u63 Z2394 63),Z3585⟩,⟨Z624,(R u34 (R u1 Z1669 1) 34),Z2700,Z3792⟩,⟨Z965,(R u34 Z1917 34),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3913 u72 72)⟩,⟨Z1158,Z2140,(R u127 Z3255 127),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1226 96),(R Z2217 u123 123),Z3339⟩,⟨⟨(R Z379 u16 16),Z4163,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1450,Z2541,Z3651⟩,⟨(R u80 (R u79 Z755 79) 80),Z1769,Z2753,Z3831⟩,⟨Z1038,Z1985,Z3071,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z194,Z4087,Z194,Z194⟩,(R Z1286 u121 121),Z2247,Z3488⟩,⟨Z460,(R Z1494 u95 95),(R (R Z2641 u119 119) u123 123),Z3716⟩,⟨(R u82 Z903 82),(R u34 Z1803 34),Z2789,Z3866⟩,⟨Z1071,(R u48 Z2025 48),(R u127 Z3154 127),(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z247,(R Z4114 u109 109),Z247,Z247⟩,Z1341,(R u48 Z2341 48),Z3543⟩,⟨(R u79 Z555 79),(R u96 Z1539 96),Z2673,Z3761⟩,⟨Z938,Z1867,Z2898,(R Z3898 u72 72)⟩,⟨(R u82 Z1115 82),(R u57 Z2076 57),Z3221,Z4006⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4142,(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1388 u92 92) u95 95),(R u127 (R u79 Z2427 79) 127),Z3594⟩,⟨Z628,(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3801⟩,⟨Z970,Z1929,(R u57 Z2966 57),(R (R Z3918 u76 76) u78 78)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),(R u63 (R u48 Z3267 48) 63),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4033,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1185,Z2172,Z3318⟩,⟨⟨(R u79 Z344 79),Z4149,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1397,(R u48 (R Z2457 u16 16) 48),Z3611⟩,⟨(R (R Z669 u78 78) u109 109),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2733,Z3809⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z2977,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4055 u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1247,Z2223,Z3390⟩,⟨(R u1 Z424 1),(R Z1472 u61 61),(R u98 (R u82 Z2577 82) 98),Z3670⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,Z2762,Z3840⟩,⟨Z1046,(R Z2005 u119 119),(R Z3092 u59 59),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4099,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1299 18),Z2294,Z3496⟩,⟨Z515,Z1500,Z2647,Z3724⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z2804,Z3878⟩,⟨(R u18 Z1081 18),Z2040,Z3195,Z3985⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4120,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,Z1349,(R (R (R Z2377 u78 78) u109 109) u112 112),Z3572⟩,⟨Z573,(R u63 Z1571 63),Z2682,Z3773⟩,⟨Z951,Z1894,(R (R Z2909 u119 119) u128 128),(R Z3904 u72 72)⟩,⟨Z1135,(R (R (R Z2111 u97 97) u109 109) u121 121),(R Z3226 u128 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4039,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1203 u32 32),(R Z2193 u59 59),Z3325⟩,⟨⟨Z354,Z4153,Z354,Z354⟩,Z1404,(R u48 (R Z2461 u16 16) 48),Z3633⟩,⟨(R Z693 u16 16),Z1753,Z2744,Z3817⟩,⟨(R u82 Z1000 82),Z1959,Z3003,(R (R Z3930 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4060,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1262,(R u48 Z2230 48),Z3399⟩,⟨(R u65 Z443 65),Z1480,Z2594,Z3683⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1794 u97 97),Z2778,Z3849⟩,⟨Z1057,(R Z2010 u119 119),Z3111,(R (R Z3951 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4106,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1308 18),(R Z2302 u61 61),Z3521⟩,⟨Z522,Z1519,Z2655,Z3738⟩,⟨Z922,(R u98 Z1837 98),Z2872,Z3882⟩,⟨(R u18 Z1094 18),(R (R Z2062 u72 72) u112 112),(R Z3201 u61 61),Z3994⟩⟩,⟨⟨⟨Z304,(R Z4126 u109 109),Z304,Z304⟩,Z1358,(R u63 (R u48 Z2385 48) 63),Z3578⟩,⟨(R Z590 u16 16),(R u34 (R u1 Z1663 1) 34),Z2696,Z3787⟩,⟨Z962,(R u34 Z1906 34),(R u57 Z2922 57),(R Z3910 u72 72)⟩,⟨(R Z1154 u55 55),(R u34 Z2125 34),(R u63 Z3236 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4044,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1215,Z2200,Z3333⟩,⟨⟨(R Z374 u16 16),Z4158,(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1420 u32 32),(R Z2537 u97 97),Z3641⟩,⟨(R u80 (R u79 Z751 79) 80),Z1765,(R Z2749 u119 119),Z3828⟩,⟨Z1027,(R Z1982 u55 55),(R Z3013 u121 121),(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z146,Z4079,Z146,Z146⟩,Z1282,(R u48 Z2240 48),Z3452⟩,⟨(R u65 Z450 65),Z1491,(R (R Z2620 u55 55) u59 59),Z3704⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),Z2783,Z3861⟩,⟨Z1065,(R u48 Z2019 48),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4110,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1332 82),(R u48 Z2332 48),Z3539⟩,⟨(R u79 Z550 79),(R u96 Z1530 96),Z2666,Z3758⟩,⟨Z935,Z1856,(R Z2883 u55 55),Z3886⟩,⟨(R u82 Z1109 82),(R u57 Z2070 57),Z3212,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z316,(R Z4131 u109 109),Z316,Z316⟩,(R Z1366 u59 59),(R u63 Z2396 63),Z3589⟩,⟨Z625,(R u34 Z1719 34),Z2706,Z3794⟩,⟨Z966,(R u34 Z1918 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3914 u72 72)⟩,⟨Z1161,(R u98 Z2145 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4049,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1231 u72 72),(R Z2219 u123 123),Z3341⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,Z1464,(R u34 (R u18 Z2551 18) 34),Z3654⟩,⟨(R u80 (R u79 Z757 79) 80),Z1770,Z2755,Z3833⟩,⟨Z1039,Z1988,Z3084,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4088,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1287 u121 121),Z2252,Z3489⟩,⟨Z471,(R Z1495 u95 95),(R (R Z2642 u119 119) u123 123),Z3718⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),Z2793,Z3868⟩,⟨Z1072,(R u48 Z2026 48),(R u127 Z3165 127),Z3981⟩⟩,⟨⟨⟨Z249,Z4116,Z249,Z249⟩,Z1342,(R u48 Z2342 48),Z3546⟩,⟨(R u79 Z556 79),(R u96 Z1541 96),Z2678,Z3762⟩,⟨Z940,Z1872,Z2901,(R Z3899 u72 72)⟩,⟨(R u82 Z1120 82),Z2077,Z3222,Z4007⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4143,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u127 (R u79 Z2428 79) 127),Z3595⟩,⟨Z638,(R u98 Z1737 98),(R (R Z2722 u55 55) u61 61),Z3803⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),(R u57 Z2968 57),(R Z3920 u76 76)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),(R u63 Z3269 63),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4034,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1192,Z2174,Z3319⟩,⟨⟨Z345,Z4150,Z345,Z345⟩,Z1398,(R u48 (R Z2458 u16 16) 48),Z3613⟩,⟨Z677,Z1746,Z2735,Z3810⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),Z2978,(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z113,Z4057,Z113,Z113⟩,(R u57 Z1248 57),(R u48 Z2224 48),Z3392⟩,⟨(R u1 Z426 1),(R Z1473 u61 61),(R u98 (R u82 Z2583 82) 98),Z3675⟩,⟨(R u18 (R u1 Z838 1) 18),Z1790,Z2767,Z3841⟩,⟨Z1051,(R Z2007 u119 119),(R Z3093 u59 59),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4101,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1302 18),(R Z2297 u61 61),Z3498⟩,⟨Z516,Z1506,Z2652,Z3726⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2805,Z3879⟩,⟨(R u18 Z1083 18),Z2043,(R Z3198 u61 61),Z3986⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z4122,(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,Z1352,(R (R (R Z2378 u78 78) u109 109) u112 112),Z3574⟩,⟨Z575,(R (R Z1574 u15 15) u32 32),Z2690,Z3774⟩,⟨Z952,(R (R Z1900 u97 97) u109 109),(R (R Z2910 u119 119) u128 128),(R Z3906 u72 72)⟩,⟨(R Z1151 u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3227 u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4040 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1210 96),(R Z2195 u59 59),Z3327⟩,⟨⟨Z359,Z4154,Z359,Z359⟩,Z1410,Z2488,Z3635⟩,⟨(R Z694 u16 16),Z1754,Z2746,Z3823⟩,⟨(R u82 Z1009 82),Z1962,Z3004,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4061,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1264,Z2233,Z3427⟩,⟨(R u65 Z446 65),Z1481,(R (R Z2615 u55 55) u59 59),Z3684⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1795 u97 97),Z2779,Z3854⟩,⟨Z1058,Z2011,(R (R Z3118 u123 123) u128 128),(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4107,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1311,Z2329,Z3524⟩,⟨Z528,Z1520,Z2656,Z3739⟩,⟨Z924,(R u98 Z1839 98),Z2878,Z3883⟩,⟨(R u18 Z1095 18),(R (R Z2063 u72 72) u112 112),Z3208,Z3995⟩⟩,⟨⟨⟨Z306,(R Z4127 u109 109),Z306,Z306⟩,(R Z1363 u59 59),(R u63 (R u48 Z2388 48) 63),Z3579⟩,⟨(R Z591 u16 16),(R u34 (R u1 Z1666 1) 34),Z2697,Z3789⟩,⟨Z963,(R u34 Z1910 34),(R u57 Z2932 57),(R Z3911 u72 72)⟩,⟨(R Z1155 u55 55),(R u34 Z2128 34),(R u63 Z3246 63),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1217 96),Z2205,Z3335⟩,⟨⟨(R Z377 u16 16),Z4160,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1447,(R (R Z2538 u97 97) u121 121),Z3642⟩,⟨(R u80 (R u79 Z752 79) 80),Z1766,(R Z2750 u119 119),Z3829⟩,⟨Z1032,(R Z1983 u55 55),(R Z3015 u121 121),(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z158,Z4081,Z158,Z158⟩,(R Z1283 u121 121),(R u48 Z2241 48),Z3456⟩,⟨(R u65 Z452 65),Z1492,Z2624,Z3708⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),Z2787,Z3863⟩,⟨Z1069,(R u48 Z2020 48),(R (R Z3123 u92 92) u128 128),(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1334 82),(R u48 Z2333 48),Z3540⟩,⟨(R u79 Z551 79),Z1533,Z2670,Z3759⟩,⟨Z936,Z1860,(R Z2884 u55 55),(R (R Z3895 u72 72) u76 76)⟩,⟨(R u82 Z1113 82),Z2071,Z3213,Z4002⟩⟩,⟨⟨⟨Z319,(R Z4132 u109 109),Z319,Z319⟩,(R Z1367 u59 59),(R u63 Z2399 63),Z3591⟩,⟨Z626,(R u34 (R Z1729 u2 2) 34),Z2707,Z3799⟩,⟨Z967,(R u34 Z1922 34),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3916 u72 72)⟩,⟨Z1167,(R u98 Z2148 98),(R u63 Z3265 63),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4051,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1235,(R Z2220 u123 123),Z3343⟩,⟨⟨(R u1 Z417 1),Z4167,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1469 u61 61),(R u34 (R u18 Z2557 18) 34),Z3656⟩,⟨(R u80 (R u79 Z759 79) 80),Z1777,Z2756,Z3835⟩,⟨Z1043,Z1991,Z3086,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4091,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1288,Z2257,Z3491⟩,⟨Z472,(R Z1496 u95 95),(R Z2643 u119 119),Z3719⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),Z2794,Z3873⟩,⟨Z1074,(R u48 Z2028 48),(R (R Z3175 u109 109) u121 121),Z3982⟩⟩,⟨⟨⟨Z261,Z4117,Z261,Z261⟩,Z1344,(R u48 Z2343 48),Z3553⟩,⟨(R u79 Z557 79),(R Z1551 u78 78),Z2679,Z3763⟩,⟨Z948,Z1875,Z2904,(R Z3900 u72 72)⟩,⟨Z1126,(R u57 Z2083 57),Z3223,Z4008⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4144,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u48 Z2446 48),Z3596⟩,⟨(R Z639 u15 15),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3805⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),(R u57 Z2969 57),(R Z3921 u76 76)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),(R u63 (R u48 Z3270 48) 63),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4036,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1198,Z2185,Z3321⟩,⟨⟨(R u79 Z346 79),Z4151,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1402,(R u48 (R Z2459 u16 16) 48),Z3620⟩,⟨Z681,Z1751,Z2736,Z3813⟩,⟨(R u18 Z986 18),Z1955,Z2984,(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4058,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1251 57),(R u48 Z2228 48),Z3395⟩,⟨(R u65 Z434 65),Z1478,(R u98 (R u82 Z2586 82) 98),Z3680⟩,⟨(R u18 (R u1 Z840 1) 18),Z1791,Z2768,Z3847⟩,⟨Z1052,(R Z2008 u119 119),(R Z3094 u59 59),(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z218,Z4103,Z218,Z218⟩,(R u18 Z1303 18),(R Z2299 u61 61),Z3500⟩,⟨Z520,Z1508,Z2653,Z3733⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2859,Z3880⟩,⟨(R u18 Z1087 18),(R (R Z2059 u72 72) u112 112),(R Z3199 u61 61),Z3991⟩⟩,⟨⟨⟨Z300,Z4123,Z300,Z300⟩,Z1353,(R (R (R Z2379 u78 78) u109 109) u112 112),Z3575⟩,⟨(R Z587 u16 16),(R u96 (R u80 Z1646 80) 96),Z2691,Z3784⟩,⟨Z960,(R (R Z1903 u97 97) u109 109),(R Z2911 u128 128),(R Z3907 u72 72)⟩,⟨(R Z1152 u55 55),(R (R (R Z2116 u97 97) u109 109) u121 121),(R Z3229 u128 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4042,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1212,(R Z2196 u59 59),Z3328⟩,⟨⟨Z363,Z4156,Z363,Z363⟩,Z1414,(R u57 Z2499 57),Z3637⟩,⟨(R Z695 u16 16),Z1763,(R Z2747 u119 119),Z3826⟩,⟨Z1023,Z1965,Z3007,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1267,(R u48 Z2235 48),Z3439⟩,⟨(R u65 Z447 65),Z1482,(R (R Z2616 u55 55) u59 59),Z3686⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1796 u97 97),Z2781,Z3858⟩,⟨Z1063,(R u48 Z2013 48),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4108,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1319 82),(R u48 Z2330 48),Z3525⟩,⟨Z532,(R u96 Z1527 96),Z2664,Z3741⟩,⟨Z926,Z1852,(R Z2880 u55 55),Z3884⟩,⟨(R u82 Z1103 82),Z2064,Z3210,Z3996⟩⟩,⟨⟨⟨Z307,(R Z4128 u109 109),Z307,Z307⟩,(R Z1364 u59 59),(R u63 (R u48 Z2390 48) 63),Z3582⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2699,Z3791⟩,⟨Z964,(R u34 Z1911 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3912 u72 72)⟩,⟨Z1156,(R u34 Z2137 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4046,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u96 Z1223 96),Z2211,Z3337⟩,⟨⟨(R Z378 u16 16),Z4161,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1448,(R (R Z2539 u97 97) u121 121),Z3644⟩,⟨(R u80 (R u79 Z754 79) 80),Z1768,(R Z2752 u119 119),Z3830⟩,⟨Z1037,(R Z1984 u55 55),(R Z3016 u121 121),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4083 u109 109),Z159,Z159⟩,(R Z1285 u121 121),(R u48 Z2242 48),Z3458⟩,⟨Z455,Z1493,Z2630,Z3710⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),Z2788,Z3864⟩,⟨Z1070,Z2021,(R u127 Z3152 127),(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z244,Z4113,Z244,Z244⟩,(R Z1337 u92 92),Z2339,Z3542⟩,⟨Z554,Z1535,Z2671,Z3760⟩,⟨Z937,Z1866,Z2897,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u82 Z1114 82),(R u57 Z2074 57),Z3220,Z4005⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4141,(R Z321 u15 15),(R Z321 u15 15)⟩,Z1381,(R u127 Z2425 127),Z3593⟩,⟨Z627,(R u98 Z1735 98),Z2710,Z3800⟩,⟨Z969,(R u34 Z1924 34),Z2965,(R Z3917 u72 72)⟩,⟨(R Z1176 u95 95),(R u98 Z2151 98),(R u63 Z3266 63),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4053,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u57 Z1239 57),(R Z2221 u123 123),Z3361⟩,⟨(R u1 Z421 1),(R Z1470 u61 61),(R u34 (R u18 Z2560 18) 34),Z3660⟩,⟨(R (R u79 Z776 79) u95 95),Z1778,Z2757,Z3837⟩,⟨Z1044,Z1993,Z3089,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4093,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1290 18),(R (R Z2271 u76 76) u112 112),Z3493⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R Z1497 u95 95),(R (R Z2645 u119 119) u123 123),Z3721⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),Z2801,Z3874⟩,⟨Z1076,(R u48 Z2029 48),Z3177,Z3983⟩⟩,⟨⟨⟨Z262,Z4118,Z262,Z262⟩,Z1346,(R u48 Z2344 48),Z3560⟩,⟨(R Z562 u76 76),(R u63 Z1566 63),Z2680,Z3764⟩,⟨Z949,Z1881,(R (R Z2906 u119 119) u128 128),(R Z3901 u72 72)⟩,⟨Z1129,Z2086,(R Z3224 u128 128),Z4009⟩⟩,⟨⟨⟨Z342,Z4145,Z342,Z342⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u48 Z2449 48),Z3606⟩,⟨(R u79 Z656 79),(R u98 Z1740 98),(R (R Z2726 u55 55) u61 61),Z3806⟩,⟨(R u18 Z974 18),(R u98 Z1937 98),(R u57 Z2971 57),(R Z3922 u76 76)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),(R u63 (R u48 Z3272 48) 63),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
