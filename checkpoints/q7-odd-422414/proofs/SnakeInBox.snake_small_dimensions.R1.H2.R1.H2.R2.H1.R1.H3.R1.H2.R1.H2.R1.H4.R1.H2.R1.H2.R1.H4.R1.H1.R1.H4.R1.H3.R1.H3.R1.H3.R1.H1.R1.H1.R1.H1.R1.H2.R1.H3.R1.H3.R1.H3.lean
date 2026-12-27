import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s1872407 : Store4 := (node (node (node (node (node (lf 548871) (lf 139100906021037) (lf 3195139) (lf 136355146301546)) (node (lf 7748434236364146507923) (lf 1695823) (lf 3211625) (lf 7748434236364146507923)) (node (lf 1417385) (lf 53332555817045) (lf 10940022812) (lf 1417385)) (node (lf 1450033) (lf 129758144512170) (lf 16912924796) (lf 1450033))) (node (node (lf 11208417415) (lf 1630279) (lf 3326245) (lf 11208417415)) (node (lf 7896026202252887867526) (lf 62128917192721) (lf 3391859) (lf 7896026202252887867526)) (node (lf 6715398561535624495238) (lf 1843297) (lf 1425443) (lf 6715398561535624495238)) (node (lf 1482805) (lf 1974385) (lf 15435874371) (lf 1482805))) (node (node (lf 7453250302387237781643) (lf 14027399367) (lf 3342661) (lf 7453250302387237781643)) (node (lf 837755303000948874) (lf 14832836821) (lf 3506557) (lf 837755303000948874)) (node (lf 12416524425) (lf 860261) (lf 15436374118) (lf 12416524425)) (node (lf 828762948696850582) (lf 8121131061) (lf 14362124374) (lf 828762948696850582))) (node (node (lf 113811198697607) (lf 128656686547147) (lf 3440987) (lf 113811198697607)) (node (lf 1843357) (lf 48934106505241) (lf 85772107743256) (lf 1843357)) (node (lf 7315234859) (lf 1908841) (lf 15704899690) (lf 7315234859)) (node (lf 103916399583387) (lf 1693419988130267192) (lf 126458870415456) (lf 103916399583387)))) (node (node (node (lf 1204359) (lf 175925887434800) (lf 3350935) (lf 1204359)) (node (lf 954862087519273109) (lf 1504245711217672206) (lf 3441003) (lf 954862087519273109)) (node (lf 1876141) (lf 68725718605909) (lf 10469531676) (lf 1876141)) (node (lf 97318524526737) (lf 59930564993069) (lf 1523802) (lf 97318524526737))) (node (node (lf 13745036271623) (lf 47834057990151) (lf 3162419) (lf 13745036271623)) (node (lf 14563877015) (lf 132506252353743) (lf 3252619) (lf 14563877015)) (node (lf 3825541159) (lf 193520556769360) (lf 1523747) (lf 3825541159)) (node (lf 12685058227) (lf 132507057660081) (lf 117661569302606) (lf 12685058227))) (node (node (lf 774704907479523466) (lf 15638077641) (lf 3440975) (lf 774704907479523466)) (node (lf 10478164998020038606868) (lf 9003002018649834406036) (lf 12214992912) (lf 10478164998020038606868)) (node (lf 102816082665643) (lf 1941733) (lf 16644333688) (lf 102816082665643)) (node (lf 101717107974297) (lf 1135043461982748852) (lf 131955757547606) (lf 101717107974297))) (node (node (lf 44533509398537) (lf 5436448843) (lf 3318163) (lf 44533509398537)) (node (lf 123155772539024) (lf 123709622509769) (lf 12483493912) (lf 123155772539024)) (node (lf 12685025453) (lf 66528037642313) (lf 1523894) (lf 12685025453)) (node (lf 103366643826842) (lf 1121530463204868280) (lf 15435874405) (lf 103366643826842)))) (node (node (node (lf 1335443) (lf 811075) (lf 3383707) (lf 1335443)) (node (lf 10268893331) (lf 114363102445710) (lf 3285391) (lf 10268893331)) (node (lf 1324080283297005574) (lf 68725718605853) (lf 123155772080156) (lf 1324080283297005574)) (node (lf 132503030849681) (lf 132507057873101) (lf 15436562534) (lf 132503030849681))) (node (node (lf 1138699) (lf 127007486173319) (lf 3375425) (lf 1138699)) (node (lf 50029725442059) (lf 8265082710607389065360) (lf 3506553) (lf 50029725442059)) (node (lf 7046766601) (lf 15101272273) (lf 13825761358) (lf 7046766601)) (node (lf 16443220149) (lf 132506722107568) (lf 15369617486) (lf 16443220149))) (node (node (lf 9731956871) (lf 1663051) (lf 3359063) (lf 9731956871)) (node (lf 12684861581) (lf 1540279456911376406) (lf 117657408552976) (lf 12684861581)) (node (lf 102816082649227) (lf 1612345848116297798) (lf 1425475) (lf 102816082649227)) (node (lf 136901614297241) (lf 2039991) (lf 827482) (lf 136901614297241))) (node (node (lf 1204243) (lf 100344827939109294114947084) (lf 3490145) (lf 1204243)) (node (lf 417827) (lf 9150593986187843240088) (lf 10201284632) (lf 417827)) (node (lf 97318524510351) (lf 132506789404873) (lf 1491034) (lf 97318524510351)) (node (lf 4094074909) (lf 1711436585126035516) (lf 16108003440) (lf 4094074909)))) (node (node (node (lf 11208302727) (lf 1876169) (lf 3375389) (lf 11208302727)) (node (lf 14429642899) (lf 44535523123217) (lf 3457393) (lf 14429642899)) (node (lf 100616656707719) (lf 139103322218701) (lf 128653330300956) (lf 100616656707719)) (node (lf 102816619602099) (lf 139104396091565) (lf 16912957564) (lf 102816619602099))) (node (node (lf 13624270987) (lf 1035945575462789254) (lf 3547567) (lf 13624270987)) (node (lf 12550643867) (lf 5704933395) (lf 3375485) (lf 12550643867)) (node (lf 15637749927) (lf 106993846205060452603936802) (lf 15033720928) (lf 15637749927)) (node (lf 100617327796375) (lf 203416228479026) (lf 136353267253326) (lf 100617327796375))) (node (node (lf 13892706443) (lf 50033081278475) (lf 3490135) (lf 13892706443)) (node (lf 10403111055) (lf 972895731106496662) (lf 128652524994576) (lf 10403111055)) (node (lf 6862972516324592599178) (lf 15638257831) (lf 15033811040) (lf 6862972516324592599178)) (node (lf 1116994424628641944) (lf 136354878636214) (lf 16107044954) (lf 1116994424628641944))) (node (node (lf 12013723795) (lf 14832771277) (lf 3359079) (lf 12013723795)) (node (lf 1466531) (lf 1558296054712647706) (lf 131951596797976) (lf 1466531)) (node (lf 96768768688294) (lf 1630362445917470762) (lf 15436529766) (lf 96768768688294)) (node (lf 68723570745373) (lf 139104597409980) (lf 131956831289446) (lf 68723570745373))))) (node (node (node (node (lf 548883) (lf 139100906021021) (lf 3227907) (lf 136355548954736)) (node (lf 15944596496403) (lf 1504246261309063238) (lf 3309929) (lf 15944596496403)) (node (lf 1482921) (lf 53332555817037) (lf 11678220316) (lf 1482921)) (node (lf 3288702993) (lf 129207784521898) (lf 1523779) (lf 3288702993))) (node (node (lf 13355901063) (lf 47834058006599) (lf 3211559) (lf 13355901063)) (node (lf 10330573028832560988180) (lf 123709085573325) (lf 3424627) (lf 10330573028832560988180)) (node (lf 8486285992611741450374) (lf 1585320401323098192) (lf 1425571) (lf 8486285992611741450374)) (node (lf 3825639475) (lf 1657386792527724592) (lf 15704342595) (lf 3825639475))) (node (node (lf 15944059559947) (lf 14564270279) (lf 3440973) (lf 15944059559947)) (node (lf 1286173) (lf 16443449557) (lf 3383707) (lf 1286173)) (node (lf 15637881001) (lf 958565) (lf 15704342563) (lf 15637881001)) (node (lf 1515577) (lf 8389566549) (lf 15369683030) (lf 1515577))) (node (node (lf 13892968591) (lf 113263389532298) (lf 3473755) (lf 13892968591)) (node (lf 1253521) (lf 66526426882073) (lf 10939990040) (lf 1253521)) (node (lf 11879686315) (lf 66528037642343) (lf 16107552880) (lf 11879686315)) (node (lf 102816351084699) (lf 1693419988130136120) (lf 128657893703776) (lf 102816351084699)))) (node (node (node (lf 1335431) (lf 581699) (lf 3449251) (lf 1335431)) (node (lf 1237015) (lf 114912858300559) (lf 3457387) (lf 1237015)) (node (lf 1876149) (lf 51133398294557) (lf 113260167282716) (lf 1876149)) (node (lf 132503030849709) (lf 68727060930637) (lf 15033909344) (lf 132503030849709))) (node (node (lf 22541666230281) (lf 56630151012359) (lf 3195187) (lf 22541666230281)) (node (lf 12416393365) (lf 132505178595473) (lf 3375481) (lf 12416393365)) (node (lf 7046766631) (lf 1585320401323098192) (lf 1523875) (lf 7046766631)) (node (lf 16443154611) (lf 132506990739664) (lf 13825163342) (lf 16443154611))) (node (node (lf 1171471) (lf 14027399305) (lf 3457359) (lf 1171471)) (node (lf 10478164998020038606860) (lf 1761367) (lf 12483428368) (lf 10478164998020038606860)) (node (lf 129204361732267) (lf 2007269) (lf 16912769148) (lf 129204361732267)) (node (lf 136901614297269) (lf 1117027413064843444) (lf 136353804124246) (lf 136901614297269))) (node (node (lf 10035244958226898321416) (lf 6241755211) (lf 3375457) (lf 10035244958226898321416)) (node (lf 1335331) (lf 123709622509721) (lf 10201096216) (lf 1335331)) (node (lf 15906250925) (lf 66528037642281) (lf 1491011) (lf 15906250925)) (node (lf 103366643761306) (lf 2072701) (lf 15436914790) (lf 103366643761306)))) (node (node (node (lf 89070240874630) (lf 11953940565911115726914) (lf 3522833) (lf 89070240874630)) (node (lf 10268893319) (lf 113813011087502) (lf 3375473) (lf 10268893319)) (node (lf 100617059377319) (lf 68725987057693) (lf 10469810204) (lf 100617059377319)) (node (lf 1080961228892078224) (lf 139104127639757) (lf 15704997994) (lf 1080961228892078224))) (node (node (lf 2885804043) (lf 1035945575865450695) (lf 3408193) (lf 2885804043)) (node (lf 1270030489893355530) (lf 8855378520966094717072) (lf 3539321) (lf 1270030489893355530)) (node (lf 89464347826477860678582280) (lf 123709823844560) (lf 14362632278) (lf 89464347826477860678582280)) (node (lf 101717107957927) (lf 203417436569682) (lf 126457662455886) (lf 101717107957927))) (node (node (lf 11745239183) (lf 50033081294923) (lf 3408215) (lf 11745239183)) (node (lf 1269911) (lf 1540278906820018198) (lf 9664413712) (lf 1269911)) (node (lf 129205167055019) (lf 1612345848116297766) (lf 13825851470) (lf 129205167055019)) (node (lf 136901614280857) (lf 1892567) (lf 1876058) (lf 136901614280857))) (node (node (lf 3422740499) (lf 14027432139) (lf 3514795) (lf 3422740499)) (node (lf 811043) (lf 9150562459341049888920) (lf 123155503644696) (lf 811043)) (node (lf 97318524477583) (lf 136905372803273) (lf 15033876576) (lf 97318524477583)) (node (lf 4094009373) (lf 139104664527069) (lf 16644874360) (lf 4094009373)))) (node (node (node (lf 10134610055) (lf 1745101) (lf 3522845) (lf 10134610055)) (node (lf 12282159239) (lf 62128917192783) (lf 3482023) (lf 12282159239)) (node (lf 100617059360903) (lf 139103053717661) (lf 131951865233436) (lf 100617059360903)) (node (lf 102816485367955) (lf 139104127393965) (lf 14362001475) (lf 102816485367955))) (node (node (lf 11476885643) (lf 1035945575865442438) (lf 3178821) (lf 11476885643)) (node (lf 102814874558603) (lf 6107619411) (lf 3391869) (lf 102814874558603)) (node (lf 12416589993) (lf 126459139874978) (lf 1335397) (lf 12416589993)) (node (lf 12282388647) (lf 2007157) (lf 138552290541646) (lf 12282388647))) (node (node (lf 113811198697611) (lf 58829174300683) (lf 3539287) (lf 113811198697611)) (node (lf 10335993998) (lf 1777753) (lf 131951059927056) (lf 10335993998)) (node (lf 8633859947400709554314) (lf 15504007335) (lf 1425509) (lf 8633859947400709554314)) (node (lf 1116994424494424216) (lf 2039929) (lf 16643981402) (lf 1116994424494424216))) (node (node (lf 12013756563) (lf 15906513101) (lf 3424615) (lf 12013756563)) (node (lf 1859747) (lf 1558296054712582170) (lf 136349643374616) (lf 1859747)) (node (lf 96768768688270) (lf 1630362445917274154) (lf 15704965226) (lf 96768768688270)) (node (lf 103916399665309) (lf 139104597278908) (lf 136354877866086) (lf 103916399665309))))) (node (node (node (node (lf 9518817198302440800262) (lf 1135011022027194524) (lf 3260675) (lf 138554572243056)) (node (lf 29139004497941) (lf 1504246261309063182) (lf 3359083) (lf 29139004497941)) (node (lf 1876137) (lf 68725987057755) (lf 12215091228) (lf 1876137)) (node (lf 3288670225) (lf 1941613) (lf 13825949774) (lf 3288670225))) (node (node (lf 13356032135) (lf 56630151028807) (lf 3522857) (lf 13356032135)) (node (lf 10330573028832560988168) (lf 132505178595533) (lf 3506547) (lf 10330573028832560988168)) (node (lf 8486322021408760414342) (lf 193520556802136) (lf 1490979) (lf 8486322021408760414342)) (node (lf 7852171315) (lf 1657386792259289136) (lf 16107044931) (lf 7852171315))) (node (node (lf 24740957888523) (lf 15638012103) (lf 3359055) (lf 24740957888523)) (node (lf 51129237069845) (lf 14564368533) (lf 10939924496) (lf 51129237069845)) (node (lf 1400875) (lf 1876195) (lf 15704809578) (lf 1400875)) (node (lf 3825541145) (lf 8389566517) (lf 126458199326806) (lf 3825541145))) (node (node (lf 7600842263877932630150) (lf 128656552321162) (lf 3490139) (lf 7600842263877932630150)) (node (lf 1843353) (lf 66526963769369) (lf 11678187544) (lf 1843353)) (node (lf 12684992683) (lf 66527500755017) (lf 16644423800) (lf 12684992683)) (node (lf 846779546229620890) (lf 1693419987324829752) (lf 136354475212896) (lf 846779546229620890)))) (node (node (node (lf 1204363) (lf 614467) (lf 3482023) (lf 1204363)) (node (lf 47830433718291) (lf 114363102478534) (lf 3506539) (lf 47830433718291)) (node (lf 1026919682631073954) (lf 68725718605901) (lf 117658213859356) (lf 1026919682631073954)) (node (lf 97318524493969) (lf 68727060930605) (lf 1523813) (lf 97318524493969))) (node (node (lf 40133852274697) (lf 113812943986823) (lf 3277107) (lf 40133852274697)) (node (lf 1269787) (lf 132506252353741) (lf 3424633) (lf 1269787)) (node (lf 7046832169) (lf 15101305049) (lf 1335363) (lf 7046832169)) (node (lf 12685090997) (lf 132506990739632) (lf 123159127523406) (lf 12685090997))) (node (node (lf 43431850270727) (lf 15638143177) (lf 3490127) (lf 43431850270727)) (node (lf 12684861595) (lf 1540279456911474758) (lf 9664225296) (lf 12684861595)) (node (lf 102815948431499) (lf 1892455) (lf 1491118) (lf 102815948431499)) (node (lf 101717107875993) (lf 2040039) (lf 138552827412566) (lf 101717107875993))) (node (node (lf 10035389073414974177288) (lf 6241787981) (lf 3408225) (lf 10035389073414974177288)) (node (lf 319523) (lf 136904298930389) (lf 113259898847256) (lf 319523)) (node (lf 15906349229) (lf 108807456308923179341512744) (lf 13825917006) (lf 15906349229)) (node (lf 102816283967642) (lf 1711436585663037532) (lf 15704342629) (lf 102816283967642)))) (node (node (node (lf 1105927) (lf 1679561) (lf 3522841) (lf 1105927)) (node (lf 12282175639) (lf 1712209) (lf 3408241) (lf 12282175639)) (node (lf 96218610196615) (lf 139103322218709) (lf 15369207836) (lf 96218610196615)) (node (lf 1466419) (lf 139104127639725) (lf 16107651184) (lf 1466419))) (node (node (lf 10403045515) (lf 963883583378350214) (lf 3506497) (lf 10403045515)) (node (lf 10537361555) (lf 8855446076609772716176) (lf 3187075) (lf 10537361555)) (node (lf 11879653543) (lf 1859683) (lf 737315) (lf 11879653543)) (node (lf 12416639155) (lf 203417436569650) (lf 128656685744206) (lf 12416639155))) (node (node (lf 13892722831) (lf 58829174317131) (lf 3424599) (lf 13892722831)) (node (lf 1269903) (lf 14564384967) (lf 15369109520) (lf 1269903)) (node (lf 129204361715851) (lf 1612345848116068390) (lf 14362722390) (lf 129204361715851)) (node (lf 1116994424628740264) (lf 1892535) (lf 15435874394) (lf 1116994424628740264))) (node (node (lf 10403094675) (lf 14832738507) (lf 3539297) (lf 10403094675)) (node (lf 1368227) (lf 9150593986187843141784) (lf 126454038577176) (lf 1368227)) (node (lf 96218744414351) (lf 9150634525732254580904) (lf 1491045) (lf 96218744414351)) (node (lf 8389107741) (lf 139104127525053) (lf 16913309820) (lf 8389107741)))) (node (node (node (lf 11208351879) (lf 1876173) (lf 3178789) (lf 11208351879)) (node (lf 14429642887) (lf 53331750412305) (lf 3506545) (lf 14429642887)) (node (lf 127005875364007) (lf 139103053652125) (lf 136349911810076) (lf 127005875364007)) (node (lf 102816619585683) (lf 8855504637150434525356) (lf 737347) (lf 102816619585683))) (node (node (lf 13624369291) (lf 1646665) (lf 3195205) (lf 13624369291)) (node (lf 12550627475) (lf 14363033811) (lf 3416479) (lf 12550627475)) (node (lf 11879653513) (lf 128658163130530) (lf 1876131) (lf 11879653513)) (node (lf 12282388631) (lf 8389599349) (lf 14362034262) (lf 12282388631))) (node (node (lf 11745222791) (lf 129206509478091) (lf 3359067) (lf 11745222791)) (node (lf 1286297) (lf 66526963769431) (lf 136349106503696) (lf 1286297)) (node (lf 8633913990596238000266) (lf 15503777959) (lf 1876142) (lf 8633913990596238000266)) (node (lf 103916399648939) (lf 66528306077785) (lf 16912449626) (lf 103916399648939))) (node (node (lf 14161240211) (lf 15906611405) (lf 3457383) (lf 14161240211)) (node (lf 10773348927599370633250) (lf 1558295504352788506) (lf 138548666662936) (lf 10773348927599370633250)) (node (lf 96768768655502) (lf 1630361895557480490) (lf 16107618416) (lf 96768768655502)) (node (lf 139100906021045) (lf 139104060407996) (lf 138553901154406) (lf 139100906021045))))) (node (node (node (node (lf 1138823) (lf 499769) (lf 3293443) (lf 138555109113976)) (node (lf 46731190542357) (lf 1504246261309030414) (lf 3391851) (lf 46731190542357)) (node (lf 1482925) (lf 53332555816989) (lf 12483526684) (lf 1482925)) (node (lf 7583703057) (lf 68727060930667) (lf 14362820694) (lf 7583703057))) (node (node (lf 7305658333200028598407) (lf 56630687948871) (lf 3162411) (lf 7305658333200028598407)) (node (lf 12416393367) (lf 123709085573321) (lf 3539315) (lf 12416393367)) (node (lf 1384489) (lf 193520556802128) (lf 1491107) (lf 1384489)) (node (lf 12416622771) (lf 132507057856689) (lf 16643981379) (lf 12416622771))) (node (node (lf 24740957921293) (lf 14564335817) (lf 3408207) (lf 24740957921293)) (node (lf 51129237069837) (lf 16443482325) (lf 11678122000) (lf 51129237069837)) (node (lf 1342096881098178570) (lf 1908965) (lf 16107462768) (lf 1342096881098178570)) (node (lf 8120639513) (lf 139104933028021) (lf 128657222615126) (lf 8120639513))) (node (node (lf 44533509398541) (lf 128656686538890) (lf 3539291) (lf 44533509398541)) (node (lf 1843345) (lf 123709622509781) (lf 12215058456) (lf 1843345)) (node (lf 15906218155) (lf 66527500754985) (lf 16912859260) (lf 15906218155)) (node (lf 103366643826858) (lf 16712114393) (lf 138553498501216) (lf 103366643826858)))) (node (node (node (lf 1335435) (lf 680003) (lf 3547567) (lf 1335435)) (node (lf 47830433718279) (lf 114363102478478) (lf 3539307) (lf 47830433718279)) (node (lf 1368103) (lf 51133398229021) (lf 10469720092) (lf 1368103)) (node (lf 132503030849705) (lf 139104396091627) (lf 1876154) (lf 132503030849705))) (node (node (lf 900812294652559497) (lf 118211393151111) (lf 3309875) (lf 900812294652559497)) (node (lf 50029725442067) (lf 132506252353737) (lf 3449251) (lf 50029725442067)) (node (lf 7046897705) (lf 15101305041) (lf 13825064995) (lf 7046897705)) (node (lf 16443187381) (lf 132506990543024) (lf 13825253454) (lf 16443187381))) (node (node (lf 96216999387275) (lf 8560262142083443769480) (lf 3539279) (lf 96216999387275)) (node (lf 14832345243) (lf 1540279456911474710) (lf 113259361976336) (lf 14832345243)) (node (lf 129205167038635) (lf 57731273482311) (lf 1523886) (lf 129205167038635)) (node (lf 136901614297257) (lf 2040023) (lf 15033172058) (lf 136901614297257))) (node (node (lf 14027202705) (lf 7315529805) (lf 3440993) (lf 14027202705)) (node (lf 352291) (lf 123709622493337) (lf 117657945423896) (lf 352291)) (node (lf 97318524510375) (lf 108807751488355205353373736) (lf 14362787926) (lf 97318524510375)) (node (lf 1548349) (lf 1711436585662906428) (lf 15705350250) (lf 1548349)))) (node (node (node (lf 1543626759) (lf 1745097) (lf 3244315) (lf 1543626759)) (node (lf 12282159251) (lf 44535523155985) (lf 3441009) (lf 12282159251)) (node (lf 127005338443943) (lf 123709890928797) (lf 126454307012636) (lf 127005338443943)) (node (lf 1378130076700524562) (lf 139104396091597) (lf 16644522104) (lf 1378130076700524562))) (node (node (lf 11476787339) (lf 1035941177416278150) (lf 3522881) (lf 11476787339)) (node (lf 10537361547) (lf 1728595) (lf 3219847) (lf 10537361547)) (node (lf 12416524455) (lf 7181492323) (lf 1335386) (lf 12416524455)) (node (lf 101717107859607) (lf 203417436438578) (lf 131955220676686) (lf 101717107859607))) (node (node (lf 11745222795) (lf 58829979639883) (lf 3473751) (lf 11745222795)) (node (lf 1237135) (lf 14564384919) (lf 126453501706256) (lf 1237135)) (node (lf 129205167022219) (lf 1612345298024710182) (lf 1425498) (lf 129205167022219)) (node (lf 1116994424628740248) (lf 1761463) (lf 15704342618) (lf 1116994424628740248))) (node (node (lf 10403111059) (lf 15906480331) (lf 3342691) (lf 10403111059)) (node (lf 1400995) (lf 1558296054712647754) (lf 128653061865496) (lf 1400995)) (node (lf 792729753094504590) (lf 1630362445917470794) (lf 1876150) (lf 792729753094504590)) (node (lf 68723570810909) (lf 139104597410012) (lf 128658296356966) (lf 68723570810909)))) (node (node (node (lf 13355835527) (lf 125358554317000) (lf 3195173) (lf 13355835527)) (node (lf 14429905047) (lf 62127843434513) (lf 3359091) (lf 14429905047)) (node (lf 127005338427527) (lf 1008927826794610844) (lf 138548935098396) (lf 127005338427527)) (node (lf 819754100241744018) (lf 9298226494919463764140) (lf 15033172035) (lf 819754100241744018))) (node (node (lf 13624500363) (lf 7047028745) (lf 3293509) (lf 13624500363)) (node (lf 12550627467) (lf 14564368595) (lf 3441021) (lf 12550627467)) (node (lf 15637815465) (lf 827491) (lf 15435874339) (lf 15637815465)) (node (lf 12282290327) (lf 8121131093) (lf 123159664394326) (lf 12282290327))) (node (node (lf 13892706439) (lf 129206509461643) (lf 3391835) (lf 13892706439)) (node (lf 1286289) (lf 53332287348761) (lf 138548129792016) (lf 1286289)) (node (lf 4094009387) (lf 1044962122311188646) (lf 15436464230) (lf 4094009387)) (node (lf 103916399648923) (lf 1693419988130267224) (lf 15369764960) (lf 103916399648923))) (node (node (lf 14161436819) (lf 8707854109071898132620) (lf 3506535) (lf 14161436819)) (node (lf 1417379) (lf 1810525) (lf 10469269532) (lf 1417379)) (node (lf 96218677297294) (lf 129758144512202) (lf 16644489336) (lf 96218677297294)) (node (lf 103916399599773) (lf 3162371) (lf 131957099724906) (lf 103916399599773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd42304c187098d 0x87a305c20b0422 0xa54147460d848e 0xa4c120828e8c1f) (w 0x184e30483a48c23 0x10c423cc4c308f1 0x103e20784368c2b 0x125a21bc4af0959)) (q (w 0x11ba24bc4ad095e 0x18662568617895e 0x18761f1861b8652 0x12aa30fc36307bd) (w 0x103423e462188f2 0x1832311c35708fb 0x124a306c29104e6 0x54c0bf46258986))) (q (q (w 0x18a615083288c4f 0x184a306c60d0525 0x374286461386c6 0xb942de84ef060e) (w 0x18ae194832705ba 0x36a214c4b50851 0xa9410f462d813e 0x11b2152c241046e)) (q (w 0x4a317c4bb097a 0x18c2b646318a66 0x15c00946338a9a 0x11c231ac54d0a4e) (w 0x126c225463788e6 0x1136239844c8897 0x11ac31cc4c308b9 0x14de29b80128c77)))) (q (q (q (w 0x4a31ec6390971 0x14e4009463f8a96 0x14ae29580128a73 0x108410984090881) (w 0xc6418a821e8883 0x16b403185588c83 0xa8e151821e8c87 0xfda29ec53d0025)) (q (w 0x1152322c3490696 0x130c2284647895e 0x4a324c4ab08a3 0x191c22445278a4e) (w 0x15bc16e857e8c97 0x1144235464d8ae6 0x12ee25e84ba8c9f 0x14ce2e185330219))) (q (q (w 0x152e2fa854b0219 0x10822e1c1bf02fd 0x154a204c0fd0812 0x14da210c05900ae) (w 0x5e22fac0bf017a 0x15c06d465182a6 0x36a32ac0bf0ca7 0x130c222465780c6)) (q (w 0xa1c32dc46b0cb3 0x117e25e845e8cbb 0x198617c865f88a6 0x1752331c11d02fd) (w 0x5440bf46658576 0x140c0fa85668ccf 0x148e29180128cd3 0x178a298c5310025))))) (q (q (q (q (w 0x5440bd466b866e 0xa9615283b08cdb 0xdd2091c0f50245 0x9261d783ad0492) (w 0x159224cc40d0931 0x173a337c55505ba 0x144628885e70622 0x75a242c4c30909)) (q (w 0x128a0ebc1d90206 0x9cc13241d9895e 0x130c24f44a38526 0x40408381d4893f) (w 0x130e1de83ee83ab 0xf922f3c0090181 0x102c25f46718956 0xe7a205c4ad07de))) (q (q (w 0x6b40f444ad8692 0x12d41ff4673834e 0x3f4002841d07ff 0x19de1df83e28ceb) (w 0x17f2250c4bd0941 0x90411c4679877a 0x125625d84948cf7 0x19ee149867b051d)) (q (w 0x122c33ec33706f9 0x58c0ae440d881a 0x5fa33fc17f02fa 0x19fe33f80f501ee) (w 0xcea340c08b01b5 0xe0a341c0fb068a 0xe0a342c03b007a 0xf92343c0370072)))) (q (q (q (w 0xe02195c32b0c32 0x18942224689871e 0x18960a9817a888b 0x15ba345c38f07ed) (w 0xcea346c3d1079e 0xf5419d468f879a 0x1a4e24d848a8d23 0x1a560b3816b02f5)) (q (w 0x1a5e0b2816902f5 0x5ea34ac69507fa 0xec0bf4699826a 0x12f4243469b8cfe) (w 0xe141dd83f8890f 0x1a761d4839c897b 0xdda34fc05501d1 0xb1c1fe46a1870a))) (q (q (w 0xa841b1832a8d47 0x1a961de85ba8657 0x148a353c2a90665 0x5f2354c05f00c6) (w 0xe1c1f846ab8302 0x1abe1c383a28d5b 0xa3a23dc4af08f5 0x4fc1ba44af80c6)) (q (w 0x9921bac3ab075e 0xba410f46b1807a 0x4040ed46b385ce 0x1ade17183e28d6b) (w 0x5540bf46b9877a 0xa8e15382a282ab 0x4a153c0630525 0x12e41f844e389c6)))))) (q (q (q (q (q (w 0xffc21d43f18822 0xa41ffc213000a 0x21c0418029805a 0x87a016c0a3014a) (w 0x110407e42af855e 0x10ee16183f68823 0x127211ac2430469 0xf4c19d444188e6)) (q (w 0x94c12c83fe8677 0xe7e13e839e87ff 0xfc617b83f108b9 0xc8e142865b0645) (w 0xca222ec38706ed 0xaba24ec2d10c9e 0x126c23142ad855a 0xdf417b82af8916))) (q (q (w 0x79a24dc2570917 0xf920d5c1ab0362 0x186e1b182e50c36 0xa3a34cc69902fd) (w 0xc9235dc03d006a 0x129235ec2f90c76 0x1afe23283b308e6 0xa0a220c44108e1)) (q (w 0xc92238c3290cb6 0x140a22ac4550c2e 0xc1418385670406 0x116623984588c2f) (w 0x7e147801f0519 0x7c11c46c18552 0x18ec193401f851a 0x11bc32382ce8d87)))) (q (q (q (w 0x1b1e12883828d8b 0x87c151825d003d 0x10fe21f821284bb 0xf7a364c1c709c9) (w 0x4ac1b746cb8c32 0xc9a1b7c35106ae 0xca232dc2850cb6 0x11cc232465d8cba)) (q (w 0xdfc01f826288cb 0x89c14144738702 0x48607a81208d9b 0xcf21e5c34b0795) (w 0x3e40cf433d81f6 0x56607b8158833f 0x56a0aec0f702b9 0x3d4092415b81ee))) (q (q (w 0xd2e1a583c8824b 0x1aa21cec3490739 0x3ec34743c980b2 0x1a4607d86908d1f) (w 0xdb219dc0fb0675 0x3c40cb436d8682 0x446076811081e3 0xce20a3c0ef028d)) (q (w 0xd2434e419781e6 0x55602b81548673 0x121ffc20d07fd 0x10040024407880e) (w 0x100e20180048803 0x3f2002c4050009 0x107c07e4405883a 0x4ce212813281fb))))) (q (q (q (q (w 0x9c2109c43d0425 0x10e420942718886 0x105621c84148827 0x4ca20dc4390835) (w 0x12d421341338872 0x107e25b842a883b 0x3f2200c4b70801 0x12dc10940fd896e)) (q (w 0x100e25484028427 0x101a002c4910009 0x11a421f440788d2 0x3d607a8012884b) (w 0x4a07dc0fb0025 0x3dc00940eb81d6 0x3e607c801281ef 0x4a07fc0ff0025))) (q (q (w 0x14ec00944278a5a 0x10e62a080128857 0x4a21ec5470025 0x1524009443f8a02) (w 0x11a62a280128887 0x432009c4c50025 0x3c086400b8016 0x46008810c801f)) (q (w 0x43619f8211032d 0xce20cbc3450679 0x95c366433984f6 0x124622f8446867b) (w 0x12a6007800b01f1 0xd961b283670821 0xb3a25ac03b02b5 0x10dc1f244b78c92)))) (q (q (q (w 0x14063258288898b 0x3ea296c65f05f9 0xbf229dc09b012e 0x2c29145418922) (w 0xa1a2a2c00f0022 0xbda026c04d0456 0x1b241f0422b8922 0xfbc25f843701ca)) (q (w 0xef418b82ff0cd2 0x157410f83150ace 0xc5e2af856306c6 0xb3225fc63d05f1) (w 0x154c272822705c6 0xbdc128801f01ca 0x151e2af85550576 0x151c2a4c3d70a99))) (q (q (w 0xfb425c84510c72 0x155c17f8375070a 0x87c18a8567077a 0x159419783170aba) (w 0xc5c1ea854c862f 0x79c05e819e862f 0xf442a6454783d6 0xfc218bc3170c7b)) (q (w 0x11fa324c38704ae 0x89c1a882f708ca 0x8e4148447f84ae 0x7c1328039000e) (w 0x25c29140398aa6 0x125c309469d8136 0xd8c0e380e707ca 0x13942af855505c6))))))) (q (q (q (q (q (q (w 0x153407283d507ae 0xc5c1998563052a 0x7407a46138aca 0x102e20583e28d53) (w 0x1b261de831103ea 0xfec20781ef0411 0x18241f285670966 0x71c07383630d92)) (q (w 0x140c2a683d50abe 0xbbc16184e501c2 0x87c2b1861305b6 0xbbe2b283170aba) (w 0x71c07086c90a05 0x12ce07284e505c6 0x11ca309c64b0599 0xcf42b086cd871e))) (q (q (w 0x89c16684570896 0xa541ea86910abe 0xb8c25985670666 0x15742a680e509ca) (w 0x1b3e15d86a70aa6 0xdb607e848106d9 0x1b3c240c5490aa9 0x1a4c22b4549862e)) (q (w 0xcdc16683770d9f 0x1b4615d8257044e 0x15841ea855f0072 0x159c1fb8385071e) (w 0xb6c18b854d0966 0xb9c2aa83310586 0xbbc2ae821f0a92 0x159a01cc5570aca)))) (q (q (q (w 0xe2c20842e7877a 0xaec2aa42ef871a 0xe631e8038862f 0xf2a1c5c1b107f9) (w 0x1afc17b41b18362 0xfdc0d883fc871b 0xfde13a837e8363 0x1512208c6370651)) (q (w 0xc7410f44b38aba 0xb0421d431b8636 0xe1c1f6431d8362 0xdd61e98374870f) (w 0xeaa21dc2570ac1 0xa0a2a2c2450482 0xc92135c26d04d6 0x15261f7826d8c5e))) (q (q (w 0xc921c3c3bd070d 0x6a40cf462f8d8a 0x1afe0f681eb0c7b 0x12ca362c2270599) (w 0x8041fe46d38402 0x7f41fd46d5872a 0x10740a343c7878e 0xa6c1934147880a)) (q (w 0x85c10d8038883b 0xc9431d82fa8daf 0x1b6e14d83288db3 0x1b1236ec2950761) (w 0x110419346df8576 0x1b8e1cc83f88dc3 0x7a369c1ad0da5 0xc9a00fc28d0486))))) (q (q (q (q (w 0xe4c0d8428d8542 0xdc147421f843e 0x186630c83248727 0xca2216c42d01e1) (w 0x116425246cb8d96 0x86c1cb81b08dcb 0x48609a81208dcf 0xa8431484410749)) (q (w 0x8b611682908883 0xb32374c2bb059d 0x197c16946eb8576 0x190410f46ed85ee) (w 0x95c115833c843f 0x1bbe226848c867b 0x3c22a4c3130a91 0x4341d983b50572))) (q (q (w 0x102420284770852 0xef4205410d85de 0xdac1b4810c8573 0xf7c30f81f903ee) (w 0xef41f7838707da 0x11b425d846b093e 0x1552086c46f086e 0x80c28241f785be)) (q (w 0x7e618283070b02 0xbbe28280df0991 0x149a1b4c15103d5 0xaec35e436b816a) (w 0xed60e3857e870f 0x15c21f6c15303d9 0x2dc1b54409860a 0x11de0ab81ec86d7)))) (q (q (q (w 0x132418380df0a09 0x1bc61de857e8c3f 0x1bce0f581a903d9 0x7b434b81a90015) (w 0x5ec0bf813503d6 0x4400785268deb 0xa7426446f78aee 0x740b981208df3)) (q (w 0x5ce18386bc8243 0x5e237dc00b0ded 0x6440bd435986b2 0x1bfe0a981ea8dfb) (w 0x198202dc05b0525 0x5f2330c6eb0576 0x18c14847018322 0x45c0fe86f68e07))) (q (q (w 0x65c364835f0b02 0x90c28283d90e0b 0xbcc0e380e1049a 0x15a416d857f05e2) (w 0x1a5c05484e70ae2 0x91c11c42438a9a 0x95c2b684af0c1a 0x115c349837d04a2)) (q (w 0x15e415d8337059e 0xb6c2bb8243079a 0x22c2b785710a9a 0x126c2b642438af6) (w 0xaec19b82a703f2 0xbb42bc82390ae6 0xbb610b856f079a 0xd8415d84b707c9)))))) (q (q (q (q (q (w 0xa3c11a83d90e0a 0x71c07083310a0a 0x994176857f05ea 0x15ec12182170436) (w 0x7b434b814502a6 0x24006807903d2 0x15c42a6856905b6 0x2a4273808b0ade)) (q (w 0xd8422886708487 0x65c15d835f059e 0xbc6251870285db 0xcdc36f86cf06f9) (w 0x95c16d83cd0af2 0x71c17683d88947 0xbc42b684a30afe 0xbb60a281530af6))) (q (q (w 0x1c01080230dea 0x2a427382430142 0x15342b482db0aee 0x286045856f0ae2) (w 0x8c27382ed02fd 0x1dc29380930042 0x15a416d80a1017e 0x22c2b785710a9a)) (q (w 0x128c1ec40a181ae 0x15bc2b8857b028a 0x90e14e84708153 0xbb6192863b05ed) (w 0x3742b98505060e 0x12f41f144b781ca 0x1a4c21b858106f6 0x141423184610d92)))) (q (q (q (w 0x2b405c81e105fa 0x5142b8856905b6 0x18361fd8580897b 0x20428281dd0d92) (w 0xb1416182bf01c2 0x93417982f50582 0x18d40ba823506be 0x71c25e80db00ba)) (q (w 0x65c15d84b709ce 0x514251857f0152 0x15bc2a6856905b6 0x15c42b682570142) (w 0x4fc1ac40a98af6 0x160410080110e0a 0x15fc1ec81c70d92 0x140436f424d8aee))) (q (q (w 0x102415c42bf844e 0x80c07085810ae6 0x15fc12681c70a0a 0x139c15f8579079a) (w 0x66c0f782bb096e 0x8d405e81ed03d6 0xb6c025805d0c6a 0x95c2b7854d0ad2)) (q (w 0x2a42bd85710ada 0xaec29686de846b 0xbf432f82cc849b 0x47c12685788573) (w 0x2b405f80bd0a4e 0x2a411a80db02fe 0x15a416d856d04ae 0x2842b785710a9a))))) (q (q (q (q (w 0xc4430640a98af6 0xf6433083e705fe 0x8c4012817f03c2 0xbc428285270442) (w 0x2b405f80b9017a 0xb6c054806301b6 0x15bc2b8854d0ad2 0xea415a40a98142)) (q (w 0x91c139833100de 0x1a0c38182930702 0x2f4293811f004a 0x36c312817f017e) (w 0x93211ac15300c6 0x47c2bc86830d8e 0x17437a817f015a 0x149a123c1530aee))) (q (q (w 0xafa15ac0bf017a 0xb6c2bc86830d8e 0xe0413b82628583 0x3942b942c38706) (w 0x15f42738629058b 0x1bdc104818f038e 0x6040b4840f0c6e 0xee40bc84a7094a)) (q (w 0x15fc161833506b6 0x7bc26482c1079a 0x15c31a81950336 0x7b40f5804b00a6) (w 0x15b412382b501b6 0x15c416d82bb046a 0x2a40a980a10ade 0x36a050c5690a9a)))) (q (q (q (w 0xe0c1618057007a 0xdd2054c153046a 0x15cc2be833105d2 0xddc1928363070a) (w 0x11f4349846b06a6 0x15dc17d84630c72 0xcdc1e7857f05b6 0x64a11ac3d30af2)) (q (w 0x1a5435980e70dce 0xc4418385810ae6 0x15b412b823505fe 0x4d408782f10a0a) (w 0x5fc05680bf0172 0xf3c2b880db02f6 0xb5c054857b05aa 0xd4a09ac5770676))) (q (q (w 0xd8c0c382090c2a 0xec4273857d038e 0xf3c2bf833105d6 0xcec054857b066e) (w 0x14c26485790aee 0xad40f581ef05ae 0x49409c8121021e 0x15342b4813500ba)) (q (w 0xc8a090c0a107a6 0x4e616d829d03f2 0x10c418e84850d41 0x6040b48209040a) (w 0x4842738179038e 0x15cc175832d01c2 0x7ac0cd81ef0272 0x95c26482b503da)))))))) (q (q (q (q (q (q (q (w 0x18cc029805d0c6a 0x15fc2b881350096 0x2a42bd8337079e 0x15342bb833b05ae) (w 0x2841e985790ad2 0x12241b184c48243 0x16041cb837d0afa 0x99c364827f04ae)) (q (w 0x1c0c28280490ada 0xcc419680e101ce 0xcdc16a857105b6 0xcec16b80a90af6) (w 0x5440a283d30af2 0x15a42a681210292 0x139c0e385770d66 0x2841e7857f05d6))) (q (q (w 0xa74208848c8093 0x14c12b84c906fa 0xbea09ac2db0c66 0x95c183837d055e) (w 0x2b405c856d0a0a 0x15cc09a80db05e2 0x4840a281510092 0x15e4054857b066e)) (q (w 0xf4c19d82d705aa 0x15a42a685710142 0x15dc37d40498aee 0xf341e9864c8143) (w 0xb7c346857e8153 0xd74092412185ca 0xf943108354826b 0x5e209cc1c706c6)))) (q (q (q (w 0x14c37c4117822e 0xe020cdc54d0c66 0x5940b681d50d1e 0x7560a0802e82db) (w 0x92211ac38506f1 0x812123c1010316 0x3e2133c1690352 0x54435f407980f2)) (q (w 0x3dc07a817e84ff 0xb5611083568583 0xb5e04d80970c61 0xb6e1de82e50815) (w 0xde2174c39b07f9 0x67c0f342eb866e 0xbd61e885da833f 0x10e02180470ce9))) (q (q (w 0x11e05780830191 0xc8e1c082770705 0xe921aac227050d 0x1b0c17d4359853e) (w 0x2c2954375860e 0x14da1c1c58f001e 0x15f21cbc00f0016 0xe6e14a829f075e)) (q (w 0x5e21d4c4910509 0x3c00580f701ea 0x102616e86bc87cf 0x1aa2205c3070ae1) (w 0x10460bd8179006a 0x1602248c0110705 0x128e17f831107fa 0xf9a25bc15101ed))))) (q (q (q (q (w 0xb1c1e543e78022 0x13161fe84bd87f2 0x12b2280c18b0821 0x9ee1d683b104f6) (w 0xdd2256c0bd01b5 0x7a2296c257053a 0x18641f1460d833a 0xa7412b865a8c2b)) (q (w 0x18d634882c28c43 0x5e231dc1ad03cd 0x1b52326c13b026e 0xe561008395097a) (w 0x79a25ec3070dc1 0xaec204465b836a 0x188e31184628813 0x188602586210c65))) (q (q (w 0xa1a1e5c6a30795 0xb74113829d0c26 0x1644265858b0b0a 0x17c2309c5970b0e) (w 0x19141d682ff0656 0x13542ef85eb05ba 0x8141a383490be6 0x5240b880110a66)) (q (w 0x18c309860d03da 0x36c02583d507ae 0x18340b281ec89ab 0xadc26a854f0966) (w 0x38c07280ab0102 0x7240e181b501ba 0x91a055c1cd03a2 0xa7432e44d58732)))) (q (q (q (w 0x52434b81ea8c27 0x19c61ea84388c67 0x11ac32c8287044e 0x14e414e82dd0652) (w 0x4c1eb80e50c62 0x14c1e485310886 0x36c025805d00ae 0x197233ac0ab03a2)) (q (w 0xf5c2aa866f044e 0x156414e804b0abe 0x131c1e4855301ca 0x2ac0e883d501c6) (w 0x45a055c0db0cea 0x82405086830302 0x19cc0f7816d0586 0x11d40a9840f03d6))) (q (q (w 0xc1c31083270af6 0x15c2bb85690386 0x15c42a680630336 0x37407185050992) (w 0x2ac16280ab01b6 0x69c31d40a7814e 0x2840e983d88157 0x8c4117817d0276)) (q (w 0x14b42b682f1004a 0x2b40a981490af6 0x38c264805d017e 0xad42a680e50ae6) (w 0x15a42b880b90a0a 0x2ac2b44117814e 0x4dc0bb40ab822e 0x7bc0cf416d8276)))))) (q (q (q (q (q (w 0xc9c23a840f0412 0x14042be81870542 0x45c055816d0142 0x3942648573060e) (w 0x1742b8850501c6 0x15a415a80bd0172 0x2ae05381c30a9a 0x16da08bc3cb0695)) (q (w 0x147a0b6c29d0542 0x5fa0cfc305060e 0x16220e9c0ab0236 0x161426585070a5a) (w 0x2b405f82c58b26 0x2b405e82c48697 0x14ac29685f4858b 0x4c2348531087e))) (q (q (w 0xb16056834b058a 0x162c05f80bd0a71 0xc1c37083a48697 0x141c2c483630542) (w 0x165c2ca85910996 0x16221e5c0bd016a 0x2dc1d28507097a 0x132c29583630542)) (q (w 0xf2c2cb85950b22 0xe9405f82c0874b 0x474072834b0796 0x5fc0c0818b0312) (w 0x74405381d302f6 0x42431a41d38156 0xaec2a08288874b 0xf542c38591044e)))) (q (q (q (w 0xe942c9825707ae 0x2b405e85850b12 0x2ac03180570096 0x15c07f80a703a6) (w 0xc5a07fc1d300ba 0x2ac2ab81d387ae 0xe961eb866e862f 0x156418383170d7a)) (q (w 0x155c05c850301ca 0x29c05680ff0a9e 0x4207fc0ab03a2 0x10221e5c0bd0b1e) (w 0x177c2e98475860e 0x2c07285f30a2a 0x10c431c82fc897b 0xb0c234820904ae))) (q (q (w 0x7bc03181810a62 0x79c0bf83e70576 0x3e407d80f50bea 0xf5c29984bd0a7a) (w 0xf2c1c180bf0172 0x2b40e180ff0966 0x7340e881c9014e 0x2e425e40fb8156)) (q (w 0xf2c29980f70706 0x1af207fc03b015a 0xc5c2ac83070cde 0x140c2ab80ad01ca) (w 0x3ec07f81490172 0x2ac0e481d1039a 0x17434d4317814e 0xc5c2a7814b0236))))) (q (q (q (q (w 0x7240e881cd01fe 0x52e07d80a70156 0x2b407284750695 0x2ac0e885870b2e) (w 0x14ac2c480b50a0e 0x29c07d803b0296 0x2f40a48522862f 0x72407f814b062e)) (q (w 0xec05581cd03a2 0x2ac1eb80a701f6 0x2ae15683b0814f 0x158c07dc2a10c35) (w 0x1394263855f0ab2 0xc1c28340ff8aca 0xe14251414b8b16 0x7361c783ac8393))) (q (q (w 0xa120e8c2570505 0xf5c2b442ad84ae 0x14c02b8012862f 0xf3c0eb438380ba) (w 0x78c0bf41d7814e 0xf9e02e80da8797 0xa220ebc3d703ad 0xc4c2ee422b8456)) (q (w 0x137a0cfc19f0a1e 0x11543744475877a 0x5ce15d817288ab 0x184a13ec27d0739) (w 0x54c16144bd844e 0x65e0cb835e8587 0xfea0cfc19f0a21 0x6bc13ec3f904fa)))) (q (q (q (w 0x5e40a9827a86bf 0x9e4320831e8a03 0xa0a13cc2c70636 0x3c2163c2cd0c96) (w 0x1a2a0d1c1a300e6 0xff218dc38f0716 0xbea13cc3f904f2 0x10a4202431f84ae)) (q (w 0x101633785588717 0x10a62cb82e309d1 0xf5c2b282e30aa9 0x14462a684e507a2) (w 0x14562bf82e309cd 0xace03180530565 0x147e27182e30885 0x17404d811b004d))) (q (q (w 0xb7417184f28a7b 0x13ec16f85e489e7 0xb9427744f389e6 0x13be27985cb0b7e) (w 0x5e2279c3d70c61 0xee201bc17d006e 0x13ee15d86e90dca 0x18b405f80bd09e5)) (q (w 0x85413286108a83 0x177e0ba81ec842b 0x188604b819d01b6 0x36a31dc0570cd9) (w 0x12b625680f5017e 0xb3c16882270cc9 0xcdc31182fc8cbb 0x54403c462384ae))))))) (q (q (q (q (q (q (w 0x149a336c1e903d6 0x1a3a048c0910126 0xd143484093868a 0xcee1a2833a8cdf) (w 0xe7a19cc16b0671 0x27c16b439f8692 0x4d6012813485af 0x242054c3d50151)) (q (w 0x442544091812a 0x135608484d48953 0xd921cac1070729 0x42412343418682) (w 0x9fe006827e848f 0x1a0a1b2c06305e1 0x163c248435b86b6 0x19d602586808923))) (q (q (w 0x179a340c4510dd5 0x95c15f45e7800e 0x102618284088d1f 0xeb22a4c3bd0a91) (w 0x17f2348c3470692 0x48a34ac5bb044e 0x8e2091c10307aa 0x19ea34dc365042a)) (q (w 0xec20846a1807e 0x1a8e04b80f68823 0x181a25ec4bd09b9 0x562354c5fd06c6) (w 0x5661c0837f007e 0xb021c0c3070db1 0xae2359c0970136 0x114437446bf8576)))) (q (q (q (w 0x26c0e046c388d6 0x97c33d46c78236 0x1a04235425f800e 0x1276110849c8d03) (w 0xdf236ac3bd0b99 0xf5c33d46d984ae 0x186630c83e48dc3 0xdfa204c4090c7d)) (q (w 0xeca145c3af0516 0x39420246e58576 0x45c37146f58a22 0x66425441178732) (w 0x3d600880f48953 0x51a371c3bd0c09 0x14542b7414782be 0x14561b183e082bf))) (q (q (w 0x32404180850085 0x125435740438196 0x6640f240c98d5a 0x43419240cb83f6) (w 0xd7e083835e83f7 0x32a24ac2e30dd1 0x12fc26140bb8176 0x11fa25fc2bb0622)) (q (w 0x7f40f4447f8576 0x25c04d84e28d5b 0x4400580f68d5f 0x11fe19b847e8def) (w 0x16442c4868f0b0d 0x95c2e7468f8b26 0xc1c29b46f98b5a 0x15b237dc43f0a72))))) (q (q (q (q (w 0x10e2382c57b055a 0x17ac00780110016 0x1c1e02e817e8bd7 0xa1411382570bed) (w 0x14c37e4709850e 0x1ad608386b48e17 0x3c2386c11502f9 0x2b432b438b8716)) (q (w 0x2b406d470f8116 0x1c4e0c383588e23 0xfba38ac3730155 0x6b41fc4717860a) (w 0xcdc1dc4719835e 0x1b760c086dc8e37 0x7a40f681650409 0x186030817e8e3b))) (q (q (w 0x5b4267829b09b5 0xc4c086828c82db 0xed61da84e6851b 0x5f226dc1c70d91) (w 0x1bda38fc18d0226 0xb2c20246f7801e 0x154c36f855e8e43 0xc142ec47238aae)) (q (w 0xc1426947258c0a 0x12a435644df89be 0x105c0594727801e 0x4421e40b38806) (w 0x1bda201c00f0016 0x4fe09f841782c6 0x16442ca85150b2d 0xe5e00883968a2b)))) (q (q (q (w 0xe5a201c5f10805 0xb7c27a43978ba6 0x14d408685d88e53 0x16742ed850f0bba) (w 0x172c36a83ee821b 0xe3c0ac459d8b9a 0x3c00580f482b3 0x165407d84ca81eb)) (q (w 0x1622395c5970b22 0xb7c2c3414b8296 0x1cac274472d89d2 0xb5c22a85368e57) (w 0x36a397c0970116 0x9d4358473180b2 0x1abe04a86ae8d63 0xd7a2a0c2cb0a81))) (q (q (w 0x1a44124435f835a 0x45e08381168493 0x18820a3c0ef028d 0x85c38a4621817a) (w 0xa9634882a48e2b 0x18fa086c5d10219 0x1a4621f84430a92 0x7b2351c09b0d45)) (q (w 0xe1c318473381f2 0x2b419085f50df6 0xd8c2204387817e 0x141c0b985888e6b) (w 0x1ce615d85888e6f 0x16b42e786f9057d 0xf7c1a783b28b5b 0x1984230843703b2)))))) (q (q (q (q (q (w 0x1b21a7c2bb05f2 0x13ea035c06b0dba 0x6540f243df866e 0x10a621485868dbb) (w 0x1be62c483110a0d 0x48e0d481230381 0x6a62e382e309ed 0x115239dc4950aad)) (q (w 0x44c328473d860a 0x1b8c19586788e7f 0x1aa2195c61508ea 0x187421b83e5077a) (w 0x18a631482a108de 0xcae19584df0e4a 0x164426587350b15 0xb742c546798b2a))) (q (q (w 0x1c9633c86a98b0e 0x13d2002c0050859 0x140a216c5c505c6 0x15262b385590a92) (w 0x18662cb86190b15 0x1b2a39ac171051d 0xef41b182e50542 0x1644274858b0996)) (q (w 0xb9635485968543 0x1bda0fdc31303f5 0xa842ca43138292 0xda150c5970b32) (w 0x71c27140378226 0xc840e380fe8d53 0x19a42a440ff89ca 0x13bc19080ff01be)))) (q (q (q (w 0x7fc0f245498642 0x1a640bf81930372 0x2fc02b81510c76 0x2fc06d80e90d97) (w 0x13bc19586a900ae 0x13f2195c5490642 0x13f60e382070986 0x13f41f186e90da9)) (q (w 0x43422884bb086e 0xc94235846d08de 0x36c04580df033e 0xe1a3a0c32109de) (w 0x13bc3a087438172 0x152419580530642 0x25c31081c08657 0x18a43714621833a))) (q (q (w 0x14c0b6861d08ea 0x2f40e180db0cae 0x13bc1958621012e 0x141a0b6c5490642) (w 0x14a415081fb01be 0x16642ca858d0b06 0xf5c0b6832109de 0x1544146856282db)) (q (w 0x140c2b3855b0a42 0xa3607180dd098e 0x18fc0fd80dd087d 0x195421580eb084e) (w 0xa3405380950c42 0x188432a843c83f7 0xcae05380950543 0x7ee0b6828d03f6))))) (q (q (q (q (w 0x254310865509e5 0x29c0fd82dd074a 0xf5c2c341fb82da 0xf5c392428d85ba) (w 0x165407184cb030e 0x9b438b44278642 0x7ec213426d860a 0x61c33c416d82da)) (q (w 0x22c39d41fb8996 0x36c05e8742884f 0x1542a08555084e 0x12ac14d84510aa6) (w 0x71c07f83e50c36 0x1562af836309ca 0x38c3048441098d 0xe942af836300aa))) (q (q (w 0x7ac100872680ab 0x109e183845481ff 0x15060f681b902fd 0x54432a80bf00ae) (w 0x3ec1c182c08a93 0xe0e27186a90872 0x80c304c05301d1 0x18a605e81e901b6)) (q (w 0x15241c1819d012e 0x61c22043838642 0x38c21c801306c6 0x29c04a86210caa) (w 0x195431840138706 0x13bc05380950c42 0xe0e1eb832105ba 0x4e0b680550026)))) (q (q (q (w 0x1a8c32b80b50295 0x43c0bf803f01ee 0x1c0c25782210272 0x14c14a829b0b0a) (w 0x71c39586190c36 0x16441b1832109d2 0x15407181fa80ab 0x156009854f0642)) (q (w 0x15419083d705c9 0x6340bb40138026 0x3fc10181b901d2 0x2fc02b866d03da) (w 0x17c404b843d02a2 0x10f40ce862880ab 0x158c19580550caa 0x5b419080130b2a))) (q (q (w 0x3fc0a687268027 0x7a40ce80f680ab 0xf5c1c340ff83d6 0x2e421f41398172) (w 0x10f20b6c0bf017a 0x7b20c6c0bf017a 0x3fa0fdc153033a 0x4c2b2432b8406)) (q (w 0x2542778426870f 0xf5c32a85cb0116 0x11061c380130642 0x147432a80df0d95) (w 0x176c1c380130882 0x14c25e44418026 0x36c27785b90096 0x25c2e580a70cae))))))))) (q (q (q (q (q (q (q (q (w 0x12f619083d70c42 0x4c2fd84410886 0x15c3164387870e 0x90612082368a3b) (w 0x165a2a4c0970cad 0x165a1c3c013070e 0x110a220c0130882 0xe1c0098441017a)) (q (w 0x110a009c0130b2e 0x15521c3c0bd017e 0xa44228822105a2 0x3a419282ab08d6) (w 0x36c045809509de 0x1c8a155c32100b2 0x10142aa83250c9e 0x3a2155c2ab0642))) (q (q (w 0x54432a870b012a 0x155c18385028883 0xaae19084410556 0x115427d86170db9) (w 0x157c2b08555066e 0xfc06e808b09de 0xc8402c867b01b6 0x89c12b82428883)) (q (w 0x15842aa8553098e 0x90e190855f080a 0x1502202c1b903d9 0x19ec22080db007e) (w 0x110600982ab00b2 0xd1c1a482b10755 0x62c0078219043a 0x15c31d80bb0d32)))) (q (q (q (w 0x37c220824302a2 0x86619080130556 0x90e0f681bd01b5 0x864158c1570d0e) (w 0x62c1cb42198d06 0x15c31d86990176 0xaac10c855702a2 0xdea05dc3d70026)) (q (w 0x51411a418b870a 0x8d601f83928433 0x48a027c04f0df9 0xaec17641238ce6) (w 0xdfc12885550c2e 0x159a102c205071e 0x13940e3861705b6 0x48c102832b01ba))) (q (q (w 0x7b40f7816502b6 0x25c1eb83a501fe 0x1a0c0098523033a 0xaae15d871a840b) (w 0x1a42102c0bb0409 0x188431f843f03ea 0x36c02980e9014e 0xb6e190819f0e5e)) (q (w 0x1a9423a829d0e11 0x14c27e86150daa 0x195c32c84bb0096 0x1cbc235846d01b6) (w 0x12c3094347864a 0x36c26f85bb0d2a 0x18fc04b80df0a92 0x3741a383050b9a))))) (q (q (q (q (w 0x14c216dc38305b6 0x188421c86310dbe 0x114402980e9014e 0x1cbc23580db0cae) (w 0x18221a3c321064a 0x25c31080db014e 0xcac19083470df6 0xe0c10280bb05b6)) (q (w 0x1cca16dc3d7040a 0xb6c1a3c1fb02a6 0x134a102c0bb040a 0x89c02580530c26) (w 0x25c2de85ab01b6 0x155c1eb83830a92 0x81405d85370baa 0xe140a382ea8177))) (q (q (w 0x1a2c1d582090b26 0xd9c1a082950306 0x132c1dd83c106c2 0x16641f183e50c56) (w 0x1a4c23584ab01be 0xc0c18281c7081e 0x114417f83010296 0x18bc274845b08ae)) (q (w 0xaec0458095059e 0x15c2c382e501b6 0x160c29485910a3a 0xc4190854f0b1a) (w 0xda018c0130176 0x2ec2a74037831e 0x1a240b28116828f 0x81c30a411782b2)))) (q (q (q (w 0x16641de830504da 0x1614025868e82b3 0x14ac2a4809701b6 0xc40a3858705ba) (w 0x12c15f42058176 0x152404b80db0b0a 0x14ac1c7837f04a2 0xb7434181590b22)) (q (w 0xc40a38013040a 0x5f2018c0bb0b0e 0x51e0c781130516 0x1914373801104c6) (w 0x8161c7837f0636 0x5e2018c3d70061 0x1622103c18f0226 0x3fa018c0bb0062))) (q (q (w 0x2fc01840bb86d2 0x14dc204863084c7 0x98c1eb80ad017a 0x5642c442638062) (w 0x566131828d04c6 0xc405e81390061 0xc405f84f28273 0xc405e813905ba)) (q (w 0x16c23c82d48273 0xc94162810f08d6 0x52c027817f066e 0xc842a785910b26) (w 0x30401d8035007a 0xd609c80130062 0xc401a80b70a55 0xd609c828d0272)))))) (q (q (q (q (q (w 0x2d41eb87370b0d 0xc401a828d015a 0x1c640e040358272 0x92417d816f072e) (w 0x11cc23581470c72 0xb7417f8275064a 0x161c03d8077040a 0x91c12883d701ee)) (q (w 0x1a2408b868506fe 0xc40568035071e 0x4e400981590d06 0x165a01ac5650063) (w 0x1154182860700aa 0x25427780370be6 0x147432985cb0116 0x4c1908443006a))) (q (q (w 0x165a027c0310bb6 0xd401885fb097a 0x4ec1894035809e 0x7b2027c17d02fe) (w 0x6f40f6405582a2 0x7d40c380c880b7 0x1ee22f831e80ef 0x3262d5829b0bb1)) (q (w 0x1da08bc25708b9 0x182406d4139853e 0x95c1d482f6828f 0x3e400d817e8297) (w 0x171a00dc19d0372 0x16f20acc2570e12 0x11da102c5d506aa 0x342084247817e)))) (q (q (q (w 0x98e34f80da8493 0x26c35986a102fd 0x6fe03183d5037e 0xb0c32a81bd048d) (w 0x6d40f641bd8cde 0x5de1338176836b 0x5443198699001d 0x114c22f82f684cf)) (q (w 0xecc0d2838a84db 0x192c36f42758772 0x68c1db428b86aa 0x101c33b83bf085e) (w 0x1c720d1c25907fe 0xa360ce80ff0246 0x202162c02505e1 0x12b2040c2bd0112))) (q (q (w 0xcbc14840898236 0x8bc06a8290857b 0xb6412083328523 0xaec17e424187a6) (w 0x6409a824e859f 0x1cd40ad4019824a 0x4960b1823504ca 0x123409ac465063d)) (q (w 0x934025871082b7 0xaec1694163857e 0x4ec0d386f6857f 0x1c540f581e907d2) (w 0xe6432083f506e6 0xde43778354834f 0xde415782f885ab 0xb6e15d82f8855f))))) (q (q (q (q (w 0x11ca175c5e70cad 0xba2139c37f04e6 0x56414242e98402 0x7f40d583f882b3) (w 0xc0e0a986888603 0x190418a83710155 0x4b6096836c8157 0xc4e0f484b503cd)) (q (w 0x15ec15d825705f9 0x1e21aac5710ada 0xd9e31383ed0042 0x27404c827f0a4d) (w 0x9fc1b3869b06d3 0xdb615a865700c6 0xdc620781810411 0x1ba41ae845b02fa))) (q (q (w 0x57c1da857106ca 0x2440f7836d079a 0x9fc336856f06ce 0xad432b808b06d2) (w 0xd9c178409180c6 0xca2178c0630cae 0x15a21aec2df0d86 0x1c32b802305e2)) (q (w 0x18c31385688047 0xdb631c82fa85e3 0x94405683750ae5 0x14141498571052a) (w 0x9438180230172 0x151a149c06305e2 0x64c1b9c1070d2e 0x189403782930552)))) (q (q (q (w 0x94381811502a6 0xa4e2b4806305e2 0x18c00382c50cfd 0x1dc2be42c58526) (w 0xb6a03bc2950552 0x15cc193846b0c72 0x9e4251858100ee 0xa5403783390992)) (q (w 0x141410a80ad0aee 0x8bc2b785710172 0x7842bd806302fa 0x1c1b2802500c2) (w 0x1de01182c50526 0x128c17d840d08c5 0x494147827704a2 0x5f40a281e100ee))) (q (q (w 0x8c4012857900c2 0x2e42b883650a0a 0x2b4149857b058a 0x8e03180070046) (w 0x8e01180910ad1 0x28c1aa80c505ed 0x116c229841508be 0x57c1da82bb092a)) (q (w 0x15bc27383cd0afe 0x15c42bd856d04ae 0xb4c36786d880ef 0x89c048c2bb066e) (w 0x15ec0a280770af2 0x2641b381ed0ade 0x39406d808b00f2 0x15b42b88569056a))))))) (q (q (q (q (q (q (w 0x9fa03cc00d0046 0x1e42938569056a 0x89c048857080f3 0xd9c2bd80770af2) (w 0x15bc04580070ada 0x840bf81450ad2 0x8c06d80e5013a 0x1414069802180f2)) (q (w 0x2460c7870c80ef 0x141401085e700f1 0xac0c281328133 0x9ec0218361038a) (w 0x4e4233857d0836 0x160418881f5063e 0x15ec292856b0aea 0xc7c0e4837a8057))) (q (q (w 0x31612b8639090a 0x7141e382ff0085 0x15ac2ba8209076a 0xf82069c4e70a4a) (w 0x15fc1da83bb0682 0xc2c18783c707f6 0x684292856b05fe 0xb641e383d8824b)) (q (w 0xc7c02482b705fe 0x19f4246846505fa 0x52412b80a10056 0x18940bd857b028a) (w 0x62015c579015a 0xce41d38641065a 0x6ac0fe830107f6 0x662bb80a10326)))) (q (q (q (w 0xcbc320832d049d 0x5bc1b980188143 0x8240e280428033 0x119c207841b0267) (w 0x160418881f5063e 0x15ac2ba857b0032 0x660c084c90a4a 0xac00c835b0585)) (q (w 0x43c08f8115004a 0x2b400a80070ada 0x662b884e70992 0x7cc24681250269) (w 0x10c412b80d30cfa 0x9606284ab0832 0xae18881f50265 0xf941108361032d))) (q (q (w 0xed40af856f0d7e 0x34e1e683d30afe 0xe1422384a300f5 0xa7c1d1822103a2) (w 0x63c09e857d004e 0x34c2bc8025082e 0x124c255802b0b02 0x95c06284310832)) (q (w 0x5140f081810af6 0x640bf817d0c4e 0x132427380990ae2 0x2b403b80e701ca) (w 0x15dc03c80150042 0x15b4292856b0aea 0x35400cc5050046 0x15f410b82a48043))))) (q (q (q (q (w 0x6040c38237048a 0x7bc03f820905b2 0x961e981eb03da 0xb6417f82b70935) (w 0xa2414a82210666 0x1b64246844d0e0a 0x15ec19b856d04ae 0x15c40a983d30af2)) (q (w 0x12406b804b028a 0x1de00c80230ad2 0xa7c1fa85450af9 0x8dc26182870b02) (w 0x196425d82ff0442 0x10c4219824105b2 0x7b401281ef00fe 0x12c024807703d6))) (q (q (w 0x35c02e80570a4e 0x14c26480210ad2 0xf3c1da857f0032 0x8c2b683d301ca) (w 0x31c014806c804b 0x104c22f82fd0162 0x113c223830b061e 0xa612b82850296)) (q (w 0xfcc05581a707b1 0x5240b8839b073e 0x15f414a83330aee 0x60c096406d853e) (w 0xed41e083e50412 0x15e41e6857f02be 0x7bc0ca8227076e 0x8ac207843703b2)))) (q (q (q (w 0x119c23081eb03da 0xccc17f82f700da 0xa414a8299053e 0x15ec2b882bb04ae) (w 0x15b4292856b0aea 0x39427380710096 0x13242b480250ade 0x149c010850500a6)) (q (w 0x8c00c805700ba 0x19441b884a68053 0x24c1ad83b9076a 0x65415d82c3066a) (w 0x1bfc1f681ef0ae2 0x942b780e50052 0x6402b80210ad2 0x6607080490046))) (q (q (w 0xca4213829d05dd 0x15a2010c6e90c9e 0xbdc17f83fb03f2 0x1adc2c083ff0776) (w 0xed404686b90cee 0xaec292857509ce 0x2bc0d140258afe 0x141418386bd05da)) (q (w 0xf342bf802501ba 0x1bac2bc82230452 0x18e424f84370dbe 0x15d4235846f08a2) (w 0x8415d85250ad6 0xc9414e861e8043 0x9fa010c0210652 0x15a42bd82c30d0a)))))) (q (q (q (q (q (w 0x1324183829d067a 0x139c06e80e30a0a 0x2a409085790d06 0x8c2b682bb0042) (w 0x862b880190ae6 0x5142be870b0991 0x11ac1be841d0a5a 0xc7c23186390d26)) (q (w 0xc1c2bd8257066e 0x15cc2b485710586 0xf4c2bc833b0032 0x2b400380230ada) (w 0x842b7809d01b6 0x2e42b4402580ba 0x27406d80250a0a 0x96010856f00ba))) (q (q (w 0x7ac1fc83370431 0x15a418182030af6 0xeec37884850b02 0x15f4194861d08d6) (w 0x132409080fb053a 0x37c1b584e7076a 0xcec00c857301ba 0xf4c2bc868d0afe)) (q (w 0x8c2b680210ade 0xb0c3824029804a 0xc9c23586590ae2 0x36c025819b0816) (w 0x15a415a827f06d2 0xcec01280290a0a 0x15cc01180210ade 0x6b415040198032)))) (q (q (q (w 0x8608d81130806 0x7b2011c11b0319 0x840b280230376 0x8e0ba80da8043) (w 0x634010811b0175 0x5a420140218236 0x840d681790c9a 0x6b41e881da804b)) (q (w 0x12612b81628053 0x78432b85b70bb2 0xf5417185f9004a 0x1cfc0e785ff0c06) (w 0xf5c2e480290276 0x10f2012c0a709f2 0x6740ee80298e0e 0x195401080250382))) (q (q (w 0x1b632d81c0804b 0x84036819d0051 0x10f2014c0250caa 0x19540ce81e307ce) (w 0x1b241af860480ef 0x17428d85d9009e 0x180c0c680b905c6 0x29c1e884f903d2)) (q (w 0x54c03b81c10386 0x17c41eb85c90052 0x152010c0250042 0x25c04d843d031a) (w 0x15c00d40258042 0x8401281b902fe 0x6c0a886a28037 0xaec136401b8042))))) (q (q (q (q (w 0xa5424e40218dd6 0xa633585e0804b 0x1562df84fb0b9d 0xba203bc227057d) (w 0xf7c2ab40798632 0x1ee2aa85610abe 0x1fe27281f70ab1 0x199a014c02900a9)) (q (w 0x185c22a405580b2 0x1662aa855900fe 0x140a049c29f050d 0x153c05680b902e6) (w 0x2641e887208133 0xc842ab83d70aaa 0x155c307835c8133 0x1a742aa84e5007e))) (q (q (w 0x36c316808b012a 0x7ac0f4819d0792 0x2762a9854f0132 0x16602c808b04c5) (w 0xf54054c3d10069 0x2ae04a80db00be 0xc8405583d700b1 0x2642ab854f0406)) (q (w 0x1afa02cc553013a 0x9c147822104a2 0x15940e082e30282 0x77c25983d10232) (w 0x2b42a781fd0402 0xa8c116825c804f 0x1e411680388133 0x1b5c151854f0626)))) (q (q (q (w 0x7c19940398aba 0xbe417e82ff04a2 0x6541dc84a508ca 0x2642b083370072) (w 0xa442aa82bb004e 0x155c34e83c90a46 0x139405680bf017a 0x157436b82a301ca)) (q (w 0x7e2a783d50abe 0x159412f82e300f5 0x22c1e8869d0aaa 0x6741e480db0c5a) (w 0x39427281e9032a 0x9e00f854f07aa 0x6740ee83c90485 0x8d434e40398a9e))) (q (q (w 0x1a74040407981b6 0x7b403c84210792 0x7f4101803907ae 0x1b5c151801f004e) (w 0x154c02c855901ca 0xd3a00fc54f0aba 0x1bd42aa856505ce 0xc442af83d707a2)) (q (w 0x155c05c85030ace 0xf542a7854d015a 0xc142ac40278a9a 0x1fc39e403981c2) (w 0x94414740598ab2 0x1ba4229845f05ee 0x1b5c15182bb0116 0x140c28883110aba)))))))) (q (q (q (q (q (q (q (w 0x159c2ab805901c2 0xf2404f85550116 0xc202cc54d012e 0x15641e8856507aa) (w 0x674091871d01c2 0x36c02f83c901fe 0x15342a780590e62 0x17c14683c880b3)) (q (w 0x37404a873101b6 0x154c00f802700b2 0x1af200fc54f0a9a 0xb7c15d84550e1e) (w 0x16600c801e804f 0xaa02fc0890c4d 0x1a6a015c043030a 0x1b1a021c06307ae))) (q (q (w 0x5240f181930276 0x46c030817d0cfe 0x1e603186b30cae 0x10e03c83d50085) (w 0x86c35383d105e5 0xb0436082650d62 0x17c05e8043042a 0x18c072865707ae)) (q (w 0x1e607082ea8087 0xcc428a83bb0591 0xaf421b82a90546 0xbf411084610e06) (w 0xaec12881c70572 0x161c33d85970852 0x1d42c483d707a2 0xf5403c82c100fa)))) (q (q (q (w 0x394021858f09d2 0x10e32b80ad00c6 0x184433183d70471 0x1c01e803b054e) (w 0xee03186570086 0x19ec01ec03f0b85 0xec04f81be807f 0x2fc0a8805a8077)) (q (w 0x7c01d80588087 0x54420280548077 0x18c02c86b3017e 0xf43594055803e) (w 0x94257403d80c6 0x161c396803d054e 0x27c04a80550b16 0xec00f80590116))) (q (q (w 0x165c2f38030804b 0x195c06e83d507a2 0x3ec1c78594807b 0x165c2cc81c707fa) (w 0x164401383d1060a 0x162408d83d50cfe 0x2d406780cd0582 0xf407484e9016e)) (q (w 0x162c03186570b0e 0x1b1a013c3d70996 0x46c03080a703c6 0x2f405c82c101d2) (w 0x9432b80270caa 0xec00f806300b2 0x8d4037817c804b 0x1acc01f8663023a))))) (q (q (q (q (w 0x9e031809b013e 0xee124806f0d75 0x16241c083d70e59 0x46c256834b0a0e) (w 0xf44009403d815a 0xdb4086403f8696 0x9f40cf832508d6 0x3040d781ad00be)) (q (w 0x1b1c1e884ef03b6 0x18c32b8251015a 0x13bc35f40558012 0x1541e885bf0b9e) (w 0x5fc05680c103c6 0x94401e803f0012 0xfc11780630cae 0x1c0c1ea86570442))) (q (q (w 0x6240378191095e 0x37c07180e70e3e 0x9c32b80630076 0xf412886e08077) (w 0xec0be811d0236 0x195c07380e301be 0x7c0318025004e 0xe14157402580b2)) (q (w 0x16ec1fd871905fe 0xcdc2dc82e30d92 0x16cc1e884ed035e 0xaec0e180a7009e) (w 0x78c0f086c707aa 0x142c08d817f028a 0x2f405c85ab0582 0xf5c2d485b1015a)))) (q (q (q (w 0x1642c2805f0b6a 0x9e06d8025003e 0xc741d682b30665 0x9d201dc21b042e) (w 0x103c0ec82090306 0xe141bc848f0912 0x16ac04082bb0076 0x70c2d4852f0b5e)) (q (w 0xfb42da833703de 0x133c0538171028a 0x1c74050812700a6 0x16e4018864301c2) (w 0x1741eb823b07a2 0x19cc37b81430282 0x16c40da860d02ca 0x7c31083d50b66))) (q (q (w 0x161405e819d00e2 0x1742988059004a 0x195400f8025004e 0x9e0128585003e) (w 0x26c04b80430a61 0x1640128585004e 0xb74192401f803e 0x9e369854e804b)) (q (w 0x7a01ec22b003d 0x2fc133403f8c46 0xee01d81b08087 0x10a018c3db0061) (w 0x564102404380ae 0xebc09f83aa80ab 0x166191839104e6 0x18627481c70b2d)))))) (q (q (q (q (q (w 0xa2202cc0590d99 0x1662031c6d90dde 0x1b12037c50703ea 0x7a038c6db0c9e) (w 0xf4426240758502 0x1ee1e8839480f3 0x1e6100810700f1 0x15842aa86d10aad)) (q (w 0x154c1eb86f50abe 0x79c1e881bb02f2 0x1e41c2816b02ce 0xf5403a807b0402) (w 0x130c1e884dc80eb 0xaec17b86390972 0x13241eb84d104ae 0xdda03cc1f50622))) (q (q (w 0xd4a03dc26904de 0x164203ec12f0252 0x1b3204cc593066e 0x82204ec38f07ee) (w 0x9f426b81ef030e 0x71c35b83bb01ce 0x27e1d084b1086a 0x123414a844d0559)) (q (w 0xe141ce837b0762 0x50c10d83150076 0x76c040814502e2 0x1b242fe86ad03da) (w 0xf5c1ed842d0d6a 0x674070851701ca 0x36c02586210386 0x7ec2fb801f04ae)))) (q (q (q (w 0x16442bc855f017a 0x2ae1e885fa8103 0x10e42ea85790102 0x2062c8855f0caa) (w 0x92c0a2818b0755 0x14f4048817f005e 0xf942fc822106c2 0x10b40e3809f0d7e)) (q (w 0x119407380e509ea 0x118421b84630d26 0x199406d80ad05fa 0x95c1eb85c50236) (w 0x17c2fb801f0baa 0x1d42af808100ba 0x15e405585790b22 0xc440fa802a805f))) (q (q (w 0xac01785fc8057 0xbf4233840f0836 0x19942fb80ad04ae 0x17402f80db0baa) (w 0x38428b8081002a 0x16842f480e709ae 0xf5c2e2801f0a7e 0x16442af80e509ea)) (q (w 0x1b942e0402b8af2 0xbe1a1833f0ba2 0x694039c0730009 0x25c04d843e8103) (w 0x27e07284e08123 0x1592055c7290bc1 0x2c628184e509b6 0xf5405ac0190a99))))) (q (q (q (q (w 0x189c02e80f8816f 0x3061f681fb02aa 0x23404782590165 0xaec22a82ed0d7a) (w 0x3842ac807f011f 0x14842a880c3003e 0x1fe2aa80dd09ca 0xf5c21486df0b0d)) (q (w 0xc9c235845107a2 0x3742c58305053a 0x7c06f84cb01c2 0x31604d80da8167) (w 0x15a405b80b30b21 0x13bc01a80288167 0x6540dc83d10182 0x87413040298116))) (q (q (w 0x5fc34c804101ea 0x91c0f281ff01a2 0x32c06e86530052 0x1c02b815101c2) (w 0xf5c05c801f0502 0xc1407085388053 0x89c15d82570dda 0xb7c047403588d2)) (q (w 0x36c02e80a88083 0x23e05b80b30172 0x16fc2d683d109dd 0x384161808f0bc6) (w 0xa0406d86830096 0x2dc01483d7003e 0x23e05980b901ba 0x14ec16b82c30069)))) (q (q (q (w 0x23c04580970136 0x2cc014801f0502 0xc140204029816e 0x16842e2801f0bc2) (w 0x13d407080b70a7e 0x641eb802901ba 0x1bb2014c0b70186 0x82201ac03d0cea)) (q (w 0x11c13a807d030a 0x106c23e81d900f2 0x118c230870b081e 0x6c0a2816108ce) (w 0x192424582f707e2 0x95c19b81f50622 0x45c1b7403d803e 0x1124241848708f6))) (q (q (w 0xb8c1448425088e 0x36c024804b05c2 0xd4184830d066e 0x7c12b82270576) (w 0x11a415d803c8083 0x1abc075842b0586 0xa0421c853b05ae 0x26c04b80b7003e)) (q (w 0x7b40dc8176807b 0x15c0a880bf0176 0xf404840478136 0xf601483eb008e) (w 0x95c252846505ed 0x18c423482ab0576 0x11e0ca819d0872 0x1c7433980230381))))))) (q (q (q (q (w 0x1a0c161804703da 0x8e1eb801f0502 0x18c425f83d10885 0x2dc01180ad017a) (w 0xf41f583d70052 0x1672011c1f50622 0x18e425d82f90576 0x60410484310866)) (q (w 0x7041e881c302fa 0x2b402e811b07ae 0x46c0fa83110796 0xfac01e802300ba) (w 0xf4011805d01b6 0x10404f819e8047 0x142428983eb006a 0x7c12b82bb044e))) (q (q (w 0xa0434182c30a32 0x145c1eb850d0caa 0xf140394035803e 0xb4c1d983b90066) (w 0x191c0ec82890db2 0x118c230844b0d26 0xaec12b833705fa 0x5402e805f0a32)) (q (w 0x89c01a80ad02da 0x145c27f85090a1a 0xf5c01e86550046 0x6401480b7003e) (w 0xd61e885968047 0xf60118569077a 0x162c020c0e50851 0x165c2c380250dbe)))) (q (w 0x114431b83d107ae 0xf41f784b90982 0x15a405b8591003e 0xfac011806f0df2) (w 0x238052 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19949194714727321077628934),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,9150666050926625734753),(12,1491119),(13,1080966727188471920),(15,78),(16,3394610785512998912070),(17,11745075291),(18,1585333595798208599),(19,1139514621990125736),(21,126458937917542),(22,3122240455364105195389349438561857214248787978),(23,24832032869),(24,1035928528602734689),(26,12483747960),(27,1085468127255666827),(28,783712655214616667),(29,5132063719318541825819201330602127),(31,32342566113843165356408858),(32,1117016417008828505),(33,1026923531458699403),(36,45338666302701163200045135),(38,12322888955985366491143),(39,68915671633582329186009230),(42,100953940049993599566864398),(44,76473450479740095229968564),(45,842273747041992855),(47,8670811988390866763918),(48,136351925338169),(49,264948790447315183715521740814),(53,82215848109282772222312456),(54,56826413428427738337034390),(56,34155954870290006558785615),(58,139100771770541),(59,12618036867212570648598),(61,1630361895557537869),(63,963865988305748059),(64,35363515423647907258122246),(68,6899906538517656944782),(73,12322933991431280402446),(76,128658297012323),(78,9335137998015014084814),(80,76473118406819921463394440),(83,1515673),(85,8486511163792654278743),(88,74959820985689772898607192),(90,182),(91,231),(98,100615649869959),(100,1080977166776877137),(117,80273610948643),(120,168228769128466),(123,94018043199622),(126,14499591230488700059682),(136,161630893957126),(163,8264929560728911937686),(173,13392818133256905547802),(174,1053944578930204810),(185,3579078226250094059546),(212,8634040080387332194393),(218,842274847426166938),(222,1058459174680584367),(230,1139543212648366256),(232,12322906976431257542726),(233,100616991629395),(234,900821640501395593),(235,1761465),(236,3449203),(259,1085468127255675049),(265,14499591248083033849922),(271,76473708734157127096631496),(294,31133197558862717653696538),(309,1504253408134668358),(312,126941195970631135958482956),(325,31133197558862717720846350),(341,13651072556336153288754),(344,8670987630975894372491),(353,8670987641421523443850),(355,26599578134329822517215302),(359,1558295504688332826),(362,2190765187496243285937433220562958),(363,100615448510550),(370,1117015867253014617),(378,12281905242),(395,1761466),(397,1139543212648267957),(405,76471457997153916479946886),(416,2454431560583041301546289728946210),(419,71031291808897980798419078),(428,13577312602188029493265),(448,3579078226249221644314),(451,1116995522328051832),(454,4280086028447740739658),(511,2028466290842674116885172300431366),(512,14499438098204019736582),(519,3547457),(521,3547409),(522,3547417),(527,3219763),(539,3449209),(540,1035908187906162790),(541,1053937976423866443),(545,1116972981198831736),(546,3023183),(549,3481935),(550,3514703),(552,3383639),(556,3514711),(559,3416411),(564,1053922586415644778),(568,3579064711052628934726),(569,1062978719843991756),(572,3383655),(574,3481959),(575,32342603061380007271784527),(576,1425494),(578,3383659),(584,102266662387880),(587,3088753),(588,3481969),(592,3416435),(596,8412557571359201657000),(598,842264949606695046),(601,98967724851368),(603,842269349062525062),(605,3416445),(618,9335169526511208620205),(625,684627416971264024),(640,623994626140594960057253593254),(648,11678187609),(655,74959009283906837427200087),(657,95667310641286),(664,927821796849270862),(665,963869287847886934),(667,80273610948698),(668,1008886590141939808),(670,891813343278465159),(677,1135006073687965820),(751,6899884020519520125071),(757,1035926881885814886),(762,102814740168794),(773,196819561537603),(774,846779546565034131),(784,842274297670394003),(787,1058448728514674830),(792,963850593868234838),(794,8670996648620509708426),(796,3383643),(798,103916064104594),(799,1134987379708313724),(802,16980418780),(803,3449175),(810,102816082477195),(812,3383631),(814,12618608822715979259926),(815,2842967),(816,3394610785512998879258),(820,138550143320125),(823,1859767),(824,824239005419749478),(825,102816753819802),(827,1693419986251063352),(832,1589820702147141702),(833,1884387),(841,3481963),(846,100616992120970),(853,96218408665137),(854,1139513522210095258),(858,136351858401432),(866,12618036865563303231567),(872,32644945196747556865630287),(875,15101239470),(876,13355924648408021327914),(879,12618036867212637823055),(889,102816485294234),(890,136353804566617),(891,1026919682631098536),(896,1085463728604979342),(901,132502896590993),(905,1657386792259280913),(908,139104060121269),(910,9298001285247925452954),(913,12618608887593003843671),(924,12482961491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872407,get4 s1872407 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872407 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x36c112804b050d 0xbdc05680af07fe 0xfbc1e181d305f2 0x196431c84bb009a) (w 0xa74193846b08da 0x3940718559098e 0x157c2a6801f012a 0x19a4290855b016e)) (q (w 0x8c281831107d6 0xf4428880b08053 0xa601180290a9a 0x1fc01480230071) (w 0x8c01484810596 0xa622283588047 0x3bc07986d90a85 0x4e00985e48073))) (q (q (w 0x24a01ec2ff02b5 0x17406240298052 0x7ac004863d008f 0x110c0ce857e809b) (w 0x1bcc021404d809a 0x10e0f685f3009a 0x1741c3404d82a6 0x4a026c04d00df)) (q (w 0x4e38e850101c2 0x176c22682570511 0xec1c28379091a 0x4c19581470142) (w 0x6b437b81430282 0x5140b881750c1a 0x10c11d8337044e 0x29c1ea86b50bf6)))) (q (q (q (w 0xf5c31080970b96 0x1bc221857f033a 0x7c140805d00ae 0x13430085f30096) (w 0xee01185988027 0x155a021c1610681 0x1622026c5670046 0x1a04012403b8076)) (q (w 0x1b7a012c30705ba 0xecc00f84a508b2 0x1be15d85910132 0xf8a039c29b08e1) (w 0x69400240798776 0x11a412b8530800b 0x2b405e85f5059e 0x661ea801880fb))) (q (q (w 0x174a03fc3d10aed 0x414085854b0046 0xf741c6408f8212 0xaec19b82570042) (w 0x14cc2f7822708fe 0xf541eb84730bd6 0x42c00f85770502 0x8740848105068a)) (q (w 0xbfc03f85f30692 0x8604785d30c8a 0x8400740118022 0x2e010800a801f) (w 0x18d203fc021043d 0x84254408f8042 0x13e010804e8123 0x169a010c02100b1))))) (q (q (q (q (w 0x1662b582dd07a2 0x5140a9837d0b45 0x169426686930e16 0xb34039829d08ae) (w 0xf5c2cd8059058e 0x82c00f85830aa2 0x15ac1078211041a 0x3c202cc0e50b3e)) (q (w 0x4441e08423083e 0x182c1d983b90256 0x114c23e84a106ae 0x13ac17182cd08ae) (w 0x16841eb859b00b2 0xc00082110416 0xf542d3856b041e 0x62b583d10ad6))) (q (q (w 0x36a001c01b0b29 0xc2b1401b80a2 0x1461e885688007 0xd4436c83bf0085) (w 0x164c04c806f0da2 0x1a4c23e82270a52 0x7c15d86c508ae 0xc6a021c0010b22)) (q (w 0x1c400f4059813a 0x10c03d81d080df 0x68402c85930132 0x153c14084d50922) (w 0x112c01d82270d06 0x7c36f84570d26 0x132a021c3db0b22 0x1c4389858b01ce)))) (q (q (q (w 0x15a4021800306c6 0x1b7c22b84990576 0x15a401a8591003e 0xf9424b8712806b) (w 0x7c2cb806106c6 0xd601a85888087 0xf44020c04105c9 0x15a418b8587006a)) (q (w 0x161a01ac56907aa 0xf542b440598e72 0x15a41eb805880c3 0x39402184ca80b3) (w 0x104037858b01ce 0x164402883d70b0e 0x1642b4800300c2 0x19bc010803a8083))) (q (q (w 0x574081801f0502 0x10410380370202 0xd62b480350a9e 0x115c2ab86930db1) (w 0x16c1688145006f 0x2fc2aa801f0116 0x155a01dc561006a 0x158419b803b0092)) (q (w 0xac400f8555044e 0xc42ac80e50a22 0xf5c01a8007017e 0x15941ea86830abe) (w 0xa7c001400787a2 0x1342ab80210516 0x12c00e81c10332 0xa0400d80db098e)))))) (q (q (q (q (q (w 0x157c1eb8555006a 0x1a741ea8683003e 0x6e28880070a46 0xbfc255807907f5) (w 0x1c8c33081e108a2 0x2b40268557011e 0x139428881c70036 0x155411380350502)) (q (w 0x7c1ea855f07ae 0x6e00383d10aca 0x140c01280e50ab1 0x89c00d80dd0aae) (w 0xf542af83d70aaa 0x6e1e88565003e 0x15842ab86f50091 0xf44003869d0036))) (q (q (w 0x157c1eb8555003e 0x39c2ac400787aa 0x36c2b280650062 0x3404b80bd07a2) (w 0x7c14080070012 0x14da003c3d5006a 0xd1c28f84690092 0x18c400f80d501ca)) (q (w 0xc429c843907ae 0x19541ea83d10026 0x1c02e80350c42 0x5fc0f181c08013) (w 0x2406d8007006a 0x1c01a80090112 0x188425b805a8013 0x2404d8035000e)))) (q (q (q (w 0x93412b8468801b 0xb5c21c851f037a 0x3405680bf0bea 0x2404d809507a2) (w 0xa041ea80070c42 0x1f2003c035003e 0x17d431380770cbe 0x22c04d81b701b2)) (q (w 0x2fc003801f0502 0x2340024009806a 0xaac1d980170066 0x76414486d905a6) (w 0x118422586930c8e 0xaec12b833708c6 0x3ac271846900fa 0x2f405f82810bea))) (q (q (w 0x400f8227006a 0xecc0198080800b 0xcdc36c82ab0512 0xaec00f822704ae) (w 0xf44300400d8002 0x1c05381d70352 0x1a4c0ec800c802f 0x3b423184610896)) (q (w 0x89c12b803f059e 0x14f2006c2bb003e 0x8f4073823303aa 0x5cc18583ff0bc6) (w 0x5c0468661049a 0x17b42a184f70a32 0x2e405681d7001a 0xb0c0028015044e))))) (q (q (q (q (w 0xd405f834d0d06 0x1c053801f0502 0x136407385e2801b 0x146400b802d060e) (w 0x94c12b825909ee 0xe417e82f9005e 0x1054349845f0942 0x1dc22d845708a6)) (q (w 0x75c0e182bb001a 0x1a0c16180b9015a 0xa0401a80bf069a 0x400380a7003e) (w 0x1ec1c48270801b 0x3f4022825b04d6 0x44421184010426 0x2140438083047e))) (q (q (w 0x28c1ab83510262 0x112c23e8693014a 0x116c22b8647082a 0x7c113834d0cba) (w 0xbd200bc001066e 0x1c05384f105c6 0x46c02e86aa8037 0xa0c12a8340803b)) (q (w 0x10dc22683e50cee 0xe141bc8489091a 0xf4438c81450bb6 0x7c048800b00da) (w 0xcdc29a80070386 0x13a005c001006a 0x177403a800b0206 0x7bc0f881f503e6)))) (q (q (q (w 0x1c0e1801d0412 0x175c01a811b00ba 0x32438084d28017 0x8600f8281053a) (w 0x10dc1f286770681 0x176c1c283790912 0x5fc1e88719028a 0x7d40f985dd009e)) (q (w 0x7414b820903e2 0x842e780e709a6 0x1c0e1801f0016 0x14d401a811b00ba) (w 0x2e00085d7066e 0x96c144803306f9 0x4ac08884230802 0x11e4242835706a2))) (q (q (w 0x23400584310cb2 0x175c19b801b002e 0x14d42e8850f09e2 0xb0c0028015001a) (w 0x29c0e182810d06 0xd405c80bf000e 0x2400f8227069a 0xf4403f40058002)) (q (w 0xb404683ff047a 0x1b5c20a80e7098e 0xc2c12c855908b6 0x9340b986df061e) (w 0x7c11381c30cc2 0x139400a85210ab6 0x60008007014e 0x139417183d10ac9))))))) (q (q (q (q (q (w 0x10ea004c007014e 0x140c004824d0002 0x14291804d0aae 0x2f405f80ad003e) (w 0x157a000c0350172 0x1782002c001016e 0x145c01582570702 0x17c1ea85f70baa)) (q (w 0x2b400f809b00ba 0x19c2004c0350172 0x2e01a80bd017e 0x241ea802b0155) (w 0x29c002800b0136 0x1b62000c001000e 0x6bc0a283fb007a 0x7c027817f03fa))) (q (q (w 0x171c2e28337006a 0x8c02f83d50b9a 0xb5c2de805d0236 0x2f400085550c62) (w 0x75c01a80ad017e 0x160238001800e 0x5fa004c00101b5 0x2404b81b7096e)) (q (w 0x75c2aa8005006a 0x1ac0014009800e 0x1540c3806900ce 0x103c209844d0412) (w 0x16f436c848f091a 0x134402581c3003e 0x18340f785c700a6 0x76c0a181b5028a)))) (q (q (q (w 0x14318867307a2 0x75c2aa800900ae 0x1c0538001006a 0x15c1a385c7066e) (w 0x141a680010012 0x1c0eb80350aaa 0x1c0eb83d50b8a 0x7c12b80628013)) (q (w 0xa7c1d880028017 0x13640d4828b052a 0x1c05381d7003e 0xcdc005400d8012) (w 0x7c0048227001a 0x61c1b18028801b 0xa5416a4015803e 0xc1d683b1070a))) (q (q (w 0x175c2698337002a 0x3400f8009044e 0xf4400980530096 0xd433980110286) (w 0x1782006c0070002 0x4c018800d0056 0x6407b809707a2 0x524002814502e2)) (q (w 0x3601a815302a2 0x25c31f80230a6d 0xd40cc80db0d5a 0x544006804f0002) (w 0x360038035000a 0xa043918337006d 0x2dc2af8009003e 0x13940a2800905c6))))) (q (q (q (w 0x55c2b08007014e 0x3a008c00d006a 0x442b281cf0396 0x340038035029a) (w 0x3c34e80da801f 0xf92007c00d0002 0x114400184ab06c6 0xa040268723039a)) (q (w 0x2400381c3003e 0x4ec0a185650abe 0x1c0a784b3039e 0x2c2ab4003806a) (w 0x12c0a28561066e 0x24113800d001e 0x73c2b2400b803e 0x53c00184b305c6))) (q (q (w 0x2401a855f0016 0x3400380a709ca 0x1c01a83d50ce6 0x1c01a81b50002) (w 0x177c25640038002 0xc0db81b3000a 0x160008035000e 0x401a802703d1)) (w 0x1c00181b3026e 0x2d4002804d000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h119 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872407 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1535,Z3319,Z4160⟩,⟨Z455,Z1958,Z3794,Z455⟩,⟨(R u82 Z906 82),Z2330,Z3942,(R u82 Z906 82)⟩,⟨Z1182,(R (R Z2748 u119 119) u125 125),(R Z4049 u27 27),Z1182⟩⟩,⟨⟨(R u65 Z128 65),Z1746,Z3496,(R u65 Z128 65)⟩,⟨Z562,Z2031,Z3835,Z562⟩,⟨Z964,Z2435,(R Z3981 u23 23),Z964⟩,⟨Z1288,Z2859,Z4091,Z1288⟩⟩,⟨⟨Z244,(R u98 Z1826 98),Z3641,Z244⟩,⟨(R Z669 u109 109),(R u98 Z2154 98),Z3878,(R Z669 u109 109)⟩,⟨(R u82 Z1010 82),(R u34 (R u18 Z2557 18) 34),Z4006,(R u82 Z1010 82)⟩,⟨(R Z1388 u95 95),(R u57 Z2969 57),Z4116,(R Z1388 u95 95)⟩⟩,⟨⟨Z345,(R (R Z1899 u97 97) u109 109),Z3737,Z345⟩,⟨(R u80 (R u79 Z807 79) 80),Z2232,Z3918,(R u80 (R u79 Z807 79) 80)⟩,⟨(R u18 Z1083 18),Z2647,(R Z4029 u23 23),(R u18 Z1083 18)⟩,⟨Z1481,(R (R Z3093 u59 59) u64 64),Z4135,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u32 (R Z1632 u16 16) 32) u64 64),Z3328,(R u65 Z25 65)⟩,⟨(R Z511 u66 66),(R (R Z1984 u47 47) u55 55),Z3805,(R Z511 u66 66)⟩,⟨(R u82 Z912 82),Z2335,Z3947,(R u82 Z912 82)⟩,⟨Z1211,Z2763,(R (R Z4055 u29 29) u109 109),Z1211⟩⟩,⟨⟨Z146,Z1764,Z3553,Z146⟩,⟨(R u80 Z598 80),Z2045,Z3854,(R u80 Z598 80)⟩,⟨(R u18 Z972 18),(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3985 u29 29),(R u18 Z972 18)⟩,⟨(R u82 Z1319 82),Z2901,Z4103,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z294 u66 66),(R u98 Z1837 98),Z3683,(R Z294 u66 66)⟩,⟨(R Z694 u16 16),Z2166,(R Z3901 u27 27),(R Z694 u16 16)⟩,⟨Z1051,(R u98 (R u82 Z2586 82) 98),Z4014,Z1051⟩,⟨Z1423,(R Z3013 u121 121),Z4120,Z1423⟩⟩,⟨⟨Z372,(R u34 Z1906 34),Z3756,Z372⟩,⟨(R (R u80 Z829 80) u96 96),Z2254,(R Z3924 u29 29),(R (R u80 Z829 80) u96 96)⟩,⟨(R u82 Z1113 82),Z2664,(R (R Z4034 u27 27) u29 29),(R u82 Z1113 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3123 u128 128),Z4141,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R u1 Z1669 1) 34),Z3341,(R u65 Z31 65)⟩,⟨(R u79 Z539 79),(R (R Z2009 u111 111) u119 119),Z3823,(R u79 Z539 79)⟩,⟨(R (R Z938 u23 23) u27 27),Z2339,Z3952,(R (R Z938 u23 23) u27 27)⟩,⟨Z1218,Z2782,(R Z4059 u29 29),Z1218⟩⟩,⟨⟨Z194,Z1791,Z3614,Z194⟩,⟨Z627,Z2059,Z3863,Z627⟩,⟨(R u18 Z986 18),(R u80 Z2479 80),Z3994,(R u18 Z986 18)⟩,⟨(R u82 Z1332 82),(R (R Z2910 u119 119) u128 128),Z4107,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z331 79),Z1852,Z3716,(R u79 Z331 79)⟩,⟨(R u80 Z711 80),(R (R Z2195 u47 47) u59 59),Z3907,(R u80 Z711 80)⟩,⟨Z1063,(R (R Z2615 u55 55) u59 59),(R Z4020 u23 23),Z1063⟩,⟨Z1430,(R u127 (R u123 Z3051 123) 127),(R Z4125 u109 109),Z1430⟩⟩,⟨⟨Z406,Z1929,Z3762,Z406⟩,⟨(R u18 (R u1 Z838 1) 18),Z2272,(R Z3930 u109 109),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1158,Z2679,(R (R Z4040 u27 27) u109 109),Z1158⟩,⟨(R u32 Z1512 32),(R (R Z3201 u61 61) u64 64),Z4146,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1737 98),Z3451,(R u65 Z117 65)⟩,⟨(R u79 Z551 79),Z2018,Z3829,(R u79 Z551 79)⟩,⟨Z951,Z2369,Z3956,Z951⟩,⟨Z1262,Z2794,(R Z4064 u29 29),Z1262⟩⟩,⟨⟨(R u65 Z233 65),(R Z1796 u97 97),Z3620,(R u65 Z233 65)⟩,⟨(R u79 Z647 79),(R u57 Z2074 57),Z3873,(R u79 Z647 79)⟩,⟨(R u82 Z1000 82),Z2511,Z4000,(R u82 Z1000 82)⟩,⟨Z1381,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4112,Z1381⟩⟩,⟨⟨(R u79 Z341 79),Z1867,Z3722,(R u79 Z341 79)⟩,⟨(R u79 Z761 79),(R Z2218 u111 111),Z3913,(R u79 Z761 79)⟩,⟨Z1070,(R u123 Z2629 123),(R Z4025 u23 23),Z1070⟩,⟨(R Z1445 u96 96),(R u123 (R Z3068 u121 121) 123),(R Z4129 u109 109),(R Z1445 u96 96)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1942 98),Z3784,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2299 u47 47) u61 61),Z3936,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2722 u55 55) u61 61),(R Z4044 u27 27),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1520,(R (R Z3225 u125 125) u128 128),Z4154,Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1536,Z3321,Z4163⟩,⟨Z460,(R (R Z1979 u47 47) u55 55),Z3799,Z460⟩,⟨(R u82 Z907 82),Z2331,(R Z3943 u23 23),(R u82 Z907 82)⟩,⟨(R u32 Z1196 32),(R (R Z2752 u119 119) u125 125),(R Z4051 u29 29),(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z129 65),Z1751,Z3500,(R u65 Z129 65)⟩,⟨(R Z588 u16 16),Z2039,Z3837,(R Z588 u16 16)⟩,⟨Z966,(R (R Z2456 u47 47) u64 64),(R Z3982 u23 23),Z966⟩,⟨(R u18 Z1290 18),(R (R Z2883 u55 55) u64 64),Z4093,(R u18 Z1290 18)⟩⟩,⟨⟨Z249,(R u98 Z1827 98),Z3674,Z249⟩,⟨Z671,(R u98 Z2157 98),Z3881,Z671⟩,⟨(R u82 Z1011 82),(R u34 (R u18 Z2561 18) 34),Z4007,(R u82 Z1011 82)⟩,⟨Z1394,(R u57 Z2971 57),Z4117,Z1394⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1900 u97 97) u109 109),Z3738,(R u79 Z346 79)⟩,⟨(R u80 (R u79 Z808 79) 80),Z2233,Z3921,(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1103 82),Z2652,(R Z4030 u23 23),(R u82 Z1103 82)⟩,⟨Z1490,(R (R Z3094 u59 59) u64 64),Z4136,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1663 1) 34),Z3333,(R u65 Z26 65)⟩,⟨Z512,Z1988,Z3806,Z512⟩,⟨(R u82 Z914 82),Z2336,Z3949,(R u82 Z914 82)⟩,⟨Z1212,Z2767,(R Z4056 u29 29),Z1212⟩⟩,⟨⟨Z158,Z1765,Z3555,Z158⟩,⟨(R u80 Z603 80),Z2047,Z3858,(R u80 Z603 80)⟩,⟨(R u18 Z974 18),(R (R Z2461 u16 16) u64 64),(R Z3986 u29 29),(R u18 Z974 18)⟩,⟨(R u82 Z1323 82),(R (R Z2906 u119 119) u128 128),(R Z4104 u109 109),(R u82 Z1323 82)⟩⟩,⟨⟨Z300,(R u98 Z1838 98),Z3684,Z300⟩,⟨(R Z695 u16 16),Z2170,(R Z3902 u29 29),(R Z695 u16 16)⟩,⟨Z1053,(R u98 (R u82 Z2587 82) 98),Z4016,Z1053⟩,⟨Z1424,(R Z3015 u121 121),Z4122,Z1424⟩⟩,⟨⟨(R Z374 u16 16),(R u34 Z1910 34),Z3758,(R Z374 u16 16)⟩,⟨Z830,Z2256,Z3926,Z830⟩,⟨(R u82 Z1115 82),Z2665,(R Z4036 u27 27),(R u82 Z1115 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3177,Z4142,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u34 (R Z1729 u2 2) 34),Z3399,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u79 Z543 79),(R (R Z2010 u111 111) u119 119),Z3826,(R u79 Z543 79)⟩,⟨Z948,Z2345,Z3953,Z948⟩,⟨(R Z1234 u96 96),Z2787,(R Z4060 u29 29),(R Z1234 u96 96)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1793 u97 97),Z3615,(R u1 Z206 1)⟩,⟨(R (R Z639 u15 15) u29 29),Z2060,Z3864,(R (R Z639 u15 15) u29 29)⟩,⟨Z995,(R (R Z2482 u111 111) u128 128),Z3996,Z995⟩,⟨Z1369,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4108,Z1369⟩⟩,⟨⟨(R u79 Z334 79),Z1854,Z3718,(R u79 Z334 79)⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R Z2196 u47 47) u59 59),(R Z3908 u109 109),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1064,(R (R Z2616 u55 55) u59 59),(R Z4022 u23 23),Z1064⟩,⟨Z1436,(R u127 (R u123 Z3061 123) 127),(R Z4126 u109 109),Z1436⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1932 98),Z3763,(R u1 Z420 1)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2273,Z3931,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1161,Z2690,(R Z4041 u27 27),Z1161⟩,⟨(R u32 Z1514 32),Z3220,Z4150,(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1739 98),Z3458,(R u65 Z125 65)⟩,⟨(R u79 Z555 79),Z2019,Z3830,(R u79 Z555 79)⟩,⟨Z960,Z2374,Z3957,Z960⟩,⟨Z1267,Z2799,Z4081,Z1267⟩⟩,⟨⟨(R u65 Z237 65),(R Z1798 u97 97),Z3632,(R u65 Z237 65)⟩,⟨Z652,(R u57 Z2076 57),Z3874,Z652⟩,⟨(R u82 Z1007 82),(R (R Z2538 u97 97) u121 121),Z4003,(R u82 Z1007 82)⟩,⟨(R u123 Z1382 123),Z2965,Z4113,(R u123 Z1382 123)⟩⟩,⟨⟨Z342,Z1868,Z3724,Z342⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2223,Z3914,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1072,(R u123 Z2635 123),(R Z4026 u23 23),Z1072⟩,⟨(R Z1446 u96 96),Z3071,(R Z4131 u109 109),(R Z1446 u96 96)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1943 98),Z3787,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2300 u47 47) u61 61),Z3938,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2724 u55 55) u61 61),(R Z4045 u27 27),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1532,(R (R Z3226 u125 125) u128 128),Z4156,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1552 u96 96),Z3323,Z4164⟩,⟨Z471,(R (R Z1982 u47 47) u55 55),Z3801,Z471⟩,⟨(R u82 Z909 82),Z2332,(R Z3944 u27 27),(R u82 Z909 82)⟩,⟨(R u32 Z1199 32),Z2753,(R Z4053 u29 29),(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1752,Z3515,(R u65 Z130 65)⟩,⟨(R Z590 u16 16),Z2040,Z3840,(R Z590 u16 16)⟩,⟨Z967,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3983 u27 27),Z967⟩,⟨(R u18 Z1297 18),(R (R Z2884 u55 55) u64 64),Z4095,(R u18 Z1297 18)⟩⟩,⟨⟨Z255,(R u98 Z1828 98),Z3680,Z255⟩,⟨Z678,(R u98 Z2158 98),Z3899,Z678⟩,⟨Z1023,(R u98 (R u82 Z2577 82) 98),Z4008,Z1023⟩,⟨(R u32 Z1411 32),(R u57 Z2972 57),Z4118,(R u32 Z1411 32)⟩⟩,⟨⟨Z349,(R (R Z1903 u97 97) u109 109),Z3739,Z349⟩,⟨(R u80 (R u79 Z810 79) 80),Z2242,(R Z3922 u23 23),(R u80 (R u79 Z810 79) 80)⟩,⟨(R u82 Z1107 82),Z2655,(R Z4032 u23 23),(R u82 Z1107 82)⟩,⟨(R Z1494 u95 95),(R (R Z3096 u59 59) u64 64),Z4139,(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1666 1) 34),Z3335,(R u65 Z28 65)⟩,⟨Z516,(R (R Z2005 u111 111) u119 119),Z3808,Z516⟩,⟨(R u82 (R Z916 u66 66) 82),Z2337,Z3950,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1214,Z2768,(R Z4057 u29 29),Z1214⟩⟩,⟨⟨Z159,Z1779,Z3559,Z159⟩,⟨Z618,Z2051,Z3860,Z618⟩,⟨(R u18 Z983 18),(R u80 Z2474 80),Z3991,(R u18 Z983 18)⟩,⟨(R u82 Z1325 82),(R (R Z2907 u119 119) u128 128),Z4105,(R u82 Z1325 82)⟩⟩,⟨⟨Z307,(R u98 Z1839 98),Z3686,Z307⟩,⟨(R u80 Z700 80),(R (R Z2191 u47 47) u59 59),Z3904,(R u80 Z700 80)⟩,⟨Z1057,Z2594,(R (R Z4017 u23 23) u27 27),Z1057⟩,⟨Z1428,(R u127 (R u123 Z3049 123) 127),Z4123,Z1428⟩⟩,⟨⟨(R Z375 u16 16),(R u34 Z1916 34),Z3759,(R Z375 u16 16)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2261,Z3928,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),Z2670,(R Z4038 u27 27),(R u82 Z1120 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3198 u61 61) u64 64),Z4143,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1735 98),Z3439,Z88⟩,⟨(R u79 Z544 79),Z2011,Z3827,(R u79 Z544 79)⟩,⟨Z949,Z2367,Z3954,Z949⟩,⟨Z1235,Z2788,(R Z4061 u29 29),Z1235⟩⟩,⟨⟨(R u65 Z231 65),(R Z1794 u97 97),Z3618,(R u65 Z231 65)⟩,⟨(R u79 Z645 79),Z2063,Z3866,(R u79 Z645 79)⟩,⟨(R u82 Z997 82),Z2488,(R Z3997 u109 109),(R u82 Z997 82)⟩,⟨(R u123 Z1371 123),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4109,(R u123 Z1371 123)⟩⟩,⟨⟨(R u79 Z335 79),Z1855,Z3719,(R u79 Z335 79)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u123 Z2204 123),Z3911,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1065,(R (R Z2619 u55 55) u59 59),(R Z4023 u23 23),Z1065⟩,⟨(R Z1442 u96 96),(R u127 (R u123 Z3062 123) 127),(R Z4127 u109 109),(R Z1442 u96 96)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1936 98),Z3764,(R u65 Z437 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2274,Z3934,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1167,Z2697,(R Z4042 u27 27),Z1167⟩,⟨(R u32 Z1516 32),Z3223,Z4152,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1740 98),Z3488,(R u65 Z126 65)⟩,⟨(R u79 Z556 79),Z2020,Z3831,(R u79 Z556 79)⟩,⟨Z961,Z2375,Z3959,Z961⟩,⟨Z1273,Z2802,(R Z4083 u109 109),Z1273⟩⟩,⟨⟨(R u65 Z238 65),Z1799,Z3633,(R u65 Z238 65)⟩,⟨(R u79 Z656 79),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3875,(R u79 Z656 79)⟩,⟨(R u82 Z1008 82),(R (R Z2539 u97 97) u121 121),Z4004,(R u82 Z1008 82)⟩,⟨(R u123 Z1383 123),(R u57 Z2966 57),(R Z4114 u109 109),(R u123 Z1383 123)⟩⟩,⟨⟨(R u79 Z343 79),Z1881,Z3733,(R u79 Z343 79)⟩,⟨(R u80 (R u79 Z804 79) 80),Z2229,Z3916,(R u80 (R u79 Z804 79) 80)⟩,⟨Z1074,(R u123 Z2640 123),(R Z4027 u23 23),Z1074⟩,⟨Z1478,Z3085,(R Z4132 u109 109),Z1478⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1948 98),Z3789,(R u65 Z450 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2302 u47 47) u61 61),Z3939,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2726 u55 55) u61 61),(R Z4046 u27 27),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1533,(R (R Z3227 u125 125) u128 128),Z4157,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 (R u31 Z1607 31) 32),Z3325,Z4167⟩,⟨Z472,(R (R Z1983 u47 47) u55 55),Z3803,Z472⟩,⟨(R u82 Z910 82),Z2333,(R Z3945 u29 29),(R u82 Z910 82)⟩,⟨(R u32 Z1202 32),Z2755,(R Z4054 u29 29),(R u32 Z1202 32)⟩⟩,⟨⟨Z139,Z1763,Z3517,Z139⟩,⟨(R u80 Z597 80),Z2042,Z3841,(R u80 Z597 80)⟩,⟨Z970,(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3984 u27 27),Z970⟩,⟨(R u82 Z1316 82),Z2898,Z4099,(R u82 Z1316 82)⟩⟩,⟨⟨Z261,(R u98 Z1836 98),Z3682,Z261⟩,⟨Z680,(R u98 Z2160 98),(R Z3900 u23 23),Z680⟩,⟨(R (R Z1044 u23 23) u29 29),(R u98 (R u82 Z2583 82) 98),Z4010,(R (R Z1044 u23 23) u29 29)⟩,⟨(R u32 Z1413 32),Z3004,Z4119,(R u32 Z1413 32)⟩⟩,⟨⟨Z369,(R (R Z1904 u97 97) u109 109),Z3741,Z369⟩,⟨(R u80 (R u79 Z812 79) 80),Z2250,(R Z3923 u27 27),(R u80 (R u79 Z812 79) 80)⟩,⟨(R u82 Z1109 82),Z2656,(R Z4033 u23 23),(R u82 Z1109 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u123 Z3100 123),Z4140,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1668 1) 34),Z3339,(R u65 Z29 65)⟩,⟨Z521,(R (R Z2008 u111 111) u119 119),Z3809,Z521⟩,⟨Z917,Z2338,(R Z3951 u109 109),Z917⟩,⟨Z1215,Z2781,(R Z4058 u29 29),Z1215⟩⟩,⟨⟨(R Z193 u66 66),Z1790,Z3560,(R Z193 u66 66)⟩,⟨Z625,Z2054,Z3861,Z625⟩,⟨(R u18 Z985 18),(R u80 Z2476 80),Z3993,(R u18 Z985 18)⟩,⟨(R u82 Z1329 82),(R (R Z2909 u119 119) u128 128),Z4106,(R u82 Z1329 82)⟩⟩,⟨⟨Z329,Z1850,Z3688,Z329⟩,⟨(R u80 Z701 80),(R (R Z2193 u47 47) u59 59),Z3906,(R u80 Z701 80)⟩,⟨Z1058,Z2597,(R (R Z4018 u23 23) u29 29),Z1058⟩,⟨Z1429,(R u127 (R u123 Z3050 123) 127),(R Z4124 u109 109),Z1429⟩⟩,⟨⟨(R u80 Z399 80),(R u34 Z1917 34),Z3760,(R u80 Z399 80)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2262,Z3929,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1156,Z2673,(R Z4039 u27 27),Z1156⟩,⟨Z1500,(R (R Z3200 u61 61) u64 64),Z4144,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1736 98),Z3445,(R u1 Z99 1)⟩,⟨(R u79 Z550 79),Z2015,Z3828,(R u79 Z550 79)⟩,⟨Z950,Z2368,Z3955,Z950⟩,⟨(R (R Z1256 u27 27) u29 29),Z2793,(R Z4063 u29 29),(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1795 u97 97),Z3619,(R u65 Z232 65)⟩,⟨(R u79 Z646 79),Z2064,Z3868,(R u79 Z646 79)⟩,⟨(R u82 Z998 82),(R u57 Z2499 57),(R Z3998 u109 109),(R u82 Z998 82)⟩,⟨Z1375,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4110,Z1375⟩⟩,⟨⟨(R u79 Z340 79),Z1866,Z3721,(R u79 Z340 79)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u123 Z2206 123),Z3912,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1069,(R (R Z2620 u55 55) u59 59),(R (R Z4024 u23 23) u109 109),Z1069⟩,⟨(R Z1443 u96 96),(R u127 (R u123 Z3063 123) 127),(R Z4128 u109 109),(R Z1443 u96 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1937 98),Z3774,(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2297 u47 47) u61 61),Z3935,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1176 u95 95),(R (R Z2721 u55 55) u61 61),(R Z4043 u27 27),(R Z1176 u95 95)⟩,⟨Z1519,(R (R Z3224 u125 125) u128 128),Z4153,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3489,(R u65 Z127 65)⟩,⟨(R u79 Z557 79),Z2021,Z3833,(R u79 Z557 79)⟩,⟨Z962,(R Z2377 u109 109),Z3960,Z962⟩,⟨(R Z1285 u121 121),Z2804,Z4085,(R Z1285 u121 121)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1815 34),Z3639,(R u65 Z239 65)⟩,⟨(R u79 Z658 79),(R u98 Z2145 98),Z3876,(R u79 Z658 79)⟩,⟨(R u82 Z1009 82),(R u34 (R u18 Z2551 18) 34),Z4005,(R u82 Z1009 82)⟩,⟨(R u123 Z1387 123),(R u57 Z2968 57),Z4115,(R u123 Z1387 123)⟩⟩,⟨⟨(R u79 Z344 79),Z1894,Z3735,(R u79 Z344 79)⟩,⟨(R u80 (R u79 Z805 79) 80),Z2230,Z3917,(R u80 (R u79 Z805 79) 80)⟩,⟨(R u18 Z1081 18),(R Z2643 u119 119),(R Z4028 u23 23),(R u18 Z1081 18)⟩,⟨Z1479,(R (R Z3092 u59 59) u64 64),Z4134,Z1479⟩⟩,⟨⟨(R u65 Z452 65),Z1955,Z3791,(R u65 Z452 65)⟩,⟨(R u82 Z902 82),Z2329,Z3941,(R u82 Z902 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),(R Z4048 u27 27),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1534,Z3317,Z4158,Z1534⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
