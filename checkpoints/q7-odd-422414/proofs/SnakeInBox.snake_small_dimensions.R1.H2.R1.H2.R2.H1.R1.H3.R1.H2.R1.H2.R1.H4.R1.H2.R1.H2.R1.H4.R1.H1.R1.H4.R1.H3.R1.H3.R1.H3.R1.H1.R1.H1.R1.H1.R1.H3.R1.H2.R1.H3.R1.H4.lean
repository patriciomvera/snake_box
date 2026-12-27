import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2517968 : Store4 := (node (node (node (node (node (lf 155655) (lf 7315267629) (lf 136903761928345) (lf 3162439)) (node (lf 96216999387271) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3473785)) (node (lf 30238650327047) (lf 14027432139) (lf 16175169744) (lf 16107044892)) (node (lf 1302681) (lf 117661972979858) (lf 3416479) (lf 14362001475))) (node (node (lf 9597689991) (lf 96218677297294) (lf 68725987057741) (lf 3408215)) (node (lf 7600842271574581174406) (lf 98530627489893313900199942) (lf 108807751456828358694338600) (lf 3506559)) (node (lf 6715326495144419672198) (lf 114912858300559) (lf 68727597867093) (lf 136350046027806)) (node (lf 1400995) (lf 1761367) (lf 3375385) (lf 123159664394326))) (node (node (lf 2885804043) (lf 1499191) (lf 53332690051153) (lf 3178857)) (node (lf 5570224147) (lf 7047159881) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 10268893321) (lf 53331750395921) (lf 13872528070710125068344) (lf 15704342563)) (node (lf 56628540137479) (lf 14430134471) (lf 3195173) (lf 15436914790))) (node (node (lf 1171471) (lf 66524279136281) (lf 128658163130530) (lf 3441009)) (node (lf 117108257235091) (lf 12175328511995280900106) (lf 68727060930605) (lf 131951596797976)) (node (lf 1279072873654419468) (lf 132505178579089) (lf 8658067577) (lf 128654538260526)) (node (lf 7046766601) (lf 66526426865689) (lf 3309875) (lf 136355548954736)))) (node (node (node (lf 1335431) (lf 26941189349391) (lf 9150593986187708924056) (lf 3244363)) (node (lf 113811198713999) (lf 1745101) (lf 15504007367) (lf 3375485)) (node (lf 84023517546404981246148614) (lf 15906513101) (lf 7852417075) (lf 10940039198)) (node (lf 1843359) (lf 7852433491) (lf 3547567) (lf 16107044931))) (node (node (lf 13355835527) (lf 62125695672337) (lf 68725718491165) (lf 3318163)) (node (lf 26939175837705) (lf 113812943986823) (lf 136905372803273) (lf 86871082516496)) (node (lf 7896026205551489900678) (lf 936862535504150670) (lf 16443539668) (lf 12214255651)) (node (lf 434221) (lf 52232775721031) (lf 3277083) (lf 128657222615126))) (node (node (lf 5033517067) (lf 31339772698647) (lf 12987084341976450695248) (lf 3359083)) (node (lf 12013707411) (lf 13490512009) (lf 129758144512202) (lf 10200834072)) (node (lf 17044376608779) (lf 62128917192721) (lf 136905574121688) (lf 16643981347)) (node (lf 127005338443943) (lf 972895731106496662) (lf 3309863) (lf 16108003440))) (node (node (lf 43431850270727) (lf 11511308765289616048152) (lf 958565) (lf 3359091)) (node (lf 1237015) (lf 13758980235) (lf 131957302001868) (lf 286748)) (node (lf 34636696870927) (lf 8265082710607389065360) (lf 8658034785) (lf 12214362166)) (node (lf 127554691580040) (lf 123709622509781) (lf 3473719) (lf 127554691580040)))) (node (node (node (lf 89070240874630) (lf 11142112670088899674126) (lf 14765670602) (lf 3440975)) (node (lf 96217938911367) (lf 1630279) (lf 66528037642343) (lf 3473789)) (node (lf 100615582834823) (lf 44535523139599) (lf 203417436438578) (lf 113260301500446)) (node (lf 1843345) (lf 7852499029) (lf 3375377) (lf 123159127523406))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 6510338135) (lf 3490145)) (node (lf 10035244958226898321416) (lf 963883583378350214) (lf 8855486620552901755048) (lf 100065222246416)) (node (lf 31337759301641) (lf 1712209) (lf 1892567) (lf 13825761358)) (node (lf 15302197410) (lf 52232641372183) (lf 3522845) (lf 15033213024))) (node (node (lf 13624270987) (lf 11437260579666835849238) (lf 15101305049) (lf 3506539)) (node (lf 14161207443) (lf 15638012041) (lf 129207784521898) (lf 10201096216)) (node (lf 10671579275) (lf 123709085573321) (lf 1711438235534524524) (lf 100067235512366)) (node (lf 127005338427527) (lf 48934106603545) (lf 3391789) (lf 1876092))) (node (node (lf 25840603750411) (lf 11946770586) (lf 2007269) (lf 3506547)) (node (lf 17044108140551) (lf 15772246155) (lf 62129454063665) (lf 548892)) (node (lf 10551960982613777399822) (lf 5839167571) (lf 3195139) (lf 12214640694)) (node (lf 10994466657705893576714) (lf 123709622509721) (lf 3211577) (lf 10994466657705893576714)))) (node (node (node (lf 4764852231) (lf 96218677297294) (lf 14094516378) (lf 3162451)) (node (lf 6420178585566483398790) (lf 56630687948871) (lf 66527500754985) (lf 3383707)) (node (lf 118208171532435) (lf 12322848423588720623630) (lf 8121131093) (lf 15369224222)) (node (lf 352291) (lf 14832836821) (lf 3178773) (lf 128656685744206))) (node (node (lf 40133852274697) (lf 100067571941522) (lf 6376054815) (lf 3359079)) (node (lf 936828446616682632) (lf 5436416071) (lf 59930565173291) (lf 123154966773776)) (node (lf 10330573028832560988180) (lf 62128917192783) (lf 2039929) (lf 15033720928)) (node (lf 56628540153895) (lf 12617996332616565440534) (lf 3473695) (lf 131956428636256))) (node (node (lf 15944059559947) (lf 31339772813337) (lf 1859683) (lf 3342701)) (node (lf 15944596496403) (lf 43435877294091) (lf 62129722712109) (lf 10201374744)) (node (lf 1269899) (lf 123709085573265) (lf 1056863) (lf 123156980039726)) (node (lf 7046766631) (lf 66526426882121) (lf 3457327) (lf 15436054630))) (node (node (lf 43433863667727) (lf 581699) (lf 57731273252903) (lf 3375481)) (node (lf 47830433718279) (lf 5167996941) (lf 13577380161131920359472) (lf 827420)) (node (lf 10671546511) (lf 14430150867) (lf 3285391) (lf 131953610063926)) (node (lf 15771984011) (lf 136903762026649) (lf 3178821) (lf 15771984011))))) (node (node (node (node (lf 9518817198302440800262) (lf 11068532859376786292748) (lf 9150593986187843240088) (lf 3211591)) (node (lf 113809185431687) (lf 1679561) (lf 1612345298024710182) (lf 3539321)) (node (lf 47830836371463) (lf 14832738507) (lf 16175136976) (lf 16643981340)) (node (lf 15100797081) (lf 1744981) (lf 3449251) (lf 15033172035))) (node (node (lf 13355786375) (lf 26941189365777) (lf 53332555702301) (lf 3424599)) (node (lf 1187857) (lf 98531217785703672605851654) (lf 108807751488355205353373736) (lf 3539327)) (node (lf 7895918115861830975622) (lf 114912858267791) (lf 68727597867061) (lf 10604216350)) (node (lf 1466531) (lf 52232775721043) (lf 3490073) (lf 14362124374))) (node (node (lf 5033287691) (lf 34638441930803) (lf 53332555800657) (lf 3211625)) (node (lf 3422773267) (lf 14027399367) (lf 130307900334251) (lf 9664692240)) (node (lf 972861642219094152) (lf 62127843418129) (lf 13872528070709319761976) (lf 15704809578)) (node (lf 88858040197222780681601030) (lf 118211661586583) (lf 3227941) (lf 15704342629))) (node (node (lf 17043571204107) (lf 66524279119897) (lf 827491) (lf 3457393)) (node (lf 10201768082) (lf 13893214411) (lf 110016824881924623227781164) (lf 136349643374616)) (node (lf 1302559) (lf 132506252353737) (lf 8658067569) (lf 131953073193006)) (node (lf 11342766217) (lf 66526963769417) (lf 3359031) (lf 16107143280)))) (node (node (node (lf 1204363) (lf 34637770743847) (lf 14832787659) (lf 3342667)) (node (lf 96217938911371) (lf 1876173) (lf 15504007335) (lf 3391869)) (node (lf 87421443301523) (lf 15906611405) (lf 6644457523) (lf 95668115193886)) (node (lf 1253521) (lf 5704933397) (lf 3383707) (lf 16643981379))) (node (node (lf 11208417415) (lf 62125695639569) (lf 15101305045) (lf 3375457)) (node (lf 44531361882121) (lf 127008023109831) (lf 136905372803241) (lf 9663963152)) (node (lf 7896026205551422750854) (lf 114363102478478) (lf 2040039) (lf 12215148598)) (node (lf 10773348927599370633250) (lf 52232775720983) (lf 3391773) (lf 131955757547606))) (node (node (lf 13624254603) (lf 30239992635415) (lf 12987084341976450662480) (lf 3391851)) (node (lf 14161191059) (lf 14564335817) (lf 129758144512170) (lf 10939990040)) (node (lf 1270031589404983306) (lf 123709085573325) (lf 70926889558125) (lf 16644333688)) (node (lf 100616656707719) (lf 1777753) (lf 3162411) (lf 16643981413))) (node (node (lf 25840603766799) (lf 1466539) (lf 1876195) (lf 3391859)) (node (lf 17044108140563) (lf 15772278987) (lf 1974385) (lf 1335324)) (node (lf 10551816850382935736334) (lf 8855378520966094717072) (lf 8657969249) (lf 113261912113206)) (node (lf 1400875) (lf 119311441764505) (lf 3506487) (lf 1400875)))) (node (node (node (lf 1105927) (lf 11142112670088899641358) (lf 120960373571738) (lf 3457359)) (node (lf 113810124955783) (lf 47834058006599) (lf 62129454243913) (lf 3506557)) (node (lf 118207768879239) (lf 44535523106831) (lf 203416228479026) (lf 117658348077086)) (node (lf 123155906756752) (lf 14564368595) (lf 3457297) (lf 13825253454))) (node (node (lf 1122313) (lf 3691405331) (lf 6510338127) (lf 3514795)) (node (lf 10035389073414974177288) (lf 1035941177416278150) (lf 9150634525732254580904) (lf 9664225296)) (node (lf 48929945346057) (lf 53331750412365) (lf 1892535) (lf 14362001443)) (node (lf 1368103) (lf 12617996333166656897094) (lf 3359007) (lf 15369764960))) (node (node (lf 11476885643) (lf 11437260579116744491030) (lf 15101305041) (lf 3539307)) (node (lf 14161240211) (lf 8560262142083443769480) (lf 1941613) (lf 113259898847256)) (node (lf 10671579275) (lf 132505178595529) (lf 1711438235534524508) (lf 11677491246)) (node (lf 8486322021408760414342) (lf 53332287348809) (lf 3359023) (lf 128658296356966))) (node (node (lf 43432789794827) (lf 4228309039) (lf 1892455) (lf 3539315)) (node (lf 30238650343447) (lf 1053955576194228362) (lf 13577380161132188991568) (lf 13825064988)) (node (lf 10551960982613777367054) (lf 5704933395) (lf 3219847) (lf 15369420854)) (node (lf 10994736873683535806474) (lf 119311441666201) (lf 3326265) (lf 10994736873683535806474)))) (node (node (node (lf 4764917767) (lf 11745444006) (lf 1810525) (lf 3277139)) (node (lf 7600770206283894702214) (lf 47834057990151) (lf 66528037642313) (lf 3408255)) (node (lf 118209782145171) (lf 12322848423588720590862) (lf 8121131061) (lf 126454441230366)) (node (lf 417827) (lf 16443482325) (lf 3326229) (lf 131955220676686))) (node (node (lf 756688309946753158) (lf 3825639475) (lf 6375989279) (lf 3408231)) (node (lf 1204243) (lf 5973286983) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 10330573028832560988168) (lf 53331750412305) (lf 66527500640313) (lf 1335397)) (node (lf 30239724199943) (lf 119311441748167) (lf 3490079) (lf 136354475212896))) (node (node (lf 24740957921293) (lf 66524279136309) (lf 7181492323) (lf 3285391)) (node (lf 29139004497941) (lf 58829040082955) (lf 68726792478797) (lf 15369175064)) (node (lf 15944730714125) (lf 132505178595473) (lf 1056831) (lf 11677769774)) (node (lf 3825606697) (lf 66526426882073) (lf 3506479) (lf 131957099724906))) (node (node (lf 81605370723237347941498886) (lf 614467) (lf 56631493189671) (lf 3408249)) (node (lf 47832447000599) (lf 6241787981) (lf 132507057856721) (lf 1875996)) (node (lf 87421577519247) (lf 118211795902611) (lf 3293443) (lf 136351656640566)) (node (lf 1053937981793255562) (lf 136904298930377) (lf 3227973) (lf 1053937981793255562))))) (node (node (node (node (lf 1138823) (lf 1433647) (lf 9150562459341049888920) (lf 3260743)) (node (lf 96217938927759) (lf 1745097) (lf 15638257863) (lf 3187075)) (node (lf 47832447049751) (lf 15906480331) (lf 132506990739664) (lf 1015836)) (node (lf 1302673) (lf 5973385299) (lf 3482023) (lf 15435874371))) (node (node (lf 10134610055) (lf 26941189333009) (lf 68725987057693) (lf 3473751)) (node (lf 26939175854093) (lf 118211393167559) (lf 132506789404873) (lf 83572547584016)) (node (lf 7896026205551489900690) (lf 113813078204559) (lf 112434676557187076642734132) (lf 11677319203)) (node (lf 1859747) (lf 48934106587207) (lf 3522841) (lf 15369683030))) (node (node (lf 2885902347) (lf 31339772796951) (lf 106390194929471084095537232) (lf 3309929)) (node (lf 5570256915) (lf 14564270279) (lf 130307900137643) (lf 10200776728)) (node (lf 1269787) (lf 62128917192777) (lf 16712114409) (lf 16107044899)) (node (lf 100617059377319) (lf 14430134423) (lf 3309861) (lf 15705350250))) (node (node (lf 43431850270731) (lf 66524279021593) (lf 860261) (lf 3482023)) (node (lf 14228299922) (lf 129206509478091) (lf 132507057873101) (lf 10201563160)) (node (lf 17044242358287) (lf 123709085524113) (lf 8658067553) (lf 136351119769646)) (node (lf 15637749927) (lf 66526963769369) (lf 3408183) (lf 16644014200)))) (node (node (node (lf 1335435) (lf 25841409253391) (lf 14832722075) (lf 3359055)) (node (lf 113810124955787) (lf 1876181) (lf 1044962122311188646) (lf 3416479)) (node (lf 100615582834835) (lf 15906480269) (lf 203417436569682) (lf 100066161770526)) (node (lf 15100747921) (lf 6241853525) (lf 3408135) (lf 1015875))) (node (node (lf 13355901063) (lf 1466419) (lf 15101305037) (lf 3408225)) (node (lf 44533509398541) (lf 118211393151111) (lf 132506789159081) (lf 10939924496)) (node (lf 1253401) (lf 114363102445710) (lf 2040023) (lf 1335363)) (node (lf 1384611) (lf 52232641470535) (lf 3440925) (lf 136353804124246))) (node (node (lf 10403045515) (lf 11437260579666835947558) (lf 12987084341976316444752) (lf 3441003)) (node (lf 10403111059) (lf 15638077641) (lf 1062978719843958954) (lf 95667712540696)) (node (lf 10671579283) (lf 132505178595533) (lf 68727329366109) (lf 1015843)) (node (lf 127005875314855) (lf 53332287348821) (lf 3244331) (lf 16644874360))) (node (node (lf 43432789811215) (lf 1466523) (lf 1908965) (lf 3424627)) (node (lf 30238247673875) (lf 13893197963) (lf 62129722695761) (lf 11677319196)) (node (lf 10551960965571011592206) (lf 8855446076609772716176) (lf 3162371) (lf 117659958689846)) (node (lf 58827026571307) (lf 123709622509769) (lf 3522871) (lf 58827026571307)))) (node (node (node (lf 1543626759) (lf 11142112669538808283150) (lf 14765670554) (lf 3490127)) (node (lf 113811198697607) (lf 56630151028807) (lf 62129454243881) (lf 3539325)) (node (lf 118209782161559) (lf 43435743043599) (lf 2007157) (lf 123155906297886)) (node (lf 1335331) (lf 14832804051) (lf 3490065) (lf 15369617486))) (node (node (lf 13745036271623) (lf 11289650596080848748562) (lf 6510338079) (lf 3539297)) (node (lf 10035389090457605750792) (lf 1035945575462789254) (lf 9150666052578913616040) (lf 113259361976336)) (node (lf 48932092846103) (lf 44535523155985) (lf 1761463) (lf 14362632278)) (node (lf 30239724216359) (lf 12617996333166656897046) (lf 3408159) (lf 126458870415456))) (node (node (lf 13624369291) (lf 12282388631) (lf 15101272273) (lf 3178861)) (node (lf 14161436819) (lf 1663051) (lf 68727060930667) (lf 117657945423896)) (node (lf 1302683) (lf 114912858284177) (lf 1711438235534458972) (lf 113261375242286)) (node (lf 1384489) (lf 66526963769431) (lf 3408175) (lf 131956831289446))) (node (node (lf 25840603750407) (lf 4228309023) (lf 57731273482311) (lf 3178869)) (node (lf 47830836387863) (lf 6241755211) (lf 13577380161132188991536) (lf 14362001436)) (node (lf 10671579287) (lf 5839151123) (lf 3227907) (lf 126456051843126)) (node (lf 11745452171) (lf 136904298930389) (lf 3350935) (lf 11745452171)))) (node (node (node (lf 4765048839) (lf 11745443982) (lf 68725987057749) (lf 3293523)) (node (lf 7600842263877932630150) (lf 56630151012359) (lf 66528037642281) (lf 3441023)) (node (lf 100615985488007) (lf 12322848423038629232654) (lf 8389566549) (lf 128653464518686)) (node (lf 811043) (lf 14832803989) (lf 3211543) (lf 136353267253326))) (node (node (lf 900812294115631238) (lf 7852171315) (lf 1843297) (lf 3424615)) (node (lf 1812127763) (lf 7047028807) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 10330573028832560971784) (lf 62127843434513) (lf 13872528070710125199448) (lf 1876131)) (node (lf 56628540203047) (lf 14564384979) (lf 3522847) (lf 15033401440))) (node (node (lf 42333143965709) (lf 31339772715033) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 46731190542357) (lf 58829174300683) (lf 68726792478765) (lf 126454038577176)) (node (lf 1279072873654468628) (lf 132506252353741) (lf 778303) (lf 15369355310)) (node (lf 7046832169) (lf 66526963769429) (lf 3522863) (lf 136355146301546))) (node (node (lf 96216999387275) (lf 680003) (lf 1612345848116297798) (lf 3424633)) (node (lf 30238650327059) (lf 7315628109) (lf 132506990739664) (lf 15435874332)) (node (lf 87421510402190) (lf 14295916691) (lf 3326211) (lf 12214829110)) (node (lf 3288703019) (lf 123709622395033) (lf 3293509) (lf 3288703019))))) (node (node (node (node (lf 1204359) (lf 26941189349415) (lf 9150593986187843141784) (lf 3342663)) (node (lf 113810124972175) (lf 1876169) (lf 128108608413863) (lf 3219847)) (node (lf 84023517438318590189256710) (lf 14832771277) (lf 7852548147) (lf 10603487262)) (node (lf 15100797073) (lf 6241820755) (lf 3514795) (lf 15704342595))) (node (node (lf 11208351879) (lf 62125695688721) (lf 68725718556701) (lf 3490135)) (node (lf 44531361898509) (lf 127007486189767) (lf 132506789404841) (lf 9663905808)) (node (lf 7896026202252887867526) (lf 114363102478534) (lf 16645005540) (lf 11678277678)) (node (lf 368681) (lf 48934106587159) (lf 3244315) (lf 126458199326806))) (node (node (lf 5033385995) (lf 34638441930791) (lf 12987084341976450695256) (lf 3342697)) (node (lf 5570453523) (lf 15638012103) (lf 129207851638955) (lf 86871619387416)) (node (lf 17044376608787) (lf 62127843385361) (lf 16712016089) (lf 16107462768)) (node (lf 96218610196615) (lf 14430036119) (lf 3326245) (lf 16107044965))) (node (node (lf 17043571204103) (lf 11511025036863824265240) (lf 893029) (lf 3506545)) (node (lf 14228324501) (lf 15772262603) (lf 130307833233612) (lf 10603446300)) (node (lf 34636696870935) (lf 132506252353681) (lf 8658034801) (lf 11677958190)) (node (lf 15637749897) (lf 66526426767385) (lf 3424567) (lf 15637749897)))) (node (node (node (lf 1335443) (lf 11142112670088899674150) (lf 14161633435) (lf 3408207)) (node (lf 113811198697611) (lf 125358554317000) (lf 1908841) (lf 3441021)) (node (lf 118207768879251) (lf 1695823) (lf 203417436569650) (lf 10603749406)) (node (lf 1843353) (lf 7852466261) (lf 3244303) (lf 117661569302606))) (node (node (lf 13356032135) (lf 3691421747) (lf 123160135106764) (lf 3440993)) (node (lf 44533509398537) (lf 127007486173319) (lf 9150666052579048063144) (lf 95667175669776)) (node (lf 48929945346069) (lf 113813011087502) (lf 2039991) (lf 13825064995)) (node (lf 1876137) (lf 52232641470487) (lf 3490077) (lf 14362312790))) (node (node (lf 11476787339) (lf 11437260579666835947542) (lf 123709890961617) (lf 3457387)) (node (lf 12013723795) (lf 15638143177) (lf 129758144315562) (lf 100065759117336)) (node (lf 10671579283) (lf 114912858316945) (lf 14020102025498824900700) (lf 1335420)) (node (lf 100617059360903) (lf 66526426882133) (lf 3309867) (lf 1015909))) (node (node (lf 43433863553039) (lf 1400987) (lf 1941733) (lf 3473779)) (node (lf 47830433718291) (lf 129206509461643) (lf 62129722695729) (lf 12214255644)) (node (lf 10551960982613777399830) (lf 1728595) (lf 3187075) (lf 123157516910646)) (node (lf 58827026554891) (lf 136904298930391) (lf 3178809) (lf 58827026554891)))) (node (node (node (lf 2617368583) (lf 96218744414351) (lf 14765605018) (lf 3539279)) (node (lf 113811198828687) (lf 56630687899719) (lf 66527500755017) (lf 3359103)) (node (lf 100615985488019) (lf 12322848423588720623686) (lf 8389599349) (lf 10604027934)) (node (lf 319523) (lf 16443416787) (lf 3522833) (lf 126457662455886))) (node (node (lf 22541666230281) (lf 12282388627) (lf 6376054863) (lf 3309923)) (node (lf 14026940559) (lf 1646665) (lf 1925227) (lf 117657408552976)) (node (lf 10330428896601853558792) (lf 53331750412361) (lf 136354878636214) (lf 15033172003)) (node (lf 30239321546759) (lf 12617996333166656798742) (lf 3440927) (lf 128657893703776))) (node (node (lf 13624500363) (lf 100617260679318) (lf 123709823844560) (lf 3244397)) (node (lf 7748434236364146507923) (lf 58829174317131) (lf 62129722712141) (lf 123155503644696)) (node (lf 1269907) (lf 132506252353743) (lf 1711436585663037532) (lf 117659421818926)) (node (lf 3825541159) (lf 53332287348761) (lf 3440943) (lf 136354877866086))) (node (node (lf 43432789794823) (lf 4228243487) (lf 57731273482279) (lf 3252619)) (node (lf 30238247673863) (lf 7315497035) (lf 13577380161132188794928) (lf 15033171996)) (node (lf 10671579279) (lf 12470386349580669698066) (lf 3260675) (lf 128655075131446)) (node (lf 15772016811) (lf 123709622493337) (lf 3547567) (lf 15772016811)))) (node (node (node (lf 79187223900077411688054791) (lf 11745411214) (lf 53332555767837) (lf 3359063)) (node (lf 7600842271574581174410) (lf 56630687883271) (lf 108807456308923179341512744) (lf 3473791)) (node (lf 118208171532423) (lf 114912858300615) (lf 8389566517) (lf 131951999451166)) (node (lf 1368227) (lf 9003002018649834406036) (lf 3277079) (lf 13825441870))) (node (node (lf 1812062219) (lf 7852204085) (lf 53332690051161) (lf 3457383)) (node (lf 3422740499) (lf 5973352521) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 10268893333) (lf 62128917192781) (lf 13872528070710125199416) (lf 15436374118)) (node (lf 56628003266567) (lf 14564384967) (lf 3178789) (lf 15435874405))) (node (node (lf 13691363466) (lf 66524279136297) (lf 126459139874978) (lf 3408241)) (node (lf 10182981059645284720658) (lf 12175202411205714526218) (lf 68727060930637) (lf 128653061865496)) (node (lf 1279072873654468620) (lf 123709085556881) (lf 210015311609918) (lf 126455514972206)) (node (lf 7046897705) (lf 53332287332377) (lf 3277107) (lf 15704490090))) (node (node (lf 87420906365063) (lf 811075) (lf 1612345848116297766) (lf 3449251)) (node (lf 47830836371475) (lf 7315496973) (lf 16175169768) (lf 15704342556)) (node (lf 10671562897) (lf 14430134419) (lf 3350935) (lf 13825065027)) (node (lf 7315234859) (lf 136904298930329) (lf 3342661) (lf 7315234859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9e35c82270eb1 0x1fa619c8433062d 0x8423f5c2cb051d 0x1a6431c47ed80d6) (w 0x1fc634c85b28fdf 0x1fce3da84910f75 0x1b823fac3e50db9 0x1fde3f087b907ca)) (q (w 0x1fd63eb87f50f69 0x19823fcc67f0cf9 0xa3a330c67d0cfe 0x19fc31743f387e6) (w 0x124429e47fb8cfa 0x162c34b855e8ffb 0x200634c86788fff 0x200e2c1867d0a81))) (q (q (w 0x18ac402c6990d2d 0x202622588078abe 0x1ff423e87ef0cf1 0xd2435d480b8922) (w 0x161431f480d8faa 0x19e2408c483101f 0x204e2af8805900a 0x104240ac8010bc5)) (q (w 0xc043f5481785d6 0x206e34c865c9033 0xd5414746978d2e 0x1fec2a0434f869e) (w 0x20762c485bc86ab 0x8822cac6330b29 0x1a842af481f83ee 0x157c2c486a29043)))) (q (q (q (w 0x19942dc45bd8b7a 0xa4419648238bb2 0x209e0fb870a904b 0xa3a414c3490895) (w 0x20ae16182b3069a 0x20b613a80f302e5 0x20be345868d0c59 0x1daa418c7350021)) (q (w 0x1a22419c751012e 0x18cc31848358b16 0x184e3328612906f 0x176c30ac6330c29) (w 0x20ee2c185e69073 0x4241ec74f0021 0x15fc2ff483f8e72 0xa3a420c5c70502))) (q (q (w 0x42421c42d06a2 0x1a742af484586fe 0xfae1f583f28d3b 0x1e421f9c5850bb1) (w 0x42423c83f011a 0x10c439a878f011a 0x10dc3d04847908e 0x211e42388498866)) (q (w 0x212e3c880970eb1 0x1d5a422c8450831 0x212c218878f012e 0x213e1a5828e909b) (w 0x214639184390f5d 0x214e38884390f1d 0x214c21d84370e25 0x1cf639e801090a7))))) (q (q (q (q (w 0x1a642f14855851e 0x150440a825090af 0x17aa42cc7bb0ede 0x216e2dd82510b0e) (w 0x19fc311485d82d6 0xedc42fc5b70c47 0x187e34c861e90c3 0x206c2d948638cf2)) (q (w 0x219641d85b69037 0x1a7a433c72b0021 0x17662af85d90cca 0x16242ee48698426) (w 0x1db41ea877a8b13 0x187c31545dd8ede 0x21b6346868a90d7 0x5f22ddc5870b75))) (q (q (w 0x18c4224486f812e 0x10ac14745878b0e 0x21ce04b821c90e3 0x6c243ac86102d9) (w 0xa0243bc7a50e6a 0x1d3c0d848798bf2 0x15fc2e3487b8fa2 0x19ac288457f8356)) (q (w 0x34420a45c78b02 0x10e4218871490fb 0x22060aa817c90ff 0x220e046808b0ea9) (w 0x5f2442c1f70435 0xeda443c1510116 0x20bc22648898c46 0x223617680109117)))) (q (q (q (w 0x18321aac3550899 0x2246315888f8d32 0x158439148938636 0x1e7c1ab87e2912b) (w 0x226630985b8912f 0x15843dd489b8636 0x8e4138489d8aca 0x1b942b186e0913f)) (q (w 0x1d5444d81729143 0x10e43ab48a38e16 0x10e43d248a58e16 0x21840b948a78e32) (w 0x22a6385875710c3 0x22ae3aa843b0e15 0x1202456c2ed0821 0x10ec3ce48af8922))) (q (q (w 0x10e43d648b18e42 0x1c9c00848b38e42 0x1cc63988010916b 0x21fc3d084350e25) (w 0x1ed421a871a916f 0x22ee22d871c9173 0x10d445ec45b0f6d 0x109422648bf9176)) (q (w 0x230638a86e70e46 0x230e38c84350f65 0x231639c84350e11 0x23c463c1f50439) (w 0x84c41181729193 0x20ac28148cb84ee 0x13fc16684b29057 0x71410f48cd8a02)))))) (q (q (q (q (q (w 0x1a8631986a0919f 0x140a468c5bd02e5 0x235616588d3859e 0x1d92331c5850cc5) (w 0x13a246bc75707aa 0xdb246cc46f0612 0x19221b6c2850512 0x237633c88db8d32)) (q (w 0x237e1ed81810dad 0x1502470c2af0659 0xdbc20c48df91be 0x19b2472c2d511c7) (w 0xc2427348e78cfe 0x1fcc3dc850309fe 0x162c33c853f091e 0x1ecc2ac850f0cd2))) (q (q (w 0x145c3db87b508b6 0x1ee2474c7bb0f7a 0x134c26a88eb89fe 0x12f446e853e91db) (w 0x1eec2ac84d50fe6 0x1a6634c866891df 0x105420c830305e5 0x154a479c09711e3)) (q (w 0x160434588f58a2e 0xc941f583c891ef 0xdfc087841905c6 0x135424884f291f3) (w 0x162c38f865d11f7 0x1434147866906a6 0xf24198836f06f2 0x15641568113065a)))) (q (q (q (w 0x1a2247ec3eb0a2e 0x240625d88ff91b6 0x7ac481c22d04e1 0x192433484c10a1e) (w 0xf942a086790b16 0xbb400888f90d8e 0x10cc388855905aa 0x23ec38f4905886a)) (q (w 0xc1c198828f06a6 0x1a6432e48fb8ab2 0xde447d850d120f 0x106420b832706de) (w 0x1a342f248fb8a2e 0x1a242a949098cd6 0x2436334890b8b16 0xc1c217490f8ab2))) (q (q (w 0xdbc1e484110732 0x94193890f0a1a 0x22dc0268099055a 0x23ec1e08418921f) (w 0x244641a866891f7 0x4404a8083121d 0x1c8c0ab88c5009a 0x44156832e921f)) (q (w 0x23ec0ab890f02b2 0x14c445c88c51186 0x243e39188b70a2e 0x1b1c19883e506a9) (w 0x156415688fd065a 0x10d428b84330e22 0x55c4824355884a 0xe641e448fd800e))))) (q (q (q (q (w 0xb8c192842f120b 0x53c1bf8419082a 0x160c34749138232 0x4248ac67d0aa6) (w 0xbb448bc11f0232 0xcb248cc41902fa 0x11bc273491b8662 0x140c27f834d123b)) (q (w 0x2486436867a923f 0x23404989131079 0x249648980109247 0x2462493c08d0126) (w 0x22da48cc17d078a 0x87c3ac492982aa 0x8e2495c1b3037a 0xeb4241492d819e))) (q (q (w 0x1614335863f0a26 0x24be2f285e90b02 0x9c2498c55d049a 0x554046893383f6) (w 0x10dc43f8791126b 0x13c0fd487f8e72 0x1a142b6493784e2 0x6ac00185bf1273)) (q (w 0x24f60f681ef1277 0x19e40f4848f0a7d 0x24f410a85d30b16 0x8401381b103aa) (w 0x1340ab883f0026 0x14b43dd8517126e 0x8cc117887f0f42 0x1ec439c87b30f7a)))) (q (q (q (w 0x1842ae85590f06 0x24fe116819b040a 0x128a4a0c5190a81 0x250e23281ab09b2) (w 0x1474286838b0279 0x69c0f0849509c6 0xa041ef89411286 0x7bc25e84c105b6)) (q (w 0x15c42cf8003020e 0x16fc2fc86410caa 0x18142b785730af2 0x6c15086010c06) (w 0x120c2328279057a 0x179c31e825108fe 0x168433c864b0cd6 0x175c2c585810b06))) (q (q (w 0x15742ac85d30baa 0x116c21a84310866 0x55c0418010820f 0x55446287110d52) (w 0x10d42198271009a 0x264009893c827b 0x1340aa82050e1e 0x7ac116819b04e2)) (q (w 0x1c5c49a8792834f 0x28c11281a70e76 0x85410981eb027a 0x1574119822f020e) (w 0x8b40cd820500c2 0x41e49f84350866 0x10d43cc89350e39 0x41c3db87430866))))))) (q (q (q (q (q (q (w 0x1502083c22d040a 0x24c43d0413d87ca 0x11cc474845b0a5a 0x140a0d3c1070f6e) (w 0x10643d581e18642 0x11fc1b78227091e 0x21c22d85130d6e 0x1f9216dc78f02aa)) (q (w 0x16fc0d5851b0a3e 0x7741bb86190ade 0x11fc13e84690712 0x2ec22d85130a1e) (w 0x55413881a30472 0x19ac12082db0a5a 0x161431f85e50b02 0x7f40f581990bd2))) (q (q (w 0x69c21884330426 0x179c2c185d7042a 0x1842ae8107049a 0x1ea4493879885b7) (w 0xb6c21884330e86 0x145c39042db834e 0x22ec296850f0717 0x10d416d88b70e46)) (q (w 0x17942c0866b034e 0x41e2ae8107049a 0x1b9c21288fd121d 0x25404785170022) (w 0x1c8c38e870b0e42 0x230c21984350e22 0x69e45b852d118a 0x3cc128890b0bc5)))) (q (q (q (w 0x23e420a86d70836 0x145c2ae855902ae 0x10ec3c8852d0f76 0x1a3433542db86fe) (w 0x23c16d883e8a3b 0x1c5421d8791012a 0x22fc0d387bd0eb2 0xb6e08388b71186)) (q (w 0x53c2b9c37f11e1 0x21240458091107e 0x15e64258759061e 0x1cc40a7837f11e5) (w 0x167e44187550122 0x25c04987271249 0x10cc42688830b3e 0x41c16d85798af2))) (q (q (w 0x143c484824e820f 0x14043dc42db8aba 0x9c40f588ef09ce 0xc8407982db045a) (w 0x23e420c86d705c6 0x145c3db88c308e6 0xdfc3de852d0f76 0x1e440478095107e)) (q (w 0x69c3ac87150876 0x6f42bc88b7117e 0x23c41f8157020e 0x1c5421d8791012a) (w 0x15e445f81a70eb2 0x93a083c107037a 0x19e42f285410756 0x19a4335858b0b02))))) (q (q (q (q (w 0x15020d3c55d0ab2 0xebc1d1824f102a 0x15742ac81a70a22 0xeae116887e834f) (w 0x1e4428b8097034e 0x212445b87a10f76 0x1ef43da85310a56 0x25c49a41a7820e)) (q (w 0x22dc39a878f0af3 0x22e22d0c4310866 0x14c43cb873f0af2 0x15e6219822d0b42) (w 0x1e5c39f89271171 0x1eaa300c4330a62 0x153c1a484d30a02 0x106420d8321089a))) (q (q (w 0x18bc288836f082a 0x16042c186690d16 0x19e433d867d0b16 0x21c35b85590a82) (w 0x2340498831029e 0x181621884330f1e 0xf94393c1810da9 0x22dc21886050e77)) (q (w 0x1e9c29587ad0f5e 0x69c2bc84310c02 0x14ac3d64579820e 0x18063d787a70a2e) (w 0x14c43eb85170fb1 0x10c42bc86010a5a 0x1c32083c107034e 0x14d4395876b124e)))) (q (q (q (w 0x10d42198107034f 0x19e439d85408af3 0x181645b84310ab2 0x19a4287822d0b41) (w 0x145c22d86050b16 0x14bc29987ad0f4e 0x15e43d487af0eda 0x120a2bcc1070862)) (q (w 0x8b41d682570366 0x18e4334850f0a1a 0x162c33c88de8c0b 0x24c41f81170c0a) (w 0x145c22d8791011a 0x1ed442488b70f42 0x14bc29985350f76 0x15e43de87b70ede))) (q (q (w 0x24d2083c559020e 0x1ce429b8579846e 0x24c41f884d040a 0x22dc4248791011a) (w 0x1b5a395c53908e6 0x20560c0873b84c2 0x1574287890904a5 0x8141d587a09097)) (q (w 0xeae45b8849109a 0xec42c0863b0905 0xeac287884b0cd6 0x14bc3b781bd08b6) (w 0x1e843db872b0f76 0x1cae45b8849109a 0x21fe335868d0c75 0xec4441c5130906)))))) (q (q (q (q (q (w 0x24bc12943af875e 0xeac3b781bd075e 0x116c28b87bb0a5e 0x21343d087b70aba) (w 0x1eea1d5c8b71092 0xec63b783af902a 0xec21d5c3ab0e55 0xeac3da85330a56)) (q (w 0x16ec0b543ab916e 0x4c49e82150bb6 0x8cc12281570022 0x1e0c39b80610aba) (w 0x1340a287390f62 0x24f42ea82148763 0x3f4080872b8b02 0xec4287884b0cd6))) (q (q (w 0x1e0c39b80610aba 0x55c41f43b18f62 0x1d640de83b0902b 0x116c0268815012a) (w 0x15421d8c43b0f22 0x18ec23f848f11da 0x19ac2c585810d12 0x24da46fc5590cd2)) (q (w 0x6f446f850f045a 0x1edc22d87390eb2 0x254047883e91bf 0x1e441d888f911be) (w 0x1b5c0c087150876 0x145c12f825b04c2 0x14c43b787bb0f6a 0x1edc1d585350a5a)))) (q (q (q (w 0xeae08387b30f7a 0x231436388f90021 0xec604b808f1186 0x422cfc59f0e21) (w 0x23141d888df82ae 0x167c04b8095011e 0xec621a8433040a 0x134363818b0131)) (q (w 0x18e423f459f82ee 0x1a240f4858b091e 0x10942ac85530362 0x230c38581bd0dce) (w 0x24010802702aa 0x14dc1d884350b3e 0x984120853908e6 0x1b4a1d8c3ab020e))) (q (q (w 0x1b2a2cfc1811226 0x18e639889270302 0x234477c1810da5 0x22322cfc59f0c72) (w 0x1c4436388fb11f2 0x167e2cf88c3118a 0xf240a1837901c9 0x1b1c47d82e307d6)) (q (w 0x10d421988c30e22 0x90429c84730a6e 0x24c477463988b6 0xa401080250c72) (w 0x10cc1d8859f000e 0x41c13083ab086a 0x14e4239853708b6 0x248c3cf43b18482))))) (q (q (q (q (w 0x11cc29b83b10e46 0x9041d584350866 0x249c3d743b18a72 0x1e5a2cfc79f0e9e) (w 0x1c9c298873f124e 0x22dc29888b88c73 0x41c13083b10c72 0xec61d584310866)) (q (w 0x18e63eb85310f59 0x18e4295852d0f4d 0x19ac07b872a8c73 0x1684116850f1096) (w 0x60436a825904ba 0x2340de88310176 0x1e3c42687330126 0x157445b87a30f02))) (q (q (w 0x116c219810700c2 0xeac21883b10c72 0x1e743a58926820f 0x41c29687210b43) (w 0xec41d584350866 0x1e64493871c820f 0x167a1d8c7430f52 0x16862d0859f8a2e)) (q (w 0x1eb21c5c38b0e45 0x167e1c5859f0b42 0xcc41a485030f55 0x123c2a483cb089a) (w 0x160c315863d08fe 0x15642e985d70b16 0x10c429685390c72 0x6c4255891e8b43)))) (q (q (q (w 0x157410982270f56 0x213439a87a500c2 0x10cc3c780870d6e 0xeac218852d116e) (w 0x105c16a84ba8cd7 0x160420d854d0c96 0x145433585d50b42 0x53c04386b70f5e)) (q (w 0x1e3c04680931062 0x22dc1d584310866 0x213422d81bd0a5a 0x14e42968639116e) (w 0x10d41d881070b3e 0x21e1d584330862 0x24c04685791061 0x1cd43c7876d012e))) (q (q (w 0x10d404381a7116e 0x21e1d584330862 0x41e2b7856d0005 0x14cc0d3c2c30569) (w 0xbb4093832f0656 0x421d5c0050016 0x1a3a1d8c11d022e 0x154c13083e51006)) (q (w 0x1ebc2ac86010c72 0x1cd449682708a9b 0xeac1d8820503f6 0x5f4424878f0302) (w 0x15b645b8735010e 0x87c01581e503a5 0x134c26a87ab09fe 0x192425e456f8e6a)))))))) (q (q (q (q (q (q (q (w 0x192425f459f8b16 0x1a2420c858b05aa 0x442d0c55501a2 0x87c10e802b03d6) (w 0x1cd42ac84730ade 0x1db42b687570a9a 0x1ea40be83ab0762 0x60436a88490f1e)) (q (w 0x22dc37a84250e6a 0x15363d087af010e 0x15322b6c86d0cbd 0x5f22a6c8b702aa) (w 0x15be02983ab8756 0x79441f88ed0b41 0x5540be81b10056 0x87c10e81eb0ade))) (q (q (w 0x1ecc39c88b70ab2 0x15be42487910f6e 0x5f22d0c02d0659 0xeaa2eac14f10fa) (w 0xac10f43ab82a6 0xeac41f817d0c03 0x106c0aa85d50302 0x1e440c087bd0ade)) (q (w 0x22dc424854d0862 0xec444f456f810e 0x15bc0fd892902fa 0x1ce40c083ab0baa) (w 0x22dc04388490f22 0x18122eac54d0862 0x145c22d8553106a 0x14cc1d887bb0f6a)))) (q (q (q (w 0x10c439c85590a5e 0x9c4496817c8763 0x175420d83b102aa 0x6041d5856f03f6) (w 0x1ce43de87b70f22 0x2124043854d0862 0x69c19543b1916e 0x116c26041a7865e)) (q (w 0x15be11087588a9b 0x9c22eac395085d 0x21c48c81a10346 0x1daa302c1550762) (w 0x1e72335c76f0866 0x1ef2393c7bb0866 0x1052395c79f0866 0x8843aa474f82aa))) (q (q (w 0x10640d981bd00ae 0x4641e282510e62 0x5f42f180e9023e 0x150433c81550b16) (w 0x1e5c369826107ca 0x14c42ae85590866 0x15c20c48038a2e 0x4641e2883f106b)) (q (w 0x554138817d023e 0x1b5c13088e9045a 0x1c9c39581811006 0x14d404386050cd6) (w 0x18161d885310a5a 0x154c393c8ff0981 0x200e2ac827103d6 0x200c116890d0a1d))))) (q (q (q (q (w 0x105420c841b05aa 0x13543dc48038ab2 0xa3c32683530976 0x19b416a82e30b06) (w 0xde4286832f065a 0x1eec28b836f0782 0x1cec2a0484b8a5a 0x1d6239dc3cb07d6)) (q (w 0xac0b5822100d6 0x6cc2b7484d81d2 0x9840b5885900d6 0xf2c1f586d701e6) (w 0x15742ac884d0792 0x14b43dd85350ede 0x15be21d8791055a 0x9843ac81bd04a1))) (q (q (w 0x44c01586d70442 0x179c39d83c901d2 0x16dc2c585830cf2 0xd6c35c856f0b66) (w 0x12ec0f584d50f72 0x1dbc2ae85590982 0x14b43dd85170a6a 0xab419782d5065a)) (q (w 0x9422b7c43b0f22 0x44c36b82611256 0x179439d83c901d2 0x192c2c585810cf2) (w 0xcbc171856f0c92 0x55c0ac883f055a 0x15742ac8803028a 0x1eec28b85350ede)))) (q (q (q (w 0x10ec3c8884b0a5a 0x21c3de87b70e2a 0x181445c88bf1186 0x11322b7c3b10a62) (w 0x1b9c2c184250c5e 0x1b1c13085410cfa 0xcb4171833107d6 0x15641e583bf065e)) (q (w 0x1c3421987111186 0x14b439085170a6a 0x884385444d886a 0x1b1a2d9c1b3037a) (w 0xb8c089835504c2 0x1b9c156832f0792 0x200c0ab81590022 0x14c445c88c51186))) (q (q (w 0x14d438684330e22 0x10d429687210a2e 0x135438f4355889a 0xa3c32683530976) (w 0x19b416a82e30b06 0xde4286832f065a 0x145c1aa836f0782 0x1c44391871d0e42)) (q (w 0x22fc2b78433086a 0x14c430288c31172 0x21e04383b10a5a 0x153c220843f1181) (w 0x145c2ac862b0d12 0x134c391852d0e42 0x10cc38882eb0992 0x230c462843508be)))))) (q (q (q (q (q (w 0xd5604388b70a62 0x13a41d8c353051d 0xf041bc830b064e 0x4221fc419082e) (w 0x852220c025019a 0x174c413844d837a 0x157403083550b16 0x7ac45c85350e1a)) (q (w 0x14c4462845f09a2 0x10cc388808705d6 0xd5645b88c3086a 0x14c19782ad11bd) (w 0x1324268843f06aa 0x1c4429882eb08be 0x21c45b88c3118a 0x21121aac4350866))) (q (q (w 0x13222b7c2eb0126 0x98409e460585d6 0xf1441a8010827b 0x19f606883808c93) (w 0x1324193848908bd 0xe54217830b060e 0xbac0aa8419082e 0x10cc04387a50f1e)) (q (w 0x272401c3550862 0x5f42b781f7030a 0x21c003800b0232 0x209e1aa81a11006) (w 0x19e409ec13d11dd 0x6f410a85d30b16 0x1e5c04885170eaa 0x15bc008872b0f3a)))) (q (q (q (w 0x15640be8061009e 0x7ac21980870aba 0x68440185310a5a 0x19222b7c82706aa) (w 0x200c413856f023e 0xd540aa83550342 0x13240aa843e8adf 0x1dcc3b5845f05d6)) (q (w 0x200c0d085350a62 0xd5421980870ade 0x6f4241456f8342 0x10c439a88028c93) (w 0x694235845e8e6b 0x160433d813c9007 0x4f621985590d16 0x4f42a784250de5))) (q (q (w 0x19ac26584d30ab2 0x14b43ce85170a6a 0x1344175872b0866 0xd5439a85311006) (w 0x153a09ec0870ade 0x1542684355884a 0x134c2a8456f80a6 0x1cae175832e8cd7)) (q (w 0x1cd629685170f75 0x1e442b782ad1029 0x4f440187150876 0x21c0aa88b70a62) (w 0xde44828410902b 0xc2446c8353051e 0x205419783270882 0x1e442b782eb0992))))) (q (q (q (q (w 0x1c54298843b1006 0x1ce40438155116e 0x1322220c13d0f66 0x14c440182eb087e) (w 0x15be185842e887f 0x106420b84c906f2 0x21c22085311006 0xacc142842e902b)) (q (w 0x19ec39d83c90052 0x102c2a7868b0b02 0x1cd429885590836 0x1ce448b87bb0f7a) (w 0x1c5429a876f0a5a 0x110421f87910876 0x2054173813d0f66 0x24242884581810e))) (q (q (w 0x1d640de8903049a 0xdbc1bf883f0122 0x134c2628581082a 0x1ed43de87350aba) (w 0x1dbc29683af0a62 0x1e4421d87150a6a 0x21c3d98441087e 0x23aa2c0c815027a)) (q (w 0x19e429f848f0fe6 0x1d6410a85d30b16 0x1842ae855903ee 0xebc3dd87bd0e6a) (w 0x1c5429a876f0a5a 0x110421f87910876 0x160426581eb0f66 0x14c409e8803010e)))) (q (q (q (w 0x140416683688ba7 0x7dc3ac473b89fe 0x160426585d3037a 0x200c3da85350ede) (w 0x160609e80870a62 0x174e027805109a1 0x21c29888030b02 0x132424483268b03)) (q (w 0x105c217830b060e 0x21c175841906fa 0x21243c88093108e 0x160445b8441027a) (w 0x200c2b784c8902b 0x106420b837d102a 0x1e4404982eb108e 0x21c2c08849116e))) (q (q (w 0x19f22b7c441027a 0x10ec3c84581878a 0x21c45b8715087e 0x19f6220813d0f66) (w 0x106420b83950b01 0x11042b7867d02fa 0x245c42487908b03 0x5f42c082f105d6)) (q (w 0x1ce4220856f0cfa 0x150a043c087027a 0x7dc265413d8ff6 0x15be017821e8883) (w 0x1db22c0c1f70439 0x117a33ec52f0a5a 0x14cc22f47398a56 0x209e0aa8416902b))))))) (q (q (q (q (q (q (w 0x106241ac1550831 0x211e0ab884586fe 0xf22226c55d0899 0x1052424c3eb021e) (w 0x1994327484b82ae 0x192e346864a8c9f 0xcb2426c3970701 0x116c31c485986a6)) (q (w 0x19b433f864c90fb 0x9c2336c50d0982 0x1a1430c488d82aa 0x227e28b879e8c33) (w 0x115a421c42b1085 0x25c45a48b786ae 0xbac20c48b98126 0x9c40d08932917f))) (q (q (w 0xb2416381e89183 0x230e26a85548593 0xfa41f682e3051d 0x236626a84f6918b) (w 0xa3a31ec67f0c79 0x10b4208467f885a 0x23a6152832691bf 0x1832475c14f02f9)) (q (w 0xc0c20a460d9002 0x11fc25c84f49003 0xfb414744b9841e 0xd5c28048ed87d2) (w 0x23ee1fd828e91df 0xf2247ec2c5051d 0xc0c205890591da 0x162c334850c9213)))) (q (q (q (w 0x10b4476466988b6 0x19fe215867e9217 0x243628b83db0a81 0x19742eb863f0971) (w 0x17a42c585830b0a 0x124412885e30bce 0x6f42ae855904c2 0xbac19344b9844e)) (q (w 0x156448085548b07 0x1a4432784be8b0b 0x178e1a8884e8b17 0xc9a2f3c097065d) (w 0x1b2c00845e986ae 0xc49c85f88c7f 0xe401a85f98502 0x4e409d80dd01b2))) (q (q (w 0x6b60d680108d97 0x6aa427c363051d 0xb2415a48419082 0x199e31986668593) (w 0x1062480c06b0d61 0x3d40b748019002 0x20142a0490f8872 0x244e28b88058abe)) (q (w 0x4ea403c807088d 0x117a01bc03704ca 0x154179445f8a62 0x5ca48bc4150822) (w 0x139a432c24f10ca 0x135425d44e78616 0xedc435844a9233 0xff41fb828e9247))))) (q (q (q (q (w 0x249e2478502924b 0x213a47dc3f511f5 0xc24266484f86ba 0x20661658819051e) (w 0xcaa494c22f1081 0x18c2495c055009a 0xd1427946318cce 0x217c0b946678926)) (q (w 0xce4279492d876a 0x24c619b844a925f 0xedc2af86a10c4d 0x24ce34d855e8d43) (w 0x1a6a49ac425100d 0x157c345c68b0d1a 0x17fc140469b8a9e 0x24e63448550926f))) (q (q (w 0x189a49fc2750ea1 0x1a2c2aa46278c66 0x9d4350468b8abe 0x198427946a1820a) (w 0x1d8c24886618ffa 0x17dc2f649418ebe 0x157c12786a30bdb 0xcac01483269287)) (q (w 0xad24a2c3570053 0x115a4a3c3270052 0x204c3fe494987de 0x252e082816e9027) (w 0x2536185830908ad 0x1c2a4a7c1550e15 0x254e13a89518312 0x11f234bc6970abd)))) (q (q (q (w 0x188c1da49558922 0x17ec14049578c5e 0x25660c786cc8bf7 0x253a4adc75104c2) (w 0xb9c46f494f84ea 0x17f62fe828091bf 0x128a4aec7fb0a79 0x76623e848303b2)) (q (w 0x1062449c8930895 0x414127495f82b2 0x1d7c409876292c3 0x25661ed895892c7) (w 0xa0249fc93f0e15 0x1fa2140c5ff09be 0x64435745ff8532 0x1b40b8496580da))) (q (q (w 0x1b444d817092cf 0x25a603686ae9137 0x25ae19883670636 0x1182294c4710a51) (w 0x68c11c4461834a 0x7ee0d081fa8473 0x149a0e9c19f03a5 0x11b4257452788e2)) (q (w 0x12c623684b0895f 0x13a225ac46d0969 0x11b425944e988de 0x22e604688b88967) (w 0x205239cc1a50e71 0x69422f4815834a 0x253e139894e88bf 0x127a3fec5670ff9)))))) (q (q (q (q (q (w 0x9ec170449f88ca 0xb7e13d82de85c3 0x12820f9c19903e5 0x119425144a188ca) (w 0x149623485248947 0x70a11ac19b0469 0x119c27141c3832e 0xdde13e837689c7)) (q (w 0xa8a0f8c19903e1 0x9e415042a384f2 0x11760ce845c8543 0x20a221ac4351059) (w 0x159c40548298ad6 0xeae04683aa9017 0x24f2416c2751295 0x9d4432493d8332))) (q (q (w 0x248e218892290cb 0x15e244dc43b1135 0x22ac4514579801e 0x22a645288a89147) (w 0xa2bdc57b0005 0x15c4001457d8afa 0x15d62ba80028ae3 0x7a001c5770005)) (q (w 0x16fc0d5401f8b1a 0x16362e081aa8aef 0x6aa2dfc5c30355 0x174410141ab8b8a) (w 0x1706351855e8407 0x16aa2afc69f0abd 0x1a3410145ab8d1a 0x164e33285928407)))) (q (q (q (w 0x16ba2d1c6330b45 0x17dc2cb45af8c66 0x16962fb85a48b2f 0x172a2d8c5f70b61) (w 0x1a1c2b845c38d0a 0x1636343858c8ae3 0x16fa2bac6770ae9 0x19dc2fd45bf8cee)) (q (w 0xe32d80028b8b 0x15ea2e5c6290c39 0x18a42fe457b8c52 0x166e2fa859a8ba3) (w 0x15f22f9c5f50be5 0x67c008457d8bea 0x6960d28010833f 0x420cac1950021))) (q (q (w 0x68c00841a18342 0x17d639680108347 0x422fbc7090021 0x1d1c00845fb8e7e) (w 0x187637580108bfb 0x42314c74b0021 0x1ab400846338e86 0x2600481b08023)) (q (w 0x6c2006c00d0361 0x9fc22e400f801e 0x11ac23041b188c6 0x118621c882c88bb) (w 0x15e2231c4390d41 0x254c3a84579812e 0x199614883268cb7 0x68a33bc91d0a01))))) (q (q (q (q (w 0x1782342c00d0012 0x34c46045cb8b96 0xa4419446878016 0x1a7e34b84f68d1b) (w 0x1a862a088630769 0x1c2a351c2e3128d 0x193c2af46ad82e2 0x1bae3b087631232)) (q (w 0x5cc08180ff0af9 0xd9c4b483188e13 0x13c0fd472d8662 0x1d0e2b685508e7f) (w 0x3400780091169 0x1d2e13088048e8f 0x1d843b184d50d15 0x1a7e26a869e8d17))) (q (q (w 0x20b60a2836f0829 0xc042084863876a 0x20842dd816e9297 0x25a62b684f292a7) (w 0x25b6034829d0635 0x254a4b7c86d0c75 0x3ec350497181e6 0x21c63ae88708d43)) (q (w 0x13224b9c4d30991 0x25c43a8497589d2 0x25de07d83b492e3 0x25e628b84d51281) (w 0xed24bdc027033d 0x25f607a88210c4e 0x1502350c2610d41 0x14542864915922a)))) (q (q (q (w 0xf6c07a892c92ff 0x260628e850c925b 0xed24c1c5330ebd 0x1b40b9498581ea) (w 0x25e64bc8762930f 0x25043b084d30c09 0x145c299881512f2 0xf6c198865b0eba)) (q (w 0x1d5c3b3818f0d9a 0x64422b836b0a6a 0xc5a302c8710cb6 0x260c14c87fd0c1a) (w 0x1d4420882d50eaa 0x1d5419e8415129e 0x1ff446e89188c1b 0x260c46ec51708b6))) (q (q (w 0x145c30688170ec2 0x104416a87630eca 0x1d9c20a894f0ea2 0xe4c3ab81910d5e) (w 0xa3c30283cb07d2 0x18163b288710eba 0x1c2c30880f51111 0x105416a8155062e)) (q (w 0x209c385460d8822 0x184c18b896b05aa 0x18341b783b30c4a 0x14d43ab83db0532) (w 0x1d540c783310d9a 0x14cc3af88b708ae 0x1b443a460d8cb6 0x18441248758532))))))))) (q (q (q (q (q (q (q (q (w 0x188c0b68889876e 0x12ec329864d103a 0x14043b084d308b6 0x3d443a8755102e) (w 0x11540c486af0e16 0x1b3416a81450322 0xfdc3ab8411082a 0x18341e583e90726)) (q (w 0x181432d85330ebe 0x1d94438875d051e 0x1b3429a89708c0b 0xdac0c3818d0e16) (w 0x1c2a0c6c87108ae 0x2414074817512a6 0x10540a2818d063e 0x1d7414783790822))) (q (q (w 0x25420c6c87108ae 0x63c366836b921e 0x10540a285c1103a 0x1b344be89508c1b) (w 0x2564306836f031e 0x1d94438818d0eae 0x14242a0418d8c0a 0x14cc3a8895b049e)) (q (w 0x16dc3af883b0ff2 0x1b44878875125a 0x1b3438583db01ea 0x1cb2306c18f0312) (w 0x1cb64b385b90c26 0x1d5420a81450c19 0x115c1b386af116e 0x1b4496460d90e2)))) (q (q (q (w 0x63c0c486cd0e16 0x22dc3aa860d06de 0x21c422b83670d5e 0xd9c39686ae8c1b) (w 0x105416a814512a2 0x18343ab83790822 0x63445b84570eaa 0x1d94438875d051e)) (q (w 0x14cc3a8418d8c0a 0x145c4b1874b0c1b 0x170440e836a8e5b 0x1b341b5c415028a) (w 0xfa41c983f70eae 0x1d741478605031a 0x624455418d90e2 0x6e426c893a87ef))) (q (q (w 0x5ac12884bb00c6 0x8bc40e85ed11b6 0xb6c34186790466 0x38c1cf85150a7e) (w 0x484248845b0026 0x3343af875112b6 0x2414298853501d2 0x63c0c4870b114a)) (q (w 0x1c943a9875b0eba 0xc7c0a282d50aba 0x1abc45b87630822 0x205c3b0845706b2) (w 0x2292071c41507ee 0x38c1bc83f78312 0x38c1f483f681c7 0x21c43ae828f031a))))) (q (q (q (q (w 0x137c42040e38eca 0x1374420418d89c2 0x54c0a788b489bf 0x181634b84f282a7) (w 0x196a34bc4d509e5 0x234232dc0e30a5e 0x181c151474b81ea 0x51420a42a38afa)) (q (w 0xb540a2841690eb 0x250616a8410920b 0xee418b894f86de 0x1a7441086230c2a) (w 0xa640c786cd01f6 0xfd422b83310eaa 0x14bc3a8852b0ebe 0x25d24acc52d0eae))) (q (q (w 0x514230495b85d6 0xb540c484170e16 0x256c3b0845b0dd6 0x22dc3b385c1103a) (w 0x1d7c3a8875712b2 0x14ac297852d0e72 0x38c1fa88710cb6 0xfda32dc75d051e)) (q (w 0x38e071865b0a5a 0x17e21fbc75d0e8d 0x15f4303465b80ee 0x19662bf86588e8f) (w 0x153a438c86d0a9d 0xb3427f495989aa 0x5418e496b8a02 0x1bb24b8c29b076e)))) (q (q (q (w 0x25e63b38975884a 0x25f617d82f5062d 0x15424c1c2450469 0xce440449898a2e) (w 0x1444122860c9317 0x14340638376848b 0xb9c264460d8a1e 0x10c170498d89ca)) (q (w 0x26224c7c31b062e 0xbd425d498989aa 0x14d43a8499185fa 0x91612283b49327) (w 0x111a4cac57f0c8d 0x24ca4cbc553105e 0x1d944bc899991ee 0x145c4ac49798ece))) (q (q (w 0x161e2c3882092b3 0x266e0ac82f1082d 0x111a4abc957088d 0x1cc2fc499d884a) (w 0x268611c8270933f 0x268e20b80d30701 0xa2421682e711be 0x269e0c78404934b)) (q (w 0x1b3435780f5130d 0x6240c781910e16 0x20744bc87590eae 0xdbc1b549878b82) (w 0x258c48986cd048a 0x188c22b83cb07fa 0x91628b869d11ce 0x63c36683db0e59)))))) (q (q (q (q (q (w 0x354343436b8ece 0x140a343c38107fb 0x3cc4c944a5894a 0x1b34357806d11a2) (w 0x6240c781910e16 0x1cb64bc8759130e 0x105a4b1c2d5082d 0x1094224497985e6)) (q (w 0x264e4ba8806930f 0x264c1eb81810d99 0x264e3ac87670e16 0x13244d4c30b09d1) (w 0x1d5c296872c9357 0x14ac39649939326 0x26be2968756935b 0x1124417c82f0aa9))) (q (q (w 0x26ce29787509363 0x26d61ba80ff0771 0x267a4dbc4e50991 0xc741b883370666) (w 0x25c44da83b3062e 0xfe414749718532 0x21d423043f98802 0x1d4408283b906de)) (q (w 0x188c39682990a5e 0x26bc41085bb0d3a 0x26b43af89930e5a 0xf34039865a8803) (w 0xa644da8971063a 0x1faa32dc333066e 0x23423f5c399060e 0x1d5c082865b0622)))) (q (q (q (w 0x1d6c297852d0ea2 0x188c39687250ea6 0x1d7c2af86130d3a 0x20dc20d8449135a) (w 0x139427e465b9042 0x100432d875890eb 0x268c20844019326 0x2d409981728cb7)) (q (w 0x264e21289b092e3 0x70e0e1857b0b91 0x10022e4c52b0ebd 0x15f4305495192a2) (w 0xc6c4c7807300ee 0x23424cfc299136a 0x1d443ab810512ca 0x10044a8852f0a5a))) (q (q (w 0x239c28644018e5a 0x123c240472d8d3a 0xa1414480e292a3 0x1b3407d875092cb) (w 0x26b619885029347 0x5ba43ac84f10e9 0xc1420849b181e6 0xc1c147430b8616)) (q (w 0x1a5e19c8696860f 0x196a332c2d50cc9 0x26d64ad89ab0512 0x26e640b83930cb5) (w 0x26ee1e588070eb1 0x26f619382c5128d 0x22e603088b90d59 0x1ab24dfc2e30cb5))))) (q (q (q (q (w 0xdbc20c814502a6 0xa414880610766 0x21c2356c3270656 0x8f4292487189a6) (w 0x205a292c50d0a26 0x25da4e0c39b072e 0xd24224497787ae 0x271619884489387)) (q (w 0x1c260b881490e11 0x10640b981530e15 0x26d20a9c36f074e 0x12a441549b585d6) (w 0x251c1938029050a 0x14a42a4482b8eba 0xa14217865a938f 0x272617589470506))) (q (q (w 0x13da4e5c3310b0d 0x272c4e449cd8c62 0x14b429584010eaa 0x25fc2a449c98eb2) (w 0x239c31186ad02a6 0xa42e0881d0d3a 0x10043aa832b00c2 0x1d544a38327058e)) (q (w 0x1d9a0a9c7570802 0x116c0a982d50dd6 0x143a0a9c7610ebe 0x6ac356c51f045e) (w 0xe0c3b384db0ba2 0x11f414781b9052e 0x13f424784a908fe 0x12ec26084d303fe)))) (q (q (q (w 0x54c41582d505c6 0x1c943a9875b0eba 0x116c3ab84010eaa 0x192c34e88e70c7a) (w 0x27143b0875f1266 0x1d444e487ff0c56 0x26ec295852f0a5a 0x13c19541538eb2)) (q (w 0x26da0ffc2ef09a2 0x211c45a42e585ca 0x7fe17581ff0052 0x7fa177c7fb088d) (w 0x1ffc31584490662 0x1d7422f84010eaa 0x6e423f41ff8eb2 0x136c49441b98932))) (q (q (w 0x145c2a7850f09ba 0xf7431e81b90ece 0x1a74473880707c6 0x1d7c22d87ff0d12) (w 0x1c9429a87510a62 0x7fc3b0875b0ea6 0x7fe0a987650eb2 0x5ca375c9210a79)) (q (w 0x235c40347fb820a 0x54e3ac815303fe 0x22e20ffc2d50655 0xec2415c14502ae) (w 0x12a428143b1869a 0x24a614783531173 0x2472474c35311d1 0x13fa4bfc501060a))))))) (q (q (q (q (q (q (w 0x177c11a49b7894e 0x27161ea844a9377 0xcb4148892708f9 0xe7e293839e9393) (w 0x1d643b3897502a5 0x149e4ae844a82a7 0x22a24aec63109f1 0x1d5c19380f50522)) (q (w 0x1d7447d83ef05c6 0x20aa4e5c70b0796 0xcac1dd84130b7a 0x23b421682e3064e) (w 0x1d540a989650bc6 0x1d92209c75d0802 0x10b447d836b86d6 0x104c3ab875d02a6))) (q (q (w 0x1840c489ca8b7b 0xffc17186cd0656 0x25942f1882b91f6 0x1d74200875502a6) (w 0x259414189a69397 0x91407149a782a6 0x16f44e58765134e 0x1d540a989650bc6)) (q (w 0x104c3ab875d0802 0x234c07142458ece 0x16f63ae89650bc6 0x16f4469c42d137d) (w 0x54c4b28413048a 0x1c2a122c4010eaa 0x184074817911a2 0xa9419683271212)))) (q (q (q (w 0x10043aa89650bc6 0x54c21680e30eba 0x200c4da868a8827 0x178c22b84130836) (w 0x10043aa875d12ca 0x16f63b3824502a6 0x1d5c2de852b06d5 0x178c12284570826)) (q (w 0x10043aa875d12ca 0x1d74494436b82a6 0xc9c16385028b7b 0x1d744b285e305d6) (w 0x14341d2853c8d17 0x18f447387f908fa 0x1d7c247845b0d3a 0x1a2c3b084a50a06))) (q (q (w 0x1d5c2de87650a2e 0x10b4071836b0826 0x25942f1824508ae 0x1d74200875502a6) (w 0x10b432d41538ece 0x226a122c8fb07de 0x1854328436b8532 0x10064c08620874b)) (q (w 0x1d9a209c6231309 0x18860a985bd8aca 0x3d445482990b91 0x1abc0c4870b00da) (w 0xffc0c887570d9a 0xf2c2b0876507de 0x1d5431087590ece 0x20ac3ac462182a6))))) (q (q (q (q (w 0x54c3b3875d0aca 0xd2c47d468b8c42 0x20ac2de87589057 0x18840a9875d0d16) (w 0x1d942b087668c43 0x18860a986210d17 0x1d942b188b90ec5 0xa3c0a987670ac2)) (q (w 0x1d6422b842b085a 0x18840a9875d0b7a 0x3d414c88a29153 0x1d5c2e4870b0eaa) (w 0x1c2c366806d0a5a 0xd9c3578189031e 0x15942b187590ec6 0xcc43aa81530ece))) (q (q (w 0x17260a9868b1152 0x1d9c2b189290ec5 0x1d7422b842b085a 0x1d9a451c5bd0eb2) (w 0x228c1ab87630ac6 0x172434585bd0eb2 0x111a0a9c1530c42 0x18b22dec425105e)) (q (w 0x26ca2e4c44711ee 0x20a2310c70b04ea 0x265a345c349139a 0x145c3768829884a) (w 0x632451c1530ab6 0x23d2454c5230a42 0x23de316886d0ab6 0x156c24e82650a85)))) (q (q (q (w 0x228e45187648a87 0xb542ff89b50ea9 0x1ce43af87570992 0x1d8c3ae852b0a5a) (w 0x156c223862b111e 0x13543b088a302a6 0x18b4436855509a6 0x1d8c0a9855b088e)) (q (w 0x54a451c7670eb2 0xf5c4d746218c42 0x188631081810d9a 0x21b42a988a90aa9) (w 0xfdc22481d50c5a 0x1b340c586af0692 0x18843b283e307ca 0x1c943a9875b1146))) (q (q (w 0x1d643b181530ab6 0x1d643b389750ece 0xac068819e8c43 0x15dc2e181f29147) (w 0x22a60fb82708b87 0x1dea4bac88f0635 0x12740c6498187ca 0x7e4138449d8936)) (q (w 0x265e28b877a930b 0x1dcc007800d10cd 0x26be28b850c934f 0x269a4d9c33b0d61) (w 0x20410f49a78012 0x272e28b853c937f 0x27360a7810b02f9 0x273e20b80d30821)))))) (q (q (q (q (q (w 0x23ea430c0f510c1 0x10524e8c3f510ea 0xcb24e9c3990726 0xb5418e49d5812e) (w 0x276647d853693af 0x276e20c81f705e5 0x219a4eec2711002 0xc624efc151029a)) (q (w 0xa1420349e19122 0x1dcc4d344038806 0xcb418188fc880f 0x19f43bd48fd8656) (w 0x278e1f283d7134f 0xf1e01683c7024d 0x86a4f2c1e503a5 0x2144d949e78392))) (q (q (w 0x11fa419c7511066 0x222c46149b38c7a 0x241c279488b8692 0x21fe43f850c920f) (w 0x12f24f4c3990829 0x193c27a847f040e 0x27ae2ac8663101e 0x1ef24f6c5890421)) (q (w 0xc041b449ef9232 0x27a64f4828e93e3 0x68a475c11911d5 0xe5418349f3819e) (w 0xb0c183c419082e 0x27d63fc853e8587 0x26824fbc2290355 0x20044f449f983ea)))) (q (q (q (w 0x6840cf822093d3 0xcbc161832a93f7 0x27f617584d08587 0x13324ffc45b0a19) (w 0x162410744cd9006 0x23d4490853e9403 0x3440be4a038a2e 0x6040934a05829e)) (q (w 0xe02503c0050016 0x282e20b8a09872a 0x2c093495f92be 0x28145044a0d800a) (w 0x1062504c419082e 0x24842a84a0b9416 0x28460678238941f 0x2162509c1bd0f69))) (q (q (w 0xb1c19642a98552 0x249a42cc3530a06 0x16c49d49278662 0x116c2874a1580b2) (w 0x132c18284d0942f 0x1bc03c86a89433 0x1c4403586b49437 0x22ac0a94a1d9436)) (q (w 0x288607988d0943f 0x13e2511c2990635 0x9cc3864a25867a 0x1e44684a2784ee) (w 0x284e509876e9453 0xed24f0c9e10895 0x4144324a2b820a 0x28b62b184f290cb))))) (q (q (q (q (w 0x24ba517c3390631 0x13a4265492f8ad6 0x15ec2e74a319432 0x67c10d41f183e2) (w 0x28ce00680090342 0x87410d804d12f5 0x24fe513893e92f7 0x28ca513c1f50341)) (q (w 0x342fb4a33801e 0x1c6400787190012 0x28de0ab8270946b 0x28e62ad8a0f0a7d) (w 0x12444fa4a3b8716 0xc2448e49f58d1e 0x150251ec4ff0a06 0x2440be42ef85de))) (q (q (w 0xcec1a4879a947f 0x156c113868a9483 0xf94362468b8aba 0x213c2814a438e06) (w 0x156c19d8892948b 0x17444fb48938aba 0x156c2a1849b11b2 0x291e06a88f093ef)) (q (w 0x23aa51fc11f147d 0x28fc0d0837f11e6 0x23ae0fb81f502aa 0x5f2479c155147d) (w 0x219a51fc9f3013a 0x1dba45ac8b504e6 0x1b0a524c75904e6 0x156c1774a4b8a2e)))) (q (q (q (w 0x14d445a42ef8aba 0x1de41398762916b 0x1db41398756949b 0x294614c876a949f) (w 0x255a529c45b0ee9 0x1ac252ac55d0ab6 0x167a52bc6af04e6 0x23c22cfc6891176)) (q (w 0x9d42fb4a5981a2 0x9d42034a5b90ce 0x7dc2684a5d946a 0x298622e848c94bf) (w 0x298e38a82750edd 0x29963bc82750e3d 0x1c841f2838b05dd 0x299e20d884a85df))) (q (q (w 0x29a610d81f71479 0x27de27982d713ed 0x26fa535c1d1043d 0x68451a89bf838e) (w 0x1f40cf4a6d83ea 0x29b410e821b0102 0x1fe44fb831894db 0x1a44347888f0cc6)) (q (w 0x13542ae855b0d12 0xd9414749f7867a 0x94300435f86be 0x18062b1855086cb) (w 0x1122537c28906d1 0x124427a4a718672 0x8ec05f898294e7 0xa1442784a49307)))))))) (q (q (q (q (q (q (q (w 0x29d64278456894b 0x11f253bc2971081 0x1354302487f90fe 0x20e410946058ac6) (w 0x1a861ed86a09073 0xcaa53cc52f0e41 0x2241954a7b85d6 0x1ef42b487e494fb)) (q (w 0x20442af489d913a 0x235c3ac481188b6 0x1d941ed875691af 0x1d44366852f0a6a) (w 0x1b3c29a86d494ff 0x2a0e0c487a09503 0x1b3a542c1890edd 0x1b5a543c77b07b6))) (q (q (w 0x1eea544c3d507b6 0x2a2e54486e307ae 0x2a363d083e50da9 0x1eb2547c3e50d8d) (w 0x1e3a548ca8b151a 0x11fa549c6d307ae 0xf5c36f496f92de 0x13c10d4a958f6e)) (q (w 0x2a661988456952f 0x14d439083d50e25 0xd244c34a9b8a5e 0x261e0c586a90dce) (w 0x87a08ac1150e25 0xd9c50e4a97952e 0x79410f4a9d86ae 0x2a8608c89fa953f)))) (q (q (q (w 0x28f2551c11902f9 0x85c1384aa58956 0x231e04588c6954f 0x1052554c2991245) (w 0x1e43b54aab8836 0x1ce62358738955b 0x117a40ac46b1029 0x624043445f88d6)) (q (w 0x2ac61cd8528955f 0x2a32273c46f09cd 0x158c46c4a899512 0x1a16007868491b3) (w 0x230a47ac56111e9 0x10e451548c38ac6 0x259e21d89669457 0x1fea310c0870c41))) (q (q (w 0x15ac53847fb8872 0x1a5e2b5869694e3 0x7c247ec39911f9 0x156c48a41f18332) (w 0x204e2b38812922b 0x1a8a489c5611225 0x10e449646a38506 0x636233818c925b)) (q (w 0x20a224ec4650939 0x15ac4454a8d8aca 0x218621c88609117 0x912293c5690a4d) (w 0x15ac4c3424587ea 0x261e21d899e87eb 0x27e04f80050141 0x28609280070251))))) (q (q (q (q (w 0x25da092c56b0ccd 0x9d43fd41298862 0x1fee2198a2e8ccf 0x25624bbc43314e1) (w 0x1fac47e49598ace 0x267e00589f891fb 0xc6a1fac18107e9 0x10c414c833b00de)) (q (w 0x122e245880293f3 0x1574034829b0635 0x28be47a877a80d3 0x11fa4d3c491134d) (w 0xbac1614a7188b6 0x2ad60c286b09567 0x121e017848713c9 0x16f62ae855b0b79))) (q (q (w 0x2ade3cf833b0d85 0x2ae6353833b0de5 0x247255dca0f0a79 0xa642404abd8506) (w 0x2b060d9821e957f 0x145c5464ac380c2 0x11b423784fe958b 0x1e7c14c87d8958f)) (q (w 0x2b2e05b85009593 0x20a2259cabd0965 0x230a414c55d0ab6 0x2b363168abd90da) (w 0x1062029c05312f5 0x156c5544acf85aa 0x1c540c886a89553 0x2b4e19c833d15a3)))) (q (q (q (w 0x2b563ec84910fc9 0x1c4a0a7c14f10dd 0xcf43c84ad78a6a 0x23c2fb4ad98d72) (w 0x2542d04adb812a 0x2b76299871a8b43 0x24006800f0c51 0x145c3d74adf8f9a)) (q (w 0x2b8e19d8aa895c3 0x86c572c26b04ad 0x2b9e5638a33038a 0x25344a383bf064d) (w 0xd5c280867712fe 0x2ba600381910136 0x1404269859f0aa9 0x7dc38e81eb0ab6))) (q (q (w 0x29a4253871b0436 0x1c8c2128ac71466 0xe4c0a1459f8dce 0x167c1d880e101ae) (w 0x9ac13780890326 0x129c5748a6303ce 0x2b1c5198a69095a 0x87c54b821b03ee)) (q (w 0x134c2de459f95ce 0x2dc363850107ca 0x298c2cf809b0316 0x1c8c573800715d2) (w 0x7dc54b821f0dce 0x1c8425384ad0436 0x2b1c5198a690956 0x148429184de8b3f)))))) (q (q (q (q (q (w 0x154c2aa829505ae 0x223c436831b0632 0xcec224862b0c5a 0xa562ae855b084a) (w 0x14041ae845312f1 0x1b1c1308a3b09a6 0x1c4414a8a63031e 0x167c5368adb0d52)) (q (w 0x129c38e87210e36 0x7dc030848f0956 0x87c54b8a6904de 0x1c5c383870f0436) (w 0x1b9c3918ae70e1a 0x137e5638a3303aa 0xd5c04d848b0ba5 0x122e0fb821d016e))) (q (q (w 0xcc4245899314c5 0x13fc2818a3d09a6 0x1b9c26f81e5038e 0x15742ad8a330e46) (w 0xbba245cae7158e 0x2ba41308a63084a 0x2a7c25384ad0e42 0x9c40fb8a3d154a)) (q (w 0x1c8c00580cd019e 0x1b1c38686e7146a 0x134c41742ef8916 0xcec26fc4ff0892) (w 0x1c440f284250a43 0x232454b86a914c6 0x48452d8a6d031e 0x28d4391855d0ab6)))) (q (q (q (w 0x148e24583650dce 0xf542cfc38b1051 0x298c3898aa50e42 0x9c40c7810f03ee) (w 0x148c06680cf05de 0x1b9c51a87230916 0x2a442cf871485df 0x12b408d810d15d2)) (q (w 0x7dc2fb84ab094e 0x71410d8a9714d2 0x1b9c1b282ef119e 0x46e2458723146a) (w 0x2ba40c9808911e1 0x7dc53484a7095a 0x3c13888cf038a 0x334086800b158e))) (q (q (w 0x2ba2177c0d1019e 0x12b454f84a703ee 0x122e005840704e2 0x148e08d82750a06) (w 0x33429184531095 0x148e17780d1019e 0x2dc1ad89db0439 0x334005819306c2)) (q (w 0x145c293436181a2 0x2a94247877b0bba 0x1df413881f7147a 0xcc41b0810f080e) (w 0x1dbc06780cd0aba 0x46c13a82ef0a46 0x12ac2ee85bc86c3 0x1dbc08784070efa))))) (q (q (q (q (w 0x12ac4c085bc821f 0x1b3c2cfc4070efa 0x140c28084d3021e 0x1bbc291876f06c2) (w 0x43e177811b04ea 0x28cc0e28a970359 0xbbe0878365158e 0x219c0fa897b1341)) (q (w 0x9d41b2810f05de 0x794290410f8236 0x156c4648a970ed6 0x12ac51742ef8aba) (w 0x156c2aa84d309fe 0x101c3be86ef084a 0x46c13a818f0ede 0x384185828e86c3))) (q (q (w 0x79c25681430196 0xf2c19885030a02 0x1a4c41b84470892 0x15742ad8a5b06c2) (w 0x1094177810f158e 0x1dbc203877d0dde 0x9d40c586b1031e 0xa543ba40cb8236)) (q (w 0x129c3bb876b0ef6 0x7dc03080950956 0x71c10d821f14d2 0x101c3be81d50196) (w 0x63c358876f0dde 0x1dc439487690316 0x105a065c11b04ea 0x13ec27380e192fe)))) (q (q (q (w 0xd741798306852b 0x12b456382950a02 0x32c13781e90326 0x84040821b03ee) (w 0x140e3821f012a 0xa5608d8275080e 0xbbe1ad83570325 0x298a02fc30d00bd)) (q (w 0x167c137826b0916 0xbbc281850109a6 0x9d406586cf0dde 0xa540fa8a5b0236) (w 0x26c54f84068617 0x46c13a82950322 0x134c5658a9e861b 0x1dbc0c9859f080e))) (q (q (w 0x1bbc06586cf061a 0x7d451e811b04ea 0x79451e430b8616 0x46c13a8407061b) (w 0x101a185c30b0436 0x2dc1b0c50303ca 0x87410d811b04ea 0x267a245c30b03ee)) (q (w 0xc2c0fb821d009a 0x26c17783608a43 0x86c10e848b0a42 0x32c14a830b03ee) (w 0x28ca065c11b04ea 0x32c563821b038a 0x28cc0e282568237 0x43c563811b04d6))))))) (q (q (q (q (q (w 0x14bc49f40cb8196 0xf942de410f8196 0xf5408a86c68237 0x1c541c5882907ca) (w 0x45639187210dce 0xa561fb82771469 0x1b1c185c3db0a79 0x28f4389818f091e)) (q (w 0x8b412b8535022a 0x1a3c34c87f90a1e 0x1c8449f855b0d12 0xd7448b43618716) (w 0x14341b7850106ae 0x1c4c247830a86bb 0x19e42ad8535147a 0x63c363835d0d32))) (q (q (w 0x134c20d84250e2a 0x22ec1b085510aa6 0x1c8c373871b0716 0x43c49f855b0e42) (w 0x63c46b430b8196 0x10b41ae436194fe 0x38c34c8405129a 0x1d6433c818f12ca)) (q (w 0x12b41b088290a7a 0x116c29a8a3d091e 0x1d9c376875f0a2e 0xc2c13b87650ec2) (w 0x43c49f82410ab6 0x32c49f85330196 0x2a24414430b861a 0x287454e818b0e2a)))) (q (q (q (w 0x157438882990636 0x1c4c08787210662 0x9bc183430d84ee 0xc34175835309a2) (w 0x9dc373893f0a6a 0xc3623988030196 0xd4e38d82770ebd 0xc5c0b482f902bd)) (q (w 0x261c14c897d0636 0x20a43ac41698aba 0x5a43aa835706c2 0x1c943a986ed0eae) (w 0x223c30f830d0e16 0x154434a86890b62 0x12dc08782410ab6 0xcc4065893f0a6a))) (q (q (w 0x1c8c13b876682d3 0x4540c786c685f3 0x9ac29e825707b6 0x132c3fc848f03ca) (w 0xc34269861109fe 0x6bc17c855b02d2 0xc2c29a87130e42 0x43c13b838b127e)) (q (w 0x45623988030196 0x1b1c0b4c18f0e29 0x2aea186c3db07aa 0x140c280848f09a6) (w 0xc342998353022a 0x9dc39087130716 0x14d417c810f0ab6 0x291208ac0cb127e))))) (q (q (q (q (w 0x26944b280e3095a 0x235c4144353835e 0x1bb428b83530eb2 0xc2c29a81150eca) (w 0xbe4087893f0ab6 0x32e06582950196 0x135422d896f0aa1 0x145c3e8410f8ab6)) (q (w 0x145c41e41158f9a 0x24006800f0c52 0x3c0d24295822a 0xbe62358009001a) (w 0x1f8a185c3970a51 0x16c434a43538a2e 0xd7602d88c302be 0xd8637382750ddd))) (q (q (w 0x122e04a856f065d 0x14864cb82750715 0x148e3b582750e21 0x1ac22b7ca870ed9) (w 0x2994569833d04ea 0x3d40b6459f8196 0x1ac4367876d00da 0x26f2417c55d04ea)) (q (w 0x9d43ba48d788aa 0x124429f494d8e36 0x1c7413a877692cb 0x29744f3880292df) (w 0x24fc0fb84cb1303 0x299426984d512de 0x64453149878196 0xc643fd859f8b3e)))) (q (q (w 0x264e0658a650aba 0x32c53283390b3d 0x24fc4c08a308b3f 0x116c4b749818196) (w 0x236c5678918934b 0x35453388c30d12 0x29944d2815704e2 0x296c4c0896f0196)) (w 0x2534464821d012a 0x269649f8a5d13ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,15302197383),(6,15302197387),(7,15302197395),(8,657604719695413264),(15,125730867955240634914242567),(20,114363102478471),(27,84629271881429188815798289),(41,96217670500491),(47,15905955978),(52,100948516031621766676881415),(67,1835103),(79,927837191354318991),(80,963870386419859607),(101,16174530623),(112,1085496167822393498),(113,8301953677456122576942),(131,14351864145614343323654),(135,309520072839559995970852216870),(138,16644874357),(141,37783396461465089719115801),(146,13577312604388663763017),(148,12618009843415447429145),(158,13023977843318680387640),(167,932341340804661395),(169,95663820357678),(180,86871687036958),(198,2535581007851665260734022372622370),(202,80273610948643),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,8486466158039661658246),(213,14905419600110310195234),(214,92918531571846),(216,194620672491619),(220,13208413748962376736809),(225,1338772745269375909803418336706566),(233,1035927981128999046),(236,7302553858654636807934968194465862),(240,1085495067438309519),(248,19948973322278186973741062),(249,1342130966025822218),(253,128654538793098),(255,114363101986891),(257,15385070972624821370892),(282,1378131176279400466),(284,12215279762),(290,1121521666642092234),(320,1010196855158188369478356107330),(330,16644374645),(336,12027664488512367419398),(337,2068998919981883390543564107759622),(340,1085481323139809415),(353,1026934528051200142),(356,8486466153639400751238),(365,35062464758535447755767830),(367,1486230763086635018),(368,1486246156249423882),(370,1085496717980852429),(375,1085482423054221464),(380,1859752),(387,1026935627563204762),(389,2007251),(390,711635267551420446),(423,1026937277300465809),(425,131949516464240),(426,114852675792886373586575389),(430,309519165923766769679486631953),(431,1026944424327389329),(432,100066161844252),(434,11745288327),(437,255041945181199825064801026065),(438,1080987070167130256),(443,1522263958689046546),(453,136350046003230),(463,9150575971239510818964),(466,2974031),(469,963884130382315659),(471,9150593954294085918775),(472,1085492868750647503),(483,896316391606640786),(501,1026940026482163865),(505,3481903),(506,106391117392786004835549214),(507,11678318638),(508,1121521666105114777),(510,128657021845651),(512,188574029594706),(513,1117015867454570648),(515,12215189558),(521,127242910898690179501121561),(538,10551974489564368805902),(543,1058471271187734682),(544,129758144512175),(550,91277699838055891182370830),(558,1917155),(559,1859799),(560,1288077325875011610),(561,4722762847470307696671),(579,128106460790951),(581,113813010899079),(590,2535600816102142132265419658395682),(591,13282160193960348811304),(592,13282196222757367775272),(593,13282196226605859799080),(594,1085494519091962057),(599,1117024664621465768),(600,1080992019110232232),(601,9150652542330123108520),(602,1117024664621220008),(604,20106865613482366968483541180318138385),(614,1062978720112394410),(623,596757221356020427149200293968),(625,13429788193594314162220),(627,15906717917),(628,16108069068),(654,3416435),(656,9150404802561927192639),(657,927841589400289343),(658,112443752373287389384835154),(659,36574286156395327020269648),(660,2007252),(673,113643491664796120766554137),(678,1630361895893024810),(687,233105055793214),(694,3121521),(695,9150548930945954291766),(696,14499438098204019736582),(697,8634044613675988443274),(698,14647012050793696149510),(699,14315123789751604543522),(700,8634008572234921304207),(701,14942159955973048975366),(702,15089733908562725388294),(703,15089887040847405711394),(704,15772016782),(705,129206576603334),(706,37782916841616125547216970),(707,4722803383716721328190),(708,3547439),(709,1715930838837313578),(710,14499591230488700059682),(713,3481873),(714,3514641),(715,3547409),(717,3350805),(719,819741999036489791),(720,936862533691826311),(721,3514649),(722,3547417),(725,3416349),(727,3514653),(728,3547421),(729,51385177144316807770071070),(733,3514655),(734,4612172460519363960861),(735,14647165183078376472610),(736,237503102304318),(737,262473513392650549699564290058),(738,14647165200672710262850),(739,229255959691314),(740,38690238458675448513265752),(741,2777395),(744,14942313105852063088706),(745,129207784038539),(746,123160135098572),(748,166584602312766),(750,9150593984536427307062),(753,1026944424327389391),(755,932356186829086879),(756,1085491219147604166),(758,3547447),(761,3350841),(762,80273610948675),(763,711649014735487006),(764,2028448957264014187361744988487686),(765,1035908187906162790),(766,1080944184179867760),(767,100949475365906288218857546),(768,1711436585663078508),(770,37783101309060161110409278),(774,13652112894997371207764),(777,3481935),(778,3514703),(780,3187027),(782,80273610948636),(783,3383639),(784,131956429144110),(785,3449175),(787,3514711),(788,1116972981198831736),(792,3023201),(793,1053922586415644778),(796,8053899350),(798,3449191),(799,684627416971264024),(804,13208332681418425950255),(805,3416427),(807,3481963),(812,13466573562360965169186),(813,120960642089162),(816,2596448045819939095722619451408464),(817,3481969),(818,114363101438023),(819,1288077325875011598),(820,1860050424959918162),(821,1711498159119638644),(822,4280126564142317912106),(827,132506856325324),(830,16710811702),(831,125359426871496),(834,15302287528),(835,1053959974777675950),(837,34156139337730742043402257),(838,936862535503691847),(843,111225787599529900205940815),(844,3383667),(845,38690238436163497690366014),(846,230906032537662),(847,316950433158366405036788400176),(848,316949224343168704206558650393),(849,1035945575999725773),(854,1666400588180938805),(869,3122240455364105195389349438561857214248787978),(885,14056995511447220715608),(900,67962582286409492337425954336621699086),(915,1715930288477519914),(917,129206509420686),(918,4722888954308798857278),(920,927821796849270862),(922,1008924522420543584),(924,2040035),(925,8892393616199191724176),(926,125903880405126),(927,128654538793103),(929,1661898639633449068),(931,12064467880474358923270),(933,38689094607401245508575246),(935,14765670559),(1011,8264925050529462878257),(1012,12322934001327489499206),(1013,125359158403281),(1014,91276186993368266130579473),(1015,3383655),(1016,3383583),(1017,9150621011627119288416),(1018,9150621011629736509529),(1019,9150666047626010296409),(1020,3449209),(1021,12322934001327489499150),(1022,13872496542763753201752),(1023,227057741840446),(1024,14094540954),(1025,1884387),(1026,38690090862203211029659704),(1027,4722803383716721393726),(1028,4722803383716452892734),(1029,36574286196931022469922886),(1030,8855473062466563088465),(1031,3481959),(1032,38689574294822350798438438),(1033,36574286196931022201487422),(1034,1859767),(1035,129207381934287),(1036,71032804635589902595661994),(1037,3023135),(1038,3547423),(1039,129204361674894),(1040,235304079048766),(1041,2482463),(1042,114363101986887),(1043,14765605023),(1044,4612208489316382924829),(1045,9187505493132019638479),(1046,14764630043),(1047,5801299039992925135232387124551706),(1048,963850593868234838),(1049,55011991501149145550733358),(1050,14094516383),(1051,3514721),(1052,12359597778953730048014),(1053,3449143),(1054,80273610948732),(1055,1008886590141939808),(1056,2028448957264014187371642338213922),(1057,1026944424931369167),(1058,118211057238163),(1059,14430060691),(1060,68916704763853643288092819),(1061,14765670547),(1062,134704537428114),(1063,1085492869623087313),(1064,117658348388447),(1065,117661569892447),(1066,7822338331537795268742),(1067,3383607),(1068,132505044328590),(1069,10588710352276196474902),(1070,153521491862174760834003288078),(1071,2810143),(1072,26599578080276728162492430),(1073,103371274567829975963230230),(1074,28412966746644430125785102),(1075,819735405792378934),(1076,38689094494803559316766734),(1077,2892119),(1078,3416445),(1079,932341340804694166),(1080,15385651980962586591324),(1081,113811198918815),(1082,72846451646456524242059469),(1083,14362673238),(1084,14315123807345938333762),(1085,1376380),(1086,65977879126102),(1087,4280113056093288677446),(1088,10671538318),(1089,3800470677032324710438),(1090,15772016806),(1091,96217938968715),(1092,846813858651195502013163159567),(1093,37783101309056312685559825),(1094,11946770591),(1095,3383631),(1096,2892111),(1097,29319698108434588064948238),(1098,86870076629022),(1099,1013424823445880910),(1100,2744607),(1101,24181431293142290460262417),(1102,16644833409),(1103,113257818792014),(1104,131951596937240),(1105,116009685147786),(1106,963865988372881454),(1107,125908443971679),(1108,129204563075226),(1109,927837191353917486),(1110,120960373612683),(1111,13208413754460270542886),(1112,1117005967889727583),(1113,1117010365936238687),(1114,7932883658303880609855),(1115,1085491220020134095),(1116,136905372598473),(1117,1053929181136314398),(1118,1053965465020031072),(1119,129206710821018),(1120,1053940181017772170),(1121,1711436585461702748),(1122,8412728726839155613899),(1123,11745353867),(1124,13892968587),(1125,28411527860064937010446350),(1126,9150670557827942875304),(1127,100617059377294),(1128,4722789855321559056398),(1129,1013427578131308749),(1130,16175014089),(1131,8486515703133926711498),(1132,13577366650333239574576),(1133,3383659),(1134,37783396483988588098945098),(1135,129207717478605),(1136,1040445877024571527),(1137,13557252179),(1138,10335445067),(1139,3449203),(1140,1085485721589465289),(1141,118209245438111),(1142,1026944424662982860),(1143,132506990682319),(1144,1053957775351300234),(1145,118209245339783),(1146,208915598876764),(1147,1589839396059447359),(1148,68916704750315353595338895),(1149,1121521666642092236),(1150,1026942225639661710),(1151,3121515),(1152,6715263390866586460175),(1153,11409768499),(1154,14764564507),(1155,13688060625574446301264),(1156,68917073748280761030066326),(1157,1026944424931434711),(1158,113643749973274491781316633),(1159,10551929457416385806361),(1160,3121523),(1161,4612231005665252327480),(1162,37783396497491139637010488),(1163,1053963273178300620),(1164,13356005721448725102666),(1165,113812742193233),(1166,15906717900),(1167,132506856521935),(1168,3121529),(1169,38689205292383034577305622),(1170,1026944424662892697),(1171,16174096465),(1172,9187564041576107335884),(1173,114363102093451),(1174,36573216146140614382264334),(1175,13577312604388730871887),(1176,106390194929471083827028041),(1177,228707009282110),(1178,38690238350587407786033181),(1179,15052993570294320398402),(1180,1855553423610380396),(1181,2028404384168011861222355525255174),(1182,2170465435547780508135207559380998),(1183,100067236364351),(1184,14765670475),(1185,38689094494807957900247062),(1186,1085491219147604103),(1187,8486466158589753508040),(1188,1121520017039089872),(1189,120960373629133),(1190,1035927980457377855),(1191,14764630091),(1192,1612416766616059942),(1193,4722789855321559089174),(1194,13208413754460270772294),(1195,316941969976585270539126980630),(1196,14020088512500718198876),(1197,1080993118353481932),(1198,13023977838920633810992),(1199,963881381267652747),(1200,93694961032856553415655455),(1201,14765211723),(1202,113643749955257346237980728),(1203,10551893428619366842385),(1204,14056995507048637333584),(1205,16175169737),(1206,100949106390483070995275783),(1207,1053942378966892607),(1208,389328223416177169592833102629515731017742),(1209,129207784521837),(1210,15237433987234829746190),(1211,1585329197751697487),(1212,8634067131677480796298),(1213,96218677207186),(1214,12322848430735546228806),(1215,132506856325323),(1216,1058445979399995455),(1217,168229104672791),(1218,129204562903179),(1219,819742001989525567),(1220,14020102025499160485995),(1221,38689795628729638756933694),(1222,132506923581645),(1223,827043686533885356516693344326),(1224,1630361895557636173),(1225,100952021264276543165161486),(1226,13318999609771288756258),(1227,1116992771535577142),(1228,4722929499349828993086),(1229,15772385419),(1230,106390195055573523063570461),(1231,100067303440523),(1232,100066967896210),(1233,6715398552734161813527),(1234,7637771795117028384831),(1235,6715123807319443030070),(1236,16108069085),(1237,1080993118353596618),(1238,16175136849),(1239,1666400589724794962),(1240,86441664369585258934517785),(1241,1896072624640639014),(1242,1080993118353539279),(1243,132506990731433),(1244,8670960625872885375178),(1245,1801469541252227090),(1246,8486479672687237652682),(1247,96218610016391),(1248,134705946730703),(1249,106390195001530327535157265),(1250,106390195037559124554080336),(1251,136904768684244),(1252,108207753123015370616922210),(1253,13872528072909483999320),(1254,87421443268750),(1255,14765605011),(1256,75264524660127665212891353),(1257,14564368538),(1258,936862535235526815),(1259,12323339323644685369358),(1260,69521647356568016634085558),(1262,7748560350349530185866),(1263,819742553758810166),(1264,316941969976567251742034051086),(1265,819708464468508697),(1266,1049465169229701254),(1267,127005338452137),(1268,1026940026146586778),(1269,8620303888645783627377463232553007),(1270,15975159617400802197518),(1271,109416051325434550532440138),(1272,8265082710607321956496),(1273,98416425255046),(1274,115154907229775632706363448),(1275,19133372427782308397064408117233623784245440471671378815361038),(1276,100949106403997718168330257),(1277,788210208669253766),(1278,129207784562858),(1279,1666395640982986834),(1280,15975159617400802197542),(1281,4722929499350500081720),(1282,116009148244110),(1283,963870386486960267),(1284,963881381603262606),(1285,117661301424274),(1286,963870386017198219),(1287,1697927436652413036),(1288,12215279767),(1289,8486511180284925698087),(1290,16616688715103144019930474951534026758),(1291,1666395640982986802),(1292,129207784546474),(1293,711647911263723535),(1294,927828394320977935),(1295,927837191353647150),(1296,38689094494807406533615630),(1297,100949106390486919353589774),(1298,111225898279992691517685777),(1299,96218744242310),(1300,38689094571372449563402262),(1301,12617969311018801094687),(1302,13577366650333306880080),(1304,131957167767722),(1305,15302254760),(1306,11275583518),(1307,11946770579),(1308,37783396497499936803774520),(1310,16175153384),(1311,510085402036187522577743298694),(1312,1080977166776803345),(1313,1116976276981882908),(1314,1085495068847775956),(1315,8634004066435935133834),(1316,1008906383766847551),(1317,79172958330896),(1318,1080963977804906559),(1319,963870387493060671),(1320,7600878270131204579382),(1321,1035927977034801206),(1322,29319845722928921511976982),(1323,819750799357239312),(1324,8634004052691838460042),(1325,6715326491845012275263),(1326,100066833711167),(1327,129207784521903),(1328,1053969871657287846),(1329,1008906382693105727),(1330,1080963976731164735),(1331,14094065757),(1332,132506721837222),(1333,127005338222727),(1335,8265100726655300206736),(1336,1612347497450889254),(1337,111225898316026438285582384),(1338,8892357587952868196564),(1339,140212952286151590811827214222322659819554),(1340,100615918125086),(1341,129206576603278),(1342,936862535503962257),(1343,783709904019308590),(1344,83568655515672),(1345,117658415267926),(1346,100066229223478),(1349,1117015863091470423),(1350,4612208489316785782813),(1351,5829855740962542395422),(1352,1117015867252736089),(1353,7896134288640320413774),(1354,8634085116382599127127),(1355,11745411211),(1356,123709823844433),(1357,824245599737683998),(1358,8892344068353730928655),(1359,128104850071694),(1360,64986219880867479893917830),(1361,968361341395034254),(1362,136905372811433),(1363,801736952147820687),(1364,255044967790932805512935759894),(1365,14094123101),(1366,7600878243190485016591),(1367,1302623),(1368,2007261),(1369,1058471270650429582),(1370,100066228879376),(1371,927820696397815889),(1372,927820694585745436),(1374,1878069771674411100),(1375,13208337187767973437478),(1376,11745214503),(1377,11744370703),(1378,4612231007314922635293),(1379,1974501),(1380,1035941172315086919),(1382,1589839395522699356),(1383,14094123083),(1384,86867861291024),(1385,711630868967972894),(1386,1117019159747502185),(1387,100615917846558),(1388,8265069165717538734161),(1390,100615917977630),(1391,16644374648),(1392,117655865303126),(1393,255044967790932804962105868305),(1394,100616790917270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2517968,get4 s2517968 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2517968 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28524edc8bb1299 0x57c0ae80d901b6 0xfc0238992945f 0x52c00185a89327) (w 0x16a405d89a08b53 0x25b451781451326 0x1b1c52e89e7129a 0x298c0c8818f0d52)) (q (w 0x13dc279897703ba 0x16c44478663106e 0x1a5434486910d26 0x24fc2ae855b1186) (w 0x25bc4c380cb14ca 0x2694291859f1302 0x1c3c1b087170e0e 0x105406a89a092db))) (q (q (w 0x25b420d899384e2 0x55c4bd893e92db 0x98451c496d92da 0x299429087210922) (w 0x253438689870196 0x28ee298852d1473 0x188c417882d0771 0xc6c30b8611103a)) (q (w 0x3d4358806d0aba 0x20b613a86cf0eda 0x98c06d85a50271 0x15bc2a889f70d2a) (w 0x1dd429585210ef6 0x1db407a882d0532 0x261c0658a650ab6 0x1ca42cf898112de)))) (q (q (q (w 0x1b40c786cf0ee2 0x269429181910d62 0x1da41b084270836 0x15f2416c96d04ea) (w 0x25a2417c149028e 0x14843bd85510922 0x20b4298894d0a5a 0x261c0658a650ab6)) (q (w 0x9d44d285230b3e 0xa644d3482d92da 0x13cc20389e7129a 0x1a4444786630636) (w 0x1b441688c30d12 0x15742ad81910d62 0x261c0658a65127e 0x148c2cf898112de))) (q (q (w 0x20b64b68275134a 0x298c2128acd12ed 0x26942918361105a 0x32c532898112de) (w 0xd2453e86b0905b 0x112416a85230662 0x236c41b84bf12ee 0x156c46186890d26)) (q (w 0x261c0658a650aba 0x20b40fb896f03d6 0x10941b04969927e 0x27624b4c96912db) (w 0xa419682e3077e 0x55c52d809511c2 0x1dcc0fa841b08ae 0xcf4291882d0662))))) (q (q (q (q (w 0x25a453181910d62 0x260649f80cb14ca 0x5b449b80f10af9 0x29c02c80d901ba) (w 0x20742d8815f02ba 0xd0c1a388c30d2a 0x15740a28981134b 0x24fc41681f712de)) (q (w 0x1dc439487690e1a 0x1ac40c786cf06c2 0x298c0658a650322 0x104c326498192d2) (w 0xdbc1de84bf0eda 0xf2c20b841505aa 0x261c2ae841b08ae 0x20b40fb896f03d6))) (q (q (w 0x63c367870d127e 0x26044b48a630662 0xdbc1dc876c8827 0xc9c20c82910782) (w 0x187c46d84bf05aa 0x230c4d2868902ce 0xcf429189810826 0x32c532855d0662)) (q (w 0x7dc4b781eb130e 0x1da4386893f105a 0x1ac41b087710e52 0x298c0c786cf0322) (w 0x14ac3ba416792d2 0xee41da84750ade 0x3d4471876d0aba 0x63c367870d0eda)))) (q (q (q (w 0x14c422d894c8783 0x13cc16a896f0782 0x236c33184bd097e 0x230c34486910c3e) (w 0x261c0658a650ab6 0x20b40fb896f03d6 0x59c4b48a63127e 0x154429685208783)) (q (w 0xb5425f88db0d12 0x7ac1e0841b082e 0x24fc41681f712de 0x15fa209c55b130e) (w 0xed415d89370a3e 0x104c3b680f50772 0x13dc2a8822b0452 0x236c311865d0d12))) (q (q (w 0xb541b784bf0c9a 0x10a42138417082a 0x15742ad83c10836 0x7ac4c380cb14ca) (w 0x24fc41681f712de 0x1dc439487690e1a 0x1b3c0c886b106c2 0x59c4b48a63031e)) (q (w 0x28ba0b3c82d04de 0x63c1b086c701ee 0x15742ad844914c6 0x9d438b87070e1e) (w 0x1c4c29889da8783 0x298c0c786c701f6 0x24fc41681f7084a 0xd84209c16704ea)))))) (q (q (q (q (q (w 0x12f427b822b0782 0x16c446d8663106e 0x1a5434486910d26 0x261c0658a650ab6) (w 0x20b40fb896f03d6 0x1c4a1e0c167127e 0x63c36380fb1476 0x230c1b0842514c6)) (q (w 0x7dc4b780cb14ca 0x59c13a893f105a 0x4bc2a1887c8adf 0x3ec07b815d145e) (w 0x63c1b086c70826 0x1fe41a484bd14c6 0x1a3c1e085b111b6 0x29942b786950d12))) (q (q (w 0x25bc0f589870196 0x1c3c49f882d03ee 0x59c13a87170e0e 0x1a542d8815c8783) (w 0x10942de88c3025e 0x62c53183610d8e 0x29941e086a90322 0x7dc4b789870196)) (q (w 0x59c13a893f105a 0x63c1fa8a62825f 0x9d40658a650aba 0x3dc2d443c182ce) (w 0x12fc02383c10d8e 0x1a2434988db106e 0x261c09780bd0ade 0x20b40fb896f03d6)))) (q (q (q (w 0x9d4383870f127e 0x2a427b40f782ce 0x156c09b81610156 0x2362054c5af0b46) (w 0x17411582df0b3e 0x182c2d4815f145e 0x1c5c383870f0afa 0x12fc34886630b5e)) (q (w 0x2994461868911b6 0x25bc4c381eb0196 0x1aa449f882d03ee 0xc6a055c16704ea) (w 0x13cc05284a108ea 0xb7c15b859f09ee 0x10b4321860b051e 0x105c2c6857f0856))) (q (q (w 0x17412c826104ba 0x584054814500b6 0x156c05580d902ba 0x1c5c38387190aba) (w 0x198c30a85af01ee 0x12fc16a84bd0d22 0x2994461868911b6 0x25bc4c381eb0196)) (q (w 0x1aa449f882d03ee 0x4b40c9816704ea 0x11c02c815e8157 0x7c12386ca81b3) (w 0x13cc2e882bd0582 0x8ac05680a50356 0x1a44331886d0ab6 0x7a052c05d006a))))) (q (q (q (q (w 0xc9c2bf8291036e 0xd1c0538523126e 0x29446c833115a6 0xd7402e80dd01b6) (w 0x1c1c387815f02ba 0x21b42d180f70e2e 0xd416a86910cc6 0x236c25f80d90156)) (q (w 0x32c53288c30d12 0x7dc4b7898703d6 0x1aa42d7893f105a 0x52a00fc16704ea) (w 0x974052c5bf0b4e 0x56c02d80a904b2 0x1c5c38380cb14ca 0x42d780d904ea))) (q (q (w 0x8ac11480a4814f 0x1c5c38380cb14ca 0x1841958522814b 0x2364058833115a6) (w 0x29c0b080db014a 0x2ac0008035003e 0x59c13a86a901b2 0x198c2d7859501ee)) (q (w 0x236c25f82d50d22 0x32c53288c30d12 0x7dc4b7898703d6 0x148a000c93f105a) (w 0x11244bb833114fa 0x15742ad819114c6 0x7e0658a65127e 0xb5400f800106c1)))) (q (q (q (w 0x230c34488db097e 0x7ac4c380cb14ca 0x24fc41681f712de 0x7e54f85488003) (w 0xbcc2f18321072e 0x297420a84170602 0x20b40fb81f504de 0x59c13a8719127e)) (q (w 0x14c451c403588ae 0xd439083db0e26 0x2960b382750796 0x80c33d85210a81) (w 0xe42e881ab0452 0x4e409d805901b6 0x14e413080370d96 0x261c0658a650ab6))) (q (q (w 0x1c1c387882d03d6 0x3dc0b382750e2e 0xdbc13789e8806f 0xfbc1fd8713076a) (w 0x29401b8721006a 0x109c53181910d52 0x420d84250852 0x20b42ae85a30c4e)) (q (w 0x3dc0b382750e32 0x91401a400186c2 0xd60b382750e32 0x106c2128a630a42) (w 0x12fc461855105aa 0xd8400086510d26 0x261c0658a650ab6 0x20b40fb896f03d6))))))) (q (q (q (q (q (q (w 0xdc3904001927e 0xd8435480a5006a 0x16940b382750322 0x12fc17a82d50c6a) (w 0x106c0f5862b11b6 0x261c2ad85510722 0x4316886d1186 0x24fc41681f712de)) (q (w 0x298a01ac0cb14ca 0x21b4461803512da 0x32c53280010c5a 0x24fc41681f712de) (w 0x18b42128abc8003 0x63c1e08a6306c2 0x59c13a80010d8e 0x299441681f712de))) (q (q (w 0x270a000c93f0196 0xe2a01ac55d0ab6 0x15b446c40378a5e 0x1342fb40599186) (w 0x236c3448600814b 0x135445d84bd014f 0x1c8c01b80a98e3a 0x36e1b788f08157)) (q (w 0x37636383db15ad 0x14bc07bc0010e45 0x3dc11b8a36825f 0x17dc0e58a34826f) (w 0x4dc13880f702b2 0x29601280a48273 0x2ac38e820b021d 0x32c38f8a310922)))) (q (q (q (w 0xdc05282210e16 0x1c6c09c82570e46 0x1c8407b8533102a 0x2961388137025e) (w 0x32c055c8031461 0x3da09bc0f70a66 0x143c45d871b0a66 0x13542a886890d32)) (q (w 0xe2c38f81370e3a 0x29411680cb0e46 0x43a052c12f0ab6 0x28d40e6871b0922) (w 0x6cc07b80cb0e3e 0x89c354410f8a2e 0x4e647284c0826f 0x1c8c01b8a671229))) (q (q (w 0x52e2598a3c8277 0x14bc39083db0275 0x26d4388413b81ee 0x19e43f788af0532) (w 0x14d4389830d0ffa 0x73438e871b1006 0x1c8c1c58a35021e 0x3dc0d9812f0e42)) (q (w 0x632087c0cb0e3e 0xed42a8829706e2 0x19ec30f886d076e 0x4ec3fe82630cf2) (w 0x34408686c701ba 0x15742ad87070e1e 0x1c6c07480cb0e3e 0x14d438987210a66))))) (q (q (q (q (w 0x3dc297838b0e46 0x4ee1b78aaa825f 0x21b41da815b91ea 0x1ff433c867b0c3e) (w 0x4bc2fb811101ba 0x1c8c1c58a3503aa 0x1c7c052855d04de 0x1c6c12b80e90196)) (q (w 0x1c4c29787210a66 0x37607b810f0a6a 0x37606e826b0149 0x1c8c1c580a915b9) (w 0x32c38f81eb01ee 0x14e405280dd03f2 0x2662052c0f714f2 0xc8404d40a98ac2))) (q (q (w 0x25ea06ec4d10ba6 0xa64388410f82ae 0x159419884de8223 0x1b9c3918715084a) (w 0x2a4390412f810e 0x29409784ab02bb 0x1c8c2128087146a 0x251a097c7150dce)) (q (w 0x294054416785d6 0x4bc28184ab0e42 0x1b9c3918425010e 0x201a097c715146a) (w 0xfd20c6c565014a 0xf5c3ff86c70c56 0x2940c6852d0e26 0x21c052815d0aca)))) (q (q (q (w 0x1b9c3918715084a 0x279a097c12f0e3e 0x11442a4415d83ee 0x14c436a418d9562) (w 0x2abc36341b78872 0x72a0dbc1b70397 0x23d20e6c6d50872 0x9c40f582038e4e)) (q (w 0x944f9852d0dc6 0xb54484840d05da 0x1b9420d8327065a 0x1b7c0db86dd08b6) (w 0xa3c0e682a50b06 0x21c21686db0856 0x6de04386db1086 0x6dc369843b0395))) (q (q (w 0x34007863e836f 0x72e36d80090db6 0x3c00680090c65 0x240d041cd8f8a) (w 0x24398420b801e 0x8a63ca800f001a 0x1daa115c1c70435 0x1b52122c797037a)) (q (w 0x20fa14bc10501e6 0xbd6006800f0012 0x1db2186c5691011 0xd1e14b86cf01ea) (w 0xd760de80f30db9 0x17ea17ac7b305e9 0x1f04006800f0012 0xe4650085c086c3)))))) (q (q (q (q (q (w 0xf063bd81bd0fad 0x9421fac35b0a05 0x8fc0d543fb820a 0x1e42209c46903ae) (w 0x9dc052442780f2 0x12ce042821c8943 0x87a26fc1d10919 0x1ac0b84521838e)) (q (w 0x150e03587128a47 0x24da2b6c41d0ba1 0x107449b433f867e 0xf8c498456f8842) (w 0x15b6210856c8b3f 0x15fa2d1cae10aa1 0x14322d2c25f04b6 0x20c47045a786de))) (q (q (w 0x7fe03081fe8107 0x273a2d7c64f0979 0x2b84409460185d6 0x194621286f48c7f) (w 0xbac01446cb9186 0x22be07488d0905b 0x1542471c3670a01 0x23fe25e88e591fe)) (q (w 0x161a484c2eb10a5 0x245637a84250676 0x234a498c34b0d45 0x10942c348d38512) (w 0x158c04387a10692 0x41a4b4c6f5129b 0x9c4f2496d8202 0x26062f1845692df)))) (q (q (q (w 0x29124c3c1b30499 0x159c4b244a98952 0x120c15e84a29333 0x10ac42749a588fe) (w 0x25b607e896c934f 0x6ac0d8851b0a1d 0x1c42bd451b8c6e 0xd1c38949c380ea)) (q (w 0x276e1ab850293b3 0x201a4f4c8230421 0x196427149f78836 0x24cc32584c08cb3) (w 0x191c4d24a0188b6 0x28e6256828e946f 0x20a20ffc1ff097d 0xcec3ce4a3b8a2e))) (q (q (w 0x296e223844907aa 0x208e0b988230429 0x1de2531c095043d 0xee2532c4070956) (w 0x29aa536c27904fa 0x7dc5524a6b812a 0x29f6047821c94f3 0x1922543c3cb0285)) (q (w 0xcdc4914a898532 0x234255dc29307a6 0x2541104abd80da 0x2b3603588d09597) (w 0x1b0256bc0610ccd 0x296e52d844707aa 0x2b6e3818ab91389 0x10943f28ab71389))))) (q (q (q (q (w 0xf24e2ca5b15b6 0xce435f403d85a2 0x1df2168ca410d6a 0x600080f704ea) (w 0x3de21288f70069 0x140a47bc5630f71 0x296e1ad8a418956 0x1b1a556caad0e19)) (q (w 0x2b6e1d0834701f6 0x3d4573c07902e5 0x82e006820a95d3 0x21a2575c82f126d) (w 0x1c2449b4869837a 0x25dc318892e95db 0x108c20f89368c63 0x6f441c8a22883f))) (q (q (w 0x11a4232853c8847 0x4262ce81089073 0x1f5a2cec5d90429 0x6f455f45d993f2) (w 0x1e741ea89ca925f 0x1e6426a879a9397 0x24007861c93f3 0x3c2fe4abf801a)) (q (w 0x2102577c00d0012 0x21063a287c70f12 0x220e14c845b1105 0x29c21b8c3710bf1) (w 0x24543d74af1837a 0x25943ee49158d6e 0x1c7a579c7d30fb6 0x84c0b88137826e)))) (q (q (q (w 0x1f8a57ac589103a 0x1e3a57bc56b0aca 0x60449f4915922a 0x2bee065862095f3) (w 0x1bd43d7894d0d6d 0xbc40d64afd8f56 0x2bee57d815295ff 0x2bba566cacd0d6d)) (q (w 0xa643ea4aef8f92 0x1b4c1f2879c9603 0x1b041f286a49607 0x111c2248b030676) (w 0x20742cb8970960b 0xe601c80b28b2f 0x25c637283e50fc9 0x1e7a583c4250e05))) (q (q (w 0x5ca584c6f3084a 0x10943804b0b80d6 0xf5c3d74b0d8fc6 0x2c1c3f24b0f8dca) (w 0x2c2e07a8b0a960f 0x5c4487806b0d49 0x1adc29187129623 0x2c4e17785008a47)) (q (w 0x112458183390fed 0x1b723fbc43d088e 0x27e43cf4b1587ae 0x1b042ec87ac962f) (w 0x1e7c4fc85548bb3 0x1eb457085529633 0x188c4314b1b8f5e 0x218e07a869d12a6)))))))) (q (q (q (q (q (q (q (w 0x1a7446886231111 0x1a6c276853c9113 0x222258ec69d0ff2 0x218a444c8090662) (w 0x218e25083d713ee 0x1e9a4fbc3391619 0x1eb231fc7ab0c7e 0xf9458fc5350a5e)) (q (w 0x1afc52587fc9643 0x201a406c6c1101a 0x128429a87af0ca2 0x218e4318b2110c6) (w 0x1112590c4a71479 0x11164108837163a 0x2a6c40384250dcd 0x218c54dc7230942))) (q (q (w 0x133e26984ce90c7 0x2c763ed8353142d 0x1f543ec89890fa5 0x2c6c21287ae9313) (w 0x1b02591c3d50dea 0x14bc3714b258316 0xd045764b2790c6 0x2c7c1e68b2500d6)) (q (w 0x161c41082bf0b76 0x1f2c5838703100e 0x1284297878b0e92 0x2a2c5404aed964e) (w 0x9043628425100e 0x1b9429c84a1087a 0x2222431caed10c6 0x23445668a1d07aa)))) (q (q (q (w 0x271448a48898942 0x134248ac7ff0c56 0x273c0148a818342 0x106c19882eb1336) (w 0xd52593c8071012 0x2b843d782eb12e6 0x245459383d50dea 0x25ce29c87ff0d12)) (q (w 0x109455fc6fb157d 0x21ec43b83d5100e 0x2c9e29a8aed0942 0x202440683491619) (w 0x20363ff8679100e 0x10f440683d515f9 0xcc4070480d8a72 0x2c8c40388090836))) (q (q (w 0x247c0f2825704da 0x24544b9868901d2 0x200c25087ff1112 0x14d457685390a66) (w 0x3864318b270316 0x175620b85d50831 0x222617584d104de 0xa2417389ab0cb5)) (q (w 0x62c070880c85cf 0x218c57684a10a6a 0x2ae2070ca9b0a66 0x1eaa406cab7084a) (w 0x1ea2431c6e107ae 0xf5c37a4915952a 0x1c04e49738d8a 0x2a6e046817c952b))))) (q (q (q (q (w 0x2b6a209c1970825 0xa1c2524ab98482 0x288e21b8a22894b 0x26c243ac28b10e9) (w 0x10cc2cf49b184ea 0xd562b283548867 0x23322cfc56714e5 0x10e443248cd958e)) (q (w 0x12a614284a890cb 0x21a221bc43715d1 0x119c32c486984e6 0x28a621d8a288cb3) (w 0x2712384c4390e11 0x128457a44318862 0xfee13a83fa938b 0x2582219c5690865))) (q (q (w 0x9dc21b456984ea 0x1a7e2b1869e886f 0x108a4b0c2771451 0x2634173442384e6) (w 0x18a4562883c85cf 0x15c4af461d8c3a 0x954138861d107b 0x60421e852f1522)) (q (w 0x38408b811d02ea 0x20344f08b089453 0x106c20b82d505d6 0x17662ec879c93c3) (w 0xc624e5c9cb0f3d 0x272c5704a738676 0x176429e8a4b14e6 0x9ac24784d105aa)))) (q (q (q (w 0x9c004825703d2 0x2224563809d0042 0x14cc40182e70ba6 0x18bc3fc862b111e) (w 0x5f403089e1088e 0x2a440c281551452 0x60421e82050a5e 0xcec51145d981c2)) (q (w 0x146028895e8c5f 0xe04144891d0e75 0x1440d1809311e2 0x176439f8271046e) (w 0x81421e815502fa 0x176651480e1030a 0x176239fc28514dd 0x45c0d045d98a6a))) (q (q (w 0x9c57249cb823a 0x28c40fc89cb02fa 0x3842ec85331006 0x27844da809c93c3) (w 0x28c40fc89cb02fa 0x176429982051006 0x1f520fcc0e1030a 0x7ea2ecc7e1163a)) (q (w 0x45c12a8271107a 0x272e070820503f2 0xe041ca828912f1 0x68c049897991e2) (w 0x278602881fb04e2 0x1c00585790139 0x7e44e5817d13c2 0x5540708205030a)))))) (q (q (q (q (q (w 0x1eda070c53501c2 0x26d43db41f989aa 0x167c51284d50f22 0x1ed429e86810cc6) (w 0x145c29988150fe6 0x60454587bb0d72 0x1ee43f387bd0f42 0x6240708205030a)) (q (w 0x100620083b28fe7 0xdbc478800b00a1 0x20f413840518802 0x47408b8255107e) (w 0x24c41f440182ea 0x1421d5c3ab0af2 0x22041d587910532 0x1edc22d840102aa))) (q (q (w 0x1ed43de85170f42 0x261441f40518a66 0x5d408e811704aa 0x1404438860e822f) (w 0x10bc16a873f063a 0x47655584150832 0x189420b861313ad 0xdbc1c083b3072a)) (q (w 0x27414c8007023a 0x1842e988890f22 0x45c0aa888105ce 0x604545818500a2) (w 0x1eec3de85170f42 0x62429987b5102a 0x1463f980e1040a 0x1d403883750545)))) (q (q (q (w 0x126c0b983b5076e 0x204c29e80f5086e 0x1eec3c18a8b0dae 0x20743ff86790e6e) (w 0x45e34e86230b82 0x167c1e783d90501 0x1ac3da87091026 0x1ae43f386f70a66)) (q (w 0x197440e81170316 0x1e0c10287ff0b82 0x1eec28b87b10e6e 0x123c51e411781c2) (w 0x19e428b853d023b 0x95607087bd0ffe 0x143c0f984770429 0x177c13389830352))) (q (q (w 0x15d400185f10b9a 0x3d437b81490ae2 0x23440b880ff0206 0x157c1f987370f06) (w 0x1a7447385c1103a 0xfd435c40ff83be 0x3fc03c806b0f22 0x14f42478255096e)) (q (w 0x19e428b8241100a 0x3fe07087bd0ffe 0x1c2449b84290151 0x1ae437b806b0353) (w 0x2a441e783d90316 0x1ed42e0881d01fe 0x1ef408b87b90a66 0x1cdc3d887a10e2a))))) (q (q (q (q (w 0x128407087830f76 0x1d2c37240e180a2 0xe2c525851700d6 0x2c2c38f40ff8942) (w 0x45e25086e10d7e 0x1b1412ac06b0e95 0x95436e42678d4e 0x9543d642818d76)) (q (w 0x95639086c10dc6 0xa0456e42a38942 0x207429e81170922 0x1ffc2e080ff0cf2) (w 0x14cc31f82a30942 0x240a08bc2a30942 0x2c4428881eb028a 0x207447383a70422))) (q (q (w 0x170434e88d107e6 0x145c03582270abe 0x1b1c37286e10d4a 0x148a1cac4a107b6) (w 0x2074078834315d6 0x89c2e08acd0b2e 0x1eac1f083e700d6 0x1e0437a87130d6e)) (q (w 0xe5436a87330f46 0x45e25082a3022e 0xa6438883570b05 0x2ca151c3b70522) (w 0x29ec50e40b3935a 0x28540598061153a 0xa8c07780f90262 0x98c299871b023a)))) (q (q (q (w 0x1c3c36386e70d52 0x1a7431185910e0e 0x14f40ef848f1072 0x128440287ff0cf2) (w 0x270c08188d081df 0x8d42ef85e10006 0x143c13e819b0476 0x3e634e88e70e5a)) (q (w 0x84c2e7822303e5 0x5942bd86a5042a 0x11dc1db810301ea 0x67413f845b08ea) (w 0x524299828101f2 0x3bc1338b11028e 0x207431188050a7a 0x1a7407f867907e6))) (q (q (w 0x9043ff855f0b82 0x6a2077c1170942 0xf641e788210b76 0x1ac36486d90da2) (w 0x1b1c37283db0d4a 0x128407783db0d8a 0x88c0a4893a81df 0x16ec50a80b10a46)) (q (w 0x3c407581310b2a 0x2344410826304ca 0x1e8c39984a11226 0x1c4c35b806b0f02) (w 0x24dc2148b1a8163 0xf841f38523105e 0x2c407885bb0d12 0x1ac46888210ffe))))))) (q (q (q (q (q (q (w 0x1e0437a87130d6e 0x1b543d787330f46 0x63c12a84a101de 0x14425080e10322) (w 0x2c6088871a80a3 0x2a62028c52f00a1 0xcf451140e18836 0x3be536878081d7)) (q (w 0x3c63d483db0dbd 0x64c091808914b1 0xf5430e40f982f2 0x43441f88310c52) (w 0x95c1b280f901ff 0x2a5c10d826b04de 0x14431081c5119e 0x135450787fc81f3))) (q (q (w 0x1d9c3af8a7f0a2e 0x40e3b187650ec2 0x1e9c26a845b11fd 0x2b843d787ab0f52) (w 0x52414f81c2821b 0x18f40b683b708fe 0x194c326881d0c46 0x1d343c687050982)) (q (w 0x44624888dd08b6 0x1f644c484d50b15 0x116c10141118222 0x44608887d50fc6) (w 0x124428b86eb11e9 0x4443e987db0fbe 0x116c39388c28223 0x3c437086dd0dca)))) (q (q (q (w 0x3c6086811107b6 0x1c6c38e80a51401 0x106420d82d501e2 0x230a078c0bb1096) (w 0x12f446d86891556 0x1f743eb84d508b6 0x34407887e50fc2 0x95c07483650246)) (q (w 0x1840f5826b04de 0x40c0e288cf0436 0x14cc07c818f0312 0x3c60ea80510482) (w 0x188407cc1c51109 0x1b419e89748207 0x14f43aa86790532 0x145c24883db136a))) (q (q (w 0x1abc3af86cd0e16 0x1d8c3b287670eae 0x63c0c4819101f2 0x3c402888030206) (w 0xc4dd40f18a66 0x43628b86e48207 0x10941ea88290889 0x21dc14a887b15de)) (q (w 0x2a2a088c2f5157e 0x20dc2de8035164a 0x155434486930ffe 0x1f943dd8b070e06) (w 0x1f943f087dd09aa 0x28c201ac1110f5a 0x200c01a811183ee 0x3c402886210a66))))) (q (q (q (q (w 0x1fe43fe8360806b 0x13541ed85510d1e 0xa5443d8aef0396 0x45e56f81cd10ee) (w 0x200c08b811107ed 0x3c401a818f0a66 0x28ec376403580a2 0x3c60a987670eb2)) (q (w 0x233c10d817915c9 0x45e5638a33038a 0x95a078c0f10ec9 0x184097826b115e) (w 0x28cc0e288cf0436 0x3c408b8ac70196 0x3c601a80511522 0x9ac12b836501fd))) (q (q (w 0x28cc0e2821b152e 0x3c40c08afb158e 0x2332078c03500a2 0xbbc4bf40ff8296) (w 0xd94164809b0bd2 0x86c54b826b04ae 0x14cc07c81c5119e 0x6440c4818f1466)) (q (w 0x1b443040f9958e 0x1b0c372879f1592 0x45e1ed87af0e46 0x62406580f902a5) (w 0xd6028803501e2 0x1463de83d50f5d 0x3c63ea82270d75 0xa5429f849106c1)))) (q (q (q (w 0x14d401a412395de 0x4c652186f6806b 0x21dc56f83d505e9 0x5b63a382a08297) (w 0x1f843d583d50f71 0x6a6198868c833b 0x70e17589ab139d 0x105c1b7841b12ad)) (q (w 0x55c31442038832 0x5340a8862884ab 0x99e1d8832684cb 0x15602a804d034d) (w 0x1ea2140c37506e1 0x23ea14fc71d0872 0xc1c2c142a385c6 0xea443f42c985d6))) (q (q (w 0x1a0429e82ef8746 0x21441c584d513d6 0x229414f85591176 0x22cc299871b0922) (w 0x2abc29784390e3e 0x18342e58234860f 0x256411d8387018e 0x1a4429f850d142e)) (q (w 0x13544f586810cde 0x116c248885115c2 0x156418387a70f56 0xa7c29788b30482) (w 0x8d655788a50a66 0x24c411a83570ced 0x21c55788530a66 0x8d40e78a62846b)))))) (q (q (q (q (q (w 0x256a0e7caaf10a6 0x2514014834b102a 0x2abc42981cf05d6 0x10ec3ca41cf810e) (w 0x10ec3cb42358e32 0x227c50b43078e36 0x1c7c21d879a8687 0x1b1c21d86d286e3)) (q (w 0x73e29a81ce872b 0x1cc21d1c09713f5 0x1e7a1d3c5f70876 0x17da1d4c7230876) (w 0x1c6a1d5c8310872 0x1c7a1e7c7a70872 0x19a21ecc7ab0872 0x1ff44058679075a))) (q (q (w 0x10e445d803705de 0x29c48c40378922 0x2552053c45b09aa 0xc9c34482910fde) (w 0x273c20d884312b2 0x29a177c45b010e 0xdc57082ef05aa 0xa7c29788b310a2)) (q (w 0xf641e78853114e 0x200c4da81cf0756 0x5644af403790a6 0x10ac1c042ef8016) (w 0xeb60438419082e 0xdc00582ed00aa 0x2a6201bc853039e 0x14d401b40558796)))) (q (q (q (w 0x12bc01d82d2806f 0x236c22d89188077 0x156426a84f30cba 0x1c7421d879887c3) (w 0x1a641b789fe87cf 0x13cc16a865d0822 0x1564248851707c2 0x27fa200c3e709aa)) (q (w 0x10de2ac854f1222 0x116c46e86651015 0x1982222c7c5022a 0x1f143e8811509aa) (w 0x27fa23ac4910ab2 0x11de2ac84d5120e 0xde0438189006d 0x144614483050cb5))) (q (q (w 0xeac176892b0759 0xdc0438357039e 0x235c484897e875b 0x262291c08706ae) (w 0x10ac14788590322 0xd5c3518523116e 0x2c0e788a7010e 0xda0e7c037075a)) (q (w 0xde0e7808701f2 0x21c2f483bb0821 0x73e236850281f3 0x21c0c48535006d) (w 0x26f4175897e806f 0xdc0c48852875b 0x56420b4037810e 0x14d401b42e985d2))))) (q (q (q (q (w 0xdfc42540378a66 0x1ad421d86a88a47 0x245c17884108af3 0x4dc21c86b685e3) (w 0x1daa2c5c3d9044e 0x10ee01b870d0876 0x27fc1b7897f0821 0x145c2a086790d32)) (q (w 0x9841e585590752 0x22c422b83f1072a 0x10ec42980871292 0x287a2c8c30707ce) (w 0x252c48b459783ee 0x9840c783948b3f 0x23722e5c43b010e 0xf2c1de83711282))) (q (q (w 0x22c404384570b22 0x214c29883070a5a 0x213c1b8459187ce 0xcc42cf840106f2) (w 0x22c411a80870b22 0x214c29883070a5a 0xef446f44018752 0x3341e4459191da)) (q (w 0xace42982b3074e 0xbc01181e90011 0x21b42a84023846a 0xf2407482510bca) (w 0x43c45581bd0046 0x156426984fb098a 0x172c21d88530aba 0x1c3c50a86e68047)))) (q (q (q (w 0x3b40cd822f0166 0x1194247849901e6 0x94412683950266 0x16540c785410a7e) (w 0x175c2ed87f91076 0x22ac54e81bd089a 0x8c26581eb03ee 0xd9c2bc82b30026)) (q (w 0x10ec2ae855906c6 0x145c2e58457060e 0x237c1788411082a 0x6442bc4023810e) (w 0x132c0fb88ab044e 0x198c27984f909a6 0xdc4248853f0d02 0xcc418385590046))) (q (q (w 0x145c04385cb08ae 0x89c2cb84ca8047 0x198c27984f909a6 0x15e4248853f0d02) (w 0xde4427835f06e2 0x15742ac85170046 0xcc4183823510a6 0xea404385cb08ae)) (q (w 0x14c445884010b22 0x214c11a845f0a5a 0x11d43e44023810e 0x73c462402f8f82) (w 0x1f32076c08701f2 0x1f043e487d1088a 0x14c404383cb118a 0x10441dd832681f3))))))))) (q (q (q (q (q (q (q (q (w 0x3b4043894901f2 0xeec40b40ed8046 0x115c01180ed0b06 0x10e43b640ed810e) (w 0x1542099c0370e1a 0x140211ac5170ab2 0x21b411a82b389a6 0x156428b853d0cf6)) (q (w 0x21441e58503091e 0x197c436823485e3 0x12342c5848f09ea 0xabc04a8027114a) (w 0x11742ac88e10106 0x20e14f83d909aa 0xf6404188dd079d 0x22cc1e583ab05e2))) (q (q (w 0x214445388d311f6 0x22b404380ed053e 0x212c20882d50046 0xcb455383fc8107) (w 0xb3c06980d5091a 0x23741ec40d3858a 0xb5406983cf075a 0xe4c1c0865b080a)) (q (w 0x22cc49283cb0106 0x21c01188d311f6 0xa7c22e8851114e 0x24244dc408381da) (w 0x115c07680830046 0x14c40174083810e 0x23b423587cd12b6 0xbe04383cb07de)))) (q (q (q (w 0x1df44cb80a70ee9 0x29e01b87790eee 0x15740de806b10b9 0xc031816a81a7) (w 0xddc329861b103a 0x8840f5866d0982 0xb6c11980d30ec6 0x1b8435f845b04c2)) (q (w 0x1f6c38f87450f12 0x5aa001c55d0faa 0x3c403588d91036 0x87c07140638d76) (w 0x1c6c3e9806301c7 0x18e043855d0ab2 0x1af413080d301c5 0x12441f0871d0dbe))) (q (q (w 0x18e043855900c6 0x1f2400183830bc5 0xd5c198851700c6 0x21c1a5835106b2) (w 0x1b0c25c80e28007 0x1f7c3ec86e50fc6 0xd641ab85590006 0x29c043834b06a2)) (q (w 0xdc09080130056 0xe074808706ae 0x44c09f839f10a9 0x5ac03580e280c7) (w 0x1b0448c8653103a 0x1c843f287dd10fa 0x484001802b0fc2 0xf2407480cd00c6))))) (q (q (q (q (w 0x51416a8321063e 0x156445684150822 0xd441ac80370aba 0xcc41a5802f0742) (w 0x21c04183570a62 0x124423b40038046 0x1f3408a87c50f82 0xde42f187c90fa2)) (q (w 0xcc4298800306de 0x8c043808306ae 0xde423585e28007 0xd2c1ab881712b6) (w 0xbc2968002805f 0xe04380230106 0x162c24784df1149 0x13542ac88d909e6))) (q (q (w 0x145c428402f87b2 0xeac3a1802e80c7 0x1044425831f005f 0xd641988559115a) (w 0xf6414f84d508ba 0x21c04183570006 0xbbc1d540cd8046 0xbba069c2af063e)) (q (w 0x34c01740e385da 0xcc42ac80cd06fa 0x117445385e306b2 0xd5c1ec829f09aa) (w 0xc07180870106 0x253c23b402f8046 0xf64198849107c2 0x8c043808306ae)))) (q (q (q (w 0xa7c459806310a2 0xbc1e740cd8006 0x22cc0318851019a 0x7ac267402f8006) (w 0x1624331821109ee 0x15742ac86730cde 0x254452858b0a1a 0x34c0d2872b00c2)) (q (w 0xf641ac83311336 0x273c043808306ae 0x205c1b780031212 0x26d440184590046) (w 0xd5c4598063005e 0xc01180870106 0x2462066c52b005f 0x13542ac845b11ca))) (q (q (w 0x123c28a854881a7 0x104416a83e101a6 0x21441ab83d90662 0x229c01180831056) (w 0xf3c14f8087005e 0x2292069c003019a 0xb7a076c58b0916 0x15f430580591322)) (q (w 0x9ec0cc80490466 0x1a6448c84bd0a26 0x135446c865d11b6 0x1484258854880b3) (w 0x162c07688a50642 0x38c1d5801300b2 0xdbc1be884d08b6 0xa7c06683cf01a6)))))) (q (q (q (q (q (w 0x4cc1a88331061e 0xd642f1835707b2 0x8c041882b10a2 0x21c0178003114e) (w 0x16439c89b480b3 0x20c0018357005e 0x23b2001c023010e 0x8e45b850109ca)) (q (w 0x63c36384390da9 0xbe099808704c2 0x22c202ccab913b1 0x3362e580838a5a) (w 0x153a069c1911439 0x14fc33d886d0566 0x106c2ac8503091e 0x3c61d480ed8006))) (q (q (w 0x3c41b889f512b1 0x156428b8531060e 0xc1f383a90836 0x3b2078c0cd0106) (w 0x852076c3a90a2e 0x21c2ae81bd01a6 0x132c0f585970876 0x1624436854f09a6)) (q (w 0x124429f86830cf6 0x14c418380ed06e2 0x15742ac851708be 0x33407883a90836) (w 0x242a041c0830006 0x114404340cd839e 0x644519809881a7 0xf24256802501db)))) (q (q (q (w 0xcb420582ed0a06 0x21c00182a511d2 0x10b40e7828f039e 0x3c604380030856) (w 0x6da053c539014d 0xb540538261031e 0x10ac14782a5064e 0x21c216895b0a62)) (q (w 0x63c36d411388be 0x1dcc09fc261022b 0xdc06980f10226 0x34e04180870006) (w 0xfbc1f687cd051d 0x140c25680ec81e3 0x44e26a858481db 0xf2401280ed0fc2))) (q (q (w 0xb5420582ed10fa 0x160c193832d0fba 0x1f343f2828f054a 0x106c06980f10a5a) (w 0x21c001842b085a 0xc9a069c0830742 0x200c4ad83bf01f2 0x10b41f780cd0a62)) (q (w 0x3360018083010e 0xa3c0e780ed010d 0xc215842d039e 0xf241968025010e) (w 0xbb406682a50816 0x10b40e7828f11d2 0x20c04380030856 0x48c490895881db))))) (q (q (q (q (w 0x1f243e887cd0f8a 0x13543ea40f1835e 0x2bcc26084bf08b6 0x1a2434788db0ff2) (w 0x86c0f588f50a2e 0x280a07cc55903c6 0x156407c82d3091e 0x5240e0816c81f3)) (q (w 0x18f40b5825112aa 0x194c326881d0bda 0x7ac13841238aba 0x1c1422d81230982) (w 0x1d343c687d90fc6 0xec07c87230fbe 0xc20d81910132 0x2ec03082b7010e))) (q (q (w 0xa3c18780370242 0x10b42ac841b01e2 0x103416a80870856 0x944f980e90006) (w 0xee19382ed065a 0x5040d684af05a5 0x29a07cc3c91092 0x3e416a83a10076)) (q (w 0xbb419683c9004a 0xa3c15283270816 0x117c4ad80f10856 0x3b42ac841b01a6) (w 0x334041852d0a62 0xee0018087085a 0x1f843ee845b0225 0xb5401d87e50fae)))) (q (q (q (w 0x3c414782a5064e 0x14b429880ed12b6 0x156404180d308be 0x21c215842d0836) (w 0xc04384530006 0x261a017c02f0077 0x123c138848d045a 0x12fc0f5802f0a7e)) (q (w 0x1a3c2f688db0ff2 0x13542a786950d12 0x129416a840d07b2 0x160c193845d053e) (w 0x22cc29b8063054e 0x106c01b855d0ab2 0x214c42188510266 0x10ac21688a7051e))) (q (q (w 0xbe01d80870006 0x10b4017842b1251 0xec45388530006 0xb542c24037810e) (w 0x55c1d54063864e 0x246416a80290832 0x1a241b780e311b6 0x106c2ac854f086e)) (q (w 0xf3c22d88a71086 0x26d414f84d50a56 0xf64017873910a6 0x21c01d8851006e) (w 0xb1c2a440838006 0x10b447d842b051e 0xec45380870006 0x18c01780830a2a))))))) (q (q (q (q (q (q (w 0x26d414f845b09aa 0x14ac1e7803707b2 0x214420d802f0e72 0xc45388531086) (w 0xca2001c03b010e 0x2abc001402f8816 0x1df44cb854e8007 0x5340a885fc806f)) (q (w 0x47c049817c8077 0x20e18484c880c7 0x1f8a043c0030ffd 0x1f82053c5670ac2) (w 0x1b0a066c5610ac6 0x47c4f940d380da 0xc0de859c81c7 0x140c2558a3481db))) (q (q (w 0x29e05387e481e3 0x5ba07cc1f90f71 0x29a089c00310b6 0x1e407640a7819a) (w 0x1aec0de86b0819b 0x1dac51086d28243 0x1e7a091c0030e22 0x12f2099c7910aca)) (q (w 0x5063cf879913f2 0x1de207cc0f90f79 0x1c7a0b5c7d5037a 0x3363ea8779019a) (w 0x5b657b88f70f79 0x2b9a0dbc48f0c61 0x21020fcc00310b6 0xc0b7422187ba)))) (q (q (q (w 0x5ce001817282df 0x112a11ac0030765 0xc223429f8006 0x5c600181708567) (w 0xeda162c0030891 0xc1dc42c78006 0xb4e00183b4859f 0xc6a16dc0030631)) (q (w 0xc18b42df8006 0xc1e001831c85e3 0x232a18bc00311a1 0xc40343198006) (w 0xc7600189128637 0x201218fc0031285 0xc2e0434b8006 0xd66001869c86a3))) (q (q (w 0x20821afc0031265 0xc2af43718006 0xe7e001898e872b 0x254a1d3c0030d41) (w 0xc4be43a98006 0x54e00181528757 0x20221d6c0031519 0xc30243b38006)) (q (w 0xede0018810876b 0x161a1dcc0030a4d 0xc40943bb8006 0xf3e00189b0877f) (w 0x2a21ecc0030d35 0xc18640a98006 0xf86001869e861b 0xe421f3c0031401))))) (q (q (q (q (w 0xc43443918006 0x1006001842287db 0x2c12202c0031579 0xc3fb440d8006) (w 0x10de00189c48847 0x29ca21cc0031045 0xc4ce443b8006 0x111e0018934888b)) (q (w 0xd2077c00301dd 0xc2e440358006 0x112e001898a8893 0x80a226c00315cd) (w 0x6f418c40038006 0x114e31382c68407 0x1661a380590e19 0xd5c4de81cf0545))) (q (q (w 0x217c167447587de 0x122e14c82ce88ef 0x2a2224cc40110ed 0x1c42257c2cf0a16) (w 0x115a258c2450632 0x12a433f44b98cfe 0x101c24c83608953 0x1c6c2d9870c8933)) (q (w 0x162440e821302e6 0x9bc16a82db0c2e 0x15241cb84150822 0x156c25884990956) (w 0x14bc29680590a56 0x1266102809f143a 0x94c38980b1095d 0x17b4311863d02e6)))) (q (q (q (w 0xb6c30b8611103a 0xe2257c1bd0ab6 0x10a411985d1142a 0x164c0d58a2f04a6) (w 0x16e412c85ab1076 0x5cc08985b50b6e 0x1ad438886d30446 0x1e4c3bf872f0de6)) (q (w 0x156c0de84af0f3e 0xdac3b54039943a 0xe433e86b10e1a 0x14b402c852b0ab6) (w 0x22640b940398a5e 0xe43cb871b05b6 0x51416a8aff0026 0xe5c20a84111096))) (q (q (w 0x7542558aa50a92 0x14b402c852b0ab6 0xe650e83830a5e 0x268414c81451135) (w 0x82c00682290022 0x3c1b08a3510ee 0x14bc2ad80390012 0xcc424c852b0a5a)) (q (w 0x6442548a7508ae 0x26a008c189031e 0x29a42c0899b038e 0x54c51984ab154a) (w 0x6440c4855b0022 0x4625488b70952 0x114427e851111f5 0x14b4008854708aa)))))) (q (q (q (q (q (w 0xe601381d28023 0x1522008cac70021 0x25bc10e411393a2 0x150c35b41c78436) (w 0x2bbc2b1887a86d7 0x9c29581d28853 0x264a0e9c21d0436 0x74c0f2818d021e)) (q (w 0xe3c53b41d38436 0xb4c26b84d9047a 0x12f42868513059e 0x16dc325851d0c46) (w 0x260211ec45b0b6a 0x69c20a837d0546 0x14843cf818d035a 0x14ac030806d153e))) (q (q (w 0x192c09c41a78fa2 0x69c0b985b5047a 0x21ec3ec81d508b6 0x1c8c3d787e30fbe) (w 0x1d343c687cf0d86 0x106209cc52b0ab6 0x12f416a854b0b4e 0x69e325851d0982)) (q (w 0x87c32381b31349 0x243c0308067105e 0x69c2da863b02e6 0x1eac3ea81d508b6) (w 0x2bbc3ed86e10d7e 0x1d14380871f0f12 0x9bc29581390ac6 0x74c0f581f703ea)))) (q (q (q (w 0x440c885390ab6 0x4e60c7818900b2 0x5ca0d3c06d02e5 0x226416f41d380d6) (w 0x1ac4f48172847b 0xe1c06285f88547 0xe1e44882c4818b 0x26121c7c81d06a1)) (q (w 0x2c029445582a2 0x128411387ec80a7 0x55c52c449982c6 0x3ac1d284bc8953) (w 0xb14448843a81d7 0xb541d2c55b0676 0x116c3ee44af8836 0x133e50283808963))) (q (q (w 0x69a26bc2d5104d 0x8f62ad806d047a 0xcac05c804b00bd 0x7ec02b82ee8097) (w 0xa6407a823c80bf 0x136603581708173 0x137e1ed80f505a5 0xd7a279c627059d)) (q (w 0xd6c28044fb8b8e 0x149e3d2867e89fb 0x1506389836b02e1 0x150e0fb89e710ed) (w 0xe522a3c4a70a05 0x21c49c454b8c9e 0x86a2acc4d50ac6 0x18aa01cc21d0072))))) (q (q (q (q (w 0x63c3d0455d810e 0x6144b486b68abf 0x15e652781890f5e 0x1bd44a6843d0abd) (w 0x293c2b1831700b2 0x15e41b586b70e26 0xcfa1b5c7af0eae 0xafc1ef8075105e)) (q (w 0x111c18b83a90776 0x15ac37a87af084a 0x62c3d086d500b2 0x1ccc3d1836b0322) (w 0x1c4c3ab8a4f0f02 0x35411c42bf8af2 0xd261a482c4867f 0x2b2a1b5c339053d))) (q (q (w 0x1b2c3d743df83a2 0x258c48c455f8f52 0x230c2a8841b0a0e 0x94c0a287af09aa) (w 0x1b543898059079e 0x157c3d0818f0312 0x20ec32785bb0d12 0xd641ca8371010e)) (q (w 0x1eb22afc7a90eda 0x15ac2b387a10272 0x20dc1a44579857e 0x1ebc36584250d26) (w 0x1bd42c2c6b70f42 0x9d438981850312 0x1ea43b685790abe 0x15e60ae88028abf)))) (q (q (q (w 0x157c0fb88771462 0xafa2afc2bf09d6 0x161e2af81b3110a 0xd7c3658a830001) (w 0x158c46d864b0d12 0x162e2c387a90f5e 0x86c0f5887d0979 0x161c3d487af09aa)) (q (w 0x162c29c855f0366 0x6242c242bf857e 0x161c3d48001030a 0x157e3d785630dea) (w 0x157c04386890b45 0x158c26a82bf0f5a 0xafe2c387a90f5e 0x21da2afc5390a6d))) (q (q (w 0xafc3d585431642 0x21da2afc55f0b0b 0xd522c3c1f7154a 0xb6c3d0860f10da) (w 0x1bd404d878f0312 0xcc419085d305aa 0x18426880b709a6 0x2a9411584ff0a06)) (q (w 0x161c01c81c7043a 0xafc3d5855f0f5a 0x27c2115c5850f5e 0x134405b83210596) (w 0x2a9428185490226 0x161c01c81c7043a 0x1eb415f87ab0f4a 0x161411585150a2e)))))))) (q (q (q (q (q (q (w 0x150c40141138f5e 0xd2a089c11308ba 0x5142a0422b84c2 0xeec32887ae8643) (w 0x1eac1b387a10697 0x44c1988a4f057e 0x1e8432883ba8a83 0x209c19045438662)) (q (w 0x150c1b18527082e 0xd4440e87ab0f5e 0x1adc03782db05aa 0x1e3c19883710c2a) (w 0x1d5c52782bf0a82 0x293c1a543218226 0xd5c3d083310226 0xc8615f87ab0642))) (q (q (w 0x21dc25585a30f59 0x140426985030f5e 0xafc3d580870d12 0x44e1908113149e) (w 0xc8624082910b05 0xd2e48e84e70a21 0x15943d680110f41 0x1eac08987af0ac2)) (q (w 0x4044174113857e 0x111215fc17102e6 0x62402c413d827a 0x120616a82da86c7) (w 0x14c4bd814d0135 0x22543904053843a 0x177421284488a23 0x1bbc3be877b0ede)))) (q (q (q (w 0x15843be4527913a 0xf4c49b45418ef6 0x7c29343d3879a 0x23f428a88eb080e) (w 0x15c1798773012e 0x7e02b81fb0606 0x207c454802b13e5 0xc0e262873a80af)) (q (w 0x1d3c3b5872b003d 0xdbc14882990832 0x14ac16982c70eea 0x11242a9877b0cfa) (w 0x187c212817901d2 0x1114316886d0c56 0x15940c086cf13c6 0x1df437781890ede))) (q (q (w 0x7c5088270803f 0x5e62b2877c803f 0x5c2262c9e30566 0x267c433438f871e) (w 0x21ba2a1c11f0232 0x10941dd455f803e 0x5542af45858aca 0x1c00289788abf)) (q (w 0x114e22983708b0f 0x554504458b8532 0xbc451182d500c2 0x165e14c83a1111e) (w 0x1dbc4f181810d9d 0x184257459d8312 0x3544408419082a 0x5544548239019e))))) (q (q (q (q (w 0x24dc28c83b8895f 0xb74246857d091e 0xa44149821705ae 0x18411a82710876) (w 0x2ec502836f01aa 0x1ddc4bc845d11e2 0x267c0438069095e 0x1ca43b4877102aa)) (q (w 0x1dec30f888f0742 0x18ac2cb87750a56 0x5e419d859d053e 0x157c3b581890ede) (w 0x47c4404069956a 0x2ee04880690226 0xb5e20d837f0e9d 0x223c21d82d51089))) (q (q (w 0x1ac416b82c50c56 0x5f40308833010a 0x277c4cf854310ce 0x81403481130176) (w 0x1dbc0bc855f0ed6 0x145c1ec40698312 0xb5e29780348177 0x29c01a42dd8ab6)) (q (w 0x152c26043b98a5e 0x115611c8454895f 0x9ec13f84bb0f0d 0x1ac11383ec8a33) (w 0x152e13a80a48a87 0x2c0ab83fd11e1 0x165e03583188abf 0x11de08284770ccd)))) (q (q (q (w 0x1ed22cec9b306b1 0x25843c8459f917a 0x1a5c39145a38e2a 0x169e38e87110e3e) (w 0xb4a2d9c3d70d49 0xd64311831b0276 0x170643187b88277 0x171e1688ad90f71)) (q (w 0x21ba2e4c5650e45 0x28140aa8181078e 0x25c2f38241106a 0x2a7c51e43c7814a) (w 0x1d3c217836d1466 0x25c02b89d50602 0x23241b2819e80af 0xad2180c097043e))) (q (q (w 0xa3451980570392 0xb8c425842f050a 0x2c08c80d1043e 0x25c0ba8301000e) (w 0x25c4408189030a 0x2c6202bc0a5078e 0x2c24162862d10da 0x1e440c282d10ab6)) (q (w 0x1ce451841758312 0x8a20bac17503ee 0x3dc3cf422982ba 0x5d43ce879b0de6) (w 0x6243c881850d6a 0x28f4247813c82eb 0x2c0c130855b0f3e 0x6243c886f30f3a)))))) (q (q (q (q (w 0xad60ba81810da6 0x1e5415a8aa51465 0x10bc42542b582ea 0x22a439f830901aa) (w 0x5dc28184ff0e62 0x86c10e81c7004e 0x231c15a81f70452 0x15c0c2818902ea)) (q (w 0x1d9202bc241014a 0x140425584d30236 0x4f208dc3f70a06 0x12ac3b2826107ca) (w 0x155426984ff091e 0xcc4162862d10da 0x1b342ad83f70236 0x1094120827315f2))) (q (q (w 0x9cc0c487590dda 0x106c17588268237 0x188408d8766827b 0x29402b82730312) (w 0x15c16e875080af 0x222c5528a4c8237 0xff455584070efa 0x17520bac76f0eee)) (q (w 0x134c3458a4d05ca 0x1ce43b789e30992 0x1b3c4f1817505d6 0x1ac40c4876f0302) (w 0x134c01b4175830a 0x149c2ad845f0992 0x1314316886d05d6 0x6043678175027a)))) (w 0xb743b581890ede 0xde05280570236 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12215107647),(1,61056436064227560388222998),(4,15302197383),(6,15302197387),(7,15302197395),(8,136905372737665),(15,819742553691840566),(17,596758131740184380453814927567),(20,114363102478471),(23,8154411254464099434638),(26,16644497536),(27,71030812062932276892655646),(28,1035927981598785704),(29,1080951332146298992),(30,1049431081818857606),(37,8744693553470005952648),(40,1008923972597653593),(41,7600846781772016517254),(42,123709822804049),(43,42885181792286),(44,963870386419859479),(47,128657223172267),(49,968387730009702535),(52,100067303481398),(65,1058470171273437386),(67,27717009470),(79,927837191354318991),(80,963870386419859607),(82,10603716638),(83,16644964481),(84,68727597662270),(85,131957167800490),(88,8486430102296889712670),(89,82215848109282772222312456),(92,319419663185576987853664231441),(93,4722929499350768517182),(98,16617236416925606785221221818539524102),(101,16174530623),(102,39881505278414247663935847054669373482),(105,648586521364127759),(108,10478165006266375741451),(109,1053955572838252627),(110,581900130484441677369288286342),(112,123709554401361),(113,968372336846889098),(117,18777536205649432948052211607441383438),(118,38689426536200734379425806),(119,188030850195478),(120,1121528812326338590),(123,37783396483983087855968273),(124,1080992568462647392),(127,1117025214444388520),(129,163424407602926079720237907974),(131,14351864145614343323654),(132,118477903405421912725274630),(134,83571004842008),(135,11745443995),(136,131957167767727),(137,14362787926),(138,15369773080),(139,313095338594718246235057469338108218032153),(141,783669220344184862),(142,16175153257),(144,8486322008206566809616),(145,510086308140224883695446114318),(146,13577312604388663763017),(148,12618009843415447429145),(151,15033679902),(152,1117015863091470364),(153,123159127793742),(155,8855148803289835233310),(156,9187491976283474485377),(157,46548366858543641076940822),(159,1031448017846607927),(160,109416642166234889975349290),(165,1117015867252867161),(167,932341340804661395),(169,11677450286),(173,1711452529185726547),(174,129208119845033),(179,8671005660219488985288),(180,86871687036958),(181,8855473083357954695207),(182,16107962497),(183,1288063580369010710),(184,1288063580369010702),(185,1288063580368977934),(186,41376420278256230879698658865208279087),(188,100064215965750),(198,136904768757981),(202,80273610948643),(206,9150666047630171045977),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,10551893428619366809617),(212,932356183070220359),(213,14905419600110310195234),(214,92918531571846),(216,194620672491619),(219,8596691704486682132559),(220,13208413748962376736809),(225,1080993118353481875),(227,1049465169229766826),(229,11275534360),(230,15704850538),(231,16175112400),(233,10551816859179364302865),(236,7302553858654636807934968194465862),(240,1085495067438309519),(248,19948973322278186973741062),(249,1342130966025822218),(252,195613266623577170262318374934),(253,128654538793098),(255,109415461452963107158966287),(257,31131869213123432016953358),(261,15302221992),(272,39879294322437406574149104038595362856),(277,38690090862199910749888537),(282,1540279456911474758),(284,12215279762),(286,38990809517446439962329105),(290,8486430115490425069607),(298,1116977929001156728),(306,1116980129165262968),(307,8892357580805170086086),(320,2028456387020017684960776139390982),(330,16644374645),(331,963853886832238615),(335,1585337444088873040),(336,12027664488512367419398),(337,18740121303150102636052497),(340,1085481323139809415),(345,1585337444088905816),(351,8296213649545568108534862725750798),(353,1026934528051200142),(354,1585337444088905808),(355,1540279456911376406),(356,8670996649171406602394),(359,1540278906820018198),(361,1540279456911474710),(363,1499264),(365,1504246261309063182),(366,1499199),(367,1504246261309030414),(368,1486246156249423882),(371,129207784620237),(372,14765629579),(375,14362951819),(376,1504246261309063238),(378,15033761888),(380,1859752),(385,596758131592524850674319843472),(387,1504245711217672206),(389,2007251),(390,544988887132012606),(395,576494839244439566),(396,1771099121151404851214),(397,576514084792107070),(398,563016479780880440),(399,4722645736836559159318),(400,108207531762086483552165926),(415,14161461427),(417,111833238917905952692355122),(419,963870386016215063),(420,12987084350772745043985),(421,15906717910),(423,1026937277300465809),(424,28992077886),(425,131949516464240),(426,14020088509751603503133),(428,28186771518),(430,69518842685763405895426071),(431,27918336062),(432,15436415078),(433,1013427576117592087),(434,11745288327),(437,12987084350772745011279),(440,28723642430),(443,1522263958689046546),(451,1508776250423607376),(453,136350046003230),(455,576494839244472334),(456,4722645732437975711782),(458,28455206974),(463,100957481266335730660638790),(465,7637740263871517638790),(466,29319845682389376764616718),(467,38690090862199362336251929),(468,576494839244472342),(469,1504253408134668358),(470,563013731606003741),(471,9150593954294085918775),(472,1085492868750647503),(473,576514084523606078),(474,4612194984016132833342),(475,4722848424659320815654),(476,1966263),(477,576514084792041534),(479,4464634545523806371902),(480,9150620988537844391975),(487,1288059732078313497),(489,123314123386405015691821122),(492,4722929496601989447742),(495,1040445325121503367),(496,4612194984014522073136),(499,4722848424659589251114),(501,1026940026482163865),(502,4722830383871055749134),(505,3481903),(506,132506722099345),(508,1121521666105114777),(509,11437373169657520111647),(510,128657021845651),(512,255041945181199821217651351566),(513,1117015867454570648),(514,4722722301327148498961),(515,12215189558),(518,871584748658467005222938746972),(521,1819518574713471015),(527,123314123386407213708361757),(529,871584749913088801013112774748),(531,8265069139324829949967),(532,16107503745),(536,106394622638968623977996375),(537,1585333595798102089),(538,10551974489564368805902),(539,1072128615400135867292757213198),(540,18740084387141758056841230),(541,12322861933837510909966),(543,1058471271187734682),(544,129758144512175),(546,12987084357369814777885),(547,4722929486155286560797),(548,4722929499350030319704),(549,4722875442959758254142),(550,10551893428620440625174),(553,4722762847470307754006),(554,1058445978661699723),(558,1917155),(559,1859799),(560,1288077325875011610),(561,4722762847470307696671),(570,9187564042676491460815),(571,3210102802481504575502),(576,1504313881341321230),(579,128106460790951),(581,12618036865013211848726),(588,11142342353119804121105),(590,2535600816102142132265419658395682),(591,13282160193960348811304),(592,10603716655),(593,13282196226605859799080),(594,132506655137993),(596,1053955572636999818),(599,4722848421910810181674),(600,1117021358502240355),(601,96218677239953),(602,1117024664621220008),(604,1026944424595816648),(614,1062978720112394410),(615,963886882651103374),(619,14765252683),(620,10551816859179364335633),(623,12618117929806504124441),(625,13429788193594314162220),(627,15906717917),(628,16108069068),(633,1932092074401251350),(637,576524529481269298),(638,132506990534801),(648,136350046101534),(652,199027308986435),(653,67133518578305132504567109716080394274),(654,3416435),(656,96218609991815),(657,14765711507),(658,112443752373287389384835154),(660,2007252),(672,136351656714294),(673,38689795655729793292558353),(675,132506654998697),(677,10603716663),(678,1630361895893024810),(684,563013732679901246),(686,23690477630),(687,128656686301331),(692,11437373169657520209951),(694,122408351372412926619615298),(695,123315045737123898500644930),(696,14499438098204019736582),(697,8634044613675988443274),(698,14647012050793696149510),(699,14315123789751604543522),(700,129207851409577),(701,14942159955973048975366),(702,15089733908562725388294),(703,15089887040847405711394),(704,15772016782),(705,129206576603334),(706,563003285104476189),(707,1053959974374555783),(708,3547439),(709,38689426653311919024750614),(710,14499591230488700059682),(712,1058471271858905303),(713,3481873),(714,3514641),(715,1771099121151404851217),(717,3350805),(718,4722834913862317752358),(719,1053968771675086944),(720,936862533691826311),(721,67707446668616718430363670),(722,123617129618052973334986786),(723,911196413097220814963944988702),(724,19948530537361227068293126),(725,3416349),(727,1914089222441812010),(728,3547421),(729,5608458770086332391440),(733,3514655),(734,4612172460519363960861),(735,14647165183078376472610),(736,8855446079355061403737),(737,262473513392650549699564290058),(738,14647165200672710262850),(739,1080987069696835665),(740,86870076432414),(744,14942313105852063088706),(746,123158994174106),(748,111834788980406327463247922),(750,9150593984536427307062),(753,1026944424327389391),(758,3547447),(761,3350841),(762,80273610948675),(765,1035908187906162790),(766,1080944184179867760),(767,100949475365906288218857546),(768,129207381909651),(774,13652112894997371207764),(777,3481935),(778,3514703),(780,3187027),(783,3383639),(784,131956429144110),(785,3449175),(787,3514711),(788,1116972981198831736),(791,100949106403997718168084494),(793,1053922586415644778),(796,8053899350),(798,3449191),(804,13208332681418425950255),(805,3416427),(807,3481963),(812,307042983687456028022492430370),(819,1288077325875011598),(821,1711498159119638644),(827,132506856325324),(831,125359426871496),(834,15302287528),(835,1053959974777675950),(854,1666400588180938805),(917,129206509420686),(922,1008924522420543584),(924,2040035),(926,125903880405126),(927,1008923428546789520),(935,14765670559),(1012,12322934001327489499206),(1013,125359158403281),(1016,3383583),(1018,9150621011629736509529),(1020,3449209),(1021,12322934001327489499150),(1024,14094540954),(1025,1884387),(1030,927820694585843793),(1031,3481959),(1035,129207381934287),(1036,71032804635589902595661994),(1038,3547423),(1039,129204361674894),(1042,114363101986887),(1043,14765605023),(1046,129206576603271),(1047,123615100178952994481725446),(1050,14094516383),(1051,3514721),(1053,3449143),(1055,1008886590141939808),(1056,594245071879327059109264850984),(1057,1026944424931369167),(1059,14430060691),(1060,68916704763853643288092819),(1061,14765670547),(1063,1085492869623087313),(1067,3383607),(1072,26599578080276728162492430),(1074,3209985700644520189966),(1075,819735405792378934),(1077,2892119),(1078,3416445),(1079,932341340804694166),(1081,113811198918815),(1082,8892389116998885998797),(1083,14362673238),(1084,14315123807345938333762),(1085,1376380),(1088,10671538318),(1089,32342566095828767451004966),(1090,15772016806),(1091,96217938968715),(1094,11946770591),(1095,3383631),(1097,29319698108434588064948238),(1099,1013424823445880910),(1102,16644833409),(1104,131951596937240),(1105,116009685147786),(1108,129204563075226),(1114,7932883658303880609855),(1115,1085491220020134095),(1116,136905372598473),(1117,1053929181136314398),(1119,129206710821018),(1120,1053940181017772170),(1121,1711436585461702748),(1122,8412728726839155613899),(1123,11745353867),(1124,13892968587),(1130,16175014089),(1137,132506990682257),(1139,3449203),(1141,118209245438111),(1142,1026944424662982860),(1143,132506990682319),(1144,1053957775351300234),(1145,118209245339783),(1146,208915598876764),(1148,68916704750315353595338895),(1149,1121521666642092236),(1152,6715263390866586460175),(1154,14764564507),(1158,113643749973274491781316633),(1162,8634085150470546735193),(1164,13356005721448725102666),(1165,113812742193233),(1166,15906717900),(1167,132506856521935),(1169,38689205292383034577305622),(1171,16174096465),(1174,36573216146140614382264334),(1175,108202698242195238399959087),(1176,1035951623716331725),(1179,15052993570294320398402),(1180,1855553423610380396),(1182,2170465435547780508135207559380998),(1183,100067236364351),(1187,8486466158589753508040),(1192,1612416766616059942),(1194,13208413754460270772294),(1196,14020088512500718198876),(1197,1080993118353481932),(1198,13023977838920633810992),(1200,576504186167091222),(1202,113643749955257346237980728),(1203,10551893428619366842385),(1205,16175169737),(1206,117570471175457090184601610),(1208,1116976278793887833),(1209,963853889651286044),(1211,1585329197751697487),(1212,8634040110076361064586),(1213,96218677207186),(1215,132506856325323),(1216,8412728728488490205391),(1222,132506923581645),(1226,13318999609771288756258),(1227,1116992771535577142),(1228,13872496542763753201720),(1231,100067303440523),(1232,100066967896210),(1233,6715398552734161813527),(1234,891425031574052344718489354278),(1235,1085492869623161041),(1236,16108069085),(1237,1080993118353596618),(1239,1666400589724794962),(1243,132506990731433),(1247,96218610016391),(1248,134705946730703),(1249,122406174417886809864421391),(1251,136904768684244),(1252,108207753123015370616922210),(1254,87421443268750),(1255,14765605011),(1257,14564368538),(1261,132506722246863),(1262,7748560350349530185866),(1266,1049465169229701254),(1267,127005338452137),(1270,15975159617400802197518),(1271,109416051325434550532440138),(1273,98416425255046),(1275,1080917243124654159),(1278,129207784562858),(1282,116009148244110),(1283,963870386486960267),(1285,117661301424274),(1286,963870386017198219),(1289,8486511180284925698087),(1290,16616688715103144019930474951534026758),(1292,129207784546474),(1293,711647911263723535),(1294,927828394320977935),(1297,12322888959833724805134),(1299,96218744242310),(1301,12617969311018801094687),(1302,13577366650333306880080),(1304,131957167767722),(1305,15302254760),(1307,1010267275345448851108805279782),(1308,8892380107599735521449),(1310,16175153384),(1311,510085402036187522577743298694),(1312,136905372598441),(1314,1085495068847775956),(1315,8634004066435935133834),(1316,1008906383766847551),(1318,1080963977804906559),(1320,7600878270131204579382),(1321,1035927977034801206),(1322,29319845722928921511976982),(1323,819750799357239312),(1325,1121528812259319953),(1326,100066833711167),(1327,129207784521903),(1328,1053969871657287846),(1329,113811198886023),(1330,1121524412534620214),(1331,14094065757),(1332,132506721837222),(1333,127007485976711),(1336,1612347497450889254),(1338,8892357587952868196564),(1340,1121528810111852713),(1342,113811198918795),(1344,8670987639219748421766),(1346,100066229223478),(1347,689133216292995161),(1351,5829855740962542395422),(1352,1117015867252736089),(1353,7896134288640320413774),(1354,7600842265527267221642),(1355,11745411211),(1357,932332544376094859),(1358,8892344068353730928655),(1359,128104850071694),(1360,64986219880867479893917830),(1361,968361341395034254),(1362,136905372811433),(1364,255044967790932805512935759894),(1365,14094123101),(1366,7600878300365559554063),(1368,2007261),(1369,1058471270650429582),(1371,927820696397815889),(1373,4722803379867558158358),(1375,1376284),(1376,11745214503),(1377,11744370703),(1379,1974501),(1383,14094123083),(1384,86867861291024),(1385,711630868967972894),(1386,1117019159747502185),(1387,1288108114348269599),(1391,16644374648),(1393,255044967790932804962105868305),(1399,16107503728),(1400,13208350699117684908079),(1404,100067236323391),(1408,8855473044873370263623),(1411,136347495702621),(1412,113256207982670),(1415,963853891463290969),(1417,1085497266461196440),(1418,8486186877131357364311),(1419,1080992567254687822),(1423,12281905238),(1424,132506856513705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2517968 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff455584490ef9 0x1dec1f2855b006e 0x604367876b02ea 0x46c16e81890ede) (w 0x2a6a01bc057014a 0x1dac01b8867003e 0xde052805705ba 0xdc049801f02f9)) (q (w 0x29416e80570ed6 0x29200fc0a502aa 0xb7400f805700d2 0x7c0b18000803f) (w 0x21ea00fc55b05ae 0xb5a01bcadf0ac2 0x15843ce4057913a 0x15a0bac035027b))) (q (q (w 0x12b40b342298a5e 0x5d41ab816793b6 0xee429a85330a5e 0x1e7c44b8166856b) (w 0x14cc2758037056a 0x14bc01a83b90a6a 0xad61ab81ce82cf 0xd2a0b3c1670451)) (q (w 0x5d4168cb130a6a 0x8a40c4818f0a5e 0xb443cf41758772 0x8a40c4818f02ea) (w 0x43a0b3c1670772 0x28e4522417584de 0xb46237820a8453 0x21d208dc11b02a5)))) (q (q (q (w 0x159422242d78512 0xb9613b844c85bb 0xdaa180c56b0691 0x224c00f43498ad6) (w 0xdae2b0890c8697 0x7a1b6c00b0951 0x2aa400f43a5874a 0xfde13b8438878f)) (q (w 0xa8a011c3570045 0x1594223427784ee 0x10e62b084488547 0x3120fcc27503f1) (w 0x9d415f40c584fa 0xa0613e8280857f 0x48a222c00b08a9 0x9cc0764123803e))) (q (q (w 0x2ee2b080ba81db 0x332224c56b0895 0x25429040cd8942 0x1136082848a8897) (w 0x10e222ac1910e29 0x1eba21cc42507ca 0x1584372855b022e 0x6240c88535022f)) (q (w 0xd40b3830f031e 0x12b4282448b80ae 0xa3c252848a8943 0x10b421585610fa2) (w 0x122e02b8035014e 0x269c56f84e70941 0x10b421587cd051e 0x15c01a80a70916))))) (q (q (q (q (w 0x6240c781168917 0x14cc0b3830f0322 0x15c01a81178a6a 0xc1c06c82e08943) (w 0x17142d586130c12 0xcd41e885b50b72 0x3d405c886102e6 0x1b8c28886c100da)) (q (w 0xadc0c781890322 0x1f5c58f867f0532 0x1f343c587cb0e06 0x122c25b85330942) (w 0xd42ad81670836 0x15443040d980ae 0x1b42ad82990172 0x59c29987d7163e))) (q (q (w 0x14440c786e301b2 0x64436080350312 0x15c01a811700ae 0x1b0c2b086c0806b) (w 0x15e069872280ab 0x25ca036c06f0d7d 0x2e61d98b0f0b0a 0x167201ac52f0069)) (q (w 0xc6a069c7b50b3e 0xc7a06cc3b3101a 0x1b5c3dd826101e6 0xfda07ac76f0e2a) (w 0x2c04d411781e6 0x172438a409b800e 0xade22487e082cf 0x2170c55d0845)))) (q (q (q (w 0x3cc0fc4335806a 0xf46213871483f3 0x108e38f80790f35 0x2c5a213c2990469) (w 0x122e27c84f50672 0xb4626482d109a1 0x1c6a250cb010f35 0x5ca252c775020a)) (q (w 0x51c4b6857b00ee 0x294425244a98292 0x2c416982351456 0x21ac21344c5846a) (w 0xcdc2b743498692 0x156219bc2b3053e 0x11d425c44278a2e 0x1bc113840088eb))) (q (q (w 0x12e626a8a2c8803 0x23b2264c1890a95 0xd437742d785ae 0xadc3dd44f584c2) (w 0x13d436242b78f3a 0x13e62c8845689eb 0x149e0ef81d708fd 0x13422aeca530eed)) (q (w 0x173c0f9456b88be 0xf60f3803c8b23 0x27ba2cec33b0765 0x16ae3dc87b70b3e) (w 0x1c7a2e4c97f0655 0xb4a2e5c6bf00d6 0x15943ef45cf8c4e 0xb964b682e48ba7)))))) (q (q (q (q (q (w 0x11de148806108ed 0x138424e823b0a35 0x126c2b6855109aa 0x1be41df853d03be) (w 0x107428b86f10dd2 0x239c04386890cf2 0x1bba24dc56706b2 0x154427080350b4a)) (q (w 0x1a2424d83e30ade 0x1bc437486f9010e 0x1c0a24dc5170ace 0x15640d8449d863a) (w 0x25941ac88e70c1a 0x18dc30c80870cf2 0xf541f1856d10f2 0x1074210849b093a))) (q (q (w 0x145c2b386f10df2 0x1c0a0d8c6f70e06 0x6c60c781b10152 0x19e44b285310df9) (w 0x1bd428b8567010e 0x13d418e86c507b6 0x1c7a0d8c7030362 0x1ed21dac723076a)) (q (w 0x3ec52a441d962a 0xf42a4449b87ae 0x12764ae82c4807b 0x9da270c26103f1) (w 0xf5416e427781e6 0x111e2b0844689eb 0x7fa244c4891005 0x7fe1ca83170c9e)))) (q (q (q (w 0xb5420d838705b5 0x16121c3c419082a 0x121c196451b8672 0x27940f045a5843e) (w 0x22142c08a5f004e 0x176e11688a88baf 0x171411883730a25 0x196432a8657020e)) (q (w 0x8040ee84ef09c6 0xe4415e80430032 0xd442c48a71042a 0xd7c28e8395101e) (w 0x8c622d84af05ee 0x5bc26f814502b5 0xdc4344881d0c4e 0x56e19a808706a2))) (q (q (w 0x1b3a086c10d077d 0x4340b7c4c9006a 0xfbc37186e10796 0x1412086c5310dba) (w 0x1a2429e848f0cd6 0x1b3c26480870cf2 0x43442783cb006a 0x1b942b086db07d2)) (q (w 0x1b9428b83ef0dc6 0x1b8a086c3ef0dc6 0xb942bb43738a2e 0x62411181ef0d8e) (w 0x1b2403783ed01da 0xd436786d90da2 0x154a172c1910d4a 0xb9436988b70836))))) (q (q (q (q (w 0x20741b9810d0d9a 0x1324043868906a2 0x1b7436f86e50ac2 0x1b3c371825b04be) (w 0x12a40b842e5806a 0x23bc2bb81ab0246 0x134c26e86c700c2 0x15443628189153e)) (q (w 0x96c1728a33147a 0x1b6436886c904be 0xd4440e83730db6 0x1b3c26480870d12) (w 0x1b7c3728561006a 0x134c27f41238dc6 0x14fc247855105cb 0x21c33c86890246))) (q (q (w 0x158401a86cf0992 0x48e37283730dc6 0x145c04384d31271 0x1b942b0845f0882) (w 0xdce29a86cf0992 0xb6c0f582d50ad5 0xd9c352806f01da 0x8c22b86d30662)) (q (w 0xe54309810d0db6 0x269c28040238992 0x8c20d854f09a6 0x158436d80870d12) (w 0x1b3c26486e30dca 0x1b8c1b986cd0a6a 0x48c37186e50a2e 0x8e298852d0dba)))) (q (q (q (w 0x2562091c151133d 0x1a2437284b901c2 0x43436f80870cba 0x1b74248856702de) (w 0x8c37086e30a62 0x4442a186cc81c3 0x14c422f86dd01c2 0x1b8c2b380350d9e)) (q (w 0x1b1a011c0230dc2 0x64435280230312 0x159437240238a5a 0x294186871481c3) (w 0x38436b40a58e42 0x43645f8a3e81c3 0x1ae43dc84010f21 0x171c3ac87b50ede))) (q (q (w 0x1b8407d877882a3 0x1d7c139877482df 0x1bc4d183c6861b 0xa6452b834b0676) (w 0x32c524830d030a 0x1f72186c035003e 0x1f6c3ef85610022 0x1f7a1b3c5d30f6e)) (q (w 0xda1b3c3670ac6 0x4f43cf4373835e 0x1b0c2b186be827b 0x8cc117893c878f) (w 0x94412781b50376 0x158c3bc424f8ab6 0x21ea1f4c0350efa 0x1f3a1f7c2f50aca))))))) (q (q (q (q (q (q (w 0x1c7a200c7c70ac6 0x8a22fc7230ac6 0x12e602c84a981e6 0x1f8c3ec82270405) (w 0x116c4d2420380d6 0x9642bf864709bf 0x1b840b587d504a2 0x66429582030ac6)) (q (w 0x754200853903da 0x5cc2db863d1076 0x12e41e3806b0ab6 0x62421483e908be) (w 0x5b41b3818f0322 0xd9a214c0a7006a 0x5cc2db883b049e 0x1f5a271c55b00d6))) (q (q (w 0xf0601a83c109be 0x13ac1e08b21006d 0x1ac0b985b70c7a 0x191c21482610ab6) (w 0xd9c0f682590afe 0x9760cc84e304ba 0xf063da85650fb1 0x10a412e80110325)) (q (w 0x97609680a302c6 0x443c685650f05 0x1e2c2b0878c89c7 0x1f3a271c42909c6) (w 0x15943d844ef8ac2 0x1f2c00885438f9e 0x138c214825d09de 0x190c11d858c84bb)))) (q (q (q (w 0x149c4d2825309df 0x14ac3da859f1426 0x66401a855b049e 0x20ec275836703da) (w 0x442a185390c7a 0x13bc4d2454f8852 0x2bc422d825303be 0x93c29587d9037a)) (q (w 0xd9c0f681990ab6 0x442a1853909d6 0x20ec2a785650852 0x1584371424f8c7a) (w 0x22740c783678dca 0x150e0c7802289df 0x138c12e824f09dd 0x156c03581730b6e))) (q (q (w 0x9762b286b8849f 0x138e44e8aa507dd 0x974361454f8852 0x97452d83ee84bb) (w 0x4402a45658266 0x10a4127854f0322 0xd40088540849f 0x5e60bc876e8a9f)) (q (w 0x22722a7c0350a9e 0x44c07985430a5a 0x10a42a7824f020a 0x44288424f806a) (w 0x153e12784290312 0x247c51f4567913a 0xfbc003800b0956 0x8140f5826d1342))))) (q (q (q (q (w 0x153c1278167030a 0x223401a84290ace 0x7ac2a7824f02ce 0x5e601a8178849f) (w 0x10a6030832d1439 0x153e3ec85630fa9 0x15922a0c0350a81 0x22740b3807900d6)) (q (w 0x6f403581168acb 0x6242a080550a22 0x138c127801109de 0x1f642b087d6822f) (w 0x4401b8b2109df 0x138c0c884e3022e 0xcae1ab832a822f 0x138e3ef85610fb9))) (q (q (w 0x93c01a84b907ed 0x45c22f816d07d2 0x93e08b816d0312 0x117a25cc1890e19) (w 0x153a2b0c3c700d6 0x158412781bd0a56 0x5b40c781910312 0x45e08b80a707d2)) (q (w 0x28c2127c0111141 0x15fc32389a508b2 0x18f412982510476 0x89411181eb1076) (w 0xc641fb85b70e8a 0x80c0de81730ac6 0x158422f854f01e6 0x45c2ad8401078e)))) (q (q (q (w 0x442958539049e 0x441f481910312 0x288c493892e8407 0x8963128613101e) (w 0x7ca127c0f30b2d 0xd5c09e82db0092 0x184c05384b70662 0x62428881730b72)) (q (w 0x80c01b41f38ab6 0x184c24084cc8633 0x69c1fb85b903d6 0x13bc02a8331037a) (w 0x238c280813d143a 0x45c2ad88ef136e 0x14440798319014e 0xf1e10183670a82))) (q (q (w 0x155c29b841b09f1 0x191c0f989a50a0e 0x88c2df857f0b9a 0x9643f287cb0e92) (w 0x138412783f704a6 0xd427781bd03f2 0xc6427581d5035e 0x45c05383c709a6)) (q (w 0x18f441d85b510da 0x3cc2ad81730b6e 0x80c1b385410a22 0x88c02485c283e7) (w 0xfdc12c87cb0e92 0x12dc0fc84e1049e 0x7a2024c0f3022e 0x6cc10380b50066)))))) (q (q (q (q (q (w 0x1c0c50a80b2816b 0x1434496803308d2 0x10440d6836f0062 0x9c40ac867f139e) (w 0x6bc116822f0466 0x16d428e80a703aa 0x156c0b985b90b26 0x44c1b3854101e6)) (q (w 0xb642bd4031806a 0x11a420983750ba2 0x9ec28788650a26 0x130c0184033832e) (w 0x2d413b82230066 0x116408980a10526 0x65c0dd848d0a62 0xb5414880490366))) (q (q (w 0xcc416d82df04f6 0x27c0f98547094e 0x754102803500aa 0x13941148383050a) (w 0x29c08b81af078e 0x164c2da851d0632 0x156c0b985b90c26 0xd9c2a0851101e6)) (q (w 0xc82018c30f0406 0x151c24784ef037a 0x4f431e835713b6 0x1ac0b980310b6e) (w 0x15042ad851101e6 0xc640c8805506ce 0x6241018117014e 0x8941634031831e)))) (q (q (q (w 0xd6c09940338532 0xc4035807904ba 0x288c4e081328093 0x12433385b90c26) (w 0xc40bc8331022e 0x1243a781668093 0xf0401880350226 0x2ac4294830b0a56)) (q (w 0x14b42a285030062 0x4cc2b280328093 0xa3c1c988170e9e 0x14ac1e082cb0fd6) (w 0xfe407080fb0796 0x1ce417384ff08de 0x14b40898549022e 0xc40bc80350092))) (q (q (w 0x12ac1f740338a06 0xc40b680310066 0xa5a018c031113a 0x14b408940338952) (w 0x27e0c783628093 0x94a050c1891139 0x6cc01380530bb6 0x29a44ed858103ee)) (q (w 0xcc2db883b147a 0x29c0c780a10a22 0x15042ad803102a6 0x29c2029c89d0322) (w 0x13bc24785b70c7a 0xd40e381f709c6 0x129c2ad803102a6 0x105a05ac0a700a6))))) (q (q (q (q (w 0x227426082d50cfe 0x139c20b40e186e6 0xc1c19882d50a02 0x2d4070847b047a) (w 0x16e430985b50c96 0x63c05085110066 0x22740c880550a82 0x2a7c03084ef095a)) (q (w 0x7dc271826f03d6 0xd405384a7038e 0x156c018815300a6 0x25fc27389ce8143) (w 0x112c1ab88ef0342 0x2a5c0fb80a1027a 0x14c25381e5038e 0x54c053889d006a))) (q (q (w 0x5ca029c55b0062 0x169428880610066 0xd41ab89db0312 0x29c44e818f0a82) (w 0x14c2ad803102a6 0x144401981a68143 0x15040c8818900aa 0x14c2ad889d031e)) (q (w 0xde01b80a1027a 0x14e0b6818908bd 0x152202ac52b006d 0xc24294836911aa) (w 0x71c28184ff0e7e 0x59c0c2887300aa 0x54c01a80530022 0x14e01b855b0062)))) (q (q (q (w 0x2a9405b873901b9 0xd40e380390a06 0x9c0298163006e 0xc40a9821d0436) (w 0x9e01b852b0ab6 0xdc01a852d0271 0x156c018815302da 0xfba013c0270073)) (q (w 0xc40a9802714f2 0xdc01c80110ab6 0x25c0b987208023 0x9e187801f00c2) (w 0x1b8c0a1880107d5 0x1f3408280f30f5a 0x9a018c0c901aa 0xc412985eb0b76))) (q (q (w 0x7c138822d13e6 0x6cc04b8721061e 0x254314815703c6 0x7143bd8a7d043a) (w 0x8e2013cadf0436 0x18a2018c007006a 0xde0138031148e 0x148c20d85550fc9)) (q (w 0x18418382990f5a 0x110416a84d30b02 0x1854344803714be 0x1f5c3ce8371010e) (w 0xc43148803004e 0x134c22040378022 0x18b4436855511e2 0x1eec58387e5081a)))))))) (q (q (q (q (q (q (q (w 0x152c0c281890302 0x8dc06a877b006e 0xc440180270c52 0xd44cf40318022) (w 0x5f2018c2710062 0x5740184037810a 0x25ea01cc1f715be 0x7dc01c80270136)) (q (w 0x156048826480a7 0x134029808104a9 0x1dea01cc03900aa 0x126a026c54b006a) (w 0xdbc1bf87ad160e 0x6043dd86e311e2 0xc3c01a877b0992 0x154314804d003e))) (q (q (w 0xe402680910116 0x23c406a888c809b 0xcec0c487ba80a7 0xdfc05c87ba8143) (w 0x28447881890302 0x1543ce86290d82 0x25c048808b010a 0x156008804d0072)) (q (w 0xdfc3d68105062d 0x23c400880350ef6 0x13403081570016 0x28601c80550e42) (w 0x1f6040807d0c51 0x1dec3d681050809 0x150a040c011006a 0xd43bd840501e6)))) (q (q (q (w 0x28403e86c10102 0x13402a87210f3a 0x24144b340818022 0x106c30985bb0876) (w 0xcec1dd839506e2 0x13403080810f76 0x1f4360879d0e42 0x1f600880550142)) (q (w 0x4143bd823704ad 0xafc381408181d2 0xe243f08493126e 0x123c289850f0a0a) (w 0xc8c241847d0496 0x1f2c3c580610522 0x13543f240a18e92 0xd341bd8848814f))) (q (q (w 0xc9c05387e104ce 0x3cc37187cd0142 0x239c31e85350ef6 0xb541b885bb06b2) (w 0x193c25e82f709a6 0x13422d84af072a 0x2043d685310fae 0x1c8404780950c52)) (q (w 0xe43ee821700aa 0x4403e802703d6 0x13402a8721062e 0xe3a01cc01100c2) (w 0xdc2026c01100f2 0xbdc1ec40558022 0x15f4305839f0756 0xbc416f804300ee))))) (q (q (q (q (w 0x1de00883710c2a 0x206090806f0489 0x1c82036c06d0f35 0x4414f40a1951e) (w 0x2d600882b2814f 0x14fa06ec0110a79 0x4427b40e18022 0x4ce0088554822f)) (q (w 0xb1209cc0110aa1 0x442a9413d8022 0x5b6008831682cf 0xc6a0bcc0111245) (w 0x4418f41ad8022 0x71600884628377 0xd42043c011010d 0x441ac41e38022))) (q (q (w 0x7a6008835e83cb 0xe9a0f9c0110729 0x441d441f98022 0x81e00883b28407) (w 0xeea111c011076d 0x441f342258022 0x9160088390847b 0x2582127c01107d9)) (q (w 0x4455d42558022 0x966008843084af 0xa12ec0110819 0x4407640038022) (w 0x33600880cc81db 0x12ba132c0110b15 0x4409d42678022 0x9de00884528277)))) (q (q (q (w 0x2e2142c0110b45 0x4406940b98022 0x36600880d881a7 0xb82149c01109f5) (w 0x4411542978022 0x3d600880f48457 0x122a14fc011066d 0x4424e42b38022)) (q (w 0xb2e0088386858b 0x7fa16cc0110b39 0x4411841ff8022 0x46008815a8463) (w 0x10ba0adc57905f1 0x279428185230e7e 0x21cc2988189033e 0x444259821b118e))) (q (q (w 0x23cc0fb815b1432 0x2324550415b806a 0x67e479809710de 0x23ac4d0899f00a5) (w 0x5540cf815b006a 0x7cc22d85ae82b7 0x7c3cb8799033f 0xb86283813885bf)) (q (w 0x29c217bc18f0065 0x18448d43098922 0xa8c228876e862f 0xc6637783cb0efa) (w 0x56c1418af90811 0x11441cc8335085e 0xbbc54a431b8632 0xb541c98381099e)))))) (q (q (q (q (q (w 0x1bc21283a50596 0x624358876f0676 0x7c1878751030a 0xcd4296806902aa) (w 0x100a18fc6ef0efa 0x40348af90312 0x223c26b82da8643 0xcec03780a70c56)) (q (w 0x6140c486b10ede 0x7c1e58751127e 0xc8c0ad80008647 0x618f83210636) (w 0x1ddc2138a3d0ef1 0x4e218dc48f0efa 0xc8627f831f89a6 0x444401815d080d))) (q (q (w 0x374247831b0642 0x265c04386790d12 0x1dec00083cb0efa 0xba4433431b8a5a) (w 0x51c08142e98a46 0x157426c850f0292 0x123c0c482d70e1a 0x16ec473877901ba)) (q (w 0x7941df82630cf2 0x265c18e808700aa 0xba435880130efa 0x23b41f880230322) (w 0xf2c3b987690e52 0xc6c0a983190dde 0x1dd4296877b0002 0xf2c22340138a62)))) (q (q (q (w 0x1df43bd80010dde 0x4e29680130ede 0xd8a011c4490ef1 0x80c25c410387fe) (w 0xb4c1b78415028a 0x189c3b988fb085a 0x44c1e5800100aa 0xa8c3b742638026)) (q (w 0x1bbc1e5826305af 0xb5a131c0010efa 0x40c3be86ef0796 0x40e000801304c6) (w 0xa8a131c013013d 0x43be86ef0796 0x1b3a16bca850003 0x98c081877b0022))) (q (q (w 0x44c3be80010ede 0x63c16b870d0026 0x29a000c0010ede 0x184c0f940118c56) (w 0x247418283288027 0xd6c1fa84fd090e 0x93a044c089043e 0xdac3dd410380d6)) (q (w 0x145c0fc42638dae 0x1dac011876e83f3 0xb5e47381e48047 0x1ae2174ca930f21) (w 0x13cc02a43058b66 0xc6e50388868633 0x21ec55f83ad05e9 0x2a4410f81c9052a))))) (q (q (q (q (w 0x25c0c489cd0a56 0xd418d8a6b0746 0x6041b681268643 0xd410f81d11102) (w 0x2c82191c5810642 0xc9e5638a3302ba 0x1b9435280f70d89 0x187c169812902de)) (q (w 0x44c05c82590c56 0x1ef40fc86d681ef 0x2a44478836f01ee 0xd408981890b8e) (w 0x1f413780690302 0xc6c295815d13ce 0x14a03ec085006a 0xac40a68a61042e))) (q (q (w 0xa1c236873d0222 0xc8403e8a3305f2 0xc9c04880350636 0x23c207bc32300fb) (w 0xd44d0414d867e 0x16a402e815e82bb 0xa6c16d80650502 0xb541ba85b1111e)) (q (w 0x126c31a862b02f2 0x109416e833b0006 0x1abc07d83d704ae 0x61436687590dda) (w 0xd43a88af90992 0x1c943ad876702aa 0x54c08d87570ea6 0x152202ec16301ee)))) (q (q (q (w 0x1dca032c47108da 0x113c4a3411b8992 0x116c25d82d50822 0xdbc3e487c509aa) (w 0x1e5416982b512b6 0x7a413286230c96 0x1b6c07d887b03ca 0x46c03283cb07fe)) (q (w 0x14bc1b081130ee6 0xa1c235852b0a5a 0x4520afc28b035e 0x58e0af87cd07b6) (w 0x1f340b1822b0229 0x6bc0af829502be 0xd8409f8998822b 0x1fe408a87a50a62))) (q (q (w 0x1f340d7829503ca 0xd43b9411582be 0x2b1c3e44115822a 0xd408d4115822a) (w 0x13540cf4115822a 0x17fc4ad87948237 0xa2c23582d105aa 0x7cc30981150f66)) (q (w 0x19209fc7c9035e 0x4543d982070796 0xce44a3879480cb 0x1f1422d891905aa) (w 0x1ecc14387c9027e 0x21dc1b0887b022a 0xcc40d781e90c96 0x14b40328331039e))))))) (q (q (q (q (q (q (w 0x110c47a40658a56 0xa540f483bf10da 0x1f243e681af10f6 0x4543d98331039e) (w 0x4fe03281af06c2 0x14c40a582a30df5 0x21ec08a87b3027e 0x1bea032c065035e)) (q (w 0x21ec08a87b30b0a 0x209a032c1af00ca 0x11040ad831b05e6 0x2974139875d085e) (w 0x6bc23580350ee6 0x454237828d0516 0x196032801f061e 0x9c2081c2270205))) (q (q (w 0x9404689f30342 0xbc22b408d81a2 0x4560fd89a0805f 0x103c015800514c6) (w 0xb4012872b065e 0x9601a80d10256 0xb638e81d30d79 0x92028c0510fc9)) (q (w 0x178c0174025878a 0x2aca017c06506f2 0x87c08a412b80ca 0x49c049802b141a) (w 0x103c01280d1006a 0xe8c460402b85d6 0x344176840f01c6 0xbac0158025023e)))) (q (q (q (w 0xb0c015c0250302 0x236012808d00ca 0x940bd802b065d 0xc640894025811a) (w 0x7c01282910786 0xd41b780e9061e 0xae0de8222804b 0x23643385fb0c66)) (q (w 0xbd445a83e50455 0x2414a840715be 0x1940e5800f001a 0x78c04089ec801b) (w 0x1941474081848a 0x38e032843e8127 0x178a08ac06511f1 0x19440c412780ca))) (q (q (w 0x52e03288fa827f 0x22007c065001d 0x1941fc400980ca 0x58e03282c282bf) (w 0x29d20bcc0650d09 0x194421417b80ca 0x72e03283b0835f 0x82a0e7c0651465)) (q (w 0x19416441d380ca 0x85e03288c48417 0xd3a12bc0650cfd 0x194114425980ca) (w 0x99603284748453 0x942032c0651301 0x56c08980fb1582 0xd43b781e51076))))) (q (q (q (q (w 0x7c04b81810dae 0x228c0be4281861e 0xa04463815511e2 0x167c0754287843e) (w 0x14c0f580f70f6a 0x1ee407c815b0226 0x61435c80350f6e 0x5dc03082810f22)) (q (w 0xa1c0458091107e 0x22e55281ce80a7 0x14c0ad80f70a6e 0x48c06d4053806a) (w 0x90c12381551106 0x2463c8876f0f6e 0xdbc0aa812311e1 0x1e4414c80910632))) (q (q (w 0x7ac07c819e8123 0xc3c439801f154a 0x1edc29587b50122 0xebc0ad811301f6) (w 0xd43b781cf00a6 0x382029c1810dae 0x5cc28b80d30492 0x2a7c2dd87f900c2)) (q (w 0x3fc02a81e5091e 0x1dbc2a587bd147a 0x1eec01a80530e2a 0x2c840e7408b8116) (w 0x1cd4089408b8116 0x46a048c76f0cce 0x244030821d03d6 0x1ef42ac80550b76)))) (q (q (q (w 0x14c38a876f0a96 0x1ed43db808b0f72 0x14ac3dd4091806a 0x14c2a587b7084e) (w 0x2443dc80350ede 0x3ba045c08b0f7a 0x26ba048c781020a 0x239c069c27d04fe)) (q (w 0x41418c40db83ca 0x3ae13a827d04f2 0x3ae07585310f01 0x8d41ea81830f05) (w 0x7e433886d10c4e 0x1e2c3c0878d01a6 0x9f413c852b0a62 0x140a069c0eb0e1e))) (q (q (w 0x34c12081f7038e 0x1dfc00982f081d7 0x200c13d82790bae 0x34c12080eb0662) (w 0x120c40781f28027 0x9e40098753037a 0x4e069878504fe 0x184c2418ac3060d)) (q (w 0x9e40f281f30c7a 0x2b8a075c27f04f6 0x1acc36880fb07ae 0x12cc0c087810f06) (w 0x1d4c0ad84c903ee 0x4c00f854b04e6 0x126a009c0d30f0a 0x1e3436886f1084a)))))) (q (q (q (q (q (w 0x56c0c087830f02 0x3e613e854b0992 0x3ae069878501d6 0x11f425d848f05c9) (w 0x7940f9863d0c9e 0x9ec13c80eb003e 0x1e14009878704fe 0x9cc01540eb81a6)) (q (w 0x4c3c380eb0ea6 0x4e13c80d30f0a 0xae13f82790c91 0x18f4015852b0f09) (w 0x9cc06d81e50f16 0x3ba015c7530f1a 0x144c3c5824b0a5a 0x18f447389550906))) (q (q (w 0x9fc13c81e50c46 0x7c009878904fa 0x1c3a069c785061e 0x146206dc091030e) (w 0x6cc03084ed103e 0x11f4241830705e2 0x7cc31e86130c9e 0x9fc13d827903ca)) (q (w 0x4c3c487850056 0xaa069c0d30efe 0x34e06980eb81f2 0x17d207cc0eb00a9) (w 0x7dc45483df02b2 0x193c48c878c81ff 0x9ec07f878703e6 0x3ac009878904fe)))) (q (q (q (w 0x144a07fc02b01a6 0x9fc07f822d05ae 0x53a075c0eb04fa 0x244077870f01d2) (w 0x14c407c86270056 0x36a015c0d301d6 0x1e0c19e86b30a62 0xac3bf87e905e2)) (q (w 0x4c3c4827b04f2 0x3e4313861501a6 0x4c01a87688027 0xbac041882c8027) (w 0x1fc0be402b92b6 0x223c008407f823e 0x714089401185b6 0x44a041c2910556))) (q (q (w 0xaec06e40918a62 0x271a069c49708fa 0x7dc39f8739027e 0xc3c55284ab1482) (w 0x32c0c48185003e 0xd402e853681b7 0x32c06d815b040a 0x9cc20340db839e)) (q (w 0xd4065853700ba 0x1b3413986ce81d7 0x14ac07540ef95f2 0x2be408983d7061a) (w 0x36c07781891492 0x32075c0cb006a 0x36c0c48af90a5a 0x3607580cb006a))))) (q (q (q (q (w 0x1bb43b384390ec9 0x1df421c86ee81d7 0x3ae07582730ef6 0x1bc2ea82d50021) (w 0x2c844db805d09ca 0x2be408983d7061a 0x29240c28a570676 0x554077801f0312)) (q (w 0x32c01a80db001a 0x3429680ea801b 0x36c0c48a4901de 0x1dea006c0350196) (w 0xb1424785490872 0x1bbc16584250616 0x1bc11380010efa 0x18840aa801f04e6))) (q (q (w 0xc3c2e380ef149a 0x61452b800d003e 0xd449f81891492 0x32c0ad83348197) (w 0x24541a487d281b7 0xd2437e40eb803e 0x6da077c01f0b7a 0xf2c4b98549084a)) (q (w 0x7c07584d501de 0x1704250834a81d7 0x3be00f830f0d7e 0x3ac3ec8b0f0691) (w 0x3dc294853701de 0xdbc1be8a0500c2 0xc3c02988f112f2 0x614089800d003e)))) (q (q (q (w 0xc6c0aa81890302 0x7e06d8335006a 0x4442c0807d1005 0x36c19a800d003e) (w 0x10743d3400d8196 0x36419d8304803f 0x152029c00d0172 0x340f1407d801a)) (q (w 0x36e00680868197 0x81a075c3d7014d 0x170400140ef801a 0xe3dc83a102de) (w 0x288c0b781830b8d 0xec55140f98f36 0x1de201dc0610846 0x340dd40ff806a))) (q (q (w 0x9dc1898206827f 0x342c2414f801a 0x5ac32184de82df 0x147c295858d0faa) (w 0x4cc0b387e109ba 0x1d1457781d50152 0x54c04386890f8e 0x7cc40787db0fc6)) (q (w 0x21e0ab88bf001a 0x203c4d282bf0c8d 0x1540f980a90b76 0x1840d987d508b6) (w 0x87410d89e70e02 0x1c7c57781d504d6 0x1d143f1808710de 0x106c003800b13e6))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c11b87791096 0x4c06a8157117e 0xec0764087801a 0x444518815303d6) (w 0x1c29887d51006 0x21c47882370ef2 0x340ab80d50016 0x2c0c2810c8077)) (q (w 0x199a086c0d5000e 0x16ec086871f0846 0x7dc086c15300aa 0x2c47882370ef2) (w 0x5ce006815701aa 0x1c7c211810502d9 0x340ab810c82ef 0x4342bc84ca821b))) (q (q (w 0x200457784e902e6 0x2c47882370ef2 0x5da086c15701aa 0x21c0864173801a) (w 0x1b201dc03b0f56 0x1840958423030a 0x1f54297877901da 0x7ac454852b02a6)) (q (w 0x340ab803b04e2 0x88c12582ce80db 0x2b5c0b14087801a 0x21c250886f0e3e) (w 0x1eac1b780d10a26 0x147416a88470832 0x7a413385bb0c4e 0x14ac3ea845b00aa)))) (q (q (q (w 0x1f6c1dc88c10ef2 0x9c40f5800b00da 0x1b600681570076 0xf2c29580650339) (w 0xdbc1be840b1456 0x21bc1fe40658f56 0x102c0b1410d81a2 0x1ee40ce80a682ef)) (q (w 0x187c19881270c56 0x14ac1538065065a 0x9c40f5823d0faa 0xb8c04980350ef2) (w 0x3541be837f05aa 0x1f6c068886f0e3e 0x340ab80610256 0x55c0308177082e))) (q (q (w 0x29e006816c80cb 0x1de4082806502d9 0x55c437871f006a 0x341bf87ab01a2) (w 0x26409583fc80cb 0x1940ab800b000e 0x6040c480028133 0x26408682eb006a)) (q (w 0xe1bf87ab02ae 0x4ac2c184770e3d 0xd43bc8687030a 0x55c12c87ab06de) (w 0xc032837f06fa 0x19600681e88007 0x106c03680a90fc1 0x343f180031096))))) (q (q (q (q (w 0x9c40f580cc8007 0x1e6c0ab85310a6a 0x41407f406d8006 0x1c7c12a806d0f56) (w 0x39a036c0030f36 0x22041ce809d02fe 0x1d3c005800701ae 0x35e0c4842e8133)) (q (w 0x1f8c3dc85c10545 0x1c0406b800d0856 0x200404c810b0232 0x55c001806d0e9e) (w 0x27740a9406d840a 0x55c001800b00da 0x72410f406d801a 0x5cc0b6815300c2))) (q (q (w 0x2bbc006871f020a 0x1de408282cf0942 0x1eac1b7871f0772 0x154313806d06fe) (w 0xc6204cc00d0006 0x3dc3ea84a101f2 0x2c003809d0772 0x18541bf87ab06de)) (q (w 0x2814030800300aa 0x614006809900da 0x1f6a001c03b0132 0x62c35f403b88b6) (w 0x1b600681ac80ab 0x84204cc00d0425 0x3410740d7801a 0x3de006821481cf)))) (q (q (q (w 0x94207cc00d02e1 0x3412640ff801a 0x43600682528217 0xc72093c0131279) (w 0x340f2416d801a 0x5ce00681f282e3 0x15ea0bbc0130ae9 0x4c2be41838026)) (q (w 0x6b60098936830f 0x15c2083c013020d 0x3410141b78026 0x71600689668377) (w 0x7c20a9c00d02a5 0x3411141e38026 0x7a6006822483cb 0x15b20f8c013105d))) (q (q (w 0x3405441f38026 0x7e6009856e8153 0x270a101c00d07c1 0x4c4b642078026) (w 0x846006823c841f 0x107a109c00d0489 0x3415142158026 0x89600684488447)) (q (w 0xafa0d3c00d034d 0x3405d42278026 0x8d600983d28177 0x4ea11bc00d04cd) (w 0x3413b413b801a 0x2e600680b8847b 0xa4a06cc00d01b1 0x3415b4241801a)))))) (q (q (q (q (q (w 0x91600682968487 0x3d2115c00d0455 0x4c14f40f5801a 0x93600684d8848f) (w 0x6c2128c00d0769 0x3416c41b1801a 0x7fe00681fe84a7 0x8c212cc00d0a35)) (q (w 0x132118c013001a 0x3403b404d801a 0x3421340138026 0x236006808c80ef) (w 0x46a040c00d0101 0x3418c411b801a 0x67e006819e84cf 0x8a016c00d0059))) (q (q (w 0x23c2fe400d801a 0x23e01a809e8047 0x1ac204fc3310405 0x80e3bc876f0602) (w 0x7a2139c2ed02c5 0x2c4d042758662 0x9ce01a8273009e 0x1c54373816f0e45)) (q (w 0x9ce0ac827284ef 0x2a0213cc1050375 0x9cc0d282730c02 0x1bc00841a5939e) (w 0x1f428485ce8023 0x98407d822b027e 0xae417d80c480df 0x1b401f8019027f)))) (q (q (q (w 0x18ac21a846101d6 0x3ec16985bb01b6 0x29a075c07d0c4e 0x984369414f829e) (w 0x41c2bb42618f3a 0x8c6118819e84f7 0x8aa084c1b70211 0x81c0d5422b8a2e)) (q (w 0x9fe28a813884fb 0x1c020dbc1b70c05 0x3fa0d8c7050362 0x109405d428181d2) (w 0x86610c81528177 0x1a2428b842502cd 0x1f743ef86ff01b6 0x62c35e42878a5a))) (q (q (w 0xa1c13c87a88517 0xd43bb81810e3a 0x59e11f816684f3 0x16b211fc3410515) (w 0x7040b083fb1076 0x15fc3e986bd00b6 0x754295818b04d2 0x1d0411780df039a)) (q (w 0x4b401a87770f86 0x1f7437f85f30b36 0x199c00b810c80b7 0x70608287f110ae) (w 0x4340eb816704d1 0xa2a0b3c1050ad2 0x20ec0b3406780ce 0x1a2403386670b6e))))) (q (q (q (q (w 0x51c0f8805b0382 0x1d041e683d50dfe 0x1c7409680350eee 0xa1c3ef87a90302) (w 0x61a02dc5f304f2 0xb1c01f83750032 0x207430f86671456 0x41405a86350c56)) (q (w 0xd43bb874100b6 0xa1c3d481810e3a 0xf54036405b84f2 0x4ca05ac2870f52) (w 0x8bc06f816105fe 0x41c2cc85ef02ce 0x17b4436866700ce 0x18d4316881d0b62))) (q (q (w 0xf3411a823f027a 0x1bfc0a4814700da 0x1f0c3a0805b016a 0x1c7409680350eee) (w 0xa1c3ef87a90302 0x109437f405b84f2 0x245202dc7df00b6 0xf943ee843d0a5a)) (q (w 0x1c72033c05b0dbe 0x8f409d80eb02aa 0x3ec03387c30e82 0xd43bb805b0dbe) (w 0x1f7a033c52d0f52 0x19c3ee83e50446 0x16e02d86df0dfe 0x5e00b801903c9)))) (q (q (q (w 0x2d60228047046d 0x37e0ed81d701cd 0x4fa073c58102a5 0x1b407787930e5e) (w 0x29c01f8019029e 0x1f431382d30376 0xc5448c4019847a 0x19e03387b6807f)) (q (w 0x3ba075ca5f02a5 0x65c07b40fb868a 0x177400641078332 0x4b610e8152801b) (w 0x8a099c20f0aed 0x108409e4023812a 0xf74123413f8666 0x51e09f8433035a))) (q (q (w 0x53e0dd81450275 0x5140954161820a 0x65e0e5832c82cf 0x6b61ab897f0655) (w 0x1b3a045c08b02a5 0xf540a741c18316 0x29c18b80ee829f 0x16c3db40838106)) (q (w 0x25dc180807a80b7 0x5dc0c3858f03f2 0x5de16a821080f7 0xa8207dc3e301f5) (w 0x41408080fd036e 0x8cc1178126836f 0x20ec053810d00ea 0x60c2c841cd82e2))))))) (q (q (q (q (q (q (w 0x3b4127804503fa 0x11607e810102ca 0x1cc07c80470ff5 0x1ce20d81e8808f) (w 0x7563cb83430f39 0x25c20ebc5310fe9 0x8aa077c0ef02de 0x28636387210142)) (q (w 0x14e06c805305d1 0x144c1b78acf046d 0x9da0edc17111ce 0x7a60c586a90676) (w 0x1a9c09882530de5 0x25c4212825c8263 0x2a42098c0d90262 0xf6c03741d783ae))) (q (q (w 0x1244569825083e3 0x1c6c390871d0e22 0x22e4132421d8e3e 0x7dc0a9422386ae) (w 0x25604a815283ef 0x2720e8c1d102a5 0x86c0a9409d840a 0x87e10f81528437)) (q (w 0x54a0fdc20503f5 0x2140a941f583ea 0x25e04b8152810b 0xff20e4c1c902a5) (w 0x267c0a9422b840a 0x8f64378152846b 0x54a11fc36502a5 0x2a7c0a942478b42)))) (q (q (q (w 0x73e0e7815284a3 0x54a129c52102a5 0x814460410f821e 0x71e0e3815284bb) (w 0x54a02fc20500bd 0x1a40a942659152 0x9a6220815280d3 0x54a13cc2050abd)) (q (w 0x5d40a9428793ce 0xa2e225815282eb 0x54a146c9bf02a5 0x8140a841118222) (w 0xc6018815282a3 0x54a01cc03902a5 0xdc0a94027804e 0x8165138152806f))) (q (q (w 0x54a044c08902a5 0x56c0a9428f8746 0x48e091815282b7 0x692011c02302a5) (w 0x200c175802b1356 0x54e0de810c8057 0x128a01dc03b0fa9 0x254428141a5932a)) (q (w 0x65e0e581970522 0xa619881770051 0x1b720bbc4dd1081 0x72e36986a50c5e) (w 0x3aa088c8030221 0x852075c2eb1006 0x8564bb8315044e 0xcbc42380950341))))) (q (q (q (q (w 0x8dc4aa82d50522 0x7ac0b9880f08b6 0x135405d429383ea 0x1f9205dc2930fb2) (w 0x1c8a149c7d70236 0x13d41ea877d02c2 0x18ac14980bb0226 0x88205dc1eb01b6)) (q (w 0x8bc26d84dd01a6 0x67c1a982dd0372 0x1f843f1803b0bb2 0x6c405d87790faa) (w 0x19e4315805b0116 0x239c0b9880f01b6 0x85205dc1eb02e2 0x119c3be87230e9a))) (q (q (w 0x46c0a0823712aa 0x36c315845b033e 0x193c40780cb103a 0x1e5a07dc0fb02e6) (w 0x3ec0a0c7d904b2 0x8dc188822681f7 0x1f8c01d814702de 0x1d143e3879b0e3e)) (q (w 0x36c31580fb0ef2 0x1f8207dc0cb103a 0x22c0d880fb0526 0x2ee05d81eb00b6) (w 0x51e18481b30435 0x9c0a380770fb1 0xc011812c804f 0x8e0b9880f004e)))) (q (q (q (w 0x29c05e80b503c5 0x7f410c806101f2 0x169c15981b3003a 0x116c248830912aa) (w 0x32c40e80db0cba 0x3ec0a08173101e 0xd541ee8176803b 0x10cc16e81b9045e)) (q (w 0xec2ec8353027e 0x1de43cd87d50fc6 0x36c344862b003a 0x5c44738173101e) (w 0x1f845838976803b 0x8c0d8801d0f3a 0x36c315805b0116 0x58a00ec1110176))) (q (q (w 0x1184333814500c2 0x84408d82d50efa 0xcc40ff40238226 0x129437e84d502de) (w 0x32c40e80230fb2 0x444045805b025e 0x8e00e852d0226 0x1f8c2fe802902dd)) (q (w 0x8c38080030faa 0x9cc088808b00b6 0x199c030812c8047 0xf5c0e08202804f) (w 0x1df437782dd084a 0x44c01181eb004e 0x207406d862b0a5a 0x4bc088808b0196)))))) (q (q (q (q (q (w 0x62c3724023803a 0x3e41e7802780ae 0x8dc16a8417028a 0x1f644bb845b0836) (w 0x36c315877d0f3e 0xa60f580cb103a 0x46c3cb82590df9 0xa60f580290177)) (q (w 0xc440c584350dc1 0x1c0411b816f0b8e 0x1de43cd87e30076 0x32c40e81eb0052) (w 0x4bc088808b00b6 0x83c33a40298046 0x5141b781bb0a4a 0x8dc16a84170822))) (q (q (w 0x11c22d841b071a 0x1e7c3ec822512ee 0x36c315877d0e9a 0x5cc30980cb103a) (w 0xee05d817111ce 0x11e13882350299 0x1df43cf80f3004d 0x1ee07e807a804f)) (q (w 0x2ee00a86ef0df2 0x9643b5879300f5 0x1bf200ac0150176 0x54092834502de) (w 0xec0cc804109aa 0x5606d865d0c56 0x71401dc0550dc1 0x543bc879b01e6)))) (q (q (q (w 0x51407c81bb004e 0x22c0118029008e 0x32c40e812f00b6 0x5600e85390222) (w 0x144a00ec11b0e45 0x3f405f80c10aba 0x1df427a86ee8047 0xd400a40278ef6)) (q (w 0x64c08a8250802b 0x73c0448a3d0a6e 0xa60fb8015040a 0xcb420a833100e5) (w 0x24c29b82ad06f2 0x254154816305c6 0x1e72014c0150052 0xf5439087d7089a))) (q (q (w 0x10608984c50bba 0x15743be89970a19 0x4c40108a8680ab 0x394129823f01b2) (w 0xde40d08009051a 0x18ac313804106fe 0x23c41b780db00fa 0x7dc0fa808b0052)) (q (w 0x12c43eb400984de 0xa60ba82708043 0x268404d80b70a05 0xa4136804181ce) (w 0x2400a8029838e 0x71c0f0407381d6 0x9c406a812d0832 0x5408789a1008e))))) (q (q (q (q (w 0xa2004c0730012 0xa600a81f701d6 0xa4039caa5039d 0x2601a80150012) (w 0x563ba811b0ef9 0x83c0db864103b1 0x1ee58b82de8053 0x14da044c45b1391)) (q (w 0x24e01a800902b6 0x193c48a854d003d 0x273408981730276 0x56c096828f03d6) (w 0xb5407480eb04e6 0x55411e809702c6 0x9d412340978012 0x9420a841b012e))) (q (q (w 0x960048155047a 0x10bc518873f1481 0x21419f841502f2 0x39c132880305ce) (w 0x554049815b03ee 0x6040e540858012 0xdc03080690252 0x23c41b6836f140a)) (q (w 0x44c0238123040a 0x1f4313861502aa 0x94042800902b6 0x56c01280850b0e) (w 0x22a012c00902aa 0xdbc043403781d6 0x48c0f581db11e2 0x1dbc0aa80470b3e)))) (q (q (q (w 0x44c3c882990f6e 0x56c03e86270f6a 0x940048037010a 0x9601e81428013) (w 0x26049852f0011 0x3a405480a70e45 0xcb41e480610072 0x106c0d78257054a)) (q (w 0xdfc4238523042e 0xde10285370012 0x1c8c01ec033014d 0x106c47a818f0efa) (w 0xcfc06d84150d12 0xc4096827100c2 0x1052018c009006e 0xab4196802f035e))) (q (q (w 0x25429b8163042e 0x812018c0090062 0x26a201bc1f70ae6 0x148c007842b0452) (w 0x11c4d08a1904d2 0x2429b8235006e 0x73a01bc0311006 0x18401e404784a6)) (q (w 0x2410e8047031e 0x5c4473836f00aa 0x8d44d081f711e2 0xf601b80070062) (w 0x5ec12b84e712d5 0x23c41bc83bd007a 0x268411a81f712f2 0x240188037000e)))))))) (q (q (q (q (q (q (w 0xde0e389da8063 0x7638d801d0e39 0x563bb80150ef1 0xfc4156802f0791) (w 0x3a423080330226 0xbe03e85bb0376 0x1aea00ec01d0e3d 0x15c35f86bd0236)) (q (w 0x43c1378030807b 0x1dc3bc40318062 0x11e3bd87770efa 0x4440e380370081) (w 0x212a01bc00903ee 0x8140c68529072e 0x73c14582510a92 0x740a580a700c2))) (q (q (w 0x14b404789310446 0xf2020c1eb0012 0x64417b80a7034e 0x1cc00e801500f6) (w 0x7ac020807d0b76 0xde01b80310012 0x105410d89e50319 0x26841388007067e)) (q (w 0xde0188009006e 0x7400a80330375 0x7ac0fb818f00e6 0xdc0a280310012) (w 0x22018c037021e 0x2601a80310312 0x199c0e48061043d 0x16ec097804703a6)))) (q (q (q (w 0x24298811300fa 0x1dc391403184ca 0x18401c80a70e3a 0x74c02c81c9043e) (w 0x994019c531031e 0xde01880090006 0x123416682510969 0x7441578095065a)) (q (w 0x2422e8037040a 0x14c44bc403784ca 0x99401b81f50012 0xc40198002806f) (w 0x9c4004803704ca 0x3c4d0403184d6 0xc60188009050e 0xc40048b2103a5))) (q (q (w 0x9c3b7403183ee 0xce242832c804f 0x5e201bc03104e1 0xc40048037050e) (w 0xc201bc26f0063 0x242998037021e 0x172018c0090a56 0x26004803102b6)) (q (w 0x4dc0b584990241 0xfcc50e808101ee 0x9cc12e403182e6 0xde00482390056) (w 0x2c0fd88030385 0x2c2201bc009006e 0xe612280ef13ee 0x1ed43b783d101d9))))) (q (q (q (q (w 0x6440d8818b0072 0xdc0f580310012 0xba400c40378012 0x44c02c828504aa) (w 0x644097818b0a5a 0x7ac004802b0062 0x9cc0fd4019806e 0x25e2015c0090032)) (q (w 0xb54296827905de 0x1f4c3ec84d5097e 0x1ec066807901da 0x740b9864f0056) (w 0x7ac01b8019002a 0xae05580198012 0x3d4461897100d9 0x64406d868900b6))) (q (q (w 0x8ac425841b0316 0x240b888e70bb2 0x9c44d0802b045a 0x40c36040318032) (w 0x2bc201bc7210fae 0xe63ec87df15aa 0xdc01c8a670151 0x8b402385d90062)) (q (w 0x644d082710456 0x5c44738173101e 0x54a015c0090056 0x14b43be87d900b2) (w 0x2aac018c0031186 0x1a240c5819100ce 0x8ac0b8883b01b6 0x960af8024806f)))) (q (q (q (w 0x9401880590059 0x200420d8ab10a5a 0x1a2403e85bb1096 0x240b8883b01b6) (w 0x3240678037000e 0x2684138822b045a 0x2400c802b0156 0x96106810c8033)) (q (w 0xae053804501f1 0x3fa016c1e70095 0x62c369826101e6 0x4ac018c079143a) (w 0x5c441d80ed00c2 0xc201bc009037a 0x7ac01584d105d6 0x240de80370332))) (q (q (w 0x20ec03e85bb096e 0x2bc059403782e2 0x1aec247816f015a 0x62c07087b50dfa) (w 0x3dc1ae8249031e 0x1f42ca80a701ae 0x5cc1f980db0cf2 0x1e409587968073)) (q (w 0x132a01ec00900c2 0xe40f58041863e 0x1f5c3ec8517007a 0x2406d8689006e) (w 0xcc400940379006 0x12dc24784790a06 0x4240a486ee8027 0x1ca407080dd026a)))))) (q (q (q (q (q (w 0x1ca40df8013017a 0x1dac05e80db0cf2 0x29c07c80e301ee 0x1df44cb877b0742) (w 0x5cc1f9807d0b76 0x1840958aac8027 0x1a2402081eb0026 0x1dd43be899701b6)) (q (w 0x14dc4018009006e 0x28456840138032 0x38c50e80a30316 0x1a2402081eb01da) (w 0x1c341c5872301b6 0x2429b80130e36 0x41c01540139006 0x5cc1f9807d0b76))) (q (q (w 0x8bc12d810a8057 0x7b409981cc806f 0x7940dc823103de 0x1d343e787df08b6) (w 0x6f401b8173101e 0x6aa01cc1711076 0x2bc40c181b908ca 0x4040f781ed08b6)) (q (w 0x41c076802b0046 0x5cc40783f3014e 0x20ec0de803711ce 0x8b412e403d82e2) (w 0x16c22d850f04e6 0x240b888e7035a 0x804397827c808b 0x6e4093819f0426)))) (q (q (q (w 0x7543c9845b0466 0x1d403c80450f32 0xe428b803d00c2 0x20ec0b9880f006e) (w 0x240de817111ce 0x7bc0c38a368073 0x3b4011810103ba 0x5c447380a7049e)) (q (w 0x5cc40781bd08fe 0x1e741fa86c0807b 0x123c01e807900d6 0x1d2401087dd08fe) (w 0x203c27581bd0072 0xdda010c00902e6 0xb0424f86410c32 0x5b40708241070a))) (q (q (w 0x19e40da82490496 0x38201cc51701b6 0x3dc093825f03ba 0x40401c80370132) (w 0x16ec05386670046 0xfcc06d867900fa 0x5c4473883b02e6 0x8e28b87d30f7e)) (q (w 0x1e5c35d835b0b91 0x8c030807900d6 0x2401087d70fb2 0xd6c412402189d6) (w 0x1374021827a8047 0x3b40cf8237002e 0x140c19880a4802f 0x1c4407f89db0a76))))) (q (w 0x5c093829d0036 0x143c01b848f0466 0x6f457881b90c92 0x1c8438e87231176) (w 0x1c1c38b871b0716 0x20ec0b9880f0042 0x86004817111ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14564114486),(1,16107331696),(4,46),(6,74962256262186367517638710),(7,1376403),(8,29319698112943136233086993),(9,9150643532928421970074),(10,8855491124149440921642),(11,1393942232877045037352374095678724989245472786),(12,1080990366621221018),(14,8855491124147830210590),(15,8486511197880870289497),(16,614091105900292552234269622327),(17,1085481319381712967),(18,93693780387187691868045327),(19,12987624843756629057590),(20,32702437332454480851705722888155690388986840408074),(21,3911173644627768238094),(22,71637451931767660541517966),(23,557135586304840608962486460442),(24,6288161057657012509044513158979599),(25,1049465720730673294),(26,183),(29,131948911722512),(30,21377026279407790010664968336357088540161852301326),(31,896306371543924375888534757391),(32,14020583966187914764404),(36,16711598166),(38,43433863667738),(40,1117015867252506713),(41,67707742032707877258141783),(42,111834788953382527454298166),(45,15705309290),(47,128657223147567),(49,968387730009702535),(50,416),(54,6510313560),(55,544983939262373913),(62,428),(63,968361341395017863),(65,571990866776062484439521026070),(68,108207753123015370616954983),(70,579425458335458254081504100399),(72,15503638614),(78,7600707155339020124207),(79,941321049181347888),(83,2080555022),(84,8389599324),(88,8486430102296889712670),(90,58830448975883),(92,117657945514064),(98,2028471242300489109506482273075206),(101,432),(105,113652235457531251960594505),(109,413),(111,1360118426701742121),(118,463901001343385614),(120,1121528812326338590),(123,1360112928808026126),(124,157232243359758),(127,1396146674501730326),(131,166029410197518),(134,1396146124410372118),(137,14362787926),(139,1657386792527724592),(142,16175153257),(147,264949393471234821048244518918),(152,106394622720067503742124129),(156,208915598835820),(158,193520556802128),(167,544988887064502294),(168,4868347825001918953385699486392367),(174,11409768594),(177,113813010727054),(179,129206508961819),(180,86871687036958),(183,68725986951197),(184,420),(185,424),(195,1841990940500246534),(202,80273610948643),(203,108207753141029769126404134),(206,9150666047630171045977),(208,94018043199622),(209,98416089710726),(210,2434166482744992814041768730624034),(212,932356183070220359),(213,14905419600110310195234),(214,1085496168157929614),(216,16644964380),(219,193140409412957761349448032266),(220,13208413748962376736809),(221,2080587798),(233,1401000),(235,1117015863091576921),(242,58830784872486),(244,8264852997882153394206),(248,66526292402201),(249,14942425704640249831496),(252,15053106169082507141192),(259,14942074387581001416719),(261,1058459725308936346),(277,128657021624367),(284,12215279762),(289,9150666047629634240600),(294,1288055334031802385),(295,463901001410535438),(302,1053940179675463727),(305,931005871208248034624132538424),(307,47834259308566),(313,1695883),(315,123155906166814),(316,128656686080047),(319,208923651973228),(320,1396198901371297830),(336,12027664488512367419398),(365,1504246261309063182),(368,1711436585126092851),(371,129207784620237),(384,1585329197751697425),(385,596758131592524850674319843472),(386,8264825971336050040848),(388,13208413754460539248678),(419,963870386016215063),(432,15436415078),(453,136350046003230),(471,9150593954294085918775),(505,3481903),(506,132506722099345),(509,11437373169657520111647),(515,12215189558),(532,7674737334260475486223),(539,1072128615400135867292757213198),(546,129204831379595),(554,86871150166046),(560,1288077325875011610),(580,1859783),(634,12987070844371909402653),(638,132506990534801),(657,14765711507),(659,1612345298024603689),(686,1053968768856514614),(708,3547439),(725,109416642166248092570746954),(733,3514655),(739,1080987069696835665),(741,8855148803294063091727),(746,123158994174106),(758,3547447),(778,3514703),(793,1053922586415644778),(796,8053899350),(798,3449191),(804,13208332681418425950255),(805,3416427),(807,3481963),(819,1288077325875011598),(827,132506856325324),(854,1666400588180938805),(935,14765670559),(1024,14094540954),(1025,1884387),(1031,3481959),(1038,3547423),(1050,14094516383),(1051,3514721),(1053,3449143),(1059,14430060691),(1085,1376380),(1117,1053929181136314398),(1139,3449203),(1152,6715263390866586460175),(1164,13356005721448725102666),(1222,132506923581645),(1227,1116992771535577142),(1232,100066967896210),(1234,891425031574052344718489354278),(1252,108207753123015370616922210),(1254,87421443268750),(1257,14564368538),(1273,98416425255046),(1278,129207784562858),(1282,116009148244110),(1285,117661301424274),(1289,8486511180284925698087),(1293,711647911263723535),(1294,927828394320977935),(1304,131957167767722),(1325,1121528812259319953),(1330,1121524412534620214),(1352,1117015867252736089),(1358,8892344068353730928655),(1361,968361341395034254),(1365,14094123101),(1366,7600878300365559554063),(1371,927820696397815889),(1400,13208350699117684908079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2517968 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2a409c82fd0189 0x6fc00d81e4806f 0x29c07c80b5006e 0x34c344807d0b76) (w 0x36c33c8173101e 0x1dbc0fc80a88037 0x1c455681ad030e 0x31c00d806100ea)) (q (w 0x265c3bb850f01a6 0x1543be855d0ef6 0x1ca43b887750e1a 0x19e440788e70042) (w 0x4c06d817302e2 0x1b0a009c0190012 0x6e43d879f14b6 0x13fc4d284d305c1))) (q (q (w 0x7ac0e980df0956 0x8b410382710c8a 0x11841fd810d0186 0x13ac2968113020a) (w 0x1f42dd81bd0a72 0x203c1f980db0d12 0x860b8883b02e6 0x43401bc1050091)) (q (w 0x240b8883b037a 0xa840ef83fa8073 0x192423f89a5057a 0x99c0244043837a) (w 0x1ac010801a808b 0x2425b802b00f2 0x12200dc0390336 0x8603e85bb0cce)))) (q (q (q (w 0x1ac3cb8a5b0d75 0xd84010804780f2 0x6400980090036 0xb6c4fe87108037) (w 0x3c4268833105aa 0x8638d80ed03d6 0x12e1988a9d04ed 0x1854010c02101e2)) (q (w 0x200c004801b00fa 0xf200dc0190026 0xfcc083802b08b6 0x8c022402b82e6) (w 0x10c22d850b0d7a 0x81c0c386450c0e 0xdc01c819b0466 0x5cc407853909d6))) (q (q (w 0x1d403081711076 0x24035807100f2 0x149c09380168047 0x3fc08680c30476) (w 0x79415e80290376 0x1e4c397845b15e2 0x1c401187990f3e 0x6f4015807500f2)) (q (w 0x5cc407853909d6 0x5e00481711076 0x16ec29c86670c71 0xd82011c01700fa) (w 0x2400b8023008e 0x7740f681a48047 0x222014c24f01da 0x240b9880f0096))))) (q (q (q (q (w 0xae030871b0e3a 0xa401580b10091 0x2bc432482bd0d5a 0x1c6c38e87231176) (w 0x239c01187070e2e 0x6c0b98171101e 0x4c29c84eb0012 0x134c13f401b8032)) (q (w 0x13ac53284ff0a92 0x36c34480010efa 0x600c80130036 0x4e35e819100b5) (w 0x6da00cc3090dc5 0x9bc4fe401b857a 0x1c6c02687970047 0x200c00081450012))) (q (q (w 0xdc01180308057 0x5c441d8803037a 0x1f42dd80f90376 0x40a280090056) (w 0xd6c01684fc8047 0x101c3b586b107ea 0x93407c80610046 0x16ec0008145009a)) (q (w 0x1c32011c00900fa 0x9bc02040218042 0x8c39180210716 0x1f406d86150d12) (w 0x8640180010012 0x8e35d818b0db9 0x84401826f1461 0x93401140218002)))) (q (q (q (w 0x1f42dd81bb01e6 0x6da011c1450012 0x79435586c1092e 0x19dc02d835b15e2) (w 0xa2400b81bd035a 0x6f40b9880f032e 0x124c0db40178012 0x1af43558af103ca)) (q (w 0x6540db402b837a 0x18cc0468af1057a 0x62016c173101e 0xbc0c5805b0a5a) (w 0x56401d802b005a 0x1340b9880f02ae 0x1840dd80f3049a 0x118408980f900e2))) (q (q (w 0x6f40a2807d0b76 0x6ec126804d002e 0x16ec07c807100c2 0x84011814500fa) (w 0x79200bc0090002 0x1e643978af10036 0x203c01181bd002e 0x1c40dd804d02e6)) (q (w 0x8403e85bb01f2 0x5e0048001028a 0x6e42878233024d 0x1ab407680290a2e) (w 0x79415e817111ce 0x5cc4078af1037a 0x203c08e8af08033 0x8e38e801b82e6)))))) (q (q (q (q (q (w 0x13c422a81f30279 0x40a2824f086e 0xaf403e88370196 0x7b40d581bd03ca) (w 0x22ec3568717003a 0x1c1c0b888e70e46 0x1c74578871f092a 0x1c6c0108173101e)) (q (w 0xca2014c009002e 0xa40308209013e 0x1c7c00e891905aa 0x22ec0b9864f0046) (w 0x1c740f282910e46 0x5c38d81bd0042 0x5bc373401d8012 0x6450d831308aa))) (q (q (w 0xa7438b870709d6 0x6600481bd03ca 0x6438f803f0051 0x5cc327801d0e22) (w 0x1c740f287231176 0x5c38d81bd0042 0x6a424140178012 0x834104811705aa)) (q (w 0x1de400a84d51232 0x5c431e80db0cba 0x1dd42ae80650c96 0x563be80610eee) (w 0x18400a835b1391 0x13407c86b10ed6 0x15743868775049a 0x5c440e863d002e)))) (q (q (q (w 0x401081450196 0x118404840018012 0x24200ac0cb103a 0x400bc0a7020a) (w 0x7629580008033 0x1b1c0c781e90e29 0x1c84298871303e2 0x400c8711003a)) (q (w 0x1e440c786d28033 0x1bcc08984f503e2 0x403e88370a62 0x1e400e879d0f3e) (w 0x1152010c0190012 0x14c4373871309ea 0x1f441b801d0e42 0x6450e80210e46))) (q (q (w 0x5200cc0010012 0x7600b806102ce 0x1b940a7818f0f79 0x41429587e503e2) (w 0x62010c5310226 0x12fa00ec001003a 0x97416a822d004a 0x184004827302c6)) (q (w 0x19432580cb0bda 0x1ac009814509aa 0x5c00e801502ca 0x2400080190042) (w 0x1ee40ce80828027 0x14ac00985cb0322 0x5c298801502ca 0x4e00080190012))))) (q (q (q (q (w 0x561ad803307e9 0x54360814f0d71 0x56053806100d6 0x6442428429014d) (w 0x14ac00a83570a06 0x642988113020a 0x4e00980090002 0x1b1c0b484f50dcd)) (q (w 0x18ac295872103e2 0x1c8c29880db0e26 0x9a009c0010026 0x44c03e88370a56) (w 0xd1c05340158a62 0x540c8818f1202 0x4298870d0012 0x2682000c0350026))) (q (q (w 0x27cc0be40138342 0x97200ac009013a 0x2a8c00940178472 0x42228009013a) (w 0x5fc04e89cc8033 0x12ac007401d8016 0x2740be80b70a06 0x86005800902fa)) (q (w 0x8e00084450025 0x1e7c3618ab70021 0x27cc12e401180a2 0x62012c00904e6) (w 0x6601a8001030a 0x90a008c0110f79 0x20d416a80110152 0x61404e8a051556)))) (q (q (q (w 0x7400c8a91088a 0x2400080350046 0xc0c41a40298a56 0x2741388a051002) (w 0x11140148185002a 0x2400080350046 0x6140298150802b 0x2401a81130002)) (q (w 0xe6c25585488053 0x1d3c007842f0732 0x14dc4c6802101a2 0x6400a88030052) (w 0x40048023003a 0xebc140400f806a 0x4c40be876f1426 0x40ae8013009e))) (q (q (w 0x32c2f6807d106e 0x6142968009006a 0x4e00081810a62 0x4640be81850139) (w 0x400480130016 0x2402f815c8017 0x9e4007800b0027 0x1752005c009001e)) (q (w 0x3da007c98d0606 0x20dc2c481311426 0x14c4296807d0196 0x26840be81eb00c2) (w 0x240c0811f00fe 0x2c00380350002 0x90c03786d6802b 0xb54008816f001a))))))) (q (q (q (q (w 0x44c0d88a911416 0x2e40a8400d8b8e 0x44c2e3800d0a56 0x131c007400d806a) (w 0x1c4d0800d1416 0x6140c08035002a 0x5c00080090016 0x240058005000e)) (q (w 0x160008155006a 0xd401182eb108d 0x1e000800500c6 0x10bc19289d30791) (w 0x8ac29188471002 0x9412e81a302fa 0x1c031800904e6 0x40aa80050002))) (q (q (w 0xb9c244820a800f 0x1c17585d50506 0x1c0098005800a 0xebc13187bc8017) (w 0x14ac0eb802700da 0x3601a811308e6 0x1b3c180801b0005 0x1b41eb8305003e)) (q (w 0x44c02d80db0c56 0x6c2d54003806a 0x34001876f0f6a 0x8ac41a8aab05aa) (w 0x36c33c862b030a 0x2402d80650c96 0x6040038035000a 0x40aa80010016)))) (w 0xc0c480008007 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h55 h57 h59 h61 h80 h93 h94 h95 h96 h97 h109 h111 h119 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u96 (R u94 (R u93 Z1527 93) 94) 96)
  have u86 := (R u96 (R u94 (R u93 Z1528 93) 94) 96)
  have u78 := (R u96 (R u94 (R u93 Z1529 93) 94) 96)
  have u126 := (R u96 (R u94 (R u93 Z1530 93) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u80 Z1644 80) 94) 96)
  have u88 := (R u96 (R u94 (R u80 Z1646 80) 94) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2517968 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1089 18),Z2269,Z3642⟩,⟨Z332,(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3862⟩,⟨Z529,(R u98 Z1932 98),(R (R (R Z2909 u88 88) u119 119) u128 128),(R Z3957 u78 78)⟩,⟨(R u96 (R u80 Z809 80) 96),(R (R Z2114 u97 97) u121 121),Z3331,Z4081⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1181 u95 95) u119 119),Z2343,Z3718⟩,⟨Z351,Z1768,Z2671,Z3885⟩,⟨Z559,Z1988,Z2977,Z3979⟩,⟨(R u82 (R u65 Z862 65) 82),Z2170,Z3432,Z4115⟩⟩,⟨⟨(R u1 Z206 1),Z1341,Z2437,Z3793⟩,⟨(R u1 Z421 1),(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨(R u80 Z596 80),Z2026,(R Z3094 u59 59),Z4007⟩,⟨Z937,(R u123 Z2210 123),Z3489,Z4142⟩⟩,⟨⟨Z300,Z1404,(R (R Z2539 u97 97) u121 121),Z3828⟩,⟨Z489,(R Z1877 u45 45),Z2768,Z3936⟩,⟨(R (R Z697 u16 16) u30 30),Z2053,(R u63 Z3265 63),Z4029⟩,⟨(R u18 Z986 18),Z2239,Z3560,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1132,Z2275,Z3665⟩,⟨Z336,(R u98 Z1739 98),(R u123 Z2634 123),Z3873⟩,⟨Z536,(R u98 Z1943 98),(R u57 Z2922 57),Z3962⟩,⟨(R u96 (R u80 Z813 80) 96),(R u34 Z2125 34),Z3339,Z4095⟩⟩,⟨⟨(R u65 Z127 65),Z1198,Z2349,Z3756⟩,⟨Z365,Z1779,Z2690,Z3897⟩,⟨Z563,(R Z2006 u111 111),(R (R (R Z3016 u90 90) u121 121) u126 126),Z3983⟩,⟨(R u18 Z894 18),Z2175,Z3446,Z4119⟩⟩,⟨⟨(R u1 Z213 1),Z1349,(R Z2459 u16 16),Z3801⟩,⟨(R u65 Z440 65),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125),Z3920⟩,⟨Z620,Z2031,(R (R Z3123 u92 92) u128 128),Z4013⟩,⟨Z950,(R Z2218 u111 111),Z3505,Z4146⟩⟩,⟨⟨Z307,(R Z1420 u32 32),(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨Z512,(R u109 Z1887 109),(R (R Z2805 u86 86) u126 126),(R Z3941 u78 78)⟩,⟨Z738,Z2059,(R u63 Z3270 63),Z4036⟩,⟨(R (R Z1021 u88 88) u92 92),Z2250,Z3577,(R (R Z1021 u88 88) u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1153 u55 55),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3683⟩,⟨Z343,Z1746,Z2652,Z3877⟩,⟨Z546,Z1962,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3969⟩,⟨(R u96 (R u80 Z823 80) 96),(R u34 Z2134 34),Z3392,Z4105⟩⟩,⟨⟨Z139,(R u57 Z1245 57),(R u63 Z2388 63),Z3762⟩,⟨(R Z374 u16 16),(R Z1794 u97 97),Z2696,Z3901⟩,⟨Z573,Z2011,(R u127 (R u123 Z3061 123) 127),Z3994⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),Z2188,Z3458,Z4133⟩⟩,⟨⟨(R u65 Z233 65),(R Z1366 u59 59),(R u80 Z2474 80),Z3808⟩,⟨(R u65 Z447 65),(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3926⟩,⟨(R u93 Z658 93),Z2042,(R (R Z3199 u30 30) u61 61),Z4017⟩,⟨Z962,Z2227,Z3528,(R Z4152 u126 126)⟩⟩,⟨⟨Z314,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3840⟩,⟨Z517,(R u109 Z1898 109),Z2878,(R Z3947 u78 78)⟩,⟨(R Z748 u16 16),(R u57 Z2067 57),Z3319,Z4042⟩,⟨(R Z1044 u29 29),Z2256,Z3582,(R Z1044 u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1176 u88 88) u95 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3697⟩,⟨Z347,Z1763,Z2656,Z3881⟩,⟨Z551,(R Z1982 u55 55),(R u57 Z2968 57),Z3974⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2154 98),Z3412,Z4109⟩⟩,⟨⟨Z159,(R (R Z1285 u90 90) u121 121),(R u63 Z2401 63),Z3784⟩,⟨(R Z402 u88 88),(R u34 Z1800 34),Z2707,Z3909⟩,⟨(R Z588 u16 16),Z2019,Z3071,Z4000⟩,⟨Z926,(R Z2196 u59 59),Z3464,Z4137⟩⟩,⟨⟨Z249,Z1397,Z2488,Z3817⟩,⟨Z460,Z1856,Z2757,Z3932⟩,⟨(R u109 (R u93 Z664 93) 109),Z2046,(R u63 Z3235 63),Z4025⟩,⟨(R u18 Z974 18),Z2231,Z3540,(R Z4157 u126 126)⟩⟩,⟨⟨Z320,(R u34 (R u1 Z1663 1) 34),Z2604,Z3858⟩,⟨Z521,(R u34 Z1912 34),(R Z2884 u55 55),(R Z3953 u78 78)⟩,⟨(R u80 Z755 80),(R u109 Z2091 109),Z3324,Z4046⟩,⟨(R u93 Z1069 93),Z2265,Z3632,(R u93 Z1069 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1100 u30 30),Z2272,Z3644⟩,⟨Z333,(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3864⟩,⟨Z530,(R u98 Z1936 98),(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z3959 u78 78)⟩,⟨(R u80 Z810 80),Z2117,Z3333,Z4085⟩⟩,⟨⟨(R u65 Z118 65),Z1185,Z2344,Z3719⟩,⟨Z353,Z1769,Z2673,Z3886⟩,⟨Z560,Z1991,Z2978,(R Z3980 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2171,Z3437,Z4116⟩⟩,⟨⟨(R u1 Z207 1),Z1342,Z2446,Z3794⟩,⟨(R u1 Z423 1),(R u98 Z1826 98),Z2733,(R Z3917 u126 126)⟩,⟨(R Z615 u92 92),Z2027,(R Z3096 u59 59),Z4008⟩,⟨Z938,Z2211,Z3491,Z4143⟩⟩,⟨⟨Z302,Z1410,(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨(R (R (R Z506 u66 66) u78 78) u90 90),(R u109 Z1880 109),Z2779,Z3938⟩,⟨Z724,Z2054,(R u63 Z3266 63),Z4030⟩,⟨(R u82 Z999 82),Z2240,Z3572,(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1140,(R u109 Z2307 109),Z3670⟩,⟨Z340,(R u98 Z1740 98),(R u123 Z2635 123),Z3874⟩,⟨Z539,(R u98 Z1948 98),(R u57 Z2932 57),Z3963⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z2126 34),Z3341,Z4099⟩⟩,⟨⟨(R u65 Z128 65),Z1201,(R u109 Z2356 109),Z3758⟩,⟨Z366,Z1789,Z2691,Z3898⟩,⟨Z564,(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3049 123) 127),Z3984⟩,⟨(R u18 (R Z900 u2 2) 18),Z2177,Z3452,Z4120⟩⟩,⟨⟨(R u65 Z227 65),Z1355,(R Z2460 u16 16),Z3803⟩,⟨(R u65 Z441 65),(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125),Z3921⟩,⟨(R (R Z644 u29 29) u45 45),Z2039,Z3188,Z4014⟩,⟨Z951,Z2223,Z3517,Z4149⟩⟩,⟨⟨Z308,(R u94 (R u93 Z1478 93) 94),(R u98 (R u82 Z2577 82) 98),Z3835⟩,⟨Z513,(R u109 Z1892 109),Z2859,(R Z3942 u78 78)⟩,⟨(R Z745 u16 16),Z2060,(R u63 Z3272 63),Z4038⟩,⟨Z1023,Z2253,Z3578,Z1023⟩⟩⟩,⟨⟨⟨Z88,(R Z1154 u55 55),(R (R u109 Z2324 109) u111 111),Z3684⟩,⟨Z344,Z1751,Z2653,Z3878⟩,⟨Z547,Z1965,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3970⟩,⟨(R u80 (R Z825 u78 78) 80),(R u98 Z2145 98),Z3395,Z4106⟩⟩,⟨⟨Z141,(R u57 Z1251 57),(R u63 Z2390 63),Z3763⟩,⟨(R Z375 u16 16),(R Z1795 u97 97),Z2697,Z3904⟩,⟨Z574,Z2013,(R u127 (R u123 Z3062 123) 127),Z3995⟩,⟨Z917,(R Z2191 u59 59),Z3460,Z4134⟩⟩,⟨⟨(R u65 Z237 65),(R Z1367 u59 59),(R u80 Z2476 80),Z3809⟩,⟨(R u65 Z450 65),Z1850,Z2753,Z3928⟩,⟨(R u109 Z659 109),Z2043,(R (R Z3200 u30 30) u61 61),Z4020⟩,⟨Z967,Z2228,Z3536,Z4153⟩⟩,⟨⟨Z315,(R u63 Z1571 63),Z2594,Z3841⟩,⟨Z518,(R Z1901 u97 97),(R Z2880 u55 55),(R Z3949 u78 78)⟩,⟨(R Z749 u16 16),(R u57 Z2074 57),Z3320,Z4043⟩,⟨(R Z1048 u29 29),Z2258,Z3587,(R Z1048 u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1177 u88 88) u95 95) u119 119),Z2329,Z3703⟩,⟨Z348,Z1764,Z2664,Z3882⟩,⟨Z554,(R Z1983 u55 55),(R u57 Z2969 57),Z3975⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2160 98),Z3420,Z4110⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1290 18),(R u63 Z2402 63),Z3786⟩,⟨Z406,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨(R Z590 u16 16),Z2020,Z3091,Z4003⟩,⟨Z934,Z2198,Z3465,Z4139⟩⟩,⟨⟨Z261,Z1398,(R u57 Z2499 57),Z3823⟩,⟨Z471,Z1862,Z2761,Z3933⟩,⟨Z676,Z2047,(R u63 Z3236 63),Z4026⟩,⟨(R u18 Z981 18),Z2233,Z3542,Z4158⟩⟩,⟨⟨Z323,(R u34 (R u1 Z1666 1) 34),Z2610,Z3859⟩,⟨Z522,(R u34 Z1916 34),Z2897,(R Z3954 u78 78)⟩,⟨Z761,Z2094,Z3325,Z4048⟩,⟨(R Z1072 u86 86),Z2266,Z3635,(R Z1072 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1129,Z2273,Z3647⟩,⟨Z334,(R u98 Z1736 98),(R u123 Z2628 123),Z3866⟩,⟨Z531,(R u98 Z1937 98),(R (R Z2911 u88 88) u128 128),(R (R Z3960 u78 78) u126 126)⟩,⟨(R u96 (R u80 Z811 80) 96),(R u34 Z2119 34),Z3335,Z4091⟩⟩,⟨⟨(R u65 Z125 65),Z1188,Z2345,Z3721⟩,⟨Z356,Z1777,Z2679,Z3895⟩,⟨Z561,Z1997,Z2991,Z3981⟩,⟨(R u82 (R u65 Z866 65) 82),Z2172,Z3439,Z4117⟩⟩,⟨⟨(R u1 Z211 1),Z1344,Z2456,Z3799⟩,⟨(R u1 Z424 1),(R u98 Z1827 98),Z2736,(R Z3918 u78 78)⟩,⟨Z618,Z2028,(R u123 Z3099 123),Z4009⟩,⟨Z948,(R u123 Z2212 123),Z3495,Z4144⟩⟩,⟨⟨Z304,Z1414,(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),Z1881,Z2782,(R Z3939 u126 126)⟩,⟨Z735,Z2055,(R u63 Z3267 63),Z4032⟩,⟨(R u82 Z1000 82),Z2242,Z3574,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1141,(R u109 Z2311 109),Z3680⟩,⟨Z341,(R u98 Z1742 98),(R Z2643 u119 119),Z3875⟩,⟨Z541,(R u98 Z1950 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3964⟩,⟨(R u80 Z821 80),(R u34 Z2128 34),Z3342,(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R u109 Z2357 109),Z3759⟩,⟨Z369,Z1790,Z2692,Z3899⟩,⟨Z565,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3050 123) 127),Z3991⟩,⟨(R u82 Z901 82),Z2181,Z3454,Z4122⟩⟩,⟨⟨(R u65 Z231 65),(R Z1363 u59 59),(R Z2461 u16 16),Z3805⟩,⟨(R u65 Z443 65),(R u98 Z1837 98),(R Z2749 u119 119),Z3922⟩,⟨(R u93 Z656 93),Z2040,Z3194,(R Z4015 u126 126)⟩,⟨Z952,Z2224,Z3521,Z4150⟩⟩,⟨⟨Z309,(R u94 (R u93 Z1479 93) 94),(R u98 (R u82 Z2583 82) 98),Z3837⟩,⟨Z515,(R u109 Z1893 109),Z2871,(R Z3943 u78 78)⟩,⟨(R Z746 u16 16),Z2063,Z3317,Z4039⟩,⟨Z1027,Z2254,Z3579,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1155 u55 55),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3686⟩,⟨Z345,Z1752,Z2654,Z3879⟩,⟨Z548,Z1971,Z2965,Z3972⟩,⟨Z830,(R u98 Z2148 98),Z3397,Z4107⟩⟩,⟨⟨Z146,(R Z1256 u29 29),(R u63 Z2392 63),Z3764⟩,⟨(R Z378 u16 16),(R Z1796 u97 97),Z2699,Z3906⟩,⟨Z575,Z2015,(R u127 (R u123 Z3063 123) 127),Z3996⟩,⟨Z922,(R Z2193 u59 59),Z3462,Z4135⟩⟩,⟨⟨(R u65 Z238 65),(R u123 Z1383 123),(R u80 Z2479 80),Z3810⟩,⟨(R u65 Z452 65),Z1852,Z2755,Z3929⟩,⟨(R u109 (R u93 Z660 93) 109),Z2044,(R (R Z3201 u30 30) u61 61),Z4022⟩,⟨Z970,Z2229,Z3538,Z4154⟩⟩,⟨⟨Z317,(R u63 Z1572 63),Z2597,Z3842⟩,⟨Z519,(R u34 Z1910 34),(R Z2881 u55 55),(R Z3950 u78 78)⟩,⟨(R u80 Z751 80),(R u57 Z2080 57),Z3321,Z4044⟩,⟨(R u93 Z1063 93),Z2261,Z3613,(R u93 Z1063 93)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2341,Z3704⟩,⟨Z349,Z1765,Z2665,Z3883⟩,⟨Z555,(R Z1984 u55 55),(R u57 Z2971 57),Z3976⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2161 98),Z3424,Z4112⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1297 18),Z2435,Z3787⟩,⟨(R u1 Z417 1),(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨(R Z591 u16 16),Z2021,(R Z3092 u59 59),Z4004⟩,⟨Z935,(R u123 Z2199 123),Z3467,(R Z4140 u126 126)⟩⟩,⟨⟨Z262,Z1402,Z2511,Z3826⟩,⟨Z472,Z1868,Z2762,Z3934⟩,⟨(R (R Z694 u16 16) u30 30),Z2051,(R u63 Z3246 63),Z4027⟩,⟨(R u18 Z983 18),Z2235,Z3543,Z4160⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨Z524,(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128),(R Z3955 u78 78)⟩,⟨(R (R Z776 u95 95) u111 111),(R u109 Z2097 109),Z3327,(R Z4049 u126 126)⟩,⟨(R u18 Z1077 18),Z2267,Z3639,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1130,Z2274,Z3651⟩,⟨Z335,(R u98 Z1737 98),Z2630,Z3868⟩,⟨Z534,(R u98 Z1942 98),(R u57 Z2921 57),Z3961⟩,⟨(R u80 Z812 80),(R u34 Z2122 34),Z3337,Z4093⟩⟩,⟨⟨(R u65 Z126 65),Z1192,Z2348,Z3722⟩,⟨Z357,Z1778,Z2680,(R Z3896 u78 78)⟩,⟨Z562,(R (R Z2005 u111 111) u119 119),(R (R (R Z3013 u90 90) u121 121) u126 126),Z3982⟩,⟨(R u18 Z890 18),Z2174,Z3445,Z4118⟩⟩,⟨⟨(R u1 Z212 1),Z1346,(R Z2458 u16 16),Z3800⟩,⟨(R u1 Z426 1),(R u98 Z1828 98),Z2745,Z3919⟩,⟨Z619,Z2030,(R u123 Z3105 123),Z4010⟩,⟨Z949,(R u123 Z2216 123),Z3496,Z4145⟩⟩,⟨⟨Z305,(R Z1415 u32 32),(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨(R (R (R Z511 u66 66) u78 78) u90 90),(R u109 Z1886 109),(R (R Z2804 u86 86) u126 126),(R Z3940 u78 78)⟩,⟨Z736,Z2057,(R u63 Z3269 63),(R Z4033 u126 126)⟩,⟨(R u82 Z1012 82),Z2243,Z3575,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1151 u55 55),(R u109 Z2320 109),Z3682⟩,⟨Z342,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3876⟩,⟨Z542,Z1958,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3967⟩,⟨(R u96 (R u80 Z822 80) 96),(R u34 Z2131 34),Z3385,Z4103⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),(R (R Z2381 u78 78) u126 126),Z3760⟩,⟨Z372,Z1791,Z2695,Z3900⟩,⟨Z569,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3051 123) 127),Z3993⟩,⟨(R u82 Z909 82),Z2183,Z3456,(R Z4123 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1364 u59 59),Z2472,Z3806⟩,⟨(R u65 Z446 65),(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z3923⟩,⟨(R u109 Z657 109),Z2041,(R Z3198 u61 61),(R Z4016 u126 126)⟩,⟨Z960,Z2226,Z3524,(R Z4151 u126 126)⟩⟩,⟨⟨Z310,(R u94 (R u93 Z1481 93) 94),(R u98 (R u82 Z2586 82) 98),Z3839⟩,⟨Z516,Z1894,Z2872,(R Z3944 u78 78)⟩,⟨(R Z747 u16 16),Z2064,Z3318,Z4041⟩,⟨Z1039,Z2255,Z3581,Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1167,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3688⟩,⟨Z346,Z1754,Z2655,Z3880⟩,⟨Z550,(R Z1979 u55 55),(R u57 Z2966 57),Z3973⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2151 98),Z3399,Z4108⟩⟩,⟨⟨Z158,(R u93 Z1273 93),(R u63 Z2399 63),Z3773⟩,⟨(R u80 Z388 80),Z1799,Z2700,Z3907⟩,⟨(R Z586 u16 16),Z2016,(R u123 (R Z3068 u121 121) 123),Z3999⟩,⟨Z925,(R Z2195 u59 59),Z3463,Z4136⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1388 u92 92) u95 95),(R (R Z2482 u111 111) u128 128),Z3813⟩,⟨Z455,Z1855,Z2756,Z3931⟩,⟨(R u109 (R u93 Z663 93) 109),Z2045,(R (R Z3202 u30 30) u61 61),Z4023⟩,⟨(R u18 Z972 18),Z2230,Z3539,Z4156⟩⟩,⟨⟨Z318,(R u63 Z1573 63),Z2598,Z3854⟩,⟨Z520,(R u34 Z1911 34),(R Z2883 u55 55),(R Z3952 u78 78)⟩,⟨(R u80 Z752 80),(R Z2086 u45 45),Z3323,Z4045⟩,⟨(R u93 Z1064 93),Z2262,Z3620,(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨Z113,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2342,Z3716⟩,⟨Z350,Z1766,Z2670,Z3884⟩,⟨Z556,Z1985,(R u57 Z2972 57),Z3977⟩,⟨(R u82 (R u65 Z859 65) 82),Z2166,Z3427,(R Z4113 u126 126)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1303 18),Z2436,Z3789⟩,⟨(R u1 Z420 1),(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨(R u80 Z592 80),Z2025,(R Z3093 u59 59),Z4006⟩,⟨Z936,(R u123 Z2204 123),Z3488,Z4141⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),Z1403,(R (R Z2538 u97 97) u121 121),Z3827⟩,⟨(R Z483 u2 2),(R Z1874 u45 45),Z2767,Z3935⟩,⟨(R (R Z695 u16 16) u30 30),Z2052,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4028⟩,⟨(R u18 Z985 18),Z2236,Z3559,(R Z4161 u126 126)⟩⟩,⟨⟨Z331,(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨Z525,(R u34 Z1924 34),(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z3956 u78 78)⟩,⟨(R u80 Z808 80),(R u109 Z2103 109),Z3328,Z4079⟩,⟨(R u18 Z1083 18),Z2268,Z3641,(R u18 Z1083 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
