import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2569663 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14564270217) (lf 3539279) (lf 9518817198302440800262)) (node (lf 47832447000599) (lf 53332287348809) (lf 126454038577176) (lf 47832447000599)) (node (lf 126456052433063) (lf 136905372803273) (lf 14362083414) (lf 126456052433063)) (node (lf 1515577) (lf 136905574121688) (lf 1515577) (lf 1515577))) (node (node (lf 7305658333200028598407) (lf 15906611405) (lf 3309923) (lf 7305658333200028598407)) (node (lf 1269787) (lf 14832787659) (lf 12482723875) (lf 1269787)) (node (lf 1400973) (lf 130857051963562) (lf 138555109113976) (lf 1400973)) (node (lf 103366643826842) (lf 139104597410012) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1171471) (lf 114912656949392) (lf 3342709) (lf 1171471)) (node (lf 221207) (lf 16980353237) (lf 12214362166) (lf 221207)) (node (lf 62125695688745) (lf 1657386792259289136) (lf 62125695688745) (lf 62125695688745)) (node (lf 106115490054320) (lf 3473695) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 5570453523) (lf 16443482325) (lf 102264245534736) (lf 5570453523)) (node (lf 4362280977) (lf 827491) (lf 138550948364346) (lf 4362280977)) (node (lf 133602945163411) (lf 68727597867123) (lf 133602945163411) (lf 133602945163411)) (node (lf 6912811079) (lf 3350935) (lf 6912811079) (lf 6912811079)))) (node (node (node (lf 9799024774) (lf 1679563) (lf 3424599) (lf 9799024774)) (node (lf 100615582834823) (lf 66526963769417) (lf 95667980976156) (lf 100615582834823)) (node (lf 1400875) (lf 16040960227) (lf 138552827412566) (lf 1400875)) (node (lf 136902151184567) (lf 1024115) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 110511187435657) (lf 183623811121166) (lf 3506535) (lf 110511187435657)) (node (lf 102814874558603) (lf 14967005339) (lf 105564793733166) (lf 102814874558603)) (node (lf 1941681) (lf 16980517101) (lf 1941681) (lf 1941681)) (node (lf 12953559227) (lf 1958111) (lf 12953559227) (lf 12953559227))) (node (node (lf 96216999387275) (lf 14430150867) (lf 3449251) (lf 96216999387275)) (node (lf 237585) (lf 16980353181) (lf 126456051843126) (lf 237585)) (node (lf 62126769446929) (lf 1085498367650955440) (lf 62126769446929) (lf 62126769446929)) (node (lf 12953518256) (lf 3309861) (lf 12953518256) (lf 12953518256))) (node (node (lf 12013723795) (lf 1540279456911474758) (lf 126453501706256) (lf 12013723795)) (node (lf 319523) (lf 1612345848116297766) (lf 12885729344) (lf 319523)) (node (lf 133053390676114) (lf 139104933028083) (lf 133053390676114) (lf 133053390676114)) (node (lf 127007083520135) (lf 3227973) (lf 127007083520135) (lf 127007083520135)))) (node (node (node (lf 11208302727) (lf 7315497035) (lf 3318163) (lf 11208302727)) (node (lf 3825410071) (lf 119311441666201) (lf 10469531676) (lf 3825410071)) (node (lf 1532075) (lf 15906660523) (lf 16643981408) (lf 1532075)) (node (lf 136351858475160) (lf 8389566557) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 11476770955) (lf 7583965261) (lf 3285391) (lf 11476770955)) (node (lf 12550627467) (lf 122060556353690) (lf 11677769774) (lf 12550627467)) (node (lf 1433647) (lf 1941709) (lf 1433647) (lf 1433647)) (node (lf 16980091067) (lf 3326211) (lf 16980091067) (lf 16980091067))) (node (node (lf 936828446616682632) (lf 16309182611) (lf 3375485) (lf 936828446616682632)) (node (lf 532505) (lf 1827031) (lf 105565599039546) (lf 532505)) (node (lf 12953460881) (lf 7852679219) (lf 12953460881) (lf 12953460881)) (node (lf 811075) (lf 3522863) (lf 811075) (lf 811075))) (node (node (lf 14161436819) (lf 119311441748167) (lf 138548129792016) (lf 14161436819)) (node (lf 1315106070263562274) (lf 1071984270166999206) (lf 136352327729216) (lf 1315106070263562274)) (node (lf 1396146674501828630) (lf 138555110105330) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 14027399367) (lf 3162443) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 13355835527) (lf 13758980237) (lf 3490145) (lf 13355835527)) (node (lf 972861642219094152) (lf 1117012018962530504) (lf 133051376877596) (lf 972861642219094152)) (node (lf 11745452171) (lf 130857723248842) (lf 138553901154406) (lf 11745452171)) (node (lf 103916399648939) (lf 14020088509751603462204) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 13624369291) (lf 62128917192777) (lf 3457393) (lf 13624369291)) (node (lf 990895282651873428) (lf 1810525) (lf 136351119769646) (lf 990895282651873428)) (node (lf 1071953480082866318) (lf 1958119) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 139101174472861) (lf 3514795) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 936845489248239752) (lf 14564368595) (lf 83572547584016) (lf 936845489248239752)) (node (lf 794689) (lf 1859683) (lf 126456320278586) (lf 794689)) (node (lf 1466419) (lf 134156727894194) (lf 1466419) (lf 1466419)) (node (lf 1745097) (lf 3424567) (lf 1745097) (lf 1745097))) (node (node (lf 116558702747794) (lf 999917878962077846) (lf 105563317338136) (lf 116558702747794)) (node (lf 127005875364007) (lf 66528037642343) (lf 15435874371) (lf 127005875364007)) (node (lf 101167352135846) (lf 1693419988130267192) (lf 101167352135846) (lf 101167352135846)) (node (lf 14564335817) (lf 3359055) (lf 14564335817) (lf 14564335817))))) (node (node (node (node (lf 1138823) (lf 15638012041) (lf 3277139) (lf 1138823)) (node (lf 5838921751) (lf 66526963769431) (lf 131951596797976) (lf 5838921751)) (node (lf 126455515504774) (lf 131957033582792) (lf 126458199326806) (lf 126455515504774)) (node (lf 66524816023607) (lf 136905574121656) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 84122371432583) (lf 5436432455) (lf 3359079) (lf 84122371432583)) (node (lf 3959660571) (lf 14832787611) (lf 12885426211) (lf 3959660571)) (node (lf 1941675) (lf 1941613) (lf 1941675) (lf 1941675)) (node (lf 103366643761306) (lf 139104597409980) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 3154255887) (lf 1728595) (lf 3252619) (lf 3154255887)) (node (lf 221199) (lf 14832803997) (lf 117659958689846) (lf 221199)) (node (lf 35737416622097) (lf 1085498367919587536) (lf 35737416622097) (lf 35737416622097)) (node (lf 106115490054320) (lf 3490079) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 12013707411) (lf 16443416725) (lf 105562780467216) (lf 12013707411)) (node (lf 6509764625) (lf 893029) (lf 12885450816) (lf 6509764625)) (node (lf 133603213598867) (lf 68727597867093) (lf 133603213598867) (lf 133603213598867)) (node (lf 6912925767) (lf 3522881) (lf 6912925767) (lf 6912925767)))) (node (node (node (lf 1105927) (lf 1663115) (lf 3473751) (lf 1105927)) (node (lf 118207768879239) (lf 66526963769369) (lf 100066027552796) (lf 118207768879239)) (node (lf 12550791339) (lf 16040960203) (lf 15435874400) (lf 12550791339)) (node (lf 136901614297241) (lf 1024059) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 109960827576454) (lf 183623408467982) (lf 3539303) (lf 109960827576454)) (node (lf 10537361547) (lf 14966939803) (lf 11677491246) (lf 10537361547)) (node (lf 1548429) (lf 1974509) (lf 1548429) (lf 1548429)) (node (lf 106115557187741) (lf 1949918) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 96216999387271) (lf 16309199059) (lf 3473785) (lf 96216999387271)) (node (lf 532509) (lf 139103053717661) (lf 131953610063926) (lf 532509)) (node (lf 12953460911) (lf 1990771) (lf 12953460911) (lf 12953460911)) (node (lf 581699) (lf 3326245) (lf 581699) (lf 581699))) (node (node (lf 14161207443) (lf 1540279456911474710) (lf 131951059927056) (lf 14161207443)) (node (lf 352291) (lf 1612345848116068390) (lf 126456722931776) (lf 352291)) (node (lf 3825639475) (lf 136905641320661) (lf 3825639475) (lf 3825639475)) (node (lf 117661167575174) (lf 3260741) (lf 117661167575174) (lf 117661167575174)))) (node (node (node (lf 13355786375) (lf 6241787981) (lf 3375457) (lf 13355786375)) (node (lf 101715094462613) (lf 136903762043033) (lf 117658213859356) (lf 101715094462613)) (node (lf 1400971) (lf 15906463915) (lf 16912449632) (lf 1400971)) (node (lf 3959840811) (lf 8389566525) (lf 3959840811) (lf 3959840811))) (node (node (lf 10403045515) (lf 7584096337) (lf 3375473) (lf 10403045515)) (node (lf 103914386186389) (lf 122060556288154) (lf 126455514972206) (lf 103914386186389)) (node (lf 1360113478899384334) (lf 16980517101) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 139100906021021) (lf 3350935) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 7674638247921714299016) (lf 1089988771796639890) (lf 3391869) (lf 7674638247921714299016)) (node (lf 794649) (lf 6510321753) (lf 117660227125306) (lf 794649)) (node (lf 16174817457) (lf 63228563054643) (lf 16174817457) (lf 16174817457)) (node (lf 696397) (lf 3277107) (lf 696397) (lf 696397))) (node (node (lf 7748434236364146507923) (lf 999917878962176198) (lf 85772107743256) (lf 7748434236364146507923)) (node (lf 1368103) (lf 1071984270166769830) (lf 138551351017536) (lf 1368103)) (node (lf 1396146674501730326) (lf 136355885498580) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 14564270279) (lf 3244363) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 11208417415) (lf 14832771277) (lf 3514795) (lf 11208417415)) (node (lf 972878684850667668) (lf 14967087315) (lf 138548935098396) (lf 972878684850667668)) (node (lf 12550758539) (lf 130857723248810) (lf 133057014022256) (lf 12550758539)) (node (lf 103916399648923) (lf 139104664527069) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 10537246859) (lf 132505178579089) (lf 3482023) (lf 10537246859)) (node (lf 990895282651873420) (lf 68725987057749) (lf 138550143057966) (lf 990895282651873420)) (node (lf 1071953480082833550) (lf 1958063) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16980091037) (lf 3547567) (lf 16980091037) (lf 16980091037))) (node (node (lf 5570224147) (lf 14295916693) (lf 85771570872336) (lf 5570224147)) (node (lf 6509797401) (lf 13060808269526108487714) (lf 131953878499386) (lf 6509797401)) (node (lf 92487031319405306755432466) (lf 134156727763122) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1745101) (lf 3473719) (lf 1745101) (lf 1745101))) (node (node (lf 1237015) (lf 999917328870719638) (lf 10201096216) (lf 1237015)) (node (lf 127005338427527) (lf 62129454243913) (lf 16107044931) (lf 127005338427527)) (node (lf 101167352135830) (lf 1693419988130136120) (lf 101167352135830) (lf 101167352135830)) (node (lf 15638077641) (lf 3440975) (lf 15638077641) (lf 15638077641))))) (node (node (node (node (lf 1204359) (lf 1663051) (lf 3342675) (lf 1204359)) (node (lf 100615582834835) (lf 53332287348761) (lf 133051108442136) (lf 100615582834835)) (node (lf 126456052375686) (lf 136355080093896) (lf 131955757547606) (lf 126456052375686)) (node (lf 66524279136297) (lf 136905573990584) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 110510650499207) (lf 183623811153990) (lf 3424615) (lf 110510650499207)) (node (lf 102814874558611) (lf 14832722075) (lf 100067235512366) (lf 102814874558611)) (node (lf 1548465) (lf 68727060930637) (lf 1548465) (lf 1548465)) (node (lf 102816283967642) (lf 139104597278908) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 3154255887) (lf 47834460741651) (lf 3375481) (lf 3154255887)) (node (lf 157231907782670) (lf 16980353229) (lf 12214599734) (lf 157231907782670)) (node (lf 62126769446959) (lf 1085498367919587504) (lf 62126769446959) (lf 62126769446959)) (node (lf 12953551032) (lf 3522847) (lf 12953551032) (lf 12953551032))) (node (node (lf 14161191059) (lf 1761367) (lf 117657408552976) (lf 14161191059)) (node (lf 6510092313) (lf 958565) (lf 117660629778496) (lf 6510092313)) (node (lf 102266796662930) (lf 68727597867061) (lf 102266796662930) (lf 102266796662930)) (node (lf 127008023060679) (lf 3547567) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1543626759) (lf 1679437) (lf 3490135) (lf 1543626759)) (node (lf 819738705199775878) (lf 119311441764505) (lf 102265050841116) (lf 819738705199775878)) (node (lf 11745452171) (lf 16040960171) (lf 16107044960) (lf 11745452171)) (node (lf 136902151184537) (lf 942139) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 5033287691) (lf 1712209) (lf 3244397) (lf 5033287691)) (node (lf 12550643867) (lf 14161633435) (lf 117659421818926) (lf 12550643867)) (node (lf 1941693) (lf 16980484301) (lf 1941693) (lf 1941693)) (node (lf 139101174472891) (lf 3285391) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 95667109314694) (lf 16309215443) (lf 3506553) (lf 95667109314694)) (node (lf 794653) (lf 139103053652125) (lf 133053121708086) (lf 794653)) (node (lf 11879702673) (lf 7852679267) (lf 11879702673) (lf 11879702673)) (node (lf 614467) (lf 3440943) (lf 614467) (lf 614467))) (node (node (lf 12013756563) (lf 1540279456911376406) (lf 133050571571216) (lf 12013756563)) (node (lf 417827) (lf 1612345298024710182) (lf 131954281152576) (lf 417827)) (node (lf 7852204085) (lf 139104664576213) (lf 7852204085) (lf 7852204085)) (node (lf 126457260597382) (lf 3293509) (lf 126457260597382) (lf 126457260597382)))) (node (node (node (lf 10134610055) (lf 14027432139) (lf 3440993) (lf 10134610055)) (node (lf 101715094446217) (lf 136903762026649) (lf 10469769244) (lf 101715094446217)) (node (lf 102816082649227) (lf 16040878283) (lf 16912449637) (lf 102816082649227)) (node (lf 3959840795) (lf 8389501021) (lf 3959840795) (lf 3959840795))) (node (node (lf 11476787339) (lf 6510223377) (lf 3408241) (lf 11476787339)) (node (lf 103914386186381) (lf 120960373571738) (lf 131953073193006) (lf 103914386186381)) (node (lf 1360112928808026126) (lf 16175177933) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12953559197) (lf 3449251) (lf 12953559197) (lf 12953559197))) (node (node (lf 936845489248256140) (lf 7852433491) (lf 3416479) (lf 936845489248256140)) (node (lf 532497) (lf 6510288977) (lf 12483035194) (lf 532497)) (node (lf 16174686353) (lf 134706483716307) (lf 16174686353) (lf 16174686353)) (node (lf 11953940565911115726914) (lf 3309875) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 86321931657363) (lf 8191327264458147414166) (lf 95667712540696) (lf 86321931657363)) (node (lf 56628540153895) (lf 1071983720075411622) (lf 14362001475) (lf 56628540153895)) (node (lf 1396146124410372118) (lf 138555110105300) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15638012103) (lf 3293515) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 13355901063) (lf 15906513101) (lf 3539297) (lf 13355901063)) (node (lf 7969822186296669536392) (lf 14967087307) (lf 11677319203) (lf 7969822186296669536392)) (node (lf 1450155) (lf 130857723052202) (lf 138554572243056) (lf 1450155)) (node (lf 102816351084699) (lf 139104664395965) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10537279629) (lf 132505178546321) (lf 3506545) (lf 10537279629)) (node (lf 8117414155484147122316) (lf 68725987057741) (lf 102266795671606) (lf 8117414155484147122316)) (node (lf 1071952929991475342) (lf 16040911023) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1441187618913452080) (lf 3359007) (lf 1441187618913452080) (lf 1441187618913452080))) (node (node (lf 3422773267) (lf 14832836821) (lf 95667175669776) (lf 3422773267)) (node (lf 6509797393) (lf 16309346531) (lf 133053390143546) (lf 6509797393)) (node (lf 102816619585683) (lf 133605831098546) (lf 102816619585683) (lf 102816619585683)) (node (lf 14228750536) (lf 3506487) (lf 14228750536) (lf 14228750536))) (node (node (lf 47830433718291) (lf 1777753) (lf 117657945423896) (lf 47830433718291)) (node (lf 127005875298439) (lf 132506789404873) (lf 16643981379) (lf 127005875298439)) (node (lf 101167352037526) (lf 1693419987324829752) (lf 101167352037526) (lf 101167352037526)) (node (lf 14027399305) (lf 3457359) (lf 14027399305) (lf 14027399305))))) (node (node (node (node (lf 1204363) (lf 1486229663507824650) (lf 3359063) (lf 1204363)) (node (lf 118207768879251) (lf 66526963769429) (lf 138548666662936) (lf 118207768879251)) (node (lf 3825606697) (lf 136355549880520) (lf 133055269191766) (lf 3825606697)) (node (lf 106115288719513) (lf 136904768684216) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 110511187370119) (lf 183623811153934) (lf 3457383) (lf 110511187370119)) (node (lf 10537361555) (lf 14967005387) (lf 102266258800686) (lf 10537361555)) (node (lf 1450125) (lf 1639378441399468108) (lf 1450125) (lf 1450125)) (node (lf 1548349) (lf 139104060407996) (lf 1548349) (lf 1548349))) (node (node (lf 385039) (lf 12470512450370236071954) (lf 3424633) (lf 385039)) (node (lf 237593) (lf 14832738461) (lf 12214640694) (lf 237593)) (node (lf 62125695688721) (lf 1085498367919390896) (lf 62125695688721) (lf 62125695688721)) (node (lf 12953551024) (lf 3260709) (lf 12953551024) (lf 12953551024))) (node (node (lf 10403111059) (lf 47834326425623) (lf 9664462864) (lf 10403111059)) (node (lf 6510092305) (lf 1612345848116297798) (lf 12885688384) (lf 6510092305)) (node (lf 133053122240658) (lf 112434676543674628493180980) (lf 133053122240658) (lf 133053122240658)) (node (lf 118210990497927) (lf 3178821) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 9597689991) (lf 6241755211) (lf 3539287) (lf 9597689991)) (node (lf 963870386017198226) (lf 136903762043081) (lf 105563585773596) (lf 963870386017198226)) (node (lf 1433771) (lf 15906660555) (lf 16241279072) (lf 1433771)) (node (lf 136352328261814) (lf 2072701) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 5033385995) (lf 6510223437) (lf 3342701) (lf 5033385995)) (node (lf 12550627475) (lf 122060556353738) (lf 11677728814) (lf 12550627475)) (node (lf 1941645) (lf 2072813) (lf 1941645) (lf 1941645)) (node (lf 12685107357) (lf 3293443) (lf 12685107357) (lf 12685107357))) (node (node (lf 792713258540826760) (lf 14430134419) (lf 3187075) (lf 792713258540826760)) (node (lf 204817) (lf 1135028616360984732) (lf 138550679928886) (lf 204817)) (node (lf 106114751783057) (lf 7852679251) (lf 106114751783057) (lf 106114751783057)) (node (lf 680003) (lf 3457327) (lf 680003) (lf 680003))) (node (node (lf 14161240211) (lf 1540278906820018198) (lf 136349106503696) (lf 14161240211)) (node (lf 811043) (lf 1071984270166999238) (lf 133053792796736) (lf 811043)) (node (lf 1396146674501828646) (lf 139104933028053) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 1646665) (lf 3342661) (lf 1646665) (lf 1646665)))) (node (node (node (lf 11208351879) (lf 14832738507) (lf 3473761) (lf 11208351879)) (node (lf 119309428007061) (lf 136903761928345) (lf 126454307012636) (lf 119309428007061)) (node (lf 12550791339) (lf 15235375275) (lf 133056342933606) (lf 12550791339)) (node (lf 3959775259) (lf 68727329366109) (lf 3959775259) (lf 3959775259))) (node (node (lf 13624270987) (lf 7583965201) (lf 3441009) (lf 13624270987)) (node (lf 846763051944411276) (lf 122059885199514) (lf 133052584837166) (lf 846763051944411276)) (node (lf 1071953480082866342) (lf 1974511) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16980123837) (lf 3482023) (lf 16980123837) (lf 16980123837))) (node (node (lf 936845489248256136) (lf 6241853525) (lf 3383707) (lf 936845489248256136)) (node (lf 794641) (lf 1585320401323098192) (lf 12483076154) (lf 794641)) (node (lf 132504104607889) (lf 134156727894226) (lf 132504104607889) (lf 132504104607889)) (node (lf 1679561) (lf 3359031) (lf 1679561) (lf 1679561))) (node (node (lf 117108525703317) (lf 999917878962176150) (lf 102264782405656) (lf 117108525703317)) (node (lf 56628540203047) (lf 1908841) (lf 786499) (lf 56628540203047)) (node (lf 100617327796375) (lf 1693419988130267224) (lf 100617327796375) (lf 100617327796375)) (node (lf 13490512009) (lf 3342667) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 13356032135) (lf 14027432077) (lf 3162467) (lf 13356032135)) (node (lf 972878684850667656) (lf 14967087259) (lf 12214255651) (lf 972878684850667656)) (node (lf 1548459) (lf 129757540335786) (lf 138554706460786) (lf 1548459)) (node (lf 103366643826858) (lf 139104127525053) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 13758603405) (lf 131955422757064) (lf 3539313) (lf 13758603405)) (node (lf 990895282651824268) (lf 68725987057693) (lf 105565330604086) (lf 990895282651824268)) (node (lf 1450033) (lf 1657386792527921232) (lf 1450033) (lf 1450033)) (node (lf 106115557171377) (lf 3440927) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 5570256915) (lf 16443449557) (lf 100065222246416) (lf 5570256915)) (node (lf 6510092317) (lf 16242229475) (lf 136351925076026) (lf 6510092317)) (node (lf 133603213631667) (lf 2007157) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630279) (lf 3522871) (lf 1630279) (lf 1630279))) (node (node (lf 5838675991) (lf 53332287348821) (lf 10201333784) (lf 5838675991)) (node (lf 100067236438150) (lf 136904835915977) (lf 16912449603) (lf 100067236438150)) (node (lf 100617260679318) (lf 136905641238713) (lf 100617260679318) (lf 100617260679318)) (node (lf 15638143177) (lf 3490127) (lf 15638143177) (lf 15638143177))))))
set_option maxRecDepth 65536 in
private def p2569663 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ba291c24d04e5 0xc9a292c467028e 0x524254452785c6 0x5142314147828e) (w 0x8920a3c14708ba 0x74417341498466 0x3bc17445298396 0x7e40ee40e981d2)) (q (w 0x14ae22b842285d3 0xf321dec4570779 0x14be212852d8892 0x14c628582f90a21) (w 0x111a1f1c3bb07c5 0xb7417744478892 0x14d614881dc8a67 0x111229bc2f906ed))) (q (q (w 0x14ac222453988ae 0x14ee17c853705ce 0xf5a29ec3b7084d 0x85417443d78a72) (w 0x150622b84328a7f 0x10b21e2c3bb0789 0x75419383e90886 0x10b608b813c864f)) (q (w 0x67a1aac3550631 0x10ec1e0454382be 0x22c13c4545879e 0x36406a84668a8f) (w 0x58e0b180088a93 0x9e22a5c18302dd 0x108a2a6c1f103f2 0x48c1d145418a82)))) (q (q (q (w 0xca41a1454f823e 0x154e19483188aa3 0xff22aac41b0831 0x106c1ff45578876) (w 0x15661da83d887ff 0x156e05380ab0011 0x7142aec1250391 0x7541d983ee8abf)) (q (w 0x4a40e343ef8796 0x158e0db83a70ac3 0xf3a29ac28d0a69 0xee41ee43cf876e) (w 0x102622484088acb 0x11142b3c457080d 0x15ae2ac83be8ad3 0x10fe1a083bb087d))) (q (q (w 0x15b61e1856502e9 0xfea1ddc3bb07a1 0x15be114826d0812 0x772086c10d0271) (w 0x159c2094571858a 0x114e22a84528ae7 0xf4a1dcc3b90785 0xeb61e3815b075a)) (q (w 0x71a1e1c3e703a9 0xecc1e543c7836e 0xda41c243b381e2 0x70c08e819e8797) (w 0xb7418d43d38352 0x15d622b83f888ab 0xe022bbc42505d5 0xed42bb457986d2))))) (q (q (q (q (w 0xf6629683d8876b 0x14b60db8153038d 0x13922bbc44907f5 0x7ec182456f8ade) (w 0x125a2bdc347068a 0x5ea051c4d90146 0xd220aec08502ba 0x10e22bec1f903fe)) (q (w 0xa0c25c4439876e 0x4b418e457f895a 0x92413a4581823e 0xf661ec813484eb) (w 0x60e25281830951 0xf6a2c1c0f705d9 0xca418d43b7876e 0x161e1af83a08b0b))) (q (q (w 0x15c22c4c3290741 0x162e15785718582 0x1636057824f056d 0xac2151c2a30345) (w 0xedc213458f815e 0x16461b983a0876f 0xe9a2c9c0f702dd 0xbdc173459584c2)) (q (w 0xfc622783f08b2f 0x51425a814308d5 0x93415b41438262 0x112622484248b33) (w 0xfe22cdc25d03b9 0xc141a145398a72 0xbac1db8172860b 0x16761818380876f)))) (q (q (q (w 0xdd21e8c43f07a1 0x6d405b439d873a 0x6440e2403b8076 0x5fe0af817e887f) (w 0x3c22cfc15f0349 0x97c1d043ef87de 0x168e20d843c8b43 0x169616282090565)) (q (w 0xd5a2a3c5350a8d 0x169e12582b104c2 0x11521d6c3ad01e1 0x4b41d044558672) (w 0x85c15845a9874a 0x57c1ae45ab856e 0x16be16e83568b5b 0x15f41a2833503b9))) (q (q (w 0x15f61968318866b 0xcfa2d1c5a30831 0xc1a11cc2fb0472 0xc8217dc36b0656) (w 0x159420645b18416 0x15822d9c1710acb 0x12222b0c3a90b02 0x12bc16185b5819a)) (q (w 0x156c24445b7856a 0x16de2db84af019a 0xb042dcc38b0975 0x11d22ddc4a7056a) (w 0x82c2db45bd81a6 0xd7418881a48b6f 0x129a2ddc5bb02c6 0x12ec05785bf8716)))))) (q (q (q (q (q (w 0x16ec036835b06da 0x16fa2ddc5b70012 0xdb425d835d02c6 0x16dc2dd830f06ae) (w 0x16ee0d581c48b6f 0x16e22dfc09b08e9 0x2b42da45b986da 0x170e0dc81c48b83)) (q (w 0x12bc06c85610951 0x16b42dc84a68ac3 0x6ac24445b986ae 0xdec1cc8183057e) (w 0x101c22b844508a2 0x20c0d1826d034e 0x15fc2dc84a502ca 0xaac25684af03c6))) (q (q (w 0xdb425c84bb05a2 0xd5c1ae835f06d6 0x12cc2b0830f0626 0x101e2db80050646) (w 0xbec177801f05e1 0x16dc20382dd06ae 0xb6419042fb8752 0xcfc2a082e6880f)) (q (w 0x1032228c2f90466 0x7b4139440d8836 0xf7e1f283de83db 0x76139801d04ed) (w 0x9841ab83090755 0xeaa184c2fb055e 0xbee17d83090616 0xc2619f85a305ad)))) (q (q (q (w 0x40a0f6c01d03d9 0xf960bc817b0036 0xbec2a0c33103b9 0x24604885be85f7) (w 0xbee17d824b0a81 0x75420f844f07cd 0x3640e384a887cf 0x113e17c82e6883f)) (q (w 0xa0413f83e903a9 0x7c0f543e98886 0xe82221c2ef05e2 0x21c2de454186d2) (w 0x81418e45618012 0x16de06d84748b47 0x16ac1c585c1094d 0x15022d5c4af03ba))) (q (q (w 0x16fe25d85b98ae2 0xb5a2d5c2fb0b56 0x129a2b9c26d0ae6 0xc741c585c58222) (w 0xea417d81dd0412 0x16ae17d85bf0b56 0x10440f083ed03a9 0x3c416c83c905ce)) (q (w 0xd8c1b2810706ae 0x14dc1be834106be 0x106c2268429087a 0x8cc17c82d70832) (w 0xae410482ae81e3 0x12bc0f6827d01e2 0x12cc258849d0956 0x12e425a81dd041a))))) (q (q (q (q (w 0xb641ab41e18b56 0xdd41ab43c986be 0x12bc2bf80f087db 0x78410482af0572) (w 0x12cc258849d0956 0x12e425a81dd041a 0xae42c341e18b56 0x104c22282d70a6e)) (q (w 0x12ec104858a8833 0xc9a0f0c1dd03c2 0x106419f8289050e 0xbe425884ab0866) (w 0xe5c16b42878976 0x108c22b8413050e 0x8cc17384510a76 0xc642bf82d903c6))) (q (q (w 0xb442568209095e 0x12e417c81e10752 0x12cc17d84b50b56 0x11d20f0c1dd041a) (w 0x9f41458277010e 0xa2608e8346850f 0xa2411d80d708b9 0xcdc104831d095e)) (q (w 0xa2e19b83aa8513 0xbec0ee828903c1 0x12a40ab845c83c3 0xaba144c0d901ae) (w 0xcdc18a859d04ba 0x10661608540864f 0xdac1ab83270755 0x6dc254432783c2)))) (q (q (q (w 0x161e14a85bc8837 0x12940b8c08302e1 0x5641c584a702be 0xb9c213843b07b6) (w 0xe041c282f70302 0x12b425781e30b0e 0xc9c20c82d10976 0xdac1ab835b05b2)) (q (w 0xc9e0f084b305f6 0x10660a485390a6d 0x9b40c0807b0121 0x10ec222840b06f6) (w 0x8941fc83fd08ae 0x12d419b8305045a 0x12b42bf81e30832 0xbec157820503da))) (q (q (w 0xd7c25983270972 0x784130826304be 0xc941844091895e 0xeac18a82ae87f3) (w 0x2440f0825d06ae 0x15fc11982d687fb 0x104c15782b9095e 0x78c173842308ae)) (q (w 0x7b425a84ad05f2 0x12e42598337062a 0x2441ab82d9064e 0xb041d0409187fa) (w 0x2441d543158976 0x12cc22784b48123 0x3c411983f887fb 0xe5c29d40f185f2))))))) (q (q (q (q (q (q (w 0x3c60f180f108a2 0xff40a485770849 0x3c418a43f9896a 0x12c424e84ab096a) (w 0xc56259835705b2 0x15ea211c3a10975 0x1096182824102aa 0x76c257857f062a)) (q (w 0x24425683a90972 0xc5617d81e1064e 0x106416c82050631 0x12d2078c1e301e2) (w 0x127425580f1084a 0x15fc1d484b30962 0xd7c1b684bb095e 0x12e404884ad062a))) (q (q (w 0xc9c17d81e103b6 0x786144857a81e3 0x24604882d101e1 0x22078c1e30291) (w 0x47420f431580d2 0xbec22a84af023e 0x9a2048c091064f 0x18c03c44198ad2)) (q (w 0x1096168859880c7 0xd9a1cec2610739 0x73410342e585ca 0x56e076815a840f) (w 0xb6a123c1cf048d 0xebc00040ef81de 0x61d8800085b7 0x75621883eb03a9)))) (q (q (q (w 0xb6a1b3c41107e9 0xf8400042db8822 0xb840e880ee8003 0xb8620c853681df) (w 0x6821d7c221068d 0xf860d283b1823e 0xe9216dc2db07a9 0x6d40e343d5825a)) (q (w 0xfd61ba835a87d7 0x22208c0f305e5 0x6b41d3441981fa 0x57c1d8859e884f) (w 0x10c619183188763 0x9aa21dc1230641 0x5c00444518102 0x74033800888af))) (q (q (w 0xe4004453984ee 0x7415782b100ce 0x22c004406784ee 0xfbe19283ee8a77) (w 0xaca0d3c1a70389 0xe822bbc2050142 0xd84211458786de 0x6413d436186be)) (q (w 0x162e17b83428847 0x11d40dc81870389 0x166606c80d30952 0xe9c16582cd03b9) (w 0x36424484a90372 0x9742d042cb819a 0x16860dc81c6859b 0x166606685990911))))) (q (q (q (q (w 0x16ae0fa81f10685 0x16fe1a381fb0689 0xfb2299c3390a65 0xb7418c45c785ba) (w 0xb922e5c3390b93 0xb961bb837d02da 0x84e109820f0449 0xd0c1a281550481)) (q (w 0x16440ec81db066e 0xe841af837705ee 0x3400041db8972 0x17361148225005a) (w 0x9a4136805b048d 0x91c2e684048b9f 0x16e134826d00b6 0x101617d82fd0a65))) (q (q (w 0xca41d3811f08a9 0x2440f781d48ba3 0x9a42e782430806 0x173e25b84ab0962) (w 0x174e0ee824b0121 0x11722eac1e90011 0x8b411a834702aa 0x106e06f841a8baf)) (q (w 0xca42c881d90595 0xdda165c2b90976 0x81a1cbc33f072e 0x17661148225005a) (w 0x154210cc21900a1 0x22c2de4551866e 0x47c18d45618ac2 0xb4412680668bb7)))) (q (q (q (w 0x172410485d280cf 0xbf6299840505fa 0xc401a805108b9 0x7a416b8009046a) (w 0xbec20a81f703e2 0x9a42e483210812 0xb7412182510542 0x2ac167403183be)) (q (w 0x7640484035884a 0x7fc13941f18b8e 0x101604881e50a66 0xd22eec2d10755) (w 0x24410581d703b2 0x2ac2124035849a 0x17862e082b08bbf 0x57420c45e38572))) (q (q (w 0x60417b82f30833 0xeaa2f2c37b06ee 0x10442a545e78672 0xdec1be835105ee) (w 0xaca1a8c4a50306 0xd42208c0b10416 0x14da1a8c4a90672 0x159c2238269069e)) (q (w 0xff22a5c413082a 0xb84205834d0a7a 0xb5c2f1824304d2 0xa2c25a82330a96) (w 0x12e42f384b303c6 0xe34253857f095a 0xea42eb434d896e 0xe2416545d78652)))))) (q (q (q (q (q (w 0x44418e42cb896e 0x111c0ed829d0bc7 0x175c16582d7082a 0xe2425d857f0652) (w 0xea425b838d094e 0x158c25441db869a 0xcbc1b042cb81b2 0xad21b0c3890976)) (q (w 0x17922ebc0b10416 0xd861c684a706c2 0xe9c15a83130345 0xd841a881ad0b82) (w 0x129c2eb83890976 0x17341fb4313871a 0xd8615c82ca86a3 0x5f22f2c3890976))) (q (q (w 0x12941bd81810832 0x9a403d8083069e 0x175c18981df0ae6 0x10741ef838d094e) (w 0x105422384130ace 0xc44177431385ae 0xe7c19f81a305ee 0xe342e243118646)) (q (w 0xe2425d8311063a 0xc4625b838d094e 0x6040bd80630139 0x20c1a784a506f6) (w 0x7dc2b9826900f6 0xa7c18881df03e6 0xb042b882c9053a 0x159c21c84470626)))) (q (q (q (w 0xb5c2098417082a 0x15fc25684b90bca 0xea425b83890976 0x76c25a8233069a) (w 0x27414d82ca813b 0xe2425d80d308ea 0x164204ec34d096e 0xc1418c81d9053a)) (q (w 0x8b411984b50652 0x7820edc2df0752 0xd8416b41f78652 0x76c0fb84b50a96) (w 0xea404e84b303c6 0x15fc25684b9069a 0x27625b83890976 0x20c13582430bc1))) (q (q (w 0x17520edc4130ace 0x172419082fb0236 0x174a0fbc33905ba 0x7dc104820b0baa) (w 0x7c41c58251094e 0xce417e85d10976 0xb7421d85c883ef 0xdda160c339053f)) (q (w 0x20c1c8826b0ad2 0x3f425281db05ae 0x7a429982f505ee 0x82410585d30012) (w 0x94425382c1054e 0x12ec0f8838b0486 0xb742bf84ad0972 0x7dc25a82330672))))) (q (q (q (q (w 0xb020edc2cb013a 0xbc20f4c1f10542 0xeaa0f8c2f503ea 0xd5c1cd85c9053a) (w 0xc220fbc2dd0672 0xc8c17b84b50466 0xc42e4853305fa 0xae40f481f70542)) (q (w 0x15fc256833903b6 0x6c41d34031813a 0x7a606c84a883b7 0x16fa0fbc1ad0345) (w 0x12d419483a7024a 0xb2c25d42fd8466 0x1784165c4a70716 0x7642cc8374860b))) (q (q (w 0xb2c0af835b0122 0x162c1734311813a 0x7641f682d9061e 0x48c0d143138122) (w 0xc4c0f481ad074e 0x3c411284b5045a 0x14f42e082b5040a 0x20c136840b0aae)) (q (w 0xc141d48311094a 0x78c04e857f0596 0x48e25680310966 0x16c13482550a6d) (w 0x10542ba8567088e 0x78c11982d70826 0xe7405681a08597 0x75c0ec835b059e)))) (q (q (q (w 0xe2c253809102be 0xcac0f043058976 0xb2c14584b483c3 0xc425982b90623) (w 0x12e4256857f0696 0x48c04e84ab093a 0xd362cb85508627 0xb9c17b82890691)) (q (w 0x8b41f6853d05b2 0x9b42b981d90816 0xc1425280830122 0xc1615c857f095a) (w 0xc141a4c2c90b69 0xb2c25a83130752 0x127425581230572 0x2741a5857f0972))) (q (q (w 0x12b401884b303c6 0xc5c1ba83588247 0xc160af82b3034a 0xe4c0de813f00ad) (w 0xf8c254818306f6 0x60e2b38445081e 0x60c0ab832b0b7d 0x8d419b845d004a)) (q (w 0x174c25a8041045a 0x824078822b044a 0x241598305040a 0x94412584b90822) (w 0x17042058557013a 0x9a425d838b094e 0x12cc0f181230486 0x60e2bf84ad0062)))))))) (q (q (q (q (q (q (q (w 0xb2a0dec3a903c1 0x12d411982f9072e 0x12ac25d8183037a 0x2741a584b9093a) (w 0x159c222840b0872 0x15fc091824304d2 0x12b401884b303c6 0x12d419b82fc8307)) (q (w 0x8142e980f1044a 0x6f60f182b30b4a 0xcdc19483550b11 0x10841b385d883c3) (w 0x8cc16580ef0426 0xab40f084b507fa 0xd2c24e84ab037a 0x9a4205853d0aae))) (q (q (w 0x6f625981e30486 0xbe416c8431067d 0x78425a83fd0466 0x6f41d482a70966) (w 0x14f404e84b90306 0x90c134840b0872 0x12cc0f1857f0246 0xc420c1c4ad0062)) (q (w 0x48c0c182b90536 0x2741a580310966 0x12b425c849d0956 0xb442f040318afe) (w 0x9241978590813b 0x12ec1c684a7013a 0x27601884b70712 0x9ea091c1670349)))) (q (q (q (w 0x2440f981838ac2 0x19c15882af0072 0xc4168809d049a 0x2762d582728073) (w 0x110429381d305c9 0x41c0b683b3085e 0x111c1a0853706fa 0xc2420b84150872)) (q (w 0x12ea0b6c2f905ae 0x84e1c581bd8692 0xb2e0fc81ff0aa1 0xe425b83890379) (w 0x79c0b181a4837b 0x7e40ff834285cb 0xc5c18782e504e6 0xfb416780ad084a))) (q (q (w 0xcdc01a81d703b2 0xbf612682d10122 0xcdc19482cb0139 0x93416882fd0ae2) (w 0xfe40ef8182813b 0xb640568425040a 0x75c0ec83ed059e 0x12e40488405006a)) (q (w 0x16da0c1c24d05a2 0x5b217ec2730522 0x12cc119849d0962 0x82c212416d896a) (w 0x5b414380090162 0x122417e81e703ca 0x60c1c785710592 0x6f41a5824d013a))))) (q (q (q (q (w 0xe415c8213094e 0xc601884b905a2 0xe608d80a90345 0x12ca039c07500e5) (w 0x444190409d8a66 0x5b608881a28237 0xc9419f41838352 0x57c0bc41bd8462)) (q (w 0xc601884ae8427 0xa1e16382c303b9 0xf0a161c43b0631 0xc162ec82fd87e2) (w 0x3c414081e3041e 0x154212bc2570466 0x8b411984b50602 0xbbc00f80fe861f))) (q (q (w 0x9fc16b401f85e2 0x7cc22143118576 0xa540ee42ef85de 0x6340e44295852e) (w 0x97410d82e88627 0xcbc2c083a684bb 0xd3e0c6838685d3 0x15f21aac0a70561)) (q (w 0xcbc0ed435b8412 0x68c036816683b7 0x76c2534361833e 0x12dc1c484bb071a) (w 0xe46088831e86fb 0x12ec257834906f9 0xb7a1a4c4b70712 0xa5c2de437d8672)))) (q (q (q (w 0x600083f68727 0xe5e19781bb074d 0x7cc17782710121 0x9c629982dd0672) (w 0x2441cdc1f504e5 0x57c088819e873b 0x934168839c8767 0xc9e17f8326873b)) (q (w 0x16e21e1c25106b9 0x106c24443e385f6 0x3f40be43f18376 0xe6c2b840fd8112) (w 0xe6e033824d05a2 0xc4126828f0121 0x8cc2ec43f98692 0x108419b8367096a))) (q (q (w 0xb9c16c80ef0632 0x9a420585570a7a 0x8242e584b303c6 0xbec2e98243041a) (w 0xbdc0ff834b0122 0x12b41a4827d095e 0xe4c048420d87f2 0x176411c82fc86cf)) (q (w 0xb5c188820f072a 0x155c21c841501e2 0x90c134840b0812 0x12ac258823306ce) (w 0x12cc0f1827d095e 0xd24018820d04e2 0xd0a107c3f9095a 0x2440fc82fd8656)))))) (q (q (q (q (q (w 0xcd21b3c3370692 0xcdc1b382590512 0x834257820f096a 0x12a40da841e841b) (w 0x16a107c0d90512 0x83425d42898622 0xfdc0e985d8841b 0x15d42b385cd00b6)) (q (w 0xb5c2b9841300fa 0xcd6197854080fb 0x12cc0f1807d0572 0x7fc187847504e2) (w 0xfe425683e3052e 0x12bc1a5849d0956 0xd24106803104fa 0xae41ea854080fb))) (q (q (w 0x77c0f1809c841b 0x9a41228350813b 0x15d42b385cf0bb2 0x15cc1848413064a) (w 0x8cc24e84ab05ae 0x6f41f380ee84e3 0x15d4224843305ce 0x69c1cc40ef87f6)) (q (w 0x634229838506be 0xc940de84a9086a 0x11d4077830501b2 0x9c4140827f050a) (w 0x8cc19384b303c6 0x12ec1a584ab0962 0x3be1ce84ad05ee 0x174c17d82090bc5)))) (q (q (q (w 0xa220d3c301066e 0x15d42b3855504ae 0x78c19f8433087a 0x8cc07784b3072a) (w 0x12b40d384b5064e 0x12ac25882f7073a 0xe2c253834b093a 0xc5c17240ef8976)) (q (w 0x14e40b1842506ba 0xd400e809104e6 0xd6033824d05a2 0x74c1228001040d) (w 0x16c134802d001a 0x15d42b381490452 0x8cc16b85730826 0x3601e804e8003))) (q (q (w 0xa1423a834f03d1 0x12741a5809d0002 0x129c01a84ad0956 0x12bc07784bb0716) (w 0xb6018834900fa 0x89419581110b45 0xcdc16b84130aea 0x69e19b82fc8123)) (q (w 0xd140aa80e708b9 0x11d41a784a90656 0x69c1168091050a 0x27401684b5066e) (w 0xe2c2538035095a 0x12bc03e80ef0976 0x12ca016c0310692 0xc1410282390582))))) (q (q (q (q (w 0x12c42ab84390292 0x173a01ac2330956 0xd2c01a840b05a6 0x27415e82bb072a) (w 0xb415c8067095a 0x12bc03e80ef0976 0x12d201ac3490062 0xafc2448035041e)) (q (w 0xb625784bb005a 0xc2419183f10745 0xb2406f8488806b 0x63425483f1074a) (w 0x12b401a828508ea 0xe1425782330736 0x1f41b4838105ee 0xd6018802d0692))) (q (q (w 0xda41c0830107c5 0xc4016834900fa 0xda41068035096a 0xb60188349005a) (w 0x1142018c32f0745 0x62c00f4035850a 0x161c0ee401f870e 0xb3414c40678ae2)) (q (w 0x71203ec3290596 0x5440e340918312 0xb2c16681dc813b 0x9441aa40ef8652) (w 0x6f617c8340834f 0x74e1b2836307dd 0x1ae00d806b0011 0x68a0f4c38b0979)))) (q (q (q (w 0x9641ab4207815a 0x83e16e820d84be 0x4ee09d811d0279 0x14da09ec15107d5) (w 0x7fc0ee4239888e 0xb7419c820f05de 0x68c036819e841f 0x894108833e848b)) (q (w 0x10cc21483ff0462 0xf4409942118a56 0x8c610a8240844b 0xbd2120c16506b9) (w 0x7d413c40ff81fe 0x6417a425783fe 0x3dc2854259802e 0xa26180834284e3))) (q (q (w 0xe8c1508199063d 0xe7c15142998742 0xc841d482b28547 0xc2c15383aa8577) (w 0xe940cd82ba857f 0xa6c1d2419b8546 0x66c18681990756 0x1c40b28299057e)) (q (w 0x6661b4835906ae 0xc0a0cdc1e30451 0x9c4262429983fe 0xa8e041826a84e3) (w 0xaee27380d708c5 0x77410483310721 0x82160c07102ca 0x155c1158041011e))))))) (q (q (q (q (q (q (w 0x9f40f182690816 0x155c02382268043 0x3dc119816f07b6 0x130c25685050a02) (w 0xd2010c1810042 0x132424080810b66 0x8401ac5030a16 0xeac004833b0202)) (q (w 0x56410282a70416 0x8603881810486 0xc12047c5930059 0x8cc0008311057a) (w 0x131c26584c5099e 0x104c047849f0982 0x102c2b383df0aae 0x9f40f18269081e))) (q (q (w 0x11f406985008003 0x46c19d80350002 0x7cc14b82010042 0xd2c12682c103de) (w 0x83412181590332 0xa641c181650302 0x61ac835700e2 0x1354010c38b0a25)) (q (w 0xce4153829e806b 0x600083570bce 0xcdc153811b02c9 0xd5c03880010516) (w 0xcac18d400186b2 0x152415d408f866e 0xd5a08dc0590203 0x444190831b057e)))) (q (q (q (w 0xd641ab807102ca 0xc7c15681a282df 0x836088812f0256 0x46a14cc233044d) (w 0xab40c181a3024a 0xab603881650222 0x4b409481c70235 0x7ec10682ad063e)) (q (w 0x5bc19c859d0406 0xe040b28111011e 0xd641ab80710002 0xc6c09681a28003) (w 0x5be1da83fa8237 0x13ba106c1e301e2 0x115a156c46d029e 0xce09c81370066))) (q (q (w 0x91608581a3048a 0xdca019c0af0065 0x7aa057c3a304c2 0xb7417a41eb83e2) (w 0x13ac0f184e484c3 0xcbc05781da8577 0x16541b940af8362 0xaf6013809883b7)) (q (w 0x43c15fc32f0635 0x76c1b842c18676 0xb3619c82f283b7 0x10b2169c3690745) (w 0xa142b942e58676 0x91619d824485e7 0xaca17dc10f011d 0x26217ec20b0156))))) (q (q (q (q (w 0x6cc10343058052 0x70e0d681c28613 0xac211ec23d03b9 0x7ec183430b815a) (w 0x9cc0fa81ec861b 0x5e4034816883db 0xcec1d5430f82fa 0xc5e19e83aa8623)) (q (w 0x148a192c0d70989 0xb8c0e9432785a2 0x144c066849a83a7 0xd0e00a842285c7) (w 0xc1a1a2c1e30a31 0x119a178c2f103e2 0x7ac17a4307846e 0xcce19983a683d7))) (q (q (w 0x720d5c1ab040d 0x2b41594207849a 0xd260d481c48567 0xc7a1a8c40d04dd) (w 0x5ea1aac31d06fa 0x6e0af82130036 0x9dc13d81f30b35 0x4442a180ae82f7)) (q (w 0x78c02d41f38352 0x84e297813280b7 0x116213bc0f7076d 0x119a06ec0dd01b6) (w 0xfea067c0cf01a6 0x7fc193427b8ab2 0x11c115436383ea 0x5ca1b3c1e306cb)))) (q (q (q (w 0x44415f43698106 0xbb41028406857f 0x14ea1b8c1e306ce 0xe242874373810e) (w 0xf7c1b4437d8a26 0x50c0a384ec8703 0x139406c85008287 0x45e08b8308828f)) (q (w 0x22184c0b10011 0x52c1f54383814a 0xe4e09380b68723 0xe561648129074d) (w 0x4121ccc32f074d 0xe342834105802e 0x4bc05e439b89a6 0x4be19782d2817b))) (q (q (w 0x16e20a0c14103a5 0x74e14b8295065a 0x4ca1cec2dd0331 0x11c062439f827e) (w 0xed60388164874b 0xd1a1dbc2c9072d 0xc721e8c329066e 0x8f21eac11d0252)) (q (w 0xa5c1c3423b8476 0xf0a11ec18b05fe 0x4f40a343c382c2 0x56e16d815a828f) (w 0x4e216dc38909dd 0x45402483e3829a 0xf9e2a28134822b 0x73e0e581cf04dd)))))) (q (q (q (q (q (w 0x3b6076805d02b5 0x56e05681af02d9 0x160a0b6c3310639 0x4b418d433183c6) (w 0x46e088811a87df 0x5b6104811102d9 0xaa184c3090761 0x8cc235402b8406)) (q (w 0x42420343b1846a 0xd9c09a82ed040a 0xf8a1b3c0f703c6 0xe2424243e38216) (w 0x18a1fbc48707e3 0xb44272406384c6 0x84e10982ea87f3 0xcca1fec38b08e1))) (q (q (w 0x74c1e543338376 0xe74088836083a7 0x2a60548382880b 0x46a1c1c03d0175) (w 0xe40b1411b8752 0x8c41a341a18342 0xe2c26d42318b7e 0x6ec1c144078a3a)) (q (w 0xf940bb809e8707 0xdbc0ee823d0406 0x62c14a8387070a 0xdbe1fe846082ef) (w 0xb4a1fec38909b9 0x5d2208c32f0376 0x56c24a43d987b2 0xdc20adc0d90196)))) (q (q (q (w 0xedc24a43718752 0x13541c585130196 0x116a0adc0d902b6 0x16a20ac0df01ce) (w 0x176a02dc5750ace 0xed41ac44178752 0x6c4202435986ae 0xd461a883dc8363)) (q (w 0xd9e1d4804706cd 0x13b215fc3a9057d 0xc842c282050532 0xafc26842998752) (w 0x6660cc84ef071a 0xeec2ab853d06cd 0xe021b3c40f0816 0xcc41e5842b0302))) (q (q (w 0x13c40cc82d905be 0xd9c136827d0506 0x13ac07b84e70576 0xfe425f808304ca) (w 0x155c29e83708333 0x5d41ec83db0212 0x66a1b8c08301ee 0x754214822f07fe)) (q (w 0x91c16c84030662 0xdc40ac806106ba 0x9bc140827f0486 0xd9c04182bb04da) (w 0x13bc16884e5008e 0x13a40cc84f30712 0x13ac25484e709c6 0x118a030c15b097e))))) (q (q (q (q (w 0x8b411a834702aa 0xe7c02b41558752 0xbd412c801101e6 0x8d423183a901fe) (w 0x8ac11381df045a 0xae415a40118952 0x3fe11382d7040a 0x7e1d482ef003d)) (q (w 0xe2426882bf09e5 0x5b42684199871a 0x13cc1b5838b03ba 0x664277839d0002) (w 0xea4168801f05fe 0x13ca000c15b00c2 0xe341c484d10362 0x18400082dd09de))) (q (q (w 0x334247400182b6 0x3341db848e803f 0x28408d416d89ce 0xb742548047018a) (w 0x6c625f84e50106 0xd74190819d01fd 0x4412182050446 0x155c209826b04da)) (q (w 0xf041de8409079e 0x139416e83a9077e 0xb440d8401185a2 0x139404182830022) (w 0xe2c27784d105a2 0x13c40b684f30712 0x12a427380470002 0x6030815b097e)))) (q (q (q (w 0x56c277815b0331 0x2bc279401185be 0x1861c6838909a2 0x134400d815d0611) (w 0x74c00dc4f30716 0x2be000815b0316 0x8cc105855309d9 0x224042856f0012)) (q (w 0xa6207fc3a900f6 0xf3c2ab81350212 0x15440fe809e8213 0x77427682f70596) (w 0xd7c1b6853706ee 0x102c134824306ae 0x5f407981090896 0x9941d4835b01fe))) (q (q (w 0x3fe14184eb03c6 0x8cc29e834d09d9 0x9b42b7840b045a 0x42627581e304ca) (w 0x8b411983d109d9 0xffc099819b027e 0xbb421584290776 0x42403d817d01e6)) (q (w 0x13ac0f180ff05b2 0xe9a00dc01b0506 0xc6420b80ff853a 0x55427641098752) (w 0x155c29e819b089e 0xa7418e415583c6 0xdec1af854f0742 0x42416c81550896))))))))) (q (q (q (q (q (q (q (q (w 0xea41c584f3065e 0x6920aac28309d6 0xecc08885810556 0x6040aa84d102be) (w 0x13c427383a90036 0x400880af008e 0x56c1fc815b0952 0xc5410582e88023)) (q (w 0x3f41d4817d02f2 0x6e11e85710316 0x6c0bb820905d1 0x6e11e83a90ae2) (w 0x46a057c2db09e5 0x134207ec5ad0552 0x3f607e811b8716 0x6c27980af05ba))) (q (q (w 0x6e000801102b6 0x56c00d806109dd 0x1861c684d08037 0x2be16e832f0211) (w 0x56c05780fd09e5 0x4400d82dd0002 0x46066848c8003 0x6e06680d708b5)) (q (w 0x2057c1b70139 0x8c42c040fd8abe 0x147a084c3a90656 0x13820aac38d0716) (w 0xb740aac15507fa 0xcac08f808f0af6 0x6341d48157038e 0x23c08481c6811f)))) (q (q (q (w 0x54c00080fd0a5a 0xa411f408f8002 0x15602a804f042a 0xb7c15381d907e9) (w 0xc3410a82cd047e 0x3c00c816500b2 0xdc0268005002e 0x4ac2c0841700aa)) (q (w 0xea40e381b7025a 0x407e818d011e 0x1361e38000806f 0x6d402ac01b0069) (w 0x401b804d038e 0xa7415580ba806f 0x3f41ea8127037e 0x1361d480370002))) (q (q (w 0x13402a829d0ac5 0xea401b815107aa 0xf540e340378002 0xea40d481830556) (w 0x125201bc0370002 0x61c2ae404d8192 0x61c0e28001006e 0x272000c001006e)) (q (w 0x39427640378352 0x34c23c40558906 0x334239408f81b2 0xe3428d40fd81a6) (w 0x6240f9410989b6 0x11cc071845a824f 0xe3424240dd81ba 0x34c22c40e388ee))))) (q (q (q (q (w 0x46c279415781ae 0x5760af83d282b7 0x5fa0afc1a90765 0x6d41c94165802a) (w 0x5de0da81c482db 0xcbc0ed81b70061 0xf9400281688063 0x121a002c30f0206)) (q (w 0x34c081c4770716 0x13641c5851882d3 0x157c0c3810282f3 0x5f607e83b701a6) (w 0x157a0c4c2330335 0xfc20bec17d030e 0x34c243817d02be 0x57c0c3834882bf))) (q (q (w 0xa941aa415f82fa 0x4a408e842703ee 0x5f40af81c302ba 0x49e0be815f024e) (w 0x50a0aec2d1040d 0x49c1be41318262 0x57e0f184d88287 0x11820bec38d09a9)) (q (w 0x126a0ccc46d071a 0x5f4287419d818e 0x6dc018814282fb 0x6dc04840318286) (w 0x150a018c1430062 0x49c01a4091823a 0xc40e380910287 0x2460e784f48063)))) (q (q (q (w 0xc601881a90285 0x13520a1c11d038d 0xb20d8c4d30506 0xa0c11c41bf8622) (w 0x6c02684668387 0x144c14185088037 0x31e0638494809b 0xde41a08141067d)) (q (w 0x3a617c852901d2 0x33a0a0c24d055d 0x49c0e3847f02a2 0xc40db855f030e) (w 0x145c1c684d88063 0x61e0d884de824f 0x13ba024c0490219 0x78c134410d871a))) (q (q (w 0xcec08c85b08363 0x7e06c801e8233 0x13aa0e7c2c90561 0xcec02441d381b2) (w 0xd141c5815e8093 0x1b4037835c82bf 0x39c072845880db 0x39608684d080df)) (q (w 0xd52073c24f0b1d 0x5413c410d823e 0x32c22d411f8032 0x33c23f40d581aa) (w 0x38423340cf82ae 0xeba037c06f08fe 0x38610b83d50436 0x3d60c280f502e5)))))) (q (q (q (q (q (w 0x12520abc1e70a8d 0x7e00f84e70196 0x117a02ac23300a9 0x3820c2c46901ee) (w 0x11411240e1866e 0x13b42318131046e 0x75606c84c48263 0xc0a0edc0f707b1)) (q (w 0x4f424c41e784ae 0x13bc06b80cd08da 0x8741aa41f381b2 0x7ce0f9850e83ef) (w 0x13ba086c10d074d 0x33406c84990b42 0xf5409280fe83fb 0x68207fc3a9065e))) (q (q (w 0x4ac02c40a98152 0x34427341a1824a 0x1bc2734207811e 0x99c115406f81ba) (w 0xfba06ec3ff018a 0x140210bc3a9021e 0x51e0a38493019a 0x51c23280d70a01)) (q (w 0x4e40828136828f 0x1c60388166820b 0x47409482d306c1 0x4e610482b2826f) (w 0x9ba0b3c0d90a19 0x85410c421b8106 0x55e0eb81568433 0x11fa052c0a5016d)))) (q (q (q (w 0x7da047c08f040e 0xc1c28641f7842a 0x13c08042078762 0x8760698476842b) (w 0x8626a81b70041 0x4ea063c0c708fd 0x3e419e81eb04b2 0x4ee00b816481f3)) (q (w 0x13a0b2c2830a6d 0x7412481dd004a 0x73c00f4025823e 0x88e2bb822a83d7) (w 0x35424780c908c5 0x13cc06c85128193 0x5061688140844b 0x4da073c2d101cd))) (q (q (w 0x5bc0cd4137824a 0x57c173416f83c6 0x3f406342278a56 0x3f60878104818f) (w 0x33a076c16b01d9 0x97c1ba422d8002 0x4f41c8822c845f 0x1260a68048845b)) (q (w 0x1332118c35102e9 0x38a11ac4bd071a 0xa540be823781a6 0xcb4162810c8473) (w 0x55411c810d8412 0x43608681548473 0x8da11ec3b702a9 0x7f211fc17d0002))))) (q (q (q (q (w 0x7f606b80d9055a 0x1344246818d0b85 0x33407181fd071a 0x5f40aa80d901a6) (w 0xcbc03341fd847e 0x38a11fc10d02aa 0x8d416b818b050a 0x8342ba80f70826)) (q (w 0xa84139839b01e2 0xe141aa82b9040a 0x7f411c854f0b52 0x38e1198155065e) (w 0x4ac01280d50261 0xe9c0048125036e 0x51c0f682a1049e 0x1411a80f7041a))) (q (q (w 0x8f41aa82050416 0x49c0be82f70212 0x554160802d065e 0xdcc11b400585be) (w 0x662012c11303ce 0x116020804500a6 0x3dc11a8031003d 0x941cd804502de)) (q (w 0xdfc002811d0242 0xb04119802d01c6 0x7d410182df024e 0x5f411f82ff03f6) (w 0x43411c815505ee 0x1608481fd047a 0x1342012c08105e5 0x7cc1c6848d01be)))) (q (q (q (w 0x8da022c17d047a 0x1411c8045069e 0x10540be400582fa 0x19c0ec82890476) (w 0x14b419b832901ca 0x554086823d000a 0x1160f484ce800b 0x772029c38b09e5)) (q (w 0x19e002836b01c2 0x1202ac05505ad 0x6840374081825e 0x7e410081bb036e) (w 0x1be0408571052e 0x80c0fd81a10191 0x1bc0db81bb0af2 0x1be04080050ae2))) (q (q (w 0x206142817700a9 0x104c2b3807f04d9 0xa14167808100ff 0x7640eb828b0572) (w 0xbfc1b1814702be 0xd40378103000a 0x82c18f408180de 0x224094811d0012)) (q (w 0x40401e809f00b2 0xc417382d90786 0x9b416a819a8113 0xffc206809f00f6) (w 0x51c02380890852 0xc4401682cf006a 0x7fc17b81d903ae 0x7ec0af81790406))))))) (q (q (q (q (q (q (w 0xbfc0378363028e 0xeb203dc081000a 0x65c02f816b09ae 0x3140ba826f01d6) (w 0xf141ef840d026a 0x10ac21481070776 0x11c13b82eb0426 0x135a02fc08301ee)) (q (w 0x6fa040c5150716 0x57c03d804500be 0xbfc1b18179028e 0x1bc002834b05ee) (w 0xb74173817880bf 0x8cc276407b85b2 0x51c14783268113 0x140ef853302be))) (q (q (w 0x35610585de8193 0xe1a070c0d909a1 0x8cc20340e380be 0x40c01a8147004a) (w 0xae40718297051e 0x1bc02f80c90516 0x40c03f8146804b 0x9f414b828f00aa)) (q (w 0xae401a83870062 0x11402f80c90516 0x13ca012c06f004a 0xe2c24d855f01be) (w 0x1bc01a8025050e 0x1561438010808b 0x940378035008a 0x17e0c68102808b)))) (q (q (q (w 0x11406f80db09e6 0xe2c143849b006a 0x6340b4407f80de 0x32406c84f28193) (w 0x1fc012838b006a 0x17c268402580de 0x11402fc0d901a6 0x960378025006a)) (q (w 0x35c230813d01c1 0xd40eb81d9059e 0x43c1ea8104808b 0x1fe1d480010316) (w 0x11601a804500a9 0xea4197858105a5 0xa740028045004a 0x5a401a4045804a))) (q (q (w 0xb8a064c06f00ab 0x32406dc295058e 0x38e03780450716 0x38c1c2807f02d1) (w 0xa7414d80050b5e 0x38e0378025006a 0x19e071830100cd 0x176416b83e907e5)) (q (w 0x10a4108841307fe 0x8cc16c807b044e 0xbdc03384070586 0x5e40af807f070e) (w 0x51c1d482b9053e 0xe2c27f808105a2 0x9401a829d008a 0x36c064800500de))))) (q (q (q (q (w 0x1141c5806f0192 0x17c06c8052804b 0x5dc1714045831a 0x5dc246405389e6) (w 0x364029838b09a2 0xd40228035019a 0x9ec1b4404580aa 0x12341c5849a80a7)) (q (w 0x9419a804480ab 0x1d40524005800a 0x12c011800c804b 0x13ac0de84f0808b) (w 0xee406e405f89da 0x1be2b580c480cf 0x1b203dc1430345 0xce4130406d85ba))) (q (q (w 0xb44126834280ff 0x155c11180c48103 0x9b4207840b078a 0x22403e84f2814b) (w 0x155c0cd838b000a 0x134427384e50816 0x5941e4844e80fb 0x13c427980ef09da)) (q (w 0xa541c5844d0852 0xabc102820900ce 0x134403e81b10486 0x20c06084bf02fe) (w 0x13ac272827d014a 0xe62033c2bb09ce 0x6c412182b10166 0x1044278407d8506)))) (q (q (q (w 0x90c10d407d80fa 0x139409d830b097e 0x1f4279811b0102 0x7c27384eb09ca) (w 0x403380990576 0x20404781010096 0x5c007801900fe 0x56a033c041002a)) (q (w 0x81415781e10566 0x155c0cd822b0112 0x13ac27280670816 0x415d801f09ce) (w 0x20404781010096 0x10400b801900fe 0x8c401780ec80cf 0x3dc12180c506d2))) (q (q (w 0x2b425f82b70106 0xe2c10284d10276 0xf141ef85570456 0xd2c020840f0816) (w 0x204272800b09c6 0x13cc0bf811a8017 0x604029402f8592 0x9f416a809f0336)) (q (w 0x12fc04180f704da 0xb24279800b005e 0xaec016800100ce 0x40400f808f0096) (w 0x13ac04084e509ce 0x5c007801900fe 0x2a2005c041002a 0x2e00584d1035e)))))) (q (q (q (q (q (w 0x2c1c583b709e5 0x3ec178400b803e 0x78c141826c801f 0x5e13180bc802b) (w 0x660a581ad0489 0xc40e38137087d 0x35c288402f835a 0xf5c0b8405388de)) (q (w 0x35c141845f06f6 0x20c021806e80cf 0x19c262846702e2 0xe8c0ac835f00a6) (w 0x63409480a1033e 0x1ec01b81430302 0x6b40a381c5038e 0xbc00c8031005a))) (q (q (w 0xbe1ae81f28033 0x19e12182d906a6 0x7ca037c14f0625 0x9340f9407b88aa) (w 0x1fe16e81f280fb 0x7ca052c16303e5 0xd2c12940a98496 0x2f612881f28167)) (q (w 0x7ca060c16103e5 0xfb40f940c98b4e 0x3762e381f281b7 0x48a071c1a703e5) (w 0x83c0f940e58696 0x3b60ae81f281d7 0xd52077c24103e5 0xd2c1b040f18696)))) (q (q (q (w 0x40e1ac81f281f7 0x7ca083c34b02a9 0x167c0f941098282 0x46e1a581f68227) (w 0x432090c34b07ed 0xd2c11e410d8696 0x35606a81f28247 0x7ca036c06d03e5)) (q (w 0xd2c038400b8016 0x20604081f280e3 0x1312092c56d0189 0x117a093c48b019a) (w 0x4f425f4129864a 0x49e094812703aa 0x1352094c2090211 0xba06fc48d01be))) (q (q (w 0x98c031807900ca 0x16c12a81b080c7 0x148202dc5670466 0x24c0bb404d809a) (w 0xc4001808d0076 0x20c04840038156 0xe44271403b89ea 0x29c05c406581b2)) (q (w 0x19427b4079850e 0x194066849080cb 0x34c23d406589ee 0xa2c27b80650002) (w 0x7440e5858280cb 0x2460a484f6811b 0x23427c409387fe 0xd941fd84490672))))) (q (q (q (q (w 0x13da046c1cd0396 0x34e000847b01a6 0x12ac069808d0755 0x2462ab8090811b) (w 0x13f422780930851 0x7440e681cb000a 0x34e03284fb09f2 0x4ae16883110119)) (q (w 0x13ec0e681cb0125 0x102401d409380ca 0xb94020822b07f6 0x4ac069808d039a) (w 0x24c21482ed01e6 0x10627c81cb03a2 0x72c01d80910815 0x177403284fb039a))) (q (q (w 0xee0468041067a 0x13da020c2090585 0x130401884e301b2 0x4b40e3403b8076) (w 0x52c087810500f6 0x19601881910002 0x89203dc0b101c9 0x39a046c3890062)) (q (w 0x394034807102f6 0x23408382d1034a 0xe2417140718412 0x41c03880ad0123) (w 0x1634046807a80e3 0x1ee168810700e2 0x34427981a901f5 0x9240ee81570242)))) (q (q (q (w 0x23403d8009003a 0x41c038858d0712 0x2b40ce401d85a2 0x48407281070712) (w 0x1634046801d0a6a 0x76168810700e2 0xe24110813905c5 0xb44083807101e2)) (q (w 0x444083401d803a 0x59c276401d803a 0xee01d805a80e3 0xa02dc0ad0225) (w 0xcec07e4003800e 0x3e19e800e800f 0x1ee1b780d70069 0x364171822d09e5))) (q (q (w 0x8c10c408d8a26 0x11c409e84f28127 0x144c17180d701b2 0x34606b846a8163) (w 0x31a069c07f01dd 0x47a067c0cf027a 0xf400480bf012e 0x55c006828705a2)) (q (w 0x3616880090046 0xa1c04a854d00b1 0xc05580bb016e 0x33c168803d001a) (w 0xc12006c1b50382 0x21c03a80790522 0x54406781b5001a 0x86010809c801b)))))))) (q (q (q (q (q (q (w 0x8406681b700a9 0x2740d4809d001a 0x21c0018008801b 0x86006801b019e) (w 0x6a02ac1b50035 0x3402a40598ab6 0x4c13a81dc80f3 0xfc29a8099004e)) (q (w 0x2e405f80590116 0x6c06782d100f2 0x22c15e4027801a 0x5b40e3403f8522) (w 0xa1c01f805900aa 0x9c006801b019e 0x6c0a983ea804f 0x35c238403f801a))) (q (q (w 0x4c01540558a26 0x4e168809f04f2 0xd3c00980030a75 0x9c03a8293031a) (w 0xe006801b019e 0x4e067808b0041 0x6c2dd838f00f5 0x35c2344021801a)) (q (w 0x7414381288057 0x7600d81dd071e 0x112421980e90055 0x8a41fd8575088e) (w 0x7bc0f28207008e 0xb4413c81df003a 0x4c001805300ee 0xfc06880970302)))) (q (q (q (w 0x9c0108391005a 0x76006801b019e 0x142c29882710425 0x149402182d10bce) (w 0xc40018391005a 0x9e40ef850d08ce 0x3400d803f003a 0x33c0138021012e)) (q (w 0x71a001c01305a2 0x15400d81b9072a 0x13a001c00d0006 0x14d2006c057043e) (w 0x42404781010126 0x4e04080ed0006 0x4c1438291011d 0x4e001801f01da))) (q (q (w 0x23c00f8157050d 0x4e200ec00305a2 0x48c001801f05a2 0x7c00e80130a6a) (w 0x142009c003011e 0x8c009803d023e 0xb44047801f0202 0x74c28540138006)) (q (w 0x8607084d4803b 0x23a013c0030201 0x9e00180270046 0x3408e811b01d9) (w 0x1dc08f815703ba 0x23c013808b0132 0x4041688013003e 0x974157400d8006))))) (q (q (q (q (w 0x23c006828d0a7e 0x9e16880030026 0x3429a810d00f9 0xacc0138003011e) (w 0xa3429f825d003e 0xc009808f001a 0x7ac058400d85a2 0x7c168824f014e)) (q (w 0x37c03040138006 0x22013c123071a 0x841c5801301aa 0x340018027003e) (w 0x9401c80088027 0x4c006803d035e 0xc080801f011e 0x23c11680c68007))) (q (q (w 0x5d40ac8066801b 0x1252009c0f70662 0x6404640258592 0x52c003402b8712) (w 0x45c01040398062 0x7c1c4838d011a 0x41a01ec00d0002 0xe4401e801b015e)) (q (w 0xac0068001007a 0x26a015c2d1007a 0x8bc004802f00d2 0xa9c0c782c100c6) (w 0xbec0818119001e 0xea403f82c301f2 0x34000802b05a2 0x5c1ba400f800a)))) (q (q (q (w 0xb0418d82ab053a 0x43c07c8103042e 0xb441d4807f0586 0x3c00680010056) (w 0x29c039400f800a 0x2405e80c1010a 0x4040a68049008a 0xac0068001003e)) (q (w 0x407f8006802f 0x1e00b800f001a 0x1c046838b0041 0xcc05283e0800f) (w 0x4541f1814d0096 0x401583a90216 0x1e0038101001a 0x6c0a780650391))) (q (q (w 0x34000802b0752 0x8b4003400f800e 0xe4400d400f801e 0x34000800f00de) (w 0x1e1888001800e 0xb2006c0010515 0x41d5400f800e 0x1b406940178672)) (q (w 0x403f80c90152 0xae00083168043 0xe5a019c2c90665 0xd400f80cb004a) (w 0xec0e1402581b2 0xd61418433086e 0x2d4170824303d5 0x51c1d083a706be)))))) (q (q (q (q (q (w 0x85400082c90006 0x17c19f813f0646 0x13b404482f9006a 0xbf400480230066) (w 0x2c11282c901c6 0x128c15d80270716 0x5c275801f09a2 0x139c1418101011e)) (q (w 0xc0a3802509e2 0x64c0ba40098002 0x1040ee400b826a 0x8400580f303e2) (w 0xb4018833900fe 0x135409180108017 0x1ac04f4023871a 0x5cc0ac8181005e))) (q (q (w 0x7c401480f302ea 0x82c10480eb03ba 0x2a012c07f0672 0xa8c20783bb07be) (w 0x11c02680db0486 0x51c01881270106 0x1401680230006 0x65c1ec400b8716)) (q (w 0x51c04180c3032a 0x64c1f340278006 0xa60238125018a 0x7740f880f3004e) (w 0x20c010800b06b6 0xb40018147024e 0xc4011833900fe 0x1594151400b8056)))) (q (q (q (w 0x3741618243004a 0xedc03f83390106 0x51c0108005030e 0x118401881270006) (w 0x1354008821d01ae 0xe4005c00b0046 0x5e416483828043 0x9c0ed81850146)) (q (w 0x2c06b8021005a 0x49c00181470106 0x65406180a10062 0x76c0164023832e) (w 0x65c011850b000e 0x20c00580c3032a 0xc40938003028e 0x5e41db8496800f))) (q (q (w 0x3dc01440238016 0x51c04180cd0046 0x1c01881270006 0xa2011c021005a) (w 0x84016802304e2 0x51c0938083000e 0x1e00580310006 0x5cc02e816b0759)) (q (w 0xf7c1d280f502ea 0x3dc00a840f078a 0xe440418123005a 0x135c00181470022) (w 0x12f400584d90942 0x1426f84d50062 0x40e74007800e 0x2e00181468003))))) (q (q (q (w 0x2e412d80750165 0x22000c2c90002 0x6ac002c005000e 0x260888004800f) (w 0x12008c0ad0009 0x60c00240158366 0x8e01b80048043 0x1200cc0190009)) (q (w 0x4400f400580b6 0x7c00a8000804b 0xe24112808f0006 0x4c13740018042) (w 0xc00c80908027 0x2008c0010022 0x4a000c011004a 0xf7c008c4090892))) (q (q (w 0xaec0c4840107f6 0x2c001800f008e 0x2c041801d09ce 0x1c2001c127002e) (w 0xe001800d801a 0x4cc1e685590021 0x3c005804703c6 0x49c0058083028a)) (q (w 0x7400180d904e2 0xe006800f002e 0xc00080090009 0xe0118001803e) (w 0x6c0008009000d 0x6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2569663 : (runProg 5 (evenMask 217) (s2569663,get4 s2569663 0) p2569663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h79 h86 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569663 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1840 98),Z3688,(R (R u1 Z18 1) u2 2)⟩,⟨Z522,Z2228,Z3934,Z522⟩,⟨(R (R Z965 u81 81) u84 84),Z2690,(R Z4115 u112 112),(R (R Z965 u81 81) u84 84)⟩,⟨Z1394,(R (R Z3118 u123 123) u128 128),Z1394,Z1394⟩⟩,⟨⟨Z139,(R u98 Z1948 98),Z3773,Z139⟩,⟨Z618,(R u109 Z2307 109),Z3985,Z618⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R u117 Z2752 117) u125 125),Z4167,(R u86 (R u82 Z1108 82) 86)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z300,(R (R Z2059 u103 103) u112 112),Z3849,Z300⟩,⟨(R u16 (R u15 Z725 15) 16),(R u109 Z2361 109),Z4036,(R u16 (R u15 Z725 15) 16)⟩,⟨Z1189,(R (R Z2884 u55 55) u64 64),Z1189,Z1189⟩,⟨(R (R Z1653 u80 80) u95 95),Z3464,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z2160 98),Z3902,(R u1 Z426 1)⟩,⟨(R u16 Z794 16),(R u34 (R u18 Z2551 18) 34),Z4064,(R u16 Z794 16)⟩,⟨Z1277,Z2966,Z1277,Z1277⟩,⟨(R u39 Z1752 39),Z3613,(R u39 Z1752 39),(R u39 Z1752 39)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u117 (R u109 Z1886 109) 117),Z3719,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z546,Z2240,Z3943,Z546⟩,⟨Z1023,(R u117 Z2727 117),Z4123,Z1023⟩,⟨Z1427,(R u63 (R u61 Z3125 61) 63),Z1427,Z1427⟩⟩,⟨⟨Z185,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3791,Z185⟩,⟨Z652,(R u109 Z2315 109),Z4019,Z652⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u117 Z2781 117),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R u86 Z1528 86),(R u127 Z3260 127),(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨Z329,(R u109 Z2091 109),Z3861,Z329⟩,⟨(R u16 (R u15 Z779 15) 16),(R u109 Z2365 109),Z4044,(R u16 (R u15 Z779 15) 16)⟩,⟨Z1202,(R Z2910 u128 128),Z1202,Z1202⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3495,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2191 u47 47) u59 59),Z3912,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2616 u55 55) u59 59),Z4071,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2992,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1782,Z3635,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 Z1911 34),Z3756,(R u65 Z117 65)⟩,⟨(R u16 Z571 16),Z2258,Z3947,(R u16 Z571 16)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u117 Z2733 117),(R Z4139 u112 112),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R Z1444 u84 84) u90 90),(R u61 Z3183 61),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z226 65),(R u39 Z2014 39),Z3823,(R u65 Z226 65)⟩,⟨(R u109 Z664 109),(R (R u109 Z2325 109) u125 125),Z4026,(R u109 Z664 109)⟩,⟨Z1129,(R u117 (R u86 Z2789 86) 117),Z1129,Z1129⟩,⟨(R u86 Z1535 86),Z3327,(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨(R Z401 u80 80),(R u109 Z2109 109),Z3873,(R Z401 u80 80)⟩,⟨(R u16 (R u15 Z783 15) 16),(R u127 (R u109 Z2420 109) 127),Z4050,(R u16 (R u15 Z783 15) 16)⟩,⟨(R u86 Z1222 86),(R u61 Z2919 61),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3543,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z452 65),Z2198,Z3917,(R u65 Z452 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R Z2642 u123 123),Z4077,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3013 u90 90) u114 114),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1826 98),Z3661,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1938 98),Z3762,(R u65 Z127 65)⟩,⟨(R Z613 u80 80),(R Z2270 u112 112),Z3958,(R Z613 u80 80)⟩,⟨(R u117 Z1065 117),(R (R u117 Z2747 117) u125 125),Z4157,(R u117 Z1065 117)⟩,⟨Z1478,(R Z3203 u64 64),Z1478,Z1478⟩⟩,⟨⟨(R u65 Z238 65),Z2028,Z3829,(R u65 Z238 65)⟩,⟨(R Z720 u80 80),Z2329,Z4032,(R Z720 u80 80)⟩,⟨(R Z1179 u95 95),(R u127 (R u117 Z2843 117) 127),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1542,Z3337,Z1542,Z1542⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z2145 98),Z3895,(R Z405 u80 80)⟩,⟨(R u16 (R u15 Z787 15) 16),Z2488,Z4059,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1235,(R (R Z2960 u123 123) u125 125),Z1235,Z1235⟩,⟨(R u98 Z1736 98),Z3575,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z2221 u123 123),Z3925,(R (R Z510 u66 66) u90 90)⟩,⟨Z961,Z2652,Z4091,Z961⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3093 u59 59) u64 64),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1836 98),Z3680,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1841 98),Z3703,(R u65 Z24 65)⟩,⟨(R u15 Z531 15),Z2229,Z3936,(R u15 Z531 15)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2696 u84 84) u114 114),Z4118,(R (R Z966 u81 81) u84 84)⟩,⟨Z1401,(R (R Z3119 u123 123) u128 128),Z1401,Z1401⟩⟩,⟨⟨Z172,(R u39 Z1959 39),Z3784,Z172⟩,⟨(R u15 Z621 15),(R u109 Z2309 109),Z3987,(R u15 Z621 15)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2753,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z308 15),Z2064,Z3854,(R u15 Z308 15)⟩,⟨(R u16 (R u15 Z726 15) 16),(R u109 Z2362 109),Z4039,(R u16 (R u15 Z726 15) 16)⟩,⟨Z1190,(R Z2906 u128 128),Z1190,Z1190⟩,⟨(R (R Z1654 u95 95) u128 128),Z3465,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2163 98),Z3903,(R u65 Z440 65)⟩,⟨(R u16 Z795 16),(R u34 (R u18 Z2560 18) 34),Z4065,(R u16 Z795 16)⟩,⟨Z1280,Z2977,Z1280,Z1280⟩,⟨(R u39 Z1763 39),Z3619,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩⟩,⟨⟨⟨Z88,(R u117 (R u109 Z1898 109) 117),Z3721,Z88⟩,⟨Z547,Z2242,Z3944,Z547⟩,⟨(R u86 Z1051 86),(R u117 Z2729 117),(R Z4135 u112 112),(R u86 Z1051 86)⟩,⟨Z1430,(R u63 (R u61 Z3128 61) 63),Z1430,Z1430⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3792,(R (R Z190 u66 66) u84 84)⟩,⟨(R u109 Z653 109),(R u109 Z2317 109),Z4020,(R u109 Z653 109)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u117 (R u86 Z2783 86) 117),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1529,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1529,Z1529⟩⟩,⟨⟨Z332,(R u109 Z2096 109),Z3862,Z332⟩,⟨(R u16 (R u15 Z780 15) 16),Z2374,Z4046,(R u16 (R u15 Z780 15) 16)⟩,⟨(R u86 Z1210 86),Z2912,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3496,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2193 u47 47) u59 59),Z3914,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2619 u55 55) u59 59),Z4073,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1290 18),Z2994,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z1794 u97 97) u103 103),Z3637,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u34 Z1916 34),Z3758,(R u65 Z118 65)⟩,⟨Z594,Z2259,Z3950,Z594⟩,⟨(R u117 (R u86 Z1059 86) 117),(R u117 Z2736 117),(R Z4140 u112 112),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u61 Z1465 61),(R u61 Z3184 61),(R u61 Z1465 61),(R u61 Z1465 61)⟩⟩,⟨⟨(R u65 Z231 65),(R u39 Z2019 39),Z3826,(R u65 Z231 65)⟩,⟨Z703,(R (R u109 Z2326 109) u125 125),Z4028,Z703⟩,⟨(R (R Z1154 u31 31) u55 55),(R u86 Z2794 86),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1536,Z3328,Z1536,Z1536⟩⟩,⟨⟨Z402,(R Z2114 u97 97),Z3874,Z402⟩,⟨(R u16 (R u15 Z784 15) 16),(R u16 Z2448 16),Z4054,(R u16 (R u15 Z784 15) 16)⟩,⟨(R u86 Z1223 86),Z2932,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u34 Z1723 34),Z3559,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨Z455,(R Z2217 u123 123),Z3918,Z455⟩,⟨Z917,(R Z2645 u123 123),Z4078,Z917⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3015 u90 90) u114 114),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1827 98),Z3665,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1942 98),Z3763,(R u65 Z128 65)⟩,⟨(R Z614 u80 80),(R u109 Z2303 109),Z3960,(R Z614 u80 80)⟩,⟨(R u117 Z1069 117),(R (R u117 Z2748 117) u125 125),Z4162,(R u117 Z1069 117)⟩,⟨Z1479,Z3220,Z1479,Z1479⟩⟩,⟨⟨(R u86 Z281 86),Z2053,Z3830,(R u86 Z281 86)⟩,⟨(R Z721 u80 80),Z2341,Z4033,(R Z721 u80 80)⟩,⟨(R Z1180 u95 95),(R u127 (R u117 Z2847 117) 127),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u86 Z1546 86),Z3339,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z2152 98),Z3896,(R u1 Z421 1)⟩,⟨(R u16 Z790 16),(R Z2513 u53 53),Z4061,(R u16 Z790 16)⟩,⟨Z1260,(R (R Z2961 u123 123) u125 125),Z1260,Z1260⟩,⟨(R u98 Z1739 98),Z3577,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z512,(R Z2222 u123 123),Z3926,Z512⟩,⟨Z962,Z2653,Z4095,Z962⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3094 u59 59) u64 64),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1837 98),Z3683,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1852,Z3706,(R u65 Z25 65)⟩,⟨Z541,Z2230,Z3937,Z541⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2697 u84 84) u114 114),Z4120,(R (R Z967 u81 81) u84 84)⟩,⟨Z1403,(R (R Z3120 u123 123) u128 128),Z1403,Z1403⟩⟩,⟨⟨Z174,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3787,Z174⟩,⟨Z650,(R u109 Z2311 109),Z4017,Z650⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2767,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u39 Z310 39),Z2068,Z3858,(R u39 Z310 39)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u109 Z2363 109),(R Z4041 u112 112),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1191,(R Z2907 u128 128),Z1191,Z1191⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3467,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z2170,Z3907,(R u65 Z441 65)⟩,⟨(R u16 Z796 16),(R u34 (R u18 Z2561 18) 34),Z4068,(R u16 Z796 16)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2978,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z1780,Z3620,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1905,Z3722,(R u1 Z99 1)⟩,⟨(R Z559 u79 79),Z2253,Z3945,(R Z559 u79 79)⟩,⟨(R u86 Z1052 86),(R u117 Z2730 117),(R Z4137 u112 112),(R u86 Z1052 86)⟩,⟨Z1439,(R u63 (R u61 Z3137 61) 63),Z1439,Z1439⟩⟩,⟨⟨(R u1 Z207 1),Z2011,Z3813,(R u1 Z207 1)⟩,⟨(R u109 Z654 109),(R u109 Z2320 109),Z4023,(R u109 Z654 109)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u117 Z2787 117),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1530,Z3324,Z1530,Z1530⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u109 Z2102 109),Z3863,(R (R Z352 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z781 15) 16),Z2375,Z4047,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u86 Z1211 86),(R u61 Z2917 61),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3539,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2195 u47 47) u59 59),Z3915,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2620 u55 55) u59 59),Z4075,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1303 18),Z2997,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z1795 u97 97) u103 103),Z3639,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1932 98),Z3760,(R u65 Z125 65)⟩,⟨Z605,Z2265,(R Z3952 u112 112),Z605⟩,⟨Z1063,(R u117 Z2738 117),Z4151,Z1063⟩,⟨(R u61 Z1466 61),(R u61 Z3185 61),(R u61 Z1466 61),(R u61 Z1466 61)⟩⟩,⟨⟨(R u65 Z232 65),(R u39 Z2020 39),Z3827,(R u65 Z232 65)⟩,⟨Z705,(R (R u109 Z2327 109) u125 125),Z4030,Z705⟩,⟨(R (R Z1155 u31 31) u55 55),(R u86 Z2795 86),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u86 Z1540 86),Z3333,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨(R Z403 u80 80),(R u34 Z2125 34),Z3875,(R Z403 u80 80)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u16 Z2453 16),(R Z4056 u112 112),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u86 Z1224 86),Z2946,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3560,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z486,Z2218,Z3922,Z486⟩,⟨Z926,(R Z2646 u123 123),Z4081,Z926⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3017 u90 90) u114 114),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1828 98),Z3668,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1943 98),Z3764,(R u65 Z129 65)⟩,⟨Z615,(R u109 Z2304 109),Z3981,Z615⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R u117 Z2750 117) u125 125),Z4164,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1490,Z3222,Z1490,Z1490⟩⟩,⟨⟨(R u86 Z287 86),Z2056,Z3831,(R u86 Z287 86)⟩,⟨Z722,Z2343,Z4034,Z722⟩,⟨(R Z1181 u95 95),(R u127 Z2850 127),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z1628 u31 31) u64 64),Z3460,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z2154 98),Z3900,(R u1 Z423 1)⟩,⟨(R u16 Z792 16),(R u117 Z2525 117),Z4062,(R u16 Z792 16)⟩,⟨Z1273,(R (R Z2964 u123 123) u125 125),Z1273,Z1273⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3578,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z516,Z2223,Z3929,Z516⟩,⟨Z963,Z2679,Z4099,Z963⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3096 u59 59) u64 64),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1838 98),Z3684,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1877 u45 45) u53 53),Z3716,(R u65 Z28 65)⟩,⟨Z542,Z2235,Z3939,Z542⟩,⟨(R u18 Z981 18),(R (R Z2699 u84 84) u114 114),Z4121,(R u18 Z981 18)⟩,⟨Z1426,(R (R Z3122 u123 123) u128 128),Z1426,Z1426⟩⟩,⟨⟨Z176,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3789,Z176⟩,⟨(R u109 Z651 109),(R u109 Z2313 109),Z4018,(R u109 Z651 109)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z2778 u22 22) u53 53),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1500,(R (R Z3227 u125 125) u128 128),Z1500,Z1500⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z2089 u45 45),Z3860,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u16 (R u15 Z778 15) 16),(R u109 Z2364 109),Z4042,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1192,(R Z2909 u128 128),Z1192,Z1192⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3493,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),Z2185,(R Z3909 u112 112),(R u65 Z443 65)⟩,⟨(R u16 Z797 16),(R (R Z2615 u55 55) u59 59),(R Z4070 u112 112),(R u16 Z797 16)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2990,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1781,Z3632,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u34 Z1910 34),Z3724,(R u65 Z115 65)⟩,⟨(R Z561 u79 79),Z2257,Z3946,(R Z561 u79 79)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u117 Z2732 117),(R Z4138 u112 112),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3177,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z212 1),(R u39 Z2013 39),Z3817,(R u1 Z212 1)⟩,⟨(R u109 Z663 109),(R (R u109 Z2323 109) u125 125),(R Z4025 u112 112),(R u109 Z663 109)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u117 (R u86 Z2788 86) 117),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u86 Z1534 86),Z3325,(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R Z400 u80 80),(R u109 Z2103 109),Z3866,(R Z400 u80 80)⟩,⟨(R u16 (R u15 Z782 15) 16),(R Z2381 u112 112),Z4049,(R u16 (R u15 Z782 15) 16)⟩,⟨Z1216,(R u61 Z2918 61),Z1216,Z1216⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3540,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2196 u47 47) u59 59),Z3916,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2641 u123 123),Z4076,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3003,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1799,Z3641,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1936 98),Z3761,(R u65 Z126 65)⟩,⟨Z607,Z2269,Z3955,Z607⟩,⟨(R u117 Z1064 117),(R u117 Z2745 117),Z4155,(R u117 Z1064 117)⟩,⟨(R u61 Z1467 61),Z3194,(R u61 Z1467 61),(R u61 Z1467 61)⟩⟩,⟨⟨(R u65 Z233 65),(R u39 Z2021 39),Z3828,(R u65 Z233 65)⟩,⟨(R Z718 u80 80),(R (R u109 Z2328 109) u125 125),Z4031,(R Z718 u80 80)⟩,⟨(R Z1177 u95 95),(R u127 (R u117 Z2834 117) 127),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u86 Z1541 86),Z3335,(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨(R Z404 u80 80),(R u34 Z2128 34),Z3881,(R Z404 u80 80)⟩,⟨(R u16 (R u15 Z786 15) 16),(R (R Z2456 u47 47) u64 64),Z4057,(R u16 (R u15 Z786 15) 16)⟩,⟨Z1228,(R (R Z2959 u123 123) u125 125),Z1228,Z1228⟩,⟨(R u98 Z1735 98),Z3572,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z498,(R Z2219 u123 123),Z3924,Z498⟩,⟨Z935,Z2647,(R Z4085 u112 112),Z935⟩,⟨Z1381,(R (R Z3092 u59 59) u64 64),Z1381,Z1381⟩,⟨(R u98 Z1829 98),Z3670,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1944 98),Z3765,(R u65 Z130 65)⟩,⟨(R Z616 u80 80),(R u109 Z2306 109),Z3983,(R Z616 u80 80)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R u117 Z2751 117) u125 125),Z4166,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3223,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z2058 u103 103) u112 112),Z3832,(R u86 Z293 86)⟩,⟨(R Z723 u80 80),Z2345,Z4035,(R Z723 u80 80)⟩,⟨Z1182,(R (R Z2880 u55 55) u64 64),Z1182,Z1182⟩,⟨Z1643,Z3463,Z1643,Z1643⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z2157 98),Z3901,(R u1 Z424 1)⟩,⟨(R u16 Z793 16),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4063,(R u16 Z793 16)⟩,⟨Z1274,Z2965,Z1274,Z1274⟩,⟨Z1746,Z3579,Z1746,Z1746⟩⟩,⟨⟨(R u15 Z519 15),Z2224,(R Z3931 u112 112),(R u15 Z519 15)⟩,⟨(R (R Z964 u81 81) u84 84),Z2681,Z4101,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3112,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1839 98),Z3686,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2569663 ok2569663)
