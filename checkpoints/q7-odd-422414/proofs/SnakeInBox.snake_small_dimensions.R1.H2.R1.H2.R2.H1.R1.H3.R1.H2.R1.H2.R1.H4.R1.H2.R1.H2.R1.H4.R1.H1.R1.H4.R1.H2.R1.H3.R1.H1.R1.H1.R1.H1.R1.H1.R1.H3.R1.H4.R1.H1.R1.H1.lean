import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2457737 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12416622771) (lf 136903762043093) (lf 3391789)) (node (lf 10035389090457605750796) (lf 95509714816837451367415836) (lf 15504007335) (lf 3539307)) (node (lf 14698111115) (lf 15638077641) (lf 111225898279995991730552880) (lf 136349911810076)) (node (lf 129205167022219) (lf 132505178595473) (lf 136905641238713) (lf 129205167022219))) (node (node (lf 11208417415) (lf 1396149972701069334) (lf 12765561280206010400794) (lf 3350935)) (node (lf 14161207443) (lf 9298023808193998979228) (lf 1080992019110232232) (lf 3506547)) (node (lf 10335993998) (lf 129207314784459) (lf 1666395641519816754) (lf 128655746220096)) (node (lf 8707709976289488486540) (lf 120410953375891) (lf 139104060407996) (lf 8707709976289488486540))) (node (node (lf 13624254603) (lf 136902151184537) (lf 139103053766869) (lf 3490127)) (node (lf 10268893331) (lf 630857) (lf 1062978719843958954) (lf 3416479)) (node (lf 6912548903) (lf 14027432139) (lf 13724918087124272185396) (lf 136353804124246)) (node (lf 62126769446929) (lf 16443416787) (lf 3162371) (lf 62126769446929))) (node (node (lf 43431850270731) (lf 103366643826842) (lf 15705358563) (lf 3318163)) (node (lf 32437539397651) (lf 127008023109831) (lf 132507057627309) (lf 136349106503696)) (node (lf 11879653513) (lf 114912858267791) (lf 1990887) (lf 136354877866086)) (node (lf 3959857203) (lf 12617996333166656897046) (lf 3473689) (lf 3959857203)))) (node (node (node (lf 9799024774) (lf 12416622741) (lf 136903762026649) (lf 3408183)) (node (lf 14026940559) (lf 103916399665309) (lf 66528037642343) (lf 3285391)) (node (lf 8043618171440365453450) (lf 8560262142083443769480) (lf 132506789224625) (lf 117660227125306)) (node (lf 4094009387) (lf 1080978823225868432) (lf 68727329366077) (lf 4094009387))) (node (node (lf 13745036271623) (lf 8120639541) (lf 121510733373595) (lf 3522881)) (node (lf 7748434236364146507923) (lf 1581121) (lf 61030211084387) (lf 3277173)) (node (lf 1253521) (lf 129207314768011) (lf 16443662547) (lf 138551351017536)) (node (lf 11812552870) (lf 1089988771796639890) (lf 1056863) (lf 11812552870))) (node (node (lf 11476885643) (lf 1531963) (lf 139103053766813) (lf 3408215)) (node (lf 14429642887) (lf 1745101) (lf 68727060930667) (lf 3383707)) (node (lf 15503532199) (lf 15906513101) (lf 139104664576213) (lf 128657491050586)) (node (lf 12953460905) (lf 16443482325) (lf 3326211) (lf 12953460905))) (node (node (lf 1187983) (lf 35738222026805) (lf 57731273482279) (lf 3408231)) (node (lf 50031738707987) (lf 1035941177416278150) (lf 7584211051) (lf 119856968712216)) (node (lf 1400875) (lf 114363102445710) (lf 2039929) (lf 138554169589866)) (node (lf 63225878437907) (lf 14564384919) (lf 3178789) (lf 63225878437907)))) (node (node (node (lf 4764917767) (lf 9002857885867424759956) (lf 52233044189259) (lf 3522871)) (node (lf 1812127763) (lf 139100906021021) (lf 13282196222757367775272) (lf 3457393)) (node (lf 10478164998020038606860) (lf 58829979623499) (lf 132506990543024) (lf 131953878499386)) (node (lf 11879686315) (lf 63228026216531) (lf 14020102025498287898684) (lf 11879686315))) (node (node (lf 900812294652559497) (lf 3825541145) (lf 120960977617050) (lf 3293509)) (node (lf 954862087250813074) (lf 11806492703664705601584) (lf 13355938164705535475754) (lf 3375481)) (node (lf 105563586494608) (lf 1053962173398212746) (lf 16309313747) (lf 126457662455886)) (node (lf 11409866894) (lf 5973385299) (lf 778303) (lf 11409866894))) (node (node (lf 15944059559947) (lf 11584834534455804051482) (lf 1135028616360984732) (lf 3539287)) (node (lf 48932092846089) (lf 56630687948871) (lf 13429788193594314162220) (lf 3506559)) (node (lf 3288670247) (lf 52232104534087) (lf 139104664330421) (lf 1884262)) (node (lf 16174817457) (lf 48934106587159) (lf 3482023) (lf 16174817457))) (node (node (lf 13892706443) (lf 68723570860085) (lf 56631493189671) (lf 3539303)) (node (lf 12550643867) (lf 7047094345) (lf 7449960527) (lf 138548666662936)) (node (lf 1342104577746755594) (lf 62127843434569) (lf 13872528070710125199416) (lf 138555109113976)) (node (lf 133603213598867) (lf 14430036119) (lf 3309861) (lf 133603213598867)))) (node (node (node (lf 13355786375) (lf 3422871575) (lf 50033349713947) (lf 3473723)) (node (lf 10403094675) (lf 139100905971869) (lf 132506789404841) (lf 3359091)) (node (lf 8117414155484147122316) (lf 12175256455500821782538) (lf 64329148555315) (lf 117660629778496)) (node (lf 12685025453) (lf 120410953392339) (lf 139104127525053) (lf 12685025453))) (node (node (lf 5033287691) (lf 136902151184565) (lf 1810525) (lf 3359055)) (node (lf 1677910023) (lf 12953559225) (lf 130307900137643) (lf 3187075)) (node (lf 1482921) (lf 7315497035) (lf 2007157) (lf 138552290541646)) (node (lf 62125695672337) (lf 7852499029) (lf 8658067521) (lf 62125695672337))) (node (node (lf 918820095555379338) (lf 103916399583387) (lf 1859683) (lf 3391835)) (node (lf 12416393367) (lf 127007486189767) (lf 139104127639757) (lf 119856431841296)) (node (lf 11879653543) (lf 100949364644900102929432590) (lf 1135043461982617780) (lf 2031736)) (node (lf 132504104607913) (lf 52232641470487) (lf 3211529) (lf 132504104607913))) (node (node (lf 1695887) (lf 68723839311917) (lf 13208364209366475784230) (lf 3391851)) (node (lf 120409073885339) (lf 14564270279) (lf 111225898279995991999184976) (lf 119857237147676)) (node (lf 129205167038635) (lf 132505178595533) (lf 16712114361) (lf 129205167038635)) (node (lf 7852171315) (lf 66526426882121) (lf 3162411) (lf 7852171315))))) (node (node (node (node (lf 1138823) (lf 12685058227) (lf 119311441764505) (lf 3211569)) (node (lf 10035389090457605750792) (lf 106115557187765) (lf 15503777959) (lf 3178861)) (node (lf 14698373275) (lf 15638143177) (lf 132507057856721) (lf 138548935098396)) (node (lf 1053944578930204810) (lf 132505178579089) (lf 1121530463204868280) (lf 1053944578930204810))) (node (node (lf 13355901063) (lf 1515577) (lf 12765570287405265141786) (lf 3375425)) (node (lf 12013756563) (lf 4362592315) (lf 1117020816129196200) (lf 3539315)) (node (lf 1286297) (lf 129207314800843) (lf 1666395641519685682) (lf 131954281152576)) (node (lf 11879669927) (lf 133605092909203) (lf 1139544861982818492) (lf 11879669927))) (node (node (lf 10403045515) (lf 1116998273120764056) (lf 121510733455517) (lf 3244369)) (node (lf 10268893319) (lf 178126521466952) (lf 129758144315562) (lf 3441021)) (node (lf 6912532487) (lf 14832738507) (lf 13724936101522781667380) (lf 138552827412566)) (node (lf 11216124835161333661736) (lf 14295916693) (lf 3187075) (lf 11216124835161333661736))) (node (node (lf 43431850270727) (lf 103366643761306) (lf 16242229475) (lf 3514795)) (node (lf 32437539397643) (lf 118211393151111) (lf 1080994218401956012) (lf 138548129792016)) (node (lf 15637815465) (lf 113813078204559) (lf 1990871) (lf 138553901154406)) (node (lf 7717953587) (lf 12617996333166656798742) (lf 3490073) (lf 7717953587)))) (node (node (node (lf 1105927) (lf 16443187381) (lf 136903761928345) (lf 3424567)) (node (lf 14027202705) (lf 139100906021045) (lf 62129454243913) (lf 3375473)) (node (lf 1286173) (lf 1663051) (lf 132506990739664) (lf 1523770)) (node (lf 3020251149) (lf 1728595) (lf 14020102025498824900700) (lf 3020251149))) (node (node (lf 9740205152083120300038) (lf 4362543145) (lf 120410684874907) (lf 3547567)) (node (lf 1220629) (lf 35738222010417) (lf 61030211084331) (lf 3309941)) (node (lf 1581209) (lf 981897982156300426) (lf 16443662515) (lf 117661569302606)) (node (lf 96768433111182) (lf 1089990970819895442) (lf 1056831) (lf 96768433111182))) (node (node (lf 13624369291) (lf 33539064487979) (lf 139103053717661) (lf 3424599)) (node (lf 963853893275631750) (lf 14228750536) (lf 62129722712141) (lf 3408255)) (node (lf 15503515783) (lf 15906611405) (lf 139104664576181) (lf 131956025983066)) (node (lf 11879653521) (lf 9003002018649834406036) (lf 3350935) (lf 11879653521))) (node (node (lf 13892722831) (lf 35738222026797) (lf 61029942616135) (lf 3424615)) (node (lf 50031738707979) (lf 1035945575462789254) (lf 7584211047) (lf 1245208)) (node (lf 58827831877675) (lf 113813011087502) (lf 70926621122617) (lf 136355548954736)) (node (lf 11289920815357093109778) (lf 14430134471) (lf 3195173) (lf 11289920815357093109778)))) (node (node (node (lf 4765048839) (lf 4228325427) (lf 52233044189211) (lf 3359035)) (node (lf 5570224147) (lf 139101174472885) (lf 13282196226605859799080) (lf 3482023)) (node (lf 14832345243) (lf 58829979639883) (lf 132506722107568) (lf 136351925076026)) (node (lf 12684992683) (lf 63227757748243) (lf 139104664527069) (lf 12684992683))) (node (node (lf 1138699) (lf 8120639529) (lf 120960977551514) (lf 3342661)) (node (lf 1237015) (lf 11806492703664705568816) (lf 13355938164705535279146) (lf 3408249)) (node (lf 368681) (lf 1679437) (lf 16309313715) (lf 128656685744206)) (node (lf 1450033) (lf 6241820755) (lf 1720445433782452286) (lf 1450033))) (node (node (lf 24740152582155) (lf 11584834534455803985946) (lf 6376087639) (lf 3178841)) (node (lf 10330428896601853558792) (lf 56630151012359) (lf 139104396091627) (lf 3539327)) (node (lf 7046766631) (lf 100949364644900102929465414) (lf 1135043461982863540) (lf 1917034)) (node (lf 16174686353) (lf 52232775720983) (lf 3514795) (lf 16174686353))) (node (node (lf 1171591) (lf 68723570860061) (lf 13208364209916567371846) (lf 3260777)) (node (lf 14698127515) (lf 7047159881) (lf 7449927759) (lf 102265050841116)) (node (lf 1342130966025822218) (lf 44535523123217) (lf 13872528070710125068344) (lf 1342130966025822218)) (node (lf 102266662445202) (lf 972895731106496662) (lf 3326245) (lf 102266662445202)))) (node (node (node (lf 10134610055) (lf 1396149973103820838) (lf 12765570287955625001034) (lf 3506491)) (node (lf 14161191059) (lf 139100905906333) (lf 136905372803273) (lf 3391859)) (node (lf 1269911) (lf 12175328513094859710474) (lf 64329148424243) (lf 119859653066816)) (node (lf 15906250925) (lf 133605361361107) (lf 139104597410012) (lf 15906250925))) (node (node (lf 2885902347) (lf 136901614280857) (lf 51133398294557) (lf 3408207)) (node (lf 5838675991) (lf 12953559217) (lf 129207851638955) (lf 3219847)) (node (lf 1482925) (lf 6241787981) (lf 68727597867123) (lf 1753174)) (node (lf 35737416572945) (lf 7852433429) (lf 8658034801) (lf 35737416572945))) (node (node (lf 918828892453707914) (lf 102816351084699) (lf 63229100089443) (lf 3440987)) (node (lf 14564139161) (lf 113812943986823) (lf 139104127639725) (lf 1179664)) (node (lf 12416524455) (lf 100949364644899552838074382) (lf 2040051) (lf 2064508)) (node (lf 132503030800529) (lf 47834326425623) (lf 3490065) (lf 132503030800529))) (node (node (lf 44533509398543) (lf 68723839311901) (lf 15638257831) (lf 3441003)) (node (lf 12550627475) (lf 15638012103) (lf 111225898279995991999184944) (lf 1277980)) (node (lf 12550758539) (lf 114912858316945) (lf 16712016089) (lf 12550758539)) (node (lf 7852204085) (lf 66526426882073) (lf 3244331) (lf 7852204085))))) (node (node (node (node (lf 1204359) (lf 16443154611) (lf 136903762043081) (lf 3277107)) (node (lf 10035389090457605734408) (lf 106115557187757) (lf 1044962122311188646) (lf 3244397)) (node (lf 120409073868947) (lf 14564270217) (lf 132507057856689) (lf 105565599039546)) (node (lf 1417261) (lf 132505178546321) (lf 2072701) (lf 1417261))) (node (node (lf 13356032135) (lf 4362543157) (lf 121510733439179) (lf 3408193)) (node (lf 14161240211) (lf 532543) (lf 1117024664621220008) (lf 3178869)) (node (lf 1286289) (lf 120410416439435) (lf 1666395090623021106) (lf 133053792796736)) (node (lf 11879669903) (lf 133605361344659) (lf 1139544861982818492) (lf 11879669903))) (node (node (lf 11476787339) (lf 1116994424494424216) (lf 139103053766861) (lf 3342675)) (node (lf 14429659287) (lf 1679561) (lf 129207784521898) (lf 3473789)) (node (lf 1324114368224616454) (lf 15906480331) (lf 13724936103172250435636) (lf 1785946)) (node (lf 12953460909) (lf 14832836821) (lf 3219847) (lf 12953460909))) (node (node (lf 113809185431691) (lf 102816283967642) (lf 16242262243) (lf 3162467)) (node (lf 50029725442059) (lf 127007486173319) (lf 1135037413930401964) (lf 102264782405656)) (node (lf 15637881001) (lf 114363102478534) (lf 1892567) (lf 131957099724906)) (node (lf 3959840787) (lf 12617996332616565440534) (lf 3522841) (lf 3959840787)))) (node (node (node (lf 1543626759) (lf 12685058197) (lf 977398781112287384) (lf 3473719)) (node (lf 7674638247921714299016) (lf 103916399599773) (lf 66527500755017) (lf 3408241)) (node (lf 33537051025429) (lf 50033081294923) (lf 132506990739632) (lf 126456320278586)) (node (lf 4094042157) (lf 63227757764691) (lf 14020102025498824900668) (lf 4094042157))) (node (node (lf 756688309946753158) (lf 4362543129) (lf 120960977617098) (lf 3178821)) (node (lf 10182981059645553156114) (lf 96718788228421268288241712) (lf 59930564976683) (lf 3342709)) (node (lf 1581201) (lf 1053955576194228362) (lf 134706483716307) (lf 119860592590926)) (node (lf 11812552846) (lf 1089990970954113170) (lf 909407) (lf 11812552846))) (node (node (lf 13624500363) (lf 32439015923739) (lf 139103053652125) (lf 3473751)) (node (lf 1253401) (lf 1630279) (lf 62129722712109) (lf 3441023)) (node (lf 126455112851590) (lf 15906480269) (lf 139104933028053) (lf 136354072559706)) (node (lf 16174686377) (lf 1761367) (lf 3416479) (lf 16174686377))) (node (node (lf 1171595) (lf 35738222026781) (lf 61029942616103) (lf 3457383)) (node (lf 10537361555) (lf 7047028807) (lf 7584211023) (lf 126454038577176)) (node (lf 58826892337163) (lf 1712209) (lf 70926621024313) (lf 138554572243056)) (node (lf 102816485367955) (lf 118211661586583) (lf 3227941) (lf 102816485367955)))) (node (node (node (lf 9597689991) (lf 3825623079) (lf 51133398278219) (lf 3391803)) (node (lf 5570256915) (lf 139101174472877) (lf 136905372803303) (lf 3506545)) (node (lf 14832345229) (lf 50033081278475) (lf 1990771) (lf 138550948364346)) (node (lf 11611234445) (lf 63228026183699) (lf 139104664527037) (lf 11611234445))) (node (node (lf 2885787659) (lf 8120639513) (lf 990912328639266970) (lf 3342667)) (node (lf 1677910035) (lf 11806492703664571351088) (lf 13355938164155175485482) (lf 3424633)) (node (lf 160532187676712) (lf 5436448843) (lf 16309182643) (lf 131955220676686)) (node (lf 35737416605713) (lf 7852433491) (lf 8658067577) (lf 35737416605713))) (node (node (lf 24740957921293) (lf 11584834533905444192282) (lf 6376087631) (lf 3211609)) (node (lf 10330573028832560988180) (lf 56630687883271) (lf 132507057873101) (lf 102264245534736)) (node (lf 3825606697) (lf 100949364581849158054887438) (lf 1117027414004367540) (lf 1966192)) (node (lf 132504104607917) (lf 48934106488855) (lf 3547567) (lf 132504104607917))) (node (node (lf 13892706439) (lf 35738221977629) (lf 13208364209916567371814) (lf 3342697)) (node (lf 102814874558611) (lf 7047028745) (lf 1974385) (lf 105563585773596)) (node (lf 12550774955) (lf 62127843434513) (lf 13872528070709319761976) (lf 12550774955)) (node (lf 133052988022930) (lf 1777753) (lf 3162407) (lf 133052988022930)))) (node (node (node (lf 11208351879) (lf 1396149973103820822) (lf 12765570287955625000986) (lf 3522875)) (node (lf 10403111059) (lf 7084401006900703232156) (lf 136905372803241) (lf 3424627)) (node (lf 1269903) (lf 120410416455883) (lf 63228563054643) (lf 1572928)) (node (lf 15906349229) (lf 120410819158163) (lf 139104597409980) (lf 15906349229))) (node (node (lf 5033517067) (lf 106115288604825) (lf 51133398229021) (lf 3440975)) (node (lf 5838659603) (lf 12953526449) (lf 129758144512202) (lf 3375485)) (node (lf 12081004712) (lf 7315628109) (lf 66528306159669) (lf 126458199326806)) (node (lf 62126769446953) (lf 14564368595) (lf 8658034753) (lf 62126769446953))) (node (node (lf 918828892453732493) (lf 846779546229620890) (lf 194620672491619) (lf 3473755)) (node (lf 7969822186296669536392) (lf 118210990497927) (lf 139104396091597) (lf 126453501706256)) (node (lf 15637749927) (lf 114912858300615) (lf 2040039) (lf 128658296356966)) (node (lf 8855301943827363070096) (lf 52232641372183) (lf 3522833) (lf 8855301943827363070096))) (node (node (lf 44533509398537) (lf 68723570810909) (lf 128108608413863) (lf 3457387)) (node (lf 14698111123) (lf 13490512009) (lf 111225344864161882050265136) (lf 126454307012636)) (node (lf 15772115115) (lf 132505178595529) (lf 16712016057) (lf 15772115115)) (node (lf 7852236853) (lf 12691760790363645214744) (lf 3309867) (lf 7852236853))))) (node (node (node (node (lf 1204363) (lf 12685090997) (lf 119311441666201) (lf 3359031)) (node (lf 9731956877) (lf 139101174472891) (lf 1908841) (lf 3342701)) (node (lf 120409073868939) (lf 15638012041) (lf 132507057660081) (lf 113262180548666)) (node (lf 3288703019) (lf 941365585509941392) (lf 70926889558077) (lf 3288703019))) (node (node (lf 7305658333200028598407) (lf 3825639449) (lf 121510733439131) (lf 3440961)) (node (lf 14161436819) (lf 516155) (lf 1925227) (lf 3228021)) (node (lf 1581213) (lf 129206509461643) (lf 16443662563) (lf 136352327729216)) (node (lf 11476983951) (lf 981902380739747986) (lf 1056879) (lf 11476983951))) (node (node (lf 13624270987) (lf 1116998273120665752) (lf 121510733389981) (lf 3359063)) (node (lf 14429642899) (lf 1745097) (lf 1941613) (lf 3359103)) (node (lf 11342766215) (lf 14832771277) (lf 139104933028083) (lf 126458467762266)) (node (lf 16174686381) (lf 16443449557) (lf 3293443) (lf 16174686381))) (node (node (lf 113809185431687) (lf 1548349) (lf 1892455) (lf 3359079)) (node (lf 50031738724379) (lf 963883583378350214) (lf 1135039063399170220) (lf 105563317338136)) (node (lf 8560118009301034123400) (lf 114363102478478) (lf 136355684073686) (lf 136355146301546)) (node (lf 7718002739) (lf 14564384967) (lf 3391773) (lf 7718002739)))) (node (node (node (lf 2617434119) (lf 16443220149) (lf 1794139) (lf 3506487)) (node (lf 3422724115) (lf 139100906021037) (lf 66527500754985) (lf 3441009)) (node (lf 51131384569877) (lf 58829174317131) (lf 1085497268139327664) (lf 128655343566906)) (node (lf 90673421238059478307651596) (lf 63228026200147) (lf 14020102025498824769596) (lf 90673421238059478307651596))) (node (node (lf 900812294652502150) (lf 8120705081) (lf 990912328639266970) (lf 3227973)) (node (lf 954848893111279762) (lf 11806492703664705601592) (lf 13355938164705535475786) (lf 3252619)) (node (lf 12953297049) (lf 1053962173263995018) (lf 134706483716275) (lf 1687630)) (node (lf 11812520078) (lf 1744981) (lf 909375) (lf 11812520078))) (node (node (lf 7453250302387237781643) (lf 11584834534455804051498) (lf 995415378645057692) (lf 3490135)) (node (lf 48929945346057) (lf 56630151028807) (lf 68726792478765) (lf 3473791)) (node (lf 1384489) (lf 1695823) (lf 139104933028021) (lf 138553095848026)) (node (lf 12953460881) (lf 52232775721043) (lf 3449251) (lf 12953460881))) (node (node (lf 13892706443) (lf 68723839311931) (lf 57731273252903) (lf 3506535)) (node (lf 10537361547) (lf 5973352521) (lf 7449960551) (lf 136349643374616)) (node (lf 58827831861259) (lf 62127843434573) (lf 13872528070710125199448) (lf 136355683172466)) (node (lf 133603213615283) (lf 14430134423) (lf 3260709) (lf 133603213615283)))) (node (node (node (lf 11208302727) (lf 4228325415) (lf 51133398278171) (lf 3440955)) (node (lf 5570453523) (lf 139101174472861) (lf 132506789404873) (lf 3539313)) (node (lf 14832607389) (lf 58829174300683) (lf 64329148555347) (lf 113262583201856)) (node (lf 15906218155) (lf 12470404365078758055954) (lf 139104664395965) (lf 15906218155))) (node (node (lf 1812062219) (lf 106115288703129) (lf 120410617757850) (lf 3375437)) (node (lf 47830433718291) (lf 106115557171377) (lf 130307900334251) (lf 3449251)) (node (lf 1417385) (lf 6241755211) (lf 1099011914909499570) (lf 136353267253326)) (node (lf 62126769446957) (lf 7852466261) (lf 8658067569) (lf 62126769446957))) (node (node (lf 42333143965709) (lf 103916399648939) (lf 6376054863) (lf 3359067)) (node (lf 10330573028832560988168) (lf 118211393167559) (lf 132507057873069) (lf 105562780467216)) (node (lf 7046832169) (lf 100949364644900102929465358) (lf 1135041812513849524) (lf 1982578)) (node (lf 132503030833297) (lf 52232641470535) (lf 3383707) (lf 132503030833297))) (node (node (lf 13892706439) (lf 35738221912093) (lf 13208364209916567142438) (lf 3359083)) (node (lf 102814874558603) (lf 14027399367) (lf 62129454063665) (lf 113260167282716)) (node (lf 15772000427) (lf 12396576851988690042896) (lf 16712114409) (lf 15772000427)) (node (lf 1482805) (lf 66526426882133) (lf 3309863) (lf 1482805)))) (node (node (node (lf 13355835527) (lf 1396149973103722518) (lf 12765570287955624935450) (lf 3277117)) (node (lf 12013723795) (lf 9298010295745849426076) (lf 136904835670185) (lf 3473779)) (node (lf 1237135) (lf 129206509478091) (lf 1666395641519816786) (lf 126456722931776)) (node (lf 15906218125) (lf 133605361377491) (lf 139104597278908) (lf 15906218125))) (node (node (lf 11476770955) (lf 136902151184553) (lf 68725718605853) (lf 3457359)) (node (lf 5838659591) (lf 106115490054320) (lf 129758144512170) (lf 3391869)) (node (lf 1368103) (lf 100344827939109294114947084) (lf 68727329415221) (lf 133055269191766)) (node (lf 62125695639569) (lf 14832804051) (lf 8657969217) (lf 62125695639569))) (node (node (lf 1171471) (lf 103366643826858) (lf 133606435250403) (lf 3490139)) (node (lf 1269787) (lf 127007083520135) (lf 139104396091565) (lf 128652524994576)) (node (lf 12416589993) (lf 114912858300559) (lf 2040023) (lf 131956831289446)) (node (lf 1466419) (lf 12617996333166656897094) (lf 3277077) (lf 1466419))) (node (node (lf 10035389073414974177288) (lf 68723570745373) (lf 15504007367) (lf 3506539)) (node (lf 12550627467) (lf 14564335817) (lf 111225898279995991998988336) (lf 128653330300956)) (node (lf 15771984011) (lf 114912858284177) (lf 136905641238745) (lf 15771984011)) (node (lf 7852171285) (lf 12691900403601361141784) (lf 3326251) (lf 7852171285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dce27584ed0e61 0xd9a3bac2ff0595 0x1d623bbc36b05ee 0x188a3bcc7510912) (w 0x1754314477b8d92 0x1df635b86b48c53 0x1adc347477f8c4e 0x5f438547818d6a)) (q (w 0x1e1620382ca8f07 0x16ca2b7c4890add 0x1ac23c3c5d70d8e 0x1b2436347898d92) (w 0x1e3636486128f17 0x4d431886610be1 0x1744336478f8586 0x1ac23c9c4790f23))) (q (q (w 0x1e562d9878b8f16 0x15c22b7c56f09d6 0x1e2430347978d62 0x1e66191842c8f13) (w 0xda43cdc3410ee9 0x1e7e364868a8f3b 0xdfc16547a18d8e 0x198c2ed437b86f6)) (q (w 0x1e960be81b08f47 0x14b6216852d0979 0x1b4a3d3c6d10b65 0xdaa3d4c5b30baa) (w 0x1e40d747ab859a 0x13a4277875e8f5b 0x1cec22987448f5f 0x1e763ce836a8f63)))) (q (q (q (w 0x86a3d9c1f10011 0x11f425147b5845e 0x9bc15647b785f6 0x1eee3cf86668f73) (w 0x12242ba878109f5 0x1ef627785b50992 0xbdc17483790595 0x6b402384c28f7f)) (q (w 0x64c0cb859c8f83 0x1f163c686228f87 0x1bfa3e3c4d30a15 0x1f2637c86f70646) (w 0x18ba3e5c4950a19 0x8dc09e47cd8d5e 0x1f4603680088f9f 0x18fa3e9c2a30561))) (q (q (w 0x198c320463f8d26 0x182e2e7860a8c83 0x3d607a80f70011 0x186a07bc6c90cad) (w 0x1b0430a47d58ba6 0x1f563ea865e8faf 0x1f6638582910eb5 0x16ca3edc5b90eb5)) (q (w 0x1ea430846cd8d9a 0x8f611e87ce8f53 0x1f3e222831d0865 0x1cba201c4030f09) (w 0x1cea3c2c00900de 0x1f7e3c287dd88ae 0x13a3f0c0790e5d 0x1f8e3978009064a))))) (q (q (q (q (w 0x1f9607e81010011 0x87a3f3c6c90c0d 0x1fa63ac85730f12 0x188a3f5c77f0ae5) (w 0x1fbe10f87ed8fce 0x192a3f8c5d30c1d 0x1b24323464b8d6e 0xb2a3f9c6b10c8f)) (q (w 0x1b0435f47f5888a 0x1fe611787588fef 0x1e409047fb8e3a 0x1ffe0e2813c8ffb) (w 0xb0a400c0790359 0x172c2f948038c5a 0x28421845cb826a 0x1ffe0e487fe8be7))) (q (q (w 0x22402c28704c1 0x202607f880781f6 0x482405c17d0351 0x203e07f880d80da) (w 0x1fbe38e87ef0569 0xafa408c2a50e39 0x1f5c304481383a2 0x205e1108251102b)) (q (w 0x196240cc6c90c71 0x206e32486598d82 0x16d43ac481d883a 0x20862dd8758903f) (w 0x208e38e85bd0eb1 0x10b2412c6b70c79 0x9b43814827864a 0x1dec363470384de)))) (q (q (q (w 0x9ec363c5b30562 0x1c3413686fc9053 0x1c6c1c887249057 0x1bfc13d87688e4b) (w 0x20be2448476905b 0x6b2418c45b0ea5 0x144a419c07102f6 0xc0425147bf8f7e)) (q (w 0x1d9241ac5110a1a 0x1b4241bc4ef09d6 0x20843aa46d18cc6 0xbfc18185129073) (w 0xbfc1a083889077 0x1a4241ec36906d6 0x10fc3a246918ba2 0x139a41fc6fb0eb6))) (q (q (w 0xb241c448418692 0x14ec2b94843858e 0x15842e787570d6a 0x1ef427f87510d1e) (w 0x211626485ad0b52 0x1584423c77909f1 0x14ec2eb87570d16 0x2ec10f87e90c0e)) (q (w 0x21140d981af027e 0x16c42d685a907f6 0x1e426487590446 0x19da424c4570e5e) (w 0x15cc25986b10d92 0x1d5c1b5853b0616 0x16b42d485610906 0x13e43c085749097)))))) (q (q (q (q (q (w 0x16b42d4884b0ef2 0xda23c0c4c90eb2 0x13ec1b687790906 0x181c2eb868b09fe) (w 0x16b42d4813f043e 0x115c39782230b62 0x57c0c881dc9097 0x70442581af0362)) (q (w 0x4a409586db0e3a 0x1d641fd83d30dd6 0x13d422b872f00f2 0x213617283689097) (w 0x1ef4004836d0ea2 0x70407e8101108a 0x36436d871d0242 0x1ec411181290256))) (q (q (w 0x57c15e8246908b 0x532427c483035e 0x6cc0d7815b004a 0x213c11187510f7a) (w 0x1bac424836d06d2 0xf34264884b108a 0x115c39780790eb2 0x57c0e882468f7b)) (q (w 0x13941bc8512908b 0x15842ba8835090e 0x14ec2eb87570d62 0x87c09d87e90c0e) (w 0x4fc0ad82450176 0x1bac1fd8845035e 0x1d6411185b10b52 0x1d6c3a987bd0eaa)))) (q (q (q (w 0x211622b872f00f2 0x159c105842b0a6d 0x52c09e836b08c2 0x6c40af81c7004a) (w 0x9440b481df035a 0x188c2eb861304a6 0x9ec004870b055e 0x37c07e81010206)) (q (w 0x48c38e81210df6 0x1d54422812b01b2 0x16c42d480790f7a 0x1cbc1e687b10446) (w 0x1ef63a9875b08ae 0x90e12381390485 0x91e09b813b0489 0x77c0f382610e15))) (q (q (w 0x21261ae850a908b 0x6d42678279031d 0x409a805302da 0x170c2e285c10bd6) (w 0xec41fe86530caa 0x173c30086b50ae6 0x14e31286270b9a 0x1bec0d7801f01e9)) (q (w 0x99c13d81b304c2 0x123402982af0566 0x11cc09f81410286 0xfcc38582cd08f2) (w 0x25c0ef81e703c6 0x1a6428f85210716 0x16c42d685a90cce 0x14ec2b2875108b6))))) (q (q (q (q (w 0x14e39d85630eae 0xabc13d81230df5 0x1b6c02985d70c46 0x33406c80db0252) (w 0x16c42d4871d0486 0x1d6c3de87530446 0x1adc34e40538eb2 0x139206dc617012f)) (q (w 0x14340d48349032e 0x1de409f87550a26 0x18242b8821b090e 0x1a6c2eb85cd0d62) (w 0x16c42d485210d32 0x14ec3a9875108b6 0xcba07ac7590eb6 0x5b61b4836b0682))) (q (q (w 0x6bc22a80250e5e 0x40c404811d0e8a 0x98412f8049057a 0x3d40ef81e70e16) (w 0x88c02982bd0572 0x1cec2b187570aca 0x7443aa40538f7a 0x175c35885710ef2)) (q (w 0x16a429080f50d32 0x14ec3a9875108b6 0x19da07ac7590eb6 0x14343aa418f8f3e) (w 0xec626384c904f3 0x13921fec6c90d31 0x133e289850d0692 0xd0c19645c582ca)))) (q (q (q (w 0x1e4300c431086e 0x1b2617180268cab 0x1ef634d86c10c11 0x912425c2e306d5) (w 0x63c259484f8256 0x31c004418f89fe 0xc94429c0c910a3 0x98242ac4370242)) (q (w 0x1aca42bc201040e 0xfbc42a48598fee 0x157c39d48558242 0x6ba42ec05310b7) (w 0xc2c3d5485f827e 0x19e433684af08f2 0x182430685cd0ba2 0x16b41d8885f043e))) (q (q (w 0x2ec0e287ab8b62 0x1cbc375813d08b6 0x1d6c3a987510eae 0x90411c823f10ba) (w 0x15f42ad855d0446 0x906029855f0fba 0x21762d885a90565 0x6c4430c1910279)) (q (w 0x4fc385810310ae 0x88c10e821f03ce 0x86423c486382be 0xf641ee88658a4a) (w 0x181c333869910c6 0x6cc42e86230bae 0x218e11185b10b5a 0x9bc433c623055d))))))) (q (q (q (q (q (q (w 0x40c333870b0bae 0x2cc1ee812108f2 0x116c431885f0f56 0x1d4c3a887570e5e) (w 0x16c42d685a90eb6 0x15f42ad855d0446 0x90438e87b10fba 0x9423d5c0530abe)) (q (w 0x79c431c2af0f8a 0x37c081870b04de 0x1ec42d885a90242 0x98404f81f490d3) (w 0x9bc384810310ae 0x57c09e486b84ce 0x21b60d781b102ea 0x4fc384810310ae))) (q (q (w 0x181c10e821f03ce 0x21ac15786230bae 0x1cfc3a188690166 0x16a4120871d0f56) (w 0x1ec42ad82230b62 0x11e2120c0530abe 0x1a6c336852507ae 0x182430685cd0ba2)) (q (w 0x1f743f0824087af 0x1d12029c0530abe 0x1702120c72f08aa 0x42f487098d72) (w 0xf4c10f4743826a 0x1b0434d47ab8ae6 0x3f41d0860090d7 0x1b403987450012)))) (q (q (q (w 0x1f841a784550fba 0x14843de821c90df 0xf4c10e48718b62 0x173435886090ae6) (w 0x16a434c869b0bae 0x1e242b943d38b62 0x148c1ec83cf043a 0xf3e2d885a907a6)) (q (w 0x1baa1e9c7dd0fc1 0x21d60958873846a 0x16c429087bd0441 0x1a6c36086688f7b) (w 0x21e6292847910ef 0xf662d683d907ba 0x1fea1ebc3d70441 0x21ee3ac887590ea))) (q (q (w 0x21f63b085650e81 0x21f42ae855f0e79 0x156c2af873e8e7b 0x1dbc2b187408e7f) (w 0x1704000473f8e7e 0xbdc17545c18b86 0xc00380ca8b87 0xc2c33b84b28e83)) (q (w 0x28435e84370bae 0x1fdc346476f8b22 0xafc0c9818290fb 0x1d04090487f835a) (w 0x1dba441c0491103 0x840ae80090762 0x40c1418121027a 0x5a40c988830306))))) (q (q (q (q (w 0x16a40d781ad057e 0xec63a987b10b5a 0x1dbe01284830299 0xc2c25981690362) (w 0x13fc1b6836706d2 0x175c2e686770d1a 0x13242c886bd0d7e 0x6cc0e481d10eaa)) (q (w 0x1d4c2d685a90762 0x10c21d8c7dd0e5e 0xc7442184510752 0x24011836b06d2) (w 0x48444181ed03de 0x1ffc081826304c2 0xafc385812d03a2 0x1bec3ad826704e6))) (q (q (w 0xda2442c12b024e 0x2442188878046 0x10c40f681ef0752 0x40c14182610242) (w 0x220e09588830306 0x84435f85390b19 0x205c34681df0b9a 0x210c38584ff015e)) (q (w 0x37c08182bb06da 0x9409083690176 0x16b42d480050042 0x1cbc3d881270b62) (w 0x1ffc0d986eb0fba 0x4fc0e88755039e 0x3f42f981208d1b 0x220608088808be7)))) (q (q (q (w 0x7443ff81c51105 0x8409681af0362 0x4ac44080090242 0x1a340d848898be6) (w 0x7143aa88830992 0x4b43a981d10ffe 0xec421c85f30012 0x1f74397812b1102)) (q (w 0x2224081887f0f62 0x14c44283b10872 0x1cbc09588810eb6 0x21bc3d887dd0e76) (w 0x1a3629d85228763 0x79c12788150441 0x87c3c4857490ff 0x221601081ae9107))) (q (q (w 0x99c130809f0012 0x181c2eb8623055e 0x3341168881043e 0x48405985b10b52) (w 0xd9a066c7b10206 0xc942e1c36b0b86 0x222606080c30012 0x40c09080cd0dd6)) (q (w 0x3363ee872f0f62 0x116c445c55b0ead 0x19f415784b50ff6 0x18642eb85d10c46) (w 0xdac129830b0c26 0x6bc0d6802502d2 0x37c08080fd0012 0x16b42d488890242)))))) (q (q (q (q (q (w 0x1f7439787b10b62 0x217c066870b04de 0x219a446c71d08ce 0x2ec10f86070bae) (w 0x9bc44686eb045a 0x16a442f80cd0e16 0x119c39d871d0b62 0x22360c88182819b)) (q (w 0x1d643fd85390f55 0x79c3ab855b0a6e 0x184c35a825103be 0x189c2eb85cf0c0e) (w 0xdac21587d30c46 0x16c42d4813f004a 0x40407e800901be 0x6cc080888d0362))) (q (q (w 0x6c23d5c26f0492 0x22343f787d3827e 0x22243758881045a 0x9bc3d581210166) (w 0x1ec42d885a90492 0x1f74397873b0e3a 0x4f23d5c1b308ce 0xa243aa87ef839a)) (q (w 0x22c25981310992 0x16b41b583690616 0x17cc08b8450911f 0xbac00482c5058e) (w 0x5d40b4888f0046 0x8740ef826504c2 0x188c2eb86070cee 0x1bac440822d10ba)))) (q (q (q (w 0x40c09080b31112 0x3340d987ab0e16 0x21bc2d8846708c2 0x1d6c1d8871d0f62) (w 0x3363ee872f0ea6 0x10cc3aa88490909 0x10e426384c9090e 0x163c2c68571027e)) (q (w 0x181c35f86b5043e 0x189c2eb85cd0b9e 0x99c15786230c4a 0x79c385810304c2) (w 0x21a41e780b303be 0x11943ac87fb0a76 0x1d442b0855d0eae 0x21bc2d885a9019a))) (q (q (w 0x1d6c1d8871d0f62 0x1f74397873b0ea6 0x6c444681ae819b 0x8b411786ee8763) (w 0xabc3e282528cef 0x1bbe2d885a904de 0x1d4c3fd87810ea9 0x65c41a82bf0eb6)) (q (w 0x5a40c1888d0326 0x15942af886f00a6 0x74441e4053819a 0x14c0d6808b0262) (w 0xfcc1fa83b1028e 0xdac1b4842b06da 0x3f4079800905c6 0x215408d81010206))))) (q (q (q (q (w 0xafa029c0cd10de 0x4dc09c81d9053e 0x10ac20183f28f03 0x24171836b063a) (w 0x314090810101fa 0x14e066886f00a6 0x1c2c3d5c1030861 0x163c0f3838b0872)) (q (w 0x1a6435f85210a3e 0x188c31285d70b9a 0x1bec22d827b055e 0x1d4c38e87fb0ea2) (w 0x14ec2b285b10b52 0x158c3ab855f0eb2 0x116c0f38870907b 0x1d4c3fd87510e16))) (q (q (w 0x111c196804d04c6 0xfbc2188437022e 0x20f407981210166 0x157c3ac853b0aca) (w 0x10da41ec5630eae 0x31c1f78009009a 0x40c13281210192 0x3d40ef81e70e16)) (q (w 0x20f409586eb046a 0x14c3ab87590eb6 0x158c2b2855f10de 0x49c38e4053819a) (w 0x3d6139826f0df6 0x3d42c7841304a1 0x175c2e786bd0c2e 0x79c29086990d3a)))) (q (q (q (w 0x7d207ac5b10b52 0x99406384138406 0x3c40b4812104c6 0x16b4208883f096a) (w 0x1d6429d80f50e16 0x1d443a9845b0abe 0x158c3ab87450aca 0x21bc06680530eb6)) (q (w 0x2cc43d88708823 0x158c3ab855f0242 0xda41bc832e907b 0x202407f82e306d6) (w 0x162c2648755107a 0x173c35e867b0822 0x148434c869d0bae 0x14ec07a870b0b52))) (q (q (w 0x1d4c22d855f0eb2 0x1d5c3a285650ea2 0x14c3ad82410ac6 0x5b2208c86f019a) (w 0x20f640480ff05c6 0x31c1b5804d0011 0x48413283f10192 0x1c2c20881df107a)) (q (w 0x1d1422d853b01ea 0x1d4c3ac87510eae 0x21bc029875b0482 0x3342b185650abe) (w 0x100c439857280a7 0xdf416540cd87ea 0xd2c1b284e701eb 0x10dc21983eb0732)))))))) (q (q (q (q (q (q (q (w 0x16c40f382548807 0x17562ea861c8823 0x1cda30ec53b0b1d 0x482395c72b0abe) (w 0x1e4425483d8166 0xd9c03a87de9093 0xd2c27382cb06fa 0xe6c29884bd032e)) (q (w 0xc8c21b8433074a 0x1e3435e47df80a6 0x183242ac2511097 0x1f8409045d18ba2) (w 0x21a63fe824090bb 0x214c3c2832706d5 0xd3c1f880c9018e 0x12402584c48f0b))) (q (q (w 0x9cc42a858e90e3 0x24076883f0df6 0x16a4404870b03ce 0x215606f875b0b62) (w 0x20fc0f380f10e15 0xfcc1c584210a46 0x195c34c86b3019a 0x1af435f85d70b9a)) (q (w 0xb8c06f87450b52 0x1594231887110aa 0x1d6429d878510d2 0x158c3ab875b0abe) (w 0x90418f830b0f62 0x131c25f442180a6 0x9bc377858d02d2 0x49c385871d0ff6)))) (q (q (q (w 0x108406f85a901e2 0x21c442a82e306d6 0x1e14434856508c6 0x157c3ac853b00a6) (w 0x1ec42b187570eb6 0x5f425f48738482 0x4242c584c7111b 0xdac2108873107e)) (q (w 0x215417180050b52 0x21a42b2846310e2 0x1d6429d80530f0a 0x158c3ab875b0abe) (w 0x215403a87b10482 0x14ec3c2886910e2 0x158c3ac84630eae 0x1ec4120855f0aca))) (q (q (w 0x86a210c75b00a6 0x16c42d4857108d2 0x15943ac875110ea 0xc8c39787dd0abe) (w 0x148421c838b085a 0x182434e858f0a46 0x17342e786b10d7a 0x184c30a86170bae)) (q (w 0x16c42d481e704a2 0x2156210875b00a6 0x6c4309816904a5 0xfec2b986b10bae) (w 0x21a63ac85b10b52 0x130c35f84c70b19 0x1bbc31281690b9a 0x1bac095871d055e))))) (q (q (q (q (w 0xdac012887b10d2 0x1cec397832300ea 0x1d5c2b1855b0fba 0x14c2d885a910aa) (w 0x6ba42ac4210eb6 0x21060cb88410a0e 0x12f2434c32306d5 0x217a420c4c51082)) (q (w 0x19a41c4847903a2 0x185438e85cd025a 0x16c42d682530dde 0xdac16683670eb6) (w 0x1cbc02984210646 0x5a40d846ef8fba 0x21ec1a386ef10e7 0x118c298855b085a))) (q (q (w 0xb943a8884108b2 0xdac1b3802505b6 0x14c3ee872f0646 0x1d5a377c70b0842) (w 0x157c2b187590a76 0x1cbc03a86ee9083 0x9cc42a88410fba 0x40438586fb0012)) (q (w 0x1d6c08180fd01e6 0x100a377c0df0842 0xc8c26284bd032e 0x100e2b2856308c6) (w 0xe8442ac0730011 0x1084377843710eb 0x49c159871c911f 0xb1c28984510366)))) (q (q (q (w 0x7c1aa82e906da 0x1de41f98755059a 0x1acc2b880cd090e 0x175c2e686390c4a) (w 0x10942c586bd0d7e 0x16c42d685a90872 0x1d6c420856500be 0x157c429887b0eb2)) (q (w 0xc2c37784030e5e 0x1084029888f0642 0x33443a8430819b 0x33621086ef098e) (w 0x1de43aa81a50a19 0x175c3588571090e 0x22463ac85a90c0e 0x224410d81e70f05))) (q (q (w 0x1d5c3ad88410b62 0x33425f855f10f6 0x15942b1846300a6 0x144418083868f07) (w 0x11c429048938a1a 0x175c31c869906aa 0xdd43bc85710d62 0x1c2c0f388930eaa)) (q (w 0x1a40be81a50db6 0xc8406684bf0f06 0x16a443d888f0616 0x1d6c420805f0b5a) (w 0x1d5c3a8855f0eb2 0x1cbc2b2856308c6 0x14c21086ef0806 0x11402384c4819b)))))) (q (q (q (q (q (w 0x158c23180cd0f07 0x3361e980530aca 0x1f741d487df0e5d 0x33409083ef0142) (w 0x1bbc21b8433077e 0x14c41d443d38842 0xf4c1f780a1098a 0x14c21b8433077e)) (q (w 0x1bbc06681210842 0x1f7e3ee872e87a7 0xf4c194832310a6 0x108437780cd0242) (w 0xc8c397405380a6 0xaca066c7dd0f62 0x201438543d3845e 0x12fa210c1df03ce))) (q (q (w 0xdd442346ef89a6 0x16a426384d30eaa 0x99c12748478b5a 0x5f429c870b0b3a) (w 0x211c25f81691122 0x175c2e6868b0c2a 0x16c410d86070c12 0x158c231855f00a6)) (q (w 0x4f2447c0cd0aca 0xbf414982b902ce 0x14e41f9859d05f6 0x59e2ba857107ea) (w 0x1674448c5390a41 0x93c1aa826708e2 0x175c30986390d32 0xdd43bc81670d62)))) (q (q (q (w 0x5dc38588930eaa 0x5a425c817d034a 0x14c2d885ad0b52 0x1d5c2af87590616) (w 0x1d4402f888f027e 0x1cbc36d85650ac6 0x33c0414167819a 0x1ad42ed821d0aea)) (q (w 0x175c2e785d30c0e 0x1a3c34a83750ef2 0x211c0d987550d16 0x59c25f81a909a6) (w 0x1104165888f027e 0x1cc00483a10862 0x16a409586eb0842 0xc8423180530b62))) (q (q (w 0x1cbc2b187570eb2 0x21ec090805f0aca 0xc8c2af832910a6 0xd520b3c6db019a) (w 0x1a2c1ba85d70c72 0x16b426988470eaa 0x11c63cf86388843 0x1de40e083550a02)) (q (w 0x1084285875506ea 0xfcc16682fb05ee 0x11241658131080e 0x241d084310882) (w 0x1b6c0b3871d00e6 0xc2c02985ad0b52 0x17c2b2872f0642 0x157c19488530242))))) (q (q (q (q (w 0x48403480cd0646 0x59e066832910a6 0xd3c066878510b9 0x21520b3c1670482) (w 0xca60b3804b01fa 0x15cc1aac5390b35 0x16a434586b1108e 0x157c3ac856500a6)) (q (w 0x108609f8872880f 0x181c309821b04aa 0x940d745cf8b62 0x16841f982bb0ba7) (w 0x1a2c203884707ea 0x1b6c09885cf0bae 0x214c2b280df00a6 0x1cbc07984290856))) (q (q (w 0x12c07e80090646 0x59c081870b03ce 0xca443d85630eae 0x218a194c0cd0abe) (w 0x101e2d885a904da 0x1c74095812d0651 0x1bec0f3887b080e 0x157c08180f30e16)) (q (w 0x59c2b1875701be 0xf242274329819a 0x1ffc25c82110b42 0x6bc0d882bb057a) (w 0x5a430a84108bb7 0x72430481ad0b9a 0x176c09f814d0436 0x37c2b280530b62)))) (q (q (q (w 0xc7c06685630eae 0x28c002811d0482 0x12c09381090132 0x2660b382490652) (w 0x1b6c26981c10ea9 0x99c08981250b42 0x101c15982af0df6 0x16c42d480990e3a)) (q (w 0x188c0b380df00a6 0x10460be81ac8133 0x16c42d482b30366 0x5640b086c88bb7) (w 0x131c3bc84fa8c27 0x5f40e884bf0eaa 0x157c2d685a90366 0x3342b2856308c6))) (q (q (w 0x4742ed871d0822 0x176e0b3868b0c46 0x176c38581e70131 0x26606685630eae) (w 0x1e922e7c1e70b9d 0xa2c09e45db827e 0x97c30984db0c73 0x77c0be8411097e)) (q (w 0x1c2c40485db0436 0x2642eb86070b9e 0x118c02985b1023a 0x158c3ab856501be) (w 0x3340b3804b10a6 0x157c43d83290482 0x99c2cf4099819a 0x58401840cd8a72))))))) (q (q (q (q (q (q (w 0x59e1f38027060a 0x166a194c8150435 0x79c20343e789a6 0x176e2af887a880f) (w 0xb6c1a484d30711 0x118c1b58367097a 0x156c2ae872f0012 0x14c08080fd023a)) (q (w 0xafa309c7dd0132 0x2842cc8121034a 0x118c1d484c5097a 0x184c21b84330882) (w 0x264029855d0ab6 0x88c2ed887b025a 0x1a662b4887a8d1f 0x102c06e83070b05))) (q (q (w 0xea416580a10136 0x10cc3e784410b26 0x184c25e872f086e 0x157c09484630fba) (w 0x1d64375855d0ab6 0x1a3c34c871d045a 0xc1e111809900a6 0x184e2ae855b08c5)) (q (w 0xc1e18385db0f61 0x3b438584070df5 0xdac17180091012 0xc1c06f811d0092) (w 0x159423184c50482 0x1ec42b187570132 0x1e141a7885d0e3a 0xe222edc7b10482)))) (q (q (q (w 0x1e41b5836705ae 0x13642698241025a 0x15942b18463097a 0x176c02980990f62) (w 0x1a3e1a787e08bb7 0x17cc44085d30011 0xe2422081290116 0x12f426984d90596)) (q (w 0x1a661b5836705ee 0x10b435ac4410fe9 0x11fc2b385310d93 0xd9c17b86990c26) (w 0xfac364447f86d6 0xdac1b382f708fe 0x176c04c80530d1e 0xb743f2843688ff))) (q (q (w 0x1e7c2e742dd87d6 0x1cbc36d870b108e 0xc1401381a3011a 0x16c00483f305fe) (w 0x40408180fd0236 0x157c183843701be 0x136c224847f0eae 0x110425e82cb05ba)) (q (w 0x118c2628053088a 0x2642ed85630aca 0x109c1f781208a63 0x1b6a298c5db0a62) (w 0x175c096868b108e 0x1c2c20385cf0e3a 0x157c18380530df6 0x159423184bd0eae))))) (q (q (q (q (w 0x3cc08180df0ac6 0x176c04c85310866 0x21d2183c47f0e5e 0x4742628437008a) (w 0x15942b1830708c6 0x176c04c847f0fbe 0xc1e01180088133 0xd5223fc4e30b39)) (q (w 0x10c21aac51f098e 0xb5c35a4531820a 0x19f216bc36b085a 0x83c2cd45db8d26) (w 0x66c0d6468f8b42 0x6640d64699832e 0x1a642d087858326 0x1f3e0ac81ac8f3f))) (q (q (w 0x6c40ac80210299 0xfac16b4159835a 0xec402481b085af 0x86c2e8866c8feb) (w 0x17462d885ad08f2 0x1744336c13f0fe9 0x1c2c22d887b03ce 0x20243a987510eae)) (q (w 0x15942af809905c6 0xfc409082cd0ac6 0x111416e82ca902b 0x2054120842d0882) (w 0x155216ec3eb00a6 0xfae2d0859b041e 0xcbc1648343068a 0x158c2af809900a6)))) (q (q (q (w 0x2401287f4902b 0x205407e88478206 0xfc409082dd0096 0xa4c2cf42dd8132) (w 0x51c2b9813d0a72 0x1c743fa879f0d62 0x173c20383f50bae 0x1bec429887b07e6)) (q (w 0x1d643ab870b0012 0x158c2af80990b52 0x3f408180df05ba 0x942203c05301e6) (w 0x10ac20345cf83ce 0x101e02588150852 0x1594004804d02b1 0x101c09080c9018e))) (q (q (w 0x20563608678880f 0x217609083ef086d 0x131c431c5390b39 0x944257852104ce) (w 0x173430a86790d36 0x86c2e8860906a2 0x1c2c22d81e70cda 0x1d4c3a8887b0e5e)) (q (w 0x1d5c42e80df0206 0x16b4203836b0482 0x157c04c80530b62 0x90616e85630aca) (w 0x17cc2198101108d 0x1ec404c80530d6a 0x1f7c1b5836705ee 0x2643fa42dd8482)))))) (q (q (q (q (q (w 0x9043d881210206 0x14dc10181f286a3 0x941a844078b3e 0xc942f98009060e) (w 0xb7412087b10fbe 0x1f7c19283b086a3 0x90416e80990f62 0x87c1ee84768b9b)) (q (w 0x1ac42eb86070cce 0xdf43aa87790ae2 0x101c29c85490596 0x84090842b10f6) (w 0x16b42d485cd027e 0x2418e80530b62 0xda43d883250be6 0x1d6412087df06a2))) (q (q (w 0xb7404c84610ab6 0x138a1eec5610ea2 0xb2c2cd837d0f3e 0x40c218839b0a52) (w 0xc7404c805307ba 0xd441b487b105ba 0x4c21eec2410fbe 0xa3c14384e30702)) (q (w 0xf042cf859b0fb2 0x48421880c30752 0x17cc2c282490206 0x138c28381ac880f) (w 0x167c2cd819d0306 0xb74192831d00a6 0xd441b480990f62 0xea223bc2410fbe)))) (q (q (q (w 0x60c0d645cd8782 0x14c26f85070ba3 0x1ec43ef82dd064a 0x159a2ebc2410132) (w 0xa740ec850d0932 0x79c1e74607827a 0x181c14a87fb079f 0x14e438585d70b42)) (q (w 0x15442e6843101e6 0x101c23b854d0eb2 0x17cc004835106d2 0x1f7c16e831d064a) (w 0x1d5c04c82410f62 0x14a2ebc05307ba 0x4b414e46078f3e 0x1a6427146078c0e))) (q (q (w 0xe2430385a10ccf 0x3cc16385510bae 0x101c23b85cd0862 0xc94004835106d2) (w 0x14c04c87df063a 0x1ec416e85f307ba 0xc7433345d78482 0x9043ef87b105ba)) (q (w 0xf643de46078132 0x1d440f3866d08b6 0x168410785550aba 0x175c165837d0c0e) (w 0x11dc29c85cd0862 0xf743ab84070e16 0x17cc004835106d2 0xb74192831d00a6))))) (q (q (q (q (w 0x1d4c12087b10fbe 0x4fc1d843518132 0x1bac1fd87e907b3 0x2642d885a91112) (w 0x1d6429c80b3064a 0x10a43ef812110f6 0x9043d882dd06a2 0x15841e7875687bb)) (q (w 0x1c2c3ac887b07ba 0xf643de43cf8a72 0x1d443ab81e708b6 0x14e41e7855d0ab6) (w 0x2cc04c8753064a 0xb741a884290242 0x90438587df0f62 0x116c1ec83d6879f))) (q (q (w 0x156c3a8875703ce 0xc942d885ad0aba 0x48405980990ea6 0x1ec416e83510852) (w 0xf5e120870b0fbe 0x4ec101837d08fd 0x27c18381f306d2 0x1ad4192831d0132)) (q (w 0xd44214812100a6 0x9043ef87b105ba 0x118429b41f3879e 0xa542e843d98ac2) (w 0x2406081310576 0x119418084850042 0xb641b4837f064a 0xf3c0f983d90ace)))) (q (q (q (w 0x4841eb8099084a 0xb7435a87df0852 0x1ec402983510892 0x199c2ce43dd8482) (w 0xb641b4837d07ba 0xf5c0f983d90ace 0x109418e8099079e 0xb741a880530d6a)) (q (w 0x7ce12087df0f62 0x138c1e7c37d06d1 0x98c04f8197060e 0xc7404c859904c2) (w 0x14c35a87df064a 0xb741a884290242 0xf5e0f982410f62 0x30c1b4837f0261))) (q (q (w 0x95c04f87e3060e 0x10a409086b50fba 0x7cc147805b050e 0x1f7c16e8325063a) (w 0x1ec402983510892 0x52424243dd8482 0xc041bf81311112 0x72c046435d86ba)) (q (w 0xc1c17e80c10262 0xf64232835d06d2 0xa1c02d813d07ba 0x2642ce828f0516) (w 0x10943ef8325063a 0x48402986b50892 0x1ec416e83510852 0x72e1eb81f30482))))))))) (q (q (q (q (q (q (q (q (w 0x27c17ec20503e9 0x72c2cb82610a56 0xd44214812103e6 0xb7412087b100a6) (w 0x72e28384e280a7 0x7ce39e845b0e7d 0x14e12080530e75 0x12bc34e86b70cf5)) (q (w 0x175412742418a3e 0xd461e485a085bb 0x14e029809910dd 0x167a04cc4870909) (w 0x4fc10f435d850e 0xf5e264859086ff 0x4821ecc2350e4d 0x4821eec0750042))) (q (q (w 0xe7c21b44078856 0x11de26484fe873f 0x1bd223fc6b70cd5 0x941f945a984e6) (w 0x175e1e282ca8b5b 0x482303c07906cd 0x4ec0ee466781fa 0x14440b184a28cdb)) (q (w 0xfec2b946798a16 0x1854360863a8d37 0xd561aa84ae8c2b 0xdaa34ec5db0965) (w 0x1c2431646b780f2 0x1d0a316c2c30002 0x15620f2c1e103ca 0x166a384c597041e)))) (q (q (q (w 0xd0c21843c7878e 0x1e2c2b9473f886e 0x1e7e29d878b8b66 0x106c3d8c6590d95) (w 0x159423147bd8b66 0xc5431647d98ac6 0x6742cd430d861a 0x10b4025832c862b)) (q (w 0x9ec15747dd8862 0x1fac15747df8b72 0xd2c27247e38b7a 0x1fae08182608fd3) (w 0x12ba423c1d90a19 0x144a42ec4e90992 0x1f34321486f892a 0x19721bbc3770586))) (q (q (w 0x12d420d867d0d26 0xd2426046438626 0x130617f879b0596 0x19f6102820f04bd) (w 0xd9a349c7cf0361 0x12f23e6c04b0086 0x21ce18f87cf89b2 0x193a3d4c7a90439)) (q (w 0x16ca3f8c21d0fe2 0x1b4432746cf8d9e 0x1b2c2d946d18b66 0x1afc36086ca90eb) (w 0x18cc16146bf8b66 0x1b2e236821e8c67 0x193a440c06f0241 0x1754369464f8cc6))))) (q (q (q (q (w 0x223e2d982551113 0x1ea2308c62b0c21 0xd9244ac0bb046a 0x94244bc367003e) (w 0x225c175489984e6 0x1e842d9489b86ca 0x227624484728f43 0x162a317c62f0585)) (q (w 0x151c2cd458b90fa 0x228618f889a913f 0x124a161c6310585 0x18c6239847902a6) (w 0x10da32fc6630cbd 0x22242d948a3820e 0x195e3bd86569113 0xcaa3bdc4410b35))) (q (q (w 0x229625f84bd009a 0x19aa444c88904a1 0x99c15f466b904a 0x16cc3d8841c904b) (w 0x229e16883528f63 0x1c22454c4950a15 0xa8c3dc47098792 0x1ed615287b48f73)) (q (w 0x59a40bc2a7102d 0x16e4414416787d2 0x171e2e3800087d3 0x4d2000c5c90001) (w 0x17ac09a45c98bd2 0x17ae2f681348bd3 0x4d22f6c5ef0269 0x18dc19f41358be2)))) (q (q (q (w 0x16ce36985b2867f 0x178a2f3c6c10bcd 0x18ac2ee45e38cc6 0x179631585e48bbb) (w 0x17d22f7c6b90cc9 0x1ae42fc45f18d72 0x17a635d85e88beb 0x17aa2fcc6af0d4d)) (q (w 0x1abc31745eb8d5e 0x18be34486728c57 0x171a2f6c6890bd9 0x198416145c78cc2) (w 0x17fe31085fe8587 0x1eda000c6210001 0xd240e5462182ba 0x18de2dc87b88397))) (q (q (w 0x19861fc83f70585 0x229a331c0250011 0x18ea332c4ef0626 0x128c289463b8cb2) (w 0x19ce272819b026e 0xaba344c0e71131 0x196443a46a784da 0x1ae618987bc8d5f)) (q (w 0x19e235dc34b0a21 0x123c3c746c189ba 0x1e1c311448d891a 0x1b4e3d084fe891f) (w 0x1ede2b987f307c1 0xcba3dcc31d1135 0x1ef61b48365008e 0x20a62cf819d09c5)))))) (q (q (q (q (q (w 0xaca3d0c7a109f1 0x14084448f891e 0x229e0b5878e9133 0x1b4a455c2870b41) (w 0x25c31e46d38992 0xb4c1ac48ad8a3e 0x106a457c4f300c6 0x2ec3db463b8c76)) (q (w 0x97c07d81f48f6f 0x197c33748b184c6 0xc4c16884730836 0xbac1b448b389de) (w 0xcbc45ac0470006 0x12f245cc89b116f 0xf042cf48bb898e 0x22fe0cb84e6917b))) (q (q (w 0x22460c4bd098a 0x8d43db48c3803a 0x231626988a48f6f 0xf7c25785db0c99) (w 0xe4418982d108b6 0x23260818432918f 0x166a414c8290b35 0xc8c46048cb8a9a)) (q (w 0x233613786c69183 0x196a107c20f0b41 0x121c28548cf812e 0x234e1a184bc91a3) (w 0x1ae246ac36d0a15 0x113416546b989e2 0x172c34348d78896 0xf1e1e283c691b3)))) (q (q (q (w 0x236e17d82f70a15 0x237628883010a19 0x237e26984dd0fb9 0x1432470c3450659) (w 0xc8425e48e38332 0xcdc25748e589aa 0x172c33a4337867a 0x23a6143826291cf)) (q (w 0x98a468c8d108e5 0x1f1a475c2650826 0xaca181c2ff0606 0x2941d448ed8c46) (w 0xb441ef48ef8866 0xa140bc826291e3 0xfae26e83ea82f3 0x294479c32d0865))) (q (q (w 0x23d63ee83a9000e 0x3363c580cd055d 0x110e22384430595 0x12f4262834b117d) (w 0x17ac2fd8172888f 0x17ee26e859a8bd7 0x10cc1c5830b06a9 0x135425e43558862)) (q (w 0x23de24d82ca917f 0x23e620284010595 0x23ee20584090595 0x1dd61e283470ee9) (w 0xaba477c8ef0859 0xc843e748fd84de 0x153c145859e8f9f 0x17242fa817091ff))))) (q (q (q (q (w 0x1b3404b851e8beb 0x240e14d85a09203 0x1b44478c39111e1 0xd1421646d189e6) (w 0xd1c16549058696 0x242626f859c920f 0x227e16584dd113d 0xafa485c39b0d6a)) (q (w 0xbe444d490d850a 0x1dd42cd490f86ca 0x244e18e88ee9223 0x151248ac0df0241) (w 0x7e628f852503f2 0x1e661e483c10f31 0xb2a489c2c91225 0x982465c6b51196))) (q (q (w 0x1141b34917813e 0x22fe18f88be9233 0x172a48dc2c7089d 0x97a48ec1b7037a) (w 0x146c10e491f850e 0x1ad43cc83e69243 0xb0c35585408f33 0x175e1a185d68587)) (q (w 0x248e1d28105086d 0x228207ac37901e9 0xf1c16548a1858a 0x144a492c4d30606) (w 0xd14339492782be 0x126442346738cf2 0x24ae0f882649253 0xdaa3cac7950ae9)))) (q (q (q (w 0xe74218492d85ca 0x24c60b784b4925f 0x138a1f5c2c907d5 0x12a42c649338592) (w 0x24d61c883e08953 0x1f8a49bc39107bd 0xe443db47e38a76 0x206c1f249398a76)) (q (w 0x1f54129493b8836 0xbe418187bc927b 0x140c2cd4303858a 0x2506320867e927f) (w 0x250e16583bd0fb9 0x1aaa4a2c0a70751 0x15fc28546ab8b8e 0x16724a3c4dd0b36))) (q (q (w 0x39c20e49498336 0x8405080089297 0x253e0be8264929b 0x6b24a8c2730b21) (w 0x13a423b495382d2 0x25560c0826488ef 0x9924abc103086d 0x6a24acc2630406)) (q (w 0x11ec0d4495b83a2 0x257e0e981ac92bb 0x6ba4b0c17d04c5 0x6c223dc47b0a12) (w 0x120c0d749638906 0x1a4c0a681b08907 0x167a4b3c17f12cb 0xe4440e49698406))))))) (q (q (q (q (q (q (w 0x940d8481d926e 0x12ae255858c92d7 0x25b621980a50859 0x6ba4b7c1830351) (w 0x1e41b4497183a6 0x118429b856692e7 0x108c40d83de92eb 0x25de0f7825e9037)) (q (w 0x131425f83450655 0x25ee0e9883a92f3 0x32a4bec1f104c1 0x5324bfc02307e2) (w 0x5240d4498182ba 0x98c051825e9307 0x261e0cc8510930b 0xb2a4c4c34b0cf1))) (q (q (w 0x184c25f498b85b2 0x23463c888d0931b 0x10c2287c4870a1d 0xdf41b2498f8d6a) (w 0x264643b851e86cb 0x264e09b81c71069 0xe1a4cac85d0eb5 0x31c33349978682)) (q (w 0x266611686ea8ccf 0x224cdc2030541 0xefc483499d813e 0x60a483c4370866) (w 0xec44b2814d026e 0x26861708964933f 0x4c24d1c17b11d5 0xb8435b49a583a2)))) (q (q (q (w 0x6b40ad804d029a 0x25924d3c079035e 0xd9c17089a9809a 0x144c3aa42e186d2) (w 0xca619482509357 0x98c132828303e9 0xd9c17b8906935b 0xc8c26249af86d6)) (q (w 0x26ce3bc85709363 0x167c2ce834b089d 0x26de0f38522936b 0x86a4dcc3470711) (w 0x75448649bb83ce 0x216642c8570937b 0x3724dfc19d09cd 0x28409040dd82c2))) (q (q (w 0x112421949c181fa 0xefc21949c381e6 0x1b6a451c8a30752 0xb6c1e749c58252) (w 0xb2c1cd898e85b7 0x110445e898e879f 0xdf417548bd858e 0x784138824e938f)) (q (w 0x1d44264271854e 0x272e1a1832e9393 0xbaa4e6c45b0e91 0xbe417549cf85f6) (w 0x14402a874293a3 0x15622d852080a3 0x13124e9c49b0a15 0x14024eac4bf068a))))) (q (q (q (q (w 0x9ec37d49d786ea 0x276e26b84be93b3 0x275425f89bf04c5 0x9bc16e85b2937f) (w 0x5c42e385fc85bb 0x2776081826482e3 0x5ec4efc06d0359 0x6a402188c293c3)) (q (w 0x5ec00448c3835a 0x98a4f2c26313c7 0x261446149e781fe 0x27ae0ba89e984c6) (w 0x27b621383bf0755 0xc4c23b847106ad 0xf242aa447186ea 0x4f24f7c5a10b3a))) (q (q (w 0x16ac23849f182ea 0x1e12238c5b10b5e 0x5340d449f380e6 0x224f9c19913e6) (w 0x1b403989f5930a 0x27e6095871c93ef 0x3044fdc0fb0241 0x27fe036885493fb)) (q (w 0x10da500c0ff0011 0x81c12f4a03814e 0x57c0ad81a8940b 0x282614788b0940f) (w 0x1552505c3bf074d 0x137c4c9435186a2 0x5dc26d84be941b 0x5d43c28262941f)))) (q (q (q (w 0x284e15289f89423 0x154a502c2011409 0x2024385435186a2 0x2856269850c8aa7) (w 0x6a4039815b0299 0xc4c1a94a17835a 0x286e153870a9433 0x284c50ec55f0485)) (q (w 0x28860ad81ae943f 0x288e50f812d0db5 0x324512c0730241 0xe8432a8666944f) (w 0x5ec0818a270012 0xae450e465582fa 0xdd44d54a2984c2 0x19fc320835706da))) (q (q (w 0x1cbc3a28313096a 0x1d5c2d885af08b6 0x1d4c2b2875100be 0x284c2af824502ca) (w 0x19540be81691446 0x1ecc0d280791436 0x48450988571452 0x5ec5138009018e)) (q (w 0x167c41f4a239436 0x16c432f841f0872 0x1d4422d87569453 0xc4c514867f096a) (w 0x1d142b285630b5e 0x5b410587530e5e 0x6bc0ad8025048a 0x5ec0b48a130abe)))))) (q (q (q (q (q (w 0x2450d865502fa 0x3ec12c8a1f057a 0x5ec51180df023a 0x49c50e4a239436) (w 0x27a2509ca131446 0x284c50f82bd0572 0x40c1314a139436 0x287e0fa8260943b)) (q (w 0x20fc189863b06b5 0x16bc3a9872f0e8a 0x215c50f463b8b62 0x288e0fa8264943f) (w 0xfec2d885ab1271 0x24e61a584e28b63 0x28a62cf859d02fa 0x4f414181ed04b9))) (q (q (w 0x28ae0d281c50392 0x162e23b85390b15 0x13124bcc17d12f1 0x1cc0d84a2d82fa) (w 0x28c62b08974945f 0x16ac1898375031d 0x1194242418f8b5e 0xa9438d4a338ac2)) (q (w 0x28de1528728946b 0x167a51cc3750e45 0x82c49cc59d1272 0x6a40be84ce9477) (w 0x158c2138a0a947b 0x52c0d744278a6e 0x6e00d88849417 0x235c1a386b5089d)))) (q (q (q (w 0x5dc4ed48858792 0x28fe164838693b7 0x60a520c15f0a19 0x4dc50381af008a) (w 0x13ea503c15f02b6 0xa1c15f4a438912 0x134c10783e6948b 0x167444285a0841f)) (q (w 0x1e9c3208356910b 0x1672523c4550626 0x249a524c54f0516 0x134c2ce4927893a) (w 0x29362a7859a9497 0xb2a527c313083d 0x3e42184385870a 0x26464c8847294a3))) (q (q (w 0x1e862db84c90f41 0xd9a3dbc3fb0f6d 0xd0c3de4a538646 0x1d6a52ac89b05d6) (w 0x1f6c38e4a57903e 0x116c3c986ce8fb7 0x29661c8893a8f27 0x1baa180c3010949)) (q (w 0x296e3ac84a587f6 0x21de23988770a49 0x1cea51cc5111471 0xa5415f4a5d94b6) (w 0x1140d44a5f838a 0xb8603882e094c3 0x6ba0bfc17f0f81 0x5740d747c194c2))))) (q (q (q (q (w 0xcbc3bb4a6182c6 0x12742674a63858a 0x2407f812094cb 0x52409e49fb93f6) (w 0x2782534c46114cf 0x5ec4ce4a6b8576 0x20fa536c26104c6 0x18d2537c4390862)) (q (w 0x154416545ff8bfe 0xb14164840c8aa3 0x72a538c741065e 0x2944f641cb8336) (w 0x1296252873a93db 0x11da3bdc5490ef5 0xdf44e944778b6e 0x18762da861c93a7))) (q (q (w 0x24d21ebc5b707ad 0x1154332493588a6 0x23c622a88f08ccb 0x275a181c2ff0605) (w 0x115436849d789da 0x269e00189a68da3 0x2992170c00305c1 0x16ec2b74a65826e)) (q (w 0x1e7e2da879e8adf 0x1ee2321c4550c85 0x114c40d47b9858a 0x24ee229893a9037) (w 0xb72466c2a31199 0x13c452342a38546 0x1e8627487a085bb 0x22ca3c9c4ef0f25)))) (q (q (q (w 0x114c49b48b388ae 0x268e00389a2926f 0x1ae2321c4f10c85 0x114c40e46b988aa) (w 0x291e03c816c903b 0xa8a466c5b91199 0x114c52c42a38b72 0x231e22b88c688a7)) (q (w 0x118a271c19709c5 0x243252cc4810a66 0x10a41974a73848e 0x116c23a4a758096) (w 0x2266001889894ef 0xafa53cc323135d 0x11f44c04a7b848e 0x65c0c1447d804a))) (q (q (w 0x29fe25c804d14fb 0x29f2217c38b085d 0x139253ec1a90f82 0x29f42864a81858a) (w 0x1ada541c13f090e 0x128a4e3c607138e 0x298c17544a39502 0x1342e14a81948e)) (q (w 0x2a1e02488c2950b 0x2a263b184890ee1 0x20a042c0510109 0xadc2ce408380c6) (w 0x12464738490856f 0x1cba545c07505b5 0x221a546c6db06ea 0x9cc30e488780ee)))))))) (q (q (q (q (q (q (q (w 0xe241918776951f 0x12fc4ea84e69523 0x1d1449a873a89cf 0x108a54ac7571527) (w 0xc4c25a4a978626 0x2a6e0be89e89533 0x23202dc34d00b5 0xa0c09e434d80d6)) (q (w 0xd7c25e4a9d850a 0x137c2d04a9f8a22 0x137c1a889089543 0x24360e2890c9547) (w 0x84230fc5ed0c3d 0xdaa1e1c3c30782 0xafa2e9c0770ba6 0x2a9e11f8aa58392))) (q (q (w 0x982554c4890ae1 0x24b2501c1051406 0x21f423b492d80ee 0x4ec51d487d87ae) (w 0x2aae1fd89349477 0x24e44f789330aa9 0x26616680989267 0x2ab6499819b13dd)) (q (w 0x2abe273819b097d 0x133a459c3911165 0xc2c21b44a38946 0x16d435f861c9563) (w 0x2ace0e489828d7f 0x2aca55ac1051185 0x2ec4414ab782fa 0x872441c23507f6)))) (q (q (q (w 0xa2c1304ab983ce 0x124026839e9577 0xc5618a859e8093 0x6a255ec1751309) (w 0x13741c34abf828e 0x22ca560c50d0a26 0xa4c09e48b388b6 0x2b164098ac3852a)) (q (w 0x28545608079133d 0x20ec0968007000a 0x157428685950b06 0x764409849d050e) (w 0x1654423499f958a 0x4844bf836a908f 0x426004810900ea 0x424001806f0b85))) (q (q (w 0xd7c53881208213 0x426084832f0096 0x209c21881831185 0x157c20683bd0212) (w 0x16542cc855d0b06 0x144c1bc837d0a1a 0x285414b8295050e 0x204c24e812b133e)) (q (w 0x2b02084cac503b2 0x1d12206c5831076 0x1032413c72f0626 0x7644098109108e) (w 0x4260968ac5093a 0x4f2206c4ef118d 0x42411f823909be 0x211c15b850c908f))))) (q (q (q (q (w 0x426084857d0af2 0xe1a15bc2870b39 0x5a40d4484780f2 0xa9c4dd48c7827e) (w 0xc00e85d0933f 0x26ee2788a188ba3 0x18f250cc5d10299 0x16dc367463d8c16)) (q (w 0xa9c4444a71854e 0x94401d81729113 0x208a560c2a7049e 0x2a52562c7db0a9e) (w 0xe444db4ac78c9e 0x123e117848e936f 0xd624afc06912bd 0x1b4a564c2d109e6))) (q (q (w 0x107a565c5b706ea 0x51c0d7493d927a 0x2b3e0ce89e8959b 0x7ec2a0891d0d59) (w 0x2b4e007814495a3 0x8a611982290b95 0x12c256ac14b0011 0x13a43694ad78bb6)) (q (w 0x8a611486328da7 0x225a56cc0710011 0xc941b34adb8646 0x133a032c06515bb) (w 0x29c256fc7cb032e 0x2b8627484c915ae 0x1ff2571c1c70279 0x2b9e0598ae581be)))) (q (q (q (w 0x1f9c3c68ab904a2 0xa9c43381e7054e 0x181a433c26f0b72 0x174a574c30b06da) (w 0x294c4e384bd0a0e 0x2bb6029878695d7 0x291a577c2af0c46 0x6c44b28003004a)) (q (w 0x2bce1538aec95e3 0x6a48ac0b31229 0x12b420f4af58366 0x17c4a944ad8b22) (w 0x2bde17b851292a7 0x204a57cc13f0f69 0x2852100c2030402 0x237446b4afb8932))) (q (q (w 0x1ad257ec4df0b42 0x744c04aff91ba 0x2c0e1da85449603 0x16ca582c5f10b91) (w 0xa9c2e745b380a6 0x1ddc4dc83668b9f 0x59450a8a069373 0x2aa62dd8aa8960f)) (q (w 0x124a24fc49f0b05 0x2c2623a847905da 0x144441d834b0595 0xca615383288697) (w 0x1492585c54d01e9 0x1174581c5211606 0x17242e585ef0d5a 0x17be269851088bb)))))) (q (q (q (q (q (w 0x109a1a5c3c50695 0x130a052c537014a 0x23da213c1910336 0x1386288851309c2) (w 0x13841c2c3830709 0x23de103859c89c3 0x23da583c1cd160d 0x116c29248f78416)) (q (w 0x25be3e0896e961b 0x2c3e28888dd1109 0x169621c82670b49 0x15c42ba83b70a85) (w 0x150e46c84d0876f 0x2c0a19cc33909a1 0x205425a48d98d5a 0x22da588c45b10ea))) (q (q (w 0x20dc3ae43038606 0x5d426747af8f5e 0x22de1c88522906f 0x98413281930541) (w 0x2c5603b81ae9627 0x217e0d9805f10bd 0x282a58bc49d0a25 0x5f45324a0b80ee)) (q (w 0xa0630f82809633 0x1f2a30fc27b0ded 0x6c23e5c19d0332 0x1dc3494b1b80ee) (w 0x13c42748734963b 0x2c862db8754963f 0xe0424e81db0a25 0x19dc1ec86e683b7)))) (q (q (q (w 0x2c8e147863887b3 0x1b82550c28f1541 0x12e44704b25845e 0x170434144b9809a) (w 0x238646e89968d07 0x2222161c2f10585 0x7bc1304b2783ce 0x79c1c885249653)) (q (w 0x14340ce84ce9657 0xb4422d8878965b 0x2cbe0b1886090f3 0x24e2598c2951545) (w 0xafa599c13b0526 0x134c4944b3583aa 0x2cc609d8b309253 0x294413088bd1289))) (q (q (w 0x2cd24a2c0f90892 0x252449c4a51852a 0x2cd624487949293 0x76459bc499099d) (w 0x111c47741d9826e 0x29d2223c2c90642 0x67c02d4a758686 0x67e153825080b7)) (q (w 0x952128c2a704a5 0xa9c1274253854e 0x9561538688849f 0x28ea22bc4571591) (w 0x11544dd4689840e 0x28ee0848b309377 0x2a8a521c5bb1485 0xa9c49e4aa38276))))) (q (q (q (q (w 0x223e153888e927b 0x2512247c2a5091d 0x13c456549458522 0x2b2e2778b109593) (w 0x2ae244ec4eb1139 0x13ac5214ab9854e 0x115622a8a4e9487 0x1b4a247c5bd091d)) (q (w 0x75c27046d38b6e 0x1386279887883af 0x111a14dc29b15f9 0x11c451444791ca) (w 0x228e1638a3e90f3 0xea41df82c911e5 0x65c09e48f38c02 0x293e2648752947f))) (q (q (w 0x1afa43cc00710f1 0x1d643ab875b107e 0x2c461ba845695fb 0x2cc637e80e70e8d) (w 0x1dcc3af84f30e69 0x128e25188348e6b 0x1dce3a884f30e5d 0x25ba59ac4eb1669)) (q (w 0x13bc3864b3982ba 0x13bc37f4b3b8e1e 0x1eec23c4b3d8dfa 0xf601e85f48f77) (w 0xcdc1dc853f0f1d 0x14fe13989510b1a 0x2a3a2fac1a506cd 0x13c4398478f887e)))) (q (q (q (w 0x1d54275875092a3 0x99c0b4824e951f 0x1dac2758760967f 0x2d0e191896c9683) (w 0x1c5a5a2c0690261 0x2a5e390871b152e 0x26ba5a3c1250dc1 0x13448c4b49864a)) (q (w 0x2c361c88b0c9233 0xb241bc86c10595 0x1e1c31180cc8d83 0x1e1e2cc8afe819b) (w 0x1c1e38684f30e0d 0x1d724b4c20512d1 0x13cc399475d92a2 0x170a3aec75d09de))) (q (q (w 0xa72021c04b0086 0xd7c1954951840e 0x1961c0806495ff 0x24ba5a5c17b04c9) (w 0xbec174492f81fa 0xe861d08530969b 0x160a06dc0db0b9d 0x58401644a18942)) (q (w 0x267a016c5130612 0x5ec4b24161827e 0x2d462ad88b0969f 0x2d4e0be8aaf0821) (w 0x2d5658f84ed0ec9 0x2d5e2da85b70ed5 0x1aba47ec2a711f9 0x2d6622a86af80a6))))))) (q (q (q (q (q (q (w 0x2d6e38b84f10e41 0x1d263a484f10e59 0x1aea466c0531199 0x13cc38f46bb868e) (w 0xd1c4c44b5d8e2e 0xd0c21386ba9313 0x2c7c5aa873296bf 0x8cc0a0821e8e67)) (q (w 0x293e52787548467 0x2c7e39784f10ea5 0x246a5aac4d311b9 0x19dc159491b858a) (w 0x187e30f873896c3 0x2cda5b1c1ef13e1 0x2d8c1304b37826e 0x293c3ad4b6384c6))) (q (q (w 0x4be097824496cb 0x27a25b3c0f1144d 0x2da615781b304ce 0xaca590cb210eb5) (w 0x25245394b6996d2 0x1ec2539c2871272 0x2d1409047b180a6 0x2dae24e850a968b)) (q (w 0x2db639b84f10ecd 0x2dbe39c84f10ed1 0x1e3e3c7884b04a9 0x107a1efc05307bd) (w 0x14c20e441f80a6 0x106e029841a883b 0xf921f1c05307c5 0x14c1f043e580a6)))) (q (q (q (w 0x108e029842287c3 0xd621abc05306ad 0x14c1a9435980a6 0xd6e029835a86a7) (w 0x1e7a1f4c05307d1 0x14c3d4479f80a6 0x212e02988948f53 0x1b323c5c0530f15)) (q (w 0x14c43a46cd80a6 0x1e9e02987a690eb 0x1eda367c0530d9d 0x14c44747b780a6) (w 0x225602988ae911f 0x252a151c0530545 0x14c3d048af80a6 0x1e4e02987928f43))) (q (q (w 0x15ba480c0531201 0x14c35f456f80a6 0x222602988888d7f 0x123a49ec0531279) (w 0x14c564448f80a6 0x29c60298a709297 0x12b2564c05315c1 0x14c36944ad80a6)) (q (w 0x1b1e02986c68da7 0x2c9a565c0531595 0x14c59a4ae180a6 0x2bf60298afc964f) (w 0x2a5a3cac0530f29 0x14c0664a9780a6 0x336454889a80a7 0xf8259ac64f07c5))))) (q (q (q (q (w 0x272a3f8c5ab0fe2 0x272e52a889b0006 0xf9249ec0e71279 0x541844a5585a2) (w 0x740a64015803e 0x1f544574b71835a 0x8fc11c813c8fab 0x6a458081ac847f)) (q (w 0xa1c11c88b0915f 0x8fc5224b01948a 0x682580cb0102ea 0x2543164b7382ea) (w 0x137c4c3462d8766 0x255607f8954930f 0x2a1a5bac7f710e9 0x5f43494a87800e))) (q (q (w 0xbe182802e96ef 0x2b62182c34115fd 0x2843004ad99636 0x233c2114105820a) (w 0x1fcc34d48cf8a4a 0x4f2555caab0a76 0x2bfe0bd86931422 0x250658889410961)) (q (w 0x27ea5bcc11d0f49 0x940b649fb8296 0x2df629d869a96f7 0xdd444e866b1375) (w 0x12fc26b89be8cd7 0x22763ec897889af 0x108a4dfc3910f61 0x169c1204b7f8722)))) (q (q (q (w 0x36e06d89b68483 0x13424dbc55d1135 0x27041d446838d06 0xcae1a1832a9703) (w 0x53400b876f0611 0x234020805a8613 0x74c1a6404186ce 0xd3613686fa811b)) (q (w 0x1c725c1c1990279 0x4f22dfc7550b7e 0x1f6c524859d051e 0x2e1e2af8822970b) (w 0x17d648c832f0be9 0x160c0af88f70279 0x142428380f50a9a 0xd0c0664b898322))) (q (q (w 0x2e242fa82c509ba 0x17ea066c7db0b7e 0x13742858b8b8aee 0x2e363ed85f50b7e) (w 0x2e342df8b890fb5 0x3364118b87019a 0x2e363ed854d0f85 0x60c00180711509)) (q (w 0x2e3e24e8b84950b 0x174c2e181a70f59 0x2e345428833065e 0x3d42ae8b8706f2) (w 0x2e3641185bf019a 0x226a5c8c5d3138d 0x246426e849b065e 0x16fc43785110a26)))))) (q (q (q (q (w 0x2e1c41180cd171a 0x22a445040cd8fb6 0x22864e980f50596 0xc2c49e888d0e15) (w 0x1bec3a28613097a 0x167421c88d704ce 0x5a4450854d07ce 0x134c5c3882313a6)) (q (w 0x33606687db0b7e 0x57c47b8b831109 0x1f6c0e585090b06 0x57c066880082bf) (w 0x1f6c1bc82cb0a9a 0x22c20afc82306fa 0x140c44248a1940a 0x2dc40d44a058b06))) (q (q (w 0x57c30986ee96e3 0x57e06688230fb6 0x144c26e849b1171 0x21be2f7851110de) (w 0x1f6c4c382070279 0x14142c0859c9173 0x1e40d8458190de 0x142c26e87bd0ede)) (q (w 0x33445c85810f8e 0x57c49387db170e 0x153c3f745819046 0x1f6c26f85050b06) (w 0x1a3c4c3813c8f7b 0xd0c5c1c7db0b42 0x127445a86ef065e 0x22a4285889b08c6)))) (q (q (q (w 0x16042ad87bd13a6 0x2e1c3ed815f10de 0x3362df80cd1046 0x2ad20afc30b16fd) (w 0x6ba2c0c90704b2 0x56c503858106be 0x141c2c18207027a 0x232c18a859f0a06)) (q (w 0x15341f382c9058e 0x1f6c06685bf1046 0x127449385828a07 0x1ef654288ae8b03) (w 0x4f42c188ff0a0a 0xf9c28185811172 0x1534465859f062a 0x2e1c2ae82c70592))) (q (q (w 0x1f6c06685bf1046 0x2b1411d85828a07 0x4f449380dc9153 0x2e0206ec5131152) (w 0x28406e802d06c6 0x10c41d4809b000a 0x274c26f849b01ea 0x156c477831d0596)) (q (w 0x208c0668503170e 0xb6a04dc5bf0fb6 0x3f40048015802a 0xc94165849b0136) (w 0x140c47780f5063a 0x3342df88230ab6 0x1c4027409b970e 0x13e19287cd1232)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(10,72846340893923491622494343),(13,11812397191),(22,4888635183947949998675866315522182),(23,977373488317800582),(30,2767272848425075695656),(32,586846450401634976841080094856),(33,8486466158036507517062),(36,1094495120404078731),(39,986402681496109195),(40,15717511525130361974661126),(41,5131994362031249019757923377070136),(42,13651113095330943262770),(45,130302598029450),(50,1085487920612253835),(65,82209907568657337390530567),(66,45195374578215704483748420151943430150),(70,8892267506059682349192),(75,3449203),(76,1040455769877454919),(77,8117540283764054294657),(82,9003105606939358675099),(102,981903479915675777),(109,35063091929836598136889370),(122,132505379938511),(123,3383643),(130,70730241049204429214081162),(132,139104932995265),(151,9150454357004926648477),(154,222104838832168),(172,126455246938254),(175,12766061192959392145434),(176,1396207701423775800),(179,537330963343554408828233695367),(182,8634058125027579117706),(184,2140020494574620327942),(188,1058452027854921882),(191,129758144102539),(199,2292179712603247737977171568050193),(207,1414163272303001626),(229,130307833077937),(235,1121528812594897041),(236,9298244509318174482601),(237,1121528812259319953),(242,2176945508470663233542),(249,65977879126102),(252,921139219441970303187357958226),(256,132504104640691),(263,1139543212648267957),(276,4464490409992684773420),(281,11437526317883843747862),(286,106115288629401),(287,136902151184556),(288,319423593227634519713442840650),(289,136352328261784),(291,136351858401432),(295,1414163272303001642),(296,1414163272302936090),(297,1414162721943142426),(298,11585118278274758623261),(312,1414199006430928938),(316,129757942775920),(320,37478951172067865624117276),(333,1139543208688459933),(337,4612181450124486393898),(347,1139544861982597307),(353,297140974715045566830726447156),(363,76472638732917312979525774),(365,1085481323139809415),(366,38689574240771459292577806),(368,118211460325515),(382,134706416214162),(384,1117024664621293736),(385,344405803064016111182632503848714100113611),(386,981899631356141706),(387,109411541598346),(388,70126184012814280738275495),(390,27506161805062804009533446),(394,139104597278893),(404,2213875032012842385434),(405,995415378242396298),(411,13355938164155175641165),(412,13429788193594314154028),(415,124523344331401877609070604),(421,1085489020795486384),(422,85766269542459),(424,9150688575525389566132),(425,12322920481182758551622),(426,61484137663793039905343291003197284450),(427,12322920481182758551566),(428,12322920481182758518798),(429,12322920480632667160590),(430,1139544860908855483),(434,1085481323207401670),(443,3099417838839076028432),(445,116562259992721),(447,1396207697866981398),(450,132505379938449),(463,1094495120404332698),(464,990912328974688403),(472,1053944578527314058),(475,7627107077052457967525339045756980),(481,7859263338288086687922),(483,139104060383445),(487,9335146996416699236506),(489,11806492734451232522288),(491,14020088508102268911676),(492,136352327991353),(494,113810661916807),(495,1540279456911474758),(496,1540279456911474710),(497,1540279456911376406),(498,1540278906820018198),(499,1139544862318485724),(500,4612181450124687704093),(501,9335169527061703000269),(510,3383667),(513,9298217479472999424154),(515,986404330495197326),(518,284758853980834210783664201807),(520,129205167063182),(521,133053592002706),(525,1558296054712647754),(526,1558296054712647706),(527,1558296054712582170),(528,9529810983),(529,1558295504352788506),(531,129206173704365),(535,990912328102002771),(545,121510733349021),(547,76171255918323485374070989),(553,34760011924705551143452694),(554,12765628834750780792858),(555,12322888959833724805134),(558,61479310120983581885907971940762877992),(568,2535581007247460636867287574519822),(571,13577366650333239574576),(573,1085495618804785294),(574,15637995687),(575,3449191),(577,127006949113998),(582,36573880323514957748928556),(583,66527835988016),(584,36271648864101102147436584),(591,9187577545777181294761),(592,616567892894588971334980010152),(593,623996742093032377854448730280),(594,117657945710681),(596,940873120095325174071164690492),(597,940873120095325174071164370987),(598,63145347830456800377835441619514777626),(604,130305953980587),(608,8670987647470515396778),(615,9298244509318241452204),(619,76170997623352613229904026),(624,284758551601733291994249576486),(625,1080994218401956011),(627,9298240006267967209642),(647,1085497266528452713),(662,74055672631994579234283722),(664,990912328639144083),(671,284382826461062936443537401604596110902610428118237213),(673,37480832969660159670714408),(680,1139545409590984885),(681,10402971706),(695,4464634545523806371902),(704,9187577559522083471529),(709,4969507303327817624782860611878960),(722,1139544861981777981),(724,7084252354570109820987),(726,7969961829222340280455),(728,37783396492986990186717209),(729,237503102435390),(735,16107700353),(736,213856219643910),(737,8486466158039661658246),(738,76171219020309195453202601),(739,222652312666118),(740,213308745809960),(741,224853617901608),(742,1103514963975757970),(743,1414193508939948058),(744,8633913992795328405639),(745,113813010907271),(746,3547451),(747,121510599155912),(749,3481963),(750,3547409),(753,3514649),(754,3547417),(755,3416349),(756,216057524879400),(757,3910943954999190028298),(758,220455571390504),(759,1139543212648169648),(760,3186983),(761,120960977100942),(762,70730204164734479723012267),(764,3252597),(765,1139544862318362829),(767,2711851),(768,8634062630277010899082),(771,13960339658),(773,3449143),(776,3547447),(777,2040035),(778,2744635),(782,14020088512500852293692),(783,9298086840439994327101),(784,136355079839911),(788,3547457),(789,218258695880776),(790,28110587807869520008265734),(791,3285353),(792,7302553858654636839461814853500998),(793,224306009833544),(795,11806479192865622130736),(796,1139514622124327080),(797,5111746641952664434965645015638030),(798,2744631),(799,3481935),(800,3514703),(801,32342381650910976496230442),(803,3383639),(805,3449175),(807,3514711),(810,120410953179307),(811,2842945),(812,3416411),(815,3514715),(816,1824024375511933004),(817,109412615340170),(818,100949254004974105169363023),(819,120410952851598),(821,2454451368833296762613055762251793),(822,8855301946026721869968),(825,623996742093032377856596467912),(827,136349642924089),(828,9150670557827942711496),(830,134702725243050),(833,307042983687456023622700843014),(836,1139542662825058485),(838,13651153631026661179442),(839,139104060407989),(840,3481969),(841,11409891470),(844,15906218126),(845,113643749955257344492765209),(846,15680227917992938782762),(851,96718788228421268221132829),(853,205060126621702),(855,190773858254910),(858,139103053766856),(859,13893189830),(860,38689574245281106435366974),(861,132505983885488),(863,37783396492997435882717244),(864,76473708761179823164465352),(867,4722861914566945112112),(868,1139531116342493384),(869,93695846670252714444128278),(870,230906032668734),(871,233105055924286),(872,316947410474810426097557692478),(873,4612194984014522073136),(887,1139543212648317098),(897,1134992872366907451),(899,1035941176476033082),(900,136355885326525),(914,8929206021953145167936),(917,113257751429198),(921,131957100494959),(922,131956832059503),(926,8053899350),(927,120410617782426),(928,117657945956491),(929,1918659564040838266886),(932,1053962173397459034),(942,128658297176175),(951,13356040359),(953,15436726383),(954,14832836817),(955,113813011112078),(956,136354877808745),(957,1139544312226996437),(958,3449209),(959,3088705),(960,76171218835662161023672476),(961,129207784038539),(962,12684992654),(963,9335137990317962666160),(964,3088695),(965,38690090862212007122681912),(966,3383611),(967,37783396492986988307562525),(968,3481959),(969,38689869460746876463071270),(970,38690090835187110823575608),(971,15200693644017212915768),(972,76473450479735146555236552),(973,119311240405195),(974,977397681265098894),(975,37783396492997435614281784),(976,4612194984016132833342),(977,3514641),(978,129205166981262),(979,235304079179838),(980,4722861912917274935318),(981,120960977617083),(982,13892976806),(983,131957100691567),(984,38689684925745548692537370),(985,1094477525801844870),(986,1396182409300820006),(987,4722911482202070597657),(988,8486488679886492393677),(989,13614192578988085919782),(990,579426366801016678840804966572),(991,72846340956976084891861126),(992,11812520075),(993,139104596893867),(994,2629947),(995,1139543212648366288),(996,7490080713748104462364),(997,1121528813870096557),(999,1139539913509396685),(1000,9799065734),(1001,11409670183),(1002,11621863147636018077725),(1003,3416379),(1004,1859799),(1005,16913006721),(1006,8634067138824709456076),(1007,11806479192865823457309),(1008,1171534),(1009,309521584070535900716010537016),(1010,14698111110),(1011,3383607),(1012,1135037413930541228),(1013,120409141239986),(1014,2629943),(1015,132503232192684),(1016,38991104701387015081836566),(1017,3088727),(1018,1053944578527420558),(1019,3416445),(1020,16643530809),(1021,16644571193),(1022,13892796566),(1023,12953485489),(1024,13892976810),(1025,213310893555784),(1026,1139516821147631770),(1027,102814740201606),(1028,12550627462),(1029,129205167063206),(1030,10335993995),(1031,12550586507),(1032,1572927),(1033,132504104698040),(1034,3416427),(1035,2213875028713502097430),(1036,3383631),(1037,27506309415048039130251290),(1038,34760011924706101771681818),(1039,16644055165),(1040,16644055153),(1041,16644571265),(1042,106115221553213),(1043,119860592730187),(1044,9335151511563212128460),(1045,8486340029205837258813),(1046,9298212941231439749181),(1047,108203325476542386792874022),(1048,128650578813027),(1049,113812004274315),(1050,9150670557827942449320),(1051,76171219020335034714685611),(1052,16644964481),(1053,132505715417264),(1054,10335928343),(1055,138553096110173),(1056,14429429877),(1057,131955691233424),(1058,103364428718131),(1059,941364485729419407),(1060,118211393175687),(1061,38690090835177763229810713),(1062,1040445877024571527),(1063,1116998822876577960),(1064,118207634555014),(1065,14429642890),(1066,9799065738),(1067,102816753819802),(1068,14056995511447220715576),(1069,2039894),(1070,13356005721448725102666),(1071,3288653839),(1072,98967926169768),(1073,139104060145781),(1074,7505377953179922450678758815350807),(1075,7637515059695456837688),(1076,1058466322848465038),(1077,3416435),(1078,842274847224807566),(1079,626472924402985975673557475504),(1080,129207784136843),(1081,1139539913509298381),(1082,228707009413182),(1083,284759458333063557503882149938),(1084,73148092724462484783751307),(1085,2031673),(1086,37783101309053563100954672),(1087,34758904980434144811335702),(1088,113809789468811),(1089,38690090808156165465489433),(1090,1139540462124204220),(1091,114363102060679),(1092,4722861911817964634138),(1093,2039922),(1094,129758144512187),(1095,4722861911267604774938),(1096,1666466560019808306),(1097,8892393606303452627088),(1098,12322888955985366491143),(1099,114363102478471),(1100,981886983818403975),(1101,8486466158589753508040),(1102,8670951617573581971594),(1103,76473745663681218024734920),(1104,1089974476467544234),(1105,117112015798416),(1106,8707921672962785788108),(1107,264944558653512676857186967592),(1108,75264192533143952133660801),(1109,1139540462862344379),(1110,1508769654561849426),(1111,128108541116586),(1112,1089974476467503274),(1113,284758551638698843234070356047),(1114,69521130771167260804972683),(1115,13651113095329869389874),(1116,72845455342111115669995649),(1117,129207784521837),(1118,1139531116543705242),(1119,1085496717980852429),(1120,76171182131347190535807180),(1121,96768433021074),(1122,76473450479738995181469900),(1123,11811512359),(1124,120960977551547),(1125,9335174027361318961352),(1126,563010430923399216),(1127,34760233285631686878838810),(1128,1052321879881005027065485606982),(1129,1062978719844114637),(1130,132506990739537),(1131,139103053611165),(1132,1010270902270517682980094640178),(1133,132506990485703),(1134,132506990485680),(1135,76473450488742895968469198),(1136,72846488436349784127045776),(1137,1085497268139172013),(1138,1085496717980950733),(1139,198465338834984),(1140,1139516821147566234),(1141,1089973925570625682),(1142,15200693613227263066160),(1143,8929215044004330766538),(1144,103367400792108542938767439),(1145,599233709255209296722970951818),(1146,599233709292125307270466224332),(1147,139104060121269),(1148,136903762043084),(1149,136903761952921),(1150,11806492736650255753272),(1151,1139547609687875765),(1152,38689906390267671071047742),(1153,1139540462862180509),(1154,130306826453197),(1156,1139544862318100653),(1157,76473745663681217957617864),(1158,106115422945453),(1159,8486479672687237652682),(1160,1139544861982793937),(1161,8929215044004330725581),(1162,9529679895),(1163,846779544618852499),(1165,121510666248348),(1166,1842034374364004401),(1167,1139516821147631786),(1168,93696068076206600116174870),(1169,1094495119531794579),(1170,1139543212648243404),(1171,1121528812326559913),(1172,9335137998015349399721),(1173,1094477525197996179),(1174,127007486197895),(1175,120960977641619),(1176,109411845440759197577207819),(1177,626472622208523650349258932396),(1178,12618090910408166268950),(1179,12618090910408166268998),(1180,9335151511563211866284),(1181,27808651550416138681237526),(1182,27808651491857247890653213),(1183,9335151512112900833489),(1184,153825908923971415574941035843119067832334),(1185,70730278001255868154872008),(1186,9335142492817742848157),(1187,76473745654662473696542925),(1188,9335151511563211866289),(1189,37783101309046415067316241),(1190,116009685147786),(1191,129205167079578),(1192,7084401006901038776476),(1193,11811512335),(1194,129205167079563),(1195,120410617757883),(1196,102816485294234),(1197,132504104550566),(1198,128108608225450),(1199,16174629009),(1200,129205234262170),(1201,127006949064846),(1202,126455246864518),(1203,1058472365799858310),(1204,139102986346675),(1205,109412816633991),(1206,120960977551507),(1207,1053944579198648486),(1208,132502292406414),(1209,13960339654),(1210,74962403881183750097879218),(1211,1094478076094881962),(1212,8670987648019868377226),(1213,132505715417233),(1214,1094478076094660755),(1215,109411608748178),(1216,128108541042822),(1217,127005405561001),(1218,103366643761299),(1219,1139543210836074669),(1220,9150670554528803823816),(1221,1040448076048335047),(1222,136905037275306),(1223,1139531116342476954),(1224,287236849790274271574143680582),(1225,1117025214578606253),(1226,13356577678601401155658),(1227,941365585442832528),(1228,10201079865),(1229,9298023808193931870364),(1230,98416425255046),(1231,1396179110363332646),(1232,7933032306230789521542),(1233,133053457580171),(1234,1085464827445575824),(1235,968387731754713227),(1236,1035939524256030854),(1237,127557308907632),(1238,8929093429219252453522),(1239,986402131404865678),(1240,1058470171944542378),(1241,931005871429500874919909400632),(1242,9335151499467107565724),(1243,9187442433390716469448),(1244,8855432564711244300430),(1245,12322906976431257542726),(1246,1085473625619234989),(1247,316947410733069348378386087962),(1248,120410684416142),(1249,139102919409821),(1250,1253392),(1251,8892366589103936454790),(1252,127007553347719),(1253,579425459774628592790428836040),(1254,8634058074443668545626),(1255,1049465171377447046),(1256,1035947225669755014),(1257,1121528814205788361),(1258,129207784546474),(1259,111225898279992691517685777),(1260,85770296107069),(1261,132506923581613),(1262,120409074057386),(1263,11812552843),(1264,12550799499),(1265,102815814008966),(1266,846779544618811526),(1267,103366643761291),(1268,103366643810474),(1269,103366643810477),(1270,133055739748507),(1271,9335169527061367193780),(1272,102816418193576),(1273,1035931829755265192),(1274,846779545692487814),(1275,103366643761295),(1276,1253440),(1277,1040434329468190862),(1278,102814606057614),(1279,1196175),(1280,102814740267142),(1281,986399381686542483),(1282,5132066197616804036663893900624056),(1283,128655344214185),(1284,9335142475223274987690),(1285,127007485984903),(1286,1139547061341700269),(1287,139103993348269),(1288,102815948292238),(1289,14429921343),(1290,1139543212648366256),(1291,126456253776042),(1292,70730646787496012372312231),(1293,1523775),(1294,120409141239978),(1295,8929070911222122234002),(1296,101716638113934),(1297,8929066403773197533330),(1298,10335993991),(1299,14429667463),(1300,76473561182700542774050987),(1301,7121285482899320234127),(1302,129207784521915),(1303,11409866887),(1304,74962403921718345767469234),(1305,1053969871657287846),(1306,119859653066815),(1307,138551351017535),(1308,584370569769661852843879432209),(1309,1139543762806513837),(1310,76171219011303095710089382),(1311,130304208887976),(1312,1085497268139139241),(1313,13577348635934797389872),(1314,1139516821147680944),(1315,1053962173465280650),(1316,1139547610761617589),(1317,1139544862318485692),(1318,1139547610761887925),(1319,131957099831405),(1320,1139543209829400749),(1321,1058466322915647630),(1322,12618036865013211848726),(1323,16913465473),(1324,15235178663),(1325,136349643120727),(1326,136353804386393),(1327,139101174431917),(1328,15637749902),(1329,8634058125027780444298),(1330,9298280541963685331113),(1331,127005674012839),(1332,1053967119455453351),(1333,106115557187723),(1334,846779544618852486),(1335,1135022565288525917),(1336,1909594969066029115),(1337,626472622282310626644432740504),(1338,128657693171867),(1339,108203104102101054196080678),(1340,1058466322848104590),(1341,9150454358653925695640),(1342,1067481767030948006),(1343,130305752514731),(1344,579425459663930110096941596806),(1345,8892384588107201978407),(1346,70730646913613845308473515),(1347,11812429963),(1348,9298276032309361516649),(1349,132505044328583),(1350,113259362263121),(1351,16108011631),(1352,594282251329500161835642519694),(1353,12618554848791562485782),(1354,12618662937388286410774),(1355,856725237389638869256136818714),(1356,109411845440759198718222378),(1357,129205234262192),(1358,106115557187752),(1359,72846488553454369823391887),(1360,1139543211641364653),(1361,9335169527061702738093),(1362,106115490054313),(1363,136902151209129),(1364,13872496542763753201720),(1365,2596457950851484363688857282224150),(1366,626472622208523650349258932401),(1367,9298240006267967250602),(1368,120410617364555),(1369,127006546411689),(1371,1058472918978617513),(1372,1396179110363332630),(1373,1139513522210095258),(1374,103366643785875),(1375,96768433135751),(1376,94911671576630870917136428),(1377,139101174472872),(1378,134703060787329),(1379,15828396406213748391958),(1380,4612194984015730008106),(1381,38689869460746876731506730),(1382,96768365805703),(1383,1067455927836582058),(1384,297140974715081595626671513649),(1385,1324114368224616471),(1386,127004801384586),(1387,15680227917992938979370),(1388,932338592495321231),(1389,1058466322915647623),(1390,986402681496125579),(1391,623997044324487282614945054891),(1392,4722884457303959363610),(1393,132503232192680),(1394,13892763675),(1395,13891756055),(1396,13892198475),(1397,4888642615820090243468964442751118),(1398,227057741971518),(1399,4722861914566945112120),(1400,8634112174271025725582),(1401,227057741971515),(1402,10134544433),(1403,1085495067035623600),(1404,1396207701826478130),(1405,9335137998015349260457),(1406,623996742129853767721469591612),(1407,842272096700711051),(1408,9335174030658108874928),(1409,921139219441970303187357696050),(1410,162181455118376),(1411,1139543209359646889),(1412,7302553858654636839461814853238822),(1413,9335174032310597722319),(1414,111829881547431942942285874),(1415,1139543212715114672),(1416,100949475365900790123339790),(1417,76169411027718040785748122),(1418,113811265994887),(1419,1121528812326486185),(1420,76171514199740671709241513),(1421,113810863341703),(1422,113810863366279),(1423,15705161839),(1424,16913399937),(1425,139100906021032),(1426,1116971876787626000),(1427,38690090848697359949873208),(1428,1094478076094881946),(1429,13651108582384393183291),(1430,9298244509318241558704),(1431,128105185681579),(1432,8486484144393913065499),(1433,9335151511563211907253),(1434,1932092624492609558),(1435,9298244509318174343337),(1436,8634125667475641434281),(1437,1053968769125048378),(1438,1053968767111782428),(1439,1414234198319259698),(1440,1117024664419237999),(1441,1058466873409659027),(1442,864776900698112150),(1443,136349978918928),(1444,986402128183541899),(1445,102816283836555),(1446,1049465170840576134),(1447,1035930728163008646),(1448,1121499673859096746),(1449,9298240006267967332494),(1450,1139543212648112304),(1451,136355549028477),(1452,316945899465114365649123524634),(1453,1053955575388168256),(1454,1035941176878686272),(1455,1085496717645291693),(1456,96723215838848410381172784),(1457,1094478076094775450),(1458,138554573144173),(1459,118210050629767),(1460,96720965417136211108544568),(1461,1121528814205796521),(1462,1117021364273741935),(1463,1135035762783256687),(1464,126455649747112),(1465,8707709982337003790476),(1466,209465555927102),(1467,129205167005838),(1468,129205166981275),(1469,70730204160208885702017159),(1470,930969599781064652067789275161),(1471,12765664862997775466522),(1472,8929210537655790100622),(1473,72846488485890478801485953),(1474,75264635345073714113085569),(1475,14429978753),(1476,626472924402976965725456310443),(1477,9335174030111037685965),(1479,616567892931509490425475326081),(1480,8892366589103936454832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457737,get4 s2457737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c35a837d0c0d 0x3762df87db019a 0x10a41b188570761 0x8ec016804f01ba) (w 0x16042c1813d0612 0x164c269801500ba 0x274c1be849b09be 0x26c35a84450892)) (q (w 0x208c066855d0b7e 0x1e43ce40158fb6 0xb600a82f9058e 0x13e41189271171) (w 0x24bc3d58a851185 0x2e1c4b985070646 0x15744c783c709be 0xb2c3ed86b5077a))) (q (q (w 0x208c00a802d063a 0x2401283b080bb 0xd8c1de892f0f56 0x5435a82cb00ba) (w 0xc9418e87db005a 0xea202ec5bf0646 0x1b244b683bd1216 0xb400a8b870d6a)) (q (w 0x208c2df805d0fb6 0xb44db882280bb 0x44355409b970e 0xf1c2838b90819b) (w 0x208c04d855d01ea 0x16fc3ed8b87002a 0xc7c49285be8137 0x37604d80150fb6)))) (q (q (q (w 0x274440d802315c9 0xe441fa8973059a 0xcbc164889f0eae 0xc2c3ed823b916a) (w 0x17438d8b870e32 0xb400a809b0bae 0x26a217cc5bf01ba 0xde41af832f0006)) (q (w 0x26c02e85bf05f2 0x33217cc82301ba 0x24d449b81f9016e 0x2de1c8864b012e) (w 0x19ec25784c7078d 0x156c3ab845b016e 0x102419786eb0066 0x169c3cd8379075e))) (q (q (w 0xc2c1fa87db0b0a 0x1cec2df88230b7a 0x1d4402e8745170e 0x3743a980150136) (w 0x175c06e823b05f2 0x208c2df873b0e8a 0xb400a8b870fb6 0x5604d830b00ba)) (q (w 0x54016c55d1045 0x19402d808c802b 0x1ac0e981aa80b7 0xc0c02d802f002e) (w 0x23ec47c890f150a 0x134c14c88ff09ba 0x4f4562859f0aba 0x76c3ed8b8309be))))) (q (q (q (q (w 0x5e41180150b7e 0x19c020801906d1 0xf2c45a839d0012 0x157c165889b10de) (w 0x5c2c1849b0a0a 0x13c14c820d0aba 0x137409e8ac50b3e 0x16fc0ed8b8309be)) (q (w 0x5e3ed80151046 0x6600a83810b7d 0x1ad424d81d30a25 0x208c00c80150fb6) (w 0x74c437402f8b7e 0x543ed8019005e 0x6400b88230b7e 0x1cbc00ac8230abe))) (q (q (w 0x131c468864c802f 0x169c168840d11e2 0xdcc36d401988b6 0x115421183b30c56) (w 0x4f40fb8b03049a 0x1a140e981c70bf2 0x26ec54c816b09a2 0x190432f881510d6)) (q (w 0x169c239866f0cd2 0x208c2b487db0b0a 0x5c18985bf09ea 0x7a4467402f88b6) (w 0x5ac3414041872a 0x169422a404f82de 0x175432f805b84a2 0x13c54c86810cfe)))) (q (q (q (w 0xc4c2c285a70082 0x25c1dc851e80bb 0x2a641c7867b0c86 0x3a42e0804f1006) (w 0xb3c169805d01d6 0x1f6c2c285a7005e 0x116c00b85bf09ea 0x7e41dc8240805f)) (q (w 0x12bc33d8097082e 0x5bc02d404f8b4e 0x3a4020405b81d6 0x108c027841a8083) (w 0x43568633071e 0x4c167805b0082 0x11fc32f847508e6 0x1a0433d867f0baa))) (q (q (w 0x15fc24e802f095e 0x1374288850b090e 0x6439d88f90666 0x1f6c2c285a708b6) (w 0x208c2b485bf07ea 0x1d1444580170626 0x251c4a140019046 0x25ec09840138d6a)) (q (w 0x112420580198b7e 0xb1c162801511ea 0x4c41184050fb6 0x1f6c3a980010ab6) (w 0x1d442df8823002a 0x42bd87c68003 0x62df88230fb6 0x1f1c5b5857f1709)))))) (q (q (q (q (q (w 0x16fc41187db09a6 0x142c2bf8b8e805f 0x222a020c5bf1046 0x208c1fa8745081a) (w 0x6202dc73b002e 0x208c2ad87db128a 0x16fc26e88f911f6 0x23d200cc8230fb6)) (q (w 0x4a02ec5470b26 0x137447c805b0032 0xbc3a98041098e 0x1f6c3a880010e16) (w 0x15742df8823002a 0x15743a840019046 0x5c1fa84c7081a 0x1d143a984010e76))) (q (q (w 0x1dd41c189250fba 0xef42ad8757002a 0x208c2df8001070a 0x41c283c70fb6) (w 0x4f2009c5bf0fb6 0x1f6c0e381cd149a 0x17ea00cc5bf1046 0xd2400c850d0afe)) (q (w 0x1dd417f8013070e 0x1f6c41185bf0002 0x79c3f84001802a 0xbe3a0880c8027) (w 0xe44332845b1159 0xe445c3873a8083 0x16c445882280b7 0x6640eb88e080b7)))) (q (q (q (w 0x16842a6829d130e 0x543ed859b0d1e 0x10c43d580f311be 0x1963ed8015085a) (w 0x1f6c56288f70b05 0x7342df40678002 0x19c46e808d95c6 0x19435a849b0137)) (q (w 0x16c41187db0e8a 0x288a05bc5bf0716 0x482066c007009a 0xcb4026804702b2) (w 0x1f6c22280150852 0x141c18481b081bb 0x281c0c18a1713fe 0x10dc07e81030202))) (q (q (w 0x164c2ae858301ba 0x126c05b84df09a6 0x208c3a280650d6a 0x43ed838b00b6) (w 0x27fc1d8405b8b7e 0x285c50385070612 0x164c0c1855d0b06 0x208c000849b09be)) (q (w 0x1ad424d809b0fb6 0x1f6c41185bf00ca 0x26e081810101fa 0x134c05bc6130979) (w 0x208c2df84370136 0x19c046409b8fb6 0x1ad424d84d316aa 0x1f6c41185bf00ca))))) (q (q (q (q (w 0x2342ae80dc811b 0x208c2df80650136 0xb1c2af83a880cb 0xcb400388230ab6) (w 0x543ed84d309ba 0x4f40668a06811b 0x153445e8583040e 0x10ac196808d0596)) (q (w 0x134c26e84df002a 0x1f6c41180010ab6 0x167c4a88582811b 0xb2c35a854d1192) (w 0x1f6c4e188230002 0x4f44548b448137 0x16640508a03140e 0x157c47a83a913da))) (q (q (w 0x156c26980150b06 0xb1c4e188230002 0x1f6c26f84dd0136 0x42af805c8003) (w 0x54046809b058e 0x134c26e84df1046 0x79c43b40018fb6 0x116c39d870b05a2)) (q (w 0x1d441cc875711fe 0xb2c35a890b027a 0x121c24d849d092a 0x137426987530002) (w 0x16c2df85a709be 0x603287db1046 0x126c46586b51715 0x168202ec7db1046)))) (q (q (q (w 0x1963ed844511c6 0x232c046c1c711b9 0x1963ed882300ca 0x4f435a81cd11b9) (w 0x208c3ed806700ca 0x19400c850c80cb 0x62df800100ba 0x199431782ef0c61)) (q (w 0x1cec354840d05a2 0x108c20d855f009e 0x19fc23f86410cbe 0x169c22d84af0cf6) (w 0x15a42df84f50b0a 0x208c2ad87570626 0x2dac5c140198fb6 0x12f446283410686))) (q (q (w 0x5641180150fb6 0xb440cc850f1321 0x1a3c39d8539027a 0x169c2af85a10b36) (w 0x1d4c22d805b0fb6 0x1d4428a8463002a 0x4411888b005a 0x14e4020404f8b7e)) (q (w 0x1062af859b0e76 0x1d143ed804f06da 0x118c00a87530ea2 0x208c4458515005a) (w 0x1f6a027c5bf0002 0x1d4c3a887450082 0x14540168463002a 0x16fc00088231116))))))) (q (q (q (q (q (q (w 0x208c027849d11aa 0x25c43240418b7e 0x196c168893b0f22 0x157c20d873b0cba) (w 0xc4c22d80410872 0x16c2d380150ea6 0xb423187510e8a 0x4411888b0a2a)) (q (w 0x643a940158b7e 0x1d4400a84c709a6 0x1f6c0008745005a 0x1702000c05b0b7e) (w 0x288409e4015806e 0xb626f89028033 0x5a01bc93f0b05 0x2bb447640018002))) (q (q (w 0x1060e38510802f 0x1ff2027c6b50b3d 0xda44e780231132 0x1bbc09e8a49034a) (w 0xd0c46b8987065e 0x226c2cd859d116a 0x126c24e85770a0a 0x16e2af886f0c26)) (q (w 0xd9c197800312c9 0x142c26e85f500f2 0x157c437805b0f8e 0x164c2c0405b8aba) (w 0x160202ec13d0be6 0xb6c09e82cb0a9a 0xd9c192805d0012 0x157403c855f0f72)))) (q (q (q (w 0x1ad4497405d80b6 0x1e44b240658596 0x126c2c188570306 0x1ee400480fd00ca) (w 0x134c2ae855f00b6 0x2b72032c05d0a9e 0x101c1e5406780de 0x13c1b4820d0046)) (q (w 0x225c03a82cb0d6a 0x1742a780651516 0x16c033855f0f72 0x274c465404f8aba) (w 0x17426f804e80bb 0x15742af805b0f72 0x1c2c35386fa809f 0x1ef202dc0010e3a))) (q (q (w 0x29042c1405d8a12 0x22641ee4065893a 0x17454f81af1302 0xdf435a850908c6) (w 0x156c2c1855f0b32 0x4f410382990516 0x1762cc859700ca 0x2002032c4ef0ea5)) (q (w 0x17602e81930332 0x10c44080d90e81 0x141c44240438006 0x19e02e837d1002) (w 0x5b204dc4d31109 0x6bc021815b0ede 0x2c2c35a8b89140a 0xdf404d80790abe))))) (q (q (q (q (w 0x167a021c05d00ce 0x141c00c405d9616 0x81c2bc859b09be 0x17403c8b0b006e) (w 0x662ae804f0086 0xde25e83411149 0x1682021c1c713d5 0x137c3778b5f0326)) (q (w 0x6600c872e809f 0x1a2a02ec17d16d1 0x1ce2033c50115da 0x131c29c85890b3a) (w 0x17fc0b940cd84ce 0x193c1f240d98636 0x3a65ba858c81bb 0x172075c3810a21))) (q (q (w 0x1b3a02ec2a90002 0x126428941738d3a 0x3ae0e980ea8357 0x5d414281c513d1) (w 0x7e00f82e683af 0x3a20edc5db0d9d 0x2a6a074c4c90b6e 0x262a0f4c19d0336)) (q (w 0xdec1b38369063a 0x7d605381f483f3 0x81e450819713dd 0x4f211dc14b1635) (w 0x8144998241954e 0x24e2126c1751272 0x121214cc13b0a9e 0xa760d7851306c2)))) (q (q (q (w 0x7a167cad90361 0x6ac0d7848505ee 0x133a00fc4990292 0x230a0d5c50d159e) (w 0x18840d742d381f6 0x1e5a16dc079148e 0x85458442e795da 0xbe632087a685ef)) (q (w 0x5ce278831302e5 0x6aa021c28f0085 0x8dc40941ab906e 0xc0e3928a96846f) (w 0xc261c883130845 0x18ca18dcb750b21 0x267218fc37106de 0xd8e3d2894f0042))) (q (q (w 0x5ec4d1856102b1 0x1424530830086df 0x25921b8c55d090a 0x1b1a1b9c07912c6) (w 0xde6154826d0002 0xc6a1bdcb350f4d 0x9fc2e4431b84de 0x1a24499427d84fa)) (q (w 0xe1627487a68707 0xe563b4843f0dfd 0x1c120edc1db0969 0xc6a1ccc713045e) (w 0x2374221439d8872 0x12cc21884c7149e 0x98c13081690a6a 0x123c15781b304ce)))))) (q (q (q (q (q (w 0x1fec38e80f90eb2 0x1b3c2ed85b30c52 0x15843a884ef1022 0x49c2ad881f0ea6) (w 0x217c3da40f98616 0x99413381df055a 0xb44026835b04c6 0x13bc185872f0662)) (q (w 0x11c4b243af8ea6 0xece2b08003009a 0xfdc1fc81c106ed 0x1de45938a4309f2) (w 0xd043398755149e 0xecc19782c50666 0x1d642c283af069e 0x1fec38e85630e76))) (q (q (w 0x184431487a70c82 0x2044576868b0b66 0x1d44277855b103e 0x3c4199c7530ac2) (w 0x200207cc12701f2 0x290c25981b302d2 0x107c32e86910bb6 0x1d5452780f9107e)) (q (w 0xd1445586790eb6 0xcbc19882c50682 0xc2c06f804b14ea 0x1d44277855b0eb2) (w 0x3e63a987450ac2 0x4841bbc0231501 0x158c2b0807912e6 0x3e419783310682)))) (q (q (q (w 0x13453582628663 0x26ca07cc0f90662 0x1b042cd87550a72 0xcbc1628343068a) (w 0xccc1d7875b0766 0x1c742b1873b0eb2 0x1e9c320855b0ff6 0x1ac42d986110c52)) (q (w 0x3e4000881115da 0x1d4c2b0875109de 0x1ea40ef8a308663 0x2c9c2b883d10a72) (w 0xd1433c87550ef2 0xcbc1c582c50682 0xcc406f804b0846 0x1e9c576865f0d62))) (q (q (w 0x3e400088110ff6 0x156c3ac830b0e8a 0x1d4427785630e76 0x40c025c7530ac2) (w 0x984384843081f3 0xcc62ad852b0a52 0xcce0ce85990fd1 0xebe1968b1d0011)) (q (w 0x4f41d780470d25 0x14d439f81ef03e2 0x7c612b804b01f2 0x95c0f8813713e5) (w 0x3e413141f18ac2 0xfe411443af82ea 0x14e42b7857107ee 0x12cc5b284cb0b3a))))) (q (q (q (q (w 0x2bb436786b10bb6 0x20d43aa88390ef2 0x5a40c98191032e 0x156c3ac8185026e) (w 0x1d4427785630e76 0x8a63a982a70ac2 0x290c2b8886316c9 0x156c3ac87550ef2)) (q (w 0x66c4c985610ea2 0x1a2c2ad887b0366 0x1d442778aed0d62 0x2dc415387530ac2) (w 0x1c2c1858229026e 0x75441a43b38ac2 0x452b883909be 0x7562b0855b026e))) (q (q (w 0x1c2c11489f30765 0x7542b0830b026e 0xa3c07c8b128767 0xebc14281f1051a) (w 0x2c7a07cc13b0766 0x29c53786bf0ffa 0x1d642098811013e 0x1d5c1328b710aba)) (q (w 0x9e204fc75b04ce 0x7c63a984e912ba 0x20440f8810315f9 0x27c5b882798aba) (w 0x4dc142828d051e 0x6740cc826701f2 0x1ed44fc43af8326 0x184437581a9027e)))) (q (q (q (w 0x79c15385b31096 0x414a8a568767 0x7c43ac873b0766 0x1c2c5b8855d0aca) (w 0x6640ce8193075e 0xebe07c8757026e 0x7c42ce8a570765 0x15743ac875706a2)) (q (w 0x22c438585650e76 0x295c51d88388797 0xd7c4d543f78002 0x2c7c274869912ba) (w 0x1d643a983cb0766 0x15741fb85650e76 0x4ec1d788b10e16 0xafa1afc0f90eae))) (q (q (w 0x9cc38e86fb025e 0x157409b813b04de 0x21d42548520825f 0x1e343eb80970d7a) (w 0x79c097824f0c2e 0x14ec5b9870b054e 0x6541a887c30eb6 0xfdc1af8169032e)) (q (w 0x1d5c09d855d0eb2 0xd7e1d7875301f2 0x76c12785870a41 0x2dcc38582a703ce) (w 0x25c34085d50eb6 0x116c27784b50cf6 0x29d442285208797 0xf2c3e185a10a72)))))))) (q (q (q (q (q (q (q (w 0x65425a867b012e 0xebc1858169032e 0xd7c3a8845b09de 0x6563a980f90eae) (w 0x6541e5c13716e1 0x71c5b2419586be 0x21d440a8753095e 0xf44346435f854e)) (q (w 0x79c200c79f0f52 0x1d442b2873b10f6 0x21d4435835f08b6 0x22c438582a70616) (w 0x66c1a8859d0eb6 0x6441fb87590eae 0x1d4c07c83af032a 0x71c3aa44058276))) (q (q (w 0x2242203c75309d2 0xd7c43a894910d6 0xc2c0e381c50002 0x1d4c2ae875108b6) (w 0x2d4438581e7054e 0x10141d781910276 0x3e43ab8195080e 0x21ec200875a81f3)) (q (w 0x1d641a8873b0b3a 0x1c2c2ae856503ce 0x145422d88b10ea2 0x65643a886b0276) (w 0x156c1afc48f0eb1 0x71438e84070366 0x64409d88b0875f 0x3a2200c3af0332)))) (q (q (q (w 0x16743ad853b04de 0xa9c3ab875906a2 0x1d6c5b2839c880b 0x14e41c5859d085a) (w 0x2cac29085250e8a 0x10142af873b03ce 0xa9c43a819510d6 0xebc3ab84010e16)) (q (w 0x7143aa80010e3a 0x66c0c88407038e 0x3e43a9813b0332 0x21ac000887481f3) (w 0x14e42bc8521057e 0x14342be82be8323 0x2b2415187550e3a 0x16743ad8b7102d2))) (q (q (w 0x1d4422d84ef03ce 0x65c5b8419b8aba 0x116c0c8819b032f 0x15743a881e709de) (w 0x6a20c8c2a7026e 0x14e429d875b0f86 0x29f20cdc86b0a42 0x1ed409f824901f2)) (q (w 0x16cc308875903ce 0xe76153851507ee 0x6543ad81690545 0x66c1ce83510b3a) (w 0x4ec0f387b5027e 0x16cc30888750eb2 0x1d4c07c819107ee 0x65638e82a70a2a))))) (q (q (q (q (w 0x6540cdc84f057d 0x3e40c881370276 0x4ec0cd41958ea6 0x12ac1274351826e) (w 0x1ed21cec7d70fee 0x1acc30485711506 0xd4438e87fb073a 0x1d6c0f3853b025e)) (q (w 0x13a43a887551546 0x1d641fb819509de 0x145407c87530322 0xecc39d412f8492) (w 0xfdc5b8856503e2 0x145407c81370eb2 0x6460978193033a 0x6440cac55d16e1))) (q (q (w 0x3e409b812f0326 0x64607c83ca825f 0xa141468279013d 0x22c45048267033a) (w 0x3e409b813b0322 0x5d4097870b0a2a 0x20ba04fc12f0e16 0x4d40a0823307aa)) (q (w 0x1f5c308866104e2 0x1e8419a8791164e 0x29c443d88750b66 0x5d438582a70452) (w 0x1d640ea818502d2 0x1d4427785630e76 0x15842ad87790ea6 0x4dc5b8809f0eae)))) (q (q (q (w 0x27c3ab856101f2 0xa9c43d82e6825f 0x1f0c0ba85390e16 0x1de4097875b16e2) (w 0x1d640ea80f9026e 0x15843a884ef0ab6 0x4be3a9809f0eae 0x4bc3aa81971069)) (q (w 0x27c3ab855b0ac2 0x20d204fc0f9026e 0x223a07cc13709be 0xb7c242412f83ce) (w 0xadc25b891e8323 0x1584293853308c2 0x6764928018832f 0x75655c87ed11f9))) (q (q (w 0x15020f8c2ff0711 0x9bc18d858d0772 0x3d2114caed0d7a 0x245a119c37d0f32) (w 0x260c231409d813a 0xa36023830484f3 0xd2a0c0c18113cd 0x20c43a842b78eea)) (q (w 0x15602a86fe85bf 0x1d52173c9d90e39 0x14ec45b42ff951a 0xcd61ba8358860b) (w 0x56c1a5c8570279 0x17a430181c286a3 0x4b40e889b88387 0x3f40048025035e)))))) (q (q (q (q (q (w 0x1adc21b842d0202 0x25fc3fe437580f2 0x270450d81030256 0xa9438e86b706ea) (w 0x2ec1f1437580f2 0x5ec4d08740873b 0x162c10843af8046 0x2bc41f875b16ca)) (q (w 0x26e442187550b42 0xaf40e588610ea6 0x96c0d981d10392 0x6c40d787a504b2) (w 0xa9c07d8553004a 0xdb435b80790b56 0x4ac093812d0c0e 0x29b415d8482815f))) (q (q (w 0x8fc15f42bd8046 0xece0d68a9d02ea 0x31c15ec2bd1501 0x8c1d7800906c6) (w 0x286c09580af0ffa 0xa9438e86b706ea 0x29840d540af80f2 0x11445368843153a)) (q (w 0x25cc0b683410f56 0x1eaa1bac07906c6 0x2d8c5c0824d08a2 0x7440e4884304c2) (w 0xd8c0d8816d0682 0xf7401188870036 0x1e453680030192 0xebe08d8127025a)))) (q (q (q (w 0xf2e419801b0011 0xebe1e582bb075d 0x46c1b182bd148d 0x52417542bd80f2) (w 0x11441638a9d06ea 0x6bc15e831d0a62 0x28404e82bb050e 0xebc0028007018e)) (q (w 0x49c09680790236 0x1d5a15ec2a50e3a 0x1d1402580bb08a6 0xd14455883f0dd6) (w 0x1cec3d28a75065e 0x1c7416682e3004a 0x2aba025c30b054a 0x97c52c87ff12d2))) (q (q (w 0xe2448d81d102fa 0x1e9440081d10576 0x25cc0b6834102fa 0x40c07d80090096) (w 0x4ac15e8121101e 0xa9438e812d024e 0x1cbc0578a1b00f2 0x2be28381dc8097)) (q (w 0xd9c152c1cb1109 0xd1427142bd8eee 0x98415e8a751156 0x24e40d787ff040a) (w 0xaf614381d702fa 0x25ca1b1c4451225 0x282216cc37d05b2 0x30c00443678276))))) (q (q (q (q (w 0x274090437593fa 0xebe22283ea8713 0xcd21e5c5b911f9 0x16d45be433589da) (w 0x416003810487ab 0x22321fbc2a70d4d 0x63c02541e983d2 0x1006238804a831f)) (q (w 0x2622202c7cf088d 0x16d455542c5858a 0xde61538378880f 0x75218dc2a70635) (w 0x3fc57f41d58b72 0x7e0e6801e8813 0x932103c28f040d 0x16f4029424d82fa))) (q (q (w 0xaa400082b080a7 0x102e2788a988563 0xc6a206c5bb164d 0x13a4074431b8b72) (w 0x104e083887881d3 0x135a204c06d0811 0x4ec103441782fa 0xcc61988536840f)) (q (w 0x2892216c0771599 0x65c05244378186 0x296143826106ba 0x942083c1071695) (w 0x39c37d419781be 0x111e30a824e8887 0x114e211851d0815 0x2c42238c34f1519)))) (q (q (q (w 0x1394288447385f2 0x25e43c18b7688eb 0x12a655781ac8907 0xdc2888b2f0a15) (w 0x2dc201bc9d509aa 0x2d940b944ab82ee 0x2c843a2872f0ea6 0x1c8c117876a896f)) (q (w 0x134601b88c48997 0x135609b823d1549 0xd5a26bc22f0795 0x9ec38a44e3951a) (w 0x1d82272c7030de6 0x22280c73709e6 0x3ec331450381fa 0x29fc286450b8f4a))) (q (q (w 0x143e03c84111002 0x147625d81a306e1 0x14740d88481097d 0x11ec35b850f0a0e) (w 0x2c5a287c07912e6 0x61c2f5451d839a 0x61e0cf824f0076 0x107a28fc1e70f1d)) (q (w 0xf4c3b345298cae 0xc4c1ab43d38e42 0x11e023832a8a67 0x41818b5b0d5d) (w 0x14d60e68afa8607 0x169c16a814308f1 0x15065a3870085ab 0x191c3f3892107c1))))))) (q (q (q (q (q (q (w 0xde47280368a8f 0x1536387845b0e19 0xd6a2a9c07915e1 0x1ecc4a7456f8c82) (w 0x134c46988c48aef 0x4bc48a82208af3 0x15ee2d9861103ce 0x25da2c0c2831651)) (q (w 0x175412745878506 0x151635685448b13 0x1d543a982df1329 0x1b8418286e28b17) (w 0xfa437c43058db2 0x1721f4cb7f0e9e 0x2b1c3d3405d8c52 0x165e43488988b27))) (q (q (w 0x16960018071169d 0x16d64a7899b12c1 0x1bda2dcc1390cd9 0xff434645bb89e2) (w 0xf460ea862307a2 0x7a60be81e909cd 0x1c82009c3910025 0x1d522dec6df0382)) (q (w 0x125417f8b6509f2 0x161437585b10eb2 0x12c1a785af0b56 0x19743488751090e) (w 0x4b4095883f0836 0xe442c2840f024e 0x12a42c3846289f3 0x5f420881d10ffe)))) (q (q (q (w 0x28ac13c8a9c8953 0x25e400489611256 0x5f40368073023a 0x52c0c089f484f3) (w 0x1e9425482bb0b63 0xd3c0be82790822 0xa9c207870b0096 0x107a13cc8110b0a)) (q (w 0x3dc0b8841b012a 0x624345806300c2 0x21f423b8401031e 0x1d4c52786db0626) (w 0x49c41f8279054e 0x4b427a82ff081e 0x20442c2804b069e 0x5c62af876680c7))) (q (q (w 0x12ca0c4c1b300c5 0x18fc2ed853312a6 0x4b427a82ff0b5e 0x13241898189069e) (w 0x34a200c8110096 0x9f42e080b90052 0x164404a80e5021a 0x197436284550836)) (q (w 0x18c0df84010bc2 0xc4c26486db0df6 0x9e402585ab0ea6 0x1614093883f025a) (w 0x1642031c40f1022 0x132420086c5104a 0x16ac03187530446 0x1614093883f04f2))))) (q (q (q (q (w 0x18e0c4840f1022 0x2044069c12b0dd5 0xa4041406380c6 0x9e445984f88053) (w 0x20442c28127107e 0x20e0258313081e 0x82c07d83a71461 0x204c5b182390402)) (q (w 0x25d2072ca9d027a 0xb4412b863b0716 0x1d44457881300be 0x59424e8a610ab2) (w 0xd3c072813903b2 0x75c1e681270096 0x11d2072c1d10356 0x75c07282c91146))) (q (q (w 0x744096804b069e 0x1d5c04181aa81cb 0x9e43a9840f01ca 0x161450d875503a2) (w 0x163a041c81100c6 0x1d6443d884110b2 0x133c1338a9d093a 0x1cec50989bd1026)) (q (w 0x16ac3aa81d10106 0x286c093883f04f2 0x18c20788110b0a 0x1d540e881aa8107) (w 0x286c0318083090e 0x18e2c2881104f2 0x20e09b81750329 0x2434041812b048d)))) (q (q (q (w 0x8dc09e4083899e 0x21042b840e5953a 0x1b343ca877d14ba 0xb6c3ac887b163e) (w 0x121c0318a5713c2 0x4ac2c2840f0106 0x204c0ba823e821b 0x299424a8a9d16e2)) (q (w 0x20e2c28083021a 0x43637588830eb1 0x2d620c4c19312b9 0x6563a9872f163e) (w 0x14640d5c6ad0451 0x9c425882a3123a 0x175453885db0992 0x9bc07484e90b66))) (q (q (w 0x24740d541bf854e 0xb0c27d41ab854e 0x12c415181bf0a32 0x29c42ed869104e2) (w 0x3a41dc85b30baa 0xc6c19d82a704de 0x229a114c4e90992 0x8ac19d822905e2)) (q (w 0x1a4431b86d309f6 0xee42d9862914e2 0xc6c153826f01d2 0x1cea114c4e90992) (w 0x145c1ef82578aca 0x341f142718c9e 0xc641cb85c706b2 0x149442e8415012a)))))) (q (q (q (q (q (w 0xbcc245876104e2 0x193c320863305da 0x21ac53885db070a 0xee427a8b5710ea) (w 0xc6c153826f01d2 0x1c4c0b784e90992 0x1242006c6450c6a 0x34160833708b6)) (q (w 0xc6c53885db09ee 0x2d5c26481ab123a 0x4d4274871309ea 0x1cda006c1bd036e) (w 0x343d0831f1002 0x6ac0b481e70b9e 0x8a40d981bf123a 0x13d45ab85b30baa))) (q (q (w 0xa9c13780e90772 0x1d9c27484c90636 0x8941e5400d8e26 0x2d5c2d98629001a) (w 0x1d9c27482a709ea 0x52c517400d8e26 0xdac25d8370812b 0xb940a5823b109a)) (q (w 0x26920d5c0771416 0xa720dfc1af12e2 0x8a624c8149039a 0x87a041c1d10105) (w 0x12044ed4271846a 0x174c53f883484f3 0x36213ec14d0abe 0x107c0c5803500ae)))) (q (q (q (w 0x1f5c32c811104a2 0xfec1ce40358bce 0x4460be867c81b3 0x26a0c5c78707cd) (w 0x4dc59c409b96aa 0xb060ba8366853b 0x5b61b5804d02d9 0xbac2e1804d14c5)) (q (w 0xb6e24a8ade8587 0xbc60d7847d06d1 0x212204dc09b0bdd 0xbc428942f38646) (w 0x9e613c81a885e3 0x9e218cc5050909 0x3a213cc177038e 0x158c3ab431f8a76))) (q (q (w 0x2cb453d84ce8677 0xbe44dd435983a2 0x9cc44442f989e2 0x231c12743718b6e) (w 0x79c30885d5133e 0xe762b08756872f 0x24cc1148565003d 0x81e2328207048a)) (q (w 0x47403987b31009 0x4f42a580a487bf 0x2961a8815b04b6 0x5ec05283df035d) (w 0xa1c15f81d713d2 0x161c2a58a28814b 0x7440e481c5027a 0xda212dc287014a))))) (q (q (q (q (w 0x4744da88430a16 0x21c451684290656 0xd7414389610226 0x606143818086a3) (w 0x604004814b16f1 0x5f44c2835108c6 0x96c143893912c2 0x1d120c0c1d1039e)) (q (w 0x2401382cd103a 0x3ec52e891b0062 0x44c09581030236 0x1cec12d87570872) (w 0x63c3aa43df81be 0x164c3a986db0e8a 0x40c3758a5d0176 0x20e439d825b0256))) (q (q (w 0x6cc1ef88ab098e 0x5ec0b4854f039e 0x98433e81a3034a 0x7443998287040a) (w 0x72409e81810222 0x19f40d281a3057a 0x7440e4813d0302 0x3ec56a81ae8223)) (q (w 0x5ec1038857023a 0x2c04450817d047a 0xa1c12d8111057e 0x96c0888b010ace) (w 0x1d32088c25b0582 0xf941c886e907f6 0x2ec54a418187c6 0x14ac17e418f8dd6)))) (q (q (q (w 0xa145a840a38146 0x2a74000423d8276 0xb060958000857b 0x217ecac30001) (w 0xa4c14c425b84b6 0x1006096800087bf 0x220ac54b1665 0x744587441b847e)) (q (w 0x1d5a22ac0011072 0x28c405d870b0026 0x439d811114ba 0xefc3a285650dd6) (w 0x88c04d82cb0d6a 0x82c10084dd03a2 0x137c09e82371026 0x4e22a88390002))) (q (q (w 0xefe00081271235 0x1fc41c5802f0c01 0x2ec0f385d10fca 0x29743ab870b14fa) (w 0x15942b087eb0e76 0x125c289837d077e 0x88c0e8809b0026 0x8dc37582011026)) (q (w 0x422a84df027a 0x204c105859f1072 0x422a84df027a 0x286453e40139072) (w 0x53400d85ac805f 0x6fa1dfc00103a2 0x44c15b83bf023a 0x96c402835d13da))))))))) (q (q (q (q (q (q (q (q (w 0x82c009802f0222 0x204c09e8201046e 0x137c00081d10136 0x228a009c83908aa) (w 0x7d41f987bf06c2 0x287c4028005013a 0x44440982b7023a 0x744289808904b6)) (q (w 0x1e4451402f8002 0x224017859f0aaa 0x96c289886d040e 0x2c1c26a816502b6) (w 0x204c04d80130272 0x4e000883903a2 0x4f2017c1270001 0x424553809f0532))) (q (q (w 0x4a04ec0010026 0x4a089c001047e 0x12820adc0010482 0x113c48d83c50aba) (w 0x13642cf8aa7005e 0x4c084809d0b3a 0x4c0ad854f0002 0x344042402f8226)) (q (w 0xf941f182310726 0x184432380291572 0x13f434b868b0bba 0x2ec2d387550db6) (w 0x294a042c73b0dd6 0xdb454689b1034a 0xc8c0d2877681a3 0xe4c355415b9362)))) (q (q (q (w 0x11a401c85251606 0xa41108b1106a6 0x1774308863f10d6 0xf8c328864d0c92) (w 0x2ec243858307ea 0xb4409586eb010a 0x1d54068815b0e5e 0x157430987510db6)) (q (w 0x1cec088870b03ce 0x112435a855f0df6 0x153c2ce859f098e 0x15a42c285a703ee) (w 0x156c3ab81cf0366 0x42408985ab057e 0xbc000809d0026 0x40098aa7027a))) (q (q (w 0x21c1a180588027 0x5fc26185a1022a 0x5dc26d81ad0342 0x404e8013038a) (w 0xd0c05b88388027 0xbe00985990d76 0x184c41c80791125 0x4c2cc802f097a)) (q (w 0x11e03c80468073 0x11c19188931071 0x115a02cc0130b32 0x1d4439d81e7088e) (w 0x157c38582ff0e5e 0xa1c13383230aba 0x11c00081090026 0xe402c855b0eae))))) (q (q (q (q (w 0xbe0b4802f00be 0x1d14385893d0df5 0xa1c14b82670616 0x40b480130872) (w 0x4c2cc80b68073 0x93c30a8352808f 0x1d4439d81e705a2 0x157c38582ff0e5e)) (q (w 0x156c19187570aba 0x424023830b0072 0x4c14382670b4e 0x285201cc1690002) (w 0xa5409e883914c2 0x11e00080130526 0x20e2017c02f0072 0x4f4309815d0a1a))) (q (q (w 0xa4c14a81a9097e 0xe600980010b32 0x401c812d005d 0xe62938756805f) (w 0xa3407380db097a 0xa1c38582670e8a 0x20e426980010026 0x14b41d740598a72)) (q (w 0x1641198387132e 0x22441c84d307ce 0x118c54f838680b3 0x2d5426985ef07d6) (w 0x1cec02c86fa810b 0x24a404480850ac6 0x11c41c85ef16aa 0xa54017813d052e)))) (q (q (q (w 0xbe00080130526 0x1e417f84570e5d 0x93c30c863f0ea2 0x42413381a902d2) (w 0x157c39d855d0026 0x1d5c0f3805f0002 0xd5a023c02f0ab6 0xbfc39782210c7a)) (q (w 0x7c437589730176 0xc2c2c188fb13a2 0x26344ea84c50b2a 0x4fc00e81a702ba) (w 0x4242d381e7008e 0xa5411f8293027a 0x184c2ae85ab0026 0x1d5c000855f0e76))) (q (q (w 0x1c2c02f802f0ab6 0x11e0008013050e 0x2ec02cc0d30001 0x21fa042c55f0e76) (w 0x21438580878b56 0x6bc09f828704ce 0x100402381ad02d2 0xbc009855b0eae)) (q (w 0x400982bb0002 0x415d8012805f 0x24c0fd8742808f 0x1484008816f02d6) (w 0x25c23c84b10a4a 0x186430b87910bb6 0x169c2e78329102e 0x4fc263814f04ce)))))) (q (q (q (q (q (w 0x1d443a9845b03ce 0xa742868a7d0292 0xbc00082871072 0x4600982fd008e) (w 0x1e4453b856d0eb1 0x172c2a240858b4e 0x5ac1da856b03f6 0x1a7c12785250a42)) (q (w 0x99c2c280850c32 0x1d12042c45b0026 0xc2c20c838b086a 0x1a0435184af0a4a) (w 0x4406f8085072e 0x99c2d381e708b6 0xccc263814f0ea6 0x29f40a48751027e))) (q (q (w 0xa1c41c829d0a1a 0xbf4023802f0002 0x277c19640118026 0xf3c219837d0972) (w 0xccc06f80e70e8a 0x443ab85130692 0x20e417e829d0a1a 0x1bec143802f008e)) (q (w 0x2160008013052e 0x70c0f280290e5d 0x5a40b7816b1002 0x19442ee85d504a2) (w 0x78429b838b07c2 0x1b6c05d881703be 0x4ac09686eb14ba 0x20843a982670552)))) (q (q (q (w 0x1654289836d029e 0x143453e8a69027e 0xa4c14382fd053a 0xbc0098295008e) (w 0x443ab85630e76 0x4604280011072 0xc5c39740858abe 0x5bc0c184b51002)) (q (w 0x2c0c35285c10066 0xe4c05d8ab9044e 0x164042873b05aa 0x176c30580970a4a) (w 0x173c30c86170f22 0xa1c13385850b4e 0x116c0f380470ad2 0x1d5c3a9855d0ea2))) (q (q (w 0x4c00882950ab6 0x1a8a019c001005e 0x1724581816b0b12 0x16140a185c10d4a) (w 0x79c0a7856904ce 0x1d4c2ae875108b6 0xa5409e855b0eae 0x384071802f0526)) (q (w 0xa5c00886fb0066 0x1702023c0010026 0x5ac33885c905aa 0x11c11080870c22) (w 0x116c0f3814f04ce 0x1d4c2d5855d0ea2 0x38c017855b0eae 0xcc02c80bb01c2))))) (q (q (q (q (w 0x4409e82970df6 0x40098293052a 0x1ad41fa849e808f 0x178c435835501aa) (w 0x183430786090bb6 0x11c0fd81ff1572 0x1d4422d841b0b4e 0x156c3ab87530aba)) (q (w 0x39c3a280df005e 0x1bec01980590176 0xa54008813d052e 0xce00080130526) (w 0x184455c8227008d 0x2ec2ad87570d46 0xca023c01100b2 0x79c02385210a72))) (q (q (w 0x1d4c2ae875108b6 0xbc008855b0eae 0xa1c385801110b6 0x295c008c0010026) (w 0x40e88b208027 0x44590402f8022 0x11e2ae80128067 0x155c1c3883b0b05)) (q (w 0x1e0445183490aee 0x144c286813914ca 0x11c4578b71142e 0x4b408e880100da) (w 0x6a40d6801d024e 0x44000802f0066 0x156c009401d8026 0x4458c82bc805f)))) (q (q (q (w 0x4c00081d1003a 0x1cbc1c58a54808f 0x47408f80790152 0x186c0d7864f13fe) (w 0x804106824f027e 0x1c2c14f81e7010e 0x1d4439d80bb008e 0xbc2ae87570abe)) (q (w 0x740b482670326 0x4008812703a2 0x4c01982c10dd6 0x28fc2be850c8023) (w 0x444098aa70472 0x4c000803303a2 0x1a4c09e4001803a 0x180405389dc8023))) (q (q (w 0x7620988f28027 0x1c8a017c92b0ead 0xce3948721063e 0x19a023c0010f4d) (w 0x61a02cc00109da 0x19e0aa81e7044a 0x1d5a042c1ef0ead 0x14542aa408788be)) (q (w 0x27628a85568113 0x119205bc7b30ead 0x14bc3ab40d18a2a 0x36e00082b281a7) (w 0xab2071c0010569 0x14541d541138002 0x5562a48756822b 0x15d20adc0010ae5))))))) (q (q (q (q (q (q (w 0x42b8415d8002 0x5de1cd875682df 0xeb20bfc5150751 0xe943ab41878a2a) (w 0x70e1d187568343 0x16320f0c00109fd 0x14542b341e58002 0x7c600082ae83df)) (q (w 0x17320fdc39f0ead 0x145423141ff8a2a 0x83600087a8840f 0x2bb211bc0011095) (w 0x43c542398002 0x96e00085b28483 0x21d2146c0010d99 0x436742958002))) (q (q (w 0xa6600086b8852f 0x1d5a14ec0010f6d 0x145447742ad8ef6 0xace4918756855f) (w 0x2bca15ac0010da1 0x14544d642bd8002 0xb5628a89a28583 0xb7217ec51513d9)) (q (w 0x43c942dd8002 0xca64be8756863f 0x2402196c515143d 0x44eb43338002) (w 0xd5628a8aa28687 0x24ca1b0c51513dd 0x145455643878a2a 0xe6e000869a8727)))) (q (q (q (w 0x12b2024c0490ead 0x4363439f8002 0xe9600083b68747 0x2b821d4c0011595) (w 0x429f43ab8002 0xed628a8afc875b 0x1e521dbc5151475 0x145420243bf8002)) (q (w 0xebe28a83ae878b 0x2da21e7c00116c1 0x2d8c3ab43e38002 0x100600087b087d7) (w 0x23ca202c001137d 0x145445844138a2a 0x5e00080168833 0xfda097c001025d))) (q (q (w 0x40ed43f78002 0x5ce000817283b7 0xdea126c5150499 0x14541b1437b8002) (w 0x106e28a88ea86c7 0x11ca198c3310ead 0x14541b344338002 0xc0e28a830286cf)) (q (w 0xf4a21ac00115dd 0x16043ab43d38002 0x436000810c888f 0x15ea0cac0010329) (w 0x15dc3ab44558002 0x7d628a81f488af 0xbe21c2c0010709 0x14541c140018002))))) (q (q (q (q (w 0x296052875685f3 0x1d5a0c7c515031d 0x145400e4383882a 0xa9c0d98058803b) (w 0x115419d44158e16 0x5a409f870b054e 0x1de420a81ad035e 0xbcc2af872f05fe)) (q (w 0x13ac5138103025a 0x1cc2b287510eaa 0x24e434c859c882b 0xdc413385390eb6) (w 0x79c1d5886b0a42 0x1d4c19d829508b6 0x37c3aa84eb082a 0x40c38582a70df6))) (q (q (w 0x49c2b28751144e 0x1dcc097437180e6 0xcec0a3816904fa 0xdc40e881bf1186) (w 0x37c081870b0aca 0x1cc093812b144e 0x18c522875a84fb 0x196414a8a131022)) (q (w 0x1d143a988270846 0x28da1b8c10301be 0x1d1220aca3500c6 0x18c3ad4195832a) (w 0x105425b40638e8a 0xc1718a4688ab 0x1c5c22d840a85c7 0xd7c22fc71f0e36)))) (q (q (q (w 0xa5c31185db07a6 0x6cc171875d0472 0x6c40d787a502d2 0x20442b2855f00e6) (w 0xd7e51381030676 0x1d3439581f30815 0x114e189845283e7 0x29dc21e843b0919)) (q (w 0x10ee22987310dee 0x6ec19b85430961 0x1b6413d845b0382 0x63421d86f90e8e) (w 0x12c41878542866f 0x116c0e081bb096a 0x1d1c39686d904f6 0x5ba0ddc18d0df2))) (q (q (w 0x146c3988311091a 0x1004229841f071e 0x1ac40f983370376 0x1e44023865f0472) (w 0x9ee0c682970bb6 0x4f2187c3e30e39 0xdc2188c1150786 0xfcc1fa815b0a36)) (q (w 0x9ec09482430622 0x117c0f98017086a 0x5a40ba81a304b2 0x159406f83cd061e) (w 0x8e43588623028e 0x78c0ef82970bb6 0x9417187fb0436 0x140648b670abe)))))) (q (q (q (q (q (w 0x289c081828d0c16 0xcec1af813f1022 0x22c057415b8ea6 0x25e444689730d32) (w 0x1d740ad40af8822 0x940a380af05c6 0xc2b287d906be 0x2be0398a270206)) (q (w 0xd7417e82b707e5 0x29409e8a450416 0x52c51381d10946 0x940eb855f028e) (w 0x652052c0af0192 0xafc50982f9107e 0x96419d810301be 0x75c2af8b671186))) (q (q (w 0x40c17180a5000a 0x6520a3c0af144e 0x29cc0adc83f00c6 0xaec0d1825f0146) (w 0x37c2af80a5028e 0x4ac513810305c6 0x452052cb67015e 0x9c1f98031058e)) (q (w 0xb7c3354027800a 0x1d4c39786db0eb2 0xb343a287510eaa 0x157c19d8167004e) (w 0x6bc0df81c90aca 0x40c5b382e3014a 0x2bc096812b144e 0xd42013c0730192)))) (q (q (q (w 0x97c3ec8b530146 0x5f420882bb03a2 0x1cc057812d004e 0x81c22b4027944e) (w 0x75c09e8409156e 0xc60be880912b2 0x144c1d088a308a1 0x1594004898112f2)) (q (w 0x257c4ad84091002 0xc44ea81e903a2 0x49c40488e912b2 0xed2051c02702fa) (w 0x1d7419d80a580c6 0x298445780790caa 0x2a7459681d914ca 0x28c09381d104ce))) (q (q (w 0x32609b85c4815f 0x28c095855f06b1 0x8fc0ba88ae822b 0x2dba0a3c1d1092a) (w 0x9120b3c7490106 0x32408a814710ae 0x28c09580af1026 0x2244da40af83a2)) (q (w 0x5943fe85131146 0x4b432a813d018e 0x291407c8857065a 0x49c08488e9050e) (w 0x744057833b0aca 0x5ec12680b68113 0x9c4748287100a 0xca44f240af8112))))) (q (q (q (q (w 0x51e413858a822b 0x1ebc14b85db0ea6 0x1ff42d2885082cb 0xb540094195804e) (w 0x7ce05186550582 0x6540f9806302c9 0xcec05780890146 0x8e435e40898aca)) (q (w 0x3ec0138a008147 0x22044c089015f 0x157c3ac4165804e 0x20440cac435045e) (w 0x99c044871d0112 0x266a0f9c165130a 0x81c39a89db0dde 0x22741d081170aca))) (q (q (w 0x26143fe808903e6 0x59406380af04ca 0x82e2b2875c83e7 0x91606380af0ffa) (w 0x91421a822f02e1 0x261413381f30e42 0x5c60b280891022 0xadc3cf80530ed1)) (q (w 0x2d3457b405387ea 0x1d9402983f305d2 0x1d641e9822f0b7a 0x8e4311855f0aca) (w 0x1a43fe8811004e 0x2bc0638121034a 0x5f40b280890e42 0x31c3fe820b02e2)))) (q (q (q (w 0x5c40be80af02ca 0x15943ae819480a7 0x99c0cac0891022 0x14c05381f384c2) (w 0x2240b8817d0e42 0x2bc0b280c70ffa 0x12543ae40538676 0x8b421a41718e66)) (q (w 0x102c06684b08417 0x17c40dd814508b6 0x14f414085c90216 0xa5c2ed82410f3e) (w 0x5440c684a70eba 0x1efc1c38454819b 0xfd41f982e9058e 0x8743da800f019a))) (q (q (w 0x2af40b481df03da 0x99c1f181b304c2 0x1c740ca822f091e 0x9c03482490c02) (w 0x4842af87590676 0xa3430582390c46 0x31c3fe85650eba 0x14c25380af02ca)) (q (w 0x1c72066c0891022 0x3340a2c0a703e6 0x14c25387fd0112 0x3360578165018e) (w 0x129c3fe80890289 0xefa0a2c0af018e 0x1d641f9822f07ea 0x15942af875d169a)))))))) (q (q (q (q (q (q (w 0x22440880270e3a 0x121c25380af0ffa 0x31c02980cd028a 0x1b41b7402782ca) (w 0xe8c38e4053901e 0x2bc0298026819b 0x9cc1cf8250804f 0x952029c0e7087e)) (q (w 0x1b44b340af8faa 0x3bc40641458006 0x4fc02481b081df 0x40441e821f1572) (w 0x2ae2024c6670012 0x5a0b2c6230fce 0x13742a841958cee 0x2b5a0ddc5a10b3e))) (q (q (w 0x2a4a0f9c29708b6 0xc7c38642418c9e 0x247446c42458e1e 0x9460f3820c849b) (w 0xaba12ac1690835 0x9ee1648321088a 0xa1e49a864b0519 0x79631287f703c9)) (q (w 0x23635a84df0119 0x283207cc39d01f1 0x62157c88b073a 0x1d74286834f0afe) (w 0x10d410a8520856f 0x1c14387854d14ee 0xa3404b847f0e1a 0x37c21742159022)))) (q (q (q (w 0x8540f383ab0a46 0x25c29c89870682 0x121c1db8811051a 0x1bbc15b849b1196) (w 0x1f2c0cc8193040e 0x2a8426f85a104ce 0x14340468315055e 0x137c04685a10332)) (q (w 0x143210aca0d011b 0x66426f81898312 0xabc0468355042a 0x4ec1478360811b) (w 0xa3e09186ea842b 0x294214dc1c70535 0x4dc09d8109109e 0x19d417b8b02855f))) (q (q (w 0x8ac2f685cb0d52 0x99c58742c1844a 0x13d416081c7086a 0x11fc26f81850b0a) (w 0xabc408828d012e 0x4dc0ba8b7085c7 0x23141a7819c85d3 0x10c2a6404f809e)) (q (w 0x81c027856905c6 0x10c38242e3811a 0x1c12171c2af05c6 0x8541cc8267086a) (w 0x1c3210ac4df06aa 0x204410a82e30086 0xba459d4043855e 0x81c02181c713b6))))) (q (q (q (q (w 0x144448880188087 0x71c4c989db056e 0x3d210ac4df09e6 0x13c400c8171078e) (w 0x1d842868511094e 0x8ac11781b308ba 0x188c1fb82b1044a 0x173c30b878d012e)) (q (w 0x2cc437e871f04da 0x137c0c28585042a 0x23415788110536 0x5c602181e7040e) (w 0x1bf438f826d0755 0x273416042159662 0x8bc07381690dde 0x9b41fb85cf049e))) (q (q (w 0x81c0c2858509ea 0x96c2ea862903ce 0x2044146809708fe 0xabc0218171042a) (w 0xabc38e808d0536 0xade22d86fe81cf 0xd5429c804f00a9 0xb02027c4df0b3a)) (q (w 0x10d4377822f056e 0x1bd402782670326 0x11fc04b821501ce 0x10c0f38171051a) (w 0x6142c284f5040e 0x23415788110536 0x13e3fd805a8087 0x7c202ac4430e89)))) (q (q (q (w 0x622073c16f0efe 0x10c2ae83550332 0x8bc073404389be 0x143424387590e3a) (w 0x222c157881109be 0x3e2073c1c70086 0x39c29c89090332 0x10e021888b0086)) (q (w 0xf2422783470081 0x10c13385a10b3a 0x10626f808d0536 0x442021c1d10135) (w 0x2b4c10d408d8112 0x166429840e7843a 0xe341dc833281f3 0x616530813c82e3))) (q (q (w 0x63a0c4c063096d 0x64e39d828d0c96 0xa720e3c64f031d 0x2ec55c42158a76) (w 0x3fc16a429b8e16 0xade2438342855f 0x2c7c116805d0ca1 0x17639d871d031e)) (q (w 0x174171c6110535 0x1d140c782870ca2 0x1cec05d871d045a 0x69c1c4405d8dd6) (w 0x18e40c7c0fb130a 0x4f2174c2af0012 0x52c17442f792b2 0x3e444642e98292)))))) (q (w 0xcd436c40f98906 0xe441ed872d0e96 0x20641fe821d0a4a 0x8bc08986230fce) (w 0x17c40889570e3a 0x227 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3948013103325702045758),(6,74962034730071763123576897),(8,98967590617230),(9,579422134675082694567583178890),(10,1751915099662180358),(11,495431697299865648),(12,1139547611097399374),(13,11812397191),(14,4746626129676830125962894312071283),(15,8892371099301103386793),(19,1761467),(20,82209907568657337927475207),(22,1139543211641249949),(23,842266599142613106),(24,1058470719955361926),(25,5111761502068322471545551217737788),(26,69288159443515200121044408734784372753),(27,8892389113699075989684),(28,16443531378),(30,2767272848425075695656),(32,16980517037),(33,1139543212648046780),(35,28723494974),(36,767589020978299207898406281272),(37,639039),(39,11807033205447300710462),(40,15717511525130361974661126),(41,940939013525403961419945697309),(42,119857236893723),(44,4169432579005372416048),(45,11806781000567619043384),(46,539806542260698515584257294398),(49,16913219647),(50,15704383591),(51,777461105199535243816935563313),(65,8892384591956231037019),(66,102816485367922),(67,129208120270962),(68,14429987003),(70,16980123835),(74,15503540359),(75,3449203),(76,1040455769877454919),(77,1139543212648005808),(78,1135041810500321395),(79,1917101),(81,25569378366),(82,76171477202652686336245820),(87,37782326473739374294351901),(91,842271545871089778),(100,9298244509315087335593),(102,864751605755904048),(104,15705333875),(105,134705409581170),(108,1540297598853234713),(109,1441187619047669808),(110,1932092074401251350),(113,1441187618913452080),(114,8892199941071967682713),(115,93702598165050352866836520),(116,4612208498113751007292),(117,132506990534801),(119,10537320587),(122,132505379938511),(123,3383643),(124,5132031529854394114570803184214163),(130,8634062628076712550547),(131,120409074057355),(132,139104932995265),(134,9150269664883741540390),(136,139102583791803),(137,1471352878706385339974136491770530499518165010484885340208),(138,846779544618713202),(151,517974434246901786),(154,222104838832168),(162,15772467339),(163,7342856270845887814179475564683371),(170,139104664330354),(172,126455246938254),(173,9298212975323011842074),(174,1693419987324829752),(175,12766061192959392145434),(176,1396207701423775800),(178,1445718706264408086),(179,623994626214521564434422784111),(182,8634058125027579355278),(183,1693419988130267192),(184,34760676039020701486325822),(185,3984978655114472964138),(187,120410819158130),(188,1058452027854921882),(191,963886882650996851),(192,846825948315481241548315213846),(194,128105185640590),(195,981902380672106611),(196,9298240005717674803242),(197,76473561187229983072297136),(199,103366643736723),(200,8560329705973458714759),(201,65894353060071210371186750),(202,9150269668180800028720),(203,1414215499172503594),(205,9150454358654194155688),(206,9335174030111171772494),(207,1414163272303001626),(208,120410684416114),(213,129208120107143),(221,9335137989766931775669),(223,1085458780131623054),(225,118211661160562),(227,129665337897939007210979415),(229,130307833077937),(234,4612203968122623295510),(235,12953542829),(236,9298244509318174482601),(237,4058765635257266323498),(240,13577312605488510795824),(242,1445724207648178236),(244,1135039063265132731),(247,136354878636147),(248,1441187619047702584),(249,34760676084064395414978602),(250,116010557792371),(252,8523382166934332252302),(253,986406529451376754),(255,1103499570611110003),(256,132504104640691),(259,15436898419),(261,495431697299898393),(262,495430047629721622),(263,1139543212648267957),(266,4612231017210057474073),(276,1085494518957596841),(281,9335137998014544224463),(283,4464607509629639213081),(284,27716862014),(285,127007485935751),(286,1121502422638108842),(287,136902151184556),(288,15828288317617024466966),(289,136352328261784),(290,579425458482892557694504747046),(291,136351858401432),(294,61479310120983582144144381721146966065),(295,1414163272303001642),(296,4243246567001027969046),(297,1414162721943142426),(298,842257802512457771),(299,1892438),(301,28991930430),(312,11437526295342244634646),(316,132506923622573),(317,9335110967620351402099),(318,986406528847331463),(320,37478951172067865624117276),(323,34760676007492755315474454),(326,28186624062),(327,1286168),(330,27918188606),(331,28455059518),(332,3948017612972844769342),(333,11437819058458370441241),(334,544999332425383961),(337,4612181450124486393898),(338,9335106458522226229425),(342,1139540462795399282),(343,12550496371),(344,1441187619047702576),(345,986399381619105906),(346,34760417753075723381891134),(347,13577853039091116277777),(350,27716862011),(352,4126125166683064173642484680671965977028010028),(353,4746653365566915461945483857084550),(354,1117025214175879373),(359,113810863341714),(361,102816149749915),(362,102814673100915),(363,76472638732917312979525774),(364,132506654990537),(365,76171514199766513923522731),(366,3948013103325701980174),(367,128658296430691),(368,118211460325515),(369,15975718100590920138777),(371,105563586273341),(372,9335092935626836992115),(376,1085481873298555022),(377,1058466323385409671),(379,842267699728154778),(383,131955220938833),(384,1117024664621293736),(385,4746623651378383082843009983168538),(386,7505115550092362133623752429551632),(387,109411541598346),(388,104576326629737570555781146),(390,27506161805062804009533446),(396,72846525428928118129041574),(397,4612181473766201106491),(399,4243233078742872473638),(405,995415378242396298),(406,6936818046560271220851),(408,68312389427989571186147442),(410,12322933991431280402446),(412,13429788193594314154028),(413,1761394),(415,124523344331401877609070604),(421,842274846687953050),(422,85766269542459),(425,12322920481182758551622),(427,12322920481182758551566),(429,12322920480632667160590),(432,9335169523759611019379),(433,9335038907277064642675),(434,1085481323207401670),(435,1139513521673158771),(441,113812809531526),(442,842257253092409482),(443,4746653365566915461945482514907274),(444,495431697098473501),(445,4058680060816763895830),(447,1396207697866981398),(449,9335133493863415980146),(450,235303072522302),(451,626472622134709627167352127603),(452,846779544618819726),(457,626472622134709627167352168563),(458,9298212941231439978587),(459,15975673064592834519096),(460,1116998273186873401),(461,13872496542762007986201),(462,1892466),(465,495431697299898416),(466,931043344219167655751412285492),(468,4243233078743140909098),(469,517974434314149914),(470,34714700491650171694367256431930316607601680646173),(471,9335169526510470668403),(472,1053944578527314058),(473,9187347846251588944014),(479,4464607518977232977976),(482,8670987648570161209459),(485,1441220604597854264),(487,11807033183448947212336),(488,53337808931686455267356492840489648178),(489,96723216208178766949105712),(490,113643639274792352479641625),(491,14020088508102268911676),(492,136352327991353),(494,113810661916807),(495,9335174029561348759733),(496,1540279456911474710),(497,11806758473767282262072),(498,1540278906820018198),(499,1139544862318485724),(500,3858371960196281335253435245730972392011202586),(501,846779545558401138),(507,1441187618846343197),(510,3383667),(513,9298217479472999424154),(514,34760676011998004210286618),(515,309521584070549423609117614102),(518,4464621029226359275576),(520,129205167063182),(521,579422134970316159343226077299),(522,138553096405055),(523,9298217483319410794650),(524,846779546363838579),(526,1558296054712647706),(528,9529810983),(529,1558295504352788506),(531,129206173704365),(534,113811266019463),(535,990912328102002771),(537,279807698138956480216125546510),(538,495431697299898424),(539,10336018567),(547,869297544567668850),(554,76171182126839191989387306),(555,8670811972445465002098),(568,79172421165135),(573,1085495618804785294),(575,3449191),(583,66527835988016),(593,623996742093032377854448730280),(594,117657945710681),(596,9298217485518836818062),(597,1058472368081838248),(603,76171182126839191988322346),(608,8670987647470515396778),(613,1117024661869035577),(615,9298244509318241452204),(616,76473450479738995181469876),(619,1441220608355999803),(624,284758551601733291994249576486),(625,827006211235515437499797815310),(626,1135009371148263485),(627,9298240006267967209642),(640,1117019165250486383),(641,120406926246022),(645,8670866033784076222602),(647,1085496718316396742),(654,136905372598441),(655,4612231017210325721117),(660,1445706064028319770),(666,1139543212648358057),(672,136347495137296),(675,1022573837773095336523359256598),(678,8634112156672665083962),(681,1053968771273318570),(695,15827801854637481967630),(700,76473450479738995382894798),(709,109417084915129658790273098),(715,581894387681042194754362785927),(722,126457730261131),(724,7084252354570109820987),(728,8671010149524055605415),(730,76170997470230225832083610),(732,1080969475833340048),(733,927827292595249180),(736,213856219643910),(739,222652312666118),(740,213308745809960),(741,224853617901608),(743,1414193508939948058),(744,8633913992795328405639),(746,3547451),(754,3547417),(756,216057524879400),(758,220455571390504),(759,1139543212648169648),(761,120960977100942),(768,8634062630277010899082),(771,13960339658),(773,3449143),(776,3547447),(777,2040035),(782,14020088512500852293692),(783,9298086840439994327101),(788,3547457),(790,28110587807869520008265734),(793,224306009833544),(799,3481935),(800,3514703),(803,3383639),(805,3449175),(807,3514711),(812,3416411),(815,3514715),(819,120410952851598),(827,136349642924089),(828,9150670557827942711496),(838,13651153631026661179442),(841,11409891470),(844,15906218126),(858,139103053766856),(859,13893189830),(863,37783396492997435882717244),(869,93695846670252714444128278),(873,4612194984014522073136),(887,1139543212648317098),(899,1035941176476033082),(921,131957100494959),(922,131956832059503),(926,8053899350),(928,117657945956491),(929,1918659564040838266886),(932,1053962173397459034),(942,128658297176175),(951,13356040359),(953,15436726383),(956,136354877808745),(958,3449209),(959,3088705),(960,76171218835662161023672476),(962,12684992654),(964,3088695),(966,3383611),(968,3481959),(975,37783396492997435614281784),(976,4612194984016132833342),(977,3514641),(978,129205166981262),(981,120960977617083),(982,13892976806),(983,131957100691567),(986,1396182409300820006),(989,13614192578988085919782),(992,11812520075),(994,2629947),(995,1139543212648366288),(996,7490080713748104462364),(1000,9799065734),(1001,11409670183),(1003,3416379),(1007,11806479192865823457309),(1008,1171534),(1009,309521584070535900716010537016),(1011,3383607),(1013,120409141239986),(1015,132503232192684),(1017,3088727),(1018,1053944578527420558),(1019,3416445),(1020,16643530809),(1021,16644571193),(1022,13892796566),(1023,12953485489),(1024,13892976810),(1027,102814740201606),(1028,12550627462),(1029,129205167063206),(1030,10335993995),(1031,12550586507),(1032,1572927),(1033,132504104698040),(1034,3416427),(1036,3383631),(1043,119860592730187),(1044,9335151511563212128460),(1045,8486340029205837258813),(1046,9298212941231439749181),(1054,10335928343),(1055,138553096110173),(1057,131955691233424),(1059,941364485729419407),(1063,1116998822876577960),(1065,14429642890),(1066,9799065738),(1069,2039894),(1070,13356005721448725102666),(1071,3288653839),(1072,98967926169768),(1075,7637515059695456837688),(1080,129207784136843),(1081,1139539913509298381),(1085,2031673),(1090,1139540462124204220),(1091,114363102060679),(1093,2039922),(1094,129758144512187),(1097,8892393606303452627088),(1098,12322888955985366491143),(1101,8486466158589753508040),(1105,117112015798416),(1117,129207784521837),(1119,1085496717980852429),(1120,76171182131347190535807180),(1121,96768433021074),(1122,76473450479738995181469900),(1125,9335174027361318961352),(1126,563010430923399216),(1131,139103053611165),(1133,132506990485703),(1138,1085496717980950733),(1139,198465338834984),(1154,130306826453197),(1158,106115422945453),(1172,9335137998015349399721),(1174,127007486197895),(1176,109411845440759197577207819),(1180,9335151511563211866284),(1184,153825908923971415574941035843119067832334),(1189,37783101309046415067316241),(1190,116009685147786),(1191,129205167079578),(1194,129205167079563),(1196,102816485294234),(1200,129205234262170),(1202,126455246864518),(1205,109412816633991),(1207,1053944579198648486),(1209,13960339654),(1212,8670987648019868377226),(1215,109411608748178),(1216,128108541042822),(1217,127005405561001),(1218,103366643761299),(1223,1139531116342476954),(1228,10201079865),(1231,1396179110363332646),(1235,968387731754713227),(1239,986402131404865678),(1244,8855432564711244300430),(1246,1085473625619234989),(1248,120410684416142),(1250,1253392),(1251,8892366589103936454790),(1252,127007553347719),(1253,579425459774628592790428836040),(1264,12550799499),(1265,102815814008966),(1272,102816418193576),(1275,103366643761295),(1277,1040434329468190862),(1278,102814606057614),(1279,1196175),(1283,128655344214185),(1285,127007485984903),(1287,139103993348269),(1288,102815948292238),(1290,1139543212648366256),(1293,1523775),(1294,120409141239978),(1302,129207784521915),(1305,1053969871657287846),(1308,584370569769661852843879432209),(1310,76171219011303095710089382),(1315,1053962173465280650),(1317,1139544862318485692),(1325,136349643120727),(1326,136353804386393),(1327,139101174431917),(1329,8634058125027780444298),(1330,9298280541963685331113),(1331,127005674012839),(1334,846779544618852486),(1339,108203104102101054196080678),(1340,1058466322848104590),(1344,579425459663930110096941596806),(1346,70730646913613845308473515),(1347,11812429963),(1348,9298276032309361516649),(1351,16108011631),(1352,594282251329500161835642519694),(1353,12618554848791562485782),(1357,129205234262192),(1358,106115557187752),(1363,136902151209129),(1364,13872496542763753201720),(1368,120410617364555),(1369,127006546411689),(1371,1058472918978617513),(1372,1396179110363332630),(1373,1139513522210095258),(1375,96768433135751),(1376,94911671576630870917136428),(1377,139101174472872),(1384,297140974715081595626671513649),(1389,1058466322915647623),(1395,13891756055),(1396,13892198475),(1397,4888642615820090243468964442751118),(1402,10134544433),(1404,1396207701826478130),(1409,921139219441970303187357696050),(1410,162181455118376),(1414,111829881547431942942285874),(1418,113811265994887),(1423,15705161839),(1425,139100906021032),(1426,1116971876787626000),(1429,13651108582384393183291),(1430,9298244509318241558704),(1435,9298244509318174343337),(1438,1053968767111782428),(1439,1414234198319259698),(1440,1117024664419237999),(1441,1058466873409659027),(1444,986402128183541899),(1450,1139543212648112304),(1453,1053955575388168256),(1454,1035941176878686272),(1458,138554573144173),(1462,1117021364273741935),(1463,1135035762783256687),(1464,126455649747112),(1467,129205167005838),(1469,70730204160208885702017159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457737 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbc3aa84ed06ad 0x1c7217cc6231032 0xc2c17f82f90562 0x73407c84590226) (w 0x99c0ef80a71646 0x204407d8985129e 0x1e402f817d0366 0x254004875900d2)) (q (w 0xabc405817d0f4a 0x1cca07cc2e90aba 0x123c38e41138fde 0x256417ec11305f3) (w 0x6cc0d2885501f6 0x28e2187c079055e 0x5cc16e84c706da 0x1c6c38b86d70e42))) (q (q (w 0x81408e826082e7 0x10d41338939070e 0x7b400442dd8e66 0xb72188c28b04c2) (w 0x1e4068813d003e 0x5a40b9822f0622 0x1a402f830f0352 0x1cc03c88090eb2)) (q (w 0x5ce15781111022 0x1c7416ec22f03e1 0x2044399825b0c52 0xc3c00f813c861f) (w 0x29c1308abb04ce 0x20240b98601003a 0xabc03980790eb2 0xbf200ec0d10222)))) (q (q (q (w 0x6bc0d980f90516 0x1fbc1c9417385d2 0x1674011831885fb 0x48413082050622) (w 0x14140c8430f81a2 0x107421c85a10376 0x1d24311839101ee 0xc0c117848f01b6)) (q (w 0xc3c06f81031012 0x6cc06881111022 0x1fac06f830281ef 0x24e4247820504c2) (w 0x5cc17e80f70e66 0x6bc0d98811055e 0xba42ae80f9003a 0x1d3207bc1110e76))) (q (q (w 0x10dc06f81030612 0x65432c89fd0012 0x1c9c3b38b6d052a 0x204415780f70e6e) (w 0x3e400e81af0366 0x44439d82e90aba 0x20241728a4681ef 0x18a41e741738206)) (q (w 0x278c1f289fd0ca2 0x1d3416682e50722 0x5cc09080b3148e 0x11040fc81308323) (w 0xc02098c9fd0be6 0xb94242850902c6 0xa4409841639392 0x48453681910263))))) (q (q (q (q (w 0x1574157872702e6 0xe220c8c9e31022 0x1c8a098c0fb0262 0xf4c27489f10452) (w 0x193c314804705ba 0x291c16681810ca2 0x99c14580b30262 0x64407d83890242)) (q (w 0x3dc0b189e313fa 0x740d881af0366 0x204417480f901a2 0x44439d82af0aba) (w 0x1ca41c88214803b 0x18a416e871b0dce 0x291c16681810ca2 0xe6a07bc34f0096))) (q (q (w 0x187437883fb0a8e 0x189431387f70efa 0x17cc21c81f10c46 0x99c05980f70e3a) (w 0x27f41c4812107b2 0xd3c025807901f6 0x52c0b140f7855e 0x3dc00480f99416)) (q (w 0x3de157855d01a2 0xdcc240850f03d1 0x1e40be87a5012a 0x4fc14481be8263) (w 0x1f9c114821f027a 0x7c427486230ed6 0x27f413383d9086a 0xd3c025800914da)))) (q (q (q (w 0x2cc3b3872701a2 0xabc2ae81730242 0x34407b80f900f2 0x3de2ae873b0262) (w 0x3e6407812b0e81 0x5f4519855d0601 0xb940a581c903a2 0x4c650589c90476)) (q (w 0xa0c15d8a67035d 0x2407d80790712 0x3de07b80f90262 0x63c098c0950011) (w 0x56a0b1c17d0f4a 0xc120adc0df0206 0x12c34a86a1056e 0x71c3aa81df1466))) (q (q (w 0x104c1308023096e 0x157452e815b0242 0x1407c81630e76 0x1604a81690296) (w 0x56c09083890195 0x49c0958163000a 0x6cc0e781d10576 0x1607c801d01ee)) (q (w 0x4ac06581050311 0x3dc0d7814b13f6 0x56e0d681690822 0x4140b380630325) (w 0xb6c0728a5d0196 0x5240a589fb02b6 0x140d78411035a 0xd2a002c01d01ee)))))) (q (q (q (q (q (w 0x204c08e8961166e 0x2adc0ec40e583a2 0x1baa072c0e5153a 0x18041c5875b042a) (w 0x964095873b0312 0x2adc4c1875902d2 0x3dc09e80f90aba 0x56e15d828301ca)) (q (w 0x3420b1c01d000a 0x18040c441678062 0x474130832d014e 0x27dc0b481a5057e) (w 0x3940b1816703d2 0x3dc07c800500e6 0x180422a4005803a 0x202409c801f03ea))) (q (q (w 0x4f4068806d00e6 0x202413087d103da 0x3dc0d4816902fa 0x7e0398005003a) (w 0x7e00f81a513ed 0x45c52e843100b9 0x99415081f50246 0x1574408880912b2)) (q (w 0x1cc002801d01ee 0x121c0b7405d803e 0x189c51e853b0efa 0x10d416e873316de) (w 0x1d64408871d045e 0x1740be81a50aba 0x7407b801f04ce 0x202417b401f800a)))) (q (q (q (w 0x1760d3814900e6 0x1c6c37a843f0d7d 0x16ea072cb5b0e52 0x3e65b78395087e) (w 0x1b0c3be822f02dd 0x14ec24380f90c3a 0x1ccc5b78749165a 0x58e133841501ca)) (q (w 0x2200fc05d003d 0x10d202ec3d913fa 0x105413380e502c6 0x2db421a872681cb) (w 0x180420a805d01ca 0x52c4fd8259129a 0x6bc4f08411035a 0x104a072c28904ce))) (q (q (w 0x41c3d5894f1382 0x10e421f871b0206 0x1ca439386f50d7e 0x25440341638746) (w 0x2d6c0be89550b6a 0x3fc12c8130812b 0x414209416781f6 0x187407c8749020e)) (q (w 0x2dbc15886250fee 0x58c04a894f16da 0xa2410180e50366 0x20440b3812104ce) (w 0x44c066409581ee 0x2ddc0a481af0366 0x3dc1338095027a 0x17421a40959022))))) (q (q (q (q (w 0x6cc0d789e10296 0x2c7c408871d0746 0x5f42d887a480bb 0x33407b805c819b) (w 0x63c004405d812a 0x182c11040e58296 0x2cc0ef8b1f051a 0x5ec40780ff04ba)) (q (w 0x334408813f01ca 0x1d340ef87ea81cb 0x121424383bf041a 0x2974143837b059a) (w 0x204439d837507b2 0x6c40bd80cd01a2 0x187c189874c81f3 0xc0c1e9848f07d2))) (q (q (w 0x48406f810301e2 0x96c31482950cb2 0x41405980f8820b 0x6cc06688110e76) (w 0x5ba07cc0e5035e 0x191c3be83e50132 0x26606d86230c4e 0xe2c1c886010e91)) (q (w 0x266068811b0132 0x34641684f10c3d 0x48411780b30131 0x2d6c29d80d101e2) (w 0x6cc07c8b6d16de 0x3940d881af02f6 0x17406688110e76 0x1400f80f7012a)))) (q (q (q (w 0x7e2ae801d803a 0x17627285a90e51 0x25627480a307ad 0x217413f803d03e5) (w 0xa5440a80950992 0x13240f9403d88b6 0xf843f9815c8133 0x19603287508147)) (q (w 0x1c12066c0dd008d 0x221a02ec05d09ca 0x61c44540d181ea 0x1d6c263836081bb) (w 0x43c03e833f03d6 0xac02b826d0fbe 0x18142ec8633015a 0x17a42e582110bbe))) (q (q (w 0xeec0ef808f0bda 0x6340fe82f50156 0x35410e815704ce 0x18441e782dd01ae) (w 0x191c29c86290bca 0xf8414e80a30ca2 0x2cc52d82430eb2 0x1bac38e822d0716)) (q (w 0x2841e680cb0016 0xef400c88288017 0x5fc1b184250646 0x222c0ff834f030e) (w 0x1d5200cc0a10eb6 0x5a015c753070a 0xd3c02584e915ea 0x1c2c12a83a880af))))))) (q (q (q (q (q (q (w 0x5dc2ae81d50ea2 0x1d4c02b875501a2 0xd3c025842b0646 0x6418580a10166) (w 0xf34065800b01ba 0xc2c050834f0096 0x2e375871d045a 0x2e00583ef0e75)) (q (w 0x66164831d074d 0x193c02386110d95 0xf8411a80a30ca2 0x297437587510eb2) (w 0xc8c0c3839d1116 0xe2c059834f0096 0x6fa02bc0a10e76 0x28406580750042))) (q (q (w 0x8442183688043 0x284065802300ea 0xf84327802a8043 0x2cc1a7804b14ba) (w 0x344445873b0716 0x49c096802102fe 0x2c05080cb00ae 0xc9c004400b87de)) (q (w 0x8600580c30142 0x1bc0c3839d02b1 0x31400c832f009a 0x6600580210142) (w 0x30c00c83250011 0x26bc005c0a10016 0x2c35b401980f2 0x28400c8101060e)))) (q (q (q (w 0xbac0c3839c8033 0x28400c83a7058e 0x2c35b802307da 0x6645f80368017) (w 0x32a010c0bb04e1 0x1c543880d134e 0x20040d781830ba2 0x20f41bf402b80f2)) (q (w 0x60c54387c1008a 0x2a40e1873a806f 0x47c08e899f0042 0x6a40d6813f13fe) (w 0x2c7c146860b006e 0x80410487590056 0x1bac04f813d047e 0xa9c1118a070256))) (q (q (w 0x1cea015c1d10e16 0xe5c10f80bb0676 0x2dc202bc267054e 0x42453284cf092a) (w 0x96c305805710f6 0x200409f8b1f051a 0x1bac15f82a70352 0x1c2c0e8802b0256)) (q (w 0x299416d814c80af 0xe743a8406f8212 0x96c12784ef03ce 0x87c30486110fae) (w 0x20f409f806f10f6 0xc54387c1008a 0x1d4c02b81690306 0xafc133870b054e))))) (q (q (q (q (w 0xe04f81d10056 0xc2c41381fb0e75 0x87c4cf84e30176 0x4fc397805f023a) (w 0xdc0d48801035a 0xa34320860b013e 0x4ac09686eb008e 0x1d54274870b054e)) (q (w 0x122015c7530006 0x14c3a2866704fa 0x12c03c80270e16 0x2ba42594037869e) (w 0x6c40d981690da6 0x2ec10f813f035e 0x1af440a80370e76 0xa5432f860b0baa))) (q (q (w 0xe14146825b0472 0x49c37d875b16ca 0x12c03c812b0dd6 0x1d4c3aa84e9069e) (w 0x13a41288382806f 0xc01587550ffe 0x1cec08880bb0e16 0x12c09586eb0ea6)) (q (w 0x5843fa4045869e 0x834146883d0c16 0xc0f3875509d2 0x11419d80270e16) (w 0xd3c02580790ea6 0xf7423d8980808b 0x1d140ba8103099e 0x6fc04182f11002)))) (q (q (q (w 0x1d6c01b800303a2 0x4ac0938079008a 0x18044a68120806f 0x27843a28103008b) (w 0xc0e881bf0106 0x12601b812b024e 0x27840b480450311 0x28740314045835a)) (q (w 0x6cc15d81a30da6 0x40c0c440538eb6 0x14c0d6804502d2 0x12417f87550ea6) (w 0x11601b812d0eb6 0x40c1f583890825 0xaec0b4817b0312 0x1140d781b10392))) (q (q (w 0x1d6c02480370112 0xa9c0d9894a808b 0x114029c70b0056 0x1b6c3a980490eaa) (w 0x1d6c01b872f025a 0x1b6c0298752808b 0x12601b872f025a 0x87c166813f1465)) (q (w 0x182c2438751066a 0xa343d084330c82 0x2c7c36d8753008e 0xb7c4a040538e5e) (w 0x5a40ba80050ea2 0x18c30080130342 0x22439d80bb00a6 0x1d5417f8b650092)))))) (q (q (q (q (q (w 0x1b6c09586eb0ea6 0xdc3978b1f025a 0x2408e805f0eb6 0x4e022806d00e6) (w 0x1fac0f78a651539 0x75c0d080a7000a 0x20c04487450c02 0x24009800303a2)) (q (w 0x1140368073023a 0x202009c0370eb6 0x4d402885c700c2 0x267c05a84cd02a6) (w 0xe0c0148ab903c2 0x1e8c305868b03ee 0xa3411c8059027a 0x6cc0e481c5008e))) (q (q (w 0xac153875505fe 0x4c046870b0006 0x1b6c01b8b1f0e5e 0x4ac09686fb0dd6) (w 0x4f2009c753024e 0x297c0e4802987be 0xc009887b0446 0x22542e3402b811a)) (q (w 0x5ac2ae81350ea2 0xeac127803b01c2 0x89c01582bf04ce 0x11c437586db0462) (w 0x1bec095812d10f6 0x19040098223024e 0x13a412d85d5008e 0xa9c3a980030eaa)))) (q (q (q (w 0xae046870b03ce 0xa45538b3f0d25 0x222c0f3802b0fc2 0x13a412d85d510f6) (w 0x1c2c00182a70eaa 0x88c3a9808d14be 0x1f4c11040298026 0x37c127883d02d2)) (q (w 0x96c1d5860b0baa 0x79c3aa84e9051a 0x1d4c385800304e6 0x49c37d80290eb6) (w 0x20fa015c7e10096 0x26401e8169143a 0x7443a887af0eaa 0x24341d98a9d000a))) (q (q (w 0x1d4c01582490112 0x1bec014875b0446 0x89c118887b024e 0x12c009812b0dd6) (w 0x4c43d888b0fc2 0x4c445887a8057 0x78410b87ba806f 0x2d9417f81b30da6)) (q (w 0xb4440982bf0eaa 0x4f43a882df0506 0x22448680050e76 0x4b4014875b0446) (w 0xac278834f0026 0xeb2002c0370ea6 0xb7c40a81b90916 0x252c3d086bd0ea2))))) (q (q (q (q (w 0x2d9417f855d052a 0xc15382bd0eaa 0x13c401b80050e16 0x1d6c3a9802b069e) (w 0x49c37d887b0052 0x1bac118812d0db6 0x1802002c0130256 0x40c27082af0716)) (q (w 0x1d4c0318213042e 0xabc300402b8e5e 0xe2c1c887450206 0x1cbc168802b019a) (w 0x7ca015c75309de 0x12c532816916ca 0x13bc015834f1002 0x7243a9855d0ea2))) (q (q (w 0xa7c044873b0176 0x49c009887b154e 0x1409c8029026e 0x21ec445812b0dd6) (w 0x32425140058026 0xe8c1dc8ad08027 0x13a40748095086a 0xae13782dc8053)) (q (w 0xb740d982670135 0x1c7201bc22f01b6 0xdaa01ec75b0222 0xbda022c32305ae) (w 0x1260be8b771422 0x992029c1370955 0xac3884057816e 0xae3b687230ed6)))) (q (q (q (w 0x2a7455f82d300ad 0x15e4f08a9b02fa 0x184c260809d0b05 0x147402b817d1146) (w 0x12c1a78a65093a 0x286c096808d03a2 0x7c0f7404b8272 0x12030c137004e)) (q (w 0x744025806100ae 0x2a6c064404b9436 0x2340e8804b0572 0x741ce404b9436) (w 0x2a6c01382470026 0x8fc0ba823c8027 0x12c54e88130026 0x7440958a1b011a))) (q (q (w 0x12e0138a1a8027 0x15e02581111435 0x5e4024815b040d 0x4c00281e912c2) (w 0x286c025810300ae 0x12e1ce805700c6 0x7a425480730061 0x12c0028031811a)) (q (w 0x83a009ca1b0026 0x4c408404b8af2 0xd6c03d80da8027 0xa5c31f83130002) (w 0x15e009825b0c52 0xd6c21180150ca5 0x11a00ac30d07fe 0x4c12d40478026)))))))) (q (q (q (q (q (q (q (w 0x12e02584d080c3 0xf92031c0fd0ff9 0x1b6009831f0432 0xfda037c0130415) (w 0x714029407582ca 0x1ee00980da80a7 0x7c203ec013043d 0x4c10d40818026)) (q (w 0x22600982208107 0x832047c0130f3d 0x4c11b40958026 0x27600982388133) (w 0xa5204fc0130519 0x4c14b40a18026 0x29e00982988147 0x1f8a054c0130569))) (q (q (w 0x4c1d140ab8026 0x30e009840c815b 0xf8a062c013077d 0x4c20240c98026) (w 0x5e00980168197 0x76a02dc01300b5 0x4c21940d18026 0x35e009843481ab)) (q (w 0x16206dc0130219 0x4c00040598026 0xce00980328003 0x33206ec01305b9) (w 0x4c12240cd8026 0x39e00980e681cb 0x82074c01302e1 0x4c01440218026)))) (q (q (q (w 0xde00980368053 0xaa027c013009d 0x13cc06a40138026 0x3562e8896e8057) (w 0x12207bca0f082d 0x9c00e40f98a16 0x4040388b48803b 0x40609b814c80e3)) (q (w 0x2b404081c11649 0x772082c0610c52 0x2d0c004408b8116 0x1e44051410780e2) (w 0xd9444d40a394ee 0x43e18b8930821b 0xee127803b033d 0xec2088cadb020d))) (q (q (w 0x11a080c1830202 0x44e27982d10ade 0x94a08dc4690a41 0x37208ec7b50842) (w 0x5a08fc5cf0f8a 0x15943a84135845a 0x1741d5413989d6 0x3600687708293)) (q (w 0x2aa0a5c62900c1 0xf417140ab84de 0x1d1454984070ca2 0x56622486fa82a7) (w 0x1d9a033c2ab00cd 0xf2a0adc76109de 0x27431188cd00ce 0xa20b0c0a10fae))))) (q (q (q (q (w 0x1d543ad875304de 0x58e58280e68053 0x263a0b2c26d023d 0x2d54165818b0782) (w 0x58a04dc3af0136 0x59e1358269037a 0x44611986b50221 0x83c01685350279)) (q (w 0x59e0b380dc805b 0x320b5c16b049d 0xda0b8c4cb045e 0x52e38987070296) (w 0x4763f3878d0239 0x79c247822f02cd 0x182c04e86230ebe 0xce40684167813e))) (q (q (w 0x1ab4581824b0962 0x9a413585cb0d0e 0x28a0b9c09f012e 0x5c0b9815702a2) (w 0x202051c45b01ae 0x3d41b4415783ca 0x2043bf815c82ef 0x172c35683a48103)) (q (w 0x1f1c17d867882bb 0x236c086417989a6 0xcec26981110466 0x6f403d410d8646) (w 0x5843b441118456 0x20a4482859a82ff 0x148429285390716 0x1cbc27687548303)))) (q (q (q (w 0x2be21f80ae830f 0x6261b5896b12c9 0x1ae1c0806b05e1 0x1160f780790089) (w 0x62e03c8a910c0d 0x63e191855f04f6 0x12f446083490c0d 0xc8c0c541918646)) (q (w 0x63c022856504f6 0x24b44dc8106808b 0x644103832300f2 0x1f4a022c12d008a) (w 0x1c2c43d899f0fc2 0x1312083c0610c22 0x157c309873b02be 0x4bc32f8169020e))) (q (q (w 0x54a083c70b008e 0x29743ac887b0176 0x2a3c09c855d0e76 0x1d541a782a9020e) (w 0x1543a2812b0dd6 0x143858127008a 0x14442f807e808b 0x50402c80cf0a7a)) (q (w 0x1d443bc80c31552 0x1cec05a80b90aca 0x21ec04c8095133e 0x1e8c38581e70eb2) (w 0x1ac40308611008e 0x22ec0f04051813a 0x2241a9885f0616 0x1cec01580bb05a2)))))) (q (q (q (q (q (w 0x157410387510abe 0x1b6c09586eb00a2 0x79c09386fb025a 0x184402386410e16) (w 0x1cbc04e868b00c2 0x4b417f81870eaa 0x30a015c005008a 0x1d443ac833b14ba)) (q (w 0xe7443d812b0eaa 0x211a015c02b1116 0x2d5450a81850032 0x10c0e882930bde) (w 0x285403c81848033 0xb1415d82931126 0x81c01c83e71496 0x10408484d30032))) (q (q (w 0x100c17985028033 0x1e40df403980e2 0x1adc4e38025008b 0x2ac406840518646) (w 0x27c04b85250716 0xc096801880b3 0x29401c8a5c8033 0x1c2c3ad8273011e)) (q (w 0x31203fc7590df6 0x297406c802108de 0x184403f833b0e76 0x1bac02380610c9e) (w 0x14203fc7590ea2 0x1c2c28f87450072 0x362028c75b0df6 0x36c307846b0c9e)))) (q (q (q (w 0x14419d873b0042 0x21ec03f8045027e 0x1463a886eb0eb2 0x5341ee80250b2d) (w 0x14c022823f0f02 0x4ac1a780510fc2 0x11609380190006 0x14ec4cf811b02dd)) (q (w 0xb4406c405183ce 0x21ec028833b0e76 0x1d4409586eb0eb2 0x11c327872f0eb6) (w 0x27435880610c22 0x1143b9809f012e 0x1f4a029c0190e16 0x2ec089808900be))) (q (q (w 0x157c262873b0616 0x81c0f3824f02d2 0x18442ea80531116 0x114397877300c2) (w 0x1d4400c875b04e6 0x4ac37580030e16 0x10a00cc1270df6 0xe00189291586)) (q (w 0x1cec14d878907a9 0xe743ac887b0aca 0x64001875b0aba 0xe015812b0dd6) (w 0x21a00cc1e70301 0x1c72015c4591656 0x4fc3d640438006 0x123c30881b30f6a))))) (q (q (q (q (w 0x1c2c54781e700c2 0x6cc0d740458086 0x18444cf8017027e 0x1143ac405380c2) (w 0x1d540e086da808b 0x8bc247805300d2 0x114021870b0e6a 0x2b9c08e40458eb2)) (q (w 0x1c2c0f380539572 0x8bc01b86230fce 0x1d64022804300f2 0x26c0d2812080bf) (w 0x214c03fc12f01be 0x514001870516ba 0x12c0f786ef02d2 0x17c0a58087840e))) (q (q (w 0x1dcc04e408f808a 0x21c04ac0370c46 0x1fa043c04500be 0x23c04388530a02) (w 0x5a40f7805f0096 0x81c02286ef028a 0x6dc134815c808b 0x123c06b86b1037a)) (q (w 0x1de402fc22f013a 0x1c2c02285850eaa 0x150203fca8f0086 0x188c00b83f70382) (w 0x4a40824087813a 0x19dc091870104da 0x1dac021870b010e 0x25ca03fc07f1682)))) (q (q (q (w 0x15401a408782f2 0x1c2c3a286db0df6 0x10c06e84390c4a 0x55413383e70896) (w 0x21c07a837d110a 0x129c1a7810d01d6 0x116022807f09a6 0x1fc02280950085)) (q (w 0x5a40cb40458eb2 0x1fe1918a790312 0x20fc02a80351389 0x1c2c25381230df6) (w 0x11b404040358e8a 0xd437584a50042 0x1f8419d873b00fe 0x1df43b984f300a2))) (q (q (w 0x35c3f3878d07fa 0x9bc31186250c4e 0x1c2c3a8875b09ae 0xd60228043045e) (w 0x1d62022c1230e01 0x4a43724035806a 0x1b5409f807d0176 0x5c0d981c1035e)) (q (w 0xd32028c0610c22 0x19c37580ad0246 0xa3c02d4067845a 0x1c2c03380030536) (w 0x188c30885d50086 0x222c253809d00c2 0x2a3c01a855f0e76 0x70403486d480cf))))))) (q (q (q (q (q (q (w 0x1d6a028c01700a2 0x67203ec71d02c2 0x2baa03fc34f10e6 0x1d1403c83230072) (w 0xd4033820700fe 0x219c09189988073 0xe44057871d0df6 0x1c2c0f3875b0072)) (q (w 0x1fc001855f0e76 0x222c0338035040e 0x74c0354039806a 0x99c2a78a4a80d7) (w 0x2d5412781cd10c2 0x134c37788cb02d2 0x1842ea807d11ca 0x1dcc0f38207094e))) (q (q (w 0x19c01a80030e16 0x1dcc03e40818072 0xc040804b0e16 0x19c1038039094e) (w 0x29e201ac0351116 0x24b403c800901fa 0x3ba01cc0710646 0x904307404b8e82)) (q (w 0x3b43fe80b31572 0xf6452e804b0012 0x592033c1ab0246 0x19c3ac86fb00aa) (w 0xd438580390e3a 0xe601a85650006 0x1d5436d81c1002d 0x61c001871d0ff6)))) (q (q (q (w 0x13a02ac039024a 0xc38582bd0c46 0xe402a818700cf 0x9a40a881628073) (w 0x35c00b899f04d6 0x1560f380610c22 0x17f407381331581 0x231203ec5c70bee)) (q (w 0xff43a282d90056 0x1cec22488d7089a 0xdc2b2802d0c46 0x135c1e880aa8057) (w 0xac2b2873b0eb6 0x1f2015c22f03ce 0x1d401d80bf017a 0x1bec3f3878d04da))) (q (q (w 0xdc2b286230e76 0x8bc0f38467094e 0x3c048807c805b 0x1e344cf8ab90076) (w 0x37408f86230fce 0x8bc015802d00ba 0xc01a8467094e 0x10c38581e70072)) (q (w 0xe7401a400f8eb2 0x157401a400f801e 0x116c0c0400f801e 0x20ac13684290f92) (w 0x3cc01283ab0d6e 0x18c3fe800901be 0xec409f80890166 0xc207871d00e2))))) (q (q (q (q (w 0x27c04b80610c22 0xd3c0f3800f0f5e 0xfc4161402580f2 0x4bc06f87fd0046) (w 0x942a9816902da 0x9600787af00f2 0x6604f80970031 0x13a015c1670ec1)) (q (w 0xac22d80190892 0x1ebc04e86230ea6 0xc007870b0e3a 0xde4112824c805b) (w 0x64224815900b6 0xb42b4875505be 0x27431180030e3a 0x1ebc04f809703ce))) (q (q (w 0x663858585001e 0x24c0db82690e85 0x2ae400b80d70286 0x4440308611133e) (w 0x1cbc087809d0c46 0x116c29287fb0eaa 0x27c04b87530056 0x79c3d780a1102a)) (q (w 0x1d14586885a8057 0x1c7401587530ea2 0x25c00180250032 0x79c00787af013e) (w 0x3cc0a440198e16 0x10ba012c00301be 0xc6c292830b0872 0x2d943ad82df0b16)))) (q (q (q (w 0x25c00180250e3a 0x1ebc0508815013e 0x6438581e7001e 0x4642dc80b0804b) (w 0xfc0d788431372 0x4fc06382e1009a 0x8c04482c30202 0x1ff409181250166)) (q (w 0x93c06f826700ba 0x154c0b4816d025e 0x1754308800300f2 0x79c00787af00c2) (w 0x8e01280190e16 0x8c38e814702fd 0xc3858019004a 0x3c3d780a1102a))) (q (q (w 0x188c06e87588033 0x14412b4023813a 0x10c00c80030732 0x157400c40258e22) (w 0x9b40224025804a 0x15411780230cee 0x942ae802b88ce 0x1d4a00cc0430032)) (q (w 0x48c025402589d2 0x3c0128754805b 0x9644580198032 0x70436e848900bd) (w 0x4940274035891e 0x1ebc04e8623006a 0xc00c870b001e 0x1d542c280430eb2)))))) (q (q (q (q (q (w 0xe7201ac019073a 0x9401a40378032 0xf2c544805e804b 0x4c00c8171001a) (w 0x3c3d7809d0c46 0x9438e80030e16 0xa2006c0370006 0x3c012870b0032)) (q (w 0x36021800d0ad2 0x4e09f81b312dd 0x6600787b5091e 0x1d8422d82c10145) (w 0x8c13580190ece 0x10c020858509ea 0x205423f80610c22 0x79c04f80970142))) (q (q (w 0xac006800f0e16 0x5b200cc70b0086 0x1c03880ef12fe 0x10400788010306) (w 0x14a003c079001a 0x1e411781e70fce 0x2cf40918006804b 0x188c03d83f70366)) (q (w 0x56c3ae822f004a 0x64385800f0086 0x60c016805a800f 0x188c03d81b31002) (w 0x1040018565004a 0x2c7c117800f001a 0x3c021870b000e 0xab2003c7590032)))) (q (q (q (w 0x1dbc4b981770396 0x6b434981b10aa6 0x1040078079150a 0x66006833b073a) (w 0x25bc09f8021051d 0x18424786110366 0xcec39d8041001e 0x1d64021800d000e)) (q (w 0xe7400c875d00ce 0xa02003c007001e 0x534041814f03c6 0x6344b780d5027e) (w 0x3c06b80170366 0xc38280410b0a 0x222c0308611001a 0x1c09186e5045a))) (q (q (w 0x157408580030e0a 0x239c2494019800e 0x39453b814f05da 0x25bc06a813f029a) (w 0x5c13b82750366 0x15a402084f501ae 0x1c3400187050e1e 0x3c445809f08fe)) (q (w 0x1b52010c00d000e 0x9dc09480ad036a 0x8411682c10dca 0x11fc04b888b0a9a) (w 0x13d4007870d013e 0x1c1400385690b0a 0x64379800d0006 0xb0200cc0070aba))))) (q (q (q (q (w 0x4c00b402182d6 0x1844020800f133e 0x1d4a009c00d00c2 0x5cc0104025801e) (w 0x11fc03085d508b6 0x25c0f380a1102a 0x222010c22b013e 0x4fc2e0873d017e)) (q (w 0x6d4070896f0b92 0xde42e7803b0366 0x1b7409186fd1056 0x3c01086ed0252) (w 0x15a4020858509ea 0x79c03085d50c22 0x8b4112800d000e 0x10c01280130456))) (q (q (w 0x1574003888b0032 0x3c0324013800e 0x157400340138026 0x9bc3ad40078026) (w 0xc385871d0046 0x843b14003800e 0x5a45328b708027 0x4c46682a30366)) (q (w 0xf2c05180548027 0x28440a809d0c46 0x79c021817f0026 0x1c00684f50e16) (w 0x1940018569001e 0x222c001400d801e 0xe0078065001a 0xfe4316400d8aca)))) (q (q (q (w 0x2ac3468157067a 0xec3ac853b0c3a 0x1e341fe87f70b9e 0x7543118625017e) (w 0x1fe413781e70796 0x1c3ad800d0e76 0xc1ce870b0086 0x22001c0030aba)) (q (w 0xc8c0c482b300ee 0x81c001817d0b4a 0x1e0018323145a 0x99416a81f50c01) (w 0xa006c00312b2 0x5f4001400f810a 0x6605b80028027 0xa010c1030005))) (q (q (w 0x3c4001402381fe 0xa607d8002804b 0xa015c25f0005 0x5d4001402d84c6) (w 0xde0bd8002806b 0xa01cc2850005 0xbc001403b84b2 0xfe4c28002805f)) (q (w 0xa020c2d50005 0x2844001404392f2 0x12e5368002808b 0xa026cb230005) (w 0x324001404f937a 0x14e20c800280a3 0xa02ac9610005 0x3dc001405b929e))))))))) (q (q (q (q (q (q (w 0x17e446800280bb 0xa030cb770005 0xcc400140638822 0x1d61b3800280cf) (w 0xa03dc0f90005 0x115c001407d888e 0x20e2d280028103 0xa042c1e90005)) (q (w 0x256400140878952 0x23e4f180028113 0xa048c1150005 0x740014027804e) (w 0x24e1578002803b 0xa00fc01f0005 0xf4001408d811a 0x1260248002807b))) (q (q (w 0x42001c0310005 0x6840334011808a 0x724216808f0032 0xdc01a807d027a) (w 0xde0e6842c8063 0x1fec38e806501ad 0x2dec58a408f800a 0x1dc008409580ee)) (q (w 0x4601780890012 0x10a017c8710085 0x106103802f0082 0x77c16787e715f1) (w 0x144015803f0c46 0xbe43ac403f845e 0x14601381ee8087 0x51404080730091)))) (q (q (q (w 0xf643d7801680ef 0x6c21b80370366 0x19c0078019027a 0x114018800b0e3a) (w 0x1e403880110ffa 0x144010807708c2 0x24421b86ea8017 0x23c325826701b2)) (q (w 0x1dc013873b013e 0xb44008c75900a2 0x2c3ae87510e5e 0x8403b80270e76) (w 0xfc01e400b80a2 0x38a00cc585009a 0x21c173871d0a52 0x21ec00c875b107e))) (q (q (w 0x624349830b0e8a 0x2c01380790eb2 0x230c0d9802501be 0x4c02880770052) (w 0x109c19585a28033 0x3c069813d09b6 0x5a007c04d0056 0x21c38e87fb0ee6)) (q (w 0x240398061001e 0x230c0d98019005e 0x4c0a280770052 0x1682007c00b00a2) (w 0x181c4e5832f068a 0xa9403c8a63004e 0x1e4540809514c6 0x140214017804e))))) (q (q (q (q (w 0x2a0404a81b300ca 0x2c01380790106 0x4a43754019801e 0x15c32786db01b2) (w 0x1c743fd82d1008e 0x1d143ac87530e5e 0x9c39d808d0ea2 0x3c00c875d0016)) (q (w 0xb9c01280108017 0x1cbc047875b05a2 0x1d740058751000a 0x9c39d800f0032) (w 0x139c451851c8017 0x4f42cc811708a2 0x7d402e805f0862 0x22410383c500d2))) (q (q (w 0x1dc024805b00aa 0x8400580270026 0x99c03786ea801f 0x26004804b0182) (w 0x6c37581b30269 0x1438e8009086e 0x1c400387fd00ca 0xe2c03640058042)) (q (w 0x24c0b480590c02 0x1d4c010800d05be 0x1d4439d872f05a2 0x1dcc01380470c9e) (w 0x14007800b1116 0x1241bb8a46800b 0x9c03c80830ffa 0x141c00181dc800f)))) (q (q (q (w 0x4c10384bf0d32 0x5a001c06300c2 0x22c4b940098046 0x184031807f141e) (w 0x36046807900f6 0x342a9803b0011 0x2600380830016 0x1ac03d800312e5)) (q (w 0x20fc0658a8f00ca 0x9c39d82070012 0x37c04180790e8a 0x222c0028007004a) (w 0x3a400a40038016 0x2fc05d80bd05de 0x405386410cbe 0x1d4c02382df019a))) (q (q (w 0x1d1402083910152 0x1d4439782d10ee6 0x1cec00280031116 0x60058569004e) (w 0xe0cc84810351 0x99c3ac80dd0065 0x2c7c06b4005805a 0x2003c71d045e)) (q (w 0x15740004009873a 0x3600e839c8017 0x66a007c001006a 0x2400f81c50072) (w 0x9c000800f1566 0x4ec00e807c8013 0xb2004c0010012 0x14a008c0790f0a)))))) (q (q (q (w 0x7c03a80850006 0xe000800f004e 0x1ccc04e86230009 0x4403a80090006) (w 0x40078027003e 0x32001c001073a 0xe00080030276 0x8c00080350261)) (q (w 0xc00680058052 0xe000855d0002 0x2c09b884f009d 0x7a004c0030276) (w 0x1a006c02704f2 0x44006802d04ce 0x9c00f80350eb2 0x7c002800b0012))) (w 0xe7400180270002 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h48 h59 h61 h79 h80 h91 h95 h97 h111 h112 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2457737 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1316 82),Z2252,Z3528⟩,⟨(R Z377 u16 16),Z1525,(R u123 Z2635 123),Z3809⟩,⟨(R u79 Z659 79),(R u98 Z1837 98),Z2884,Z3959⟩,⟨Z1069,Z2047,Z3112,Z1069⟩⟩,⟨⟨(R u65 Z128 65),(R (R u27 Z1367 27) u59 59),(R Z2301 u61 61),Z3613⟩,⟨(R u65 Z447 65),Z1552,(R Z2696 u114 114),Z3840⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1886,(R (R Z2934 u59 59) u61 61),Z4074⟩,⟨Z1126,Z2103,(R (R Z3227 u125 125) u128 128),Z1126⟩⟩,⟨⟨(R u65 Z227 65),Z1439,Z2361,Z3686⟩,⟨(R u79 Z539 79),(R u34 Z1719 34),(R Z2749 u119 119),Z3875⟩,⟨(R u27 Z926 27),(R u98 Z1932 98),(R Z2989 u50 50),Z4122⟩,⟨Z1202,(R u98 Z2151 98),Z3317,Z1202⟩⟩,⟨⟨Z304,(R (R Z1496 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3756⟩,⟨Z624,Z1789,Z2795,Z3916⟩,⟨(R u82 Z1008 82),Z1991,(R u127 (R u123 Z3055 123) 127),Z4156⟩,⟨(R u27 Z1236 27),(R Z2193 u59 59),Z3436,(R u27 Z1236 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1328 82),Z2265,Z3574⟩,⟨(R u80 Z388 80),Z1532,Z2652,Z3823⟩,⟨Z669,Z1850,Z2904,Z4054⟩,⟨(R u18 Z1081 18),(R Z2063 u112 112),Z3195,(R u18 Z1081 18)⟩⟩,⟨⟨Z146,(R u27 Z1398 27),Z2311,Z3619⟩,⟨Z455,Z1606,Z2701,Z3847⟩,⟨(R u80 (R u79 Z808 79) 80),Z1898,(R u123 Z2941 123),Z4078⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R Z2114 u97 97),(R u63 Z3235 63),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1447,Z2365,Z3718⟩,⟨(R u79 Z556 79),(R u98 Z1739 98),Z2755,Z3881⟩,⟨(R u87 Z950 87),(R u98 Z1943 98),Z2997,Z4128⟩,⟨(R u87 Z1213 87),(R u98 Z2160 98),Z3327,(R u87 Z1213 87)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z1501,Z2598,Z3786⟩,⟨Z637,(R Z1795 u97 97),(R u63 Z2808 63),Z3930⟩,⟨Z1023,(R (R Z2009 u111 111) u119 119),Z3071,Z4161⟩,⟨Z1254,(R u123 Z2206 123),Z3488,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1337,Z2278,Z3579⟩,⟨(R u1 Z417 1),Z1536,(R Z2671 u50 50),Z3829⟩,⟨(R Z695 u16 16),Z1860,(R (R Z2909 u119 119) u128 128),Z4061⟩,⟨(R u82 Z1103 82),Z2076,(R Z3201 u61 61),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u27 Z1402 27),(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨(R Z509 u66 66),(R Z1630 u16 16),(R Z2722 u61 61),Z3858⟩,⟨(R (R u80 Z829 80) u112 112),(R Z1904 u97 97),(R u123 Z2952 123),Z4108⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u34 Z2119 34),(R u63 Z3246 63),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨Z249,(R Z1470 u61 61),(R Z2381 u112 112),Z3724⟩,⟨Z585,Z1763,(R Z2779 u50 50),Z3885⟩,⟨(R u18 Z971 18),Z1969,Z3010,(R (R Z4135 u48 48) u112 112)⟩,⟨(R u87 Z1217 87),Z2174,Z3335,(R u87 Z1217 87)⟩⟩,⟨⟨(R u87 Z342 87),Z1507,Z2610,Z3792⟩,⟨(R u79 Z647 79),(R u34 Z1811 34),(R u63 Z2820 63),Z3939⟩,⟨(R (R Z1044 u17 17) u23 23),Z2017,(R Z3093 u59 59),Z4167⟩,⟨Z1280,(R u123 Z2216 123),Z3495,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u27 Z1355 27),Z2294,Z3594⟩,⟨(R u65 Z437 65),Z1545,Z2680,Z3833⟩,⟨Z722,(R Z1874 u33 33),Z2921,Z4068⟩,⟨(R u82 Z1113 82),Z2091,Z3223,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1433,Z2329,Z3680⟩,⟨(R u27 Z520 27),(R u80 Z1644 80),Z2736,Z3866⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),Z2965,Z4113⟩,⟨Z1198,(R u34 Z2134 34),(R u63 Z3268 63),Z1198⟩⟩,⟨⟨(R Z295 u66 66),Z1481,Z2488,Z3735⟩,⟨(R u80 Z597 80),Z1778,Z2787,Z3908⟩,⟨(R u82 Z997 82),Z1983,(R Z3017 u114 114),(R (R Z4139 u48 48) u112 112)⟩,⟨Z1226,Z2183,Z3352,Z1226⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z1515,(R Z2620 u59 59),Z3803⟩,⟨Z654,(R u98 Z1827 98),Z2880,Z3951⟩,⟨Z1058,Z2040,(R u123 Z3101 123),Z1058⟩,⟨(R u18 Z1297 18),Z2231,Z3517,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1319 82),Z2253,Z3546⟩,⟨(R Z378 u16 16),Z1527,(R u123 Z2640 123),Z3810⟩,⟨(R u79 Z660 79),(R u98 Z1839 98),Z2897,Z3960⟩,⟨(R Z1074 u81 81),Z2053,(R Z3123 u128 128),(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1394,(R Z2302 u61 61),Z3614⟩,⟨(R u65 Z449 65),(R u63 Z1557 63),(R Z2697 u114 114),Z3841⟩,⟨(R u80 (R u79 Z804 79) 80),Z1892,(R (R Z2935 u59 59) u61 61),Z4075⟩,⟨(R u87 Z1156 87),Z2106,(R Z3228 u125 125),(R u87 Z1156 87)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1443 u91 91),Z2362,Z3691⟩,⟨(R u79 Z543 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2750 u119 119) u125 125),Z3876⟩,⟨(R u27 Z937 27),(R u98 Z1936 98),(R Z2990 u50 50),Z4123⟩,⟨(R Z1204 u23 23),(R u98 Z2152 98),Z3318,(R Z1204 u23 23)⟩⟩,⟨⟨Z307,(R (R Z1497 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3763⟩,⟨Z626,Z1790,(R Z2802 u114 114),Z3917⟩,⟨(R u82 Z1009 82),Z1997,(R u127 (R u123 Z3056 123) 127),Z4157⟩,⟨(R u27 Z1239 27),(R Z2195 u59 59),Z3437,(R u27 Z1239 27)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1329 82),Z2269,Z3575⟩,⟨(R u80 Z399 80),Z1533,Z2653,Z3826⟩,⟨Z671,Z1852,(R (R Z2906 u119 119) u128 128),(R (R Z4056 u48 48) u112 112)⟩,⟨(R u18 Z1082 18),Z2064,(R Z3198 u61 61),(R u18 Z1082 18)⟩⟩,⟨⟨(R Z164 u2 2),(R u27 Z1399 27),Z2320,Z3620⟩,⟨Z459,Z1617,Z2704,Z3848⟩,⟨(R u80 (R u79 Z809 79) 80),(R Z1900 u97 97),(R u123 Z2942 123),Z4103⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z2115 u97 97),(R u63 Z3236 63),(R (R u87 Z1178 87) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1452,Z2374,Z3719⟩,⟨(R Z562 u91 91),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2756,Z3882⟩,⟨(R u87 Z962 87),(R u98 Z1948 98),Z2998,Z4129⟩,⟨(R u87 Z1214 87),Z2166,Z3328,(R u87 Z1214 87)⟩⟩,⟨⟨(R u87 Z336 87),Z1502,Z2600,Z3787⟩,⟨Z638,(R Z1796 u97 97),(R u63 Z2811 63),(R (R Z3931 u48 48) u112 112)⟩,⟨Z1032,(R (R Z2010 u111 111) u119 119),Z3084,Z4163⟩,⟨(R Z1260 u17 17),(R u123 Z2210 123),Z3489,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u27 Z1342 27),Z2280,Z3589⟩,⟨(R u1 Z421 1),Z1539,(R Z2673 u50 50),Z3830⟩,⟨(R u80 Z701 80),Z1866,(R (R Z2910 u119 119) u128 128),Z4063⟩,⟨(R u82 Z1107 82),Z2080,Z3220,(R u82 Z1107 82)⟩⟩,⟨⟨Z194,(R u27 Z1403 27),(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨Z512,(R Z1631 u16 16),(R Z2724 u61 61),Z3859⟩,⟨(R u18 Z890 18),Z1905,(R u123 Z2953 123),Z4109⟩,⟨Z1182,(R u34 Z2122 34),(R u63 (R (R Z3247 u59 59) u61 61) 63),Z1182⟩⟩,⟨⟨Z250,(R Z1471 u61 61),(R u63 Z2394 63),Z3725⟩,⟨(R Z586 u16 16),Z1765,Z2781,Z3886⟩,⟨(R u18 Z974 18),Z1979,(R Z3013 u114 114),(R (R Z4136 u48 48) u112 112)⟩,⟨(R u87 Z1218 87),Z2177,Z3337,(R u87 Z1218 87)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z1510,(R Z2615 u59 59),Z3797⟩,⟨(R u79 Z648 79),(R u34 Z1813 34),(R u63 Z2823 63),Z3945⟩,⟨(R (R Z1046 u17 17) u23 23),Z2018,(R Z3094 u59 59),(R (R Z1046 u17 17) u23 23)⟩,⟨(R (R Z1282 u81 81) u91 91),(R Z2218 u111 111),Z3496,(R (R Z1282 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u27 Z1363 27) u59 59),(R Z2297 u61 61),Z3595⟩,⟨(R u65 Z441 65),Z1546,Z2690,Z3835⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z1875 u33 33),Z2922,Z4069⟩,⟨(R u82 Z1115 82),Z2096,(R (R Z3224 u125 125) u128 128),(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1436,Z2336,Z3682⟩,⟨(R u27 Z522 27),(R u80 Z1646 80),Z2745,Z3868⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),Z2966,(R (R Z4115 u48 48) u112 112)⟩,⟨Z1199,(R u34 Z2137 34),(R u63 Z3269 63),Z1199⟩⟩,⟨⟨(R Z298 u66 66),Z1490,Z2499,Z3737⟩,⟨(R u80 Z610 80),Z1779,Z2788,(R (R Z3909 u48 48) u112 112)⟩,⟨(R u82 Z998 82),Z1984,(R u127 (R u123 Z3045 123) 127),(R (R Z4140 u48 48) u112 112)⟩,⟨Z1227,Z2185,Z3397,Z1227⟩⟩,⟨⟨Z363,Z1516,(R u123 Z2629 123),Z3805⟩,⟨(R u79 Z656 79),(R u98 Z1828 98),Z2881,(R (R Z3952 u48 48) u112 112)⟩,⟨(R u87 Z1063 87),Z2041,(R u123 Z3105 123),(R u87 Z1063 87)⟩,⟨(R u18 Z1303 18),Z2233,Z3521,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),Z2257,Z3559⟩,⟨(R Z379 u16 16),Z1528,(R Z2643 u119 119),Z3813⟩,⟨Z663,(R u98 Z1840 98),Z2898,Z4050⟩,⟨Z1076,Z2056,Z3177,Z1076⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1395 27),Z2307,Z3615⟩,⟨(R u65 Z450 65),(R u63 (R u27 Z1560 27) 63),(R Z2699 u114 114),Z3842⟩,⟨(R u80 (R u79 Z805 79) 80),Z1893,(R (R Z2938 u59 59) u61 61),Z4076⟩,⟨(R u87 Z1158 87),Z2109,(R Z3229 u128 128),(R u87 Z1158 87)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1444 u91 91),Z2363,Z3706⟩,⟨(R u79 Z545 79),(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z3877⟩,⟨(R (R Z940 u17 17) u23 23),(R u98 Z1937 98),(R Z2991 u50 50),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u87 Z1210 87),(R u98 Z2154 98),Z3320,(R u87 Z1210 87)⟩⟩,⟨⟨Z330,(R (R Z1499 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3765⟩,⟨Z627,Z1791,(R Z2804 u114 114),Z3924⟩,⟨(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3061 123) 127),Z4158⟩,⟨(R u27 Z1247 27),(R Z2196 u59 59),Z3439,(R u27 Z1247 27)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1331 82),(R Z2271 u112 112),Z3577⟩,⟨Z402,Z1534,Z2655,Z3827⟩,⟨Z677,Z1854,(R (R Z2907 u119 119) u128 128),Z4059⟩,⟨(R u18 Z1087 18),Z2067,(R Z3199 u61 61),(R u18 Z1087 18)⟩⟩,⟨⟨(R Z188 u66 66),(R u27 Z1400 27),(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨(R Z484 u2 2),Z1628,Z2710,Z3849⟩,⟨(R u80 (R u79 Z811 79) 80),(R Z1901 u97 97),Z2946,Z4104⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R Z2116 u97 97),(R u63 Z3244 63),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1464,Z2375,Z3721⟩,⟨Z565,Z1746,Z2757,Z3883⟩,⟨(R (R Z967 u81 81) u91 91),(R u98 Z1950 98),Z3003,Z4131⟩,⟨(R u87 Z1215 87),Z2170,Z3331,(R u87 Z1215 87)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1503,Z2601,Z3789⟩,⟨(R u79 Z645 79),(R u34 Z1802 34),(R u63 Z2814 63),Z3934⟩,⟨Z1033,Z2011,Z3089,Z4164⟩,⟨Z1267,Z2211,Z3491,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u27 Z1343 27),Z2281,Z3591⟩,⟨(R u1 Z424 1),Z1541,Z2678,Z3831⟩,⟨(R u80 Z712 80),Z1867,Z2912,Z4064⟩,⟨(R u82 Z1108 82),Z2083,Z3221,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u27 Z1404 27),(R Z2327 u125 125),Z3670⟩,⟨(R u27 Z515 27),(R Z1632 u16 16),(R Z2726 u61 61),Z3860⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1906 34),(R u123 Z2954 123),Z4110⟩,⟨Z1196,(R u34 Z2125 34),(R u63 Z3265 63),Z1196⟩⟩,⟨⟨Z261,(R Z1473 u61 61),(R u63 Z2396 63),Z3726⟩,⟨(R Z588 u16 16),Z1766,Z2782,Z3902⟩,⟨(R u18 Z981 18),Z1981,(R Z3015 u114 114),(R (R Z4137 u48 48) u112 112)⟩,⟨Z1223,Z2179,Z3339,Z1223⟩⟩,⟨⟨(R u79 Z344 79),Z1512,(R Z2616 u59 59),Z3800⟩,⟨Z650,(R u34 Z1815 34),Z2859,Z3946⟩,⟨(R u87 Z1051 87),Z2021,(R Z3096 u59 59),(R u87 Z1051 87)⟩,⟨(R (R Z1285 u81 81) u91 91),Z2223,Z3498,(R (R Z1285 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u27 Z1364 27) u59 59),(R Z2299 u61 61),Z3596⟩,⟨(R u65 Z443 65),Z1547,Z2691,Z3837⟩,⟨(R u80 (R u79 Z752 79) 80),Z1880,Z2932,(R (R Z4070 u48 48) u112 112)⟩,⟨(R u82 Z1120 82),Z2097,(R (R Z3225 u125 125) u128 128),(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1437,Z2338,Z3683⟩,⟨(R u27 Z528 27),(R u80 Z1649 80),(R (R Z2747 u119 119) u125 125),Z3873⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1922 34),Z2969,Z4118⟩,⟨Z1200,(R u98 Z2145 98),(R u63 Z3271 63),Z1200⟩⟩,⟨⟨(R Z299 u66 66),(R Z1494 u95 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3738⟩,⟨Z615,Z1781,Z2793,Z3912⟩,⟨(R u82 Z1000 82),Z1985,(R u127 (R u123 Z3049 123) 127),Z4153⟩,⟨Z1234,Z2188,Z3399,Z1234⟩⟩,⟨⟨Z372,Z1519,Z2630,Z3806⟩,⟨(R u79 Z657 79),(R u98 Z1829 98),Z2882,Z3955⟩,⟨(R u87 Z1064 87),Z2043,(R u123 Z3106 123),(R u87 Z1064 87)⟩,⟨(R u18 Z1306 18),(R Z2245 u48 48),Z3524,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1325 82),Z2258,Z3572⟩,⟨(R u80 Z381 80),Z1530,Z2647,Z3817⟩,⟨Z664,(R u98 Z1841 98),Z2901,Z4053⟩,⟨(R u18 Z1077 18),(R Z2059 u112 112),Z3190,(R u18 Z1077 18)⟩⟩,⟨⟨Z139,(R u27 Z1397 27),Z2309,Z3616⟩,⟨(R u65 Z452 65),(R u63 (R u27 Z1566 27) 63),Z2700,Z3845⟩,⟨(R u80 (R u79 Z806 79) 80),Z1894,(R u123 Z2940 123),Z4077⟩,⟨(R u87 Z1167 87),(R Z2112 u97 97),(R u63 Z3234 63),(R u87 Z1167 87)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1445 u91 91),Z2364,Z3716⟩,⟨(R u79 Z551 79),(R u98 Z1736 98),Z2753,Z3880⟩,⟨(R u87 Z949 87),(R u98 Z1942 98),Z2992,Z4127⟩,⟨(R u87 Z1212 87),(R u98 Z2157 98),Z3325,(R u87 Z1212 87)⟩⟩,⟨⟨Z333,Z1500,Z2594,Z3784⟩,⟨Z628,(R Z1794 u97 97),(R Z2805 u114 114),Z3925⟩,⟨Z1021,(R (R Z2008 u111 111) u119 119),(R u123 (R Z3068 u91 91) 123),Z4160⟩,⟨(R u27 Z1248 27),(R u123 Z2204 123),Z3452,(R u27 Z1248 27)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1332 82),Z2276,Z3578⟩,⟨(R u1 Z414 1),Z1535,Z2656,Z3828⟩,⟨Z690,Z1855,(R Z2908 u119 119),Z4060⟩,⟨Z1100,Z2070,(R Z3200 u61 61),Z1100⟩⟩,⟨⟨(R Z191 u66 66),(R u27 Z1401 27),(R Z2324 u111 111),Z3635⟩,⟨(R Z507 u66 66),(R Z1629 u16 16),(R Z2721 u61 61),Z3854⟩,⟨(R u80 Z815 80),(R Z1903 u97 97),Z2947,(R (R Z4105 u48 48) u112 112)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2117,(R u63 Z3245 63),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩,⟨⟨Z244,(R Z1469 u61 61),(R Z2377 u112 112),Z3722⟩,⟨Z574,Z1752,Z2762,Z3884⟩,⟨Z970,Z1958,Z3004,Z4132⟩,⟨(R u87 Z1216 87),Z2171,Z3333,(R u87 Z1216 87)⟩⟩,⟨⟨(R u79 Z341 79),Z1504,Z2604,Z3791⟩,⟨(R u79 Z646 79),(R u34 Z1810 34),(R u63 Z2817 63),Z3938⟩,⟨Z1043,Z2014,(R Z3092 u59 59),Z4165⟩,⟨Z1268,(R u123 Z2212 123),Z3493,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u27 Z1346 27),Z2283,Z3593⟩,⟨(R u1 Z426 1),Z1542,Z2679,Z3832⟩,⟨(R u80 Z713 80),Z1868,Z2920,Z4067⟩,⟨(R u82 Z1109 82),(R Z2086 u33 33),Z3222,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1432,(R (R Z2328 u111 111) u125 125),Z3671⟩,⟨Z516,Z1643,Z2733,Z3861⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),(R Z2963 u125 125),Z4112⟩,⟨Z1197,(R u34 Z2131 34),(R u63 Z3266 63),Z1197⟩⟩,⟨⟨Z262,Z1478,(R u63 Z2399 63),Z3733⟩,⟨(R Z590 u16 16),Z1777,Z2783,Z3903⟩,⟨(R u18 Z983 18),Z1982,(R Z3016 u114 114),(R (R Z4138 u48 48) u112 112)⟩,⟨Z1224,Z2181,Z3341,Z1224⟩⟩,⟨⟨(R u87 Z345 87),Z1514,(R Z2619 u59 59),Z3801⟩,⟨Z652,(R u98 Z1826 98),Z2878,Z3949⟩,⟨(R u87 Z1053 87),(R Z2033 u48 48),(R u123 Z3099 123),(R u87 Z1053 87)⟩,⟨Z1288,Z2226,Z3505,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u27 Z1366 27) u59 59),(R Z2300 u61 61),Z3602⟩,⟨(R u65 Z446 65),Z1551,Z2693,Z3839⟩,⟨(R u80 (R u79 Z755 79) 80),Z1881,(R (R Z2933 u59 59) u61 61),Z4073⟩,⟨(R u82 Z1121 82),Z2102,(R (R Z3226 u125 125) u128 128),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1438,Z2339,Z3684⟩,⟨(R u27 Z532 27),(R (R Z1654 u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z3874⟩,⟨Z917,Z1929,Z2972,Z4121⟩,⟨Z1201,(R u98 Z2148 98),(R u63 Z3273 63),Z1201⟩⟩,⟨⟨Z300,(R (R Z1495 u95 95) u125 125),Z2525,Z3739⟩,⟨Z618,Z1782,Z2794,Z3913⟩,⟨(R u82 Z1007 82),Z1988,(R u127 (R u123 Z3050 123) 127),Z4154⟩,⟨Z1235,(R Z2191 u59 59),Z3417,Z1235⟩⟩,⟨⟨(R Z375 u16 16),Z1520,(R u123 Z2634 123),Z3808⟩,⟨(R u79 Z658 79),(R u98 Z1836 98),Z2883,Z3956⟩,⟨(R u87 Z1065 87),Z2044,Z3111,(R u87 Z1065 87)⟩,⟨(R u18 Z1308 18),(R Z2249 u48 48),Z3525,(R u18 Z1308 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
