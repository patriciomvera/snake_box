import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2456432 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117659958689846) (lf 90119) (lf 90119)) (lf 63225878454323) (lf 133605361377491) (lf 208914457788476)) (node (node (lf 12147990677) (lf 131956428636256) (lf 12147990677) (lf 12147990677)) (lf 1116994424628641944) (lf 51133398278219) (lf 3506497)) (node (lf 18144022421519) (lf 56630687948871) (lf 1013430876934635680) (lf 3539307)) (node (lf 11342766217) (lf 14027432077) (lf 7584194667) (lf 16644243480))) (node (node (node (lf 1812062219) (lf 15369453626) (lf 1812062219) (lf 1812062219)) (lf 3825639475) (lf 14832836821) (lf 3514795)) (node (node (lf 14429905047) (lf 131957099724906) (lf 14429905047) (lf 14429905047)) (lf 846779546229620890) (lf 1810525) (lf 3342667)) (node (lf 2214830105) (lf 5973286983) (lf 1908965) (lf 3449251)) (node (lf 129205167055019) (lf 114363102478534) (lf 62129454063665) (lf 133051376877596))) (node (node (node (lf 43432789811215) (lf 2031683) (lf 43432789811215) (lf 43432789811215)) (lf 1499191) (lf 118211661586583) (lf 3195173)) (node (lf 17044376608779) (lf 103916399665309) (lf 123709890977949) (lf 3490135)) (node (lf 352291) (lf 50033081294923) (lf 127558852591782) (lf 83572547584016)) (node (lf 12685025453) (lf 62128917192721) (lf 134706483716307) (lf 16241279006))) (node (node (node (lf 7674638256168252850312) (lf 128657222615126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1515577) (lf 136903762043093) (lf 3309875)) (node (lf 85837127663781805736280084) (lf 680003) (lf 6376087583) (lf 3539297)) (node (lf 127005338443943) (lf 128657491853515) (lf 59930565173291) (lf 133050571571216)) (node (lf 7583703085) (lf 8855378520966094717072) (lf 16712114409) (lf 12483674170)))) (node (node (node (node (lf 1543626759) (lf 15369420854) (lf 1543626759) (lf 1543626759)) (lf 11289920815357093109794) (lf 1744981) (lf 1974497)) (node (node (lf 1237015) (lf 15436914790) (lf 1237015) (lf 1237015)) (lf 33539064487963) (lf 12765570287955625000986) (lf 3195205)) (node (lf 10551960966121102950414) (lf 98530627489893313900199942) (lf 106994141352965631956762658) (lf 3375473)) (node (lf 15637815465) (lf 1695823) (lf 7584194637) (lf 100066027552796))) (node (node (node (lf 5033385995) (lf 133053390143546) (lf 5033385995) (lf 5033385995)) (lf 7852204085) (lf 9003002018649834406036) (lf 3244303)) (node (node (lf 101715094462601) (lf 16644964464) (lf 101715094462601) (lf 101715094462601)) (lf 102816283967642) (lf 53332555816989) (lf 3457359)) (node (lf 6509830173) (lf 7047159881) (lf 57731273482311) (lf 3391869)) (node (lf 1417261) (lf 1712209) (lf 1657386792259289136) (lf 12214255646))) (node (node (node (lf 113811198713999) (lf 13825253454) (lf 113811198713999) (lf 113811198713999)) (lf 30239992635415) (lf 972895731106496662) (lf 3326245)) (node (lf 32437673615371) (lf 103916332482716) (lf 123709890863261) (lf 3359067)) (node (lf 1417385) (lf 50033081278475) (lf 62129454243881) (lf 100065222246416)) (node (lf 15906349229) (lf 114912858316945) (lf 134156727763122) (lf 12482723875))) (node (node (node (lf 1466517) (lf 123159932829786) (lf 1466517) (lf 1466517)) (lf 3825639449) (lf 123709622509721) (lf 3424567)) (node (lf 121508719763613) (lf 11953940565911115726914) (lf 1843297) (lf 3359079)) (node (lf 126455515512999) (lf 6241755211) (lf 1630362445917274154) (lf 11678187544)) (node (lf 11216124826914660876304) (lf 63227757764691) (lf 16712016089) (lf 14631157850)))) (node (node (node (node (lf 4764917767) (lf 133053121708086) (lf 4764917767) (lf 4764917767)) (lf 133603213615283) (lf 6241853525) (lf 3195139)) (node (node (lf 47832447000599) (lf 16108003440) (lf 47832447000599) (lf 47832447000599)) (lf 1414163272303001642) (lf 121510733373595) (lf 3342661)) (node (lf 2214846493) (lf 127007486189767) (lf 133056343867619) (lf 3506545)) (node (lf 1400875) (lf 12322848423588720623686) (lf 132507057873069) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 14630469699) (lf 95118293082253) (lf 95118293082253)) (lf 12685058227) (lf 48934106488855) (lf 3490077)) (node (lf 119309428007049) (lf 4094124061) (lf 6510321749) (lf 3162451)) (node (lf 88521223381137) (lf 15638012103) (lf 1612345298024710182) (lf 3539325)) (node (lf 4094042157) (lf 62127843434569) (lf 64329148555347) (lf 14362001438))) (node (node (node (lf 79724190736521) (lf 131955220676686) (lf 79724190736521) (lf 79724190736521)) (lf 1396146124410372118) (lf 53332287348821) (lf 3162411)) (node (lf 10404368998033204142090) (lf 4094042145) (lf 995415378645057692) (lf 3244381)) (node (lf 1876141) (lf 99740291179273090748661770) (lf 132506789404873) (lf 117657408552976)) (node (lf 96218744414351) (lf 123709085573265) (lf 7852679221) (lf 15033172003))) (node (node (node (lf 1728663) (lf 128657491050586) (lf 1728663) (lf 1728663)) (lf 136901614297269) (lf 123709622493337) (lf 3359035)) (node (lf 6936696433977169445004) (lf 1876173) (lf 53332287299617) (lf 3211625)) (node (lf 3825541159) (lf 5436448781) (lf 129207851638955) (lf 113259898847256)) (node (lf 132503030849705) (lf 12470512451469814947906) (lf 1121530463204868280) (lf 15436464230)))) (node (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 16308953267) (lf 7852433429) (lf 3326211)) (node (node (lf 47832446984199) (lf 128658296356966) (lf 47832446984199) (lf 47832446984199)) (lf 103916399648939) (lf 120960977617050) (lf 3424585)) (node (lf 53328528793625) (lf 126457663258823) (lf 860261) (lf 3277173)) (node (lf 10994736873683535806474) (lf 114912858300615) (lf 1974385) (lf 15369207836))) (node (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 16443187381) (lf 12617996333166656798742) (lf 3473695)) (node (lf 7969822186296669536392) (lf 4094124061) (lf 6510321693) (lf 3359063)) (node (lf 123156108116120) (lf 14027399305) (lf 127008828350631) (lf 3441023)) (node (lf 90673421238059478307651596) (lf 62128917192781) (lf 1666395641519816786) (lf 1875998))) (node (node (node (lf 114908697043081) (lf 123159664394326) (lf 114908697043081) (lf 114908697043081)) (lf 101167352135846) (lf 53332287234073) (lf 3457325)) (node (lf 120409073885339) (lf 175925887369248) (lf 6510338127) (lf 3408225)) (node (lf 56628540137479) (lf 129207314784459) (lf 132506789159081) (lf 15369109520)) (node (lf 96768768655502) (lf 123709085524113) (lf 134706483601589) (lf 16107044899))) (node (node (node (lf 945853788618670228) (lf 15033213024) (lf 945853788618670228) (lf 945853788618670228)) (lf 136901614280857) (lf 136903761928345) (lf 3350935)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 12986944728738332016672) (lf 3391851)) (node (lf 7046832169) (lf 15906480331) (lf 129758144315562) (lf 15369175064)) (node (lf 1080961228892078224) (lf 14430150867) (lf 7315628093) (lf 2031790))))) (node (node (node (node (node (lf 548875) (lf 119858981978166) (lf 548875) (lf 548875)) (lf 63225878470707) (lf 14698602707) (lf 3129438)) (node (node (lf 14295474325) (lf 133055940280416) (lf 14295474325) (lf 14295474325)) (lf 1116994424494424216) (lf 51133398212635) (lf 3522881)) (node (lf 17044242358287) (lf 47834057990151) (lf 1859683) (lf 3244397)) (node (lf 15637749927) (lf 15906611405) (lf 62129722712109) (lf 10469228572))) (node (node (node (lf 2885804043) (lf 126456320278586) (lf 2885804043) (lf 2885804043)) (lf 7852171315) (lf 16443449557) (lf 3547567)) (node (node (lf 1253401) (lf 133056611369066) (lf 1253401) (lf 1253401)) (lf 103366643826858) (lf 53332555817045) (lf 3359055)) (node (lf 53328528777241) (lf 7047028807) (lf 1941733) (lf 3187075)) (node (lf 102266259734699) (lf 114363102478478) (lf 1657386792527921232) (lf 16644276252))) (node (node (node (lf 43432789794827) (lf 117661569302606) (lf 43432789794827) (lf 43432789794827)) (lf 31339772796967) (lf 118761685926086) (lf 3227941)) (node (lf 32437673631771) (lf 103916399599773) (lf 121510733455517) (lf 3539287)) (node (lf 417827) (lf 58829174317131) (lf 127008761233574) (lf 85771570872336)) (node (lf 11879686285) (lf 101553901283135817486237712) (lf 133605898215603) (lf 2031646))) (node (node (node (lf 7674638256168252833928) (lf 131955757547606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825655861) (lf 119311441764505) (lf 3326259)) (node (lf 85837127663781805736280076) (lf 811075) (lf 6376054863) (lf 3162467)) (node (lf 127005875314855) (lf 128657491869899) (lf 58830516477995) (lf 16644177936)) (node (lf 3288670225) (lf 8855446076609772716176) (lf 16712114393) (lf 1425475)))) (node (node (node (node (lf 2617368583) (lf 126456051843126) (lf 2617368583) (lf 2617368583)) (lf 102816619602099) (lf 5973385299) (lf 16644964576)) (node (node (lf 17044108140551) (lf 15704342629) (lf 17044108140551) (lf 17044108140551)) (lf 33539064422427) (lf 12765570287955624935450) (lf 3227973)) (node (lf 10551960965571011592206) (lf 98531217785703672605851654) (lf 106994141370980030466244642) (lf 3408241)) (node (lf 12416524425) (lf 44535523139599) (lf 7584194605) (lf 102265050841116))) (node (node (node (lf 5033517067) (lf 16644522042) (lf 5033517067) (lf 5033517067)) (lf 4094074901) (lf 1761367) (lf 3522841)) (node (node (lf 119307280507017) (lf 16644980850) (lf 119307280507017) (lf 119307280507017)) (lf 1548349) (lf 6241869909) (lf 3490127)) (node (lf 2214797329) (lf 99135754527527676485877768) (lf 1612345848116297798) (lf 3416479)) (node (lf 3288703019) (lf 53331750412365) (lf 16175145137) (lf 12482723870))) (node (node (node (lf 11678122127) (lf 15369617486) (lf 11678122127) (lf 11678122127)) (lf 1396146674501828646) (lf 118761685827734) (lf 3162407)) (node (lf 50029859659787) (lf 103915929829532) (lf 1008927827197329612) (lf 3391835)) (node (lf 1482921) (lf 58829174300683) (lf 13282128667113555558440) (lf 102264245534736)) (node (lf 15906218125) (lf 123709085573321) (lf 133605831098546) (lf 13825064995))) (node (node (node (lf 1728661) (lf 14630559834) (lf 1728661) (lf 1728661)) (lf 3825541145) (lf 136903762043081) (lf 3506487)) (node (lf 121506572181645) (lf 1679561) (lf 53332555800657) (lf 3424615)) (node (lf 126456052383911) (lf 7315497035) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 97318524526737) (lf 63228026200147) (lf 16712016057) (lf 15033811040)))) (node (node (node (node (lf 4765048839) (lf 16644489270) (lf 4765048839) (lf 4765048839)) (lf 16308936883) (lf 7852466261) (lf 3227907)) (node (node (lf 30238650327047) (lf 16241279077) (lf 30238650327047) (lf 30238650327047)) (lf 1414163272303001626) (lf 120410684874907) (lf 3162439)) (node (lf 53328528793629) (lf 127008023060679) (lf 133056612303075) (lf 3391859)) (node (lf 58827831877675) (lf 12322848423588720623630) (lf 130307900154029) (lf 119857237147676))) (node (node (node (lf 112710479126669) (lf 15033172035) (lf 112710479126669) (lf 112710479126669)) (lf 16443154611) (lf 47834326425623) (lf 3359007)) (node (lf 6789122479188201341064) (lf 499771) (lf 53332555767837) (lf 3277139)) (node (lf 123705863938201) (lf 13490512009) (lf 128108608643271) (lf 3359103)) (node (lf 3288702989) (lf 62128917192783) (lf 64329148555315) (lf 14630469662))) (node (node (node (lf 114908697059469) (lf 133054732320846) (lf 114908697059469) (lf 114908697059469)) (lf 101717107957911) (lf 53332287348809) (lf 3244331)) (node (lf 10404369013426366930954) (lf 3825606689) (lf 1008927826794610844) (lf 3342685)) (node (lf 1876149) (lf 99740291233316286277107722) (lf 132506789404841) (lf 119856431841296)) (node (lf 792729753094504590) (lf 132505178595473) (lf 13724904574675183108148) (lf 1876003))) (node (node (node (lf 1466523) (lf 131956025983066) (lf 1466523) (lf 1466523)) (lf 101717107875993) (lf 136903762026649) (lf 3391803)) (node (lf 8117288054694580748428) (lf 1876181) (lf 12986944728738600517712) (lf 3309929)) (node (lf 7046766631) (lf 7315628109) (lf 129758144512202) (lf 117657945423896)) (node (lf 132503030849681) (lf 12470512453668838203458) (lf 7852630109) (lf 15704899690)))) (node (node (node (node (lf 109962438246537) (lf 119859250413626) (lf 109962438246537) (lf 109962438246537)) (lf 16308986035) (lf 14564368595) (lf 3350935)) (node (node (lf 12282175639) (lf 131956831289446) (lf 12282175639) (lf 12282175639)) (lf 103916399648923) (lf 120960977551514) (lf 3162443)) (node (lf 2214846481) (lf 126458200129735) (lf 893029) (lf 3309941)) (node (lf 102816082665643) (lf 114912858300559) (lf 62129722695761) (lf 126454307012636))) (node (node (node (lf 17043571204107) (lf 15704342595) (lf 17043571204107) (lf 17043571204107)) (lf 12685058197) (lf 12617996332616565440534) (lf 3490079)) (node (lf 7969822190145161576584) (lf 499765) (lf 105180088500219139439820828) (lf 3408215)) (node (lf 123156108116112) (lf 15638143177) (lf 127558852821190) (lf 3473791)) (node (lf 11879686315) (lf 53331750395921) (lf 1666395641519816754) (lf 15435874334))) (node (node (node (lf 6493974569610265067656) (lf 14362124374) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101167352135830) (lf 12691760790363645214744) (lf 3211569)) (node (lf 14698373275) (lf 175925618933792) (lf 6510338079) (lf 3473761)) (node (lf 10846928731713944436742) (lf 129207314800843) (lf 9150666052578913616040) (lf 126453501706256)) (node (lf 96218677297294) (lf 132505178546321) (lf 136905641074869) (lf 16241279011))) (node (node (node (lf 10537345173) (lf 15369764960) (lf 10537345173) (lf 10537345173)) (lf 136901614182553) (lf 8265118743802991411352) (lf 3375425)) (node (lf 8117414157133615890572) (lf 56630151028807) (lf 12986944727638820388896) (lf 3441003)) (node (lf 7046897705) (lf 13758980237) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 1466419) (lf 133605361361107) (lf 208914994790492) (lf 102266795671606))))) (node (node (node (node (node (lf 1161964990027087878) (lf 123157516910646) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 11289668611578937106466) (lf 16309215443) (lf 2040049)) (node (node (lf 99516339658901) (lf 16644833376) (lf 99516339658901) (lf 99516339658901)) (lf 1531963) (lf 50033349713947) (lf 3547567)) (node (lf 10551960966121102983190) (lf 56630151012359) (lf 63229100089443) (lf 3309933)) (node (lf 12416589993) (lf 15906480269) (lf 7315742797) (lf 10469269532))) (node (node (node (lf 5033287691) (lf 128655343566906) (lf 5033287691) (lf 5033287691)) (lf 4094107701) (lf 16443482325) (lf 3383707)) (node (node (lf 84628054252200188107210772) (lf 16644915306) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366643826842) (lf 53332555817037) (lf 3408207)) (node (lf 2214830097) (lf 5973352521) (lf 2007269) (lf 3219847)) (node (lf 128654538801323) (lf 114363102445710) (lf 1657386792527921200) (lf 286750))) (node (node (node (lf 43432789794823) (lf 119860592590926) (lf 43432789794823) (lf 43432789794823)) (lf 31339772796951) (lf 972895731106496662) (lf 3260709)) (node (lf 50029859676187) (lf 103916332548268) (lf 121510733389981) (lf 3211609)) (node (lf 811043) (lf 58829979623499) (lf 1908841) (lf 9663922192)) (node (lf 15906250925) (lf 123709085573325) (lf 134156727894226) (lf 1425443))) (node (node (node (lf 1237141) (lf 133055269191766) (lf 1237141) (lf 1237141)) (lf 3825655849) (lf 123709622509769) (lf 3359031)) (node (lf 121506572230797) (lf 630857) (lf 6376054815) (lf 3309923)) (node (lf 127005875364007) (lf 1679437) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 7583703081) (lf 1728595) (lf 16712114361) (lf 13825851470)))) (node (node (node (node (lf 4764852231) (lf 128655075131446) (lf 4764852231) (lf 4764852231)) (lf 12282405043) (lf 6241820755) (lf 3162371)) (node (node (lf 30238650343447) (lf 15705350250) (lf 30238650343447) (lf 30238650343447)) (lf 32439015923739) (lf 12765570287405265141786) (lf 3260741)) (node (lf 1318945) (lf 98531217821732469624815622) (lf 133606435250403) (lf 3457393)) (node (lf 15637881001) (lf 44535523106831) (lf 110016382146554406048989228) (lf 10469531676))) (node (node (node (lf 15944059559947) (lf 13825065027) (lf 15944059559947) (lf 15944059559947)) (lf 7852236853) (lf 48934106587207) (lf 3244315)) (node (lf 119307280490633) (lf 4094124085) (lf 6241869901) (lf 3539279)) (node (lf 6509830169) (lf 14027399367) (lf 1612345848116297766) (lf 3473789)) (node (lf 4094009387) (lf 62127843434573) (lf 1085497268139327664) (lf 548894))) (node (node (node (lf 13825605775) (lf 126457662455886) (lf 13825605775) (lf 13825605775)) (lf 1396146674501828630) (lf 118211594469526) (lf 3211559)) (node (lf 50031738740763) (lf 4094107697) (lf 1008927827197329564) (lf 3490139)) (node (lf 1876137) (lf 58829979607051) (lf 13282160193960214593576) (lf 9664225296)) (node (lf 97318524510375) (lf 132505178595529) (lf 2007157) (lf 14362001443))) (node (node (node (lf 1269911) (lf 15369715802) (lf 1269911) (lf 1269911)) (lf 11511025036863824265240) (lf 119311441666201) (lf 3522871)) (node (lf 121508719730837) (lf 1745097) (lf 53332555800609) (lf 3457383)) (node (lf 1384489) (lf 6241787981) (lf 130307900334283) (lf 102264782405656)) (node (lf 132503030849709) (lf 63228026216531) (lf 16711884985) (lf 1425509)))) (node (node (node (node (lf 9740061028098951421958) (lf 12482797626) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 12550856883) (lf 5973385237) (lf 3260675)) (node (node (lf 47830836371463) (lf 2031717) (lf 47830836371463) (lf 47830836371463)) (lf 1414163272302936090) (lf 120960977617098) (lf 3211591)) (node (lf 18144022437905) (lf 127008023109831) (lf 1876069) (lf 3424627)) (node (lf 58827831861259) (lf 12322848423588720590862) (lf 1067481769849749676) (lf 123155772080156))) (node (node (node (lf 112161729937549) (lf 827459) (lf 112161729937549) (lf 112161729937549)) (lf 12685090997) (lf 12617996333166656897094) (lf 3408159)) (node (lf 7969714099905612644488) (lf 4094124085) (lf 6510321741) (lf 3293523)) (node (lf 123705863938193) (lf 14564335817) (lf 128108608643239) (lf 3383707)) (node (lf 7315267629) (lf 53331750412305) (lf 64329148424243) (lf 15033171998))) (node (node (node (lf 88520417992841) (lf 16644685902) (lf 88520417992841) (lf 88520417992841)) (lf 101717107859607) (lf 53332287348761) (lf 3309867)) (node (lf 12550643867) (lf 175925887434800) (lf 6510338139) (lf 3318163)) (node (lf 125356406571176) (lf 120410416455883) (lf 136904835915977) (lf 123154966773776)) (node (lf 96768768688294) (lf 123709085556881) (lf 136905641320661) (lf 15435874339))) (node (node (node (lf 1728667) (lf 133055537627226) (lf 1728667) (lf 1728667)) (lf 136901614297257) (lf 123709622395033) (lf 3506491)) (node (lf 8117414157133615939732) (lf 125358554317000) (lf 12986944728738600517664) (lf 3342697)) (node (lf 3825606697) (lf 14027432139) (lf 129758144512170) (lf 119856968712216)) (node (lf 132503030833297) (lf 120410953392339) (lf 7852630077) (lf 16107552880)))) (node (node (node (node (lf 109962438312073) (lf 123157785346106) (lf 109962438312073) (lf 109962438312073)) (lf 1089973376620331187) (lf 14832804051) (lf 3449251)) (node (node (lf 14429659287) (lf 133056342933606) (lf 14429659287) (lf 14429659287)) (lf 103916399583387) (lf 990912328639266970) (lf 3195211)) (node (lf 53328528793617) (lf 1646665) (lf 958565) (lf 3342709)) (node (lf 129204361732267) (lf 114912858267791) (lf 62129722695729) (lf 128653330300956))) (node (node (node (lf 17043571204103) (lf 16107044931) (lf 17043571204103) (lf 17043571204103)) (lf 16443220149) (lf 119311441748167) (lf 3522847)) (node (lf 7969822190145161560200) (lf 499757) (lf 123709890978005) (lf 3424599)) (node (lf 123156108083344) (lf 14564270217) (lf 127558852821158) (lf 3506559)) (node (lf 12684992683) (lf 62128917192777) (lf 1666395641519685682) (lf 15704342558))) (node (node (node (lf 7674566190327676371080) (lf 15369683030) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101167352037526) (lf 12691792317210304249880) (lf 3162419)) (node (lf 119859250954395) (lf 581699) (lf 6376087639) (lf 3490145)) (node (lf 10847144904496058220550) (lf 119860593524939) (lf 1925227) (lf 128652524994576)) (node (lf 1450033) (lf 132506252353681) (lf 1103514964915290292) (lf 2031651))) (node (node (node (lf 12147957909) (lf 126458870415456) (lf 12147957909) (lf 12147957909)) (lf 1116994424628740264) (lf 9150593986187708924056) (lf 3408193)) (node (lf 18144022454295) (lf 56630687899719) (lf 15101305049) (lf 3457387)) (node (lf 11879653543) (lf 14832771277) (lf 129207784521898) (lf 128653061865496)) (node (lf 32439284441139) (lf 14698586323) (lf 208914994790460) (lf 12214362166))))) (node (node (node (node (node (lf 1006706695) (lf 12214640694) (lf 1006706695) (lf 1006706695)) (lf 11289920813158069854242) (lf 16309248211) (lf 2040033)) (node (node (lf 117108525703317) (lf 15435874405) (lf 117108525703317) (lf 117108525703317)) (lf 33539064487979) (lf 12765570287955625001034) (lf 3178821)) (node (lf 10551960966121102983182) (lf 56630687883271) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 7315742765) (lf 11678220316))) (node (node (node (lf 2885902347) (lf 131953878499386) (lf 2885902347) (lf 2885902347)) (lf 3825639445) (lf 14832803989) (lf 3178761)) (node (node (lf 84628054252200188107210760) (lf 133057014022256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103366643761306) (lf 6510321755) (lf 3440975)) (node (lf 53328528777233) (lf 7047094345) (lf 1892455) (lf 3375485)) (node (lf 128655344107691) (lf 113813011087502) (lf 1657386792527724592) (lf 1425438))) (node (node (node (lf 9961593089371192508422) (lf 123159127523406) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 31339772698647) (lf 118761685926038) (lf 3309861)) (node (lf 50031738724379) (lf 103916332548252) (lf 123709890928797) (lf 3342681)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 62129454243913) (lf 11678122000)) (node (lf 12684992653) (lf 132505178595533) (lf 134156727894194) (lf 12214255651))) (node (node (node (lf 1269909) (lf 16644751446) (lf 1269909) (lf 1269909)) (lf 3825655833) (lf 136904298930391) (lf 3408183)) (node (lf 121508719730843) (lf 696393) (lf 6375989279) (lf 3342691)) (node (lf 100067236446375) (lf 5436448843) (lf 1630362445917470762) (lf 10200793112)) (node (lf 7583703057) (lf 50033618231379) (lf 136905641238745) (lf 14362722390)))) (node (node (node (node (lf 2617434119) (lf 131953610063926) (lf 2617434119) (lf 2617434119)) (lf 12550840499) (lf 7852433491) (lf 3187075)) (node (node (lf 47830836387863) (lf 16107044965) (lf 47830836387863) (lf 47830836387863)) (lf 11584825526706189451290) (lf 121510733439179) (lf 3293509)) (node (lf 18144022470681) (lf 118211393167559) (lf 128658297356515) (lf 3482023)) (node (lf 8560118009301034123400) (lf 43435743043599) (lf 132507057873101) (lf 113260167282716))) (node (node (node (lf 24740957921293) (lf 14362001475) (lf 24740957921293) (lf 24740957921293)) (lf 12416622771) (lf 48934106587159) (lf 3277083)) (node (lf 119309428007061) (lf 4094124077) (lf 6241869853) (lf 3244369)) (node (lf 6509830161) (lf 14564270279) (lf 1612345848116068390) (lf 3506557)) (node (lf 7315234859) (lf 53331750412361) (lf 1990771) (lf 13825064990))) (node (node (node (lf 1187857) (lf 128656685744206) (lf 1187857) (lf 1187857)) (lf 1396146674501730326) (lf 1777753) (lf 3309863)) (node (lf 10404224882845128286218) (lf 4094107681) (lf 1008927827197264028) (lf 3539291)) (node (lf 1482925) (lf 99739700883462732043010058) (lf 136905372803303) (lf 113259361976336)) (node (lf 97318524510351) (lf 114912858284177) (lf 7852679253) (lf 14630469667))) (node (node (node (lf 1466519) (lf 126458467762266) (lf 1466519) (lf 1466519)) (lf 101717107974297) (lf 136903762043033) (lf 3211577)) (node (lf 121508719730829) (lf 1745101) (lf 53332555735073) (lf 3178857)) (node (lf 3288670247) (lf 7315529805) (lf 130307900137643) (lf 10201096216)) (node (lf 97318524493969) (lf 12470404365078758056002) (lf 136904835801273) (lf 1876142)))) (node (node (node (node (lf 92919001391241) (lf 113262180548666) (lf 92919001391241) (lf 92919001391241)) (lf 133603213631667) (lf 7852499029) (lf 3293443)) (node (node (lf 47832447049751) (lf 2031845) (lf 47832447049751) (lf 47832447049751)) (lf 1414162721943142426) (lf 990912328639266970) (lf 3342663)) (node (lf 2214846489) (lf 117661570236615) (lf 827491) (lf 3539315)) (node (lf 10994520700901422022666) (lf 12322848423038629232654) (lf 1080994217999302828) (lf 10469810204))) (node (node (node (lf 112161730035853) (lf 1876035) (lf 112161730035853) (lf 112161730035853)) (lf 12416622741) (lf 12617996333166656897046) (lf 3440927)) (node (lf 7969822190145161576596) (lf 4094124077) (lf 53332555702301) (lf 3342675)) (node (lf 123705863905425) (lf 15638077641) (lf 128108608413863) (lf 3408255)) (node (lf 7315365933) (lf 62127843434513) (lf 63228563054643) (lf 827422))) (node (node (node (lf 114908697059465) (lf 119861129461846) (lf 114908697059465) (lf 114908697059465)) (lf 828762948696850582) (lf 53332287332377) (lf 3326251)) (node (lf 14698127515) (lf 175925887434784) (lf 6510338135) (lf 3375457)) (node (lf 1368103) (lf 129206509478091) (lf 136904835915945) (lf 9664503824)) (node (lf 96768768688270) (lf 132505178579089) (lf 136905641320629) (lf 15704342563))) (node (node (node (lf 1728691) (lf 16644784218) (lf 1728691) (lf 1728691)) (lf 136901614297241) (lf 136904298930329) (lf 3522875)) (node (lf 8117414157133615939724) (lf 1630279) (lf 12986944728738600452128) (lf 3359083)) (node (lf 3288670217) (lf 14832738507) (lf 1062978719843958954) (lf 123155503644696)) (node (lf 1080961229026328744) (lf 133605092925651) (lf 7852499005) (lf 16241770610)))) (node (node (node (node (lf 1006739467) (lf 12483076154) (lf 1006739467) (lf 1006739467)) (lf 1482805) (lf 16443416787) (lf 3482023)) (node (node (lf 118209782161559) (lf 16644882534) (lf 118209782161559) (lf 118209782161559)) (lf 102816351084699) (lf 120410617757850) (lf 3244363)) (node (lf 6509830175) (lf 5436416071) (lf 1876195) (lf 3252619)) (node (lf 129205167038635) (lf 113813078204559) (lf 62129722499121) (lf 131951865233436))) (node (node (node (lf 43431850270727) (lf 16241279043) (lf 43431850270727) (lf 43431850270727)) (lf 9002857885867424759956) (lf 119311441649815) (lf 3178789)) (node (lf 1269787) (lf 499741) (lf 123709890977997) (lf 3473751)) (node (lf 319523) (lf 1663051) (lf 1044962122311188646) (lf 3539327)) (node (lf 15906218155) (lf 53331750363153) (lf 1666395090623021106) (lf 16107044894))) (node (node (node (lf 7674638256168252850316) (lf 126458199326806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 100617260679318) (lf 123709622509781) (lf 3277107)) (node (lf 1286173) (lf 614467) (lf 6376087631) (lf 3514795)) (node (lf 100617059377319) (lf 128656686547147) (lf 59930565173323) (lf 131951059927056)) (node (lf 3288702993) (lf 8855446076609906966728) (lf 1117027413064843444) (lf 12215238710))) (node (node (node (lf 14295441557) (lf 128657893703776) (lf 14295441557) (lf 14295441557)) (lf 1116994424628740248) (lf 1794139) (lf 3473729)) (node (lf 18144022454287) (lf 56629748359175) (lf 15101305041) (lf 3506539)) (node (lf 12416524455) (lf 15906513101) (lf 1941613) (lf 131951596797976)) (node (lf 63225610018867) (lf 16309199059) (lf 208914994659388) (lf 113261912113206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe42456c4010885 0xbd2457c3b309b2 0xcb41d148b1866a 0x79c3b148b3874e) (w 0xc3c2028442916b 0x1ba639a86e8916f 0x19ec319c7350c65 0x111a45dc1051173)) (q (w 0x1cd433d48bd813a 0x23060668104917f 0x124461c3c90745 0x1a0e3118682918b) (w 0x188434048c785b6 0xa92464c63b05b6 0x33440e48cb817e 0x233e286853a919b))) (q (q (w 0xbd2468c4050899 0x136c27c48d388da 0x33441148d5823e 0x18cc36b48d790de) (w 0x236e39e860291b3 0x42446ec63b0c42 0x1894399860291bf 0x238e39a86d691c3)) (q (w 0x239636b87350e65 0x23a627c88e78c06 0x1d12338c7350ce1 0x191a475c7bf0782) (w 0x23b60a3868f0daa 0x187c37648ef85d2 0x96a478c5310ddb 0x8640b348f382fe)))) (q (q (q (w 0x23de1ad849491eb 0x156a47cc26104b5 0x100424a48fb8306 0x23fe1ba88b091fb) (w 0x1cd43844901874a 0xf3c17a49038e66 0x86412d49058792 0x22cc18d49078136)) (q (w 0x188c31e4909874e 0x242e0d081da8c7b 0x1e7a486c2170545 0x5f40b5490f8562) (w 0x96a488c1d703b6 0x55c12f49138112 0x33408349158a62 0xe9a48cc11f122f))) (q (q (w 0x63412c49019202 0x1eca48dc1630a82 0x1ed248ec4d509b6 0x247648e886909c2) (w 0x247e08f811b0ea9 0x1972490c3d10749 0x81c31f865d8e46 0xacc16a4923828e)) (q (w 0x249611c85de85ab 0x249e19683350895 0x422465c2ab1195 0x19ea494c119011a) (w 0x106c47f492b8ce2 0x1b4438f868a91ff 0x14f2368c4bb05d2 0x22e4084492d82ca))))) (q (q (q (q (w 0x1cac36c492f85b2 0x1b7c36e49318e52 0x13dc49ac6811267 0x24e638786a8926f) (w 0x19a2355c6df0d55 0x236427b461d8c3a 0x1ca4395867c8cd3 0x24f639a86c89277)) (q (w 0x1cac339493f8dae 0x206a4a1c6351283 0x1a424a2c0d501ae 0x251e32482e90c36) (w 0xe824a4c3cb05e9 0x12fc4a4494b862a 0x253639c86029293 0xbd2469c46311a5))) (q (q (w 0x1394421494f878a 0x138c3d849518f5e 0x19924a8c95109ce 0x254e33d86658e6a) (w 0x19aa4aac1fb0525 0x1c8435e49578c42 0x10e44acc6370d7b 0x1ae639a86b892b7)) (q (w 0x9424aec61d0c6d 0x97a4abc63b12ae 0x1ae436b495f82ca 0x258639587288d73) (w 0x1902310c6210c75 0x18ee0a3866f0e4a 0xba24b1c85d02a9 0x186c32449658d0e)))) (q (q (q (w 0x89c476461b828e 0x1cc151422785d2 0x23b60cd8649854e 0x259e27284d70f69) (w 0xb624b4c5250b8d 0x100c223496b926a 0x25be0d0857892db 0x13ea333c9410ccd)) (q (w 0x14342ba44fb9262 0x25ce26b84f692e3 0x1b5c351c7350d45 0x25de39586ca92eb) (w 0x14342e546bb8d76 0x25ee18783a492f3 0x18e24bec5b70a61 0x154c2a0497f9272))) (q (q (w 0x5942a0498182c2 0x26160b281da9307 0x180c16c88bf0e65 0x1e724c3c2bf117f) (w 0x138443b4989857e 0x139c42a498b8f86 0x1394433498d8f86 0x2324084498f8f86)) (q (w 0x225431d826c9323 0x216426d87b08c77 0x136c3dd496792ce 0x14143de499390fa) (w 0x21fa4cbc7c1132b 0x136c44189998a0a 0x136c43d499b932e 0x314434499d8f72)))))) (q (q (q (q (q (w 0x14942e2499f8f2a 0x164c2bb49a18a3e 0x111a2bbc357033a 0x269623189a387f2) (w 0x96a39ec6df0e79 0x26a604d89a7842a 0x21a24d5c61f0e19 0x15e24d6c795095e)) (q (w 0x1bda4d7c1bd0392 0x52c13f49b18e6a 0xf9424f427f8502 0x1c5639087148503) (w 0xd7a4d9c37506c1 0x26d624c849f06ee 0xb5a4dbc2150549 0xafc49dc5ff1276))) (q (q (w 0x26ee4d887269373 0xea41d249bd8aca 0x16562918594937f 0x270611782350549) (w 0x24ae16b892b0525 0x18fc4e1c7230c19 0x1c4a4e2c147000a 0x55c29847138e56)) (q (w 0x272619e801a938f 0x1836307860d0009 0x183e31286f70acd 0x94237bc9610e15) (w 0x69a333c2910cce 0x99c3c0470b8376 0x27361e682f49397 0x19da4e7c203052d)))) (q (q (q (w 0xae42ff46238c46 0xd6c2b949d18972 0x144628f851093a7 0xe9a4eac6710e4d) (w 0x187c33f49d786b6 0x136426d87ae8c3f 0x211c27387b493b3 0x24741ad89d993b2)) (q (w 0x2776158892a93b7 0x1c324efc1a103ad 0x80c4ee461f8c3e 0x1d9c26d87768e1b) (w 0x201426d87a893bb 0x278e10185be93c3 0x279606d8403093d 0x1fac4f3c4db0f4d))) (q (q (w 0x234c04e844493d3 0x27ae06d8498888b 0x27b643f84db0f79 0x75a37ec70f0df9) (w 0x75a4f7c1bd0382 0x80c149417d82fa 0x1be639586f893e3 0x15aa4f9c1ef03b1)) (q (w 0x188c14849f58a0a 0x1ac639186b093ef 0x1c8c34d49f98d0e 0xba41a786870d37) (w 0x252625e894893f7 0x27f61998331031d 0x126a4ffc5810c01 0x280e24a8a0180ea))))) (q (q (q (q (w 0x1134223832f0631 0x1194187844a940b 0x282603a844c940f 0x127a505c2390505) (w 0x16042d34a0d8802 0x284639086ea941f 0xe9a0b4c8f302d1 0x12fc17a48f3862a)) (q (w 0x285625f84949427 0x111c50bc42105e9 0xe82493c37d124e 0x1b42234a19861e) (w 0x111a50ec4991437 0xddc24c4a1f865e 0x288e03684989443 0x112a512c14f03f1))) (q (q (w 0x119417a48ff91fe 0x1d42234a2788be 0x28ae20e82f49453 0x125a516c4bd1425) (w 0xe642214a2f8806 0x26f64de86009463 0x14f2519c6fd0ad1 0xf2c4a74a3582ce)) (q (w 0x18943938600929f 0x144e186868c4b 0x7f44e2468785d2 0x28de11e85de9387) (w 0xaa251cc21704bd 0x13743f44a3b842e 0x147c2874a3d8fce 0x25ae4b584f48a1f)))) (q (q (q (w 0x133626682ef099d 0x1c42267c3c109f1 0x100422347118dbe 0x290621285c4947f) (w 0xe82521c3fb0932 0x287c2264a4586b6 0x291e46c84f4943f 0x125405f84a1020a)) (q (w 0x127a524c401141a 0x23c0824a219442 0x85c2e54a4b89ca 0x293e29c8510949b) (w 0x18d2528c20d04b5 0x239c27a4a538e56 0x295e4bb873694ab 0x129c52cc603090e))) (q (q (w 0xd243434a5b89aa 0xcb42a04a5d8682 0xd7c24a4a5f866e 0x9344ae810894c3) (w 0x298e15f82d692bb 0x189624386250d91 0x72364c5810ac9 0x1ae427c4a658666)) (q (w 0x294c36546b98872 0x299e1f3868694a7 0x14c4295854902b5 0x11d423882f482b7) (w 0xd1c062848a88e3 0x8cc11e82a294d3 0x29b646c84f894d7 0xd72537c0c30209))))))) (q (q (q (q (q (q (w 0x18a538c2f507ea 0xc542264a73803a 0x29de253848a94eb 0x13d20bec17d03b5) (w 0x1a8249fc489127e 0x141a886190cf2 0x1b7638886dc94f3 0x1692388c3551185)) (q (w 0x191c0a3854903ca 0xaf4174868f0daa 0x17ec3008413045a 0x171a53dc7090e4e) (w 0x8a416b4a7d842e 0x1802540c2bb14ff 0x17f2541c4f705a2 0x168a540c2bb1502))) (q (q (w 0xb6a542c547077a 0x19ec0f285a502f6 0x104c4a34a878e12 0x1f8c54384f5028e) (w 0xee436b87ed0f8a 0x47c3d34947877a 0x1c9c4a385fa950f 0xaec300494793ce)) (q (w 0x1b5c4f384f7128e 0x29b408249478e4e 0x29b61d985a293cf 0x256e04b895b0209) (w 0x58e0b185530a79 0x1e1a544c1190ed1 0x1cf43604a8b81f2 0x2a3621c873d8c06)))) (q (q (q (w 0x180a46ec8dd1181 0x12e452a4a8f8e6e 0x2a4e2538a549523 0x1ca6394872b0e6d) (w 0x2a5e2fd8a958c06 0x17f2348c69105d1 0x2842234a998e4e 0x135408f8a929537)) (q (w 0x2a7e0378446953b 0x2a862ea84610b92 0x1c3c551c73b0c05 0x2a8655087f8954b) (w 0x1e9c04b811f11bd 0x8643ef87e70072 0x17542e486070fd6 0x28f43fc831b074e))) (q (q (w 0x2a0c2d34aa19542 0x1cd436b87090e4e 0xecc25386030e66 0x181426f857f0fea) (w 0x1ccc47184f29507 0x1faa471c603094e 0x2a0e5418aa78c0e 0x2a32360c6df0d81)) (q (w 0x1ca43004a8d812e 0x2a0c3fc47298c06 0x2a0e3f48aa10fca 0x180c14b86230e7d) (w 0x109403985c89543 0x2a0e541849f092a 0x2aa62e285d50ff1 0x298a2b6ca830ada))))) (q (q (q (q (w 0x19b2541c6e10d06 0x93439f866d8d0a 0x4dc2804aab8c06 0x2abe15c8292955b) (w 0x2a7a558c2a30fc1 0x2ace2e285cb0846 0x2aa247ac8f50a79 0x15b62b68aa98a1a)) (q (w 0x2a2a55ac3190885 0x1e9c03980690226 0x1cd439386010556 0x2a2e3018a550e66) (w 0x1c2455bca8514f5 0x180c54587330e6a 0x1fd43f687c50fc6 0x2adc2794a8b8fe2))) (q (q (w 0x1ccc39a86d70e12 0x1fb43e287e30c06 0x1f941d987f10fea 0x2ae618d83a0956f) (w 0x2a2e25384d51515 0x2a3a55dc0a104b5 0x173454b4abd8e56 0x15fc54585c9157f)) (q (w 0x163c1c2838306ca 0x15b417a84a709aa 0x86c0d14a8b8fde 0x2b0e30387f89583) (w 0x1fa2545ca8b0fd6 0xe0c1bc8a8b092a 0x2a2e3f7856d05ea 0x14342e58ac10af9)))) (q (q (q (w 0xbd41bc85931516 0x2ae22b6c7ef0ada 0x15b42bf8ab7080a 0x1c412d4a8b8fea) (w 0xaac1598ab0956f 0xdfc2538a8a9563 0x1ca2545c4d506ca 0x6fc2be85c31562)) (q (w 0x1fbc5458597094e 0x1fac26a856d0afe 0x2ac630287f89517 0xffc17a4a8b9516) (w 0x1fbc5458379158b 0x101c3f44a8b8ada 0x2a2e2b68a8b158f 0x2a2a564c0970209))) (q (q (w 0x240c3014a8b8c0e 0x2a2e54587f89207 0xde42c981a30af9 0x1dc2e34acb85ea) (w 0x1a2e34582e8959b 0x129c26a857f157d 0x171c03b856c957f 0x2a9c545850d157e)) (q (w 0x14ea55fc56d158e 0x23ec2a14ac7862e 0x2af433948fb8a76 0xa9255ec2950ce7) (w 0x171c2ef8acf847a 0x15b4565807500ee 0x2afc54587ef0a1a 0xa422b6c56d07fe)))))) (q (q (q (q (q (w 0x178c2234a8b8566 0x2afe10c80a10b92 0x1e9a54eca9d0f4d 0x13c41d1803911be) (w 0x2a243d34acb8752 0x1b5c56584f7013a 0x129c30187330e6a 0x111c044835709aa)) (q (w 0x13ca544ca9d089e 0x13544714a9d91ce 0x113c3fa87e50766 0x1fbc17a8a89156a) (w 0x2924046876891c7 0x44c227846f0fbe 0x1e9c4f48447157e 0x1132524c4e900da))) (q (q (w 0x29243c34a898142 0x28841ac8495098a 0x1fbc17a88e30fd2 0x1b5c4b948e3954e) (w 0x1ccc3a38735025e 0x2ae430183a90792 0x1d1e3f384d706ae 0x142c298815914b9)) (q (w 0xba434786d50dca 0x13cc457845308a2 0x1c3c36b86eb0d52 0x1ce439d87350e42) (w 0xecc18084d70e66 0x1d1c3f28a498c06 0x15743f687c50fc6 0x1fd43f782f506ca)))) (q (q (q (w 0x1f9c26b87df0fe2 0x44c3d34abf894e 0x1ccc39a86d712e6 0x2ae43f283b30c06) (w 0x1284262837d0f0e 0x2afc3f48359092a 0x1fd43f782f509ae 0x238c2d78aa70fce)) (q (w 0x28561ac8a1492e7 0x142c0ad800b0a61 0x1a3c36a86e50c9e 0xe54229845105d2) (w 0x1b5c37586a909e6 0x1cec39a87210e1e 0x1f143f187330e72 0xecc18084d70fda))) (q (q (w 0x1d1c3f2860302b7 0x1fd41b2855d0b5e 0x1f9c26b82410fe2 0x135c3014747894e) (w 0x2ae43f2815b0fce 0xd6424a84a106fa 0x15742d787470fd2 0x1f9c3f782f506ca)) (q (w 0x9043f887f511c6 0x1f7a0adcaa712e6 0x1fb43e287e31492 0x1a3e34782e88e8f) (w 0x180a471c3590929 0x140c2e2497389c2 0x172c11985de9493 0x56c3fc42338b8a))))) (q (q (q (q (w 0x2a9e08984f482b7 0x14ac29881730a99 0x1fe4302815a82e7 0xe4c4ba84f682b7) (w 0x27e41744abf8082 0x2b2e2308a9e93f3 0x13da366c6df0d99 0x1cd436b8ad1950e)) (q (w 0x129c569c6030e66 0x11fc51e8ab90752 0xd043a34ad58fd6 0x2b543f28301115e) (w 0x64454587e1042e 0x15b42ae85af0af2 0x1fac25387f503f6 0x1aa439f86850cee))) (q (q (w 0x1f9c301873b0e1e 0x11fc51e86050fe2 0x14ac2cd8a7a8cef 0x13dc229842d0772) (w 0x1ccc39a86d714aa 0x180c39c87210dd6 0x19dc19f8487150e 0x180c39b872b0d96)) (q (w 0x1fac30287f5094e 0x28f43f687c50fc6 0x181c3f887e708fe 0x17242e285031596) (w 0x1f8233bc15b0baa 0x64405f829f1542 0x1b2e0fd8579093e 0xc044578aa50d51)))) (q (q (q (w 0x1b2c19f835b0fca 0x1f9c26b85d50b92 0x18143f587f51596 0x15b433b87e90c0e) (w 0x56c2ea85c90fe2 0x19de04b824c82b7 0x2ad2365c0870851 0x2a0c27a46eb88be)) (q (w 0x1cce1ae85728e57 0x1fe239ac6730525 0x239427b415b82b6 0x122239bc4a712e6) (w 0xe4239cc60314ae 0xc0445747478602 0x25ce18a844291cb 0x2b1a51ecaa902b5))) (q (q (w 0x1fe42f185e1153e 0xbd41ab85cb0b8a 0x14342b987ef147a 0x41a0adc56d02b6) (w 0xbdc1ca45e18082 0x224387844b0d52 0x1aa630188df0e76 0x24922eec5250bb9)) (q (w 0x14942ef473b8a4a 0x156e290855a8bbf 0x28da2cbc5230b2d 0x5040cc4925884a) (w 0xc3616e830c8333 0xd421a9c2df06a5 0xb7c1a7435185be 0x152e28c854a869f)))))))) (q (q (q (q (q (q (q (w 0x174a2a6c5190a99 0x50c10445d38a3a 0x81e0a182068413 0x1632102c1430409) (w 0xb841f9458d8a36 0xfbe17083ee87e7 0x65a1f8c2e107e1 0x4fc0ae41978282)) (q (w 0xc2e16e830a82bb 0x1422184c2dd0611 0x5142834509828a 0x142e0a2850a8a0f) (w 0x2692494c4db1251 0x138446049a5813a 0x28de26a8a769183 0x248a48cc4db1231))) (q (q (w 0x1f7431d49238286 0x28f616f8a788c77 0x297235cc4d70d71 0x13545494a5785be) (w 0x299e1708a6694bb 0x24fa4f3c4db13cd 0x136c39b493f89aa 0x185e30b80048e6f)) (q (w 0x1230cc6190009 0x184c00246118c22 0x1630a80048c27 0x51a30ac63f028d) (w 0x190c0a3463f8c82 0x190e32281468c83 0x6e20a3c647028d 0x1a2417441b98cb2)))) (q (q (q (w 0xba634682e88c8b 0x180a195c6990655 0x1c8419546038e7e 0x6e638781b88657) (w 0x18aa318c6df0c61 0x1c8c371462b8d0a 0x196639186928c8f 0x1942325c7230c95)) (q (w 0x1c9434e46518e46 0x184639286108d0b 0x191231fc7250c7d 0x1c7c30946458e4a) (w 0x190638f86408c27 0x12344c71f0d15 0x1c1c32140058e0e 0xba638382e88c87))) (q (q (w 0x185a345c6d50d69 0x1b5434746178daa 0x195e33c86568d1b 0x1862331c6790cc5) (w 0xb8c28446198cf2 0x141e17185068a13 0x1422285c2e30a15 0x145c28345098a2e)) (q (w 0x142e28b850a8a0f 0x2492289c51f0a25 0x139456446798a4a 0x1a4e2728a8c8d1f) (w 0xe5a34cc2f70741 0x24e4246843b0206 0x253455189770d7a 0xd1c3a3469d951e))))) (q (q (q (q (w 0x1b560638aae8d6b 0x23ba36fc2b105ad 0x6f40d246e3864a 0x1d4383c2a9054a) (w 0x1c7e470867a8e1f 0x25dc2ff88cb0911 0x1c864708a8f0e4e 0x169a391c9030b4d)) (q (w 0x185c330461f8c3e 0x1c961aa8ab88cc3 0x290239fc0c50d1d 0x107c2e54747883a) (w 0x25fc083441f8b8e 0x1bf455148cb872e 0x24963f987f50d92 0x4244bfc0950c31))) (q (q (w 0x29de15e861a9483 0x29e618182f90d0d 0x1722524c3e51491 0x187c16c470f8e1e) (w 0x2a0e10d85c88c3f 0x10c02283b114cd 0x2a3630c86b69517 0x23ba549c3e50b91)) (q (w 0x16043944aa58326 0x2aa63f987f50e53 0x23e24eac9d50529 0x160439148f983f6) (w 0x2abe015834e8e47 0x412564c3e50931 0xb5a565c8db0c42 0xd1c3124ad58d06)))) (q (q (q (w 0x1c7c16b46258b02 0x2b662da85fe95af 0x1c8438981fb0b79 0x6fc2cb4721951e) (w 0x15cc56ec57d15b7 0x2b86044844a95bf 0x244a571c091086d 0xbe452b4ae583f6)) (q (w 0x1a343794ae78606 0x163434687048de7 0xff424c41b7836e 0x2ba61ad849a8e0b) (w 0x2872575c06d04b5 0x16244774aed87ea 0x240c2d148ef8b16 0x2bbe2c085a29207))) (q (q (w 0xc2a36ac6230da9 0x1252578c6190d2e 0x10ec1c883e5067e 0x253446d86bd0d56) (w 0x2b7e1ad8ade95e7 0x113257ac3e5088d 0x27e41f84af785ee 0x29661a38a5893f3)) (q (w 0xb5a54ec3b31539 0x16042fd4af9825a 0xbdc1f2844295f7 0x110a57ec8af090e) (w 0x2c062258aff80e2 0x14ea2c6c7030b19 0x14ea381c3130aa2 0x1a2c3724b038626)))))) (q (q (q (q (q (w 0x8ca1f8c50907e2 0x14342b9468b8a1a 0xdb41b48390960b 0x940048618960f) (w 0x10d2584c3950722 0x2c2435b4b0b87e6 0x2c3621a843907e6 0xba2587c3af05f2)) (q (w 0xf94359815b063a 0x1f8c3f684351616 0xfec0ad42e98fee 0x1262359c7ef05ea) (w 0xfbc2dc4b0b81ae 0x163c1ac85729623 0x2c5620184949627 0xd4a58bc4011615))) (q (q (w 0x2c661ca8391004a 0x12e43c384a1162d 0xdcc1b48564962f 0x2c762008a1c9637) (w 0x1aca58fc61b0de9 0x24c427a4b2186b2 0x2c42591c5ff1263 0xbac2cb4b25951a)) (q (w 0x2c142be856d037e 0xcc429e4b278a1a 0x8f42ef43318a86 0x1e9c25c8aa69653) (w 0x1cca553c0d90f0e 0x2cae2868b0506ee 0xaa2334c6690209 0x19ec16d4b2d8436)))) (q (q (q (w 0xd645008a14965f 0x1cc12d4a15897e 0x2a542ff4b3180da 0x2cd604a843a9667) (w 0x295a59bc2b3117d 0xc0421a4b39812a 0x2cf61f284349677 0x2c0259fc8cf0fe1)) (q (w 0x22457a4b418626 0x2d1619f849a9687 0x298403a835f0935 0x2d1e10b825894c3) (w 0xbd25a4c26105ad 0x2b6a5a5c4c50986 0x2b6e2b9857d0706 0x194e32086530331))) (q (q (w 0x13da5a6c4030931 0x1a6c4b24b4f91ce 0xc041b48b519632 0x10441d988e508a6) (w 0x1bce379854a96a7 0x5e419484b1096a 0x168c2d384f709f2 0x2a8c46d89ab1266)) (q (w 0x2d5e21e849696ab 0x15ca5acc6050fe9 0x118417a4b5b8b1e 0x2d4c27b4b5d88d6) (w 0x2bcc1ca810109f2 0x2a8c49c855d0602 0x2bce1d988db1266 0x2d7e17b84030885))))) (q (q (q (q (w 0x113c3b4811909f1 0x10b42dc476988de 0x191c34d85071632 0x114422985f312ca) (w 0x24cc2c488d509ee 0x236c5aa87151272 0x47c1d9894d1546 0x2d862aa853a8c8f)) (q (w 0xd6445782f505ee 0x2c925b1c573067e 0x12c42f98b630a06 0x15fc021804509ee) (w 0x1aa438a89391266 0x253455188db16aa 0x2c0a354c3b30a4e 0x2bb43544b038aaa))) (q (q (w 0x1f143f187ed0fde 0x1fe43f487a70fee 0x2c52354c7e70fd6 0x1f9c3548b5d06b2) (w 0x18143fa811f0c8e 0x1fdc3f187ed0fde 0x1fa42ae87a70fd6 0x13ca323c7f90a4e)) (q (w 0x2b1a354c4b108a2 0xbd2563c53b065e 0x2d62576c47908e6 0x1fe43f187ed15e6) (w 0x2d7c1c84af38fd2 0x78430d4b15867e 0x168c2d386910a92 0x1f8c3f68a851502)))) (q (q (q (w 0x2c542b94a818f8a 0x12c425a8a810afe 0x2a3c4b0811f09ee 0x24cc55189ab1272) (w 0xecc301868311b6 0x1da43fc86050fea 0x1f9c30287f50766 0x1e9c3f587f915e6)) (q (w 0x236c49985110fd2 0x22c2323c6470fe2 0x2d3a3b4c42106fa 0x1fd41d984a1023e) (w 0x1e9c32387eb1562 0x1fb408f8b548c8f 0xb5a458c5270fc6 0x5e43794af38566))) (q (q (w 0x168c2d383290de7 0xecc2c088b0962b 0x2c963fc86050fea 0x1fca5aac2b305b1) (w 0x8042dd4b25964a 0x195c30d81970ba2 0x17ea5afc7c50fda 0x2d7c34884b10b9e)) (q (w 0x168c2d381ab0a92 0xd2c1a18a850ace 0x1fd449283b30b02 0x1c2428287e30fda) (w 0x253438a88e10e4e 0x18143f98a8f0df2 0x1fdc3fc8b250fe2 0x191e32387a70fd6))))))) (q (q (q (q (q (q (w 0x1a82592c59f0c01 0x2c6402180450c32 0x65a5afc301072a 0x16e25b1c6150ca2) (w 0x14ea5b2c94d0e2a 0x181c3234b678a8a 0xecc56946478ff2 0x129c3fc86050fea)) (q (w 0x97a323c7eb0c8e 0x2dae0508b69842a 0x2ea2eec23d0bb9 0x12325b6c27b002e) (w 0x181c3234b6f867e 0xfac52b46478ff2 0x2dc654e8b5894af 0x17be2f7853504b9))) (q (q (w 0x2dc259dc3ed1675 0x2cea5b9c7f9094e 0x10f40ad473d8e7a 0x233c286832f158e) (w 0x15545908b269677 0x2dd620385ca9643 0x2bf6351893d15f9 0xb9e2e982e70a95)) (q (w 0x12525bbc08d0209 0xbd25bcc38306f2 0x85c1524b7b86fa 0x113c5b987ea96fb) (w 0x1fe458b8b7096e7 0x2dcc3f4844f0fd6 0x140c2b94b178c8e 0x10d435f86ed0a56)))) (q (q (q (w 0xd6458287f10602 0x56c2b686b307ca 0xecc577456d8fd2 0xc0459e85c48d67) (w 0x1fd42a787f10a1e 0x236c38486c10d66 0x179c2b687f311c2 0x1fac3fc85450676)) (q (w 0x1f9c3238b73089e 0x12c4586454f962e 0x236c54e86ab0d82 0x1f8c2b6c3b30602) (w 0x113c3f585af0f8a 0x153c59d87f116e6 0x2c5c3f383890c8e 0x175c10885c88a9f))) (q (q (w 0x1fe42a78b588bcf 0x12d458786f28a9f 0x15b454e86a90b4e 0x1b5c1d985810d66) (w 0x1b0435588e10e12 0x1fcc5ac86f391b6 0x2dcc58b87e70a9e 0x16bc3e287e30fda)) (q (w 0x113c3f587f90c8e 0x1fd41d98ad08a9f 0x1b5c3f587f90c0a 0x1fac2538b0f91c2) (w 0xbdc1808b3e962f 0x1fc45a9856c9677 0x166435987f31642 0x16bc3e287e30fda))))) (q (q (q (q (w 0x1aac47087090fd6 0x128458e87e711b6 0x2c5c3f487f9161e 0x2d642a2854f0c8e) (w 0x114c344456d8ff2 0x2cec58c82e90d3e 0x16bc3f187ed0aba 0x2c542768a8085d3)) (q (w 0xba43f985810de6 0x1f143f187ed0766 0x1c9c384867b0b5e 0x236c36086ab11c2) (w 0x1f9c3f584b50962 0x1fa458784a1163a 0x15b42a78647162e 0x1712174c7f916b2))) (q (q (w 0x1434581454f959a 0x1fe430382e88adb 0x10d419f869885d3 0x280a323c3ed14b6) (w 0x3f43d346f395b6 0x13cc1d486469503 0x238446d86d70d82 0x2c3e18a853a8c8f)) (q (w 0x23da58ac02b13f5 0xd545014b178836 0x2cee5438a549643 0x68a59ec7eb089e) (w 0x269417a4b3f837e 0x7a431f865a96a7 0x259434d835083d3 0xbdc540843a86a3)))) (q (q (q (w 0x1154571465b8742 0x2b8e18a8b009503 0x111c5acc06f0549 0x1c8424583e5017e) (w 0x1f8415585f5067e 0x1fcc5aa82d90ae6 0x29ec2bf85810b3e 0x1b5c27b83bd0772)) (q (w 0x297447089770d06 0x1fc42888a8f0c06 0x1f8c3f68a8715c6 0x1fac17487e50f8a) (w 0x1fdc30287f5167a 0xee41a847218fd2 0x122432d802909ee 0x114c22886d7067e))) (q (q (w 0x238452d86bd12ee 0x1fb44a68a8f0c8e 0xfb417487e50fc6 0x191e13085f086a3) (w 0x15741a8465b8b9a 0x251a1a8c6050fea 0x160447082bd150e 0xd444a3c7f31552)) (q (w 0x2b4a1a8c6050fea 0x1c843f383510752 0xd463fb87eb0fd2 0x1fca390c40312e5) (w 0x29ec2bf858113a6 0x1b5c27b83bd0772 0x1fc428888e114aa 0x1f943e287e30fda)))))) (q (q (q (q (q (w 0x2d3a4e9c7f505d2 0x1c844e94a7b8752 0x181417487e5150e 0x41c0608a408e43) (w 0x2d2c3d3878713a7 0x13dc1dc86911406 0x18f436b845308a2 0x1fbc30188e114aa)) (q (w 0x1f9c3e287e30fda 0xba43f283a30072 0x2dc61ad86f295a7 0xe84543831115a5) (w 0x1fd417487e506b6 0x1fd2390c7210c0a 0x29ec3904947928e 0x251c5b88511150e))) (q (q (w 0xba43f2860506a2 0x126a1a8cb3d0fd6 0x4418547219696 0x2c5a4a3c437086a) (w 0xd5c5ad4a7b8842 0x2c5e20188f695a7 0x28061ad8a0111ed 0x59c1fa80a114e9)) (q (w 0x252c19d835505ea 0x2cf60c187ef15c6 0x125203fc07f00f1 0x191434a4b5b8732) (w 0xd461a887f896e7 0x2dfe0f081e50c35 0x248a5c0c0970211 0xcfc1d14b838442)))) (q (q (q (w 0x2e1e187815a970b 0x1fbc1888ac502b5 0x2cee59d87ea8fdf 0x186c37a871d05cd) (w 0x168c2d381790362 0x1c6c2e942e7845a 0x34185471b8d1a 0x2e2e1bb8a169713)) (q (w 0x1c6a5c6c35b164d 0x17ec173822d0772 0x56c1f28a5a85cf 0x1fa43f788cf0aaa) (w 0x2c9c5c6833f06ae 0x1c2439382e682b7 0x1fcc2c08aa911c2 0x1f143f187ed02b6))) (q (q (w 0x114c29387f50b5e 0x1fe457187e708a2 0x56e17487e5089e 0xb9e11684130e35) (w 0x17123f7c4051535 0xb9c2fd4a9b8baa 0x2e1c22142e78c02 0xba43f287e7080a)) (q (w 0x2c9e59d844f06a2 0xcfc1ad8a5b0fd1 0x14ac17b842d0742 0x1a342cd86e50a16) (w 0x1fb41d483b905ce 0x1144229855d0fc6 0x25343938a1115a2 0x1fc43fa85af11c2))))) (q (q (q (q (w 0x127a216c2e90fca 0x2c9a372c40701b6 0x2cec0ad88e7085a 0x190a216c7eb06a2) (w 0x169c38c85490362 0x8b41dc85d30b46 0x2a142fd82e70826 0x238455487090e4e)) (q (w 0x1fc421687f30b02 0x1f143f187ed02b6 0x1fd41a885af0fd6 0xd5c461415b9676) (w 0x10b621e83a086a3 0x2732321c3570741 0x2ac40ad4719878e 0x230e46386e082b7))) (q (q (w 0x2302463c3611295 0x17342e448e7812e 0x28ae1bb8a2a939b 0x2aa628181910ad5) (w 0xea42d186dd09f1 0x2c3c2a18545167a 0x2a1458a4ad1862a 0x249437c89ab0ace)) (q (w 0x1fb42828a8f1546 0x1fd42c082e90fc6 0x2e2446f49258fe6 0x2c564a686bd0872) (w 0x3242b48025020d 0x25fc58a4b27832a 0xef434889650cb2 0x25fe25a84b109d6)))) (q (q (q (w 0x2c56226839f092d 0x2c5a59dc2f7137d 0x56c25387e90942 0x2cf617487e50fd6) (w 0x24942c08ad10fe1 0x1f9459e87f30a26 0x1fa425a84b105d2 0x1fdc3f5815b094e)) (q (w 0x2b8c3f84ad18fea 0x2b442278b17124a 0x1fa425a84b10942 0x1f943f5815b094e) (w 0x2b22568c7f705d2 0xc2c3f08435154e 0x25940008b270cb2 0x1fb427c83bd12fe))) (q (q (w 0x12c425087c50fc6 0x56c25387e9096a 0x1b5c2c082e90fd6 0x236c360862111c2) (w 0x22c2000ca8f0df2 0x16043f8800109d6 0x1f9c50087f3124a 0xba43f287f515a2)) (q (w 0x1fa425a84b10942 0x1fdc3f5815b094e 0x2c2a000c7a71562 0x1e1c00082e9880e) (w 0x1fac25387e90972 0x29d2000c15b0942 0x3d20adc07500da 0x23ea185c07b0262))))))))) (q (q (q (q (q (q (q (q (w 0x2d823c3c53b0676 0xdfc17a47c58622 0x1f861f6843686ff 0x23f2c3ed0869) (w 0xa92000c7eb150e 0x1fb606a87eb8436 0x10ea000cac30001 0x110a3f8c4870d76)) (q (w 0x7ec12c47f3861e 0x2496046895c9163 0x159a4aec33f11c9 0x143447d497f8322) (w 0x177c0a78596950f 0xdc420a8226954f 0x38c07081750366 0x16042bc880c8367))) (q (q (w 0x11a422542278afe 0x1cae25c872a882b 0x25ae15f84b912d5 0x2014558c6071025) (w 0x2b4615f87889593 0x127a58bc1a11019 0x2c9e201844d073e 0x2d5259ec1a10551)) (q (w 0x15f249bc4a7126e 0x12e43004b618a1a 0x2c5c1134b878b3e 0x204a113c7df0b02) (w 0x16b258bc80f0c0a 0x32430c4b898b2a 0xb5c11485fe971b 0x32c30b4b8f8576)))) (q (q (q (w 0x132426382f49723 0xab413482d6898f 0x2e561ab88c49727 0x2e5e15382310551) (w 0x2d9a5ccc605101d 0x106c2e24b678a06 0x6841534b9b8846 0x2e6e2868b9a973b)) (q (w 0x293a5cfc0251479 0x2c4c56d4ba18b5e 0x284e2108a129747 0x1c2e0ec870b03b5) (w 0x14f25d2c1f303b1 0x1aec21a4ba782c2 0xde41ae46bb891a 0x2eae2be8ba98aea))) (q (q (w 0x29925d6c0d501e9 0x61e02e805f030e 0x3ea040c0811759 0x5aa532c0f700ce) (w 0x143456e4bad8306 0xcec17a4add960a 0x2ebe2868b9b158e 0x171a5d8c21b16e9)) (q (w 0x1b225d9c2110bae 0x5840ea4a499492 0x3d40e38034976b 0x1384083403581e6) (w 0xc4417a4bb7818a 0x6441c185789773 0xa5447b89db05ea 0x1724338850f0846))))) (q (q (q (q (w 0xb5c441867b0b96 0x1cc05f899d0e1a 0x1134187844702b6 0x259c4ec840300da) (w 0x1e5415887b50222 0x247406d881d01ae 0x221423787768e1b 0x111c3868bbb84ce)) (q (w 0x259c48e840300da 0x6444ea470d93c2 0x143c2e685790bfe 0x2ef65ae87c293ab) (w 0x2efe4ec815b12cd 0x2d6a5e0c2ab05b1 0x127a5adc44d124e 0xfd45ad8bc380da))) (q (q (w 0x259c4ec891d05ea 0x1da45114bc5933a 0x2d6c5e283990886 0x267417a83f513b2) (w 0xf241e7891d12ce 0x1b424b43cf93b2 0x111c5e1891c9447 0x108424a4b5b92ce)) (q (w 0x267448e82f516b6 0x2f1615c878296b7 0x27645ad88c513d1 0xf3c4ec89671432) (w 0x19c439389d0879f 0x6442e482950b9a 0xf3a4e8c5790a22 0xf3e4b3891d0806)))) (q (q (q (w 0x28660368bbd088d 0x18143e14b5b8806 0x2f260508966978f 0x2d2c4de82bf0f05) (w 0x290c4cd84990942 0x143c17a840316b6 0x267418a830f1326 0x24741aa833f12ce)) (q (w 0x2f1c3df858113b2 0x2d6e1e789db13da 0x100c5e5cbbd0885 0x24741aa8967133a) (w 0xf3e5ad83cf13b2 0x259a5adc2a50f55 0x24725e5c99d1796 0xe84511c7691446))) (q (q (w 0x11345e58355179b 0x27644b3899d0886 0x13ec4ff4bcb923a 0x1ba44e344fb8782) (w 0x2472374c72704be 0x2f1c3df49c7892a 0x36c3d582b909f6 0x1e0c09384a113da)) (q (w 0x27645e5830f1696 0x1ed44ce891d12ce 0x271c24f83cf0e8a 0x111a093c91d089e) (w 0x247409383cf9786 0xae45ad412792ce 0x1efc2c089bd0556 0x111c4cd806f178e)))))) (q (q (q (q (q (w 0x2d2c21087470f06 0x143c4f684a10922 0xd5417a833f0a4e 0x2474093899d061e) (w 0x13ee4ec89671796 0xd5427d8a190931 0x259c48e8127133a 0x17342f8412793b2)) (q (w 0x259c201812689f7 0x100c4b34127923a 0x1da422149bd923a 0x15ca4e3c8f7148a) (w 0xae417a8b7913a2 0x1cc22387ab0842 0x2d2c3c1806d01b6 0x127c05f89c7061e))) (q (q (w 0x49c4ed89bd11ee 0x24744ec8967133a 0x2c02093c5270f6a 0x1eec18a899d177a) (w 0x24741aa8967024e 0x1da451749bd93b2 0x252c48e899d1602 0x2efc4ec8967062a)) (q (w 0x49e09387bb137a 0x22124dec06f0b91 0x49c26d897308c2 0x22124e8c9d912ce) (w 0x28be1aa8a1996ba 0x136c4b9815b141a 0x259c4ce891d024e 0x288c4a54b5b93b2)))) (q (q (q (w 0x14ec19d82f506aa 0x271c4e88b5b0a26 0x267418a8a7512e6 0x271e48e89d912ce) (w 0x259c2218bcd0899 0x2764517899d13b2 0x26744b38443123a 0x27524e8c12709b6)) (q (w 0x20742e585c90572 0x2d2c3ca80db00e6 0x2de424a80bf0942 0x136c4ce83551442) (w 0x274418789c7024e 0x275648e896713b2 0x276c53d8a1b1419 0xc3c4ea82f5123a))) (q (q (w 0x26744b389d913a2 0x286c2878ab29437 0x271c4ce89d505ea 0x259c4ec89d1061e) (w 0x286e210849893ab 0x288e0378073088e 0x2f02517c91113d1 0x2d6e0ec82a503ba)) (q (w 0x2d6c40e80c3139d 0x2844298815713d2 0x1c0437d86830c46 0xe7c51781910ad6) (w 0x43c24f89e1067e 0x111c3ca806d1792 0x220c17b84210986 0x266c4f6812709b6))))) (q (q (q (q (w 0x27744e3899313aa 0x27644e88a23134a 0x111a37dc967123a 0x1bec24c806d1432) (w 0x49c26d891d133a 0xf3a37dc96705de 0x247437d89db14f6 0x23da1e7c9d912ce)) (q (w 0x221237dc3551746 0x49c26d89cf8c0a 0x220437489fe93b7 0x1c3440e82b913b6) (w 0x1e5403680db00e6 0x127c24a84a11696 0x1bec4cd89ed05ee 0xc3c1e782f506aa))) (q (q (w 0x136c4ce896713a2 0x276448e8511024e 0x100c4e3899313aa 0xbd2093c967123a) (w 0xcbc1e7ca211436 0xb2a374c44d088e 0x1c360e086fb8462 0x127c24d841d16f5)) (q (w 0x9dc12d491d865a 0x264e4d983a492cf 0x17f247fc8ff0749 0x100c502499b8b0e) (w 0x26ce20085ca933b 0x177a4e3c16504b9 0x59a4e8c4230bc6 0x59e29d85430306)))) (q (q (q (w 0x15ca4eacbbb1009 0x150a4ecc57d167e 0xbdc29849db862a 0xe9c48e83a293bb) (w 0x278618982f4923b 0x27a616e8b730611 0x92a2dec7130b79 0x2c3c44449ed8406)) (q (w 0x29d250cc51f0a42 0x23fe18a88f311fe 0x10f620d843d1201 0x92a50dc3150a81) (w 0x165a511c67b0cca 0xc4c1e74a2f8392 0x2e121e7c44d088e 0x1bc12c4b3f8752))) (q (q (w 0x17225b9c25d16b7 0xad41484b7980e2 0x16042fe4b7b83fa 0xb401789c49747) (w 0xbe28285ba805b 0x2eee2ba83790af9 0x1e525dec3010729 0x30c3cf4bbf857e)) (q (w 0x15d25e0c8270f7e 0xecc1c94bc78b22 0x15d451782a69793 0x27dc3014a2f9776) (w 0x185c32a49f78566 0x23b40aa4bcb832e 0x1ee40aa4bcd8f72 0x2f460cd8154979f))))))) (q (q (q (q (q (q (w 0x2f4e2e3841f0e75 0xc5a5eac16b03a9 0x14342a14bd78662 0x2f6e11a82a297b3) (w 0x7525eec0750b91 0x1c2a5efc18502fe 0xa9a5f0c1db033a 0x2f6a5f1c19b13de)) (q (w 0xf044284bdb845e 0x181c4154be5876a 0x2fa61a3839097cf 0x7625f5c4051409) (w 0x12e43c94bed82fe 0x14144054bef894e 0x2eae0d08baa97e3 0x2a4a5f9c1a10af9))) (q (q (w 0xbb42684a938b9a 0x2fbc4d64bf585d6 0x127c03b82a4935b 0x2f743f54bf781b6) (w 0x2fe62c087bc97bb 0x2fee1ea83d905e9 0x13da5fec19d178d 0x69c5ef4bff8766)) (q (w 0x6405a41a78292 0x236c35583929803 0x1eca601c4df068e 0xd1c2454c05868e) (w 0xf6e1ed82f4980f 0x1e9a604c0d90931 0xc645804c0b833a 0x240e2c08902981b)))) (q (q (q (w 0x233a607c4a70f65 0x2762608c33b065e 0x175c10d8bcf02c2 0x276628685c50b96) (w 0x155c29e81610f4d 0x2b3428685d7179e 0xd5c56247a78a1a 0x1ee43d381bf160a)) (q (w 0x2eec56247a78622 0xc4428687b90f4e 0x2b162ab853c8f4f 0x164c4ecc9d9179e) (w 0x175c17a8357160a 0x1ee43d385c50baa 0x28d23d3c3110a1a 0x5240ce8a358ab6))) (q (q (w 0x1e9e3d387c2959b 0x2f3a5e2c0f91789 0x101c1ae4c0b9816 0x304c3028adc9827) (w 0xc5c3e187a705d6 0x2762609c7a7080a 0x1f0c2868b05037e 0x14f40b08ac093b3)) (q (w 0x1f0c2868bcf0aae 0x1e0c36a86ac9583 0x1a43da80f9115e 0x1ebc17b860700e6) (w 0x6f40cf87ab03f6 0x1ecc30287bf1582 0xcfc1ac837706f6 0x1ee417a8bbb13b2))))) (q (q (q (q (w 0x1f0c2eb85d50f4e 0x2f1207cc50d0b96 0x1c9c2fd85fd0942 0x23842bf81cb0392) (w 0x52447a819d0aea 0x18142cb46d58a1a 0x1eac36a8ac10aea 0x254410d807300d2)) (q (w 0x3e417585550626 0x17342eb8c130b96 0x3e63e187a70a1a 0x153a36ac2ef06b9) (w 0xbd207cc50d01f2 0x153a2c7c58f0aa2 0x302c28687c30bae 0x233c28685430306))) (q (q (w 0x84c20f47a781f2 0x1ee45e3858f179e 0x3e446785430306 0x23d628687a70aea) (w 0x254617685d5150d 0x2544119855505e9 0x233c3dc80770b8a 0x14343d38bbb01f2)) (q (w 0x1554553495191ea 0x25442e3841f05ea 0x1e9c2ba8bbb11ea 0x1ee428680f9119e) (w 0x1e9e1ad83a281f3 0x23d61e880490745 0xb1e163814f0591 0xb2628288f11545)))) (q (q (q (w 0x156a3f8c3ed0fe1 0x115444248f1866e 0x1df24a8c8670f02 0x172a4ecc87f08aa) (w 0xce400d4a878a1e 0x2f1607c87c09583 0x2f1e0c4818303b1 0x302e17583611165)) (q (w 0x26b25bbc10f16ed 0x6a609c4a10932 0x4bc3da4c158666 0x1ffa48fc91f0e8a) (w 0x2f260bc80f0766 0x2bb413c8c19810a 0x11962328a129837 0x202509c4250bb9))) (q (q (w 0x13743f040818582 0x29a626f8a688fc3 0x178235ac4df0d69 0x135c35445e189ce) (w 0x245e27089168d53 0x236a5c0c4e51701 0x148c2c74c1d89b6 0x8ce4d082328b1f)) (q (w 0x1c6a4d0c2e113f1 0x137c39e471b8a3a 0x27e60a08bca8e7b 0x306a4b5c12912d5) (w 0xbac3924bcb82a6 0x23be28d88ee8e4b 0x1aea49bc4d5126d 0x139452046bb89ba)))))) (q (q (q (q (q (w 0x1a76273869c9483 0x2a025afc4e716bd 0x13743f244d789ae 0x2a0626c8bc88fcb) (w 0x2f725e4c4d917fd 0x136454e4bdd8436 0x296626f8a58953b 0x11a26ec4dd0fe1)) (q (w 0xd823f8c6130c52 0x177c2e34bff8922 0xd6c47a4c1b883e 0x30862508498983f) (w 0x2472611c5050a59 0x14dc5d64c2586b6 0x30a61ba835c984f 0x30ae36c896113fd))) (q (q (w 0x1aea616cc0b0635 0x30be1d182f7067e 0x30c629e83310ab5 0x152a619c0490749) (w 0xedc423454b963e 0x83412c4b1f8eaa 0x15d45dd8596986b 0x30e644b8154986f)) (q (w 0x2dca5ebcbd70a85 0x1f8442c4c3b82ca 0x15aa61ec88310d2 0x6843244c3f868e) (w 0x310e1bc85949883 0x2f4a622c09f04b5 0xfb42dc4c47842e 0x312e28f81549893)))) (q (q (q (w 0x21da626c20b02a9 0x2d8a627c7a3095e 0x314e0158c51835a 0x2f22060c0c10c31) (w 0x36424d4c2b9856 0x27fc37b8a0e98ab 0xa9c1618c4c8def 0x3541504c578552)) (q (w 0x316e5bf869098b3 0x285a62ec21504b1 0x317e223844d065e 0x31860b2806d04bd) (w 0x16ea631c06d0551 0x7142ba4c658e26 0x59412c4c67986e 0x30861f28c2098d3))) (q (q (w 0x2a4e2448a930bfd 0x236c47086cd0e4e 0x31b618087ae98d7 0x1ef2586c3011619) (w 0x93207cc7c101f2 0x2f7c6254c6f8406 0x2b3c53e4c7197b6 0x110c24783a0959f)) (q (w 0x31d6446815498e7 0x1e4a63bc84b02a9 0xd1c4344c798186 0x33463c4c7b908e) (w 0x25c046877298f3 0x31c066878298fb 0x1eac0478818818f 0x23c4004c7f8eda))))) (q (q (q (q (w 0x15a263ecc7d0ed6 0x21ec0aa4c818df2 0x222644481549907 0x1ba2642c33f0ad1) (w 0x139c46546e98802 0x232e04b824e89cf 0x255a643c0c316ed 0x15c45264957812e)) (q (w 0x36c37284070552 0x311c2f28a7c9913 0x322e2f285c894fb 0x3236133811705ad) (w 0xa4414980270331 0x8645bc825a991f 0x2de60378b789923 0x51a1c2c3850b2d))) (q (q (w 0x324e28e81710452 0x1c7264ac6c11879 0x88c10385d30cc6 0xce402b801a840f) (w 0x325e10b85c88cc7 0x218254fc077153d 0x140c2bf855f0ae6 0x1c9456f455f867e)) (q (w 0x218c1d483b31086 0xacc62088188e4b 0x12c43464c998556 0x32761ad88569937) (w 0x1ec253bc2bb14ed 0x7243244c9f823e 0x32860d08575186e 0x1c45264ca38fce)))) (q (q (q (w 0x329e0c88568994b 0x75c1d181911909 0x2dfc38e4c858092 0x32ae64f82da9953) (w 0x219c30381270c05 0x328c40c4cad8d06 0x32c664f8b54995f 0x32ba64eca371939)) (q (w 0x181c42c8cad1962 0x140c43088670c0a 0x1c9c5928b4e995f 0x8044774b2591c2) (w 0x22bc0c8832113ee 0x20bc2bf855f0aea 0x24e442c85030f9a 0x218c30381271546))) (q (q (w 0x2d422afc8670c0a 0x157c2d18a850a52 0x20bc4328b711086 0x2a8c49c89ab10b6) (w 0x215c3928863024e 0x1814303885910c2 0x14a6281852710ce 0x195c5bf8221191d)) (q (w 0x14a42d7850b0dce 0x12c442b872511d2 0x188c59284a7096a 0x149c3e6885b0c06) (w 0x20640f281e1024e 0x327c65682d71942 0x1f9c64c860710b2 0x219c3028863195e)))))))) (q (q (q (q (q (q (q (w 0x27fa294c50310c2 0x19ec1598b5509de 0x157e3848a0f0e4e 0x32140f581ef12c5) (w 0x157c40c8bb30fce 0xecc1e088430ea2 0x1c2437e8a0f0752 0x49c28188e11546)) (q (w 0x218c2c0860710b2 0x141443288670c0a 0x8a438d47258a52 0x17f416b84b50962) (w 0x1a42659c58113fe 0x1c6a65ac4b50962 0x2a5c52a83b90826 0xaec5bf8cb5169e))) (q (q (w 0x1c243938a851966 0x32ce2c088e10cf6 0x321642183a91909 0x32a61148ca90ba5) (w 0x14143928c9f1965 0x1f3442d882f0a52 0x218c3038859024e 0x30da294c8670c0a)) (q (w 0x2d6c4e347258322 0x32ce303886696b7 0x1c7a64dc4b51935 0x32cc42c8cb1024e) (w 0x32c630288668e3f 0x9ac40089a90ee5 0xaec15e861b04ca 0x216c655826105b2)))) (q (q (q (w 0x323a3b9cc9f0f9a 0x327c16b82210ce6 0x216443181e116fe 0x216c3038605024e) (w 0x19ce15986570f9a 0x1b9c6578cad10ce 0x328a283c5290a0e 0x140c28388191962)) (q (w 0x49c470450790c2 0x32be4338ca38c0e 0x181c651855f10b1 0x32e62838867196f) (w 0xef4481832911d1 0xb5c1148b7f196a 0x1c9c64f89ff0bfa 0x181c651812710b2))) (q (q (w 0x16043e6885b105e 0x218c65c88671977 0x20641598cad0a0e 0x32ec16c4cb99962) (w 0x181442c8863193e 0x141c4338cbd8c0e 0x5ec2a54cbf995a 0x32ac50785a5077a)) (q (w 0x33062c087cd10b6 0x32165e48c8509ed 0x12842538c5510ad 0x6442b4833f190a) (w 0x79c3f387510c92 0x2a8c37e8cc103ba 0x1b5c3848c9f0b02 0x328c093885910c6))))) (q (q (q (q (w 0x1e4443386070c0a 0xaac15d82bd057e 0x141c6568cb9197e 0x154c5d345078a52) (w 0x35410782a48a53 0x30c40c68b5a990b 0x5725adc92d02ca 0x2f1c618400f801e)) (q (w 0x17ac5b94cad8a7a 0x32fe4968cb982ca 0x327c0938c99117d 0x27ea64cc60710b2) (w 0x129c25a84b10766 0x27fc5078a850056 0x25844d586c90ace 0x157c33e867f1362))) (q (q (w 0x157e2c082b316aa 0xaf42a4802b16c5 0x169436485670576 0x19ec38486fd05b2) (w 0x157c2c088e11546 0x32644308cbf10be 0x181c0938859193e 0x141c3e6885b105e)) (q (w 0x2cdc40c455f90ce 0x327c09385991942 0x314a33fc60710b2 0x1b242b3826504c6) (w 0x19ec37e8cab05b2 0x1f3442d88e11546 0x218465b85810a0e 0x49c42c8c9f0cfe)))) (q (q (q (w 0x2dea33fc8010c0e 0x19fc43348018322 0x115c52a455f8abe 0x19bc64d868d04da) (w 0xaec15e863f028e 0xb6419383b902f6 0x19ec2d285a71956 0x20bc55188e11356)) (q (w 0x327c09387cd10b6 0x2ba233fc60710b2 0x104c52a49fb81b2 0x51c64d868d152e) (w 0x98c15e83b9077a 0x32ac65e8a0f04ca 0x216433d8709193e 0x20bc3038ca3024e))) (q (q (w 0x2ba62c087cd10b6 0x1f9a64cc3fb05e9 0x27ec3c8455f8abe 0x128425384b910ae) (w 0x1d4402487a693f7 0xea41d983c11086 0x210c1908b189957 0x129c25a89fb196a)) (q (w 0x216c41784f909ee 0x327265bc6a110c2 0xcfc2b882a7017e 0x32f620389ea993b) (w 0x32fe0b280490e15 0x173c52a840b16c9 0xee41de8691196a 0x327c3b98939196e)))))) (q (q (q (q (q (w 0x20bc09388591546 0x2194659850710b6 0x1b5c33d855f0a1a 0x218438f8819195e) (w 0x169c2fc84f68ee7 0x327434c852a9967 0xb9c37689770b36 0x216c4178aa3151e)) (q (w 0xef41dc83a90a0e 0x13d41d9884313f6 0x32cc1d9884313f6 0x216464f82d90556) (w 0x16bc4338607024e 0x20643b9885f0a22 0x1b5c33d855f0e3e 0x218465787270e12))) (q (q (w 0x1604574867e8abf 0x21922afc55f10ce 0x2c445ca88f71932 0x168c58c85f31086) (w 0xc7447483290642 0x1a4435086b71956 0x12d4258867310ae 0x1a0c38984a1094e)) (q (w 0x2a3c59289ab1272 0x20bc1598aa30c06 0x1d44283885d10b6 0x216464f812703ce) (w 0x21842af87e70c0e 0x27ac2508b248b37 0x215c06d82a900ee 0x210c3d883b30e6e)))) (q (q (q (w 0x19240eb82ab0092 0x327c2cd88190342 0x774303812710b2 0x157c0f387510fce) (w 0x314a2cdc86710c2 0x1b242b382bb0566 0x2a8c33d86fd1976 0x181c09385811946)) (q (w 0x79428387cd10b6 0x141e433859b0abe 0x13da2afc6fd0acd 0x984458459b894e) (w 0x32c4431467382ca 0x85415445078a0e 0x1a66064860c8cff 0x143438fc1611589))) (q (q (w 0x1636320858c8ea3 0x19062c0855f1545 0x1dce26d811f15ad 0x2d3a3e6c3210a55) (w 0x25dc54947e7876a 0xe40ec485992c2 0x217e64d814690bb 0x74a458c4bf1641)) (q (w 0x55c33341d382ae 0x199e0eb81d90322 0x18322cdc3c10b35 0x11430649fb8126) (w 0xc943434a938192 0xdc400f84190012 0x41427a84f70bfe 0x1c9c07180e1020e))))) (q (q (q (q (w 0x19c431886211266 0x30c25c82930cea 0x19a200fc4db0572 0x38626d80cd094e) (w 0x752071c3b918b5 0x192c30a437182ae 0x14c4191854c8833 0x1a6430a454d8a5a)) (q (w 0x2b16285852c8c97 0x2162574cc7d0f61 0x96a588c4a7019a 0x25545884b2597a6) (w 0x6742bc4b11819a 0x1914362845a97a7 0x6ec0e2857898a7 0xf6e1eb83da838b))) (q (q (w 0xe4262dcb830521 0x1a441a982fb075e 0x2244604c998d42 0x327e1008c8e993b) (w 0x17a651c65716fe 0x14142df4cab8062 0x32c600c80b8995f 0x141454786f90ad5)) (q (w 0x1bd637a854c9967 0x32de118823504b1 0x2dd265dc2fb0a55 0x57c5b94b758432) (w 0x82633082089983 0xb2a330c4a710ed 0x330e15282a9037a 0x34e309862d01a5)))) (q (q (q (w 0x331616e82e10875 0xe40ab81d90001 0x50c1044cc783ba 0x9940f182da8413) (w 0x332e25385fe9993 0x1e3a2c9c5930af1 0x98c30a4ccd857e 0x10c02280d2999f)) (q (w 0x114c1d786b899a3 0xe45c046b985f2 0x335625c87a299a7 0x2f943a783b30ebd) (w 0x15062ab85408e9f 0x75a599c4a71665 0x33660cd8cd783d6 0x34a4e5c9cb1025))) (q (q (w 0x2443b34cdb8f9e 0x76266ec42b18fa 0x291a66fc1ef02be 0x1222523c73f0952) (w 0x236c56586cd085e 0x129c3a9442f94aa 0x338e15f879e99c3 0x33963cf80c510e5)) (q (w 0x1a42673c3b50e6d 0x10ba259c4b70966 0x7ec39a442f819a 0x215c04b8802896f) (w 0x33a63108bb690af 0x17ec2ff836f036d 0x7d60fa8caa836f 0x2d3c4bb83670915))))))) (q (q (q (q (q (q (w 0x32d22fdc4a5151e 0x3343fd4cab94ee 0x33b601980f299d7 0x33be261808701e5) (w 0x1c6a678c085016d 0x80c39a4cf3864e 0x184c31680ce99eb 0x122c52b8488819f)) (q (w 0x295e18085308c5b 0x2f3a67bc0230c2d 0x214267cc2c30582 0x2da67dc84f0b02) (w 0x23a267ec473010e 0x16fa67fc453075e 0x21c2680c20307da 0x71c0794d03894e))) (q (q (w 0x128424e41c7858a 0x34161f48686893b 0x1232534c4a914d1 0x552683c0cb069a) (w 0x44c52341bb8376 0x342652e8802948f 0x1d9a685c12d0efd 0x1d92686c11f025a)) (q (w 0x1e0a687c1190226 0x48e68787670246 0x226a687c89102a9 0x3344154d118602) (w 0x55268ac8771a27 0x1d640aa4d1790da 0x346e25c878e9a33 0x22a268ec4b90f3d)))) (q (q (q (w 0x347e27b88550766 0x23a2690ccfb0c01 0x14e42264d238766 0x349e177847c9a4b) (w 0x28643c38b4111f5 0x14ea47dc527062a 0xc542254d298a42 0x294604d8a509a57)) (q (w 0x27c6228069016d 0x34be1e08a0e9a5b 0x552698c581152d 0x11544314d338f32) (w 0xf043cf4d358efe 0x27fc4394d378e86 0x27664ec88609a73 0x20663b684551031))) (q (q (w 0x34ee3b284550f21 0x16c02f83390039 0x2ffe1bb8bfe8673 0x324a0e5c1cb0709) (w 0xb046424385827e 0x33761208cdc9927 0x2fa25dec4e31779 0x13846834be989be)) (q (w 0x2b3e1058ace89c3 0x166a644c21b1911 0x14642a5459b89aa 0x2d8e0a08b628a97) (w 0x1c3a628c14118a1 0x146c2c6470f8436 0x256e272895a8b1b 0x291a66dc83119b5))))) (q (q (q (q (w 0x136c3344a4789aa 0x7e089801e89b7 0x274a334c1431385 0x135458844e589ca) (w 0x274e28685c49387 0x2cca588c4df180d 0x4a439544d589aa 0x137e26f862c8e57)) (q (w 0x2c3226cc4d91931 0x6fc0aa44e389c6 0x2c361e087528c5b 0x1eea599c58110fd) (w 0x33144174c0798da 0x32660e48c3698db 0x27a6296801313d1 0x2b82087c10f0f29))) (q (q (w 0x30c1494ae185ee 0x113c57a4cc58572 0x34f60ab870a9a0f 0x133a69fc2151575) (w 0x1b45ac4d41823a 0x351610c8aba9a87 0x306a6a3c0a112d9 0x5a451c4acf959e)) (q (w 0x20ec4774169842e 0x24c46654a398fae 0x1dc12f4931894e 0x1ec09880b29a93) (w 0x19fe0d0867e9a97 0x3536094811f0f05 0x1eea6a7c11f0f5d 0x27240594d51823e)))) (q (q (q (w 0x3546a649c9816e 0x355600c805c9aa7 0x33de0a3800919ed 0x12226abc4e90c15) (w 0x341e3668a551a0e 0x57c11b80af0505 0x35143f7825f00f2 0x2be0508219080a)) (q (w 0x1f0a11bc35b1211 0x5142df4d59823e 0xfb46574d5b8286 0x6842878ace995f) (w 0x3242567c2170552 0x1b842e686831692 0x129c15984f51262 0x7c40af81d49693))) (q (q (w 0x2d362508b4c9abb 0xe8255bc077156d 0x1d42e54d5f8e32 0x128424a4d6180e6) (w 0x1ef458887ae9ac7 0x359e2828c3e9acb 0x1ee26b4c7470995 0xacc4e14d6b823e)) (q (w 0xfb45b74d6d9282 0x1ba25b7c8671212 0xc1c59a4d6f8142 0x88c102865f000a) (w 0x1b3438a84e10b7e 0x236c4a68b650d82 0xa1433f88a50a0a 0xfb442087dd0482)))))) (q (q (q (q (q (w 0x246401c8b6e8cbf 0x246606686210d9a 0x6d40ba84550c75 0x2e3c30082d7127e) (w 0x47c15984a716aa 0x1a0439787c3019a 0xfb432f882b1232 0x1f0c44f824110ce)) (q (w 0x197e43b88ab0ff2 0x113422581d10879 0xb2415582f70542 0x229413081570ee6) (w 0x85433f8d3f16d2 0xa4a21ec0a1112e 0x1a0433a82d711f2 0x33415984a71a0e))) (q (q (w 0x197c050843d1056 0x1fe43e1811f113e 0x10ea21ec8771156 0xc04228869d1672) (w 0x1b041f6873d19fe 0xacc415465f91b6 0x9843b982ab136e 0x219c0508a05156e)) (q (w 0x22ac21e88550cbe 0x47c44f88950fba 0x241a21ec8770f86 0x19f44a882d704c2) (w 0x20ac1598d6d1692 0x21dc21e8acf015e 0x1fe43e1811f09d2 0x10f610b891a815f)))) (q (q (q (w 0x7640ed818517a1 0x197e303898e89d3 0x280a47cca310929 0x2844ce437986f2) (w 0x1e1e69487869233 0x27aa468c0a111a1 0x181c4c6491b8806 0xd54513493f824e)) (q (w 0x12524c6c127112e 0x49c303898d085a 0x100c50e442d927e 0x10b6093865f085a) (w 0x197e2338897144d 0x225c4a7498d824e 0x263430388f907ea 0x49c49f842d078a))) (q (q (w 0x10b60938607131e 0x262a47cc357144d 0x10b60938607085a 0x8ca4c6ccdd15d1) (w 0x225c17a499d880a 0x181c27e8c73061e 0x24fc09384bd097e 0x13fc21644bf885a)) (q (w 0x181c4c784bf024e 0x2672216c98b024e 0x10b225fc50f0e8e 0x28e2093c1270c0e) (w 0x70c01b442d8b02 0x27fa27fc05d00c2 0x2784456493f857e 0x24ee2e6893a9317))))) (q (q (q (q (w 0x209a4c7c5810ad1 0x26763c58825127e 0xe9a4f0c93f101d 0x75c0004a1d86c2) (w 0x21c2513c12703ba 0x25dc2448a319a72 0x1d0a51cc12712c2 0x1ef2567c11b0222)) (q (w 0x2ba63d987af14b2 0x2cd609380cd0911 0x21fa59ccd4f108d 0x2bd451c4b49823e) (w 0x47c3d94a398112 0x2dbe5a487bc95eb 0x1e4a639c93d1621 0x1d9266ec7b30222))) (q (q (w 0xa2c4ff4cff822e 0x1b3439385691622 0x2a8c46d88e10dfa 0x31aa683c1270b02) (w 0x134225bc127096e 0x2cac28683830e8e 0x323404688ba9a53 0x255442c48bb824e)) (q (w 0xbac17684ca92ab 0x353e57a88689a73 0x2cac28683831ad1 0x19f433889549ad3) (w 0x33425b49558cf6 0x35b625082b30f86 0x35c630288770c0a 0x12da6b9c2b31a41)))) (q (q (q (w 0xd1c68344b78566 0x25846b987bf0f7a 0x49c6b884a1151e 0x189609386249a0f) (w 0x341c25bc0cd096d 0x49c4aa4d078942 0x54c28f8c1a92ab 0x35b66b688769ae7)) (q (w 0x34a46b48523098d 0x35b46838b2b0ada 0x12de25b87ae8adb 0x88c38d83291975) (w 0x15e428181910522 0x2a7426a84130ae6 0xcfc1a083830566 0x1eec3df87ad0f6a))) (q (q (w 0x107459a84870996 0x2ad409384a107ca 0x341c3038d39096e 0x253431189771422) (w 0x12842b68603151e 0x49c6b68d710b5e 0x15b63038d6c896f 0x102c1d583af1341)) (q (w 0x1acc17b8b669343 0x26c44d58be90aca 0xecc393872d0d46 0x2cae1a389ff0b02) (w 0x270a5b3c2771889 0x2fe43df49c39282 0x2d3e0938b4e97f3 0x21a41d984a115ea)))))))))) (q (q (q (q (w 0x12dc43988450ada 0x49c57e44b79ae2 0x2bf60888cfe8adb 0x2202622c4fd096d) (w 0x9846a24b339666 0x22ec4aa880515e6 0x1ddc15980cd022e 0x11bc25088690f6a)) (q (w 0x25546868a5492ab 0x113c2508d6d08de 0x12de09384b7188a 0x255642283b310e5) (w 0x49c52a8a9d1a15 0x32ee1a386c8988b 0x15b65e4856d0dad 0x35343ca81110f69))) (q (q (w 0x1ec04e80b499ff 0x1ebc1d987be9a0f 0x35361d98d0a9a8b 0x13326b6c1270001) (w 0x140c65d4d718c12 0x1c9c1f289b10466 0x209c15f899d0c4a 0x8ce40b88250f16)) (q (w 0x189609389cb15ad 0x2bf43b381210f05 0x16046408a8e8243 0x333415f879d068e) (w 0x338c15586490322 0x8cc3f781270c4a 0x13f425084b71ae2 0x2b2a119c121099a)))) (q (q (q (w 0x18960938a8f1472 0x339406287290f39 0x189609387c30c4a 0x128431282bf0f45) (w 0x35c411984cd08d2 0x1efc54a893e8467 0x189609381110f7a 0x296437c85cd1491)) (q (w 0x1ca61a38a8f1a62 0x18943c7879d0f3e 0x35c42508233024e 0x10944de8c5e8467) (w 0x8cc17982ef083a 0xbce20e86ea8467 0x2b0a312c4b71055 0xddc31286eb92de))) (q (w 0x34a417984d10706 0x8ce5fa84cd0466 0x12846b88a951461 0x49c1198793057e) (w 0x133b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425502),(2,1805979736741068806),(7,1324114368224616471),(15,247617326743437667335059791901),(22,2028404384167864260245419238465542),(23,13651113095330943262770),(26,66498447071048940483936400),(63,7859258829188887683222),(64,990894734506721437),(87,74961887300266249641795678),(96,123615100178952994481725446),(99,85768014356507),(103,163425615864568328805763072006),(105,222849156487367541195838406662),(112,29319808793396580555415574),(113,18777373921608059924081185396179214370),(124,127001244287006),(135,8264843959342521901081),(144,10470228001),(145,85772108308513),(147,95),(163,14905419600110310195234),(173,127008023109787),(174,1324114368224616454),(177,1085494518957400233),(179,1040455772025569454),(180,8966153550553756844182),(185,891425031278863905493223014470),(190,96218677321870),(195,62871485144761566481203340),(203,1342104577746755594),(204,1342130966025822218),(211,1053944579802652841),(217,212523165492200682788326650029407069528578917757329434),(219,63140682836628136580608174587552268354),(220,128452353101016640017219596),(221,1026919682966642856),(226,129206173704365),(227,544750745893543643508466991252),(229,16108069005),(233,792729753094307879),(244,277328793864097631546246447120),(250,72845455256526777952116878),(258,1378133375436881971),(259,526983834202718259),(260,34456821090472030252384262),(275,7453326878972119457846),(281,614091709883532988582043287643),(283,8671005662968670707854),(319,136351858475160),(320,120410080493651),(355,12685099164),(356,4243233078744483151910),(362,175925820325936),(371,7707597932361278720592461202784322),(372,133605428519069),(377,69521536658088076288573640),(388,12027664488512367419398),(389,8117414155484147163281),(390,12027736550504451858438),(405,127243279833567804797796360),(408,127008761258150),(412,53198934889711963091353740),(423,12175256455500821782538),(424,1058459725644046478),(425,12175328519691929477130),(440,96768768688167),(444,130306893635789),(447,1067478470241165512),(450,1819518574713471015),(487,69823878784448976383066262),(493,1085492868750647441),(503,1522266157846528083),(504,4206317070399367184467),(505,1522279352254496851),(522,1013428126947156118),(524,10884029392041627942946),(527,133605831123122),(534,70726329902555008782991400),(535,240188780772735502077399400479),(542,8966158060200966676649),(546,8412683686993852940441),(562,8412728729038447386839),(568,1026944424662892697),(590,986403780672307293),(601,123314123386407213708361757),(603,8966113035201688485947),(607,9150679563927685931223),(611,1026944424931295389),(614,123160135155868),(615,106389641527148872540094481),(618,63778184716348),(619,12618009843415447429145),(620,4549806655356813774617112663118893514687528970),(621,29319845686869884500394006),(622,34760011924705551143452694),(623,57491443542417847953778846112267059206),(624,12765628834200420605963),(625,3813882065134531181969828853543102339344777250),(626,8296213655892576140887563882962958),(627,23879015370781403396653070),(628,68915671633582329186009230),(637,1121523865061097589),(639,62871669612204502599975048),(643,1753174),(644,194621209362531),(645,194621209395299),(647,15705358563),(648,16242229475),(649,16242262243),(660,1085494518957334697),(672,1121523314097201318),(677,31738066224962816010682402),(678,108816532138533191453835302),(679,16376553698),(685,1117024664621220008),(687,1914089222441812010),(694,4381532822761387011935585539014688),(699,8670987641972487217325),(710,277331515939561726010775109666),(711,8892398125847945208020),(713,1058458625931321514),(714,130307833036972),(715,131957301805228),(717,12987016787981838319633),(734,1878064824006098994),(745,1675403390463148084),(750,134706416484541),(751,136355885252788),(752,10551893412126692425745),(755,1121529911972421813),(759,75264229494205337832972438),(765,3579091738697572548634),(769,3539038),(774,1751936541212622854),(775,1860046026913366058),(776,1769950939722104838),(777,1787965338231586822),(778,14315123789751604543522),(779,1823994135250550790),(780,1842008533760032774),(781,15089887040847405711394),(782,3449143),(783,4169450593402606714912),(784,3514655),(785,3547451),(786,74962366929142210520268986),(789,3547417),(790,1067478468093370536),(792,3514653),(793,3383583),(797,74955503988154381854113816),(798,3547423),(799,14499591230488700059682),(800,508965588342390826),(801,1058460275534569670),(802,14499591248083033849922),(803,1121530463204868153),(804,12617998506),(805,16616688732437931716369072554770653190),(808,3186987),(809,262473513392650549699564290058),(811,3350827),(812,3187015),(813,1121523865060548665),(814,3186995),(815,123709622509772),(816,136354072371293),(817,114910240563337),(818,3383607),(819,435807789572207562141324427286),(820,2028404386284037923462673126735878),(822,3547447),(824,3383611),(825,1040432130981044275),(827,11437373169657520209951),(828,136355885326525),(831,1058448729051619482),(833,3547457),(834,3219787),(835,247613398103517356855681695750),(836,14647165200672710262850),(837,74962366992199753001500882),(838,14942313105852063088706),(839,10551929453568162258970),(840,15052993570294320398402),(841,396364600662482975),(844,117570471193471488694116358),(845,3187019),(846,27506272499040244306853919),(849,3383631),(852,1585320400987529296),(853,3514703),(856,3187027),(857,13577312603838975057999),(858,100949254004974105169363023),(860,3579060206902842753046),(861,27506309415048039130251290),(862,3449175),(864,3514711),(868,1630365194696540234),(869,73752592536779443454320793),(870,3514715),(872,2028478672963555933725056765018140),(874,119861063303371),(878,3023201),(879,1441184320109936669),(881,16617155289764583561958767352223170594),(882,133605361270971),(884,8966144560948835467414),(885,1062978719776850107),(886,3481959),(889,1080993118353580234),(890,123323641973908741550309414),(891,4169446096401391386672),(892,3416427),(893,103915862720668),(894,3481963),(897,1085494518957662409),(898,120960977641626),(899,1053945129088696474),(901,1053944579131490446),(902,103915862761628),(903,1099011915446182062),(904,986402131606118542),(905,3416435),(906,3449203),(908,1085492868750647503),(909,35365286459720864111280180),(911,1121523315976298665),(912,8412701696994047139994),(913,508965588073840688),(914,1080993118353195051),(916,73446412987686224071974991),(917,436900846807482397),(921,8707921672962785788108),(922,423371354281492506),(923,436899197002973215),(924,423388948615282714),(925,136355885252793),(926,4243215057748501389391),(927,86441553801710807428620317),(931,133605831188693),(935,1080977169931051089),(936,9187573052624927580329),(948,125359158403281),(953,53330340937759),(963,9150666051479267909830),(979,1058466322915647630),(994,1121523315976560841),(998,13208337187768711716937),(1008,12618090910408166268950),(1010,12618090910408166268998),(1011,3579091739247462580241),(1013,133603280773274),(1014,133603280773277),(1015,133605160050871),(1016,23576488605834182997917702),(1017,972895731106570441),(1024,1414224295198384181),(1036,7896044216647773003834),(1067,8043744286519219970071),(1068,1032515441575013017177448480794),(1070,96768768655375),(1071,2028481148842970340620963707944994),(1092,1035926881885814886),(1110,1094495120471548102),(1111,12322934001327489499206),(1112,123709756661965),(1113,113813011112078),(1114,136349106446385),(1115,1094493471136932041),(1116,2629919),(1117,2213857004418918203417),(1118,118761685926041),(1119,51681073430560),(1120,10551947470165694996502),(1121,194067560792096),(1122,932357836364963985),(1123,70730683825120790760251596),(1124,157783677075488),(1125,11437373169657520111647),(1126,8264979067335235330075),(1127,1094503917638443206),(1128,133605092802743),(1129,1026940026482163865),(1130,1585320401054597151),(1131,8486484160886587252763),(1132,2892063),(1133,3506270),(1134,3468397745861227175958),(1135,423355959239426062),(1136,3383390),(1137,1058466873409683661),(1138,100949475365906288218857546),(1139,86441553801713007995387935),(1140,436900846807679008),(1141,1080943081916342302),(1142,103366643802285),(1143,279807395206457740615961870370),(1144,1117024664621293736),(1145,1040449725315760270),(1146,1013423729169260689),(1147,1058466873409683663),(1148,71032804631086303169601739),(1149,9150666051479267893455),(1150,1094495670428688586),(1151,8523422700980246069390),(1152,8412692695292820635790),(1153,508965588745044048),(1154,1026937277300465809),(1155,133603012305049),(1156,1035945575932575886),(1157,1058448728514674830),(1158,1094478076094898346),(1159,1080949679992578107),(1160,1035927981598785678),(1161,101167352135703),(1162,108205613165563492789141574),(1163,10551947470165694996494),(1164,1035948325248549047),(1165,120960977658043),(1166,8412701699742960402574),(1167,15033565217),(1168,1013423728900579470),(1169,34458075451054643992690728),(1170,232749654376493142173167067150),(1171,8412710711340798976150),(1172,10551974489564368805902),(1173,2213875032012842336282),(1174,1044962122311065775),(1175,28411970586423007132172302),(1176,35062427860562944377454624),(1177,3514721),(1178,2892097),(1179,3579078221850168655904),(1180,3481935),(1181,1103432490267639840),(1182,3383643),(1183,1711429987989159965),(1184,3416379),(1185,2580767),(1186,86322065391674),(1187,6937391252185562137352696987500616),(1188,8412728729038447321295),(1189,1040449725382910154),(1190,3440734),(1191,1026944424327389391),(1192,1117015867252736089),(1193,2629943),(1194,8855419053355559501905),(1195,10588822941716789379103),(1196,2810143),(1197,26599578080272879938953242),(1198,100952795824878851417890895),(1199,1040432131183337622),(1200,3416445),(1201,963869287847886934),(1202,14315123807345938333762),(1203,1121496924475826326),(1204,133606032556210),(1205,436900846807416861),(1206,120411020517526),(1207,1062978718233223343),(1208,1094504467595583658),(1209,1040450275608510671),(1210,2892111),(1211,3416411),(1212,1094503917571162290),(1213,968388282987126926),(1214,108203104070562660382826534),(1215,1630397080600928354),(1216,1085494517078286505),(1217,1044962120432017583),(1218,1040432130981970062),(1219,51680267993117),(1220,128653330300989),(1221,601708682971479263127449272524),(1222,963870386016411671),(1223,1630365194696343594),(1224,28411823012470417455759374),(1225,8634058125027915120782),(1226,1053905541636317214),(1227,1089999759597133854),(1228,8634085096041432768608),(1229,1711431637256339501),(1230,614091710363161846947245572252),(1231,8265123215508995563547),(1232,282280555681626286357427658831),(1233,118761685950614),(1234,14430150809),(1235,102816686727318),(1236,102816686727321),(1237,3481969),(1238,123159933321309),(1239,129206173802669),(1240,3383659),(1241,1094498968963571890),(1242,1053962723422486682),(1243,103366643867802),(1244,522468138068213789),(1245,3121515),(1246,134156727763095),(1247,113812742193233),(1248,102816753819802),(1249,126039482249344109966221343),(1250,247607957051759260403119505414),(1251,1040432681274695830),(1252,55616786528941771532173456),(1253,136351656902713),(1254,133604757094517),(1255,16175071328),(1256,16443449524),(1257,1099011915513651410),(1258,8265118744350733107257),(1259,1058466322848465038),(1260,8634085150470546735193),(1261,1040455773166624934),(1262,1612398074918617126),(1263,1058448728581857422),(1264,114856808120259114409836573),(1265,13651108582383788974135),(1266,120410953302203),(1267,29319698112917294823981078),(1268,487301631484064890391735115939970007236679),(1269,120960977617083),(1270,11437499272096421175334),(1271,103915594293390),(1272,11585073225236054728730),(1273,788222854663643278),(1274,13355960682153647882282),(1275,51681006338090),(1276,2435231450700189876230),(1277,117570471175457090184601610),(1278,7416487435123968778406),(1279,1711429987989159996),(1280,129207382008015),(1281,14765744330),(1282,1035946125889749142),(1283,1013428127551529110),(1284,118210788810902),(1285,1117027410178801816),(1286,1094495120404332698),(1287,1657386792460615728),(1288,3449191),(1289,134706416558269),(1290,129207717552333),(1291,1026942225639637192),(1292,125908511481958),(1293,1044962121573064870),(1294,8634058125027982229646),(1295,118211594494102),(1296,120410617782426),(1297,1445686270402904102),(1298,1080963428250878096),(1299,11409670193),(1300,118761685475478),(1301,1026942225236975816),(1302,1026944424931451080),(1303,8855495625550381531290),(1304,114856808354507317928738876),(1305,1914089222441615402),(1306,614090803558139179633424580776),(1307,1558298803491651610),(1309,1094477526070542490),(1310,32039412254177977467748358),(1311,1094495120471548054),(1312,8296213655892576140887563882840074),(1313,1094498968963555482),(1314,1058466322915647686),(1315,29319808829440772280672285),(1317,10551929440923711389721),(1318,1094498968359362743),(1319,133056142303399),(1320,101167352160409),(1321,2842911),(1322,436900847076180000),(1323,13208332681419566997542),(1324,481935743771099215),(1325,53332421525578),(1326,53332421574688),(1327,127007620407462),(1328,1053963273782280396),(1329,175925618802717),(1330,990895282853224588),(1331,2028466291749516060052333485178886),(1332,104576031436796394391986205),(1333,134702725243050),(1334,13577312604388730871887),(1335,86441664356061815668711446),(1336,68916704768358342830153928),(1337,515043509127709532471063355532),(1338,1040449725517127830),(1339,1842027227269890082),(1340,2028456387322359838346025126608906),(1341,1058466323519676623),(1342,1094498966815842487),(1343,1441216206215749664),(1344,12322934001327489499150),(1345,134156727763131),(1346,13577312604388663763017),(1347,1094503367748239538),(1348,118211594469559),(1349,153824247044126197521193770264095659122703),(1350,1526756559844098054),(1351,3407966),(1352,436900846807285789),(1353,963141229284199191599173033999),(1355,63778922938460),(1356,226507180834876),(1357,1121529913046376658),(1358,508960090381549647),(1359,14497276083),(1360,423370803921633306),(1361,3473502),(1362,145657470096019569166547312004427082432546),(1363,9150688574425945243852),(1364,1630427871154364490),(1365,423369154989801494),(1366,8302025743848535433361),(1367,12175256455500821782571),(1368,15100985398),(1369,1094498968695120082),(1370,8486475169637500305608),(1371,14161477815),(1372,8486466158589753508040),(1373,118209849516210),(1374,423371354281426970),(1375,1967626492089843368627883596832785),(1376,114910240571529),(1378,108211921663782136115421222),(1379,8560329705974532849870),(1380,12214599734),(1381,423355959239458838),(1382,5030631863957386563715866889134251),(1383,85771570913311),(1384,100066027610166),(1385,1085496717980852429),(1386,238048294404128),(1388,14020043460559512240179),(1389,1080993118353596618),(1390,8966198612941531087050),(1391,8855495625552529318092),(1392,118761684787223),(1393,127008090284239),(1394,101167351095319),(1395,247615514129584102423453556770),(1396,8634058124470709272606),(1397,101167352135835),(1398,1121521666105114777),(1399,1657386792460812368),(1400,252563344724350999822212349958),(1401,175925820325920),(1402,119853277724705),(1403,118211594076231),(1404,1441205211099496473),(1405,1711431637659377756),(1407,118761685827735),(1408,14497276102),(1409,1121523315976626377),(1410,1094504467595583690),(1411,12322848430735546228806),(1412,8296332500252484433236495423520791),(1413,120960977617053),(1414,8043428996612623122513),(1415,1044962122311327951),(1416,12765628834750780792858),(1417,1085496717980950733),(1418,544759813907237043329574289551),(1419,12214730806),(1420,6775141880085588885621298107613254),(1421,1630361895557636173),(1422,1094495670428696791),(1423,8265069165717538734161),(1424,120960977592525),(1425,35062427860563494133268512),(1426,9150679559526484951190),(1427,8080642292014457733263),(1428,136355885252797),(1429,571962454252289931798922256444),(1430,133603213525146),(1431,226503153811488),(1432,12349530267),(1433,1080992568462647392),(1434,12765561280206010277919),(1435,51681006321696),(1436,123159127375905),(1437,113808983597127),(1438,1058448728716075162),(1439,113808983597131),(1440,127008090284233),(1441,118761684885527),(1442,120960977158219),(1443,1094477526137757862),(1444,1053965465220816927),(1445,1026942225773822109),(1446,120410952908893),(1447,53332488618016),(1448,3724368744495445259213762556098501381221564482),(1449,1026938926232305817),(1450,175925820260384),(1451,66499000730108219589451930),(1452,103366643630231),(1453,9150666051479267631279),(1454,1121521666105204940),(1455,454634856566628982002666284584574281596959),(1456,1094503917571096746),(1457,30225285546889652440727562),(1458,522480785271013458),(1459,1121514516997619865),(1460,102816619479190),(1461,118210050842790),(1462,75263602025646816876478609),(1463,128657893703713),(1464,1080993118353580239),(1465,12349530278),(1466,133605831172279),(1467,86441664338046867269173273),(1468,16376553623),(1469,1414162722278776874),(1470,1094478076094898330),(1471,15089945614031377539106),(1472,10551929453568162258958),(1473,34458075464566542386429992),(1474,114363101986891),(1475,114852122264444128058548253),(1476,72846414752957380297097388),(1477,1026942225639629000),(1478,123615100291544634567647238),(1479,1711543786435682336),(1480,122407096840658888262115334),(1481,1441184319908610073),(1482,1058459725644292241),(1483,102816485294234),(1484,136901412388918),(1485,1094503917571219669),(1486,1058449279075868826),(1487,32039412254177977467789318),(1488,124807925784691),(1489,1711431637659377724),(1490,1085463728604979342),(1491,1044962122311000233),(1492,8670987648019868508330),(1493,8670987648019868377263),(1494,128108541165735),(1495,601709892008019875145216278732),(1496,133605831172283),(1497,1121529913046163637),(1498,1040428282691272873),(1499,10551947455322220896270),(1500,8523422699330979070151),(1501,129207784546474),(1502,12322888959833724805134),(1503,123155772080189),(1504,1080966175620202523),(1505,120410617757847),(1506,129208119345182),(1507,128104850071694),(1508,12987016787981905813536),(1509,75263159357832243644145800),(1510,6936818043812901617694),(1511,98967590600734),(1512,8412557569709665771688),(1513,1062978718233125037),(1514,8486322025807343861928),(1515,1040455773099507878),(1516,1094503917571063974),(1517,102816753819818),(1518,134156727582907),(1519,101716571013289),(1520,837765749569536142),(1521,842269349196808334),(1522,1080977166776803345),(1523,15101018170),(1524,12322906976431257542726),(1525,1094501167718318230),(1526,833262699832221838),(1527,119857237205085),(1528,8486321992267675230262),(1529,1058470170803527855),(1530,121510666248348),(1531,120410080772283),(1532,131957099700254),(1533,1026944424327389329),(1534,1085496717980590253),(1535,128657693171867),(1536,65289410570967669760229521),(1537,481935193277063182),(1538,981843547941068830),(1539,1035941169831927838),(1540,990912328639144093),(1541,1053962173465305230),(1542,1035946675981107400),(1543,119853277749278),(1544,1094503917571219657),(1545,1008921775722152029),(1546,109412682432649),(1547,8855364996965891448886),(1548,65288783476248604570755208),(1549,1117026313418735794),(1550,28723388447),(1551,8670983144970063831185),(1552,120406858768467),(1553,13208386729564038815782),(1554,8670996655768945770638),(1555,128106460790951),(1556,119860794867915),(1557,34156102444244794721402912),(1558,70730646931632093518160014),(1559,4219253764885110406635521900691482),(1560,9150666051479267508390),(1561,936862535235526801),(1562,101167352160422),(1563,1080993118353195178),(1564,136351522848936),(1565,127005942538415),(1566,846824135148410040490903928854),(1567,13355924648408021327914),(1568,129205234262191),(1569,130307833028780),(1570,8855121755856433774671),(1571,9150679559526753444023),(1572,13651113095330339184727),(1573,124806650757288),(1574,8412557571359201657000),(1575,136354072854621),(1576,30225396254380090508771338),(1577,247614909629780805311978291224),(1578,990912328102273181),(1579,68915671624569631903293594),(1580,846779546229620893),(1581,52174511276858908223245567086349860904),(1582,102816686727334),(1583,8412710711340798935190),(1584,1040432131183337627),(1585,102816283967639),(1586,1878064824006230066),(1587,1080993118353236138),(1588,1040432681274720431),(1589,73448811005867911578877978),(1590,1540348726613663766),(1591,11437499272096421175318),(1592,8375664084311025746090),(1593,15237492540627860709402),(1594,1053941280395296874),(1595,927840490828922958),(1596,981870484633411611),(1597,8265123242997524987979),(1598,963870386016215063),(1599,963872585039691799),(1601,1008905284121591904),(1602,103366643851421),(1603,86441664356074460052430873),(1604,1094503916765667511),(1605,1121529911972405426),(1606,1441184869798633497),(1607,94911671576630870917136428),(1608,134156727550135),(1609,12550840477),(1610,1062225701984066208323351543830),(1611,1099011913835569335),(1612,8855504637700055998634),(1613,14942313113000029519938),(1614,10552217703737335218207),(1615,777516413888008654013172457516),(1616,1080993118353318063),(1617,556754126814246795083136765732381461413922),(1618,1094498966815826071),(1619,1630397080600928330),(1620,289712427748052568062283882530),(1621,247617327739620402908436430882),(1622,74962256293718159898493070),(1623,111829881547431942942285874),(1624,65289410679054060817121425),(1625,4243233078744483184682),(1626,15052993577442286829634),(1627,103916131229862),(1628,1121524415823536303),(1629,13355951674954057736271),(1630,133605428519099),(1631,70730683775565250262589585),(1632,101167352111273),(1633,842272098311438490),(1634,1414162721943052317),(1635,51680335159311),(1636,1441182120080048145),(1637,1711431636585504828),(1639,117269494108169190139822114),(1640,1825612478804273427332050008104975),(1641,10552181672741024563231),(1642,136349911621725),(1643,788225053955334286),(1644,842269349196734606),(1645,65889777844154731103076358),(1646,119857237147681),(1647,824254950418817166),(1648,981863890114289680),(1649,131951865233469),(1650,8855419025868774957083),(1651,3579078221298600763409),(1652,15827716260403152658446),(1653,6863008500583537827867),(1654,66498483964537087903039633),(1655,66196547657538609962229900),(1656,65288783476248604570755222),(1657,289712427452832603640900894772),(1658,4243174508307478405146),(1659,2028404384168011874736454016098319),(1660,851283145185796126),(1661,1080992567254687822),(1662,75263491412736369298186390),(1663,15033663521),(1664,111829881506892948957519927),(1665,1053962166686457949),(1666,19109680895795185690677187267669344262),(1667,7969961801733878521992),(1668,8043600124601765904416),(1669,1080947480969617441),(1670,10201341985),(1671,1080962878159519856),(1672,8855473044873370263623),(1673,1116994968276426779),(1674,1117012566837813275),(1675,981883686357368922),(1676,810742502202146832),(1677,927827291655610446),(1678,1080949679992873053),(1679,871584749913088770774261268512),(1680,114856808354500720858873916),(1681,4169401061505166336032),(1682,8523418197380820164758),(1683,9150593986187239162008),(1684,73450914551756390441533596),(1685,1040450275608486038),(1686,7969961814929762943129),(1687,13577312603838504894481),(1688,522479686363365468),(1689,810742502202245148),(1690,8855401009271242760281),(1691,8855139796093801996316),(1692,123160135155913),(1693,7895909108658951888924),(1694,1053944579131293735),(1695,118210050850999),(1696,106389641527148872540086289),(1697,12617998487),(1698,1080977166776803358),(1699,120411020517559),(1700,116010759012502),(1701,6789108968389319205000),(1702,8855121755855695503393),(1703,123159932780577),(1704,126450683093025),(1705,102814739865633),(1706,62871558931738411075223692),(1707,16644964449),(1708,16643792929),(1709,203417369329699),(1710,1085468127255675049),(1711,8892357580805170086086),(1712,16309305499),(1713,120410617757789),(1714,104580717400684026562592794),(1715,109412029908202684592807978),(1716,73450914551758039910400206),(1717,15368724513),(1718,174),(1719,8966144560948835704986),(1721,136355751174322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456432,get4 s2456432 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456432 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13441c183770dd5 0x206c4ce8d2905e6 0x13345fa84b70466 0xbce09387288467) (w 0x1f0c40980c516ed 0x1bae09387810f46 0x8ce26686070465 0x2afa108c21117a1)) (q (w 0xfc06744cd876a 0x24f41c98b110042 0xed427b86d70d46 0x133201fc127068e) (w 0x181441540cf824e 0xfc3a244cd896e 0xfe3de87ad0f4a 0x215401f8ce70ec5))) (q (q (w 0x844152403f910a 0x128401f4211854e 0x12dc119860901be 0x1ca6050825e807f) (w 0x172201fc605007d 0x26765da8299080a 0xb0c16086791872 0x7cc30280d50fd6)) (q (w 0x8cc266803f1473 0x5546b58c82807f 0xb0c3028679133a 0x7cc06a87eb0582) (w 0x1824266803f123e 0x1f9c3a9403f8466 0x49c42288690942 0x206c4348af51472)))) (q (q (q (w 0x8cc25b8609007e 0x268427a403f9ada 0x24e436b84870726 0x18d431c863312ee) (w 0x3545be44cd824e 0x207408f87aa8c73 0x181401f84be8fcf 0x267652c887e807f)) (q (w 0x225c27e8b41098d 0x2686119803f0c16 0x283a51cc3b31141 0x24cc3848bc905a2) (w 0xb461d986ff1362 0x283c0138c730e11 0x1b9c32b8b7f032e 0xb4436485690a12))) (q (q (w 0x16041d982bd0576 0x209c40e83471656 0x1f2440b8825103e 0x32c5b142d18a4e) (w 0x4142b3826303c2 0x18f44d882d705b2 0x1cc4393816d0d06 0xaac1618d211896)) (q (w 0x179c22380890fda 0x33ec42788490a06 0x183a0b6c12710a2 0x348415487270322) (w 0x170c3f682ab01ce 0x1ffc59c87af02da 0xb44281884f19f6 0x5b625085af0c0e))))) (q (q (q (q (w 0x220465d89bb13fd 0x1334084460f90fe 0x1d7c0f781d90072 0x49c44787bf019e) (w 0x33e2d7842b0ada 0xe42e684e90be1 0x18f44b081091996 0x22845e486e10db2)) (q (w 0x147c06783470f7a 0x5c05e40cf824e 0x33c48f8d0d04f6 0xb0c0748c4b0c1e) (w 0x14e429982ab01da 0x111c22180890fda 0x140c30384a10bce 0x181c168840502da))) (q (q (w 0x2a0a067c4a10b5e 0xb4420280cf0bc6 0x33e25085af0c0e 0x325c0b285e5168d) (w 0x181c1688405019e 0x1502067c4a10b5e 0x1c7c0aa40ed82c2 0x132c17887ed0586)) (q (w 0xb4406787471766 0xfc25b85af0942 0x33e11989a10c0e 0xe5c1ca83471471) (w 0x33c6b6416d824e 0x754281897e819f 0x7740b0871f1362 0x28c437b8d170e4e)))) (q (q (q (w 0x1fb415582c10586 0x21cc1d988710b02 0x21dc30388690fd2 0x128406788451036) (w 0x33e01f8233096e 0x12fe30382d1897e 0x2a141738b3914a9 0x2a3c47089610e12)) (q (w 0x20b467d8851109a 0x133609388471092 0x24cc4408d0b09e9 0x113c09388db05e6) (w 0xbcc622887e85e7 0x1cda179c44f08de 0x29644508b490766 0x2ad41f2899d15d2))) (q (q (w 0xd942668d3905e6 0x12fc28787470996 0x16bc01f80cf05a2 0x151c17342d18942) (w 0x2a3c54e890312c2 0xecc2c0886b1062 0x132c4348365024e 0x1d1c2d784a1097e)) (q (w 0xfc4398871108a 0x33c28782d110de 0xb5c1558648807f 0x1fb40738b2c819f) (w 0x39e01f81a10466 0x8ce1c1837712dd 0xb4620e84211569 0x49c00080e70c49)))))) (q (q (q (q (q (w 0xbce08d85e081cf 0x209a20ec60701cd 0x1b5c30287e71792 0x128440b881d11c2) (w 0x49c20e80e7096e 0x39c119800081cf 0xfc6b482d10996 0x6093841d1a72)) (q (w 0x1fbc2f685e31921 0x1e0c0928744807f 0x4966ac888481cf 0x8ce402811f0f51) (w 0x39a168c1270e71 0x7ec49540e7959e 0x5944e3825f04c2 0x4160938104883b))) (q (q (w 0x10d2084c1270211 0x49c27c4435824e 0x12fe09384f4896f 0x42a083c127020d) (w 0x49c245410b824e 0x122609384888917 0x13da243c127090d 0x49c27944cb824e)) (q (w 0x10e60938438899b 0x10da21dc1270875 0x49c2464437824e 0xe4e0938392891b) (w 0xe421cac1270729 0x49c1cb4391824e 0x13ce093892e872f 0x264227ac12711bd)))) (q (q (q (w 0x49c4c344f7824e 0x15060938a5489f3 0x29ba267c127099d 0x49c555456d824e) (w 0x183e09388e08bc3 0x2532301c1270c05 0x49c5474625824e 0x1bfe09388da8def)) (q (w 0x2c6239cc1271545 0x49c5844747824e 0x236e0938aa08fd3 0x2c1a46fc1271595) (w 0x49c5a848e1824e 0x24be09389469257 0x23a24a3c127166d 0x49c4fb48e9824e))) (q (q (w 0x25ae093896a929b 0xb22481c1271205 0x49c5b242c9824e 0x261e0938a9692ff) (w 0x31aa39ac1270e69 0x49c6434991824e 0x19060938640933b 0x22fa391c1270e45)) (q (w 0x49c42c48bf824e 0x26860938cb290b3 0x1caa217c127085d 0x49c663472b824e) (w 0x17ee09385fa9363 0x347a4ddc1271579 0x49c49249f7824e 0x28e60938cf4924b))))) (q (q (q (q (w 0x2a42524c1271a61 0x49c6364a55824e 0x24c6093893094df 0x348a541c1271645) (w 0x49c46e4a8f824e 0x2a460938d4091bb 0x1bfa057c127015d 0x1b3437f412799d2)) (q (w 0x2a5e3608438952b 0x263663e898d0f51 0x2a862a785d702a9 0x35b2551c3e50875) (w 0x256421d4aab83b2 0x2af6180843a92b3 0x42255fcbad03a9 0x2d745714ac38082))) (q (q (w 0x2b3e57083949597 0x229a46cc8d90995 0x79c2794ad78c0a 0x11643484ae18082) (w 0xbdc1ca445988ae 0x2bf661d8d6c95eb 0x2c2616b8b0784c2 0x7545eb819d0a25)) (q (w 0x83455d4b1983d6 0x268e05089a29647 0x1c2426583730b4d 0x132a1b9c3b90dae) (w 0x27fa595c3ab094a 0x30c0834b378942 0x2d2620686869683 0x132a5a8c40314e9)))) (q (q (q (w 0x984395497592ea 0x2d960bd854a8e57 0x2f25bbc11f0f81 0x188437f4bad8ed2) (w 0x18a622c10b17a3 0x2d2635c0b50ed2 0x181c45546638cc6 0x2dde5bb8c6d9106)) (q (w 0x18a639c9610ded 0x320601980f3015a 0x12ea643c1a102f9 0x77445f4cb38da6) (w 0x3ec02f82ab198f 0x15d452783a4999b 0x339e0d0804903b6 0x33a631b861d1195))) (q (q (w 0xcd619a832f1489 0xe9a631c21518c5 0x1c44da49939326 0x2cda685c0db19eb) (w 0x6844884b378556 0x348e0b285429a3f 0x34a62ba8591145d 0x1232698c3ed05a1)) (q (w 0x14144524d3987da 0x3566529848c9a83 0x41a6b4c1a11ad9 0x5526b8c6ad0c7a) (w 0x35b26bac27b04f2 0x3143d14d7783e6 0x35c66b883929af3 0x35660668d59122d))))))) (q (q (q (q (q (q (w 0x1222597c60f165d 0x24446b64d7b87da 0x35fe1f6843a9afb 0x360640e86df0f29) (w 0x20143bb899f1175 0x361638a86249b07 0x22ea6c3c4a10995 0x254c46548bb822e)) (q (w 0x33e0d080ce9b13 0x1ce26c5c1e705b1 0x79c2d34d8d9356 0x364625788589b1f) (w 0x292a66bc19d19ad 0x25c46f4d93822e 0x16f62de86f69b2b 0x12b425584e10d0d))) (q (q (w 0x296418182f912ee 0xbe61a3869d0dee 0xc0e28e851712fd 0x13860a081450ad5) (w 0x1a7418182dd05f1 0x1bdc37c84e107da 0x2b5430142f9868e 0x2b560678d6c8607)) (q (w 0x1ce26cbc35b093d 0x13246764a339466 0x366e25384be9b33 0x18a464c8c9020d) (w 0x3ca1ebc03307ae 0x1bf439c4d9d80f6 0x16043078a989b3f 0x368631981069533)))) (q (q (q (w 0xe8c1d283551771 0xf042654bb9920a 0x36961d984b69b47 0x1bfa697c1e71a5d) (w 0xd1c5194da78d56 0x42404980c09b53 0x129c5a740c1820e 0xb0c16081549b57)) (q (w 0xfb41a3848c9b5b 0x200c3ff880d1b5f 0x1ef46d787c09b63 0x18026d7c7af0f66) (w 0x16143714db398e6 0x2d3c2a085cf0b0e 0x183c39385ff0c02 0x240c989c48b0b))) (q (q (w 0x237c08382950046 0x1bdc4a086ff0c42 0x114422986908dc7 0x1ad66d386b49b6b) (w 0xec61d883ad0d21 0x2d3a6dbc06f1679 0x2a5c37f4db98972 0x251a6ddc301152f)) (q (w 0x8ac4e24dbd83ce 0x2940bb80070362 0x1e08480a705b6 0x2592052c2b31b65) (w 0x2e2a053c3bb077e 0x5de1d183a5065e 0x96a115c1110dbd 0x22446268d0f046a))))) (q (q (q (q (w 0xe44f746df82be 0x298c33d8633020e 0x1efc088825b04c2 0xb0c3cf80bf0536) (w 0x304c2c249c58dbe 0x181c1f285d11102 0x7ec45485bf0b76 0xb5c0bc826104b6)) (q (w 0x284438a86830a5a 0x1414312860309f2 0x223c3ec883d1142 0x1e7c155889b02ae) (w 0x4443df4585914e 0x15d42c28db38f3e 0xb0c4e28a3b0a22 0x59436f81c9037a))) (q (q (w 0xa8c03989b70b0b 0x22a22c2c5850336 0x161468789a704e2 0x704687458582be) (w 0x1b7e11a81d517be 0xb5a2c2c58516d1 0x9d46874007800e 0xa8a4e2c8a904e2)) (q (w 0x94c4e2819b0dbe 0x2932129c58504aa 0x2d1c0b280710a1e 0x29543cf46df8342) (w 0x26c0af8d351b5a 0x22440378b5904b2 0x237c05f82530b0a 0x10ac3038881023e)))) (q (q (q (w 0x218c45485850112 0x94e3df85850142 0x21da2c2c11109f1 0x8e45bc8b7709ba) (w 0x2d460c85070112 0x131c2608019061e 0x366423885010942 0xcfc3038155010a)) (q (w 0x1241d282f711ea 0xdc02e44dd87a2 0x1e24e2c3770032 0x8fa5acc0b7045e) (w 0xb1c5ac80a900de 0x269418d89d319ce 0x17402483a506c2 0x109c0aa80370153))) (q (q (w 0x28b451582f5084a 0xddc0bb89c50b2e 0x13741e8804911ea 0x339e36086fe96b3) (w 0x84c5bb4dbf886a 0x36fc1f283ed00f2 0x337402e80ad0156 0x141c388837b02aa)) (q (w 0x1404227846908e2 0xbdc47a84dd16b2 0x2ae1e88049074a 0x15aa26ec4af0f39) (w 0x2f6c05b456b9b3e 0x1c465ca81a108e2 0x17242e58aa914d5 0xfb42458b7709ba)))))) (q (q (q (q (q (w 0x1ce435d86cd0dfa 0x113c23485070dfe 0x1d43888bff0a02 0x1b40aa807300ce) (w 0x23d419f8cdd01ba 0x2fc02483a505ee 0x11c428044dd87a2 0x2aa624883550d77)) (q (w 0x1f9421c88570f65 0x17245bb8ce716b3 0x8c411e8a5100ea 0xcc02e80fb0162) (w 0x13f423484710a0e 0x1241d282f7089e 0x2141e888f51552 0x3946aa84c689fb))) (q (q (w 0x55427e850101cb 0xf440558aa909ba 0x1c42055c04911ea 0x39406e806d00ce) (w 0x23d42808bff02aa 0x1f0a06ec3d10092 0x333456840e592b6 0x55452880e5117e)) (q (w 0x17428380b1015a 0x11dc238817706f6 0x2fc06e844f08d2 0x1241d282f711ea) (w 0x1e2206ec0ab07a2 0x1a4c3e140e589f2 0x5545288d9901ca 0x17428380b1015a)))) (q (q (q (w 0x11a423b847106f6 0xe9417b88f5089e 0x37405583d10092 0x109421380a8815b) (w 0x271426880371456 0x2cba054c3770092 0x6460c80b184c2 0x5542cb80a9098e)) (q (w 0x374056850106ee 0x7cc05583d111ea 0x2a60ee81ef03d6 0x140426089c51459) (w 0x2a41e8835508e2 0x35b447a804903d6 0x2ae08887a28153 0x2b643980cd104d))) (q (q (w 0x28e42ff89cd1105 0x35b206ec0c30572 0x24fc43f80e5967a 0x374302881d1102) (w 0x304c37b8961110a 0x1c4036806f01be 0x80c4d8825081bb 0x13d4072881d128e)) (q (w 0x29223bc6030cda 0x194c24c858b0942 0x324132826310d2 0x28e463780cd129a) (w 0x21e43e882b30406 0x134630288810cda 0x113c5768a211879 0x5546ba8017017a))))) (q (q (q (q (w 0x20741528c930586 0x45c3bb809d09a2 0x157423b810d123e 0x1b4037808910f6) (w 0x3743ca807100ca 0x220c37f86c10c06 0x141438f887c81bb 0x2de4040888302aa)) (q (w 0x17342508c130a06 0x64454c89ff0ace 0xaa438382ab037a 0x1b4037887b054a) (w 0x1ce437e888100e2 0x2ccc43f86f712c2 0x3343da40818c0a 0x2de443488831472))) (q (q (w 0x2a6425085cd0932 0x1c403682b3014a 0x1814599887f1102 0x1d54098877688ef) (w 0xb5c0f38c1304ce 0xaac08682d913fe 0x11dc40e82a50102 0x1c4036806f10fe)) (q (w 0x180c34186051102 0x39223bc6f712c2 0x194a268c06d00de 0x33408582950046) (w 0x12842c5849910d2 0x17242e685ff0bfa 0x99413187b501ba 0x1bc04488790fa2)))) (q (q (q (w 0x1814440807100da 0x188c31e82b30aba 0x207437b89610c06 0xb1407a40dd89a2) (w 0x17fc67f819d0942 0x35b42e685d703aa 0x55c44181dd0b92 0x93c63782d5021a)) (q (w 0x1bc04480dd05ae 0xacc038806500da 0x2584301866d0d06 0x376268881d0dee) (w 0x51c42380450c2d 0x21a40f081e51b2e 0x32416c84f51726 0x141c6c98117019a))) (q (q (w 0x26c05087770f6a 0x1a0c31e80dd100a 0x134440e82b30c06 0x22443c87d11066) (w 0x1814440807100da 0x128424c886881bb 0x55214ac0a51182 0x4f409c8cdf1926)) (q (w 0xaa43838081037a 0xe414a881d054a 0x45c30184f50c7a 0x201404d87770f6a) (w 0x181406e8b3308ee 0x1b4037808910f6 0x2532040c88500e2 0x9430640dd8322)))))))) (q (q (q (q (q (q (q (w 0x11de10188da852b 0x2674268c9431989 0x7c45da44dd8406 0x31bc4a98af289f3) (w 0xb8c2b2883a89fb 0x102c1f9458b85be 0x174a388c4390876 0xacc05285fd082e)) (q (w 0x41a441c60f0e4e 0x98c13282af0c96 0x2cbc45f863d0126 0x18524a9c60309ea) (w 0x40c4fd8293055a 0x178434c8cce92b7 0x188c334895b11be 0x10c022895b8c06))) (q (q (w 0xb6c4a982af04ca 0x254e307867b05b2 0x5d4125828705ad 0x19540cc499d82de) (w 0x271657a844a9363 0x2eaa4e6c1311801 0x7bc0248bb50a22 0x2492515cc870342)) (q (w 0x285a492c267022e 0xcf605980b7067a 0x96a50bc0d501e1 0x2aaa554c26f0416) (w 0x25645c04ad183ba 0x46c5704af5812e 0x2f6e0f6815495c3 0x82e1058d5d03aa)))) (q (q (q (w 0x210a5ffc3b30e45 0x214c427884d195e 0x45c3da4c01908a 0x21f260ccd0d0eee) (w 0x1acc3df49999332 0x1d0261ec7bd0f5e 0x308421b4ccd88aa 0x308631286bd0a82)) (q (w 0xda6aac3011afd 0x94c3fa403786f6 0xbe01788708feb 0x2d8a6bfcd351101) (w 0x338c16c45838b06 0x367e60787b499c7 0x22026b5cd6b10f5 0x1bda3a7c74f163e))) (q (q (w 0x1f043dd899718ca 0x2c7e0d08574932f 0x10ba632cbd1122d 0xc9c5b24dbf894e) (w 0x5fc4e081549b83 0x1b7e36f8d6c9b87 0x237a6e2c95f1ad9 0x168a549c4f51526)) (q (w 0x1ef26e3c31f0646 0x183c27a87271746 0xe9c1ba83a49747 0x1346268856c86eb) (w 0x332a6e4c0bf01e5 0x1cd259acb350b6a 0x19f2572c8df15ca 0x21dc66a82d710b2))))) (q (q (q (q (w 0xb0c15580bf1aa6 0x312c476867f1912 0x9bc13981690a1e 0x241c04d826114fa) (w 0x26e43d14c89842e 0x3546a985cd19aa 0x257c28687070e1e 0x241c04d826114fa)) (q (w 0xc54468470f842e 0x1814387878091a3 0x1c3c64487808e1f 0x24ec64b470f8c0a) (w 0x36c03a89ad19fe 0x23b459e82c30556 0x143c0bf815504c2 0x97c12d81691552))) (q (q (w 0x181410b8d73164a 0x24ee38787770136 0x1ddc49d809b1b89 0x97a387c2170e1e) (w 0x85c5bc8c911b86 0x24ee5be8a3b037a 0x19e44988cbd10ed 0x24ea498c2ab0b9a)) (q (w 0x96a49dcc9700ea 0x18e46a187a30e56 0x254231cc2171262 0x24ec31c844f0fde) (w 0x273c09682171ae6 0x1824302870f0146 0x21542f2893a825b 0x6f46a146399096)))) (q (q (q (w 0x1b7c631470f98c6 0x85c31c825b0dbf 0x1cae62589688c73 0x85c51d81bd1b86) (w 0x2872498c23502fe 0x27bc0b489790a72 0x5fc11c8c4b0b82 0xbbc12f893101b6)) (q (w 0x147c49d85e50e76 0x1e0a0b4c21704b6 0x18cc08387b31b22 0x25a616b867b0cfa) (w 0x25a408686630a01 0x1cec21181690072 0x2fc06d80670c16 0xaac49886790586))) (q (q (w 0x312c2f2828304c2 0x5fc28f893b0472 0x5a610b825f04b6 0x5a4141c8ed1ad9) (w 0x147c49d82391896 0x85c12f825b02fe 0x5a610b825b14fa 0xf4402546638dbe)) (q (w 0x14342b889091572 0x4345d1404b834a 0x6840248039006a 0xbbc025825309d2) (w 0x19e42ef860b05da 0x330c33182550bca 0x19438785cd047a 0x28449d8c6300da)))))) (q (q (q (q (q (w 0x350c1558ca50a3e 0x85c31c81690112 0x24c45be4035825a 0x12e10b825b04be) (w 0x552096c5230c59 0x349428741698e56 0x29420d2c9b30802 0x4d46cc421784de)) (q (w 0xde61c1837884ab 0x194a054c1370151 0xb845a4462d8282 0x194e0988c808c73) (w 0x3412331c42b16b1 0x68469446df85c2 0x1cae0e485948e1f 0x2af2498c13b0179))) (q (q (w 0x77442e493b812e 0x22cc1bf83a290bb 0xade15b899a86ff 0x34ea459c08f0ee9) (w 0x1e2a4b4c8e91b72 0x128425c849b128a 0x129c3ba494588fe 0x25e625b84cb08aa)) (q (w 0x43e091810f0eed 0x48e2448a53020d 0x200a244c3e50911 0x3d24cdc775011a) (w 0x6c49841c7838e 0x2e9c0c48bb49263 0x1ecc49b87aa8313 0x21140668816926f)))) (q (q (q (w 0x6745ea49b98f5e 0x101410d85ca943b 0x294e6cf8b4e94a3 0x211c43f8b331b51) (w 0xed45a74a7d90d2 0x8841044aa9823a 0x43407b8cfe8413 0x2af654788a881ef)) (q (w 0x2dfa5a4c4230bbd 0x79c3a24b5984c6 0x24de49b8ba38f7e 0x341a631c09d1a95) (w 0x343400b8c8191a6 0x294c3da4c89821a 0x32960f388be9923 0x1e2682c0391251))) (q (q (w 0xafc3c54d0d813a 0x129c4224d258566 0x2f6e0f88bda9a53 0xb6a6b9c3010869) (w 0x1a440a38b7f04d6 0x271a135cc530d1a 0x4b42be4d998136 0x7ec4af412d8ae6)) (q (w 0x16bc28185110b7e 0x5840f8818e9b97 0x344668888509b9b 0x373e40580970f75) (w 0x133625f8d4d0999 0x24aa6a6c3b3104d 0x37461c8836905be 0x12fc25b83af1969))))) (q (q (q (q (w 0x9c0d5862c9ba7 0x6ca6eac2930522 0x7bc5e741b3864a 0x2f7c0594dd783d6) (w 0x376603780690532 0x140c1cb8bd7180d 0x74437f856b0d56 0x6443d887af0072)) (q (w 0xe0457687c297af 0x5c3dc806100b6 0x30145eb405b9bae 0x16c02487af1a16) (w 0x5c6a58c63017a 0x2cf43de82a900f6 0x33bc3d9405b81aa 0x16b41a3805307b6))) (q (q (w 0x1ebc644859517ae 0x13a4305804907ae 0x16c13d817f031a 0x376459e82a90f7a) (w 0x5c0a487b901aa 0x4346eb8cff0f6a 0x1ecc1f68ae880a7 0x32241af87b117ee)) (q (w 0x3d407884a10066 0x354c3f687c100f6 0x33fc3da87b90092 0x3d202dcc41021a) (w 0x35403d817f175a 0x5c03087b903b2 0x33fc029805b1bae 0x181c3e14053821a)))) (q (q (q (w 0x3062029c05300b7 0x16c67f435f80b6 0x165663989fe87af 0x14e1af814b00a5) (w 0xf5c0298cf91909 0xf5c0298cf9179a 0xd7e03d8a1680a7 0x86420288d1150d)) (q (w 0x23465d188be8f83 0x2c4250bc21b1679 0xd1c1c94a87952a 0x314063878a95d3) (w 0x2eb65ce8d6c818f 0x31e63c80c71035 0x2f36021804514cd 0x200a5ebc11b0ea5))) (q (q (w 0x27a42954c0599d6 0x215455e888493d3 0x235422984b2957b 0x283400048d58996) (w 0xd9c1b7856498f3 0x5ec0b8852c990b 0x45c23887408a5b 0x1d663a28759123e)) (q (w 0x3582630c21918c1 0xfdc5594c898a1a 0x209428288229567 0x2fc65f8880c99d7) (w 0xcd653d833505e9 0x10ea677c6ab072d 0x2f440834cf999ce 0x375e0248d6c9aa7))))))) (q (q (q (q (q (q (w 0x30fc01383050d0d 0xe5c642831f07d6 0x2ba452c85051622 0x1ce437e8939068e) (w 0x1efa343c6ff0d9a 0x1402588c75f0236 0x1e1a1e5c4750796 0xbd223ac53b0bd2)) (q (w 0x2c2a5cdcb9b1822 0x1232608c3fd1696 0x376e1f68c85819a 0x220443f89990d91) (w 0x224c624885a9bbb 0x216e28e851710d6 0x32525ebcbd70f65 0x3132624c6ff11d2))) (q (q (w 0x148412e825f031a 0x1e0408b87c284bb 0x2b46c9877e989b 0x22e44604c958f7e) (w 0x1c402548b995e6 0x365a025ca4d00ea 0x1e62526c07100da 0x2d4a3dcc7b90222)) (q (w 0x33fc07383d907aa 0xb425a9c7b90242 0x1d403b8cc3018e 0x34b413783e50942) (w 0x27c5168cdd088e 0x11a45a987b90a02 0x1ee667f810d0242 0xc3c5fa83131231)))) (q (q (q (w 0x105423485010f72 0x33fc0868b53013e 0x181c055409f8242 0x34b63c187b999fe) (w 0xb5c15582831a49 0x33fc69d85409b27 0x26a469f806d1826 0x1e5410a825b00e2)) (q (w 0x167c0524ddf8c0e 0x1e546f0c947169e 0x1e2c302879f0c0e 0x181c6098cff1bbe) (w 0x1bda598cb31156e 0x31c51c87a11386 0x1e2430387950f26 0x31e15982851662))) (q (q (w 0x270e04e846f147d 0x1d944e18d950f21 0xacc59887891176 0x304c6f048bb818e) (w 0x1e5420388bb017e 0x31c302879f0c0e 0x1e3c02486669177 0x13f413186151526)) (q (w 0xacc3c687850f2e 0x2cc43c487a10406 0x141c237896c8ccf 0x22404680970eca) (w 0x2cc43c488bb0cce 0x35b40f081e503ba 0x18143cf81e70e86 0x26ea063c947018e))))) (q (q (q (q (w 0x31c3c14667817e 0x1e72063c60719fe 0xb6450782ab175a 0x1b8436d86831356) (w 0x79c30387951a6e 0x1b6e302879f0e86 0x1c403580b71a75 0x2fbc609844f1236)) (q (w 0x1b6c26584b70942 0x1e54302813b1a6e 0x152a36dc60719fe 0x308419481e503c2) (w 0x1e7448187231342 0x87c0c88d6d167a 0x1e4466182a9012e 0x246c03b833f0f42))) (q (q (w 0x2fbc6098a03197a 0x1e7c3ca87850942 0x1e0c59887890c0a 0x1e545a7860719fe) (w 0x31c3c5860719fe 0x2cf437d8b9c8e87 0x1e7c15585948df7 0x64451947858c0a)) (q (w 0x1e742c087850c92 0x2f8c1d1833f0df6 0x1b6c302879f0092 0x246c34987908f0b) (w 0x12845f784eb05ee 0x35b40248785074a 0x1b6c3c18b310f12 0x1e7c1d9878f0752)))) (q (q (q (w 0x1d0c30387950c0a 0x122a36dc0c70f16 0xe8c19f86ff0d9a 0xecc69b878f0092) (w 0x1e546b687370752 0x26b4302879f0c0e 0x1b6c05f80db0f26 0x1e2c303878319fe)) (q (w 0x23446f40c7818e 0x9e405f87890eca 0x1b6e06389c104e2 0x26bc4b089ff0f39) (w 0x364c476867d0556 0x31c13086050f3e 0x13d239bc60719fe 0x13a404687438072))) (q (q (w 0x9ec0bf87890eca 0x1b6c39b8d3304ea 0x181c3cc878319fe 0xe8a274cd6d018e) (w 0xea469b86db9bae 0x24cc5e484cb0f1e 0x181c3ca82d70d02 0x31c13086050f3e)) (q (w 0x181c67f84e91a4a 0x1e545018bee89d3 0x13a627484a10c0e 0x36c3c98a95146d) (w 0x13a419f86070f2a 0x34cc01c8bec8e6f 0x364c08381dd1ada 0x984341863d05b6)))))) (q (q (q (q (q (w 0xe46d04765818e 0x1e166c98be30cf6 0xa9c3ce8191131d 0x1e7c3c282cb0df6) (w 0x13a419f82610c0a 0x1cdc4e087650e02 0x1c066b68783018e 0x330a39bc60719fd)) (q (w 0x1c0405f89c1042a 0x141a3b2c0c70e6e 0x19ec3328677153e 0x330c0fd85ed04c2) (w 0x1cdc38080bf1382 0x1d943c48783018e 0x6442c08a328bdb 0xaac62086490f3a))) (q (q (w 0x1cdc2f682d71ada 0x31c13086050f3e 0xc0a274c4e9067e 0x349406385ed84c2) (w 0x31e3038cff09d2 0x2bd2274c14b1449 0x14f2380c2f70072 0x31c3d145ab8b56)) (q (w 0x14f40c68c30818f 0x330c4e080b6831b 0x330a3b2c07500d6 0x1f63b2807900fa) (w 0x1efa3b2cc990ae9 0x178c4e947859206 0x1e460f3875c8f1b 0xbd23cbc6090249)))) (q (q (q (w 0x23446048bb86ea 0xc5450c88ba9387 0x15ee2bf857a9177 0x1f5a4e9c03913bd) (w 0x28960a08145187e 0x28ce43f8a87108d 0x16cc441c71d1105 0x2dec2b3894d16fe)) (q (w 0x188c39c86fd0b02 0x28de1598a990c06 0x932441cb7f1105 0x7f4579873501fa) (w 0x180c336868304c6 0x33425d4a938566 0x80c4f883bd198a 0x2dfc44186d30d22))) (q (q (w 0xdb415986030c46 0x169225dca93014a 0x253451b85b319e6 0x1bf44d58b7b0ace) (w 0x105c30186230e72 0x2941b682b31532 0xc9c55246d38b02 0x1694132836d0da6)) (q (w 0x1ce44d582d50e46 0x2a6420b86030d06 0xb562c080a50566 0x10d442a88fb0a0d) (w 0x1aac2b185b10722 0x2421c43278d82 0xd3c1f78617072a 0xc9c2df86c90902))))) (q (q (q (q (w 0xc8c1948547113e 0x225442087dd0d22 0x1bf437f86c10d56 0x166437b87130e72) (w 0x2941598a99082e 0x1a8441581950b02 0x14142a543278d6e 0x168419382e51636)) (q (w 0x2dfc05287390dfa 0x51c41585811106 0x22540f287dd03c2 0x240c25d87c285cb) (w 0x16bc101851305ca 0x1f7416a8a371106 0x2a6420b88951082 0x22942c080a50566))) (q (q (w 0x2a4c3e142e59056 0x1a62172c82b05ca 0xc9e0848105007a 0x1a421a7cb930c95) (w 0x150447484a3075e 0x1bfc4998b2b08b2 0x1445a580f28977 0x4c403d80b5139a)) (q (w 0x12844ba839280a3 0x152e24f8499067e 0xcfc36b8d870929 0x2fc0838d710c66) (w 0x18c40d944958a96 0x1bfc52a8db90606 0x12a42a0454b8972 0x16c62fc88be8ac7)))) (q (q (q (w 0x33d2325c2670605 0x250c5a046d380da 0xecc6dc4943998a 0x28de13c823e92eb) (w 0x18f40ee89d3020d 0x28da4e9c603117e 0x10c41ca4a37810a 0x257a549ca8f0766)) (q (w 0x2ddc6d54aa5845e 0x2dee19f8a029663 0x29dc54c82290605 0xca465a8b9396fe) (w 0x20fc5a788e917db 0x1c24507890302f2 0x224c5bb88a30c1e 0xad44144bef8fb6))) (q (q (w 0xaac0d88c41028e 0x1f6c0bc859d0bfa 0x169a0bcc7f71126 0x183c3848b770b62) (w 0x17dc53f871a8363 0x1c9c33d81b102f2 0x2fbc47484110c1e 0x2d3c41f8c9b096a)) (q (w 0x28ba0bcc89316ee 0x20a428881a101b6 0x8844088c8f1876 0x2ddc181826104c6) (w 0x1fdc2ae86f71282 0x17e40da81b196fe 0x19540bc85a30b52 0x20fc3ed8c9b196a))))))))) (q (q (q (q (q (q (q (q (w 0x2d3c30787091126 0x2cc443a859916ee 0x2b8c44e417997de 0x142c3a3852b10a6) (w 0x6c215ac6e70d42 0x17e40da82b50cae 0xca443285a30b52 0x12d40bc84530642)) (q (w 0x189450888930fb6 0x1ce449c860f0e12 0x2ddc5a788e9089e 0x21d45f7855d0b32) (w 0x2bcc41441799662 0x6c65bb87f7019e 0x5e6455817915ad 0xb9c2c08c411145))) (q (q (w 0x224c41f88a706e6 0x22fc15587270fee 0x183c33d8b551052 0x5e4275832516ee) (w 0x228a15ac8ab0c0a 0xcfc5ce82a7194e 0x12842fc8c5501b2 0xad452e854110ea)) (q (w 0xafc5aa87a11052 0x1bf4307867b0fee 0x2ddc45f82ab0e72 0x214c6198760856b) (w 0xea43fb83b30782 0x16c60b28b6886e7 0x20a232ac6051155 0x328440882631106)))) (q (q (q (w 0x227445181650362 0x293c0c8852f0ad2 0x7640eb833f02ae 0x1d8417b80490746) (w 0x167c2d0837310a6 0x195445383b30782 0x224c3ed82b503ba 0x19ec3128a110fee)) (q (w 0xea439c86fd0c1e 0x309c1d2417982f2 0x2cec25b41b183b2 0x18cc35e86d70872) (w 0xf1432142b58c6e 0xf1615588be86e7 0x36b20bcc17918d9 0x7046384637976a))) (q (q (w 0xc0c14485e08c87 0x1adc388465591be 0x31a432182a28ec3 0x282a321c16503aa) (w 0xa9a2f2c5c90bca 0xcfc0c8849b166e 0x1e862c086c90ace 0x1e023edcda717d1)) (q (w 0x46c4a347f78c0e 0x141465d481183ce 0x1fbe3f781789053 0x20fe0208acf1585) (w 0x2592429cbd902f1 0x61a252c4a3094a 0x61e1e483750066 0x21521e4c9b302f1))))) (q (q (q (q (w 0x2212432c7630082 0x4763e18763023a 0x2463bf8091101d 0x21d621d83ed10ed) (w 0x5e2449c08d0fed 0x19a4148489d8b96 0x140c2db889c8cd3 0x1d457b48a387ca)) (q (w 0x229e0d088a50592 0x354130809f165d 0x75c0ee87c31a7e 0x5e45b58157114e) (w 0x56c44f8389006a 0x221408e8562813f 0x113c4698469118a 0x1bac19f8897088e))) (q (q (w 0x1bfc28286210ad6 0x22942878a5102f2 0x1d444f81910342 0x21dc06a87a300da) (w 0x274a08ec15b01b6 0x158e3e186490556 0x264c605809f0635 0x188408380391222)) (q (w 0x1b405f85630dfe 0x2ac29387c301b6 0x204a04fc0d50f86 0x257c18dc8671b2a) (w 0x2ac04f889f02b6 0x1b403980d50f86 0x4243e1409f817e 0x13d43e145638072)))) (q (q (q (w 0x331c0eb46eb8072 0x27c15382ab0dd6 0x7741e286488dd7 0x1d8c3e181d50236) (w 0x1502453c17d0092 0x11a451088850cc2 0x2e4086844f11a6 0x23443387811bb2)) (q (w 0x1a403b8897012e 0x45405987809157 0x19ac3108563021a 0x1bc03488ab04a2) (w 0x2f7c32482a903f6 0x55c02487630f86 0x204c0be809f0302 0x219a08ac8a702be))) (q (q (w 0x2ac53a86eb012e 0x70416187c317aa 0x1bc03b8c391026 0x19241548b97042a) (w 0x2ca204fc115013e 0x46c45f41158846 0x229460188768ac7 0x219c04f8a048cd7)) (q (w 0x227c03b806f195e 0x189438a8b2d02f2 0x26d443b46eb83f6 0x27c03b88a50dd6) (w 0x246c25086008dd7 0xe41cb830110ce 0x15fc0e48c39190e 0x2fcc5d58b1f067e)))))) (q (q (q (q (q (w 0x183c35587270dd6 0x27c44f88550dfe 0xaac1078b2d0a22 0x17cc4bf46eb8c92) (w 0x1ce437e856514b2 0x1bac15445f3868e 0xb0c62785fe8dd7 0x2e5c1538c390556)) (q (w 0xd9418f868c914f 0xd742e783970726 0x25c44d78179067e 0x4418641c98392) (w 0x29641cb8433063e 0x724452866b068e 0x99430a81470cb2 0x94412588a70452))) (q (q (w 0x183c355866d0e4e 0x225442086ff0c06 0x149c04f88550fba 0xaa40fd88770352) (w 0xb0c6278be30072 0x7540b2881302ae 0x30e20e4c2a70382 0x6845cb8c8717c6)) (q (w 0x219c4ab8b808d1b 0x1dc3e183cf0156 0x55c0b2806f1026 0x70416181c903aa) (w 0xa9c37588971872 0x68415481fb172e 0x1a320e4c68d0072 0x1bac5da81ef009a)))) (q (q (q (w 0x7260d0809f0392 0x1bfc31080ab020d 0x1f0c05f803901aa 0x1824442468d8392) (w 0xedc1da88a9114f 0x95c40943b78cd6 0x22ae16b8b8104c2 0x49412a847100a1)) (q (w 0x188445580ab189a 0x1bfc15581d10cf6 0x219c15282a90c1e 0x342c201807700d6) (w 0xe406d804d136a 0x14634687c3112e 0x9563b1811b0f85 0x1a3442a8039076d))) (q (q (w 0x2cb40bc43b780a2 0x1bac31b86489157 0x3542c08da90322 0x18de3e188970156) (w 0x2ac10782c118b1 0x73c0f581ef1872 0x18dc45449118f86 0x21dc42a88a50f2e)) (q (w 0x1d8c488868d00a2 0x2fac0bc43b7876e 0xc3429386870c6f 0x210452c843310ce) (w 0x4404487dd112a 0xd1c39c8939072e 0x12ac4b2430d90aa 0x186434b830d06da))))) (q (q (q (q (w 0xc7c00880cb0c1a 0x24e43108397020e 0x19ac39c86ff09ea 0xd1c3ee88951082) (w 0xedc42a88a510ee 0x1f0c346803900a2 0x172408a8d4280a3 0x86c2028443089a)) (q (w 0xbbc5c488a8861b 0x143c2998b291532 0x173415588a50b96 0x107c59487ea876f) (w 0x172e10d8d610b8e 0x2bd21dbc5c1076d 0xedc2e483e50236 0x204c17b809f0336))) (q (q (w 0xede4338389006a 0x1fb405f80ab11bd 0x25c2e583b70fd6 0x86c3b187c310ce) (w 0xede1c480351026 0xedc18a850f14a1 0x1243468039073a 0xede028809f039e)) (q (w 0x204c04b811b09e9 0x219c1c487c3006a 0x1d8c01c83b7061a 0x552186c0510092) (w 0x85412b827304de 0x25c04788130f02 0x3021dbc089112e 0x1ec34887a30156)))) (q (q (q (w 0x103c45480790a8e 0x16fc2dd85ad07ca 0x14c429582490a8a 0x210401c82f7073a) (w 0x1e0404487dd112a 0x46c6c540c1811a 0x1112124c2a50556 0x22a46af83c707f2)) (q (w 0x225c06083a10492 0x4740248763039e 0x2dac409808d0f02 0x19ec31287151422) (w 0xcfc37f86210c1e 0x1bf42b3836b0afe 0x5e4282856b0e72 0xedc43389db113e))) (q (q (w 0x144c0e887c30336 0x64434688a5061a 0x41a060c051013e 0x127c43b84850236) (w 0x3040fd80770b7e 0x15ac38a8621067e 0x227c28286250dfe 0x219c5b5811d13b6)) (q (w 0x1f0c4528039076e 0x27c0e8819b0322 0x5e402880490ec6 0x306346830d0a26) (w 0x3043e1825509e9 0x14601c80510092 0x209c4878db3117d 0xb443938ad88183))))))) (q (q (q (q (q (q (w 0x22f208ec60f0e6a 0x1ee41eb424988d2 0x205c26e878e861b 0xe763d787710ffe) (w 0x1d021dbc1b50b19 0x1d9a1ebc745022e 0x4ae1eb812b0236 0xf5e06682b30525)) (q (w 0x1d1c470836b130d 0x9402286190d42 0x1bfc3558391072a 0x32c1a4848c86d7) (w 0x111657383928693 0x3752242c2c11895 0x13760ba820304c6 0x16361da88d91585))) (q (q (w 0x5e22e0c97102f1 0x84c0bc44018802 0x175e2eb81788427 0x5e22ecc5d902f1) (w 0x17140bc45c78b8e 0x17262e481788b8b 0x5e2286c50d02f1 0x16bc289421b8436)) (q (w 0x170e2e181788a27 0x5e21fbc3f702f1 0xffc0bc43fb87f6 0x101e203817887ff) (w 0x872202c40502f1 0x17540bc421d8b5e 0x86610c81788bab 0x1442335ca0d02f1)))) (q (q (q (w 0x290c0bc45118b5e 0x1a2e34581788d0f 0x5e2346c8cf02f1 0x2c140bc441f883e) (w 0x1d9e45681788d2f 0x5e22a7c54f02f1 0x22dc0bc46e58dca 0xba617481788f1f)) (q (w 0x5e2433cadd02f1 0x16bc2ee48ad9766 0x22de5d881788bbb 0x5e245ec5af1425) (w 0x1fac0bc48cf975e 0x24465ee81788fd7 0x5e24b8cc4702f1 0x24340bc49af9836))) (q (q (w 0x26ce5a38178921b 0x5e24e9cc9702f1 0x26440bc45e78bce 0x282e51f81789323) (w 0x5e2374c6e902f1 0x21640bc4a0d96f2 0x284e5b0817890b3 0x5e2517cb2502f1)) (q (w 0x241c0bc4a3f997a 0x1d463a88178920f 0x5e2521cb7502f1 0x35840bc4a4f9ade) (w 0x6000817894ff 0x5e23f6c7ed02f1 0x8440bc48fd91fa 0x262e4c581788423))))) (q (q (q (q (w 0x5e251dca3b02f1 0x2a840bc4acf9916 0x2b5e2d78b189543 0x5e2515c5af1455) (w 0x16bc6d74ad996fa 0xd601a817895bb 0x5e2573c5af1801 0x5a40bc4af79b22)) (q (w 0x6960d2817882d3 0x5e24cbc5af132d 0x10f40bc4a9b9536 0x2c1658e8178887b) (w 0x5e258ccc7902f1 0x29440bc47c18f82 0x2c76644817894a3 0x216a592cb9b02f1))) (q (q (w 0x26f40bc485b8b5e 0x285e50b8178937b 0x5e2559cab302f1 0xfc0bc4b2d98c2) (w 0x12e0258178807f 0x5e22d7c5af1891 0x17940bc478d8f1a 0x5e62e581788bcb)) (q (w 0xabc14781ab05b1 0x99413182450c2a 0x209a147c6230d06 0x11e465845cb921e) (w 0x2a1e2578a86921f 0x17c2598c4011369 0x100c4da4b37889e 0x2d1e2348a289677)))) (q (q (q (w 0x157a5b0c2030bc1 0x213c2afc7390a0a 0x36a43ff4b75909a 0x257c42b4b77901a) (w 0xb244114b798112 0x37042d24b7d904a 0xe44df4b9b8b4e 0x38e1de80e2937f)) (q (w 0x205a5d7c1a71ad9 0x2ec6413881d151e 0x1dfc407826716c1 0x2f66022810a9767) (w 0x1ea25eec4a10a81 0x6442b541138226 0x2fae1758d2697d3 0x29525f7ca8f101d))) (q (q (w 0x1e2422788050226 0x1f82089c8130c0e 0x31f461047e199ce 0xdec5ae4a558a0e) (w 0x302403580f31026 0x44c06c880918aa 0x1dac08c8a5517ba 0x3645588805089e)) (q (w 0xdec6ce4a558226 0x2bb423c84c50e42 0x202406c8a551026 0x9469c437b8226) (w 0x1834065810708f3 0x23a42a0831f094a 0x1b3431087e1012a 0x1b04331811f0dfe)))))) (q (q (q (q (q (w 0x1f1c40385070dfe 0x2ac4402844f0ffa 0x201252ac8030f52 0x113c52e8ab1023e) (w 0x200c3d48ab1100a 0x2e621bdc7a906f6 0x2fec2804c01951e 0x8ca043c08701d6)) (q (w 0x8d413e40eb9562 0x9f603a85c88467 0x131c01980590d75 0x21c05a40598032) (w 0x1722043c03308e2 0x272c00346bb83f6 0x3ac4e58af2800f 0x302e15983029807))) (q (q (w 0x263260dc7fb01d6 0x20fa613c0891a56 0x2d12351c6330d46 0x20443a44b458982) (w 0x310626082e89867 0x16b2623c50d1941 0xf4c1d181b11886 0x2fc51c4c438092)) (q (w 0x5240cd8bd49893 0x934007824a989f 0x29fc03786e8801f 0x3166404824d8792) (w 0x139c01c870b0fbd 0xd541ac87ff034a 0xbdc197842305ea 0x1ea42268a0b0b92)))) (q (q (q (w 0x2fc51f806d00e6 0x3ac47e8499067e 0x1aea0d2c4011012 0xae454182930b9a) (w 0x13143c480eb0ff6 0x1ea4082808918be 0x188c31e8401017e 0x119440284bf0dc2)) (q (w 0x128422780eb1012 0x234c601432f834a 0x1fec1978a2116ba 0x12fc37086830802) (w 0x3ac4048465100a 0xcbe0d284a1089e 0x4140848021000d 0x2d7446980890ed6))) (q (q (w 0x201c24883770dd2 0x18f434187fd0f8e 0x201425f86e10c56 0x113c075880908ca) (w 0x1b943d481a50942 0x29342874007865e 0x282c62c840112e6 0x115c0db432f800e)) (q (w 0x1c9c26584bf1792 0x201c30781b78dae 0x69425080eb0ffa 0xc6418e87ff0aba) (w 0x1dac19787670a1a 0x17242e68c59013a 0x10040038a0b00de 0x2f2458b44579592))))) (q (q (q (q (w 0x3ac2ff872f1266 0x201419787ff0942 0x2d2c3c482b9145a 0x1d9c62c850f0626) (w 0x11960d28809000e 0x17240fd801f0f51 0x201c3fd84650b9a 0x1e2420087fd0f8e)) (q (w 0xc4c51688051696 0x1c3b38c590a1e 0x342c22b81a51012 0xcbc0038a0b08ae) (w 0x7e1308af2800f 0x202417a841b1615 0x20142a084a10226 0x696075844f1562))) (q (q (w 0x2fc42af8aaf0ac9 0x1a6c2c0880d1016 0x1f143028965101e 0x1ffc3fe8807063a) (w 0xcd40d28513101a 0x1be4474836d0ffe 0x150425888090dee 0x2ac44028a5d1006)) (q (w 0x2e620d2c0eb089e 0x3ac47481a50766 0x6965588805089e 0xcbe1f4841712fd) (w 0x204a20dc3ed125d 0x3ac60041a5834a 0xd5468444578ffe 0x2fac09e8457118a)))) (q (q (q (w 0x2ac440280eb089e 0x1ffa09ec7df034a 0x13144748b21076a 0x1d24409846f14aa) (w 0x3ac227813d0262 0x69455888050226 0x35c329413d86f6 0xed4407874903e6)) (q (w 0xea42a084a1151e 0xdee22780eb11d2 0x41c34880951719 0xe425883bf0872) (w 0xe841d1874905ee 0xdec3ff8355118a 0x44c3fe87c7100e 0x1fec3d487df06ca))) (q (q (w 0xbbc175847b027a 0x189435e8541034a 0x23a41d486ff0c42 0x201422780eb0a0e) (w 0xa5469c437b9562 0x33418f801112ca 0x198c3f08c650946 0x1af44bb837b1006)) (q (w 0x150431286f711d2 0x1f1c403844f0a0e 0x2ac440280eb0ffa 0x1fec3d481a506ca) (w 0x15ac4064011827a 0xa5c24683510b6e 0x8c01287490ffe 0x2504066803b0086)))))))) (q (q (q (q (q (q (q (w 0x319401c86f712ee 0x29c3f8429581d6 0xa5430c860d0976 0x319446e84a30116) (w 0x1f1c403854111d2 0x201422780eb0ffa 0x1fec3d481a51562 0x44237876b027a)) (q (w 0x200c06b8112827b 0xd544624295827a 0x18144078a8f0ffe 0x2d5c1d0429781d6) (w 0x1d241da87ff06aa 0x23a41d48295052e 0x4409e8803098a 0x201408980eb089e))) (q (q (w 0x204c3ef81a51562 0x44e5e381548023 0x201209ec2310439 0x69607587ff17de) (w 0x221214acccd0ea9 0xd1c43b42978cc2 0x34c42fb85bc86f7 0xefe10183ed1472)) (q (w 0x157a22bc33f0721 0x147c2a744658b02 0x181c44b447b8a4a 0x12ee2608c088923) (w 0x54c0a886051871 0x12446b544e7829a 0x129c6b58de08b6f 0x2244410849110f6)))) (q (q (q (w 0x2d346f045f789ce 0x2244410887b0b6e 0x2baa315c4e70922 0x2d9c3bc8af904c2) (w 0x28e439a880903f6 0x21ec305862b017e 0x183c33d82b30922 0x17dc43684e71042)) (q (w 0x2e4c5428cb48bef 0x20dc3e985150b02 0x22440f2849110f6 0x2574425462b89ce) (w 0x18ac4468adf025a 0x37845aa84a710da 0x124443d82f10a3e 0x224437f86ab1042))) (q (q (w 0x35ac0a9814d09ce 0x19ec38485f712c6 0x53424888890c1e 0x2532096c15302a2) (w 0x54441084e70e4a 0x24b440482030a3e 0x2084290851f1ada 0x2cdc25b42f1825a)) (q (w 0x92c2db80e304c2 0x20240ab820305aa 0x149428f892d0a7a 0x20dc3e985210a2a) (w 0x225c37f8933025a 0x19b454c85d10962 0xbc444685950c06 0x139c44888210566))))) (q (q (q (q (w 0x11ec6b6849110f6 0x1acc0f28bec825b 0x14545ff8a8f1792 0x124443d88370fa6) (w 0x139c448860f0e12 0x16940bd8a768497 0x18ac65a88bf165e 0x2a1441b87d30a2a)) (q (w 0x22442c0860f0e12 0x5ee248887b09ce 0xaf420983b904d5 0x29242a084cb171e) (w 0x2864542817b0b2a 0x14542c0824b1096 0x16dc21588370fa6 0x5345e78c1d1266))) (q (q (w 0x124443d815102a6 0x183c39387090cf6 0x148c28f8b1f111a 0x35b42738891025a) (w 0x2dfc6da88e882f7 0xc0c45f822901c6 0x224441b87d30a2a 0x12d4258817b12c6)) (q (w 0x21ec0a98151029a 0x2a642db84e70922 0x148c28f8b1f111a 0x35b409684e71122) (w 0x92e1e08d8e8453 0x258c22a808f1841 0x2f3c2db80d902f6 0x129c43684b90f32)))) (q (q (q (w 0x534096849110f6 0x1de2135c15302a2 0x92c68c826b0616 0x1c2411482ab0bf2) (w 0x21b43cc80d90c1e 0x21ec25084a70972 0x4b427388910922 0x4b60a6815302a2)) (q (w 0x2e3c2f880e30161 0x1c9c2278c3908a2 0x183c2a08b4f0cf6 0x1f4c29085150a4a) (w 0x2244248887b106e 0x5440bd896309ce 0x35ac096814d02a6 0xea42d340b18922))) (q (q (w 0x5361e88aac825b 0x5463aa8ce10995 0x166a0a9c26104b1 0x5ee1e08a0f0dba) (w 0x2c421f84631201 0x9ae59485c88453 0x234a178c0b105e9 0x2c449342f58162)) (q (w 0x10fe058894e8617 0x11c223dc0b114e1 0x2c434544718162 0x55605881548923) (w 0x1da2273c0b116b9 0x2c45a545158162 0x14860588aec8a3f 0x2472291c0b111fd)))))) (q (q (q (q (q (w 0x2c41e745258162 0x169605888ce879f 0x25222dbc0b117f5 0x2c438c45f78162) (w 0x194e0588b8a8c57 0x317a345c0b118ad 0x2c4374469b8162 0x1b7605887208d77)) (q (w 0x23e2374c0b1149d 0x2c410847198162 0x1c86058898a8423 0x131a392c0b11459) (w 0x2c46ba44c78162 0xf6e05883da8ecf 0x2a823b4c0b118d5 0x2c46d6476b8162))) (q (q (w 0x5de05881768ef3 0x6ea054c0b10151 0x2c419e41bb8162 0x1e660588904867b) (w 0x370a105c0b10415 0x2c41bf47d38162 0x1f7e0588bda86ff 0x3092404c0b11771)) (q (w 0x2c459248218162 0x212e0588c10906f 0x2b2a19ac0b10669 0x2c402c486d8162) (w 0x21e058808680b3 0x93243dc0b11901 0x2c4089424d8162 0x44e20389b48163)))) (q (q (q (w 0x33e42058a8d07e5 0x8402283011b76 0x32a21f9c4f511be 0x165418188bf082e) (w 0x11141ca44179532 0x11165d182d8872b 0x29ba446c053123d 0x2102448c82f012e)) (q (w 0x296c41948978c0a 0x234e33c85c8919f 0x23e628f80d701e9 0x33e0678af31029) (w 0x20de2868ad3106d 0x23f617082e313c5 0x23fe17082df1909 0x208440a88e71061))) (q (q (w 0x41401c80bf1216 0x25c17082dd15ea 0xc2c04484da9203 0x241647f87ac8617) (w 0x47c48ec6071065 0x361447e49278f5a 0x24be5268a0a91fb 0x20c447fca9511fd)) (q (w 0x24be40a892f1293 0x24bc50b806d1451 0x143c528492f8fc6 0x20541268948929f) (w 0x24bc4a4c50f129e 0x172453589d0925f 0x68450b821b00ea 0x1b5c548494f8fc6))))) (q (q (q (q (w 0x1d34233860f1066 0xc3c1788b951082 0x20f43f1806d089a 0x24bc4a4844f112e) (w 0x29ec2028d97080a 0x253c40a88ff1062 0x23fe3d6892f1292 0x24be37f86cd1209)) (q (w 0x24044a4c6c91075 0x20f417182df124e 0x55c3d687e3112e 0x1bb437e85311082) (w 0x224436186bf0c7a 0xb7447f882f0f5a 0x15aa35fc83905c6 0x328441d858b0b06))) (q (q (w 0x14ac2df854903fe 0x1ce450887150dfa 0xb7c16e82850c4a 0xb84001883505c6) (w 0xe44b883d0fc6 0x144400188fd1029 0x2102001c8390d7e 0x24e40ffc8af123a)) (q (w 0x20b416f82dd0e72 0xe44b883d0006 0x1eb22c1cd850b7d 0x1bfc360858b9122) (w 0x1eb408c89c28d7f 0x1dbc4188833102a 0x8a44eb87191b6e 0x18843f188f30a46)))) (q (q (q (w 0x56c18a8ae30dfe 0x197a114c0030d7e 0x1d34548883306e6 0x20f411480490f5a) (w 0x1bfc49987e3112e 0x1afc571844f062a 0x24a43d642298006 0xdd4419876f0072)) (q (w 0x1e1c436846708de 0x2b8c18a82290a26 0x188400188970d7e 0x181c42042298dfe) (w 0x8a40ff882c86e7 0x225c41e82df05ba 0x162a0ffc6ff0d56 0x1b044828831049a))) (q (q (w 0x205428686ff0d9a 0x1f8c00181ff188e 0x1bf43644003912e 0xb7c001883b0e72) (w 0xe44b883d05c6 0x1dbc0ffc21912cd 0x22421a84551082 0xb743128cf90d7a)) (q (w 0x1ff41b9883305c2 0x290a114c82f0006 0x119e00187fd0a1a 0x8a400189190ff9) (w 0x119c4a4458b8712 0x1a9437c82e30b16 0xb7c1b98833115e 0xc2a233c2dd107a))))))) (q (q (q (w 0x12fa185c4a10752 0x1fbc319844f0dae 0xc2c3d38039020e 0x128405f87ad023e) (w 0xc3fe88f71b2e 0x8a420083731066 0x20b43e08467105a 0xc3fe822908ce)) (q (w 0x16445e942298c0a 0x15f46ae8c4a8617 0x8a4420430b8616 0x119e0f881d88453) (w 0xb8416f8609119d 0x22ba2bec2291062 0xd430388331b4e 0x15f441e82df05ba))) (w 0x15f642080030ffa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(1,548919),(2,1805979736741068806),(3,986406528108871734),(7,93702598165047054264844328),(8,119309226369078),(15,175934276067360),(22,2028404384167864260245419238465542),(23,916146359274931756155043266610),(26,102816619053134),(27,111611974221965),(31,136903627563122),(37,124257364795506),(40,136351992635535),(41,842269347316768798),(44,68007981018575742002372745),(45,1843230),(62,534846620821112814623561818262),(63,7859258829188887683222),(64,15033622624),(67,557121380504172481232485064840),(72,8855256894083166822423),(79,1117006519592149162),(82,7248511035),(83,117269494288329120636485649),(84,1013423727491358865),(85,136349911097375),(86,8855419042361449373723),(87,9150621008333282426977),(88,1049437680969285774),(96,1080966175620202544),(99,1277980),(103,11806974649298309283872),(105,222849156487367541195838406662),(110,11476099122),(112,29319808793396580555415574),(113,2292159902540046377448017102250018),(114,129205167079578),(115,10470162465),(117,12214255649),(118,1121523314097250473),(123,8265132240304329556001),(124,127001244287006),(130,1288047087694594070),(131,1288047087694594062),(132,1288047087694561294),(133,1288046537603203086),(135,1008892088638775327),(137,1053962723153625202),(138,136355885293757),(142,4243165518150721036314),(144,10470228001),(145,27808651527870649867649038),(146,16644833313),(147,409845160357371918),(149,10201727009),(150,1657439569421631536),(158,851282596369686643),(163,14905419600110310195234),(166,8302025743848468324497),(168,106393737249296278226206736),(169,100617260679225),(170,12081004712),(173,127008023109787),(174,1324114368224616454),(177,1085494518957400233),(179,1040455772025569454),(180,810745801005662322),(182,827016490425324027076103684110),(185,891425031278863905493223014470),(187,995414828620832910),(188,136354609979506),(189,34156102444244242884984849),(190,96218677321870),(195,62569475050789542951002254),(196,1040455770481967273),(198,9150666051479267647654),(203,1342104577746755594),(204,1342130966025822218),(210,8855446074959027961910),(211,1053944579802652841),(216,70427603770432002836521102),(217,25942769225122153660669548427196984680334556897306),(219,560804616641828504382578281631593993076761),(220,128452353101016640017219596),(221,98967926169768),(226,129206173704365),(227,66497783078335928956305556),(228,1117021912754938010),(229,16108069005),(233,792729753094307879),(244,277328793864097631546246447120),(250,72845455256526777952116878),(255,1121496922798080114),(258,1378133375436881971),(259,526983834202718259),(260,34456821090474779031453702),(261,72844680538322124993282214),(264,6936818041063652671602),(265,12148170866),(267,12282405017),(268,12282388594),(269,12550824050),(270,837769598330101875),(275,7453326878972119457846),(276,14697775171),(277,1441184320109928477),(281,1116996623853338792),(283,8671005662968670707854),(292,123709488251033),(293,1657386792527863825),(294,124259512541298),(297,1080966727188471920),(298,16644177953),(302,8597025012095827361942),(309,9150539939142346096754),(318,134152365236338),(319,136351858475160),(320,120410080493651),(321,12617998509),(327,71952335094390630085134960507564015639),(330,8264825971336050040848),(331,136354476015709),(346,710640149700285549333606301718),(347,1711431637256331309),(355,12685099164),(356,517972787932479526),(360,50583642456090),(362,2292177234606626555610944911048738),(370,1117021362931507255),(371,7707597932361278720592461202784322),(372,120960977182834),(376,14228750536),(377,1288072926217846801),(378,119311441690777),(380,4243233072146943696927),(385,4026990624),(388,12027664488512367419398),(389,72846451511323793389117610),(390,1277985),(397,9150548930937900752922),(403,7890565457472423925014783756255249),(405,127243279833567804797796360),(407,517967839459205205),(408,127008761258150),(410,1058466323519627468),(412,53198934889711963091353740),(414,66800678634040638034854036),(420,12765556771658379026443),(423,3568255355678995814374085643310471410817900550),(424,1058459725644046478),(425,12175328519691929477130),(431,6936818032816577257612),(437,2353021984515705045999967621365791),(440,96768768688167),(441,1843267),(442,113813212414094),(444,15906595021),(445,1117012561536606283),(447,1067469673812541582),(450,1819518574713471015),(456,1504246261309063238),(457,1504246261309063182),(458,6774572423133787505701355407032334),(459,1504245711217672206),(462,62266542718689726740455502),(472,123314603015258981840576578),(475,277331515939561726011110653986),(479,4243161012352003268634),(482,12683968544),(484,1017933926738837618),(485,8302025738900263403673),(487,8523382168583801094294),(491,1414180314733232159),(493,132505379938449),(503,1522266157846528083),(504,4206317070399367184467),(505,18943588250979731433760804757630607382),(507,118211795902578),(509,120410819158130),(511,14295916658),(512,120410953375858),(514,14430134386),(515,14698569842),(522,1013428126947156118),(523,34458555305117729574633504),(524,10884029392041627942946),(525,6937391256114866212516770131591240),(526,571983612963129055019895357466),(527,124259109585010),(534,70726329902555008782991400),(535,29319845736439718850330655),(538,1540279456911474758),(539,1540279456911474710),(540,1540279456911376406),(541,1540278906820018198),(542,8523287577596651708530),(543,123709286916303),(546,11806997150253545947166),(555,1504313881341321286),(556,123314123386405014953541657),(562,517976086736068650),(563,1085463728806477966),(568,123709622419609),(570,1080990919330308294),(571,517946396431958042),(572,104576326557677773400432651),(573,7933050324479871901896),(578,8375673092609590755485),(579,1558296054712647754),(580,1558361475721682970),(581,1558296054712582170),(582,1558295504352788506),(584,9150643533480191475826),(586,542281209391555010140188172302),(590,986403780672307293),(594,117269494288334069109948482),(601,123314123386407213708361757),(603,1585320401054597152),(605,1013430326775996573),(607,1585320401323098144),(611,123709890822301),(613,1585320401323032608),(614,106394327247843223807918159),(615,12987016787981636993041),(616,2176940998273362272278),(618,63778184716348),(619,12618009843415447429145),(620,4549806655356813774617112663118893514687528970),(621,29319845686869884500394006),(622,6368961373795883989433495803322417),(623,57491443542417847953778846112267059206),(624,199018785882147),(625,3813882065134531181969828853543102339344777250),(626,8296213655892576140887563882962958),(627,136903762043084),(628,131953543487632),(633,2213825479221526577166),(634,17594266599438),(635,2066251526631850164238),(636,1085494515534741673),(637,1121523865061097589),(638,4243016880121228558358),(639,62871669612204502599975048),(643,1753174),(644,194621209362531),(645,194621209395299),(646,129208120270962),(647,15705358563),(648,15436898419),(649,15705333875),(650,14832836817),(655,121510733349021),(656,136903761952921),(657,1040449725315334286),(658,986402131404865678),(660,1085494518957334697),(662,1612345298024603689),(672,53332488683552),(677,2028481140682278259793357674094618),(678,108816532138533191453835302),(679,16376414322),(685,1117024664621220008),(687,517973337956999210),(689,32988570312721),(693,58830449360938),(694,10551803340134145040406),(699,8670987641972487217325),(701,1058470170803388525),(702,12550291523),(705,63228495937586),(706,3221479453),(710,29319845682366284872990737),(711,8892398125847945208020),(713,1058458625931321514),(714,62129588371516),(715,131957301805228),(717,12987016787981838319633),(722,71032915275520298536501362),(725,1085494518957351078),(727,554663031952743786333545431062),(728,1040434330542137494),(731,123709286916241),(734,63779392602162),(736,1062978720179241074),(737,124808731189362),(738,134155586912370),(739,134155586650226),(740,134154512908402),(741,1080966175620202557),(745,1675403390463148084),(746,136905641074802),(747,136905640812658),(748,134704470073458),(750,134704403030131),(751,136355885252788),(752,30790016974870),(754,7748465774756885626994),(755,1121511768487010418),(758,12415631392),(759,75264229494205337832972438),(761,4243233075995502854223),(763,1013431426891784399),(765,436899196801646618),(769,432),(774,1751936541212622854),(775,413),(776,1769950939722104838),(777,1787965338231586822),(778,14315123789751604543522),(779,1823994135250550790),(780,1842008533760032774),(781,15089887040847405711394),(782,3449143),(783,4169450593402606714912),(784,3514655),(785,3547451),(786,420),(789,132505379938511),(790,32040223802813787805122570),(792,3514653),(793,3383583),(795,1035946125620854898),(796,247616118444883924500302872582),(797,74955503988154381854113816),(798,3547423),(799,14499591230488700059682),(800,62129588420650),(801,69823841746828046554751146),(802,14499591248083033849922),(803,1121530463204868153),(804,12617998506),(805,32989040082969),(808,3186987),(809,121510599155912),(810,2176968032515577339926),(811,3350827),(812,3187015),(813,1121523865060548665),(814,3186995),(815,123709622509772),(816,136354072371293),(817,103371201177185291808202822),(818,3383607),(819,85216178167850),(820,427411269541433626037819477481425268195334),(821,986406529451376754),(822,3547447),(824,3383611),(825,1040432130981044275),(827,11437373169657520209951),(828,136355885326525),(831,1058448729051619482),(833,3547457),(834,3219787),(835,1017933926604423282),(836,14647165200672710262850),(837,6899906535768945041562),(838,1058473471284658290),(839,10551929453568162258970),(840,15052993570294320398402),(841,396364600662482975),(843,1062978720179503218),(844,117570471193471488694116358),(845,995413729243398294),(846,27506272499040244306853919),(849,1022603762376443580140264611857),(852,1585320400987529296),(853,3514703),(856,3187027),(857,13577312603838975057999),(858,3948067152569081397327),(860,3579060206902842753046),(861,986406526230118514),(862,3449175),(864,3514711),(868,1630365194696540234),(869,73752592536779443454320793),(870,3514715),(872,2028478672963555933725056765018140),(873,128657558978711),(874,119861063303371),(877,114363102478481),(878,986399382491603098),(879,2332724718724998253256490438705158),(881,145657469730896578290034604044681839108122),(882,120410080764018),(884,986406528176308338),(885,9150620991290315456666),(886,3481959),(889,1080993118353580234),(890,123323641973908741550309414),(891,416),(892,3416427),(893,8670811983992618975386),(894,3481963),(895,428),(896,60149335686491133622616095),(897,1085494518957662409),(898,120960977641626),(899,1053945129088696474),(901,1053944579131490446),(902,103915862761628),(903,8670987630975357657242),(904,103375628089504463476801558),(905,3416435),(906,3449203),(909,35365286459720864111280180),(911,1121523315976298665),(912,69823546729544850863652978),(913,62129588273200),(914,123709890977992),(916,118209782366374),(917,130307833036989),(921,8707921672962785788108),(922,32989308665882),(923,16711385121),(924,424),(925,136355885252793),(926,4243215057748501389391),(927,86441553801710807428620317),(929,78617229123606),(931,827043686533867342118183862342),(935,1080987069696835665),(936,9187537021625127215218),(940,977393278989377552),(944,123323051687098434535866390),(946,1080993118353334442),(947,136901614207129),(948,4482848325663525781442146834940040),(949,1121520563573293170),(953,53330340937759),(956,103916399558813),(962,1080922741420982302),(966,9187537021627946123378),(967,972895730905194610),(968,1053921485226065969),(971,16644972577),(972,116562259992721),(976,940943845724080294948726726754),(979,1058466322915647630),(988,10469253151),(992,1053960524197716082),(994,1121523315976560841),(998,13208337187768711716937),(1001,842274846687944858),(1005,481935193277063238),(1007,132503232192687),(1008,517963990832963606),(1010,12618090910408166268998),(1011,123157785034785),(1012,1012735900393213761054998544407),(1013,103366643630194),(1014,103366643654770),(1016,23576488605834182997917702),(1017,972895731106570441),(1018,131953946189936),(1019,15100739608),(1024,1414224295198384181),(1028,8523382166934332252302),(1032,62126366646289),(1036,7896044216647773003834),(1040,1058466322848104590),(1044,109412029935226482185691215),(1051,8892389116448593272946),(1055,6775032974612055878588697816588305),(1061,120410819068061),(1065,1058472919313989746),(1067,8043744286519219970071),(1068,126037084249176273226006554),(1069,1666451723256750181),(1070,96218407903247),(1071,2028481148842970340620963707944994),(1074,1117005966949474319),(1075,8855495628300301713522),(1078,1121523315238363340),(1082,103372308143959300899389462),(1085,7933018773990558343304),(1089,282284485096417928274269052962),(1092,1035926881885814886),(1094,1008909132612509726),(1097,1013393482733314071),(1102,124258908258418),(1105,97863179329587),(1107,16644972640),(1109,102815746965618),(1110,1121520564580032626),(1111,12322934001327489499206),(1112,123709756661965),(1113,8043465012764586795031),(1114,136349106446385),(1115,124259512311922),(1116,3357573164581626568726),(1117,69823399137573463825432678),(1118,134705007009907),(1119,4026925088),(1120,10551947470165694996502),(1121,194067560792096),(1122,932357836364963985),(1123,70730683825120790760251596),(1124,2066251526631850197006),(1125,11437373169657520111647),(1126,8264979067335235330075),(1128,1080943079432912926),(1129,9150580471538992431218),(1130,67797767440828522424378892325744795677),(1131,8486484160886587252763),(1132,1292586425543950368),(1133,32438948806682),(1134,409860003831472150),(1135,17594266632214),(1136,1504253408134668358),(1137,1058466873409683661),(1138,100949475365906288218857546),(1139,86441553801713007995387935),(1140,53332220182560),(1141,1080943081916342302),(1142,103366643802285),(1143,279807395206457740615961870370),(1144,1117024664621293736),(1146,1013423729169260689),(1147,1058466873409683663),(1148,8080574727575089422484),(1149,9150666051479267893455),(1153,62129588469840),(1155,101167351930994),(1156,1035945575932575886),(1157,1058448728514674830),(1158,846779546565165170),(1159,75263048690874751508447377),(1160,134153036587122),(1161,101167352135703),(1162,108205613165563492789141574),(1163,10551947470165694996494),(1164,1035948325248549047),(1165,120960977658043),(1167,15033565217),(1168,1013423728900579470),(1169,34458075451054643992690728),(1170,247725469376651278),(1172,10551974489564368805902),(1173,454634856505781752285016908601761049657410),(1174,1044962122311065775),(1175,6107455547),(1176,4543794601768025598484034134114448),(1177,3514721),(1178,2892097),(1179,594277112176988896339578585118),(1180,3481935),(1181,103366957998188231465033759),(1182,3383643),(1183,1711429987989159965),(1184,3416379),(1185,2176940998273362272270),(1186,8080583733670604152890),(1187,3959816224),(1189,1040449725382910154),(1190,3959832618),(1192,1117015867252736089),(1193,2028436574840827119644608366379039),(1194,8855419053355559501905),(1195,10588822941716789379103),(1196,1292580927314640918),(1197,1115127104275570395223909618900013957127421958),(1199,1040432131183337622),(1200,3416445),(1202,14315123807345938333762),(1203,1121496924475826326),(1204,7895909108658951815200),(1205,53332219920413),(1206,120411020517526),(1207,1062978718233223343),(1208,9150602976892477169778),(1210,508960089508675613),(1211,3416411),(1212,106393515591103980252037152),(1213,968388282987126926),(1214,108203104070562660382826534),(1215,63779392733266),(1216,1085494517078286505),(1217,1044962120432017583),(1218,1040432130981970062),(1219,7785513052),(1220,128653330300989),(1222,117659959230487),(1223,1630365194696343594),(1224,6567554351181762887706),(1225,1053962173465280654),(1226,1053905541636317214),(1227,8634112118189757710366),(1228,8634112177563386011744),(1229,8043600154838469697559),(1230,792375319070627035314632597536),(1231,8265123215508995563547),(1232,517972787932512298),(1233,118761685950647),(1234,14430150809),(1235,102816686727318),(1236,102816686727321),(1237,3481969),(1238,123159933321309),(1239,1117016964482875506),(1240,1819512526527094794),(1241,842274297670320242),(1242,1053962723422486682),(1243,103366643867802),(1244,981897980947316763),(1245,32989308600346),(1246,134154512687218),(1247,113812741693455),(1248,102816753819802),(1250,100953275899617767240359950),(1251,1040432681274695830),(1252,55616786528941771532173456),(1253,136351656902713),(1254,65289410557456870878118033),(1255,16175071328),(1257,1098993770350174322),(1258,8265118744350733107257),(1260,8634085150470546735193),(1261,1040455773166624934),(1262,1612398074918617126),(1263,1058448728581857422),(1264,114856808120259114409836573),(1266,120410953302203),(1267,29319698112917294823981078),(1268,59485062437019639940397353020015870024),(1269,120960977617083),(1270,11437499272096421175334),(1271,103915594293390),(1272,11585073225236054728730),(1273,788222854663643278),(1274,13355960682153647882282),(1275,106394622792125094088638496),(1276,2435231450700189876230),(1277,117570471175457090184601610),(1278,7416487435123968778406),(1279,1711429987989159996),(1280,129207382008015),(1281,14765744330),(1282,1035946125889749142),(1283,1013428127551529110),(1284,118210788810902),(1285,986407080079573106),(1286,16375799922),(1288,3449191),(1289,1058472919582457970),(1290,129207717552333),(1293,1044962121573064870),(1294,71032878224385271357874344),(1295,118211594494102),(1296,120410617782426),(1297,1445686270402904102),(1298,1630431714076123171),(1299,11409670193),(1300,118761685475478),(1301,71032435525044950306791539),(1303,9150602974692983881842),(1304,114856808354507317928738876),(1305,70730425516595134570651674),(1306,614090803558139179633424580776),(1307,75264635128894884081279129),(1308,517946946456313882),(1309,842273747041992818),(1310,32039412254177977467748358),(1311,120960977428594),(1312,8296213655892576140887563882840074),(1313,124259512279154),(1314,1058466322915647686),(1315,29319808829440772280672285),(1316,63779258589276),(1317,10551929440923711389721),(1318,129207314800791),(1320,124259243876466),(1321,8265123183072328810526),(1323,13208332681419566997542),(1324,481935743771099215),(1325,53332421525578),(1326,53332421574688),(1327,127007620407462),(1328,1053963273782280396),(1329,175925618802717),(1330,990895282853224588),(1331,2028466291749516060052333485178886),(1332,104576031436796394391986205),(1333,134702725243050),(1334,13577312604388730871887),(1335,188030850195478),(1337,515043509127709532471063355532),(1338,1040449725517127830),(1339,1842027227269890082),(1340,2028456387322359838346025126608906),(1342,72544183262030423676157994),(1343,15167873138),(1344,12322934001327489499150),(1346,13577312604388663763017),(1347,481935193209544730),(1348,118211594469559),(1349,153824247044126197521193770264095659122703),(1351,508960090113040416),(1352,12987016787981636984849),(1353,826978101976098343806891646990),(1355,48384350666774),(1356,63779258589244),(1357,1121520566325100658),(1358,508960090381549647),(1359,14497276083),(1361,1540347076876484630),(1362,8523229028602338467990),(1363,9150688574425945243852),(1364,436899746691670033),(1365,11812520078),(1368,15100985398),(1369,124259244089458),(1370,8486475169637500305608),(1371,14161477815),(1372,8486466158589753508040),(1373,118209849516210),(1374,9150666047629633978400),(1375,8597218666330316988586),(1376,114910240571529),(1377,10551893412126692392977),(1378,108211921663782136115421222),(1379,8560329705974532849870),(1382,5030631863957386563715866889134251),(1383,1121511768352768114),(1384,11141234737),(1385,1085496717980852429),(1386,1441281085924638752),(1387,571992983282041853086264336499),(1388,846779546565034098),(1389,1080993118353596618),(1390,856725237389638826925274415130),(1392,4169319978016350322705),(1393,127008090284239),(1394,55617339480852335115362330),(1395,7505070978810781986970028349177906),(1396,12322906976431257542670),(1399,1657386792460812368),(1400,252563344724350999822212349958),(1401,175925820325920),(1403,126037084249175721389563930),(1405,1711431637659377756),(1406,15503655095),(1407,118761685827735),(1408,14497276102),(1409,1121523315976626377),(1410,990912329042026610),(1411,15503646777),(1412,1441278886632980512),(1413,120960977617053),(1414,8043428996612623122513),(1415,1044962122311327951),(1416,131951059927073),(1417,1085496717980950733),(1418,544759813907237043329574289551),(1420,8154429267762761384050),(1421,1630361895557636173),(1422,129208119681138),(1425,118209849516213),(1427,8080642292014457733263),(1428,136355885252797),(1429,12986944727088460570656),(1430,1040432130981847154),(1431,3758489632),(1432,8634062633025789968498),(1433,1080992568462647392),(1434,63145347798261896322271409214503411743),(1436,123159127375905),(1437,1053962723758031002),(1438,1058448728716075162),(1439,113808983597131),(1440,10551803340134145040398),(1441,118761684885527),(1442,1013430323218956363),(1443,1013428124061474966),(1444,136355885293748),(1447,53332488618016),(1448,1040451924875927702),(1449,118211527016481),(1450,175925820260384),(1452,123616834470147793982201890),(1453,9150666051479267631279),(1455,454634856566628982002666284584574281596959),(1456,517946396499173398),(1457,30225285546889652440727562),(1458,31738066224965565326655522),(1460,102816619479190),(1461,118210050842790),(1462,75263602025646816876478609),(1463,128657893703713),(1464,1080993118353580239),(1465,12349530278),(1466,70730646877534465519370282),(1467,70729761325728686972256298),(1468,571994192503022884788084400151),(1469,14765744203),(1470,70730646787462470421659686),(1471,15089945614031377539106),(1472,10551929453568162258958),(1473,34458075464566542386429992),(1474,114363101986891),(1475,114852122264444128058548253),(1476,72846414752957380297097388),(1478,123615100291544634567647238),(1479,1711543786435682336),(1480,122407096840658888262115334),(1481,1012669108237898796818969673760),(1482,1058459725644292241),(1483,102816485294234),(1485,7464206541237453734074509424951330),(1486,1058449279075868826),(1487,32039412254177977467789318),(1488,124807925784691),(1489,131951059410974),(1490,1085463728604979342),(1491,1044962122311000233),(1492,8670987648019868508330),(1493,8670987648019868377263),(1494,129205234262170),(1495,128655344214185),(1496,72543814246066556087255072),(1497,72542264476330953554747414),(1498,1040428282691272873),(1499,10551947455322220896270),(1501,129207784546474),(1502,12322888959833724805134),(1503,123155772080189),(1504,1080966175620202523),(1505,120410617757847),(1506,129208119345182),(1508,12987016787981905813536),(1509,75263159357832243644145800),(1510,16617195862012035674647215643683971087),(1511,98967590600734),(1512,287),(1514,8486322025807343861928),(1515,119856431841313),(1516,10551893411576601034759),(1518,121502545149984),(1519,101716571013289),(1520,837765749569536142),(1521,842269349196808334),(1522,1080977166776803345),(1523,15101018170),(1524,94015425626186),(1525,1117015867454496920),(1528,8634112154473641828406),(1529,1058470170803527855),(1530,121510666248348),(1531,120410080772283),(1532,131957099700254),(1534,1085496717980590253),(1535,508965588275159088),(1538,8043618185727237677083),(1539,1035941169831927838),(1540,990912328639144093),(1541,3959881760),(1542,1035946675981107400),(1543,119853277749278),(1545,1008921775722152029),(1546,109412682432649),(1547,8855364996965891448886),(1548,15033630753),(1549,102266795655222),(1550,28723388447),(1551,8670983144970063831185),(1552,66194370657973198062354454),(1553,13208386729564038815782),(1555,8523368653384993406999),(1556,119860794867915),(1557,34156102444244794721402912),(1558,70730646931632093518160014),(1559,4219253764885110406635521900691482),(1560,9150666051479267508390),(1561,6715263423302984974367),(1562,101167352160422),(1563,1080993118353195178),(1564,136351522848936),(1565,127005942538415),(1566,111230030895656834140217374),(1567,13355924648408021327914),(1568,123709756252274),(1569,596757828733772546724802691217),(1570,17044175241230),(1571,8855495628299160641650),(1572,698121168188039223),(1574,16644243489),(1575,8486344547104082747565),(1576,30225396254380090508771338),(1577,247614909629780805311978291224),(1578,990912328102273181),(1581,52174511276858908223245567086349860904),(1582,102816686727334),(1585,7932928700348474990728),(1586,409860003831472142),(1587,1080993118353236138),(1588,1040432681274720431),(1591,11437499272096421175318),(1592,8375664084311025746090),(1593,381),(1594,1053941280395296874),(1595,927840490828922958),(1597,8265123242997524987979),(1599,963872585039691799),(1601,1008905284121591904),(1603,1058448728514699406),(1606,1441184869798633497),(1608,1008926168667389982),(1609,12550840477),(1610,86447051521488350125883479),(1613,14942313113000029519938),(1614,10552217703737335218207),(1615,777516413888008654013172457516),(1616,1080993118353318063),(1617,556754126814246795083136765732381461413922),(1618,62126433763345),(1621,247617327739620402908436430882),(1622,74962256293718159898493070),(1623,111829881547431942942285874),(1625,123313975794438577060413468),(1626,15052993577442286829634),(1627,103916131229862),(1628,1121524415823536303),(1629,13355951674954057736271),(1631,70730683775565250262589585),(1632,101167352111273),(1633,842272098311438490),(1636,1441182120080048145),(1637,1711431636585504828),(1639,117269494108169190139822114),(1640,1825612478804273427332050008104975),(1641,10552181672741024563231),(1642,136349911621725),(1643,1058442131310518414),(1644,842269349196734606),(1645,65889777844154731103076358),(1646,119857237147681),(1647,824254950418817166),(1648,981863890114289680),(1649,11806997156854105505824),(1650,8855419025868774957083),(1651,343),(1652,10588822942266880737311),(1653,8634112156672665083962),(1654,66498483964537087903039633),(1655,1932087675817869326),(1656,65288783476248604570755222),(1659,2028404384168011874736454016098319),(1660,47834259308566),(1661,1080992567254687822),(1662,75263491412736369298186390),(1663,15033663521),(1664,111829881506892948957519927),(1665,1053962166686457949),(1666,10552181678238582693913),(1667,7969961801733878521992),(1670,7933045805483725889684),(1671,1080962878159519856),(1672,8855473096552094556231),(1673,1116994968276426779),(1674,1117012566837813275),(1675,981883686357368922),(1677,927827291655610446),(1678,1080949679992873053),(1679,8671005645374336917646),(1680,114856808354500720858873916),(1681,1040455772025577647),(1682,12483526717),(1684,981897974974750798),(1686,10469253148),(1687,1657386792460754961),(1688,517964540790104090),(1690,8855401009271242760281),(1692,12765664862997775466522),(1694,1053944579131293735),(1695,118210050850999),(1696,1117021358166696035),(1697,12617998487),(1698,1080977166776803358),(1699,120411020517559),(1700,116010759012502),(1701,6789108968389319205000),(1702,8855274878243026100282),(1703,123159932780577),(1704,126450683093025),(1705,17594266632206),(1706,103367400792108542871592982),(1707,16644964449),(1708,27506087995559712257204238),(1709,203417369329699),(1710,1085468127255675049),(1713,120410617757789),(1714,104580717400684026562592794),(1715,109412029908202684592807978),(1716,15772115115),(1718,174),(1721,12618036865563303231567),(1723,16174686353),(1724,1116978475602010139),(1725,12765664863547799822362),(1726,126456052400270),(1727,8855446079355061403737),(1728,96722330548270654896406560),(1729,4543799548086983461980589080707103),(1732,11843201539279130247199),(1734,369),(1738,391843406298734618),(1739,1058466323049865370),(1740,1040432681274695833),(1741,1585320401255989280),(1742,8117288054694580789388),(1743,123159932805150),(1745,12987016787981905428497),(1746,12987016787981637378080),(1748,486447589735653418),(1749,53332421509152),(1752,7018293144695921571928420030791706),(1753,131951865233441),(1754,123314123386405015691821122),(1756,53331682918429),(1757,463919145969901590),(1758,62126366654481),(1759,3579078225698459222047),(1762,127005875388566),(1763,1657386792527667271),(1764,8117288054694178029595),(1765,111834013960417611940257874),(1766,72846340961464289745772680),(1767,1035927976699158551),(1768,55497419007054343473973257905663180870),(1769,1010265461218782103974638534688),(1770,6368939089060312379133258705018920),(1771,13892722831),(1773,104576326557677776622018591),(1774,896341132625904374340834295882),(1776,508960090381312032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456432 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20522c5c50d16b5 0x8a4418857d125e 0xb8417185828453 0x271c3f1457d8452) (w 0x1154420876f04ee 0x20bc53784350112 0xc3fe82e105ba 0x98462e8814886b)) (q (w 0x47c45f8b2f0512 0x55c2be88330f5a 0x1ff43128a110a62 0x20e416e82e30006) (w 0x7740ec87e28513 0xe429881570512 0x189427a88df1422 0x1eb408f82e305ba))) (q (q (w 0xa2604488391066 0x18940fd8a111229 0xb7441c82890afa 0xa2600187fd05c6) (w 0xb761ac847b0931 0x115657185151295 0x257c4c280890e85 0x15f42b581fb0322)) (q (w 0x1eb408f82e305be 0xa2441980030ffa 0x30ec3fe42df8fc6 0x33a23dc2890006) (w 0x1eb408f847b04c2 0xb7c41d87e31066 0xb7e05085ee819f 0x16fc38b8683019d)))) (q (q (q (w 0x8a417082e303f6 0xb6c42e8108819f 0x10d2114c6830c7a 0x98411486c30142) (w 0x33c4af8c690112 0x59441987ad023e 0xa243f180030ffa 0x36c33f400386e6)) (q (w 0x15d40e883a4819f 0x219c2a7835d154e 0x156c47882eb05da 0x1a340c186090c0e) (w 0x59e286816710a6 0x68c10c814f135d 0x59c0b2850d0096 0x107a0c1c60710a6))) (q (q (w 0x2a9c2a742898432 0x60c2e08bbb0b1e 0x1a340b382890c0e 0xc441ae41678a1a) (w 0x14345dd8a1305e2 0x52451a418382ce 0x18242cb8c6703ae 0x170410c835d073e)) (q (w 0xbb40b38bbb1426 0x181c2868183083e 0xc441ab82f08307 0x124420283168513) (w 0x1ccc17582e18c0e 0x1a5c0b3850d0512 0x5540588ba68513 0x8641098acd0346))))) (q (q (q (q (w 0x18241cf821b0c0e 0xbb4177841f0e66 0x59c28686970512 0x182443340b18306) (w 0x2c42b782ef0347 0xb840b342898306 0xbac0d141678512 0x68e0c180b10ade)) (q (w 0xdfc0e8c1d11ad9 0x2c42b781a302ce 0x177a170c2890306 0x30c2171c14b0aae) (w 0x153c29e82e30ed6 0xbc40b38ad305c2 0x2c40df82890346 0x41a058c50d0306))) (q (q (w 0x119a0b3c0430196 0x1214108418382c2 0x29cc0e081f68347 0x79c08d8b2e837f) (w 0xbdc1f2844883ef 0x209a144c52b0b7e 0x4e427f42e184a6 0x2f8c5cb815485c7)) (q (w 0x19aa0d0c1a1190e 0xfe403f435786b6 0xd760a48a1c80ff 0x8221b9c639086d) (w 0x2e0412888cb0042 0xc31e866d0d1e 0xaac3f68bbe8413 0x2204408881c86ff)))) (q (q (q (w 0x24da1fcc7b50eaa 0xf0414a441f91d6 0x1b5c52e89791afe 0x297440244358c1e) (w 0x4bc4618da28893 0xc543498506825f 0xcec587446785ee 0x2dec2b5433b95c6)) (q (w 0x2eec178447b8a0a 0x13fe2028446890b 0x150447484a912a9 0x101455984908a2b) (w 0x10143c6454f8a1a 0x148a2a7c54f09fe 0x34578455b8112 0x237c67c84530042))) (q (q (w 0xc1f687e109ea 0x9d613a8cc08adf 0x4fc0a28a570fa9 0x59c4fd84a48afb) (w 0x23a42a08621075e 0x1f6a2c7c0030dfe 0xc27584a50642 0x16460018a7889d7)) (q (w 0x17060a481f11711 0x1fac324850517d1 0x18340ac854c8bbf 0x17f401385610bdf) (w 0x173439a82910de2 0x17140fd863f0c2a 0x101c407889d04c6 0x188c30787271486)))))) (q (q (q (q (q (w 0x1f643128a110c06 0x17ba2b0c003111e 0x98c31f86150de2 0xc44787d9101e) (w 0xc1c54485068b8b 0x1bc42a6430785ee 0x55c29883070c22 0x17140018ab716e6)) (q (w 0x1584282856b032a 0x77c3128a11104e 0x1f64181826103c6 0x682183c8bf03ce) (w 0x2e043478039017e 0x158620584868a9b 0x1716571846f11f5 0x4cc683818b016d))) (q (q (w 0x19220c5c07b08d2 0x1320cfc2c3033e 0xc0a2f7cc871456 0xbcc428463f8b96) (w 0x335c0e2875f06b6 0x18cc5a0803903ae 0x554115819d0cf6 0x97c130823902fe)) (q (w 0x143c2e48d6d04b6 0x1cc03680bf1486 0x36c41387bf00ea 0x5fe06b8db30f3e) (w 0x6ac0ba8cf71681 0x18fc06086210402 0x1bfc46f87351376 0x209c3df888f0fb2)))) (q (q (q (w 0xc6d985cb0f3e 0x36c05f817f0183 0xae439a417f81ae 0x36c41380bf0406) (w 0x5fc40780d70f3e 0x23dc1be87a6838b 0x282c31b850f066a 0x1d4039806d0792)) (q (w 0x8e46ca88628473 0x203c3df80bf0072 0x2fc6a981c502fe 0x5fe06b830d0f7e) (w 0x237c31f82450e69 0x257c40785cb104e 0x1cc03680bf1ada 0x36cc0bf87bf01b6))) (q (q (w 0x94c383417f81ae 0x8e623588a8838b 0x46415cc4c11101 0xae208cc7bf1b66) (w 0x237c3078bc1036e 0x21444da855d0232 0xbc418e82390f1e 0x1dfc2e485cd084a)) (q (w 0x22404e806f0f7e 0x1284510888f0d76 0xc203817f0932 0x24469a8c208233) (w 0x24608c886302fe 0x29e0018327014d 0x2f40c281c31a1d 0x64030805d1796))))) (q (q (q (q (w 0x1ec053875f0262 0x114401c8bc10a3e 0x13d446f86210752 0x1f6437f8b4f0a82) (w 0x148441384a1111e 0x2443df80970f7e 0x5fc24c8a211102 0x203c08c8863080e)) (q (w 0x47c440405d8c0e 0x1743df8db30982 0x22a4203817f0932 0x173463985fe80bb) (w 0x101c10c85c90566 0x5fc24c84a1104e 0x39202ec40700ba 0x5fc02e80918436))) (q (q (w 0x3b40cd8168814f 0xc442f387071156 0x12642e4842505e2 0x29c28789b51442) (w 0x17410d8407113a 0x19e43f640a782fe 0x5fc2e48499014e 0x134c203805d0436)) (q (w 0x86c2e484251442 0x101c0bf849900ba 0x29e30388a880bb 0xe34474405d80ba) (w 0x13d46bf8119952e 0x47c431877f011e 0x2f0439a41699102 0x22020dbc8270b96)))) (q (q (q (w 0xcf426082771aae 0x1a409881c7098a 0x70e0bf820d00de 0x2ef44e481330e9d) (w 0x1bfc18186ab04c2 0x2f8211cc8511136 0x1a40a4823902ca 0x3740ed423980de)) (q (w 0x10411c8d0f02be 0x70c3af8b11009a 0x209c0fd81b70566 0x1efc106886310a2) (w 0x1044a140dd9ada 0x2144413879f0f7e 0x217a0dbc10d0ebe 0x1ae42c681df03c6))) (q (q (w 0x25c02082b309e6 0x6dc09987bf1102 0x1f643af89c9021a 0x203c4288827111e) (w 0x13443cf40418006 0x1342099c10d0262 0x23e40dbc79f1b66 0x7ec09980b30032)) (q (w 0x25c3df806f00d2 0x1a40fd80410f7e 0x4f4407882700de 0x874117821f0296) (w 0x10643180dd00ba 0x29c4408d7f0999 0x183c36b84990942 0x104428807702fe))))))) (q (q (q (q (q (q (w 0x3761e789188083 0x1040bf83cf1409 0x1262020c07700de 0x5fc0378a210d36) (w 0x56430b413380ee 0x25c33b8251070a 0x14b40f4413d8006 0x17d45798b55060e)) (q (w 0x181c440811f0ba2 0x183c33d888f0fb2 0x1bf42b286ed104e 0x70e02e85050e72) (w 0x1c4c2dd87bf1152 0x268428286f70326 0x228441381fb1136 0xcfc02e8d970a26))) (q (q (w 0x78e0bf8077093e 0x24b40b285eb0319 0x8766b6818d938e 0x22a20dbc1b70f7d) (w 0x6dc28f822f8f8a 0x1efc04b8499104e 0x78c431821d101e 0x365c289806f03f6)) (q (w 0x17403b817f0082 0x177c44d40418266 0xcf407482ca836f 0x2f7c01c89250efe) (w 0x1efc407864902fa 0x12ec44041e39a1e 0x8763df8db3023e 0xa64454871f036d)))) (q (q (q (w 0x1a40fd8d0f03c6 0x83c24f833f13d6 0x8546cb85131142 0x1bc0bf805d1442) (w 0x2e20dbc0770082 0x14ec329801b0bd6 0x22a449287c50efe 0xe4024839f17aa)) (q (w 0x23b40cd8be30382 0x7ec3df81b70292 0x127c4f5806f00d2 0x144c0208215101e) (w 0x17403b817f1b2e 0x288c16b40b99ada 0x134c21085f104c2 0x22a40ab85350c0e))) (q (q (w 0x203c0fd870d03aa 0x1efa0dbc5110556 0x3a4638833d02d2 0x32840db84bb033e) (w 0x35b410e8a21173a 0x8544f5806900ba 0x2e409989b510a2 0x5fc03780770082)) (q (w 0x1dc05c89b51ad2 0x1efa099c04102fe 0x22045c081b7823e 0xe84292843f0072) (w 0x2e043df41e38f7e 0x149401c80491622 0x26844078621067e 0x22840e287070dfe))))) (q (q (q (q (w 0x17444d851116e2 0x218c0bf82a90322 0x10ec17b81e28473 0x5fc24f83e507fa) (w 0x1efc04b86c10c42 0xff411782f083c7 0xe92179c3550573 0x12ec2fb8db319a6)) (q (w 0x26fc5c043078f7e 0xc1c44081b70996 0x12843df89330c42 0x17fc2da8250860f) (w 0x1fc433289610016 0xb64027867b0cfa 0x840d881dd03f2 0x1d9c3478b810be2))) (q (q (w 0x22a46bf8db30e3e 0x10e428f87250ca6 0xc441cf83990876 0x27ac250830705ee) (w 0x1efc04b81e305e6 0xa94289819b0556 0x5fc3ec8b3d0552 0x203c1c4886300ba)) (q (w 0xc09986c10c42 0xd5417884251ada 0xd6c289822f13d6 0xd6c28982b900ba) (w 0x218c0f1805d06aa 0x8540e241b1901e 0x3065e080c0838b 0xacc6ab81c30bfd)))) (q (q (q (w 0x1efc06084c11102 0x1414393856b0326 0x2284250889b0c1e 0x1740bf8d970a26) (w 0xe7c38541c3904e 0x70c6b68d2302ca 0x127c19f8499038a 0x1740bf8d970a26)) (q (w 0x78e29f889a8387 0x78a0fcc48f0a49 0xe942828157066e 0x187417b85bf04a2) (w 0x1bdc3128cf90e26 0x100c43183e5012e 0x208428988a10f7e 0x160a0f1c05d02fe))) (q (q (w 0x203c0c6889b0a0a 0x228403883e503c6 0x1740bf88210a26 0x78e1fe835505e2) (w 0x340ee85630fe1 0x65414382c903ae 0x1c2c4d081570322 0x7140c682e11136)) (q (w 0x1c43df83890fb2 0x5fc41085131142 0xe40f1833f00ba 0xbcc44d418d8006) (w 0xaa4117c1911342 0x6344078203104e 0x228403b833f03c6 0x5fc01c88210a26)))))) (q (q (q (q (q (w 0xe40fc849b00ba 0x78c24d418d82fe 0x8ba0f1c17f03f2 0x209c24d82a9067e) (w 0x22840fc80770406 0x1740bf88210a26 0x1e641d2422f83c6 0xb2408382f71622)) (q (w 0x1bfc0ab828d0c42 0xb8444d870b08f6 0x8bc407895f04a6 0x20840fc88a103c6) (w 0x1efc03b83fd00ba 0x78e0c6807102fe 0x23c3bf89671151 0x1dc58887bf09ea))) (q (q (w 0x634038840310c6 0x13d20fcc1e30092 0x78c024818d1622 0x1efc0fc880f012e) (w 0x6366b6840310c6 0x78e41087011489 0x22020fcc9410ded 0x13d408f822f8c0e)) (q (w 0x189430e82510016 0x99413186150d32 0x1efc44787d91152 0x80c5b08003104e) (w 0x209c6cb88a10326 0x2240fc82930522 0x634159805d0406 0x13f20fcc82702fe)))) (q (q (q (w 0x94e133808d022e 0x7e403c807b0efe 0x1043df882700ba 0x174060817f031a) (w 0x7e40e1880e83f3 0x63410e41c3831a 0x87618181f98386 0x24c2143c09d0d35)) (q (w 0x18040da81e9009e 0x1a04397842719c6 0x1c7c0d8851f05e2 0x148414382390f8a) (w 0x98c133877f0c0e 0x87413088a904ca 0x223c3ec82a50556 0x1284510805d0a26))) (q (q (w 0x365c0e2880f13d6 0x7e40e1817f031a 0x26d205ccd6d0172 0x2e403b8d6d173a) (w 0x6360bf82a502fe 0x2e46b68b3d1369 0x9ec45441b182fe 0x5240a582cb1a96)) (q (w 0x5fc07241b5802e 0x53c1618cc28387 0x161c0d58568829f 0x2b0c0ba81e9071e) (w 0x36cc6718a6309ea 0x343c10f82c10f3e 0x63444787d9029e 0x1bf4310860f0cf6))))) (q (q (q (q (w 0x25c21d88a10e72 0x1efc0e181c5101e 0x6c4201886307ca 0x2e442886ff0d82) (w 0x5844f9414f82fe 0x2b0c6b680390ebe 0x1bfc310885109ea 0x1dfa0fcc7bf012e)) (q (w 0x7e458881b5191a 0x25c21d8d11029e 0x1efc0e181c5101e 0x1c41f2818d0556) (w 0x19ec0d8840310c6 0x2e437f86c10c1e 0x22f424c414f82fe 0x6340a780770266))) (q (q (w 0x104099c05d02fe 0x53e28288a08083 0x2142043c059010d 0x2d3a0b4c7bf02d2) (w 0x5741d5830111c2 0x185c30c864f1b6a 0x13d406480450232 0xc37f86ab11be)) (q (w 0x18741288171023e 0x223c3ec86250bc2 0x2e4053888110a2 0x17409988270406) (w 0x4663df8863012e 0x203c04d89671aad 0x29c44081690232 0x37208cc0410172)))) (q (q (q (w 0x100c05c817f0142 0x2345d940dd8232 0x5a640787bf0efe 0x5a4686807b0181) (w 0x4cc413817f01ba 0x464201804100ba 0x176133877e8083 0xea437f86ab0729)) (q (w 0x18402c805e8183 0x105202cc3d10152 0x341c0c5801b0666 0x7fa054c09d00c3) (w 0xec1e140dd8136 0x1a244fd86af02ce 0x46600184a3094a 0x120b4c0030c25))) (q (q (w 0xc30b40058006 0x636001861882ff 0x25920d8c0031481 0xc34841b58006) (w 0x71600186448387 0x18420fcc0030c19 0xc3f441ff8006 0x8e600182e6843b)) (q (w 0x2d7a13dc0030e35 0xc49542878006 0xb8600186d08573 0x2e42173c00311dd) (w 0xc5c642f38006 0xcd600189f8860f 0x326a016c0030059 0xc27143858006)))))))) (q (q (q (q (q (q (q (w 0xe560018cb4871f 0x27ea1e1c00309b1 0xc34c43c98006 0x109600184b2882b) (w 0x1392069c00301a5 0xc66844278006 0x11660018458887f 0x256a235c0030dc5)) (q (w 0xc4a9447b8006 0x12ce0018c52891f 0xec225dc0031b69 0xc3f843b18006) (w 0x38e00180e2899b 0x374a0d9c0030365 0xc46a44d18006 0xb5600182d489b3))) (q (q (w 0x152a1a7c003069d 0xc19344e38006 0x13960018caa864f 0x1292279c0030cd1) (w 0xc1b544a58006 0xe00183f286d7 0x22021f9c0d51475 0x242c6b644fd836e)) (q (w 0x152e1c581068a7f 0x21cc27f844f14b9 0x29c27e88810082 0x8a405384fc89ff) (w 0x55c3df84ff0112 0x180c27f8089049e 0x13fa2b1c6250c3a 0x203c2b1805d013a)))) (q (q (q (w 0x360a02ec7f51ada 0x26146b6410f821e 0x158e1f28cf889ff 0x22fa2c1c0c31375) (w 0x2564347458d916a 0x368c3a445cb812e 0x2d3a2efc80f100a 0xea446c45e78752)) (q (w 0x1e0a0f1c1e31702 0x10e22f5c7b51b72 0x100424c45f5871a 0x18360fc81b48bef) (w 0xddc308c8c51ad9 0x185e4f78d6c8c27 0x30fc2b281af0669 0x1c2c6b641af868e))) (q (q (w 0x18fe4ef8d6c8c33 0x874322c8e10975 0xc7c1b686388c9f 0x5d40d58b828c73) (w 0x19a60ed8d6c8ccb 0x2452335cd55087d 0x86433cca2f0a06 0x19360ff864c8cff)) (q (w 0xa4a344c1f90c29 0x237a346c291004e 0x141a348c735048a 0x1a6604486978a46) (w 0x1252352c4a11a61 0x138c45f44958766 0x55c16444e3857e 0xc0467786fe8d5f))))) (q (q (q (q (w 0x1afe6e68d6c8d73 0x894368c32916c9 0x1b5c16c82db1b4a 0x2a944e342258cf6) (w 0x22fc31881b28dc7 0x30742a08b4f0ee6 0xe4c1b48b4e8367 0x18c637f86ab0756)) (q (w 0x137e083804509bd 0xe5a378c9831ad9 0x137a380c045060a 0x46646f81070232) (w 0x3419081f90949 0x59c24183910726 0xebc1d981188727 0x1bfc36686210756))) (q (q (w 0x137e0f5891e8233 0x1c1e20180d71b2d 0x1c5e10985d70b91 0x10a20ffc1ff0d29) (w 0x10a625089ad07ea 0xbc226fc4df1ad9 0xe140a346958626 0x7560ea8d6c870b)) (q (w 0x6ea38ccd5110f9 0x7660ec81db030a 0x7bc6b6471b9ada 0x147c00c887a83df) (w 0x8c40e344c5898a 0x100c68684c501ea 0x33fc60c810d00f6 0x35e67f80d7123e)))) (q (q (q (w 0x3d620182490241 0x3d4118c4c11615 0xe8a06bc0d70806 0x26943fb40f58f32) (w 0x9263d581170b6e 0xdc44f644c58566 0x169c6b681dd05a6 0x181c2bc82e486e3)) (q (w 0xa440c883710afe 0x1c243368623098a 0xea4101860f0c06 0x197c4d142498492) (w 0x71a1b8c3d50b6e 0x1724041806d0bb2 0x197c1fb844700de 0x35c08680010b6e))) (q (q (w 0x29a000cb5307aa 0xf741b880eb0492 0x606b8c290002 0x274683818b1581) (w 0x2d82041c469021a 0x39a0c5ca39059e 0x4041c12b0106 0xdf41c08d9c8003)) (q (w 0x11bc1ed860a838f 0x92648f8c1908c6 0xb3e000809d1831 0xf7c0e3c075038d) (w 0x49416784470c0a 0xcb467f8c19021a 0x1132124c0010492 0xbd467f810d038e)))))) (q (q (q (q (q (w 0x3064124809d1832 0x27422541c78002 0x460c8249038e 0x30644d287988003) (w 0x20a0e3c001123e 0x600081c707a2 0x20e503830f15fd 0x11a40e3c501098e)) (q (w 0x434095891f01ce 0x16c26387b88493 0x408685010106 0x7cc305405b824a) (w 0x4346b6804900be 0x11b423182f10066 0x11a467f80010492 0x524162405b80b6))) (q (q (w 0x299402481bf0296 0xbac2648033030e 0x17c32f81c680bf 0x16c60c81210c12) (w 0x16e000810d0492 0x2fd4580833310f5 0x11a42808c0d05d6 0x16c00080d7021a)) (q (w 0x33b202dc125189a 0x269422382f100ea 0x184c02fc09d00f6 0x112c4e682f10632) (w 0x11bc04e807b134a 0x181c60c8cff123e 0x2dba02dc10d00b6 0x5540de8a590af2)))) (q (q (q (w 0xf9403a80f1046a 0x341c22380b7002e 0x353c03d809d021a 0x492041cb3901ae) (w 0xddc22a808308de 0x131c17880330706 0x20e250805b134a 0xfc2090c46d1399)) (q (w 0x122c2468565081a 0x1bfc37b86cd0df2 0xd8c1a383870afe 0x2fc2938b1d16de) (w 0x3aa0decb391a9e 0x6f46b6895f1472 0x1cc0ad82ab0fce 0x3cc07d8469017e))) (q (q (w 0xbc4041803300be 0x35c086842b0242 0x16c4d2809d0002 0x11a4030400180f6) (w 0x2740868001123e 0x181c6264001861a 0x60008c1900b7 0x17e04282c101e1)) (q (w 0x43401882c306bd 0x247c67f8c190002 0x318c0c287688063 0x17c0798155002e) (w 0x43406a809d00f6 0x247c67f8c190002 0x83c03f405f8062 0x273400b82f102aa))))) (q (q (q (q (w 0x21ec06a809d00f6 0xc402f803305ea 0x43460c8cff123e 0x6426340178002) (w 0x1ac28080b500fa 0x111c2db807500ee 0x4086809d134a 0x39a000c01708d2)) (q (w 0x43423480010152 0x16c00b4001802e 0x14c6b640018002 0xebc209827a802f) (w 0x2974665811d171e 0x17ec15984a71b56 0x183c33d86f712c2 0x237c5a182d08063))) (q (q (w 0x16e0bf89b080a7 0x17e0b4869f06a5 0x12ec21c831f096d 0x3082030c4b5072a) (w 0x114183406b817e 0xe469e825080fb 0x1fe30184f50cda 0xb22041c1f11ad9)) (q (w 0x15aa042c00b001a 0x942054c0270052 0x25ac43440b58406 0x10c410e40d78f26) (w 0x3c65f18d6c81cf 0x35b207dc1ed1ad9 0x8446b641218336 0x3b60768d6c830b)))) (q (q (q (w 0x66e3e7800310dd 0x228a0dec2b30c95 0x71e67c81bf83f6 0xb620e4c1c91ad9) (w 0x5946b641f1855e 0xb162a68d6c8493 0x1bfc27a86c10be9 0x6846b642cf91d2)) (q (w 0x68c16182108343 0x1f0c17c88548347 0x35b2108c877114a 0x57c6b6430f9982) (w 0xc666238d6c82bf 0x35b21a9c0a9020d 0xdb41b9435f98d2 0x1b0418f800d0042))) (q (q (w 0x2a5c46f84f50a82 0x21ac2d788690dfe 0x18e21b6c7e10f9e 0x150447488490f96) (w 0x13d4010800d059e 0x1bfc360843711be 0x75e0eb8d6c86e3 0x35b21b9c2b31611)) (q (w 0xdc421c416182c2 0x1bfc6dd86c1108e 0x2134167887c86e3 0x34266437186e2) (w 0xdf6272864a86ef 0xc7c20d86590949 0x150447486c10fca 0x1ac40da431f8dfe))))))) (q (q (q (q (q (q (w 0xdc46038a968703 0x41c01486b88707 0xebc6b986df0086 0x18f435e893911c2) (w 0x1ce42a088e9012a 0xc046dd86030c4a 0xf565f98d6c870f 0x206a0aec64d02b9)) (q (w 0x21a21eec20307da 0xb3426e43f1919a 0x9e613c8cf0859b 0xa1a05ac0970169) (w 0x2f241d9830111c2 0x13342528da2850f 0x2540c6441b83f2 0xc7c2b785fb0976))) (q (q (w 0x1f1c1c387fe863f 0x10c604b8807012e 0x15ba0f6c1ed189d 0x1eec3ea886f1b9e) (w 0x2134547889a8873 0x39c3228bc888c7 0xe0e218838288db 0x14ac0fc85190369)) (q (w 0xd2c5de8505008a 0x23941d9828711c2 0x10c62be8bc90602 0x1ecc3a988111035) (w 0x1ef41f685f2894b 0x13163d889950f66 0x19ec4a382cd15e5 0xb3637b89410c1e)))) (q (q (q (w 0x113c07e86a50a01 0x1b0408687e519f2 0x1402264c3ed0dfe 0x11e463244c7898e) (w 0x20143fd8c05063e 0x1c4c6ad86ff0d9a 0xfc218fc3ed0dee 0xc7c04b868f0ade)) (q (w 0x1884389885b1ab6 0x141c1f686ff0dee 0x11e63478db0863f 0x271a26ec1dd05b1) (w 0xacc20b41d983b2 0x22042b7c87f0a9b 0xd722d3c7d110f2 0xacc2ca435d83d6))) (q (q (w 0x367c6f045af9b3e 0x17ce09d89c88bb3 0x17aa2fac2771875 0x21945c045eb9a8a) (w 0x141c37f86211026 0x153440746138f86 0x201c3e387fb101a 0x191644182d48c73)) (q (w 0x1f7444f800310a9 0x3e20c800e8c97 0x2e02073c0e70975 0x634373441999d2) (w 0x1b8c0ec450b8a16 0xe2c24541d982ca 0x2e94432448b969e 0xe40ec464d8072))))) (q (q (q (q (w 0x188446f81070112 0x197e68986598dfe 0x22942c783c909d5 0x18840b388951026) (w 0xa5c245458f8dfe 0x221437f8621020e 0x122e37b89771a26 0x21da34fc44f107d)) (q (w 0x284a245c1250916 0x1a964dd81911752 0x27c2358c0a10839 0x1072371c8130566) (w 0x1824245441d8112 0x22e433983d68917 0x107446086351282 0x141a20ec0cd0566))) (q (q (w 0x153e04480970a9e 0x156a339c6091a9d 0x19646b6455b8072 0x10746b647259372) (w 0x197e32f8d6c883b 0x20ac46e855b18c9 0x156c304831e8ab7 0x122c293865f10aa)) (q (w 0x1cbe61783a48ab7 0x230447380390d31 0x1b8c33a8621122e 0x215233ac0cd1026) (w 0x27453a448b8916 0xcfc01c8d5907ca 0x231c4a583a517d6 0x22e234cc31515c6)))) (q (q (q (w 0xfdc4e58a750112 0x1a641e3862b05ea 0x20ac3048ae3106e 0xbd632f848b0ab6) (w 0x141c3048dbf1109 0xbd643b82f51056 0xbd21e3c6091671 0x7d462142f58f2e)) (q (w 0x7ce1e9804903e6 0x1aac6b683930cb1 0x2a3c37f8b4f0c42 0x2840ec41f58766) (w 0xfde1e4861487a7 0xabc156802303ca 0x236c2478c6511ba 0x204c45482030e6a))) (q (q (w 0x20ac06688950fba 0x21dc42a82f50cbe 0x18cc64e81d88917 0xb6c464867b0072) (w 0x197c43b41d9819a 0x18ae17a88a88ab7 0x156c24586751055 0x164467c448b90ee)) (q (w 0x140c6e5832f0112 0x35b4000850716b6 0x1bfc36688550692 0xfb437b87131ab6) (w 0x216c1b480010a0e 0x34c43668713091a 0xfb417a86ff0dee 0x4283882b019a)))))) (q (q (q (q (q (w 0x62a197c8770916 0x141c04b882b019a 0xcbc07588770002 0x494245432f8916) (w 0x18ce6eb80588693 0x131a32fc74b0eda 0x1cbc1d2844f0622 0x35b43b183d10092)) (q (w 0xfb4696865f019a 0x44408d8507021a 0xcbc2458001022e 0x18cc3ba43118692) (w 0xd241888cdd17ae 0x122c0868117065e 0xecc11285a88623 0xcbe2c58d6c844b))) (q (q (w 0x207c3e481f51039 0x7d643b8725083a 0x1f74409854f0b1d 0x183c36b88dd1792) (w 0x18ac0fa882b110a 0x7d643b88550622 0x32ea1a4c03915a1 0x22940c686e70a12)) (q (w 0x28944158c65008a 0x1be4301863d02ce 0x2c443b88550dee 0xc44293862b03ea) (w 0x122e30d84ba83eb 0xe404480970d2d 0x7d44098c6511ba 0x7d643b882b0ab6)))) (q (q (q (w 0x140c263cb5b1ad9 0xd1c2c086f90aca 0x209c05888250dee 0xc4417a88170fce) (w 0x26c4af450983ea 0x162e0b2870a8ab7 0x2242c7c21904bd 0x5942c580390216)) (q (w 0x33419786030c7a 0x35b417a83110a12 0x35b410c855a865f 0x45c188832f0eea) (w 0x2c4442411783ea 0xb94454432f8622 0x45c19780eb0a13 0x45e17a81f5023e))) (q (q (w 0xbd648f8cbf1ad9 0x7d418880b10249 0x1640c383608163 0x43412a88f50092) (w 0x45c0588125061a 0x264a058cd6d03ea 0x12d426541178072 0x116426841878756)) (q (w 0x7d60c382690c36 0x7e341801f1875 0xc46301882b1ada 0x1a7a197c3c9064d) (w 0x1bfc474863d0d56 0xed430983618c06 0x22542ae82cc88b3 0xb7436e458b9026))))) (q (q (q (q (w 0xc442c5882a85bb 0x89638482248b17 0x16a644a82cd1025 0x1b5c18381870975) (w 0xb3c30788df008a 0x11423d42cf89ea 0x13d40f081e50086 0x7c41124613891e)) (q (w 0x1cc6cb41f18cf6 0x29340b2895f1a92 0x2744b640739ada 0x183c33d8372844b) (w 0x143458e86868c57 0x18cc20384908c67 0x494248c0b10b16 0xcdc19686f08b17))) (q (q (w 0x4343ac850107c2 0x31c26086090236 0x2c42488a150222 0x212c2db432d8b16) (w 0xcde238850107b2 0xcda1eccc4d0921 0xcb41ec83378982 0x285408880c7021a)) (q (w 0xcb62c580b10922 0x20ac19b89cb16c1 0xcb4075809704aa 0x4440638507021a) (w 0x2c42488001142a 0x31c2608a010b16 0x2c4248858b0222 0x162c62080c6865b)))) (q (q (q (w 0xcb405884910222 0x34945838302865b 0x1e8c06186e2866f 0xcdc41586030c46) (w 0x15444968d6c866f 0x25c16743d98a26 0x22543ee8813110a 0x141c415885507c3)) (q (w 0xcb4289870307b2 0x1b5c4fb888487b3 0xcdc28f83d90c1e 0xcde09284a10162) (w 0x1ab21ecc4411a91 0x125c19f8397003e 0x2fc17b864d07b2 0x35b43588d2302ca))) (q (q (w 0xcdc28988550566 0x134200fc32d0162 0xc5c69143d98976 0x20ac289801f1ada) (w 0xbac530401f865a 0xcdc19680b1003e 0x7a40278458803f 0x25340ba82630326)) (q (w 0x2214101848f15e6 0x22543ee882b1026 0x19ec45288550b32 0x7e00f832d0c1e) (w 0x131a19bc3b506c1 0xd8600f832d0a26 0x22404b896d0a0d 0x22a455e8613089e))))))))) (q (q (q (q (q (q (q (q (w 0x1f7442a882b1026 0x146c53643b5912a 0xd841da44418a32 0x7e09280b1003e) (w 0x55c128808916a1 0xa421b0c81313b6 0x99423d82af0326 0x2e0433b80c90016)) (q (w 0xd8428380b50d1e 0x80c310861d0c46 0x204c37f86250c06 0x1f7441588a50622) (w 0xcb428980b1112a 0xc460a1894c8523 0x122a00fc291003d 0x132c300836f0b0e))) (q (q (w 0x7a148c7310dc2 0x7cc6b6401f824a 0x8642ad85e483e7 0x35b461d81a7080e) (w 0x69e00f832d0162 0x30c15886910455 0x2cc2115c60f0cf6 0xacc5798691017e)) (q (w 0x141a1b0c60f0cf6 0x7c058836107c2 0x69c409882b024a 0x17da1b0c32d10aa) (w 0x150446f84a1017e 0x10042278a750112 0x9ea1dac0b115c6 0x2d3c05285ff06de)))) (q (q (q (w 0xf8630787270566 0x18413d82b70c35 0x114c22883e1096a 0x2fc13282631842) (w 0x195436b87270d82 0x25c30786ff11be 0x22541da8507056f 0xcb4452882b0fba)) (q (w 0x69c1b080b11026 0x7e00f8125110a 0x237a0d3c0930211 0x1f446f406b80d6) (w 0x182400f407d89ea 0xcb428984c706c3 0x13046928b08876b 0x13d21f0c60f0cf6))) (q (q (w 0x170c01c895f0112 0x2d6c05f84990e16 0xf846b681650cb2 0xed400f832d0c12) (w 0x310418641658162 0x2c400f8165076a 0x22a41728ab08163 0x2c400f832d06c2)) (q (w 0x2c62fb8506803f 0x21a20b2c0491011 0xac42c142e59466 0x74e0e98d6c8563) (w 0x33420a886b0c29 0x376c1b48b9e86c3 0x41a1b4c0091a62 0x79c09743b58086))))) (q (q (q (q (w 0xc60668030825f 0x2214415887710aa 0xb3c48c850687c3 0x21543ee88950112) (w 0x16ec2e88dd488b3 0x189438a825b03f6 0x17f2245c6030c46 0xede6ea85b3076e)) (q (w 0x30e44a681911ab9 0x122c1db821f0402 0x15742888bfd08b2 0x180c31187270b32) (w 0x21540c387dd112a 0x5d413082b30dae 0x251c307867b15e6 0xf8441585a91ada))) (q (q (w 0xede442801f0aba 0x21dc33080cd0239 0x2942508a02823b 0x4741ad85730afe) (w 0x185208ec82b0566 0x144408e43e1882a 0x4761db8885003e 0x24f44b08b3507ad)) (q (w 0xacc33d867d0ce2 0x221408e8d56876f 0x64c2c38566823b 0x141c047806088b3) (w 0x80455d863b0c36 0x22542dd85ff03f6 0x122e12082610fba 0x11ac20a808b064d)))) (q (q (q (w 0x174431d861503d2 0x1c543ee88950916 0xc0c12081750c4a 0x7a2045c9470566) (w 0x98c0648615065e 0x116404588130dc6 0x1c9c31186f902ea 0xc0c31086c11266)) (q (w 0x141430186f7128e 0x227c45286ff0c1e 0xacc2cc88950fba 0x22e00f811d1056) (w 0x1604193ca850729 0x22a44ff832f9726 0x22543ee889f114a 0x5d430787270e12))) (q (q (w 0x19ec159894715e6 0x7c415808b0c1e 0x1824045c885023a 0x8c004805a823b) (w 0x15b45a081410356 0x16e37f86210562 0x21dc0228c1f10a9 0x23c066834f09ea)) (q (w 0x7ec55d85071496 0x1f7444a82691baa 0x188c307867b1056 0xc0c13081750c06) (w 0x3722134cd6d0aba 0x2e3c04387350942 0x18ec04d807b0402 0x204c09a82690f02)))))) (q (q (q (q (q (w 0x157402d82cd018e 0x19ec4088763112a 0xc0c0ba860f0e4e 0x20ac4a381e10566) (w 0x371c295405b9152 0x2c6c2e781c30a8e 0x14142ca8a991726 0x5d402d88a50b02)) (q (w 0x18844d586ed0dfa 0x1bfc39c89470606 0x227c41588a90566 0x47404588950fba) (w 0x804235405b803e 0xe4c5e440878e6a 0x27435d408b8766 0x1e644bd82f0823b))) (q (q (w 0x7940f0847a826b 0x2b92134c48f0086 0x337c0aa42b184c2 0x45a1a7cd6d19ae) (w 0x41c08bc039185a 0x122e0c88a2688d7 0x2c12248c50f1485 0x36945e4844f0942)) (q (w 0x204c3488302892f 0x1cd4332830289a3 0x134412089471376 0x20ac43b82b3019a) (w 0xc0a280c05b112a 0x146615982b18562 0x189450883010cfd 0x14a2a8c8df0112)))) (q (q (q (w 0x156e2538a5d089e 0xe5c1b3802900bd 0x2fc374405f977a 0x40c04a805e86cf) (w 0x1aac42a864b0602 0x15b644f87dd0dfe 0x15045a7836f0975 0xe425081b1014a)) (q (w 0x15b41ad88210936 0x32405f847f0aba 0x1f7444a86ff0c42 0xd9c2838491110a) (w 0x30e06187a31882 0xd9e28e851b0bf9 0x140402d801f0185 0xd9c49140c39056))) (q (q (w 0x5d439382210356 0x183c18187351376 0x20ac15980c3128e 0x13d2061c05b0482) (w 0x36542834221887e 0x1a4405f811c86df 0x4761598303000e 0x229428482b7114d)) (q (w 0xc01c88551042 0x227c40980971702 0x1bfc310847f0fba 0x141c307872706ce) (w 0xacc18189cb023a 0x140400f80c31056 0xacc26880bf00b6 0x208202dc0c31056))))) (q (q (q (q (w 0x2e04061c0bf0072 0x49402d411d8d1e 0x227c6aa8876887f 0x1b0428380fd1372) (w 0x302268c0010dfe 0x1cf426484110202 0x21541808d311aaa 0x141c3ee889f10ee)) (q (w 0x1c5442d86ff0d82 0x1344060c0010c4a 0x132600f805b087e 0x128419f83cb1571) (w 0x1d8c6988d3907a2 0x141c0868c4d10ee 0x345400086ff0d9a 0x16c08d801f0992))) (q (q (w 0x7c44f43cb887e 0x1ae4545839087a3 0x17f2246c301091a 0x15e404b857f040e) (w 0xd1c24088a519f2 0x1c9c180848d067e 0x1bfc36686ab0c1e 0x12ac25687dd112a)) (q (w 0x16402487f8840f 0x6444c8820710aa 0xacc1eb89bb03f6 0x1d8c68a86091152) (w 0x141c086882b189a 0x10fc1e5830d0236 0x4301862307a2 0x1ae2024c87700b6)))) (q (q (q (w 0x1d82080c10116f6 0x42c5ec8043031a 0x1262103c6c10c42 0x141c05f80fd1546) (w 0x2a641b543cb8002 0x6341f485b50762 0x42c5ec843b0086 0x40437f86c10c42)) (q (w 0xc0445483cb0e6a 0x215415984c10c12 0x1f7444f882b0156 0x12423f8507112a) (w 0x16c00086ff0d82 0x3aa080c43f003e 0x81c04480970cf2 0xc041e5873503f6))) (q (q (w 0x20ac42a81010566 0x11fc28387dd113e 0x189450886ff0d82 0x31c260801f0002) (w 0x12421f805b0222 0x53445884708203 0x31c2608c4d0ec6 0x44408d843f0202)) (q (w 0x1c42024c04900b6 0x17c35b86a70d7a 0xc0407e80ff060e 0x12202dc0010a0e) (w 0x223c08c41018c0a 0x255405688510fb2 0x319400482688217 0x9a208cc8050c26))))))) (q (q (q (q (q (q (w 0x464440411b808a 0x1f4443c884710d2 0x36342204119903a 0xecc20e8826829b) (w 0xacc1db8b08840f 0x255410388171a52 0x207420e8868840f 0xb6e0f282da86d7)) (q (w 0x2c246d582b31035 0x81c1d8c60f0cf6 0x80c1eb420786d6 0x180c1d98623102e) (w 0x42e60b89550216 0x209c40782b31471 0x36ac40d43b7815a 0x111c49e84888797))) (q (q (w 0x132c04480110dae 0x129c0708a390a0e 0xd82070c0cd1b7e 0x7940f0809304c6) (w 0x28e424786130606 0xacc07087cf1006 0x3821b0c3cb029a 0xf2c1b088450566)) (q (w 0x81c08c810b076e 0x353440b40e18202 0x4664aa841d0217 0xc841948aef0e8d) (w 0xec20e2c685038a 0x466080836b0232 0xc44288d291bc1 0xb6a018c9550216)))) (q (q (q (w 0x1140d3420784ca 0xc60188daa834f 0x21cc43587cf0c25 0x153443842db9036) (w 0x21ac3e782db0a9e 0x211440d88731006 0x46408080e10062 0x23742a7856e85b7)) (q (w 0x21e44348881100a 0x46416d881d0fa2 0x2c8a070c10101c2 0x1aac02f411984e2) (w 0x286050863680bf 0x156a16dc10b1b55 0x7e21b0c2db019a 0x1884275830502ce))) (q (q (w 0x1bfc47487db169e 0x208c40b810b104a 0xd82182c81f0f92 0x12ec3f243618202) (w 0x241b48591031a 0x31942fd84a3004a 0x3342178ddb11ba 0x1b34360855d05b6)) (q (w 0x189438a8d5b0dfe 0xbf43f2436987da 0x6340e184bb08c6 0x17ec25180250012) (w 0x10bc6ed88dd18ca 0x356c1b48305019a 0x1b04366871510b6 0x141c1f686ff0c4a))))) (q (q (q (q (w 0xc1608080e106c2 0xf0c190821d00f9 0x1b1406481f508b6 0x71415881e503c2) (w 0xacc4a38af3030e 0x2d3c208886b0f9e 0x157437f86ab11d2 0x1b5c33d855d050e)) (q (w 0x1bfc355860f0e12 0x151432d43618f9e 0xacc4818a9915e6 0x141c229843086d3) (w 0xd841b4887086d7 0x183c474867b089e 0x21bc4aa884510e6 0x12407083051036))) (q (q (w 0x36fc28343058202 0x40407082db0142 0x40c02f42db860a 0x1bfc1588301012a) (w 0x284283819b0566 0x1f3c422881b0aba 0x153440d405f90de 0x21c43e7886b10e6)) (q (w 0x40418282db00be 0x146440e405f81c2 0xf2a02fc05f07e2 0x9a44e240a18216) (w 0x113c355808910ae 0x23a437f86130126 0x2554422880310e6 0x28401887cf10d6)))) (q (q (q (w 0x2bca018c05f0202 0x19ec02183c9051e 0x183c30188dd18ca 0x211c43483f1100a) (w 0xc440e87d110f2 0x100c24a403180be 0xf4c6b6405f904e 0x40440b805f0072)) (q (w 0x17d46b6405f8062 0x17c474881901c3 0x17e080810b0092 0x35b2147cadb0935) (w 0xdcc02f42db9972 0xf6202fc60f0cf6 0xb3c0c38095060e 0x38a182c7d9111e))) (q (q (w 0xac21b0c4b10ba2 0x221c15982cf0206 0xdce3128a110afa 0xdaa1c3c4bb070d) (w 0x1b5c3558a111232 0x183c37f86250822 0x209c0858b4f11d2 0x24621b5c47f1046)) (q (w 0x13d21d8c03100be 0xf0e37f86ab1526 0xe1a1e8c89b06e6 0xf0c04a8307111e) (w 0x188431884f5020e 0xd9c1c343d38dfe 0x10c0c682b3030e 0x1c9c36b83d3008a)))))) (q (q (q (q (q (w 0x28442be83d10c1e 0xdac1d885070c4a 0xdae02f80310202 0xcaa1e8c9190061) (w 0x12ec17e8547077a 0x79425a8395002a 0x189c4a388111bc2 0x2540478415060e)) (q (w 0x212442684f5020e 0x188431287cb102e 0x328a00ac8510dfe 0x40c2668061010a) (w 0x378415881e10192 0x5415989471022 0x183c36b87cb1092 0x1bfc3608817109a))) (q (q (w 0x40442886030c46 0x17c1b583d10a0e 0xc2368a8e802b 0x208c413810b0602) (w 0x1aac30786d7103e 0x1894508857d0dfe 0xf0c1828106811f 0x1bfc310860f0dae)) (q (w 0xc081851885fb 0x1894508857d1136 0xc0432780028657 0x2a3c5e4844106e6) (w 0x23c17e832b0766 0x28441d885070afa 0x189436b87090d56 0x17c23f860f0dfe)))) (q (q (q (w 0x12401880150c0a 0x12841748d1a8007 0x205c08088511bc2 0xe01880150006) (w 0x56001862b1039 0x17e4a3848b08c9 0xe42174c01507a1 0x55c19f852f0b42)) (q (w 0x2fc55b8b73093e 0x251c57982b104c2 0xc0430288810566 0x1aac50882e90a0e) (w 0x183c33d86ff0c4a 0x124018801510fa 0xe0018847103a 0x136200ac22111bd))) (q (q (w 0x19ac0c686df0756 0x69c2298cf90086 0xc0404b8b810d1e 0x208c40b87fb0706) (w 0x183c36b881f0f92 0x88637f86c10c42 0xb3a174c88b0599 0x1c9c04b82b306ce)) (q (w 0xed40c642fd8c1e 0xb3c25d8095060e 0x202c4038383030e 0x183c36b857d05fa) (w 0x189450886ff0c42 0x79c35181f08657 0x123c0f8888e86d7 0xc1c08341f18c1e))))) (q (q (q (q (w 0x1bfc31081a704d2 0x76c2b88bc2860f 0x111c22180391742 0x76e2018513092a) (w 0xdce3ff8011101e 0x7428f83df05c5 0x1b404e84991442 0x100c24a84470072)) (q (w 0xdcc00ecb030e3e 0x305c1b587491ada 0x1fec3e38011101e 0x149c08080310ffe) (w 0x35b2171c0490006 0x2ec4413844f03b6 0x14cc323865483b7 0xdae22384430112))) (q (q (w 0x139c25f83591ac5 0x17341f2836b089e 0x1b5c10185bb0b7e 0x140c31287150c1e) (w 0x76c40b436b8a26 0x746b641db86d6 0x2ec4413874b089e 0xcdc018810103b6)) (q (w 0x312200ec2e30092 0x1e7c28f82dd0566 0xcdc0a682cc866f 0xcde115855d1606) (w 0x99413181ab0d11 0xacc579894d0d1a 0x19ec3ec888f03e2 0x69c30186230c1e)))) (q (q (q (w 0x7c610186ff0c42 0x183c33d836905d1 0x19043eb436b8766 0xdaa1b9c141028a) (w 0xcdc0f88a8f089e 0xb8c0ed8527003a 0x7602480310202 0x98c23780e306d1)) (q (w 0x251c57984b10ee2 0x214412982cd1bc2 0x7442488170f96 0x404171860f0cf6) (w 0x61c073401d8092 0x1f1c0d28c17059e 0x1b5c3ff88070ff6 0x39e37f86ab0c1e))) (q (q (w 0x1f2441389750029 0x4fc17e4015812e 0x189430e8015016a 0x329400584cc83b7) (w 0x1f2c42880b50566 0x1a3c01081db102e 0x188430e80e71702 0x7428386ff0c4a)) (q (w 0x404001803108fe 0x1cd405f82dc803b 0x9b422d8201063a 0x19bc36281f5101a) (w 0xda43c484a103c2 0x61c25881c502ea 0xacc4ba8de1128e 0x69460d880f182e)))))))) (q (q (q (q (q (q (w 0x201c3fd87c70022 0x1b5c33d847f0ffe 0x1bfc355860f0e12 0x2a1425941c58856) (w 0x15cc46f857f011a 0x2ad416e8493017e 0x113c215860f0e12 0x10441be84b283e3)) (q (w 0x240c0f8882483eb 0x10440fa831d0a8e 0x81c5e4878b0942 0x209c0858975030e) (w 0x207c3e488231762 0x10ac30786d70cf6 0xf820f8c511038a 0x28e413282630356))) (q (q (w 0x123c1598af3129a 0x183c33d87d9111e 0x80c37f8621034e 0x19ec1b482cc8403) (w 0x94e547844f0c1e 0x7c410083b3029a 0x2e4c193414d838a 0x251c103832e83e3)) (q (w 0x1f2c42882cd1bc2 0x5344268849102e 0x183c384867b038a 0x71665284cc829b) (w 0x214400580210566 0x2d45c0868f0f96 0x141c11080e70656 0x1894310861d029a)))) (q (q (q (w 0x124080801d0dfe 0x288200ec0030062 0x26f42ea872100da 0x279a100c4011416) (w 0x1db4510808d017e 0x804227846f09ce 0x42e00384010216 0x12541b9844104d1)) (q (w 0x1c2431081a70082 0x1434200860f0dfe 0x21442a6884e8403 0x42c10088490f96) (w 0x1c126850d0c0a 0x12400e80030062 0x80607385068217 0x110413481410621))) (q (q (w 0x13d40228015060a 0x1c2436b809711be 0x2d6403040158c1e 0x214432a89471bc2) (w 0x5442488170f96 0x183c37f86d70d82 0x141c0808201012e 0xc018847f0216)) (q (w 0x141c30280e6802b 0x4fc0ae40e7800e 0x366c4aa410182e2 0x29743bb410b896e) (w 0x576227846f1336 0x111c22583f50d29 0x31bc08082508403 0x8400581018406))))) (q (q (q (q (w 0x9a61d488e88443 0x119c27a89bf11d1 0x266c48b876c84db 0x2b8c291846f0072) (w 0x22404b808d0a0e 0x2b8c23088ba859f 0xc7417842dd8a4e 0xbf6234889285c7)) (q (w 0x98444e80710175 0x55c128824f03f6 0x169417883310032 0x127205dc50d06b2) (w 0xcfc2df89ff07ca 0x1194364828d0516 0x93e05f880b17e2 0xa2411685490d11))) (q (q (w 0x1c5450882930b76 0x22430186230c4a 0xa361dc82388513 0x27fc1f784b50701) (w 0x1164145840f027a 0x1414232802f0b7e 0x1c5430e87270406 0x32437b86f90c4a)) (q (w 0x2a14066886b0f9e 0xbe30787090b02 0x1502145c55b10dd 0xa24227815d052e) (w 0x6b40ca85bb0a3a 0x28e410184770a0a 0x23404986250e2a 0x368c023415d91be)))) (q (q (q (w 0x63431483951792 0xcfc4d0404782d2 0x5160a2850a82d3 0x6561f284a103c5) (w 0x308c6d183230849 0x13340c680d316fa 0x207c23f870b02ae 0x284430786d70f92)) (q (w 0xe467580a90c4a 0x208c41284f5010a 0x23c05840a98712 0x2f2404584a11036) (w 0x1f2440f8817151e 0x1aac310860f0dae 0x22e05f88270dfe 0x25c04981ff0611))) (q (q (w 0x41c0148a80811f 0x113c5ee40298086 0x28042508b4e8163 0x296a0f1ca450752) (w 0x166c41341ff87da 0x1efa144c81b0e96 0xa4e3d987450b36 0x2f2418084411ba1)) (q (w 0xa5e22984510766 0x141a182cd4514a5 0x227a14bc497052e 0x141a184c44f15c6) (w 0xc244a8424d849a 0x6760ce8d6c8613 0x35b20e7c1cf1ad9 0x7346b641eb83d6)))))) (q (q (q (q (w 0xc462bb8d6c839b 0x35b20bec17d1ad9 0x25bc6b6431d9302 0xcae5ca8d6c8647) (w 0x35b2197cbb51ad9 0x2eac6b6433197be 0xdae6388d6c866f 0x35b21bec5291ad9)) (q (w 0x337c6b643818ea2 0xe4666c8d6c8707 0x35b21d5c71f1ad9 0x1c3c6b643b1957e) (w 0xf0e56b8d6c876b 0x35b21e8c4f91ad9 0x36646b6420b8416 0xf663ef8d6c87a7))) (q (q (w 0x35b20c4c1891ad9 0x2cb46b643df974a 0xfa66508d6c87c3 0x35b21f7c6fb1ad9) (w 0x190c6b643f58b62 0x103e3758d6c8803 0x35b2028c0511ad9 0x2de46b6409f813e)) (q (w 0x10766568d6c882b 0x35b20f6c1ed1ad9 0x22346b644259886 0xc2e1858d6c885f) (w 0x35b2114c2291ad9 0x60c6b640cf819e 0x68e0d18d6c8307 0x35b2218cd1f1ad9)))) (q (q (q (w 0x17bc6b6443f8b82 0x1fe03f8d6c88b7 0x35b2054c0a91ad9 0xd746b6427584ea) (w 0x5960b28d6c86bb 0x141a0ecc1d91ad9 0x340428644618002 0x35ec28344638a06)) (q (w 0x11b602487c288cf 0x106a238c1570cd1 0x114c1f68cf9001a 0xe4410836d1036) (w 0x2e0404b80bf0042 0x1eac40e88270d1e 0x183c36b87c9103e 0x141c1c486030c7a))) (w 0x6db 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761313),(1,8265069188811980013599),(2,220454363152390),(3,986406528108871734),(7,51509653890049997393332488773183012898),(8,119309226369078),(10,69823731151933641047932959),(11,102814068252702),(14,67707446794710361238143007),(15,136354945515551),(20,827030388608137522873677111307),(22,247603725368623709387250311174),(23,318540519233640451970641996846706515501083),(24,8265123243002826063903),(26,102816619053134),(27,111611974221965),(31,136903627563122),(32,16107921520),(35,58488323974438838011211413023740739590),(36,16644522015),(37,124257364795506),(40,16644530319),(41,65289926773522866186215450),(44,68009715026031669142495374),(45,155186373676203131736270024878639024398342),(46,1080982120619196528),(47,42921109856421877576589344),(48,8276094731444385803449840840212502),(53,66192267688615845080326166),(57,1058472920723611831),(62,123615579906890551083130902),(63,70729022883976696117321750),(64,15033622624),(65,16174686377),(66,517972787932028935),(67,19109822904841900322993826641530314778),(69,39881505337843831513795003048886788123),(71,193140409412957761349448032266),(72,129205166882930),(79,136353334911146),(80,72543592885137672176615456),(82,7248511035),(83,16107970672),(84,21377026329784037170336142622184205849316938702870),(85,136349911097375),(86,8855419042361449373723),(87,9150621008333282426977),(88,121510598287392),(90,93695994163116321102151711),(92,131956093870192),(93,231991008258493402158758956386207166809702213739798550),(96,5030607102133806601609147729567770),(97,1058466322847064079),(99,1277980),(103,129207314636983),(105,27202970916779489044283398),(107,8265123215508593377328),(110,136901479833714),(112,136904701304985),(113,279804675603033005058632851490),(114,129205167079578),(115,338958460279494477971629555504209818026015),(117,12214255649),(118,136904701427881),(120,102815948292238),(122,954876934013198478),(123,8265132240304329556001),(124,127001244287006),(125,16174686381),(128,767557584737651224679039451142),(130,1288047087694594070),(131,1288047087694594062),(132,1288047087694561294),(133,106394327545140722933628960),(135,554663030772336848386302378015),(137,1053962723153625202),(138,136355885293757),(139,8634112174271495790607),(140,136903627563189),(141,2292159897098957734867316498489359),(142,708172734943746073946409402399),(144,12550774955),(145,27808651527870649867649038),(146,16644833313),(147,409845160357371918),(149,10201727009),(150,1657439569421631536),(151,508960090381287441),(153,131956093706352),(154,7933054828629254611086),(158,51509958133631061579194132508990234634),(162,513468638280368134),(163,14905419600110310195234),(166,22747295633483000732847273209237072761528487510047),(167,8855491060922825105507),(168,106393737249296278226206736),(169,100617260679225),(170,12081004712),(173,127008023109787),(174,1373279151223546519144937708425887866462474812020370956314),(175,12282306727),(176,15503532199),(177,1085494518957400233),(178,1040451924674601105),(179,10551947481160811274251),(180,914293953456300074),(182,827016490425324027076103684110),(185,891425031278863905493223014470),(187,995414828620832910),(188,136354609979506),(189,34156102444244242884984849),(190,11409891470),(191,222653386407942),(193,132506654679182),(194,846779545558401138),(195,1585320400450592800),(196,127008761004201),(197,4243016879569996300310),(198,224852409663494),(202,2620638406831602814324314530653114042662772750),(203,1342104577746755594),(204,1342130966025822218),(205,4665493985154719288114523450630166),(206,15772000427),(207,129205167038621),(208,129205166882958),(209,8375664074963968802930),(210,8855446074959027961910),(211,10551893424771143294983),(215,896300930824261719805153853446),(216,1012721393541430119660534218762),(217,2028481148540296019733353320390682),(218,1747451636638908488),(219,131948912320545),(220,128452353101016640017219596),(221,98967926169768),(222,32439284269081),(223,6644457523),(225,1837523629186318408),(226,279798025145740856221778395142),(227,445904196563525654),(228,136355213959322),(229,16108069005),(230,11879669927),(231,11879669903),(232,11476983951),(233,96768432914471),(234,11812552870),(235,11812552846),(236,571983609863666220870838517791),(237,39880612686489284205381973851135803423),(241,8670956116774625222688),(244,277328793864097631546246447120),(245,11879686289),(246,1085493966584332461),(247,11879653521),(248,4103490942106231338197887437792529710309457952),(249,72846414640353093008728209),(250,136129065544308749951616299852483130572832),(251,62126165319697),(252,213857293385734),(255,517967289569173578),(256,8523382169133892862102),(258,1378133375436881971),(259,1441214006856851488),(260,71946777681972486200700469567958466566),(261,8892172917275649982630),(264,9150639022733335093335),(265,12148170866),(267,12282405017),(268,12282388594),(269,12550824050),(270,123624987840968476691021847),(272,6287831734170838832580038173573135),(274,120411020517529),(275,7453326878972119457846),(276,15975627996159088517142),(277,265742616732360733),(279,136905304703072),(280,123709756686493),(281,1116996623853338792),(283,8671005662968670707854),(284,940868888227695156322321924168),(292,15503646887),(293,1657386792527863825),(294,124259511713878),(295,34714790017238424358510784356600276217860557553691),(297,41374554125714602089244738246205169696),(298,16644177953),(302,8597025012095827361942),(308,114905475383328),(309,9150539939142346096754),(310,571990863640075441368765554710),(314,16711606441),(316,75263602079690012673384598),(317,4317051569790144544820),(318,134152365236338),(319,136351858475160),(320,120410080493651),(321,12617998509),(323,3925385790961091677622365131012634857477242911),(324,871582331249702756118868475936),(325,569518312461003295929179299866),(326,63140642274285413818770416954155606088),(327,8855495625552529277082),(328,4817106620352974329084949132552847492632559648),(329,106394327545106638072709150),(330,8264825971336050040848),(331,33618463044419340643590562003483323048448003530784),(344,6751778579393078878234),(346,710640149700285549333606301718),(347,298106297092147473963351971644373475786783),(348,55497419007053436558229603100800909382),(354,86446866914381592246091807),(355,12685099164),(356,517972787932479526),(358,4243228573493239406624),(359,389324404664698830578083149166215768039447),(360,50583642456090),(362,279806791333785190817610465314),(365,136904835915959),(366,9187518998432672448654),(367,75264229494205337833234615),(368,247617025508246573941046968348),(369,14228750409),(370,70730425570698803507068954),(371,34156176172663297475412002),(372,8633594198731293909024),(376,14228750536),(377,14942272545964605792262),(378,70730683852137989001371681),(380,4243233072146943696927),(382,8302012232489628852247),(385,4026990624),(386,72543814300120747335745566),(387,8295785332568472041008545321451551),(388,9150593980686123450457),(389,8892389100503392747690),(390,1277985),(391,12349530281),(392,1058470171139219629),(396,1080993118688862322),(397,9150548930937900752922),(398,132506654916777),(399,304929226564942226107159912208006857883679),(401,129758144315579),(403,1010270297401725456251433525341),(405,129206509478033),(406,1117021915707818015),(407,127005405561001),(408,12416532649),(410,261232970529062918),(411,1058470171877425339),(412,53198934889711963091353740),(413,1040455773166624969),(414,66800678634040638034854036),(420,11140472847),(423,1058446529826791566),(424,1058459725644046478),(425,86442144147048117584379915),(427,8670956121173276180594),(430,1058472368484491409),(431,127005942538418),(432,2373326683992125266893367876657186),(435,25502195772),(436,792356888744416792031225405472),(437,1022419932166848682),(438,39881606794466157098653364500373626912),(439,963800558974787610),(440,569520125517628268653828104214),(441,15704399907),(442,113813212414094),(443,2878011849765004894218),(444,15906595021),(445,1117012561536606283),(446,132506655146153),(447,1008909128519385149),(448,1121525515335049330),(449,100616656527502),(450,247617327739620395210714185762),(451,555359932556746787041540696226421193048095),(455,465561775529117575924051373723523234783266),(456,102815948218510),(457,30512035821975053840924863109280808301809214152731),(458,1837523630058872904),(459,1504245711217672206),(462,62266542718689726740455502),(469,136904701657257),(472,1049465169229775018),(474,1058470169796780186),(475,72543592795063481814351903),(479,4243161012352003268634),(481,69823362217045024662757491),(482,12683968544),(483,132504976212001),(484,14351814606019314769930),(485,8043618138999738548256),(487,8523382168583801094294),(488,132506654687401),(489,127005942538393),(490,129207784521915),(491,1414180314733232159),(492,16174710961),(493,132505379938449),(494,65893319875754501448589363),(495,132502292406414),(496,127005875200114),(500,131957167767739),(503,1058448728313266330),(504,8265123232001669980187),(505,842273747042017394),(506,127006143864982),(507,2028377149487147582856308617043978),(508,1080987068354658400),(509,120410819158130),(511,14295916658),(512,8523418181985845526698),(514,14430134386),(515,14698569842),(519,1117019163975827610),(522,69823509827029155035996183),(523,34458555305117729574633504),(524,26296202859673312393682958),(526,9150666051479267491982),(527,72543592795042589884809246),(530,72846414640353094082592913),(531,1012721393541430119660534341646),(532,604182446987125824255425675357),(534,70726329902555008782991400),(535,123157851938846),(536,1058472368820109454),(538,39881383673105234429523128596029956128),(539,1540279456911474710),(540,4665494005707380626330798604795936),(541,1540278906820018198),(542,8523287577596651708530),(543,8892384613398117712041),(544,1657386792058101839),(546,11806997150253545947166),(548,8264961050187745640480),(554,1040453024387555530),(555,1504313881341321286),(556,1630361895557357613),(557,8670951612624504430707),(560,704545),(561,916146661986501892092209881143),(562,517976086736068650),(563,12766110732555360362522),(565,5801348572104041671359003426545690),(566,2031802),(568,11409670183),(570,1080990919330308294),(571,517946396431958042),(572,470998320466051795553780915749505871372314),(573,136122750940485778154724214206602305159174),(578,1058470171474722986),(579,1558296054712647754),(581,9529860139),(584,1053968771340230770),(587,871575984278145038657843224608),(594,981886983012753498),(601,30226429398166602210934808),(605,15052993577442018517068),(610,70730204191705493173559326),(611,1117024664487215287),(614,2877845206683120386054),(615,12987016787981636993041),(618,63778184716348),(619,12618009843415447429145),(621,29319845686869884500394006),(622,175933739204640),(623,123157181997089),(624,199018785882147),(625,3689785682599610654746),(626,30226724577590380878692386),(627,136903762043084),(628,131953543487632),(629,960673812940915499691307376719),(633,52174227224088951577941800193437548550),(634,17594266599438),(635,2066251526631850164238),(637,1121523865061097589),(638,131956428636193),(639,127005875323022),(643,1753174),(644,1117024664688214071),(646,129208120270962),(647,15705358563),(648,15436898419),(649,15705333875),(650,72543592885088743304986653),(652,824191169549557786),(655,121510733349021),(656,136903761952921),(658,986402131404865678),(662,1612345298024603689),(671,129205166981262),(672,53332488683552),(677,86441184830811531334901786),(678,34458555305117729507524640),(679,8671010108833265868823),(680,5030490702218178994472247483424794),(685,7932536850888888934426),(687,517973337956999210),(688,12765561280206480253002),(689,116004315774998),(693,58830449360938),(701,1058470170803388525),(702,1612415116274950179),(706,3221479453),(710,1116971880008876064),(711,100616455241842),(713,1058458625931321514),(714,62129588371516),(715,131957301805228),(717,12987016787981838319633),(723,72544183261973241689235488),(725,1085494518957351078),(727,8265123191870233993246),(734,63779392602162),(738,8855477611153751400601),(739,134155586650226),(740,134154512908402),(741,26297162157928485549760538),(745,1675403390463148084),(746,136905641074802),(747,136905640812658),(748,67707889187795459314548766),(750,134704403030131),(751,871582331471045670604538036256),(752,30790016974870),(754,7748465774756885626994),(755,114905475416096),(757,72543814246050064016605214),(758,12415631392),(761,554652754386361290527830343824),(765,436899196801646618),(769,432),(774,30226244885683268952866822),(775,413),(776,113813212446865),(777,2292159897098957734867316498489366),(779,12684992654),(780,128655344058510),(781,15089887040847405711394),(783,4169450593402606714912),(784,3514655),(785,3547451),(786,420),(790,32040223802813787805122570),(793,1058472920723660914),(795,1035946125620854898),(796,72544183090873840452419616),(798,3547423),(799,129205167063182),(802,2312474501910114107491277431275554),(804,12617998506),(808,3186987),(809,121510599155912),(811,3350827),(814,3186995),(816,136354072371293),(817,103371201177185291808202822),(819,85216178167850),(820,11409866894),(822,3547447),(825,132505781616673),(827,11437373169657520209951),(833,3547457),(836,30225064149929771279663110),(837,6899906535768945041562),(838,1414163272303001611),(839,10551929453568162258970),(840,18136064266755552825303066),(841,396364600662482975),(845,995413729243398294),(846,27506272499040244306853919),(850,4766938253468644911761492611129370),(852,1585320400987529296),(853,3514703),(855,752164366870962246),(857,13577312603838975057999),(858,3948067152569081397327),(860,463918595677175822),(863,8892375605647496257672),(864,3514711),(868,1630365194696540234),(869,73752592536779443454320793),(870,3514715),(872,31738066301526758991953954),(873,128657558978711),(874,119861063303371),(877,114363102478481),(882,120410080764018),(886,3481959),(889,1080993118353580234),(890,123323641973908741550309414),(891,416),(892,3416427),(894,3481963),(895,428),(896,12322888955435275247623),(898,120960977641626),(899,1058466323385409693),(902,103915862761628),(905,3416435),(906,3449203),(907,136903292002418),(908,126458870415393),(909,101716906524814),(913,62129588273200),(916,118209782366374),(917,130307833036989),(922,32989308665882),(923,16711385121),(924,424),(925,136355885252793),(927,86441553801710807428620317),(931,827043686533867342118183862342),(935,1080987069696835665),(946,1080993118353334442),(947,136901614207129),(949,1121520563573293170),(953,53330340937759),(956,103916399558813),(962,1080922741420982302),(968,1053921485226065969),(976,940943845724080294948726726754),(979,1058466322915647630),(988,10469253151),(992,1053960524197716082),(994,1121523315976560841),(998,13208337187768711716937),(1001,842274846687944858),(1005,481935193277063238),(1011,123157785034785),(1013,103366643630194),(1014,103366643654770),(1017,972895731106570441),(1018,131953946189936),(1019,15100739608),(1024,1414224295198384181),(1032,62126366646289),(1036,7896044216647773003834),(1040,1058466322848104590),(1044,109412029935226482185691215),(1061,120410819068061),(1067,8043744286519219970071),(1068,126037084249176273226006554),(1069,1666451723256750181),(1078,1121523315238363340),(1082,103372308143959300899389462),(1089,282284485096417928274269052962),(1092,1035926881885814886),(1097,1013393482733314071),(1102,124258908258418),(1109,102815746965618),(1110,1121520564580032626),(1111,12322934001327489499206),(1113,8043465012764586795031),(1115,124259512311922),(1118,134705007009907),(1119,4026925088),(1128,1080943079432912926),(1129,9150580471538992431218),(1131,8486484160886587252763),(1135,17594266632214),(1137,1058466873409683661),(1138,100949475365906288218857546),(1140,53332220182560),(1149,9150666051479267893455),(1153,62129588469840),(1155,101167351930994),(1156,1035945575932575886),(1158,846779546565165170),(1159,75263048690874751508447377),(1160,134153036587122),(1161,101167352135703),(1165,120960977658043),(1167,15033565217),(1168,1013423728900579470),(1172,10551974489564368805902),(1177,3514721),(1178,2892097),(1180,3481935),(1181,103366957998188231465033759),(1183,1711429987989159965),(1184,3416379),(1186,8080583733670604152890),(1187,3959816224),(1190,3959832618),(1192,1117015867252736089),(1194,8855419053355559501905),(1195,10588822941716789379103),(1200,3416445),(1204,7895909108658951815200),(1208,9150602976892477169778),(1210,508960089508675613),(1211,3416411),(1212,106393515591103980252037152),(1214,108203104070562660382826534),(1215,63779392733266),(1219,7785513052),(1220,128653330300989),(1222,117659959230487),(1223,1630365194696343594),(1225,1053962173465280654),(1226,1053905541636317214),(1227,8634112118189757710366),(1228,8634112177563386011744),(1229,8043600154838469697559),(1230,792375319070627035314632597536),(1231,8265123215508995563547),(1232,517972787932512298),(1234,14430150809),(1235,102816686727318),(1236,102816686727321),(1237,3481969),(1238,123159933321309),(1239,1117016964482875506),(1241,842274297670320242),(1242,1053962723422486682),(1243,103366643867802),(1245,32989308600346),(1248,102816753819802),(1252,55616786528941771532173456),(1255,16175071328),(1257,1098993770350174322),(1258,8265118744350733107257),(1260,8634085150470546735193),(1261,1040455773166624934),(1262,1612398074918617126),(1264,114856808120259114409836573),(1266,120410953302203),(1268,59485062437019639940397353020015870024),(1269,120960977617083),(1270,11437499272096421175334),(1274,13355960682153647882282),(1278,7416487435123968778406),(1279,1711429987989159996),(1281,14765744330),(1284,118210788810902),(1286,16375799922),(1288,3449191),(1289,1058472919582457970),(1293,1044962121573064870),(1295,118211594494102),(1296,120410617782426),(1298,1630431714076123171),(1299,11409670193),(1300,118761685475478),(1304,114856808354507317928738876),(1307,75264635128894884081279129),(1308,517946946456313882),(1309,842273747041992818),(1310,32039412254177977467748358),(1311,120960977428594),(1313,124259512279154),(1315,29319808829440772280672285),(1316,63779258589276),(1318,129207314800791),(1320,124259243876466),(1324,481935743771099215),(1325,53332421525578),(1326,53332421574688),(1327,127007620407462),(1329,175925618802717),(1331,2028466291749516060052333485178886),(1332,104576031436796394391986205),(1333,134702725243050),(1338,1040449725517127830),(1339,1842027227269890082),(1342,72544183262030423676157994),(1343,15167873138),(1344,12322934001327489499150),(1346,13577312604388663763017),(1347,481935193209544730),(1351,508960090113040416),(1352,12987016787981636984849),(1356,63779258589244),(1357,1121520566325100658),(1358,508960090381549647),(1359,14497276083),(1364,436899746691670033),(1365,11812520078),(1368,15100985398),(1371,14161477815),(1373,118209849516210),(1377,10551893412126692392977),(1378,108211921663782136115421222),(1379,8560329705974532849870),(1383,1121511768352768114),(1384,11141234737),(1386,1441281085924638752),(1388,846779546565034098),(1390,856725237389638826925274415130),(1392,4169319978016350322705),(1393,127008090284239),(1395,7505070978810781986970028349177906),(1396,12322906976431257542670),(1401,175925820325920),(1403,126037084249175721389563930),(1405,1711431637659377756),(1406,15503655095),(1409,1121523315976626377),(1413,120960977617053),(1414,8043428996612623122513),(1417,1085496717980950733),(1418,544759813907237043329574289551),(1420,8154429267762761384050),(1425,118209849516213),(1427,8080642292014457733263),(1428,136355885252797),(1429,12986944727088460570656),(1431,3758489632),(1433,1080992568462647392),(1436,123159127375905),(1437,1053962723758031002),(1439,113808983597131),(1442,1013430323218956363),(1443,1013428124061474966),(1444,136355885293748),(1447,53332488618016),(1450,175925820260384),(1457,30225285546889652440727562),(1460,102816619479190),(1461,118210050842790),(1462,75263602025646816876478609),(1463,128657893703713),(1464,1080993118353580239),(1465,12349530278),(1466,70730646877534465519370282),(1467,70729761325728686972256298),(1471,15089945614031377539106),(1472,10551929453568162258958),(1474,114363101986891),(1475,114852122264444128058548253),(1479,1711543786435682336),(1481,1012669108237898796818969673760),(1483,102816485294234),(1485,7464206541237453734074509424951330),(1488,124807925784691),(1489,131951059410974),(1494,129205234262170),(1495,128655344214185),(1499,10551947455322220896270),(1506,129208119345182),(1508,12987016787981905813536),(1510,16617195862012035674647215643683971087),(1511,98967590600734),(1512,287),(1516,10551893411576601034759),(1522,1080977166776803345),(1523,15101018170),(1528,8634112154473641828406),(1531,120410080772283),(1532,131957099700254),(1535,508965588275159088),(1540,990912328639144093),(1541,3959881760),(1543,119853277749278),(1545,1008921775722152029),(1546,109412682432649),(1547,8855364996965891448886),(1548,15033630753),(1549,102266795655222),(1552,66194370657973198062354454),(1555,8523368653384993406999),(1557,34156102444244794721402912),(1558,70730646931632093518160014),(1561,6715263423302984974367),(1562,101167352160422),(1563,1080993118353195178),(1566,111230030895656834140217374),(1570,17044175241230),(1576,30225396254380090508771338),(1578,990912328102273181),(1581,52174511276858908223245567086349860904),(1586,409860003831472142),(1587,1080993118353236138),(1591,11437499272096421175318),(1594,1053941280395296874),(1595,927840490828922958),(1597,8265123242997524987979),(1599,963872585039691799),(1601,1008905284121591904),(1608,1008926168667389982),(1609,12550840477),(1610,86447051521488350125883479),(1615,777516413888008654013172457516),(1618,62126433763345),(1623,111829881547431942942285874),(1625,123313975794438577060413468),(1627,103916131229862),(1629,13355951674954057736271),(1633,842272098311438490),(1636,1441182120080048145),(1639,117269494108169190139822114),(1642,136349911621725),(1645,65889777844154731103076358),(1646,119857237147681),(1648,981863890114289680),(1649,11806997156854105505824),(1650,8855419025868774957083),(1651,343),(1653,8634112156672665083962),(1660,47834259308566),(1661,1080992567254687822),(1662,75263491412736369298186390),(1663,15033663521),(1664,111829881506892948957519927),(1665,1053962166686457949),(1666,10552181678238582693913),(1671,1080962878159519856),(1675,981883686357368922),(1678,1080949679992873053),(1680,114856808354500720858873916),(1682,12483526717),(1684,981897974974750798),(1687,1657386792460754961),(1688,517964540790104090),(1692,12765664862997775466522),(1695,118210050850999),(1696,1117021358166696035),(1697,12617998487),(1698,1080977166776803358),(1699,120411020517559),(1700,116010759012502),(1703,123159932780577),(1706,103367400792108542871592982),(1707,16644964449),(1709,203417369329699),(1714,104580717400684026562592794),(1715,109412029908202684592807978),(1716,15772115115),(1723,16174686353),(1724,1116978475602010139),(1725,12765664863547799822362),(1726,126456052400270),(1728,96722330548270654896406560),(1732,11843201539279130247199),(1739,1058466323049865370),(1741,1585320401255989280),(1743,123159932805150),(1745,12987016787981905428497),(1746,12987016787981637378080),(1748,486447589735653418),(1749,53332421509152),(1756,53331682918429),(1757,463919145969901590),(1758,62126366654481),(1759,3579078225698459222047),(1762,127005875388566),(1767,1035927976699158551),(1770,6368939089060312379133258705018920),(1771,13892722831),(1773,104576326557677776622018591),(1774,896341132625904374340834295882),(1776,508960090381312032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456432 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e613c8b6d179d 0x106e28e85170b75 0xf2c09a840901c5 0x1d2c383832b1bae) (w 0x2cbc0fb878b0576 0x207c3e48a630ee6 0x1332240c60f0cf6 0x8441083cb0782)) (q (w 0x13d446f8039017e 0x208c3e4824702b2 0x151427d44898712 0xbdc1f2852f0b7a) (w 0x944044844b088e 0x189450886030cda 0x297420484b2891b 0xef41dc832b026a))) (q (q (w 0x20841e582891036 0x13d446f8039017e 0x11bc244848d048a 0x120413082670eda) (w 0x1eac00e836d0856 0x1bfc499881d103e 0x4d6413882308da 0x1c54166c41b0599)) (q (w 0xdb6101855d0c4a 0xcfc2bd4135826a 0x253452d80a50322 0xefc06687b51b3e) (w 0x80c2308d4f07da 0x29425080f6819b 0x15d43b2857f0396 0x253451c8191017e)))) (q (q (q (w 0x14443f382030566 0x3de2368607026a 0x6ca09ac60708d9 0x34943c580bf128a) (w 0x207c3e4870706ae 0x47428341b386b6 0x1bfc31080f70366 0xb9c19f8560823b)) (q (w 0xee45c783a30472 0x297425383a9077a 0xa2440d8dd71b56 0x207c3e480f7023a) (w 0x1c9c37f89330d9a 0x209c307867b040e 0x1a3c24b8506823b 0x47440b808b0142))) (q (q (w 0x1eac37f86211266 0x22e07b881d104e 0x30e34880c309e9 0x1eec3da89dd03c5) (w 0x375412182450186 0x2bcc1b3817504c6 0x2dc428182b3128e 0x183c393867b0aba)) (q (w 0x189450886030c46 0x476006852e8187 0x329444184cd0b3a 0x1a4401080ad11ae) (w 0x251c3128a1109ea 0x98c39382b306ce 0x6ce307867b15e6 0x1efc0e5c5d90f69))))) (q (q (q (q (w 0x90c12281b303c7 0x5d41318dd50286 0xacc4a38af306ce 0x3dc2ae83890186) (w 0x183c393867b0116 0x2132061c6030c46 0x184c266859d023a 0x189450888111106)) (q (w 0x98c3938367128e 0x2bcc34880c909ea 0x476159860f0cf6 0x69c03e81450de9) (w 0x32408e889b10a2 0x1894508863d0d22 0x375412282430286 0x5d4301862304c6))) (q (q (w 0xd9c33d8af3128e 0x1f6159860f0e4e 0x378424b80610a0d 0x1efc3da87af16fe) (w 0x37540a1824500fa 0x2bcc1b3817504c6 0x19ec2ae82b3128e 0x188c30787270dae)) (q (w 0x18637f86c10c06 0xc403ec3050f69 0x3dc0618061023b 0xe40ca40618116) (w 0xd6c4108d970936 0x18609a80608117 0x448f8dd7046d 0x340e385308187)))) (q (q (q (w 0x26ec01184cd02b2 0x25c1f883d7188a 0x180c31187d10f6a 0x50e15986251422) (w 0x17341ae8a0d04f1 0xacc0a1811f09aa 0x13c6eb83510a42 0x1f9c48f8c191a9e)) (q (w 0x434236830d0e32 0x184061838908c2 0xae2027c24101ee 0x13b422980a50b12) (w 0x6dc6a286a9071e 0x30e2308301023e 0x128417088e305c5 0x17542fe85ff0b12))) (q (q (w 0x50e1b3847f0b9a 0x1cd4128815900b5 0x102c0a185c903f6 0x25c3498cf907ca) (w 0xd9c06188810f6a 0x1b5c2ae847f0566 0x180c336860f0e4e 0x37c37f86c10d56)) (q (w 0x15f438c8301061a 0x11843128a111672 0x15e4400827a80b7 0xcfc1a0857f08a6) (w 0x23940528a9d0d52 0x6dc6078d4509aa 0x183c36b8461023e 0x1bfc35586030c46)))))) (q (q (q (q (q (w 0x151c22e40c38566 0x10c0c6852b0d8e 0x31145ec81bf07ce 0xfc41eb869319f2) (w 0x30c44087b5012e 0xc042be805b1a9e 0x1f9c60c8b390146 0x18423080f70e32)) (q (w 0x284430186230c7a 0x181c027846d0c4a 0x2fc045404388da 0x234114404f8d1e) (w 0x1814021405b84ce 0x14317404388da 0x1cd4346809901a2 0x1630186230bc2))) (q (q (w 0x186021832d0f85 0xab40b7813f001d 0xc0c59789ed055e 0x1c5420d86030cda) (w 0x1502007c2030c4a 0xf744bf408b889e 0x23631287150b76 0x19ec36b8bc91b01)) (q (w 0xb1c11f860f04c2 0x104425839d0852 0x176c037809d00ca 0x2c0c27382f10402) (w 0x205a04ecb710002 0x28e3d5881d03b6 0x157405182030599 0x11fc061c6250e2a)))) (q (q (q (w 0x184283860516e2 0x1f9c101894c81a3 0x55404e819101a2 0x1843028c370756) (w 0x1bca04ec2410086 0x27604e8b1306b2 0x11dc2df80bf0501 0x34631287150406)) (q (w 0x3de40e801d0f55 0xf942f885330885 0x16ec2df82610b9a 0x19b4281820318de) (w 0x3dc31287150c06 0x2244368001013a 0x10c03084e70402 0x1eac3f3804e8287))) (q (q (w 0x644068804f903a 0x180c31e835b0af2 0x28e3f380a2828b 0x140c0c8857101a1) (w 0xe4238825081a3 0x6dc4578a810866 0x404009839682df 0x25c51c868d01fe)) (q (w 0x5bc3da82b3016a 0x2ce40688579067e 0x28c10185bf0186 0x19b423f80430a4e) (w 0x1bfc35586030c46 0x140c0a286250e2a 0x50c009c507013a 0x1f9c07b40a38b2e))))) (q (q (q (q (w 0x18430280a28187 0x280c22a80128147 0x3fe02180a306b2 0x4c00080d101ed) (w 0xd6404e857901fe 0x181405183790146 0x7fc40d401380c2 0x118c6a7409d903a)) (q (w 0x10c1b680a3819a 0xf8a066c6250e2a 0x14cc1d083a71bae 0x2342e685f10aaa) (w 0x1db428185210ece 0xfb419f84d70ae6 0x33440e881b013a 0x165c00986ff0d82))) (q (q (w 0x184021886d0a0e 0xdb4050881c811b 0x2860468013013b 0x189438a80a308c1) (w 0x30c00980a38086 0xbca046c08d0142 0xb3c26d8109007a 0xb6415e81470f56)) (q (w 0x98c13286830c7a 0xf0409781e70dc2 0x206c3a584a70512 0x1f2440f8827103a) (w 0x28603080430482 0x282066c41f0f69 0x4c046832b06da 0x236046832b123e)))) (q (q (q (w 0x274051c0a30185 0x1843028013011a 0x2945e8804e8027 0x21b450185070942) (w 0xd6c2bc85930afe 0x4c0ce80610086 0x21b418f87aa809f 0x90440d80a10656)) (q (w 0xe2403080430a4e 0x184302836d009e 0x70c1908746811b 0xdb407b409d8d42) (w 0x994316408d811a 0x1cd4002802704c6 0x1e943db82b3129a 0x4a423f84610aba))) (q (q (w 0x333a050c203023e 0x194405a867702e2 0x11842ae81990f6a 0x19b443c87d10406) (w 0x25343018735004e 0x30c10180a10566 0x13c04680130352 0x137c6eb81d6804f)) (q (w 0x234009819d123e 0x9c051808c8027 0x4e03086070026 0xbc2013c3ff1535) (w 0xe04013876b0622 0x184013c50d0f8a 0x2072027c0430026 0x46c423408d802a))))))) (q (q (q (q (q (q (w 0x13d43e888791102 0x13c046854f002a 0x10c009855d01f2 0x236203889c809f) (w 0x13e0308607009d 0x284c14781910ccd 0x43428686330176 0x10c0098001004e)) (q (w 0x18402786030cda 0x2841f886a48143 0x30642a7811f0566 0x14342ae80f9123e) (w 0x10c0308013004e 0x184303804f0fce 0x1a3a009c0610c0a 0x20743d580970152))) (q (q (w 0x4c301863d104e 0x375c6be40438a0e 0x34bc0c8874b009f 0x2094413881d08ca) (w 0x183c38482411046 0x11bc11240618026 0x1dec0f887768143 0x16040de8947014a)) (q (w 0x1c2433d82e9040e 0x1c54101841b0c1e 0x2e405083730c4a 0x186236801300c2) (w 0x64c4fa40438086 0x242423d8101067e 0x2d401c80c90016 0x18f404b8b810d1e)))) (q (q (q (w 0x1bdc37c86030cda 0x1c54101841b0a0e 0x2a141c240a18c4a 0x2fe46f085d108b2) (w 0x1eec3da8995132e 0x11ec28284588147 0x2e0434780c90202 0x180c336863d012e)) (q (w 0x80c20d86f70df2 0x28c054c6250e2a 0x1c2433d8373040e 0x106c37b86f90c1e) (w 0xba431287150406 0x25344ce80a88147 0x28c3ec87bf128e 0x19b4307867b05d2))) (q (q (w 0x1eea051c2030c06 0x264128815900fe 0x141c02182030146 0x4c301866d00c2) (w 0xd0c2068cb28087 0x377405283070b7e 0x2ccc44088471332 0x9040a6822b0fa2)) (q (w 0x106c23f86f70df2 0x4c31287150406 0x61c2a381f480c3 0x30f46f08a8f040e) (w 0x1ed43df87a50f5e 0x19ec21580610f76 0x11b430787090dae 0x189438a82030836))))) (q (q (q (q (w 0x211a030c0130186 0x25c3e888810c26 0x1c54101841b003a 0x3514129407f8c4a) (w 0x1fc3da87bf0f5e 0x106c17480610a0e 0x1c5402180c30406 0x10e23680130c4a)) (q (w 0xf2c3648dd7167d 0x2094413881d0512 0x1be430786d719d6 0x18602180130dee) (w 0xdcc120802f02b9 0x235c145402f8026 0x21a2017c02f00ff 0xbc050409987ae))) (q (q (w 0xedc1b982070132 0x183c33d824105d2 0x10c00986030c46 0x1840f180610406) (w 0xbe021811d0086 0x4fc09e80c90315 0x180c3368097016a 0x12021c20308c2)) (q (w 0x1e9415982d505a6 0x11642e880430f7e 0x16ec68086f70df2 0x189438a85050836) (w 0x33fc06f84610406 0xbc5b787190fce 0x4c284402f8026 0x1860f086d08087)))) (q (q (q (w 0x226a04cc2bb18a1 0xacc22240a1829e 0x2966de875a8147 0xbc021c6070085) (w 0x2e04110868e805f 0x1db2054c0b5012e 0x3dc2e282dd1a0a 0x18f401785130f56)) (q (w 0x2d640e80130c06 0x1d0200fc01f0f85 0x27543bf8dd7099e 0x2b8c2e282dd089e) (w 0x139454c40b99606 0x94467c85b51492 0x114c266800b001a 0x2e04347826d0042))) (q (q (w 0x1f1405a8507012e 0x20740618d2f0712 0x19b431e87090a26 0x209440f87c90c06) (w 0x183c33d8827040e 0xbc3d580490026 0x2e3d580490c0e 0xfda05ac3290729)) (q (w 0xacc30981e10d1a 0x1f44440884705aa 0x180c311802f002a 0x189438a82030836) (w 0x30f40308da48177 0x1e943df87af128e 0xbc29380bb0f6a 0x4c30787090dae)))))) (q (q (q (q (q (w 0x122a030c26504c6 0x28c4a3894d1bae 0x18405c85070152 0x1b5c33d85130482) (w 0x180c336863d0c1e 0x99c00982e90406 0x2c00f8527001e 0xbc00f8607005e)) (q (w 0x3e5f387e68017 0x19dc002847f0b5d 0x2a642e882d505a6 0x106c301866d08c2) (w 0x33fc06f86250e2a 0x80c4a681410566 0x3c0098b6f09fa 0x7c017400b8016))) (q (q (w 0x174a005c00b0c0e 0x7e52485410826 0xef447483291205 0x29dc38e801f09ca) (w 0x1f2440e84170576 0x19ec1038be7103e 0x4c41288270c1e 0x2b8a007c00f0016)) (q (w 0xfec365401f88de 0x5942ea84c308e6 0x56417f852e805f 0x13cc216859d1132) (w 0x220c2a684b10c5a 0x188c1b98de103c2 0x251c3128a110c06 0x98c39382b306ce)))) (q (q (q (w 0x183c33d8af304ca 0x2b415b824c80c3 0x32403087d91142 0xacc57983670d22) (w 0x19ec287800f0016 0x28e009860f0e4e 0x1b9c44c82431589 0x2dfc2a6868d0b3a)) (q (w 0x188c1b980611106 0x251c3128a110c06 0x98c39382b306ce 0x1efc307867b15e6) (w 0x4c007800b0146 0xbc04e8cfa80c3 0x1e743be875d11d2 0x129c25a859f1a06))) (q (q (w 0x2dfc2a684b90962 0xdcc6f08ca51106 0xd9c37f86ab128e 0xbe159860f0e4e) (w 0x2c34882b70159 0x183c39383670606 0x22843ec800f0566 0x7c28387bf0026)) (q (w 0xc0c131802f0efe 0x2c23680610566 0x7e009800f037a 0xbc00f80150f7d) (w 0x2c0de830304c6 0xacc030846d0026 0x3c00585a7001e 0x7f400240158026))))) (q (q (q (q (w 0x129c39182d31106 0xdcc2c0859509de 0xacc1b38129023e 0x6dc230860f0e4e) (w 0x19dc3da400596de 0x2ccc322826303fa 0x143e888791102 0x11845b786030cda)) (q (w 0x3c0058013002a 0x1e943db854c800b 0x12005c7bf0f7a 0xec1a940058086) (w 0x11b2007c6030c7a 0x1600280138c0a 0x563df81cb0f55 0x201440184a71bc1))) (q (q (w 0x7e00287fb101e 0x2062017c51116e2 0x85c138820d1576 0xa2452e8dd7069e) (w 0x10e30786d71036 0x5540ce8c6703ad 0x129443940618232 0x28e01c8dd718ca)) (q (w 0x25e2030c51100c1 0x12c410f821701c6 0x12944a38de1069e 0xcfc6ed88730f9e) (w 0x184283885b1212 0x1c4c36b80430146 0x1bdc307801512ee 0x11b42888b7104ea)))) (q (q (q (w 0xfc428c4061805e 0x2dc4030881d0f6a 0x21a017c511005e 0x306c159824f0a5a) (w 0x201c3e387a9003e 0x1c9c5f8880d101e 0x143fd880b0c1e 0x1be431287151422)) (q (w 0x7c2030c02f0dee 0x16044a38de10a5a 0xe8c0ee812c810f 0xcfc3a58dd703ae) (w 0x11943648d2f0322 0x208c40e8ceb0b02 0x183c3848825104e 0xfe2054c6f70df2))) (q (q (w 0xd5430883a304d2 0x11b46a3844f09ce 0x340c6f040b980c2 0x2b42ad40bb9142) (w 0x17c05d40ad90e6 0x1fe056807f0187 0x220443e805f10fd 0xbc05480b900fe)) (q (w 0x351c0588b1480bf 0x22405f80a30806 0x375c27a810707f2 0x180c31e805f0072) (w 0x17e01780610152 0x98405f8ab70931 0x378457982b10942 0x104307867b0566)))))))) (q (q (q (q (q (q (q (w 0x21cc061886e80ff 0xcfc6ee8ddb00fe 0x1be437f86cd1212 0xbc03080a90dee) (w 0x251a030c05f0a0e 0xd9c193407f8f22 0x1fc2c082b31bc2 0x1c241b981b1014a)) (q (w 0x41c064860f0e4e 0x21ca03fc6030c7a 0x31941fc807f0082 0x141c03080391bae) (w 0x17e01780a900be 0x1ef44ca80871815 0x1eec3d287b70f6a 0x2844054805f0f7e))) (q (q (w 0xbc30786250e12 0x7c0038236805f 0xbc31c8005005e 0x375c6194007800a) (w 0x1fec40787a9000e 0x10c40e4007800a 0x64462d401f88da 0x2bcc0f281e1144e)) (q (w 0x32541598367128e 0x19ec393863d0c46 0x374002860f0c06 0x141c484835b003e) (w 0x1c236802f007e 0x2974542828c807f 0x206c2c084a71b56 0x20944138823103a)))) (q (q (q (w 0x183c3938709103e 0x21c469787528087 0xbc01f87c080bf 0xacc1b34061800e) (w 0x138430787270a9a 0x21ca03fc6f70df2 0x141c05d807f1b7e 0xcfc00a80430b4e)) (q (w 0x143c52180611212 0x560178007007e 0x29342038acf04b5 0x7a01fc4910432) (w 0x1c01f80cd0146 0x546eb846d005e 0x7c0518042803f 0x546eb803f019a))) (q (q (w 0x1e236802f000e 0x280c25085e70f4d 0x1a0c5aa401586b6 0x1d242ef81e70dc2) (w 0x280c25080151bae 0x56402880f06b6 0x37841b483611531 0x183c33d82b3128e)) (q (w 0x201c3e38015101a 0x560088805101e 0x2b8c00a831f1005 0x143fd80110f52) (w 0x1c293846d0712 0x6ec1388afc802b 0x92413a84ff1556 0x31fc6a48a74803f))))) (q (q (q (q (w 0x1d2c0f384f70112 0x286a017c8270f56 0x92457189db05be 0x13dc0ec88b2807f) (w 0x5540ce81d503ba 0x1cc06680390492 0x9c4017803f0a0e 0x375c57e826104ee)) (q (w 0x92413a801f0072 0x7e2368007002a 0xbe28982db0a79 0x1c00a8249003e) (w 0x9c31c401588da 0x142368007002a 0xd7c5d785e4803f 0xfe10c840701ba))) (q (q (w 0x7c12480270c31 0x10e2368015000e 0x98404482290c05 0x33410c835f1b8a) (w 0x9c01f80431bae 0x7c2368249002a 0x85c1a74007800e 0x3ac48f8c191bae)) (q (w 0x55200ac005000e 0x6440eb821709be 0x375c484833f1342 0x448f8c190e32) (w 0x9e6168992803f 0x375c1c1801f1486 0x545b7850f123e 0x1400380eb0002)))) (q (q (q (w 0xd3c13783d2802b 0xbd448f8c191bae 0x1c00a800501d6 0x1e009846d0c0e) (w 0x201200ac4050e2d 0x1c00287a9003a 0x186c32b8c9e803b 0x12d40f281e1013a)) (q (w 0x36ac49c89410822 0x1bdc4748b4f128e 0x1ed415983b30e72 0x1e943db87af0f7e) (w 0x157400380f70006 0x39c018401f803a 0x143d488050092 0x1b5c14b4031800e))) (q (q (w 0x183c54789ab1272 0x1ebc23f855d0e72 0x2f143dd87bf000e 0x1c00187b5060a) (w 0x2d200fc01f0062 0x1e9454787851726 0x1efc0f283b30f6e 0x2fe41598c2b0c3e)) (q (w 0x1ebc1d987bd01ee 0x7c00187bf0f6a 0xa00ec01d000e 0xe00e8031000e) (w 0x7c001800b0f55 0x2212001c135003a 0x674242400b9aae 0x85c0aa8cfd121e)))))) (q (q (q (q (q (w 0x33fc086809b00f6 0x11b413a851104ee 0xc60c800501d6 0xb240ab8b72803b) (w 0x306413b801d16de 0x118438c8b390602 0xc075846d000e 0x306413b8907000a)) (q (w 0x11b4002800301d6 0x247a003c46d0c0e 0x76001846d0c0e 0x1a00fc1b7045d) (w 0x3ac60c801d01c2 0x181c23680050006 0xa14001c01308da 0xc6b4809e800b))) (q (q (w 0xc1ad86e4800f 0xc1ad83d50a22 0xc28883e88027 0xc60488002803b) (w 0x76001801d01b6 0xcfc01fc9a11149 0x10e44f800317ee 0x227a024c09f0005)) (q (w 0x1ce454806188ca 0x1fe43e8b330abd 0x119442689750f35 0xaa403b89b4810f) (w 0xcfc29240918006 0x147c27387f28137 0x279448d840306aa 0x1ec05e409d8006)))) (q (q (q (w 0x92a00cc0190262 0x1d7445f8da30bf2 0x183c38486d70f22 0x30240388cfc80f7) (w 0x4c400c851f05e2 0x2764292876706aa 0x2e040358039089e 0x36404e8507012e)) (q (w 0x203409086030c7a 0x36e200cc0030f7a 0x26243ce88bf170e 0x1c9c450807b0032) (w 0x26c2b440198c1e 0x202c5c085810072 0x1bf4301863d08ca 0x1eea035c5070e72))) (q (q (w 0x104035809b88ca 0xc0c880d9013a 0x246c250893e813b 0xc3078727018e) (w 0x2fc6e788de813f 0x27c283806b08ca 0xc04e81330322 0x26e04d87be80d7)) (q (w 0x182c00e801900d6 0x1fc43f40198322 0x2dbc232871880d7 0x1ac00c807f803e) (w 0x660c8860b003a 0xa04ec20f0005 0x35a4001409f8582 0x29610d80028147))))) (q (q (q (q (w 0xa054c0db0005 0xa7c00140ad81b2 0x2d614d80028163 0xa05cc0d50005) (w 0xa9c00140bb8546 0x32615280028187 0xa066c2a90005 0x1410240d18542)) (q (w 0x366002819681ab 0xa06dc1210005 0xa6400140dd842a 0x39e161800281c3) (w 0xa07bc29d0005 0x29ac00140f99352 0x406191800281ff 0xa08dc9eb0005))) (q (q (w 0x1924001411d9156 0x4a645680028243 0xa096c0050669 0xcdc001412f96d2) (w 0x4ce48880028263 0xa09ac53f0005 0x270400140f181e2 0x4fe4b88002827b)) (q (w 0xa0a1c68b0005 0x145b14145844e 0x53e4868002829b 0xa0aec9b30005) (w 0xa0c001416593a6 0x5c61b5800282df 0xa0c5cc930005 0x28fc0014193916e)))) (q (q (q (w 0x65e0028cda832b 0xa069c00501a5 0x34fc00141998722 0x6a64db8002833b) (w 0xa0d8c7ed0005 0x330c0014185830a 0x6de62a80028367 0xa0ddcb6b0005)) (q (w 0x269c00141bd9476 0x71e5d68002837f 0xa072c0e50005 0x1de400141cb876a) (w 0x76e3fa800283b3 0xa0f1cad90005 0x2b5400141e59a86 0x7f648d800283e3))) (q (q (w 0xa01ac0350005 0x82c00141ff8c7e 0x80e3e980028403 0xa00bc0170005) (w 0x29440014205887a 0x83612e80028417 0xa107c3e90005 0x12c001421587de)) (q (w 0x86e1fa80028097 0xa110c7a10005 0x5e400141c98392 0x896200800282f3) (w 0xa113c40f0005 0x1440014229972e 0x7b60f6800280a3 0xa115c7eb0005))))))) (q (q (q (q (q (q (w 0xc64001422f885e 0x33e0678002846f 0xa0d1c1a30005 0x2794001423f87e6) (w 0x90e21880028483 0x8220d0c1a10005 0xdfc0014209800a 0x9361628002848b)) (q (w 0xa0cfc19f0005 0x174001424f88b6 0x17600281ae8007 0x115a002c0050131) (w 0x1e740fa81b705f6 0xecc2508db9030e 0x81c1438a8f1792 0x1ef442788991116))) (q (q (w 0x203443f88a10fae 0x183c36b867b08fe 0x6400e87391272 0xcfc25081b68133) (w 0x16045ba85691792 0x1bf430786d7010e 0x34c2a540878e72 0x37c0db84a1169e)) (q (w 0x180c31e81a708fe 0x34e2b5834b067e 0x2e3c554826503d1 0x1e7c68e8ce314c6) (w 0x2842af858701a6 0x1f6444788511136 0x1c9c33d8087101e 0x264035809b0c1e)))) (q (q (q (w 0x1fc00c8191003a 0x66305801d0322 0x1d2203fc17d02a9 0x71204cc80f194a) (w 0x6b445f409b8f96 0x8e011812d0356 0xcf4069c98d09e9 0xcc401c869b01d2)) (q (w 0x55403f8b0b1442 0x39c03b806f00d2 0x2b411480c3019a 0x2fc0448b2680d3) (w 0x35f401c810709ea 0x1fa06fc6030c7a 0xe4078c22901e2 0x5f63478b81017e))) (q (q (w 0x20343c484b913c1 0x37c283817d100a 0x18f4307872700d2 0x1a600e80190c06) (w 0x1ef4697804f0e89 0x1c2403487bf0f6a 0x13e00e80190c1e 0x1a63ce8975109d)) (q (w 0x8e0348023010d 0x8c3ca8a270b09 0x41c0048039015a 0x2fc46f86030c7a) (w 0x138c3cf40098122 0x8e3ec888f1102 0x8c00485eb0f69 0x13c04880bf015a))))) (q (q (q (q (w 0x882004c01d0032 0x33fc38c80ad0a0a 0x182c004801f16de 0x183c39c87270dfa) (w 0x263c4524009803a 0x8e28781928033 0x74a004c009003a 0x25c5c082510072)) (q (w 0x1ef2027c66d0c7a 0x1efc3d287b7082e 0x201c271878880d3 0x2a406640878f8e) (w 0xa520bec0dd01bf 0xdc2a083c10672 0x127c60989690a0e 0x1ac09c81cd03a2))) (q (q (w 0x85c08c8c35156e 0x290c0aa82710316 0x143c0c880db0152 0x2c13a801d03b6) (w 0x76004817d0012 0x3064005827701f1 0x10fa004c009003a 0x288428f83cd0ab2)) (q (w 0x2422005c40303fa 0x14444f88a502d2 0x7b404f81550016 0x2aaa005c0a30322) (w 0x22fc0ee801d80a2 0x2c0d9814b02d6 0x2e00480c90556 0x1f0c44f893b10a9)))) (q (q (q (w 0x1b0420185071026 0x2c4da83e50dfe 0x1edc271400b8146 0xde34780c70f4a) (w 0x143c04680a90015 0x644021400b8146 0x10e051800b01c2 0x292046cd41113d)) (q (w 0x18a005c00b0086 0x10e16580ef01d2 0x10c1ed84c30429 0x55408d81d50302) (w 0x8a4026807707b2 0x2a4021c1a1038e 0x2c00481ed01be 0x1a0c16c40638026))) (q (q (w 0xec41cd843e81bf 0x55403f849f1442 0x8a4066807707b2 0x2a4074c1ed0122) (w 0x2e031800b0012 0x33fc056804301c9 0x240f680a30026 0x18e6bb84248087)) (q (w 0x2ce44da83010ac5 0x2b400b809700c6 0x10c67f891f0e32 0x7b4005846101d6) (w 0x1814004400b8012 0xdc043400b8016 0x67201bc6030c7a 0x72021c1bb0406)))))) (q (q (q (q (q (w 0x308404040ef8c0a 0x3e40df89510112 0x10c07782030a0e 0x24302817d01b6) (w 0x375c1c140ef8016 0x3bc67f891f03b2 0x22fa077c00b0352 0x3bc0ee8d77123e)) (q (w 0x2400581a90556 0xaac2f68ab681df 0x49406789b50352 0x2c004860501de) (w 0x2e15580ba8013 0x9a004c0a90011 0x448f80cf9bae 0x3e6232880a81df))) (q (q (w 0x2122039c0731149 0x36ac401411b8882 0xdec4524139982e 0x29f20b4c01910aa) (w 0x2ea0b5c1910146 0x359c428417d814a 0x90a0c0c89b10e6 0x2e467f419380a2)) (q (w 0x13d404b8098833b 0x1b3469c88568133 0x6be28386ff11be 0x18f408bc1171701) (w 0x12ec54841b78c06 0x203c266818d0bf6 0x9442b80950f8e 0x6bc082868f020e)))) (q (q (q (w 0x1b5c301863d0a0e 0x189438a885b0c1e 0x2f245128392804b 0x180c31e83b3151e) (w 0x1bfc355860f0dae 0x46c04ac7390dfa 0x65a0d7c60f0e12 0x1d4c04983c11b72)) (q (w 0xe46eb810709ea 0x1b240c8802b1afa 0x21bc438850508ca 0x180c31e880310e6) (w 0x144410787390dfa 0x16540d6812c8057 0x296c6ad8a3d08ca 0xee4227844707ca))) (q (q (w 0x24c6d58a5d094e 0x1c541c484f50112 0x942049c0cb0c4a 0xcfc0ac8a5b12fa) (w 0x1f5c44583a3008e 0x36ac23283a9077a 0x264c17b8d7d0322 0x19b404980390206)) (q (w 0x1bb430786d70c06 0x32c288820f0e72 0x2a7c06440478056 0x129c300844f0556) (w 0x1c9c44c858114ba 0x1b6c3a440938c1e 0x36ac2cd833f0752 0x11c4068bf10d92))))) (q (q (q (q (w 0x1bf430786d70126 0xac288820f0e72 0x24e3778172808f 0x24a047c3c9011e) (w 0x2144c981f905ee 0xc9404784f50072 0x2844508dab14ba 0x1f64447889b101e)) (q (w 0x1bb41c480cb008e 0xac288820f0e72 0x6d2023c02b0ab6 0x88c06a83450cba) (w 0x1b242dc845308a2 0x20345f88449195e 0x10e41f681b7101e 0xac023850710b6))) (q (q (w 0x1c5439c86fd0712 0x11e288820f0c4a 0xea42b28dd71709 0x1ef45fc8293132a) (w 0x183c36b87bb1922 0x144410787390dfa 0x2fc2ad8024810b 0x24042802b008e)) (q (w 0xe46be402b8712 0x28c301863d020e 0x21605c8782808f 0x11c3d287b709c6) (w 0xac051811d017e 0x141c08b8802808f 0x8e2047c6030c7a 0x203c40683b90b02)))) (q (q (q (w 0x129c22981b7100e 0x25840478dab14ba 0x143c10585070dee 0xef44b08238811f) (w 0x2fe437b85410772 0x1efc3db8d9f1922 0x240158047011e 0x11e0d3805c8057)) (q (w 0x6ac0da865101b1 0x16045ff84b1150a 0x61c5e4802908ca 0x21ac439886f10e2) (w 0x1b5c301863d108a 0x1bfc355860f0e12 0x24e67d8b74811f 0x24c1d981811141))) (q (q (w 0x5342a489e881ab 0x3660d6822d0b9e 0x213c69089870a0a 0x6bc1dc884d19f6) (w 0x1c24288820f0236 0x1ce4376860f0e4e 0x45e06584a71b56 0x28442880471141)) (q (w 0x10ac2ad80cb022e 0x180c31e8511041e 0xdda023c7390dfa 0x32c243843b0716) (w 0x11e41f680971702 0x3540a080470a0e 0x36ac2538be5064a 0x1b3437e810b011e))))))))) (q (q (q (q (q (q (q (q (w 0x4e431e86d70d82 0x180c30786ff0e72 0x11e2888305041e 0x2f240fa83290f99) (w 0x21143e7886f030e 0x81c39c86ed0dae 0x1c2408d86030d06 0x2fc01840a18c1e)) (q (w 0x1b5c08580a10ab6 0x10ac10785030c1e 0xac02381390006 0x2f4412640a18012) (w 0x4e405080cb8a0e 0x682050c02b0012 0x41408480bf0072 0x2a142a481f481ab))) (q (q (w 0x2f240c385810d66 0x1f3c4378871151e 0x46c21586d7108a 0x8e2082c60f0e12) (w 0xecc085c3b919f6 0x366c6d584a7064a 0x1b5c001811b020a 0x41630787270e12)) (q (w 0x42a096c19b1089 0x46c0d78dab094e 0x42e30787270e12 0x2cac2538a6714b1) (w 0x223c42888a1034e 0x114c096810b0fb2 0x25c5c083710042 0x1b5c08285070d1e)))) (q (q (q (w 0x4e4301860f0c7a 0xac02383050142 0x375c121402b8012 0xac08f822e808f) (w 0x91c4ee844a8057 0x7c4283808913aa 0x18f4376824d01aa 0x140c30187390d06)) (q (w 0x21f43da8805041e 0x120c08340a18056 0x35f4002803913fe 0x1ac6ee8191069a) (w 0x35643f88791102 0x1ed406a8245082d 0x21fc43487d110f2 0x1bf430787270c7a))) (q (q (w 0x1a0c44082070e72 0x201400480a10c06 0x11c48f40a18056 0x7bc0ea40478142) (w 0x14c438b81571906 0x1ce467c86ed07ca 0xc0410785030a22 0x247c023835d108e)) (q (w 0x25c43e860b0146 0x20143da80a108c2 0x406740478056 0xc941d68bcc81ab) (w 0x1ad46dd86b90d3a 0x3544238c7b0602 0x25c023887f123e 0x1f4443480a108c2))))) (q (q (q (q (w 0x22043da887d10f2 0xae004802b100a 0x11e0158605000d 0x156a050c5110261) (w 0x32c43b81c9017e 0x221400487c31026 0xc2065c02b0c0a 0x2840658cff0172)) (q (w 0x15aa023c009008e 0x22940c88dab167e 0x21dc0288049011a 0x70a046c009008e) (w 0xcfc30d8a5b0816 0xea411c83a30b0e 0x2e3c1dd8cc9064a 0x1d8c4528a5d1b56))) (q (q (w 0x1f7402888770cc2 0x183c3418727112a 0xac0f680630c06 0x204c0468009008e) (w 0xac4e7802b0c0a 0xac0f68063123e 0xebc306408d808e 0x59c5958a590816)) (q (w 0x229452e8dab034e 0x22543ee866110aa 0x1b5c301863d10ee 0x243e188130c1e) (w 0x18144428047011a 0x13c44e740cb8056 0x1ad400b83010d26 0x1c646a7891f1672)))) (q (q (q (w 0x32c23080eb16de 0x240158047011a 0x28c02481308057 0xc2a023c0090a22) (w 0x59411a873b0daa 0x182c036807504b6 0x8640de814f0712 0x240518047006a)) (q (w 0xbdc35740478056 0x264c0138729011b 0x14444f88a50162 0x11c4428049015e) (w 0x2f22057c02b0012 0x89a065c84f1a06 0x29a40c887a30172 0x21dc42a88a51ace))) (q (q (w 0x1bfc36687c3113e 0x11c00487390dfa 0x143c0258885015e 0x83a023c02b008e) (w 0x23433440af8c0a 0x375c19f8191074e 0x141402f86c908ca 0x22fa02fc86f10e2)) (q (w 0x70c071854914ee 0x296c0ab83eb0a5e 0x9c419f82f716e6 0xef40aa83a3074a) (w 0x375c0cc83a90772 0x340c03d8b4f171e 0x9d43eb88991116 0x1bb439386030d06)))))) (q (q (q (q (q (w 0x1c2439c86fd00be 0x144405781db0c1e 0x66408c815480f7 0x362046c2751bae) (w 0x2bec1a68345077a 0x1b246d584650b2a 0x1bb43078727094e 0x35628287390dfa)) (q (w 0x35428d824b0ead 0x1c241c4842b011a 0x2fc06840d98c1e 0xb44068c1910556) (w 0x129c232859503f6 0x216c06a8caf07da 0x189438a838901b2 0x1c2439c86fd00be))) (q (q (w 0x144405781db0c1e 0x2e6c59740d580f6 0x2e3c15e85cf01c6 0x36ac2c0859515f6) (w 0x3543ea8887094e 0x1c9c37e805f00f6 0x183c39c86830e12 0x144405781db0c06)) (q (w 0x1ee6eb819880bf 0x2bc077860500bd 0x2401580470a22 0x5541388b7280bf) (w 0x35613a80db03a2 0x7dc45f852d0009 0x1639c86ed03ce 0x1444057808d019d)))) (q (q (q (w 0x76c002806a811b 0x21fc4cc800f10f2 0x2343aa860510fa 0x24077805f0f6a) (w 0xac0238511015e 0x355410e8386800b 0x21841d98b2b0602 0x1f5c44c8871109e)) (q (w 0x1bfc36086ab0dae 0x3e30787090236 0x24c2ad8a85022d 0x183c384842b19f6) (w 0x1ce437e85051976 0x183c36b80cb011e 0x21340d7828a80bf 0x17e182808f00be))) (q (q (w 0x7ec69080d11af5 0x210c5738d290126 0x289400681f880d7 0x59c5e48ae909d6) (w 0x1ac1d98a8f0fb6 0x1b3437e87150236 0x1b5c38487270d56 0x17c007808f0c7a)) (q (w 0x183c37f87390c4a 0x240ed83050c06 0x11c28880af000a 0x1c0402e400f8056) (w 0x3a02ec3470a0a 0x1a72007c0470c0a 0x8bc18083ed068e 0x2dbc38c8d4f1672))))) (q (q (q (q (w 0x59c02e405f88c2 0x1ce431086ab0dfa 0x21a443f88470dfe 0x17c00787b510fa) (w 0x2428880af000a 0xe45134005808e 0x1ecc08382d9001f 0x1b64341863d15ee)) (q (w 0xaac4d68bc90dc2 0x53c11f80c7017e 0x86401a80a301ca 0x12a02ec60503b6) (w 0x2402e805f8a1e 0x1760158047000a 0x18d416c800f176d 0x2fc1558af70cfa))) (q (q (w 0x3940a7823f018e 0x21a402f82190146 0x14004805d0f6a 0x2e40d140098056) (w 0x140048cff0096 0x16015804704ea 0x34c2004c03f113d 0x1824039400f8952)) (q (w 0x4c002802b8322 0xaac6eb858c807f 0x3a40908d7d0082 0x2cea009c013007e) (w 0x184452403f8146 0x64405186090082 0x1dc1184047800a 0x48406681cb0596)))) (q (q (q (w 0x1402380910452 0x1262009c0130a22 0x1f0a023c4bd07f6 0xc4011405d8132) (w 0x182410740138026 0x49c4cd40238a22 0x17e37f86210212 0x1863dd84650f79)) (q (w 0x1ae011819100e5 0x1ce437846510e1 0x12046c039024d 0x263443a406b80d6) (w 0x1824035408f8a0e 0x1cc43940af800a 0x1ebc6b387b280e7 0x89a065c7bb0f7a))) (q (q (w 0x5145bb40af815e 0xe46eb805c819f 0x82c283802701a3 0x143c057822b0556) (w 0x215206cc0130146 0x38e04b8209034e 0x38c01c81571555 0x33c40140e39702)) (q (w 0x82c053850701c6 0x36405183630322 0x143c30186ff0c42 0x1400980af0146) (w 0x1ecc5fc8da8819f 0x8aa071c7bd0f5e 0x38c06781dd078a 0x644057801301b2))))))) (q (q (q (q (q (q (w 0x47400286090146 0x3e44074013815e 0x1843df40af901a 0x33e054801280c3) (w 0x2244498b470a0d 0x2fc00288df0d1e 0x28c05786ff0c42 0x64400980610322)) (q (w 0x2be00286090146 0x1206cc34b0d11 0x2bc02440e98046 0x11e45148506815f) (w 0x22437f86cd0c42 0x11a405f80a111be 0x2ac446f85071126 0x4c05f800508f2))) (q (q (w 0x28437f86cd0c42 0x2863e180cf015e 0x143c10580bf08d5 0x33c3e186ff0c42) (w 0x1e00380130142 0x4c057c06d0c6d 0x1f0a003c0070142 0x140038ab106de)) (q (w 0x2ac2003c013017e 0x2ac2009c8df012e 0x4c28340a18d1e 0xc607480308027) (w 0xaa067c0b90619 0x3a602480050326 0x3ae0c9850f02f1 0xac04840e981d2)))) (q (q (q (w 0xae0c980e9000a 0x229404982f900e5 0x118400280cb0c12 0x3a439c86fd000e) (w 0x89a015c02b0326 0xc32015c02b0322 0x30456e40ad815a 0x1b3401580bf015a)) (q (w 0x1c23080050dfe 0x1e075819301d2 0xae3dd84c50f5d 0x24c6aa82f91131) (w 0x181c00340ad80e6 0x20a463b4007800a 0x345c4448c751a1e 0xe2401180348197))) (q (q (w 0xc2011c007000a 0x154443740e98152 0xd437b8af70f86 0x53c15585070432) (w 0x181c18680c7015e 0x3a409885110172 0x8c0518007000a 0x95a011c031017e)) (q (w 0x8c40af80710bda 0x6a4155800503b2 0x22018c00701ba 0x4f455b849f067e) (w 0x37406681910366 0xc40038389006a 0x1c409740098046 0x1ee40ec823102be))))) (q (q (q (q (w 0x644303800900c2 0x140d480dd019a 0x1c1c480350046 0x98418781548013) (w 0xaac04f80e70606 0x9a018c0070352 0x2c8c0398061011a 0x37406681b30322)) (q (w 0xaac063830304c2 0xd400480230352 0xc601880070712 0x375c12c82730255) (w 0x3840aa802702be 0x37406640018002 0x27c0738001004f 0x181c3e187b90352))) (q (q (w 0x8c00280090062 0x60028609000e 0x1b4c55b820304bd 0x26d406d800701ba) (w 0x1c01380010046 0xc60a983028013 0x10e00380db0085 0x51c093804502fd)) (q (w 0x32c0ec821f018e 0x22fc0af817503c2 0x76c0b380310606 0x289437f862101b6) (w 0x1cc04987390dfa 0x302018c2ab0322 0x1b0423080ad01fa 0x216c0c880310dfe)))) (q (q (q (w 0x143c02586250e2a 0xac00380050192 0x24021850f0096 0x37401180070002) (w 0x181c0038027000e 0x60028609000a 0x8c287806b14fd 0x2600286090002)) (q (w 0x8e3e180b90f71 0x9843e1891311bd 0x2c301868305ae 0x1c0048001017e) (w 0x31c05c80008013 0x37400487c30222 0xe43344001800e 0x1e37f8621020e))) (q (q (w 0x600286070001 0x584002c4dd1555 0x149419f80188013 0x2e39c86fd01a2) (w 0x447d85070322 0x32415580e50a26 0x204a013c041024a 0x7643d188770e7e)) (q (w 0x1f0c15580d10012 0x180c34186ff0c42 0x2628988fb0a0e 0x204c1f6809719f1) (w 0x322015c50710ee 0x264a004c0e50012 0x5c6eb802b05ee 0x23ec0138009123e)))))) (q (q (q (q (q (w 0x2607285130002 0x447d800b0a0d 0x39406482ab0a26 0x35e443b400b814e) (w 0x25c46f813700b2 0x23c40987c30b1a 0xaac068899305ee 0x144c00088fb0a0e)) (q (w 0x39406486ff0d82 0x644004800b014e 0x584028841c8013 0x40c5800b82aa) (w 0x394186851301b6 0x101c46940098012 0x1a0c0024027832a 0x9aa002c60301a2))) (q (q (w 0x9aa015c047080e 0xc6571840508be 0x34400285391325 0x5e415580e5000b) (w 0xc606480310a0e 0x10e55581ef04a9 0x5840218dd704a9 0xac018830d0346)) (q (w 0x2406481790c16 0xd2445f40098002 0xa40d386888057 0x98c0f088950fba) (w 0x221442a88a902ea 0x1f0c4098303117e 0x1bfc35586210556 0x362014c0c90012)))) (q (q (q (w 0x22543ee8019034e 0x2154452826303c2 0x204c1038303117e 0x18840c882ab0f86) (w 0x1bf430186830dfe 0x29c07280090e72 0x2aa014c0c90052 0x3943e18019168a)) (q (w 0x1ce437e819102d2 0xa430580a701ca 0x2a004c0cd0012 0x144c06d8001013a) (w 0x2405280090146 0x2e0f7832e8013 0x26004805101e1 0x7f200cc05d0a0d))) (q (q (w 0x2b8c19d82410ca6 0x18f414882b48053 0x25c20c8b8104ca 0x10e6c482d68063) (w 0x77c30081b90e59 0x99401681470b0e 0xf401d817f0086 0x229466a87630062)) (q (w 0x1f0c44a87dd110a 0x31c00e815703a2 0x62c10f80630322 0x28c289837d02aa) (w 0x16aa00ec2ab01b6 0x204a016c001039a 0x182400ec507003a 0x28c2898029005a))))) (q (q (q (q (w 0x264a014c0010012 0x28c18a89db03a2 0xfb406285ca805b 0x264c17b88770f46) (w 0x204c00e87c3039e 0x36c1be81550316 0x28c289802d0a0e 0x406480290c12)) (q (w 0x14dc4c9401d8012 0x72014c0a31556 0x41be8155013a 0x28c28980db0012) (w 0x13d41c68cf8803b 0x221442a80971b72 0x27c40980c70f86 0x28c289837d02aa))) (q (q (w 0x100c304850701b6 0x2400089b507ca 0x138a00ec0a3003a 0x1f744428877018a) (w 0x1824018c0c7112a 0x1f0c00e809f0077 0x144c1be81550192 0x36c00080090146)) (q (w 0x1e240628a86803b 0x1ea440687ff1006 0xdf404e8154807b 0x36c00080090a26) (w 0x19ca00ec0a3003a 0x62c0aa404385f2 0x743048cff06fa 0x405180db0a26)))) (q (q (q (w 0x124048401d8012 0x39c01d87c2808b 0xf44061822902aa 0x740008009008a) (w 0x244021403b8392 0x247c00b81f3078e 0x11843048b6f19fe 0x740e4803b021a)) (q (w 0x4542e440178012 0x291a00ec40515c6 0x4ec50680b30612 0x8f411d8c15018e) (w 0x5544c982330346 0x204c43b88850306 0x18c304852700a2 0x141c0bc80db0146))) (q (q (w 0x2943e18027003a 0x2400080170456 0x5c0518113003b 0x8f420285c8804f) (w 0x16b402b86be8077 0xbbc4d2872b04fe 0x13420285c91652 0x5540c185530106)) (q (w 0x36c00480010076 0xee05180170192 0x16b2018c0310f85 0xc5c1758a5f0e56) (w 0x5842a98083063a 0xec018809f02aa 0x430480c9004e 0x7406d80a30012)))))))) (q (q (q (q (q (w 0x19cc1a3856a803b 0x26bc1e381130a06 0x2dbc48f809f03e6 0x32400e810d061a) (w 0x18240c880a3014a 0x5c08e8009002e 0x144c47d831a8013 0x2405180bf0f86)) (q (w 0x12bc69840178002 0x22013c7b3003b 0xbf446f40318152 0x4428a80e302d6) (w 0x1d40638447089e 0x64405f806d0172 0xc405180170012 0x141c23c8adc8023))) (q (q (w 0x188436680310022 0x2405f80170dfe 0x7466e40118146 0x2fc05480b9018e) (w 0x46004801108c2 0x10543c4800f1009 0x3e28388df012e 0x18d44bb8d7b10ed)) (q (w 0x141c4d688130d1e 0xb405c86090f86 0x144c00480bf0002 0x5e01880110146) (w 0x26b4223808b05c9 0x182403680b900ea 0x440518009017e 0x141a00ec0170062)))) (q (q (q (w 0xc400b801d0422 0x18240ce40178146 0x460048011002e 0x141c05182bf0009) (w 0x2a40ad8a7f018e 0x4400480f70362 0xafc42c40058002 0x1f0c347863510ee)) (q (w 0x31c4d685071026 0x18240d880a902b6 0x2c407b80bf000a 0x1600080110012) (w 0x38c301805b0079 0x14e430584690fee 0x1b403a8447089a 0x64405481b114fe))) (q (q (w 0x4051800901ee 0x182a00bc011000a 0xc4071801d8026 0x240c880bf002e) (w 0x6c200bc0050146 0xb6008800901ee 0x52c2f9805107bd 0x2d2429c873b08fa)) (q (w 0x287c223844d0846 0x29fc03a80670266 0x2407b802d00da 0x400880170c12) (w 0x26b401b82e48077 0xc401d8507005a 0x2fc00280170c12 0xc32002c0a30012))))) (q (w 0x3dc00880050362 0x4602480058012 0x2e8400bc06d1411 0x1f0c05f8007005b) (w 0x2400280110262 0x2fc3e1801d0062 0x78012 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,230),(1,131955824672880),(2,16644489387),(3,9150666053675337539616),(4,16644489370),(5,127005002899601),(7,314458129840924304830170275023433268191258),(8,16644694198),(9,8301998703547261378586),(10,136903627546738),(11,14430027931),(12,614090802930751691949181501454),(15,136905304703009),(17,16644268065),(18,39881261968734419433389884593618018330),(19,8043298377925281423386),(20,70428452370212733272285326),(21,91263491899407),(22,1022435324121538675),(23,9187532518026036691059),(24,16644792502),(26,12281856078),(27,6715317457704299266074),(30,8634058124476749676598),(31,986406529719951514),(32,16107921520),(39,1072109273029487190215082901535),(40,2031759),(41,65289926773522866186215450),(47,65893172468404857925246990),(52,8855491060369579048990),(61,13892952209),(62,8855446081557707882526),(63,98967590617230),(64,15033622624),(66,10402119708),(67,6715317457702084673562),(74,4746363651930093943732811971420187),(76,594266230294829136962457427982),(77,510065451217943095602149670918),(78,1482931),(79,12685058205),(80,86446497956982118374694938),(81,1925291),(82,1466482),(84,1794203),(88,12013887643),(90,12685041819),(92,1286299),(93,12617924778),(97,12617859226),(99,1277980),(100,12617924762),(102,11946770586),(103,1269793),(105,7896026202244900970510),(106,136901479981199),(107,8265123215508593377328),(109,1417387),(110,1499315),(111,238048294338592),(113,8855491117553981669406),(114,15772041370),(115,12684992669),(118,136904701427881),(120,11409768590),(122,954876934013198478),(123,12684976283),(125,16174686381),(127,16443154602),(128,15839617226),(131,1288047087694594062),(135,554663030772336848386302378015),(137,1053962723153625202),(142,11409768562),(144,1540266),(145,27808651527870649867649038),(148,136904365744242),(152,129207784653006),(153,16376103026),(154,15771943054),(156,72543592885135473153327136),(158,12416622746),(159,1117016964818460786),(161,824252201572737178),(168,106393737249296278226206736),(170,12081004712),(173,127008023109787),(174,101167352037490),(176,15503532199),(177,1085494518957400233),(181,8855446081557709021280),(182,827016490425324027076103684110),(183,1540269),(184,124806986301610),(187,995414828620832910),(189,34156102444244242884984849),(190,12617859186),(194,103365368561778),(196,127008761004201),(197,1482909),(198,224852409663494),(206,15033655329),(207,15772000413),(208,15771844750),(209,1022409484927189106),(210,8855446074959027961910),(216,12617752690),(222,100616723710066),(227,15772123290),(232,11476983951),(234,11812552870),(235,11812552846),(236,12684951709),(241,103366375194738),(242,1540247),(245,11879686289),(247,11879653521),(255,15772024974),(256,1085468127524110502),(258,1040440377856041074),(262,1049439330035351702),(263,16108052706),(265,12148170866),(268,12282388594),(269,15503646870),(274,1040456320774717610),(276,12148097178),(277,12617728114),(283,131957167808626),(292,15503646887),(294,10552596003906742648863),(295,1058465773025304691),(314,16711606441),(318,134152365236338),(329,106394327545106638072709150),(370,70730425570698803507068954),(376,14228750536),(390,1277985),(407,127005405561001),(431,127005942538418),(435,25502195772),(442,113813212414094),(469,136904701657257),(481,69823362217045024662757491),(482,12683968544),(487,8523382168583801094294),(488,132506654687401),(496,127005875200114),(511,14295916658),(514,14430134386),(515,14698569842),(531,1012721393541430119660534341646),(538,39881383673105234429523128596029956128),(539,1540279456911474710),(563,12766110732555360362522),(570,1080990919330308294),(579,1558296054712647754),(605,15052993577442018517068),(611,1117024664487215287),(628,131953543487632),(634,17594266599438),(643,1753174),(649,15705333875),(650,72543592885088743304986653),(658,986402131404865678),(685,7932536850888888934426),(706,3221479453),(711,100616455241842),(715,131957301805228),(725,1085494518957351078),(739,134155586650226),(740,134154512908402),(746,136905641074802),(747,136905640812658),(750,134704403030131),(758,12415631392),(761,554652754386361290527830343824),(769,432),(775,413),(779,12684992654),(783,4169450593402606714912),(784,3514655),(786,420),(817,103371201177185291808202822),(820,11409866894),(839,10551929453568162258970),(853,3514703),(864,3514711),(870,3514715),(891,416),(894,3481963),(895,428),(898,120960977641626),(902,103915862761628),(906,3449203),(907,136903292002418),(909,101716906524814),(916,118209782366374),(923,16711385121),(924,424),(935,1080987069696835665),(947,136901614207129),(994,1121523315976560841),(1067,8043744286519219970071),(1118,134705007009907),(1128,1080943079432912926),(1135,17594266632214),(1167,15033565217),(1168,1013423728900579470),(1172,10551974489564368805902),(1177,3514721),(1178,2892097),(1194,8855419053355559501905),(1195,10588822941716789379103),(1204,7895909108658951815200),(1211,3416411),(1222,117659959230487),(1225,1053962173465280654),(1229,8043600154838469697559),(1231,8265123215508995563547),(1238,123159933321309),(1242,1053962723422486682),(1252,55616786528941771532173456),(1278,7416487435123968778406),(1286,16375799922),(1296,120410617782426),(1304,114856808354507317928738876),(1307,75264635128894884081279129),(1338,1040449725517127830),(1342,72544183262030423676157994),(1343,15167873138),(1347,481935193209544730),(1365,11812520078),(1377,10551893412126692392977),(1379,8560329705974532849870),(1383,1121511768352768114),(1384,11141234737),(1392,4169319978016350322705),(1393,127008090284239),(1406,15503655095),(1414,8043428996612623122513),(1420,8154429267762761384050),(1428,136355885252797),(1433,1080992568462647392),(1447,53332488618016),(1463,128657893703713),(1465,12349530278),(1472,10551929453568162258958),(1488,124807925784691),(1489,131951059410974),(1545,1008921775722152029),(1548,15033630753),(1555,8523368653384993406999),(1566,111230030895656834140217374),(1627,103916131229862),(1648,981863890114289680),(1650,8855419025868774957083),(1651,343),(1660,47834259308566),(1661,1080992567254687822),(1663,15033663521),(1680,114856808354500720858873916),(1684,981897974974750798),(1687,1657386792460754961),(1688,517964540790104090),(1709,203417369329699),(1714,104580717400684026562592794),(1723,16174686353),(1725,12765664863547799822362),(1771,13892722831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456432 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x77405c8585018d 0x2fc083803903ae 0x1bfc31080050012 0x1ebc5438084803b) (w 0x4400e87bd0f66 0x2405f80070062 0x7546bb804c800f 0x4c400b8ba10cd2)) (q (w 0xee02881fe803b 0x10e43b89ad1af5 0x48436782ab01bd 0xec0ee86090086) (w 0x2fc05c801d0a0e 0x1c00480110062 0x1440eb4007800a 0x2a1c3d1401d800a))) (q (q (w 0x2e4452887710aa 0x2fc00380110062 0x8c00440078012 0x24843054007800e) (w 0x84c07f85c70a72 0x1ec6eb866900fe 0x56c15580188023 0x240eb81210072)) (q (w 0x400280070022 0x5f40e082ca8033 0x2e4008801909d2 0x400380050012) (w 0x1f0c00b80128023 0x75453f860b0a72 0x2fc0008007000a 0x3fc13e40138012)))) (q (q (q (w 0x7ac00bc1550426 0x24002801303de 0x185c0904019800e 0x13a4334816102aa) (w 0x4400c804d0026 0x2406780050002 0x7407d80168023 0x1c000801107a2)) (q (w 0x892002c009000a 0x131c28980a301ba 0x2832003c001000a 0x81418b82ed1652) (w 0x163c0f1813d02aa 0x36c01a838902ba 0xf8412482190e52 0x1c10c8009844a))) (q (q (w 0x1e0008005098e 0x5541068cb703c9 0x36c28981630a7a 0x1400382490146) (w 0x5c42d540118002 0x75410080fb06be 0x1400382490022 0x2409f40078002)) (q (w 0x14003821915fa 0x5b43b840058002 0x1aac09c89291336 0x1bfc0b584f50c42) (w 0x1e051819101c6 0x1e46098b4f0101 0xdd41d482f107fa 0x150c0e88029074a))))) (q (q (q (q (w 0x8ec0c586070a76 0xeac0aa809d0192 0x400287c501b6 0x1c12004c0a30a26) (w 0xd542f882f102ee 0x2aac29285370732 0x309c27a40118002 0x4ec46885e9017a)) (q (w 0x7446eb853d0036 0x62c30380110072 0x8f411d82ab027a 0xeac0aa809d0192) (w 0x400287c501b6 0x113c67386628023 0x2f402f40138a0e 0x375c00d813b11a2))) (q (q (w 0x4c2f880290072 0x2417b83150022 0x31c09e86070f8a 0x8f411d82ab0316) (w 0xeac0aa809d0192 0x400280a30a26 0x12ec402400981b6 0x109c5c08807034a)) (q (w 0x25c04388048023 0x12ec59940138206 0xe342d140178a36 0x840c680170136) (w 0x33e421b88df001a 0x1b0431080110026 0x3630787090dfe 0xd940068c3d0f69)))) (q (q (q (w 0x42a2855505e2 0x363078709000a 0x356c0068ac70be1 0xff428386250e2a) (w 0x26d4020803f07ca 0x62c063813d0c0e 0x274064823d0556 0x1428983ab02aa)) (q (w 0x28c00480db0002 0x113c0628052801b 0x5ac5a7851512aa 0x46051819101c6) (w 0x4e5a780c512a9 0x38c0b58011001e 0x31c004800d135a 0x2740c886070316))) (q (q (w 0x28c28983ab02aa 0x2606d8001000a 0x55404e83c50191 0x240ee80db0756) (w 0x40518513000a 0x181c0c58cfe8013 0x28c28983ab02aa 0x2400280db0002)) (q (w 0x9a006c0a90013 0x42007c507001e 0x31c4d6800f02b6 0x2c405f800d0172) (w 0x1400080090c0e 0x140048607033a 0x375c04c88d08013 0x17b42f8400d8072)))))) (q (q (q (q (q (w 0xf0c26985350842 0x83c005815503b2 0x141c00689b5009a 0x126451083cf117a) (w 0x181c03780770556 0x8a406680c301e2 0x360048001000a 0x3e0aa80e70185)) (q (w 0x1b0a008c31501da 0x17c4227866301be 0x4042cb82ef0bba 0xcbc17b839f03ba) (w 0x7640b880ed0aae 0x6840e3819f0556 0x34bc3a44017841e 0x1c24407880d100a))) (q (q (w 0x66301860f009e 0x1ef43d9817b0e89 0x6e3df8ba30f6a 0x62400ec1d90185) (w 0x4428380170a26 0x340048001000a 0x5e4ab824c8023 0x200c1f680c50245)) (q (w 0x24d41494017802e 0x5c5d187b505b2 0x29d40ea850702ae 0x375c155870d135a) (w 0x7ec03b806f0072 0x6840e38607018e 0x24000800501ca 0x11d2010c011001a)))) (q (q (q (w 0x144c0008ae3062a 0x7ec38680188047 0x1ec06680c30036 0x6240aa80230a0e) (w 0x181c00480010a26 0x3400280110042 0x552008c0090452 0x3a00cc19f049e)) (q (w 0x400c85130312 0x3e008800d0012 0x1134283801700f9 0x26b40ea81571742) (w 0x181c06380390e1a 0x71c0fd807700de 0x1410780e50342 0x3c008800d0012))) (q (q (w 0x267c04a8ce4802f 0xe40838a3106ce 0xaac69081550c2e 0x183c39386ff0c42) (w 0x30c00cc07d135a 0x42898189001e 0x3400880170012 0x343038004801b)) (q (w 0x1e0a006c0090452 0x21a2007c0a1004e 0x26b469887b3004a 0x1bfc310800f0a0e) (w 0x2e4054815b0a0e 0x3405f80010712 0x1e0c2578d64801f 0xb409a40118f66))))) (q (q (q (q (w 0x1bfc31081070072 0x119c42b4017817e 0x1bdc46f801712ee 0x26b410780bf00fa) (w 0x156c4aa40178c0e 0x181c4d682e5169e 0x443478507017e 0xf437f86210d9a)) (q (w 0x2a405c8017017e 0x36002800d001e 0x247c0cf800b02a9 0x1fa005c60719fe) (w 0x1cda007c07b1bae 0x2c2898189003a 0x40028009001a 0x4605c87368017))) (q (q (w 0x8a4002800d0016 0x1400680110012 0x375c0f78aaa8013 0xaac01580988017) (w 0x3628382ab00d2 0x3b40b083150016 0x40048237000a 0x2aac02a80f28023)) (q (w 0x5e0f78033031e 0x1a04570893302a1 0x2b4430f82d919f6 0x5c026801b0e9e) (w 0x111c178808900ca 0x172456785e30baa 0xc58c84050626 0x155c0b080ed0c0e)))) (q (q (q (w 0x1a001c001000a 0x63c55587670072 0x32003c60701b6 0x36c0aa800703de) (w 0xd8c00183170666 0xaac16580110226 0x2411b822b014a 0x3b417b855702c2)) (q (w 0x400280db02aa 0x34a45618ce08007 0x4e45a78621012e 0x1d3c00d8a7d0dfe) (w 0x24001811c800f 0x2dc4c688de8007 0x4ec56785e30036 0x1d403381330152))) (q (q (w 0xc5400581b100da 0x58407b80bf0c0e 0x3b400482370162 0x27f2005c001000a) (w 0x141c18b800703de 0x2a456785e3088e 0x181c03680750266 0x2c407b8191046e)) (q (w 0x40b0800501da 0x36c0aa80090016 0x2e416540078006 0x6c2005c0a50176) (w 0x17cc069400d81ce 0x19c0548acf0036 0x2d430b803900ea 0x340a482370c0e))))))) (q (q (q (q (w 0x140ad806d0012 0x3c005816f0002 0x2e00380030012 0x482007c2cb02f9) (w 0x3c0a480a90032 0x8dc00286070172 0x2c00380030002 0x140c1d540038012)) (q (w 0x340c881550ace 0x1bf405c8001023a 0x2dbc00f85810e72 0x143038003061a) (w 0xe0008009046e 0x35c24380df0d9d 0x2aac2f881dd089e 0x3d429c8533067e))) (q (q (w 0x8dc2eb8dd71326 0x614155813d07ca 0x1c5c20389ad07fe 0x4a40a581a30c0e) (w 0x400280090006 0x10d45868ce4800f 0x263408788df12d2 0x141c09d89c90036)) (q (w 0x5ac00980368017 0x26b40058069000e 0x5420380710a0e 0x4f438b82370c0e) (w 0x61411d82ab0452 0x4a40a581a3018e 0x400480050006 0x1c03a8716800f)))) (q (q (w 0x1e00480050006 0xc3460c809f146d 0xc10985d7000e 0x181400280090c0e) (w 0x50c3864003800a 0x75401780e5038e 0x1c6c06a81bd04ea 0x141248b7304e2)) (w 0x86a002c0030002 0x4001800500da 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h23 h31 h32 h55 h59 h60 h61 h62 h67 h73 h79 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456432 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4039,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1242,Z2102,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨(R u73 Z491 73),Z4137,(R u73 Z491 73),(R u73 Z491 73)⟩,(R Z1445 u96 96),Z2281,Z3618⟩,⟨Z729,Z1763,(R Z2483 u111 111),Z3809⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R u62 Z2755 62),(R Z3938 u60 60)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4058,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1290 18),(R u98 Z2154 98),Z3337⟩,⟨⟨(R u73 Z554 73),Z4158,(R u73 Z554 73),(R u73 Z554 73)⟩,(R Z1494 u95 95),Z2329,Z3670⟩,⟨(R u32 Z789 32),(R u34 Z1801 34),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z1064,(R (R Z2005 u111 111) u119 119),Z2878,Z3958⟩⟩,⟨⟨⟨Z309,(R Z4099 u60 60),Z309,Z309⟩,Z1341,Z2211,Z3489⟩,⟨Z620,Z1532,Z2359,Z3722⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨(R u82 Z1113 82),Z2031,Z2946,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z404,Z4119,Z404,Z404⟩,Z1394,Z2252,Z3560⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),(R u63 Z2398 63),Z3764⟩,⟨Z950,(R (R Z1903 u69 69) u97 97),Z2707,Z3915⟩,⟨(R u32 Z1197 32),Z2060,(R u128 Z3108 128),(R Z4018 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4043,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1260 u9 9),Z2117,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,Z1453,(R Z2299 u61 61),Z3633⟩,⟨(R Z749 u31 31),Z1768,Z2512,Z3826⟩,⟨(R u82 Z1009 82),Z1958,(R u62 Z2767 62),Z3944⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4062,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1303 18),Z2166,Z3385⟩,⟨⟨Z599,(R Z4163 u60 60),Z599,Z599⟩,(R (R Z1499 u95 95) u125 125),Z2333,Z3684⟩,⟨(R u32 Z793 32),(R u34 Z1813 34),Z2597,Z3874⟩,⟨Z1076,Z2011,(R (R Z2884 u55 55) u64 64),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z336,Z4106,Z336,Z336⟩,Z1355,(R Z2220 u123 123),Z3496⟩,⟨Z632,(R (R Z1550 u96 96) u126 126),Z2370,Z3733⟩,⟨(R u82 Z906 82),Z1867,Z2654,Z3901⟩,⟨(R u82 Z1120 82),Z2041,(R (R Z2961 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z4124,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R u32 Z1406 32),Z2256,Z3575⟩,⟨Z713,(R u34 (R Z1729 u2 2) 34),Z2435,Z3784⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1910 34),(R (R Z2724 u55 55) u61 61),(R Z3922 u23 23)⟩,⟨(R Z1205 u23 23),Z2067,(R u128 Z3114 128),(R Z4024 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4047,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1268,(R u34 Z2128 34),Z3319⟩,⟨⟨Z522,Z4146,Z522,Z522⟩,(R (R Z1469 u31 31) u61 61),Z2311,Z3641⟩,⟨(R u32 Z780 32),Z1778,(R (R Z2538 u81 81) u97 97),Z3831⟩,⟨Z1023,(R Z1979 u55 55),Z2783,Z3950⟩⟩,⟨⟨⟨Z287,Z4083,Z287,Z287⟩,(R u82 Z1319 82),Z2179,Z3456⟩,⟨Z611,(R u32 Z1503 32),(R u62 Z2341 62),Z3697⟩,⟨Z814,(R u98 Z1828 98),(R (R Z2620 u55 55) u59 59),Z3879⟩,⟨(R u18 Z1087 18),Z2017,Z2920,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z380,Z4110,Z380,Z380⟩,(R (R Z1367 u31 31) u59 59),Z2224,Z3517⟩,⟨(R Z640 u9 9),(R u32 Z1620 32),(R Z2380 u126 126),Z3745⟩,⟨(R u82 Z912 82),Z1875,Z2679,Z3907⟩,⟨Z1167,Z2046,(R u62 Z2972 62),Z3999⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z4128,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,Z1424,Z2262,Z3589⟩,⟨Z718,(R u98 Z1740 98),Z2453,Z3794⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),Z2745,Z3928⟩,⟨Z1215,(R Z2088 u9 9),(R Z3121 u123 123),(R Z4028 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4054,Z185,Z185⟩,(R u73 Z1277 73),(R u34 Z2137 34),Z3327⟩,⟨⟨Z532,Z4153,Z532,Z532⟩,Z1478,(R (R Z2325 u111 111) u125 125),Z3654⟩,⟨Z784,(R (R Z1795 u67 67) u97 97),(R u34 (R u18 Z2557 18) 34),Z3847⟩,⟨(R Z1046 u23 23),Z1985,Z2859,Z3954⟩⟩,⟨⟨⟨Z300,Z4091,Z300,Z300⟩,(R u82 Z1329 82),(R Z2195 u59 59),Z3464⟩,⟨Z615,(R u62 Z1510 62),(R u62 Z2345 62),Z3716⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1838 98),Z2636,Z3883⟩,⟨Z1100,Z2025,(R (R Z2933 u59 59) u61 61),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z392,Z4115,Z392,Z392⟩,(R (R Z1389 u95 95) u123 123),Z2241,Z3531⟩,⟨Z654,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u63 Z2390 63),Z3759⟩,⟨Z937,Z1886,Z2692,Z3911⟩,⟨(R (R Z1180 u95 95) u119 119),Z2055,Z3001,Z4009⟩⟩,⟨⟨⟨(R u73 Z455 73),Z4133,(R u73 Z455 73),(R u73 Z455 73)⟩,Z1436,Z2269,Z3613⟩,⟨Z722,Z1751,(R Z2460 u64 64),Z3803⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),(R (R Z2750 u119 119) u125 125),Z3933⟩,⟨(R Z1234 u96 96),(R u73 Z2094 73),(R u62 Z3197 62),(R (R Z4032 u23 23) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4040,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1248,(R u73 Z2103 73),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u73 Z492 73),Z4138,(R u73 Z492 73),(R u73 Z492 73)⟩,(R Z1446 u96 96),Z2285,Z3619⟩,⟨Z735,Z1764,Z2488,Z3813⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z2757,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4059,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1297 18),(R u98 Z2157 98),Z3339⟩,⟨⟨Z565,Z4159,Z565,Z565⟩,(R (R Z1495 u95 95) u125 125),Z2330,Z3680⟩,⟨Z790,(R u34 Z1802 34),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2008 u111 111) u119 119),(R (R Z2880 u55 55) u64 64),(R Z3959 u60 60)⟩⟩,⟨⟨⟨Z315,Z4103,Z315,Z315⟩,Z1343,(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨Z621,Z1534,Z2362,Z3724⟩,⟨(R u18 (R u1 Z838 1) 18),Z1855,(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨(R u82 Z1114 82),Z2034,Z2958,(R (R Z3979 u60 60) u79 79)⟩⟩,⟨⟨⟨Z405,Z4120,Z405,Z405⟩,(R u32 Z1395 32),Z2253,Z3561⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),(R u63 Z2399 63),Z3765⟩,⟨Z952,(R (R Z1904 u69 69) u97 97),Z2719,(R Z3916 u60 60)⟩,⟨(R u32 Z1199 32),Z2063,(R u128 Z3109 128),(R Z4020 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1262,(R u34 Z2119 34),(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨⟨Z517,Z4143,Z517,Z517⟩,Z1455,(R Z2300 u61 61),Z3635⟩,⟨(R Z750 u31 31),Z1769,Z2513,Z3827⟩,⟨(R u82 Z1010 82),Z1962,(R u62 Z2768 62),Z3945⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4063 u60 60),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1305 18),Z2170,Z3439⟩,⟨⟨Z600,(R Z4165 u60 60),Z600,Z600⟩,Z1500,(R u62 Z2335 62),Z3686⟩,⟨(R u32 Z794 32),Z1824,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨(R u18 Z1077 18),Z2013,(R u128 Z2903 128),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z4107,(R (R (R Z347 u67 67) u69 69) u79 79),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3498⟩,⟨Z633,(R (R Z1552 u96 96) u126 126),(R Z2376 u126 126),Z3735⟩,⟨(R u82 Z907 82),Z1868,(R Z2671 u60 60),Z3902⟩,⟨(R u82 Z1121 82),Z2042,(R (R Z2964 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z4125,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R u32 Z1411 32),Z2257,Z3578⟩,⟨Z715,(R u98 Z1735 98),Z2446,Z3787⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1911 34),(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨Z1211,Z2070,(R u128 Z3115 128),(R Z4025 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4048 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u73 Z1271 73),(R u34 Z2131 34),Z3321⟩,⟨⟨Z529,Z4147,Z529,Z529⟩,(R (R Z1470 u31 31) u61 61),Z2320,Z3642⟩,⟨Z781,Z1780,(R (R Z2539 u81 81) u97 97),Z3835⟩,⟨Z1032,(R Z1982 u55 55),Z2789,Z3951⟩⟩,⟨⟨⟨Z288,Z4085,Z288,Z288⟩,(R u82 Z1323 82),Z2185,Z3460⟩,⟨Z612,(R u62 (R u32 Z1504 32) 62),Z2342,Z3703⟩,⟨Z816,(R u98 Z1829 98),Z2623,Z3880⟩,⟨(R u18 Z1088 18),Z2019,Z2921,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z383,Z4111,Z383,Z383⟩,Z1370,Z2228,Z3521⟩,⟨(R Z643 u9 9),(R u32 Z1623 32),(R Z2381 u126 126),Z3749⟩,⟨(R u82 Z914 82),Z1877,Z2680,Z3908⟩,⟨(R Z1176 u95 95),Z2047,(R Z2989 u60 60),Z4002⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z4129,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,Z1428,Z2265,Z3591⟩,⟨Z719,(R u98 Z1742 98),(R Z2456 u64 64),Z3799⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R (R Z2747 u119 119) u125 125),Z3929⟩,⟨Z1218,(R Z2089 u9 9),(R u62 Z3194 62),(R Z4029 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4055,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u73 Z1280 73),(R u98 Z2145 98),Z3328⟩,⟨⟨(R u73 Z541 73),Z4154,(R u73 Z541 73),(R u73 Z541 73)⟩,Z1479,(R (R Z2326 u111 111) u125 125),Z3661⟩,⟨(R u32 Z785 32),(R (R Z1796 u67 67) u97 97),(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨Z1051,Z1988,Z2871,Z3955⟩⟩,⟨⟨⟨Z302,Z4093,Z302,Z302⟩,(R u82 Z1331 82),(R Z2196 u59 59),Z3465⟩,⟨Z616,(R u62 (R u32 Z1513 32) 62),Z2351,Z3718⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1839 98),(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨(R u82 Z1103 82),Z2026,(R (R Z2934 u59 59) u61 61),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z400,Z4116,Z400,Z400⟩,(R (R Z1390 u95 95) u123 123),(R Z2247 u60 60),Z3546⟩,⟨(R u73 Z663 73),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u63 Z2392 63),Z3761⟩,⟨(R Z938 u23 23),Z1892,Z2699,Z3912⟩,⟨(R (R Z1181 u95 95) u119 119),Z2056,Z3007,Z4011⟩⟩,⟨⟨⟨(R u73 Z486 73),Z4134,(R u73 Z486 73),(R u73 Z486 73)⟩,Z1440,Z2271,Z3614⟩,⟨Z723,Z1752,(R Z2461 u64 64),Z3805⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),(R Z2751 u125 125),Z3934⟩,⟨Z1235,Z2096,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4041,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R Z1256 u9 9),(R u73 Z2106 73),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z497,(R Z4139 u60 60),Z497,Z497⟩,Z1447,Z2294,Z3620⟩,⟨(R Z747 u31 31),Z1765,Z2499,Z3816⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),(R u62 Z2761 62),Z3941⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4060,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1299 18),(R u98 Z2160 98),Z3341⟩,⟨⟨Z588,(R Z4160 u60 60),Z588,Z588⟩,(R (R Z1496 u95 95) u125 125),Z2331,Z3682⟩,⟨(R u32 Z791 32),(R u34 Z1810 34),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2009 u111 111) u119 119),(R (R Z2881 u55 55) u64 64),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z318,Z4104,Z318,Z318⟩,Z1344,(R Z2218 u111 111),Z3493⟩,⟨Z622,(R (R Z1548 u96 96) u126 126),Z2364,Z3726⟩,⟨(R u18 (R u1 Z840 1) 18),Z1860,Z2647,(R Z3897 u79 79)⟩,⟨(R u82 Z1115 82),Z2039,(R (R Z2959 u123 123) u125 125),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4121,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R u32 Z1399 32),Z2254,Z3572⟩,⟨Z706,(R u34 Z1719 34),(R u63 Z2401 63),Z3773⟩,⟨Z961,Z1905,(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨(R u32 Z1200 32),Z2064,(R u128 Z3110 128),(R Z4022 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4045,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u73 Z1264 73),(R u34 Z2122 34),Z3317⟩,⟨⟨Z518,Z4144,Z518,Z518⟩,Z1464,(R Z2302 u61 61),Z3637⟩,⟨Z777,Z1770,Z2525,Z3829⟩,⟨(R u82 Z1011 82),Z1965,Z2776,Z3947⟩⟩,⟨⟨⟨Z249,Z4079,Z249,Z249⟩,(R u18 Z1306 18),Z2172,Z3445⟩,⟨Z606,(R u32 Z1501 32),(R u62 Z2337 62),Z3688⟩,⟨(R u32 Z796 32),(R u98 Z1826 98),(R (R Z2616 u55 55) u59 59),Z3877⟩,⟨(R u18 Z1081 18),Z2014,(R Z2908 u119 119),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z4108,(R (R (R Z348 u67 67) u69 69) u79 79),(R (R (R Z348 u67 67) u69 69) u79 79)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3500⟩,⟨Z634,(R u32 Z1617 32),(R Z2378 u126 126),Z3739⟩,⟨(R u82 Z909 82),Z1872,(R Z2673 u60 60),Z3904⟩,⟨Z1156,Z2043,Z2965,Z3995⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z4126,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R Z1418 u60 60),Z2258,Z3579⟩,⟨Z716,(R u98 Z1736 98),Z2448,Z3789⟩,⟨Z970,(R u34 Z1916 34),Z2732,Z3924⟩,⟨Z1212,Z2076,(R u128 Z3116 128),(R Z4026 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),Z4051,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u73 Z1273 73),(R u34 Z2132 34),Z3323⟩,⟨⟨Z530,(R Z4149 u60 60),Z530,Z530⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3644⟩,⟨Z782,Z1789,Z2541,Z3837⟩,⟨Z1043,(R Z1983 u55 55),(R Z2804 u126 126),Z3952⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4087,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1325 82),(R Z2191 u59 59),Z3462⟩,⟨Z613,(R u62 Z1507 62),(R u62 Z2343 62),Z3704⟩,⟨Z818,(R u98 Z1836 98),Z2624,Z3881⟩,⟨(R u18 Z1089 18),Z2020,Z2922,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z384,(R Z4112 u60 60),Z384,Z384⟩,Z1375,Z2230,Z3524⟩,⟨(R u73 Z650 73),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u63 Z2385 63),Z3756⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1880,Z2681,Z3909⟩,⟨(R (R Z1177 u95 95) u119 119),Z2052,Z2994,Z4005⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),Z4130,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,Z1429,Z2267,Z3595⟩,⟨Z720,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2458 u64 64),Z3800⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R (R Z2748 u119 119) u125 125),Z3930⟩,⟨Z1224,Z2091,(R u62 Z3195 62),(R Z4030 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4056,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R Z1283 u81 81),(R u98 Z2148 98),Z3333⟩,⟨⟨(R u73 Z542 73),Z4155,(R u73 Z542 73),(R u73 Z542 73)⟩,Z1481,(R Z2327 u125 125),Z3663⟩,⟨Z786,Z1799,(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨Z1053,Z1991,Z2872,Z3956⟩⟩,⟨⟨⟨Z305,Z4095,Z305,Z305⟩,(R u82 Z1332 82),Z2198,Z3467⟩,⟨Z617,(R u62 (R u32 Z1515 32) 62),Z2356,Z3719⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1840 98),(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨(R u82 Z1107 82),Z2028,(R (R Z2935 u59 59) u61 61),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z401,Z4117,Z401,Z401⟩,(R (R Z1392 u95 95) u123 123),(R Z2249 u60 60),Z3553⟩,⟨(R (R Z668 u69 69) u79 79),(R u34 (R u1 Z1663 1) 34),(R u63 Z2394 63),Z3762⟩,⟨(R Z940 u23 23),(R (R Z1900 u69 69) u97 97),Z2700,Z3913⟩,⟨Z1182,Z2057,(R Z3016 u126 126),(R Z4013 u60 60)⟩⟩,⟨⟨⟨(R u73 Z488 73),Z4135,(R u73 Z488 73),(R u73 Z488 73)⟩,(R Z1442 u96 96),Z2275,Z3615⟩,⟨Z725,Z1754,(R u128 Z2473 128),Z3806⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨Z1236,(R u73 Z2097 73),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4042,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1259 u9 9),(R u73 Z2109 73),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z498,Z4141,Z498,Z498⟩,Z1452,(R Z2297 u61 61),Z3632⟩,⟨(R Z748 u31 31),Z1766,Z2511,Z3823⟩,⟨(R u82 Z1008 82),Z1955,(R u62 Z2762 62),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4061,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1302 18),(R u98 Z2161 98),Z3351⟩,⟨⟨Z590,Z4162,Z590,Z590⟩,(R (R Z1497 u95 95) u125 125),(R u62 Z2332 62),Z3683⟩,⟨Z792,(R u34 Z1811 34),Z2594,Z3873⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2010 u111 111) u119 119),(R (R Z2883 u55 55) u64 64),(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4105,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1349,(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨Z628,(R (R Z1549 u96 96) u126 126),Z2368,Z3732⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,Z2653,(R Z3900 u23 23)⟩,⟨(R u82 Z1119 82),Z2040,(R (R Z2960 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),(R Z4122 u60 60),(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R u32 Z1400 32),Z2255,Z3574⟩,⟨Z707,(R u34 Z1720 34),(R u63 Z2402 63),Z3774⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨(R u32 Z1202 32),Z2065,Z3111,(R Z4023 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u73 Z1267 73),(R u34 Z2125 34),Z3318⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,(R Z1468 u31 31),Z2307,Z3639⟩,⟨Z778,Z1777,(R (R Z2537 u81 81) u97 97),Z3830⟩,⟨Z1021,Z1971,Z2782,Z3949⟩⟩,⟨⟨⟨Z261,Z4081,Z261,Z261⟩,(R u82 Z1316 82),Z2174,Z3446⟩,⟨Z607,(R u32 Z1502 32),(R u62 Z2339 62),Z3691⟩,⟨(R u32 Z797 32),(R u98 Z1827 98),(R (R Z2619 u55 55) u59 59),Z3878⟩,⟨(R u18 Z1083 18),Z2016,Z2912,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z353,Z4109,Z353,Z353⟩,(R (R Z1366 u31 31) u59 59),Z2223,Z3505⟩,⟨(R Z639 u9 9),(R u32 Z1618 32),(R Z2379 u126 126),Z3741⟩,⟨(R u82 Z910 82),Z1874,Z2678,Z3906⟩,⟨Z1158,Z2044,(R u62 Z2971 62),Z3997⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z4127,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,Z1423,Z2259,Z3582⟩,⟨Z717,(R u98 Z1739 98),Z2450,Z3793⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),Z2736,Z3926⟩,⟨Z1214,(R Z2086 u9 9),Z3117,(R Z4027 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4053,Z184,Z184⟩,Z1274,(R u34 Z2134 34),Z3325⟩,⟨⟨Z531,(R Z4150 u60 60),Z531,Z531⟩,(R (R Z1473 u31 31) u61 61),(R Z2324 u111 111),Z3651⟩,⟨(R u32 Z783 32),(R (R Z1794 u67 67) u97 97),(R u34 (R u18 Z2551 18) 34),Z3841⟩,⟨(R Z1044 u23 23),(R Z1984 u55 55),(R Z2805 u126 126),Z3953⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4088,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1328 82),(R Z2193 u59 59),Z3463⟩,⟨Z614,(R u62 Z1509 62),Z2344,Z3706⟩,⟨Z821,(R u98 Z1837 98),Z2630,Z3882⟩,⟨(R u18 Z1094 18),Z2021,Z2932,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z386,Z4114,Z386,Z386⟩,(R Z1388 u95 95),Z2236,Z3525⟩,⟨(R u73 Z651 73),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u63 Z2388 63),Z3758⟩,⟨Z917,Z1881,Z2682,Z3910⟩,⟨(R (R Z1179 u95 95) u119 119),Z2053,Z2995,Z4007⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),(R Z4131 u60 60),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,Z1430,Z2268,Z3596⟩,⟨Z721,Z1746,(R Z2459 u64 64),Z3801⟩,⟨(R u18 Z982 18),(R u98 Z1936 98),(R Z2749 u119 119),Z3931⟩,⟨(R Z1230 u96 96),Z2093,(R u62 Z3196 62),(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4057,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1288,(R u98 Z2151 98),Z3335⟩,⟨⟨Z548,(R Z4156 u60 60),Z548,Z548⟩,Z1490,(R (R Z2328 u111 111) u125 125),Z3665⟩,⟨(R u32 Z787 32),(R u34 Z1800 34),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨Z1058,Z1997,Z2875,Z3957⟩⟩,⟨⟨⟨Z307,Z4097,Z307,Z307⟩,Z1337,Z2205,Z3488⟩,⟨Z618,(R u62 (R u32 Z1516 32) 62),Z2357,Z3721⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R Z2643 u119 119),Z3886⟩,⟨(R u82 Z1109 82),Z2029,(R (R Z2938 u59 59) u61 61),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z403,Z4118,Z403,Z403⟩,(R (R Z1393 u95 95) u123 123),Z2250,Z3559⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),(R u63 Z2396 63),Z3763⟩,⟨Z948,(R (R Z1901 u69 69) u97 97),Z2706,Z3914⟩,⟨(R u32 Z1196 32),Z2058,(R Z3017 u126 126),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u73 Z489 73),Z4136,(R u73 Z489 73),(R u73 Z489 73)⟩,(R Z1443 u96 96),Z2276,Z3617⟩,⟨Z726,Z1756,(R u128 Z2475 128),Z3808⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2753,Z3936⟩,⟨Z1239,(R u73 Z2100 73),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
