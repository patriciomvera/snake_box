import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2573906 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62126769446957) (lf 53332287234073) (lf 3162419)) (node (lf 114910844559497) (lf 12550824107) (lf 123709555343520) (lf 3391851)) (node (lf 102814874558603) (lf 15638012041) (lf 139104396091597) (lf 128653330300956)) (node (lf 11342766217) (lf 123709085573321) (lf 16712016089) (lf 11342766217))) (node (node (lf 11208351879) (lf 106114751733905) (lf 136904298930377) (lf 3178821)) (node (lf 10403111059) (lf 16980123805) (lf 15638257863) (lf 3309941)) (node (lf 2214830105) (lf 5436448843) (lf 132507057856721) (lf 113262180548666)) (node (lf 58827831861259) (lf 8855446076609772716176) (lf 8658067569) (lf 58827831861259))) (node (node (lf 10403045515) (lf 1482805) (lf 6510321741) (lf 3211601)) (node (lf 5838659603) (lf 1630279) (lf 132506789404873) (lf 3506559)) (node (lf 106113677893785) (lf 15906480269) (lf 2007157) (lf 136352327729216)) (node (lf 7315234859) (lf 7852466261) (lf 3350935) (lf 7315234859))) (node (node (lf 3154239495) (lf 66524279021593) (lf 139103053652125) (lf 3440993)) (node (lf 7969822190145161576596) (lf 1035945575462789254) (lf 129758144512170) (lf 113259898847256)) (node (lf 1368103) (lf 1712209) (lf 2040039) (lf 131956428636256)) (node (lf 1360113478899384334) (lf 1540279456911376406) (lf 3490079) (lf 1360113478899384334)))) (node (node (node (lf 9799024774) (lf 62126769446929) (lf 123709622509781) (lf 3211577)) (node (lf 7674638256168252833928) (lf 12953542829) (lf 194621209395299) (lf 3178861)) (node (lf 10478164982626875818004) (lf 7181295691) (lf 1135037413930401964) (lf 1523770)) (node (lf 15637815465) (lf 123709085573265) (lf 2072701) (lf 15637815465))) (node (node (lf 13356032135) (lf 7084346957107568115856) (lf 9150562459341049888920) (lf 3342661)) (node (lf 7748434236364146507923) (lf 1135012671294636188) (lf 15504007335) (lf 3449251)) (node (lf 2214797329) (lf 6241787981) (lf 132506990739632) (lf 128655343566906)) (node (lf 102816082665643) (lf 7718215763) (lf 8658034785) (lf 102816082665643))) (node (node (lf 13624369291) (lf 7852204085) (lf 8389369933) (lf 3473751)) (node (lf 118207768879239) (lf 47834057990151) (lf 132506789159081) (lf 102264245534736)) (node (lf 123708011454621) (lf 1504246261309063238) (lf 68727329415221) (lf 126457662455886)) (node (lf 1417387) (lf 14832804051) (lf 3383707) (lf 1417387))) (node (node (lf 96216999387275) (lf 136901614280857) (lf 1135028616360984732) (lf 3162467)) (node (lf 1269787) (lf 7047028807) (lf 68727060930667) (lf 128653061865496)) (node (lf 96218610196615) (lf 53331750412305) (lf 1892567) (lf 128658296356966)) (node (lf 792729753094504590) (lf 14430036119) (lf 3227941) (lf 792729753094504590)))) (node (node (node (lf 2617434119) (lf 106114751783081) (lf 136904298930391) (lf 3506491)) (node (lf 5570224147) (lf 16980074677) (lf 57731273482311) (lf 3375473)) (node (lf 14832345237) (lf 12175328513094859710474) (lf 62129722695761) (lf 1835104)) (node (lf 8560118009301034123400) (lf 132505178579089) (lf 1711438235534458972) (lf 8560118009301034123400))) (node (node (lf 900812294115631238) (lf 32439150206995) (lf 6241738779) (lf 3162443)) (node (lf 117108257235091) (lf 11806492703664302850080) (lf 62129454243913) (lf 3391869)) (node (lf 6509830161) (lf 14832738507) (lf 64329148424243) (lf 138550948364346)) (node (lf 129205167055019) (lf 63227757748243) (lf 8657838145) (lf 129205167055019))) (node (node (lf 112710479126669) (lf 1482901) (lf 68725987057693) (lf 3359067)) (node (lf 31338296188951) (lf 12027736546106405347334) (lf 1925227) (lf 123154966773776)) (node (lf 123708011454609) (lf 114912858300559) (lf 13724936103172250435636) (lf 138552290541646)) (node (lf 1941677) (lf 14832803989) (lf 3424531) (lf 1941677))) (node (node (lf 113811198697611) (lf 136901614182553) (lf 12987084341976316379168) (lf 3408231)) (node (lf 3959660571) (lf 14027399367) (lf 13429734148749316948012) (lf 138548666662936)) (node (lf 1384489) (lf 62127843418129) (lf 66528305946681) (lf 131957099724906)) (node (lf 96218677297294) (lf 53332287348809) (lf 3309863) (lf 96218677297294)))) (node (node (node (lf 10134560903) (lf 132504104607919) (lf 136903762043033) (lf 3408193)) (node (lf 82814444134824463330082835) (lf 12953493661) (lf 1612345848116297766) (lf 3424627)) (node (lf 157232310468622) (lf 113263389532298) (lf 13577380161132188991568) (lf 1982578)) (node (lf 58827831877675) (lf 132506252353681) (lf 16980484317) (lf 58827831877675))) (node (node (lf 5033287691) (lf 1378133375302656018) (lf 190221686226970) (lf 3408207)) (node (lf 1237015) (lf 1679561) (lf 66528037642281) (lf 3383707)) (node (lf 53328528777241) (lf 15906513101) (lf 1666395641519685682) (lf 126456722931776)) (node (lf 1053937981860438154) (lf 133055135768722) (lf 3227907) (lf 1053937981860438154))) (node (node (lf 3154255887) (lf 66524816023605) (lf 139103322218701) (lf 3539291)) (node (lf 119309428007061) (lf 127008023109831) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 160532187676712) (lf 936862535504150670) (lf 139104933028021) (lf 131955757547606)) (node (lf 26941189349391) (lf 48934106488855) (lf 3359007) (lf 26941189349391))) (node (node (lf 1187857) (lf 172627285393450) (lf 123709622460577) (lf 3178857)) (node (lf 221195) (lf 15638077641) (lf 132507057873101) (lf 113260167282716)) (node (lf 7046832169) (lf 101553901283135817486237712) (lf 13872528070710125068344) (lf 138554572243056)) (node (lf 35737416622097) (lf 66526963769429) (lf 3309867) (lf 35737416622097))))) (node (node (node (node (lf 1138823) (lf 62125695672337) (lf 66526963769369) (lf 3277107)) (node (lf 6493974569610265067656) (lf 12550758555) (lf 1859683) (lf 3441003)) (node (lf 85772310036618) (lf 1663051) (lf 139104396091565) (lf 131951865233436)) (node (lf 15637749927) (lf 132505178595529) (lf 16712016057) (lf 15637749927))) (node (node (lf 13355835527) (lf 132504104607913) (lf 123709622395033) (lf 3195205)) (node (lf 12013723795) (lf 16980025501) (lf 15638257831) (lf 3252619)) (node (lf 2214830097) (lf 6241755211) (lf 132507057856689) (lf 117660227125306)) (node (lf 10994520702001000833034) (lf 1728595) (lf 8658067553) (lf 10994520702001000833034))) (node (node (lf 11476787339) (lf 3825639475) (lf 8389402717) (lf 3162451)) (node (lf 5838659591) (lf 47834058006599) (lf 132506789404841) (lf 3539327)) (node (lf 123705863938201) (lf 1695823) (lf 68727597867123) (lf 138551351017536)) (node (lf 3288702989) (lf 5973385237) (lf 3482023) (lf 3288702989))) (node (node (lf 5301723143) (lf 11511056563710483300376) (lf 1135030266232471756) (lf 3490145)) (node (lf 7969822186296669536392) (lf 1646665) (lf 129758144315562) (lf 117657945423896)) (node (lf 56628003282983) (lf 53331750412365) (lf 2040023) (lf 133055940280416)) (node (lf 1360112928808026126) (lf 1540278906820018198) (lf 3522847) (lf 1360112928808026126)))) (node (node (node (lf 1543626759) (lf 91882494582086001678942224) (lf 136903762043093) (lf 3359035)) (node (lf 1204243) (lf 12953542813) (lf 16242229475) (lf 3244397)) (node (lf 10478164982626875817996) (lf 5302214667) (lf 1135039063399170220) (lf 1572928)) (node (lf 12416524425) (lf 132505178595473) (lf 14020102025498824900700) (lf 12416524425))) (node (node (lf 7305658333200028598407) (lf 8855301943827497320592) (lf 9150593986187708924056) (lf 3162439)) (node (lf 15944596496403) (lf 1581121) (lf 1044962122311188646) (lf 3187075)) (node (lf 4362346521) (lf 5436448781) (lf 132506990543024) (lf 131953878499386)) (node (lf 129204361732267) (lf 63227623530515) (lf 8658034753) (lf 129204361732267))) (node (node (lf 13624500363) (lf 11363716797751741530132) (lf 8389369885) (lf 3490135)) (node (lf 117657878806662) (lf 56630151012359) (lf 1117024664621465768) (lf 105562780467216)) (node (lf 106113677861009) (lf 1504246261309063182) (lf 66528305913909) (lf 128656685744206)) (node (lf 15906218155) (lf 14832836821) (lf 3211535) (lf 15906218155))) (node (node (lf 96216999387271) (lf 106115288604825) (lf 1843297) (lf 3260771)) (node (lf 1946378251) (lf 5973352521) (lf 68726792478765) (lf 131951596797976)) (node (lf 127005338443943) (lf 62127843434513) (lf 136355684073686) (lf 131956831289446)) (node (lf 96768768688294) (lf 972895731106496662) (lf 3309861) (lf 96768768688294)))) (node (node (node (lf 4764917767) (lf 97318524493969) (lf 123709622509721) (lf 3522875)) (node (lf 3422773267) (lf 12550774941) (lf 57731273482279) (lf 3457393)) (node (lf 14832345229) (lf 129206509478091) (lf 62129722695729) (lf 1884262)) (node (lf 1400875) (lf 132506252353737) (lf 139104664527069) (lf 1400875))) (node (node (lf 1138699) (lf 63225878454323) (lf 5570650139) (lf 3195211)) (node (lf 117108525703317) (lf 12953460897) (lf 66527500755017) (lf 3416479)) (node (lf 6510092321) (lf 15906480331) (lf 63228563054643) (lf 113262583201856)) (node (lf 129205167022219) (lf 7718199315) (lf 3162371) (lf 129205167022219))) (node (node (lf 918828892453707914) (lf 2007221) (lf 68725718556701) (lf 3391835)) (node (lf 31337759301641) (lf 118211393167559) (lf 59930564976683) (lf 126453501706256)) (node (lf 864779649611399312) (lf 114912858267791) (lf 139104933028083) (lf 123159664394326)) (node (lf 15906218125) (lf 16443416725) (lf 3211543) (lf 15906218125))) (node (node (lf 113811198697607) (lf 864792845361676440) (lf 12987084341976047943712) (lf 3424615)) (node (lf 3959644179) (lf 14564270279) (lf 13429788191944845393964) (lf 1277980)) (node (lf 3825541159) (lf 62128917192777) (lf 66527500640313) (lf 136355146301546)) (node (lf 1450033) (lf 66526963769431) (lf 3326247) (lf 1450033)))) (node (node (node (lf 11208302727) (lf 132503030849681) (lf 136904298930389) (lf 3440961)) (node (lf 10134659219) (lf 16980123829) (lf 1612345848116068390) (lf 3473779)) (node (lf 157232310435854) (lf 128656552321162) (lf 13577380161132188991536) (lf 2031736)) (node (lf 32438747488267) (lf 8855446076609906966728) (lf 139104597410012) (lf 32438747488267))) (node (node (lf 2885902347) (lf 1378164161628233746) (lf 190221015138330) (lf 3440975)) (node (lf 1677910035) (lf 1745097) (lf 13282160193960348811304) (lf 3408255)) (node (lf 53330676293661) (lf 14027432077) (lf 1666395090623021106) (lf 128655746220096)) (node (lf 1053944578930204810) (lf 1744981) (lf 3260675) (lf 1053944578930204810))) (node (node (lf 5301739535) (lf 66524279119897) (lf 123709890863261) (lf 3318163)) (node (lf 119309428007049) (lf 118211393151111) (lf 1630361895557480490) (lf 85772107743256)) (node (lf 1417385) (lf 114363102478478) (lf 1117027414004367540) (lf 136353804124246)) (node (lf 26941189316623) (lf 47834326425623) (lf 3408159) (lf 26941189316623))) (node (node (lf 82209907429036952849072136) (lf 172627285393434) (lf 123709823844560) (lf 3260777)) (node (lf 483355) (lf 14027399305) (lf 132507057873069) (lf 117658213859356)) (node (lf 7046897705) (lf 123709085573325) (lf 13872528070709319761976) (lf 136355683172466)) (node (lf 62126769446959) (lf 53332287332377) (lf 3457327) (lf 62126769446959))))) (node (node (node (node (lf 1204359) (lf 35737416572945) (lf 66526426767385) (lf 3391797)) (node (lf 7674638247921714299016) (lf 102816283967642) (lf 63229100089443) (lf 3457387)) (node (lf 1286173) (lf 5302231115) (lf 132507057627309) (lf 138548935098396)) (node (lf 12416589993) (lf 114912858284177) (lf 136905641238745) (lf 12416589993))) (node (node (lf 11208417415) (lf 132503030800529) (lf 136904298930329) (lf 3227973)) (node (lf 14161240211) (lf 16979959965) (lf 128108608413863) (lf 3375481)) (node (lf 4362346525) (lf 7315497035) (lf 132506789224625) (lf 123157785346106)) (node (lf 10994736874783114616842) (lf 5839167571) (lf 8658067521) (lf 10994736874783114616842))) (node (node (lf 13624270987) (lf 7852171315) (lf 6510321693) (lf 3408215)) (node (lf 10256777027746147745798) (lf 56630151028807) (lf 136905372803273) (lf 85771570872336)) (node (lf 106113677893777) (lf 44535523139599) (lf 66528306159701) (lf 117661569302606)) (node (lf 7315267629) (lf 7852499029) (lf 3514795) (lf 7315267629))) (node (node (lf 5301985295) (lf 106115288703129) (lf 1135030266232471708) (lf 3514795)) (node (lf 7969822190145161576584) (lf 5436416071) (lf 129207784521898) (lf 123155503644696)) (node (lf 56628003266567) (lf 53331750412361) (lf 1990887) (lf 136354475212896)) (node (lf 97318524510351) (lf 14564384967) (lf 3178789) (lf 97318524510351)))) (node (node (node (lf 2617368583) (lf 106114751783085) (lf 119311441764505) (lf 3391803)) (node (lf 1812127763) (lf 16980123835) (lf 16242262243) (lf 3342701)) (node (lf 121506840682651) (lf 58829174300683) (lf 1974385) (lf 1687630)) (node (lf 15637881001) (lf 132506252353741) (lf 1711438235534524524) (lf 15637881001))) (node (node (lf 92918464454791) (lf 8855301943827497287824) (lf 6241804363) (lf 3211591)) (node (lf 46732801122323) (lf 1441222253865271328) (lf 1908841) (lf 3219847)) (node (lf 6509830169) (lf 7315628109) (lf 132506722107568) (lf 133053390143546)) (node (lf 129205167038635) (lf 7718232147) (lf 8657969249) (lf 129205167038635))) (node (node (lf 15944059559947) (lf 1482931) (lf 68725987057749) (lf 3539287)) (node (lf 1253401) (lf 56630687883271) (lf 1080992019110232232) (lf 113259361976336)) (node (lf 123705863905425) (lf 1504246261309030414) (lf 13724918087124272185396) (lf 131955220676686)) (node (lf 1450157) (lf 16443449557) (lf 3244303) (lf 1450157))) (node (node (lf 113809185431687) (lf 136902151184553) (lf 12986944727638820388896) (lf 3309923)) (node (lf 3959660571) (lf 7047094345) (lf 68727060930637) (lf 133051108442136)) (node (lf 127005338427527) (lf 62128917192781) (lf 2039929) (lf 136354877866086)) (node (lf 96768768688270) (lf 1777753) (lf 3326245) (lf 96768768688270)))) (node (node (node (lf 4765048839) (lf 132503030849705) (lf 136903762043081) (lf 3350935)) (node (lf 5570256915) (lf 16980074669) (lf 57731273252903) (lf 3482023)) (node (lf 1812127759) (lf 113813212455051) (lf 62129722499121) (lf 1917034)) (node (lf 32438747504683) (lf 123709085524113) (lf 16980549869) (lf 32438747504683))) (node (node (lf 1812062219) (lf 63225475784723) (lf 190221686292554) (lf 3342667)) (node (lf 117110136316053) (lf 106115221553312) (lf 66527500754985) (lf 3539325)) (node (lf 18143888220177) (lf 13758980237) (lf 1666395641519816786) (lf 117660629778496)) (node (lf 837765199746654346) (lf 12470512451469814947858) (lf 3187075) (lf 837765199746654346))) (node (node (lf 1171471) (lf 1515577) (lf 139103322218709) (lf 3473755)) (node (lf 48932092846103) (lf 127007486189767) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 1008894837687255184) (lf 113813078204559) (lf 139104664576213) (lf 126458199326806)) (node (lf 1433647) (lf 1761367) (lf 3375389) (lf 1433647))) (node (node (lf 927820697673220230) (lf 1116998273120764072) (lf 123709890961617) (lf 3457383)) (node (lf 221203) (lf 15638012103) (lf 13429788193594314162220) (lf 102265050841116)) (node (lf 7046766631) (lf 53331750363153) (lf 13872528070710125199448) (lf 133057014022256)) (node (lf 35737416622125) (lf 53332287348761) (lf 3162411) (lf 35737416622125)))) (node (node (node (lf 13355786375) (lf 106114751766673) (lf 123709622493337) (lf 3506497)) (node (lf 10403094675) (lf 12953428125) (lf 1612345298024710182) (lf 3506547)) (node (lf 157231907782670) (lf 128656686538890) (lf 13577380161132188794928) (lf 2064508)) (node (lf 58827831894059) (lf 8265082710607389065360) (lf 3129472) (lf 58827831894059))) (node (node (lf 5033385995) (lf 133603213598867) (lf 1810525) (lf 3457359)) (node (lf 1677910023) (lf 1745101) (lf 13282196226605859799080) (lf 3441023)) (node (lf 53330676293657) (lf 15906611405) (lf 16443662563) (lf 131954281152576)) (node (lf 1417261) (lf 5973385299) (lf 3293443) (lf 1417261))) (node (node (lf 3154239499) (lf 66524816023593) (lf 139103322218653) (lf 3375457)) (node (lf 6789122479188201341064) (lf 963883583378350214) (lf 130307900137643) (lf 1245208)) (node (lf 1482921) (lf 114363102445710) (lf 1135041812513849524) (lf 126458870415456)) (node (lf 1360113478899417126) (lf 1540279456911474758) (lf 3440927) (lf 1360113478899417126))) (node (node (lf 97317584773263) (lf 172627285327898) (lf 123709823844512) (lf 3309929)) (node (lf 3959644179) (lf 15638143177) (lf 139104127639757) (lf 123155772080156)) (node (lf 11879653543) (lf 132505178595533) (lf 16712114409) (lf 138554706460786)) (node (lf 62125695688721) (lf 66526426865689) (lf 3522863) (lf 62125695688721))))) (node (node (node (node (lf 1204363) (lf 62126769446953) (lf 103972048106303450790821912) (lf 3178809)) (node (lf 7674638256168252850312) (lf 12953542837) (lf 194620672491619) (lf 3506539)) (node (lf 10477894764999764770828) (lf 7181279307) (lf 1080994218401956012) (lf 1425454)) (node (lf 11879653513) (lf 132506252353743) (lf 1121530463204868280) (lf 11879653513))) (node (node (lf 13355901063) (lf 132504104607889) (lf 136903761928345) (lf 3293509)) (node (lf 14161436819) (lf 1135009372759752860) (lf 15504007367) (lf 3424633)) (node (lf 6509830173) (lf 5167996941) (lf 132506990739664) (lf 126456320278586)) (node (lf 10994736881380184383498) (lf 63227757764691) (lf 8658034801) (lf 10994736881380184383498))) (node (node (lf 11476885643) (lf 3825639445) (lf 8389369941) (lf 3424599)) (node (lf 118207768879251) (lf 56630687948871) (lf 136905372803241) (lf 1179664)) (node (lf 123705863938193) (lf 43435743043599) (lf 66528306159669) (lf 123159127523406)) (node (lf 11879686315) (lf 14564368595) (lf 3547567) (lf 11879686315))) (node (node (lf 81605370723237347941498886) (lf 136902151184565) (lf 1135030266232406172) (lf 3539297)) (node (lf 7969822190145161560200) (lf 5973286983) (lf 1941613) (lf 126454038577176)) (node (lf 1324083581899038726) (lf 62128917192783) (lf 1990871) (lf 138553498501216)) (node (lf 96218744414351) (lf 14430134471) (lf 3195173) (lf 96218744414351)))) (node (node (node (lf 4764852231) (lf 132503030849709) (lf 123709622509769) (lf 3473723)) (node (lf 3422740499) (lf 12550840477) (lf 1892455) (lf 3285391)) (node (lf 14832378013) (lf 7181262859) (lf 70926084186217) (lf 1753174)) (node (lf 15637749897) (lf 123709085556881) (lf 1711438235534524508) (lf 15637749897))) (node (node (lf 92919001391241) (lf 8855301943827363070096) (lf 6241804315) (lf 3342663)) (node (lf 86321931657363) (lf 1441222253865205792) (lf 66528037642343) (lf 3375485)) (node (lf 4362346513) (lf 14027432139) (lf 1990771) (lf 136351925076026)) (node (lf 102816082649227) (lf 5839151123) (lf 8657969217) (lf 102816082649227))) (node (node (lf 24740957921293) (lf 1515701) (lf 68725987057741) (lf 3211609)) (node (lf 31337759301653) (lf 12027664488512367419398) (lf 1117020816129196200) (lf 117657408552976)) (node (lf 123708011454617) (lf 1504245711217672206) (lf 13724936101522781667380) (lf 136353267253326)) (node (lf 15906250925) (lf 16443482325) (lf 3375377) (lf 15906250925))) (node (node (lf 113811198713999) (lf 136902151184537) (lf 12987084341976316444704) (lf 3342691)) (node (lf 237595) (lf 7047159881) (lf 68727060930605) (lf 136349643374616)) (node (lf 126455112851590) (lf 53331750395921) (lf 66528306077785) (lf 138553901154406)) (node (lf 96768768655502) (lf 53332287348821) (lf 3211559) (lf 96768768655502)))) (node (node (node (lf 9597689991) (lf 106114751783057) (lf 119311441666201) (lf 3375425)) (node (lf 5570453523) (lf 16980074653) (lf 1612345848116297798) (lf 3391859)) (node (lf 157232310468630) (lf 129206509461643) (lf 62129454063665) (lf 1966192)) (node (lf 58827026571307) (lf 132505178546321) (lf 16980549853) (lf 58827026571307))) (node (node (lf 2885804043) (lf 63225878437907) (lf 190221686292506) (lf 3359055)) (node (lf 954862087519248530) (lf 178126521466952) (lf 66528037642313) (lf 3359103)) (node (lf 35736342732825) (lf 14832771277) (lf 1666395641519816754) (lf 123158187999296)) (node (lf 1053944579064430763) (lf 118211795902611) (lf 3195139) (lf 1053944579064430763))) (node (node (lf 1140973579) (lf 35737953542169) (lf 123709890928797) (lf 3490139)) (node (lf 119309428007063) (lf 113812943986823) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 1008911880453062800) (lf 114363102478534) (lf 139104933028053) (lf 128657222615126)) (node (lf 26941189349415) (lf 48934106587159) (lf 3490077) (lf 26941189349415))) (node (node (lf 927837190347636870) (lf 1531963) (lf 123709890896033) (lf 3506535)) (node (lf 3959644171) (lf 14564335817) (lf 139104396091627) (lf 105563585773596)) (node (lf 3825606697) (lf 62128917192721) (lf 13872528070710125199416) (lf 136355548954736)) (node (lf 35737416622121) (lf 66526426882073) (lf 3244331) (lf 35737416622121)))) (node (node (node (lf 10134610055) (lf 132504104607917) (lf 136903762026649) (lf 3522881)) (node (lf 12013707411) (lf 16980123821) (lf 128108608643239) (lf 3178869)) (node (lf 1318945) (lf 1679437) (lf 13577380161131920359472) (lf 105565599039546)) (node (lf 58827026554891) (lf 8855378520966094717072) (lf 8658067577) (lf 58827026554891))) (node (node (lf 13624254603) (lf 133052988022930) (lf 6510321749) (lf 3490127)) (node (lf 5838675991) (lf 14228750536) (lf 136905372803303) (lf 3473791)) (node (lf 88521223381137) (lf 14832738445) (lf 16309313715) (lf 133053792796736)) (node (lf 3288703019) (lf 6241820755) (lf 3326211) (lf 3288703019))) (node (node (lf 5301723147) (lf 66524816023577) (lf 139103053717661) (lf 3408225)) (node (lf 7969714099905612644488) (lf 1035941177416278150) (lf 129758144512202) (lf 105563317338136)) (node (lf 12081004712) (lf 113813011087502) (lf 2040051) (lf 128657893703776)) (node (lf 1360113478899417102) (lf 1540279456911474710) (lf 3473695) (lf 1360113478899417102))) (node (node (lf 114909770817679) (lf 1414162721943142426) (lf 123709823778976) (lf 3342697)) (node (lf 102814874558611) (lf 14564270217) (lf 139104127639725) (lf 126454307012636)) (node (lf 12416524455) (lf 114912858316945) (lf 16712114393) (lf 138555109113976)) (node (lf 35737416605713) (lf 66526963769417) (lf 3211569) (lf 35737416605713))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd6a3c0c2f7057d 0x77a3c1c35f05e2 0x1ae42ec478580b2 0x185a3c3c6170bb3) (w 0x1e1c15747898d72 0x1d8420186ea8f0f 0x3ec08b478b8eee 0x1e3e39781330f1b)) (q (w 0x187a3c8c37f06b5 0x1aa4353461f8b8e 0x1c9230dc61b0f27 0x105c15f479581f6) (w 0x1a9c3548660882f 0x1a9e09984728cc3 0x19723cbc4af0ae9 0x1adc2ce47998bb2))) (q (q (w 0x1ae435b479b8b92 0x16743cfc65d0f3b 0x182a3d1c4730f43 0x170c33a460b8d72) (w 0x1a923d2c49d0ceb 0x1e5c2ce879d8f3a 0xd7419787808f2f 0x1ea635c86908f4f)) (q (w 0xdfe1bf8385057d 0x1a2a1c2c5c70bc5 0xadc27986250d46 0x1eae0d881f089e7) (w 0x1b0a3d6c6c10b39 0x178e2f1859d0b8e 0x1ebe2fd86950bbd 0xd7a3d8c0fb0231)))) (q (q (q (w 0x6740ef47a78f4e 0x4cc09786d08f67 0x15ce2b9851e8f6b 0x197434882b108e6) (w 0x8f400447b78c2e 0x1eee1c4835c8f73 0x8ec2f286ab0c01 0x1ebc08c423b82b2)) (q (w 0x1ef630586168c03 0x137a3dfc4f70a4d 0xa2c39847c189ee 0x9940af47c38e86) (w 0x1f1e21184808f8b 0x1f0c15082970e3d 0x1f260d780088f87 0x197e35886b30cbd))) (q (q (w 0x57a3e5c3870901 0x1f3614c829d04d6 0x1874331c6650cc5 0x18f634a863c8c3b) (w 0x1b923e7c3930901 0x18fa3e8c6df0b62 0xa6c0af463f8cca 0x1f563cc84708fa7)) (q (w 0x1f5e35886b30c31 0x1f6607f81010011 0x184235cc6b90ca1 0x1acc30646118b8a) (w 0x195a3edc5db0c1b 0x16c439246118c22 0x16943b347dd8e3e 0x1f8635c86ae8fbf))))) (q (q (q (q (w 0xadc3f1c5c10c51 0xe0415f47e58bda 0x120422c84550fcf 0xb641ab47e988fa) (w 0x1af635e859c8fd7 0xafc22c837b08fd 0x1fb63f48423083a 0x1fbe22c8455057d)) (q (w 0x105a3e2c26b0f89 0x170c2fd440d881a 0x17ee1bd82be882f 0x17ea3f8c14f0fd9) (w 0x11f423f8423083a 0x1fd605080ca8fe7 0x1774323c6a90c8d 0x17f23fcc3e10fef))) (q (q (w 0xfcc38d45fd8b8e 0x1ac23fdc7110e1e 0x17142f047fd8d66 0xa1c108815e8b8b) (w 0x1c343f6871c8fff 0x200e14487c49003 0x17b2402c621056d 0x18a42e0c1590b82)) (q (w 0x562123c2b7048e 0x187415745e78bce 0x18760d881ea8bdb 0x1fba403c1b109c5) (w 0x1acc32948098726 0xd72322c6451017 0x202438b480d85a6 0x16bc3a048098e3a)))) (q (q (q (w 0x18f42ef480f8b4e 0x168c2cf87649023 0x1cdc2d487409027 0x16c42d58764902b) (w 0x16a43884815902a 0x16c43a948178e36 0x16c438548198e16 0x44405b481b8e22)) (q (w 0x26c40ec25107a2 0xabc3c486b6903f 0x12bc24d46b78b3a 0x2086242875e8f13) (w 0x7b2411c0ef0df9 0x133a412c071035e 0x209e295852905f2 0x1784360c6650d81))) (q (q (w 0x20a62f1811a8bc3 0x20ae17b82fd0a59 0x1d9a2e1c5c30d25 0x142a349c6fd0896) (w 0x67413e482d8672 0x20c63548698905f 0x14a2419c32f0635 0xce4284483589ce)) (q (w 0x63441bc52d0a52 0x20ee267852c9073 0x209c28482b90672 0x20fe3eb82ac907b) (w 0x1c3a420c36106b9 0x71c0af48438ac6 0x211e30b82ac908b 0x1794424c6ab0b65)))))) (q (q (q (q (q (w 0x67c425c1590002 0x1acc34b484d832e 0x15ae297856a909f 0x19c634b86b30ce1) (w 0x1a5e3b685690eb5 0x1a5c2b085630ea9 0x1d562b387188d2f 0x16cc000475b8e1e)) (q (w 0xbc417045b38b6a 0x14e62a185388b6b 0x16d61af85b506b5 0xa9a3dec7bd04f9) (w 0xafa428c15b02ba 0x171c30948538706 0x1d142b1874e8b8f 0x215630586ae8c27))) (q (q (w 0x215e023804909c9 0x2166021804509c9 0x138242dc4af0af5 0x1ea431b485d89ee) (w 0x1ea62a0859a8c6f 0x7b242fc02903dd 0xddc28f48618362 0x219627b859a90c7)) (q (w 0x122a433c8430e35 0x14d2434c5610abe 0x31c1f5456f8ade 0x1a54342486b881a) (w 0x166a307c60f10db 0x7340f6486f84a6 0x5f40f648718392 0x166c129855a90e7)))) (q (q (q (w 0x1364307827c8ab7 0x1a0635986808c1f 0x135434c86a90d05 0x130429346998a6a) (w 0x21de0f9852c90eb 0x190e31086ab0c85 0x11ea318c6ab0c61 0x13a42c84879870e)) (q (w 0x19ce354867290f7 0xd5a43ec3cb057d 0x624267487f85a6 0xafa440c5270a56) (w 0x14aa441c409081e 0x108415f4885870e 0xa14126823e910f 0x8b40ad822a9113))) (q (q (w 0x8b643684d88457 0x141e2cd81d10a0d 0xd5a445c3810bf5 0x93c15a488d870e) (w 0x17243578590911f 0x442486208b93 0xa2c2344621856e 0xe4c15f4849851a)) (q (w 0x120419b847c9123 0x22561ca82be9127 0x11f23f2c7e502b1 0x166a44bc47f05ee) (w 0x16c43a143cd879a 0x17b423747438b46 0x119415e84668bdb 0x119e1bb847288cb))))) (q (q (q (q (w 0x226602080210011 0x1c1c44dc0590d8d 0x227e05f8116913b 0x11fa450c6b30bb5) (w 0x15e2451c151071e 0x1e762a1859d0f3a 0x1aea452c7a108dd 0x167421a88a79016)) (q (w 0x22ae2d184431153 0x159e2b385690915 0xc16182830b0c41 0x227c185c7db04f9) (w 0x169415648ad81da 0x11f40a3839e915f 0x22c615e82bb08f6 0x1942459c33d0a11))) (q (q (w 0x14a22e4c4350b92 0x13a426a46518446 0x22de25f852c916b 0x1882329c8a10ca5) (w 0xafa1d2c3af074a 0x221a450c423083a 0xe3444848878836 0xc2407784389123)) (q (w 0x149c0e788b29173 0x1a5432a48b38a5a 0x195626d84350d0a 0x464342c79908e5) (w 0x22ee07681168d2b 0x227c05f83f50ff1 0x22fe2218438917b 0xd6a439c87303e1)))) (q (q (q (w 0x462460c0490082 0x18d22f0c59d0bc2 0x418885bf0c2a 0xc4c27e84de8c6b) (w 0x12c41b985189187 0x231627d815e8963 0x231e1ef87f70235 0x45a342c685022d)) (q (w 0xd9423947f98ff2 0x232e11082b49193 0x1b062ce86c10c95 0x2292466c6bb0b39) (w 0x110c45248cf88a2 0x1ac435986ba91a3 0x1aee2c586b18b3a 0xada05ac0b501c5))) (q (q (w 0x62c15a46298c52 0x2356357858c91a7 0x1b0a325c6650c95 0x167413f88d78b8e) (w 0xd6c011835691b3 0x23761ab82e111b7 0x11ea2a7c2490a9d 0x125a46fc33d0672)) (q (w 0x189415b48e1895e 0x154e2a9859a8c4b 0x222c471c31311b9 0x3ec21c48e5857e) (w 0x189e31382b691cf 0x59c15b87e30be5 0x1f8e0e284f28be7 0x1532330c6610ae9))))))) (q (q (q (q (q (q (w 0x5d425e454d8d42 0xada474c497093a 0x199432b46438c86 0x235e46b859c8caf) (w 0x138426f804b0631 0x235e46b827a91d7 0x1554476c4550b35 0x16743cf847091df)) (q (w 0x10da478c4430f3f 0x1202453c59d114e 0xd22479c47f0796 0x21542c748f5858e) (w 0x23de25f852690ab 0x1a9a47cc05b0231 0x16b423346a78b62 0x22c622b88b088cf))) (q (q (w 0x1eda2f6c5b10bd9 0x16f400047b78b56 0x16fe2df80008b7b 0x22dbc5b70001) (w 0x16ec00045b98b72 0x2662e880988003 0x5622ddc5e502b1 0x17ac0ac45d18bd2)) (q (w 0x92e302824a82b3 0x167215bc623056d 0x1afc2ce45e58d86 0x92e359824a8b3b) (w 0x175a04cc6a90131 0x1aac33445d78cca 0x17ae355862a8bd3 0x18ca2fac6ab0be9)))) (q (q (q (w 0x1ab42db46058d5a 0x179e35685e68b6f 0x16e215bc6ad056d 0x1a8c2e845b98d46) (w 0x188e35186248ba3 0x19ea312c68f0cd5 0x1a3c000462b8d1e 0x16f632d85bc8003)) (q (w 0x16fa313c65b0c4d 0x48445645bf8c2a 0x18ce2d188d08c2b 0x23c232dc12d1179) (w 0x4541a746658b46 0x191c31e843b07c6 0x233435e859d1016 0x19ae18488f48cd3))) (q (q (w 0x20ea33dc80b0c71 0x1a3e28481cf02b6 0x185a351c0f104f5 0x88c0af46a98f36) (w 0x1404440421f843e 0x1ab640881188d57 0xc6a359c6450875 0x1afe1ae8357008a)) (q (w 0x149c29681cf0a11 0x30c06085be8d87 0x10e2456c11b1077 0x112c07885910fc2) (w 0x22f622588b88fc3 0x11fa337c5bf0cdd 0x234622d838f028e 0x15ea478c0430371))))) (q (q (q (q (w 0xd2a30dc2b10c36 0x1ab602d836b0d5a 0x8a247ac0ef113d 0x149c29584c3039a) (w 0x171408b48fb8a02 0x20c431d48fd8f5a 0xecc18248ff8a6a 0x240e357858e9203)) (q (w 0x10d4482c6570ced 0x241e18482c7092e 0x2426133826d02bd 0xd72354c6a90559) (w 0x242e022800305c2 0x243e46e890d8636 0x163c3518531086d 0x244e298858e9223))) (q (q (w 0x19fa48ac1cb0a15 0x13dc475467f8b7e 0x13544368648922f 0xc24163848507ba) (w 0x7cc03d4649875a 0x1ee12a80d3056a 0x227a069c03101c5 0xa640af49198252)) (q (w 0x13bc27687e49237 0x2476274851889db 0xb4248fc24f02bd 0x141a317c5bf0c5e) (w 0x3c448849218aae 0x112c21b49118896 0xcc426f492381de 0x17b609d85ec924b)))) (q (q (q (w 0x22a21dac6430769 0x5ec25d46438612 0x117c23082be8977 0x1a362e0868c88bf) (w 0x156c1e6c3cb0799 0x4f609e82ac9153 0x2202278c68b09e1 0xbc429349278ad2)) (q (w 0xbe4294492985ea 0x153c2bd492b8a56 0xc8c1a4454f8aea 0x12ec2bc492d8652) (w 0xcb43f144bb8aea 0x15e625785190a3e 0x1f8e196832309a9 0x24be2c7865f08dd))) (q (q (w 0x1efa29ec53d09c1 0x57a498c2f705fa 0x185c158493382fe 0x3240638008926b) (w 0x326448847e818f 0x163a49bc2c707b9 0x207c07345718ae2 0x102423e481f81ca)) (q (w 0x130424549398192 0x130627b87bf11d6 0x394073809b016d 0xa4414a815e8137) (w 0x24ee11382b4816f 0x137c272833d1229 0x17442fb81a4922b 0x11c432f85908bef)))))) (q (q (q (q (q (w 0x14042cd493d88a2 0x2506053823e927f 0xafa4a1c4c5057d 0xafa205c4150816) (w 0xad220ac427083e 0xcdc3c0441f84de 0x13e429347818796 0x251e138815e928b)) (q (w 0x68a4a4c2371095 0x14d24a5c5bb0bea 0x15724a6c6bd1062 0x71c114455d84a6) (w 0x254644887be929f 0xa8e15182a502bd 0x14b21d4c3a91201 0xeb449b490186c2))) (q (q (w 0x2516448894492a7 0x163a360c6c112a5 0xa7448d483f907e 0x24761b3891c9237) (w 0x25561ab82f311b9 0x82e10585e70bfd 0x17fe40286310621 0x14d429d82450aa1)) (q (w 0x18c62ab82be8aa3 0x38a490c921057d 0x761708027003a 0xf7c1ee801305a1) (w 0xafc27e855a804f 0x255e021835a85a3 0xb3a4acc5430b1d 0x126415b80150c5a)))) (q (q (q (w 0x257615b862c92b7 0x17023e9c29f0fa5 0x125a4afc201040e 0x189c2a649618582) (w 0x258e198887c8a9b 0x25963d686570871 0x149a3c8c3130f21 0xc4c1ab49678666)) (q (w 0x214e1be885292d3 0x238a43fc38310fd 0xf3415f48e38572 0x25b627b893112d7) (w 0x1a3a4b7c1850a59 0x259c361468f8666 0x1a3e347888092cf 0xa124b8c4c30ca1))) (q (q (w 0x3e42ff423d847a 0x25d6301823892e7 0x136a4bbc6270d41 0x5d40b349798342) (w 0x1986330847282eb 0x25ee15e85010ab5 0xf7a4bec2d706b9 0xeb41ee497f875a)) (q (w 0x2fc1d688c69303 0x10d432283e2918f 0x1846308827c9307 0x1afa168c7ef05a1) (w 0x24c615c82f31262 0x120423f84210fdd 0x261e2e3827c930b 0x262615f833d0a4d))))) (q (q (q (q (w 0x1a824c5c37b110d 0x161429346a18b7a 0x57a2c2c5010b36 0x8740af498d850e) (w 0x3c421b498f8442 0x264e14489089323 0x1bca4cac1ef0e0d 0x110c222871d052e)) (q (w 0xcac1e18246932f 0x42c08481770386 0x70e12f871a8213 0x1c1a123c1b10509) (w 0x12e4276432b90c2 0xa3c0af43c3896e 0x96415642938526 0xab4124858e8973))) (q (q (w 0x7d40fb85ba9333 0x26763de82ae9337 0x16f24cfc1b10e0d 0xafa4d0c0f501f2) (w 0x5624d1c45b08ae 0xa124d2c1f503ee 0x128c0f5424d849a 0x269e03581ee8947)) (q (w 0x1c1a4d4c21b03d9 0x185437949ab80de 0x26be038835e935b 0x26c6439816f03e1) (w 0x7c24d9c0390c69 0x82436349b58052 0x106c4a28886936f 0x26ee10d81ee9373)))) (q (q (q (w 0x1ace1d686b312a5 0x191621d864507b9 0x139427083330631 0x153e4bb854e92a7) (w 0xad24bbc38908fd 0x1bca4dec22104d6 0x234445049bf8242 0x270e2d887ac9383)) (q (w 0x219e20183f510cd 0xbd446e8563099d 0x12bc30d49c58942 0x60c0b7461b83f6) (w 0x27260b581ea938f 0x11c24e5c2891319 0xd2c38649cd8886 0x27460e6852a939f))) (q (q (w 0x1c624e9c33d1101 0x3bc08c49d58aca 0x276643484e093af 0x276e16d806d06b9) (w 0x14d24eec38306ad 0x20cc1ae46718ce2 0x277e275858c9067 0x212a4f0c1af1111)) (q (w 0x1c520b1c16502c6 0x257416749e3833a 0x7762fe81dc92bb 0x142a2aec5970ab9) (w 0xbd41ae459783a2 0x222a361c3830d86 0x11f424089e588ae 0x27a64b1847e93cf)))))))) (q (q (q (q (q (q (q (w 0xb8216ac2d50fdd 0x13c42549eb85ea 0x1314293404d809a 0x138419984e4809f) (w 0x19402c86cc93db 0x27be1b5851e8d9b 0x1c2a4f8c0651051 0x13ec27047b58f6a)) (q (w 0x1204086846893e7 0x165c27049f588f6 0x16f42fc459793da 0x7aa0d1c1a30bf3) (w 0x57a44cc1ed1132 0x83438349f78512 0xee61e483b893f3 0xf260c2817f03d5))) (q (q (w 0x27ee22184450e09 0x1bca4fec8910a59 0x13dc29449ff888a 0x280e18483489403) (w 0x1c72502c3090695 0xb1c3864a078886 0x21c19d80529413 0x6c44a940838106)) (q (w 0x254e1e4815e8677 0x24ce14389330569 0x282e15c82bb08d1 0x225a349c9fb0d25) (w 0x24cc0f548979416 0x9b415a49338512 0x1ffe10687fe941b 0x283e0f581b1106d)))) (q (q (q (w 0x269a508c28d0e39 0xe3c44a49a782d2 0x854107815e871f 0x284e0d589f2912b) (w 0x6ea50ac36708e1 0xf2450bc1ef0086 0x28660c2817f02b6 0x8e250dc4af0a35)) (q (w 0xaba50ec243011e 0x94c4324a1f8c3e 0x12fe25f85289443 0x166a511c89108f5) (w 0xc2421c4a258a42 0xe5e1cb82be944f 0xd6a338c671092d 0x1dfa514c38900de))) (q (q (w 0x204e40987670b52 0x1d0e3a187df0e6d 0x111447a879908d9 0x16723ccc3f508db) (w 0x260a3d2c4850f4a 0x3c44b247df875a 0x1c6c1fb86dc92cb 0x7bc02181ea9307)) (q (w 0xae445087ce8087 0x6240c181ee9457 0x1b0e15c86c2945b 0x1e0e15c831b0f05) (w 0x1c32517c4c7106d 0x14a518c71706ce 0x64c2714a33807e 0x28de07686f2946b))))) (q (q (q (q (w 0x28e623f84091115 0x1c3251dc8830901 0xf3c2ae4a3d80ca 0x29605283b88abb) (w 0x13a1dcc14b1379 0x167c4ac49bd8706 0x21ee2d0887a92b3 0x24c247ac12111e9)) (q (w 0x167c25c42f785ee 0x24c62d68a148973 0x249a09ec5b10279 0x16b448e49278ac6) (w 0x1e660908798923b 0x1e5a50ac15b145d 0x167c3ce47978b4e 0x20fe2d2883e8f3b))) (q (q (w 0x19824ccc5a51331 0x34403d46618b52 0x3462d684b080f7 0x24f2258c00713c1) (w 0xae4260493d8b46 0x27862d286b68983 0x15e230dc5af0c35 0x173403345798b4e)) (q (w 0x86c4fe45b98b72 0x28be274871c8b9b 0x57a51fc5610e25 0x121424c4a41945a) (w 0xa425289c69487 0x29160e581ba894b 0x2912523c4dd0096 0x1dba522c1eb0086)))) (q (q (q (w 0x16d2524c751058e 0xc0c3224a4b8096 0x2262526c35b0582 0x18241314047808e) (w 0x12c0da46098bce 0x142a527c4e109be 0x10ea528c4e113da 0xc2426d4a538612)) (q (w 0x295e15d82de94ab 0x2c405483c701c5 0x2860508102878f 0x55252cc1ab03d5) (w 0x14a52dc38b070e 0x10403a40538682 0x14ac1a884de94bb 0x298622d888294bf))) (q (q (w 0x217e039885f06bd 0x1c3a531c5430e35 0x201c38a49839306 0x2552532c4e709d2) (w 0x12bc2bb4a6788f2 0x29ae4af862894d3 0x2562483c3ad120d 0x14b2536c59f0d62)) (q (w 0x88c4424a6f94b6 0x29ce10889c894e3 0x207a481c79b1205 0x53c15a847d030e) (w 0x29de0d88a7294eb 0x9ac53cc14f0569 0x254e127895294f7 0x29f63d6863f069d)))))) (q (q (q (q (q (w 0xe7253fc5e30f61 0x2a06294852d0a02 0x57a483c485120d 0x16543284a83853e) (w 0x161c2138a80950b 0x131c5068155150a 0x109e15087d30446 0x14a42ca84150b0d)) (q (w 0x554213852d06fa 0x131c1118a0d0542 0x67430744278fa6 0x1f4c2638a848c1f) (w 0x1d2c163865a9503 0x158c3b48a6f0eae 0x1c0437480ed0ac2 0xa84146875f0e52))) (q (q (w 0x2834213814b1402 0x1ba63e98223098e 0x1aca32dc65b1085 0x1ace37686e30612) (w 0x1b8e3b186490ea5 0x1b8c32d82c71085 0x1b8232dc5630d66 0x1d1c37c861308da)) (q (w 0x1b9a236c56d0cb6 0x1bfc34b875d0f32 0x11b607d856d08da 0x1c9c39186490e41) (w 0x139c1b0846d0e5a 0xfb4294852d14de 0xa342b085870ac6 0x52c2af811f0542)))) (q (q (q (w 0x88c2638a0d084e 0x109e54086e90fa6 0x14b42ca84790b0d 0x131c50684270a52) (w 0xa7c48487d30446 0x1b741fa88c6884f 0x278c384446d8e22 0x19262d4879e8c27)) (q (w 0x7b232dc5a90f45 0x1ace00180210376 0x1c3a371c0ef0de9 0x1ec2374c6dd017e) (w 0x1bb602c81df0f5e 0x14b20eec1dd0bc9 0x1941a747478716 0xd061a0850a8ea7))) (q (q (w 0x142e3a185591029 0xd2c16383090ed1 0x1ecc38a4743869a 0x16bc2d587768f33) (w 0x1ece22d88a08f5f 0xd324a3c269128d 0x184421c49e3858e 0x5a60b481ee8c23)) (q (w 0x1bb2537c0590231 0x113431346ed833a 0x4f612f813c9503 0x2a16227844d0c51) (w 0x2a02464c3ff1191 0xcb42794a81889e 0x2a1e43684d689e7 0x13b61fc83ff09d9))))) (q (q (q (q (w 0x1e6c35785711149 0x16ca2b8c79b108e 0x174427840f781ee 0x17461cc852a89e3) (w 0x1aa2423c9870bc9 0x12b441a49878266 0x2a2618984e2906b 0xe242404a8b89f2)) (q (w 0xe3a4e0c9c1151b 0x2284240847d08ae 0x8244f74a8f91a2 0x164426984389523) (w 0x9f43ed811c89a7 0x16841bb89cc8fb7 0x2a4e4438586939b 0x280254ac1f3055d))) (q (q (w 0xbec2964a978986 0x2bc06543018602 0x32e1b68a6a815f 0x29ae47c86531171) (w 0x11ea54cc021138d 0x131c2c34a9b9116 0x13144fe4a9d84e2 0x32420d847c953f)) (q (w 0x11fc20e838e9543 0x280450c4aa388fa 0x169c5344aa5831a 0x127417484bc94d3) (w 0xcf415f4aa78932 0x3da554c52b1056 0x116c44340f381e6 0x121a07bc47f0902)))) (q (q (q (w 0x155c4294aab8bd2 0x121c2a38536955b 0x16f20acc66d02b2 0x14aa557c06100ba) (w 0xf2c5544ab189ee 0x2ace1c3852c9553 0x101a55ac7ef08f9 0x138a203c2b70c9e)) (q (w 0x250a0e7c1c7039e 0x1416295852d0a0a 0x9e21cbc391072d 0x8545524279833a) (w 0x250e242853a8c9f 0x136a346c68d09e9 0x1ec2552c8cd0d02 0x132415f4ab780ca))) (q (q (w 0x2aee17b890c9573 0x1fba55ec88708f9 0x5345514abf872a 0x2b06319871c9547) (w 0x1d1a561c4430efd 0x1cc0f74ac58986 0x57c2638716958f 0x5840ed89949593)) (q (w 0x14b2565c1f300aa 0x7e43634acd898e 0x2b461f68632959f 0xac244cc8990e0d) (w 0x1c443942b1840a 0x163e221858e95a7 0x12fa56ac8710e0d 0x7c225fc1d1039a))))))) (q (q (q (q (q (q (w 0x168c38e4ad780e6 0x2b6e2f189d695b3 0x11ba56ec3ad1245 0x110c4814adf8886) (w 0x131c112852c9207 0x70c36e4ae18716 0x2b8e0fd86b68387 0x10da544c4fd1511)) (q (w 0x174a1ebc65707ae 0x2602062c0c50b6e 0xf5c47e45d38582 0xf7a1ebc8a50f5a) (w 0x229447e864b085e 0x2b3c1574ae58f5a 0x2b9e2d98688959f 0x23f21ebc0fb07ad))) (q (q (w 0x7643d84ae981f6 0x1eb44f088470b8a 0x3d43104aeb81f6 0x1e1e3c3811895db) (w 0x1e7c40583210871 0x40a190c441119a 0x1c22577c003000a 0x7e43764af181f6)) (q (w 0x2bce22183d68ddb 0xd2a57ac1c910b9 0x110c2b84af78862 0x2adc3844af98b62) (w 0x2b161128ac4956f 0x2b8a575c5a515d5 0x13a43a64ae38b5e 0x74441b474d8e96)))) (q (q (q (w 0x1f0c37b4afb8a52 0x12f633f84bc8f87 0x1bda57ec3a70c41 0x111437b4aff824e) (w 0x2c0e28088f69603 0x10ea45cc4451171 0x2112582c0f9061e 0x22f437948458312)) (q (w 0x22f638687150e3a 0x46256ccad90e21 0x200c15a4b0781da 0xc2407786ac9007) (w 0x49c09886c48d5b 0x2c2618581188d8b 0x24ea585c7b10e61 0x1943904b0d8296))) (q (q (w 0x2c4607688f8961f 0x1bd2589c0fb108d 0x1c2258ac7b113ae 0x18040ef4a37946e) (w 0x2c5e09186fc8c03 0x2c66099812d0dbd 0x2b9255bcab70e19 0x1b6a572c3f5017e)) (q (w 0x25c258dc12d024e 0x100c3a7497189ee 0x100c3bf4b1d8dc2 0x11443a846f18de2) (w 0x11443814b1f8df2 0x296c2954b218ef2 0x8840a28a0c94b7 0x2c741b3878a9647))))) (q (q (q (q (w 0x1e2e235846f08e2 0x1bda3a6c74d0ea1 0x51449d4b1d93ae 0x153e1e2854e9277) (w 0x1e32527c4f7149d 0x1e8a3fbc97f0fee 0x3ec3644b2586ce 0x2c9e08d811700b2)) (q (w 0x2c82215c2bd0855 0x3ec5874b2186ce 0x1e9a587c11b022e 0xdcc2a742d985b2) (w 0x22943cb86a506da 0x153e257879b0cb6 0x1b5436b84e91435 0x13a435d4a1b8db2))) (q (q (w 0x232e0a588ca9653 0xfd636d83f50df5 0xd02029c1d300a5 0x16bc54841d383a6) (w 0x1bee1358a748683 0x2a7a4e0c13f1381 0x4fc5474a758576 0x1ab609186ac951f)) (q (w 0x240a4c3c5b1130d 0x16a446449038b46 0x163e2d1858e9193 0x2a4624088f30851) (w 0x1d8c3b3869314d9 0x48c4eb4a9f8eca 0x1b6438280591657 0x1c1645084808db3)))) (q (q (q (w 0x2cb623e841d0191 0x1c92597c36b13c5 0x25d2391c72307e6 0xc0401847258002) (w 0x1b1458b86d08603 0x25d609086fc8d8b 0x138c58bc1e506b5 0x2cce22589589663)) (q (w 0x120423f82271551 0x285e50b81ea966b 0xad2391c7230e5d 0x4c42334b378422) (w 0x2ce616088e088cf 0x218e25788631435 0x2bfa30dc25f0c35 0x2441da4a1b8266))) (q (q (w 0x255e025895695ff 0x250a034c0691351 0x9741584943875a 0x2cee35582be8563) (w 0x2202527caf5149d 0x1afc1ab82b90666 0xaf41be8b3a95eb 0x2cfe0d0827c967b)) (q (w 0x8ea497c543125d 0xd4418c423b837e 0x2d0e03789a89683 0x11ea1d8c3b115f9) (w 0x7b43834afd8fde 0x10242078b3a968b 0x8a25a3c3870822 0xce44544b498362)))))) (q (q (q (q (q (w 0x220a5a5c4111106 0x13e44414b4d8626 0x103c5a687eb1102 0xb4c3f74b4f90f2) (w 0x1c54417870896a3 0x1b1c1a08716905f 0x71c5a443418e1a 0x14ac27085270312)) (q (w 0x2d4e0d789b09693 0x2d562d3859f0ef1 0x2d5e38688f90d8d 0x2d66386805b0d8d) (w 0x2d6e2cf85a10eed 0x194c5aec0fb086d 0x6340af4b5f8f1a 0x1bdc09086de96c3))) (q (q (w 0x1b6e09586da96c7 0xc24308c0f10c21 0xae415d846296cb 0x2d9e1118a0c88c7) (w 0x289a0c5c18b02bd 0x4cc38846538ca6 0xda43ea88f896d3 0x274e19b89d28fab)) (q (w 0x15325b5c3950901 0x1dfa1e0c3c106ca 0x49436d454d96aa 0x9ae1358b368db7) (w 0x50414c829d02be 0xe540a68480966f 0x203c3d7873c96ab 0x203e50d87108f5f)))) (q (q (q (w 0x312495c4f71255 0x9642dd4a1b84be 0x16b42d8873c96db 0x1c5c2d3871a8e7b) (w 0x2dae0a88b6a96df 0x1fba5b8c0fb04f5 0x8845064b73881e 0x2dd607786f2941b)) (q (w 0x1bd436480ef14d5 0x2d8a364c7210e52 0x49437946db8db6 0x2d6c2a646f58e16) (w 0x29ae4eb86f28a9b 0x4625adc9230df1 0xfe41da46538ca6 0x2d8e032834c876b))) (q (q (w 0x1df25bbc4c70a4d 0x16b42d18775084e 0x2374199890c96f3 0x166a5bdc3870a56) (w 0x237423d83330afe 0x1df43f7892106f6 0x2df62b187750b42 0xc6c2c0833110f1)) (q (w 0xe1c46e890b12ce 0x2de43b18b7d084e 0x16144434b798ac6 0xe1c3f7887916fb) (w 0x16943b187750efa 0x2de439f85b10b5e 0x2de647b88dc8efb 0x5ba5bfc0bf0ff1))))) (q (q (q (q (w 0x169438e4b818042 0x192c1f04b838e16 0x2e1e10c8706970b 0x73e27d81cf0a55) (w 0x2e262ed880b0875 0x1c825c5c55f0e31 0x1b8637c86e10c2a 0x2e3639386150dfd)) (q (w 0x7b40e489cb0d65 0x28542b0816f0042 0x272c0dd4b8f884e 0x2e3c02181eb0392) (w 0x1b9a021c427142a 0x3ec3ed46e7971a 0x64c2b186e90e12 0x296c26e88dc8fb7))) (q (q (w 0x26e42c344dd870e 0x192c1d683e294b7 0x7bc0b0849b0cee 0xb1c25687db00aa) (w 0x1b9c26e86e114b6 0x94c2b1870f0dd2 0xad40a4814f054e 0x64c2b08a75084e)) (q (w 0x94e5c580430362 0x214455988590675 0x7b4010816f138e 0xad4129814903d6) (w 0x158424584271212 0x94e5c5852f0086 0x126e0f58a9903d9 0x94c27d81ab0a52)))) (q (q (q (w 0x2d6a021c5610086 0x94e3a28751075a 0xd2c18487430ead 0x10e10c804289bb) (w 0x1b8608b878d0dc5 0x292416389230dfd 0x94e1d683d504a6 0x223421e83030869)) (q (w 0xfb4160825310f2 0x202c323897f07c6 0x158437085db0bba 0x5245c58427075a) (w 0x53c1ea86e9023e 0x18f41a6870c8dc7 0x1b8e37188428dcf 0x177c40582530dcd))) (q (q (w 0x1b341b0811b0bb6 0x57c2638ab30a5a 0x52408f82b3050e 0x1b8c374842702a2) (w 0x15842b1814f1716 0x158c38786e30512 0x1c5a021c0430e0e 0x16c08d42538b42)) (q (w 0xfec20086288567 0x10061c68b0287f7 0x11c2366caa90901 0x16fa371c3630882) (w 0xf42df46e78176 0x1bfe238834b150a 0x2561df80950c41 0x2223a1c50313a1))))))))) (q (q (q (q (q (q (q (q (w 0x47206fc0df0f02 0x1c02347458b8a 0x1f6e1978b40808f 0xd7a3c2c1fd0f09) (w 0xeb445348339066 0x25142618b3a9247 0x271e15c82bd071a 0x26024a8cab912a1)) (q (w 0x3bc3e149d18c96 0xeb421d47c381f6 0x21bc3a1815e9493 0x1c2c2d7871694b7) (w 0x2c0e10a87069533 0x57a59dc5ab0e35 0x2b9c27a486f90de 0x253e0f2894e95cf))) (q (q (w 0x14a18cc3310631 0xfe1ad8085007e 0x14e03e826902a5 0x1cda5a0c185123d) (w 0x1cf639e87610b5e 0x13823b0c0b71705 0x13dc4a8892b129e 0x1fbc169835d15ea)) (q (w 0x2d1c43c845508b2 0x158c40a87af070e 0x253e5c185670ad2 0x2d6e39785ab0e3d) (w 0x1dee39f85ab0ef5 0x6e259dcb3b0e15 0x71c4ab831b162e 0x115422c87e7162f)))) (q (q (q (w 0x2d042c347e79706 0x71c29288530aae 0x14041988b789683 0x1cf45a08b170572) (w 0x24fa3f3cb830fce 0x1cf428085270afa 0x2c5e5c1847b162e 0x161a5a0cb411705)) (q (w 0x79451681850c62 0x8ac117838106f6 0x1f9c58b8b410e7a 0x2cec4a78b83038e) (w 0xafc22a8920838f 0x2e0c39e838106f6 0xc0388a4a8457 0x1d820dbc1b70376))) (q (q (w 0x11b20ddc529098e 0x20640f780550f6a 0xc525437b929e 0xdea0dcc1b911e2) (w 0x217c2da81e7128e 0x161c0dc88250636 0x6ec290855f0efa 0xdf41c181c9036e)) (q (w 0x214c2b08557129e 0x8ac5c181c7070e 0x16c439c41b99676 0xc6c46e422b8eba) (w 0x14b44ab8501098a 0x1cfa1bdc8b70a56 0x54a236c7750b5e 0x93c0e4815f04e2))))) (q (q (q (q (w 0x11742408b3b0b0e 0x16d65c1873d08f6 0x1d623b0c3ad0e69 0x1d863b085af075a) (w 0x23a41f180110cfd 0xc3c33a864b093a 0x14d432a869b0d3a 0x1d643b8876b090a)) (q (w 0x1a6c2878a868023 0x1ce424285350ce2 0x1d8400885af0e76 0x157c23685b50a82) (w 0x27ac00482e30116 0xc6c16088db11ba 0x64c2b689570d7e 0x1cf423d8459087a))) (q (q (w 0x2cec0e381b906f6 0x1afa008cb83129e 0x116400882d585aa 0x6e41bd873d08f6) (w 0x2cec4a78b83038e 0xafc47b88e28023 0x6ea0dcc9bd10a6 0x18443ee8b491682)) (q (w 0x1bf443484df0606 0x219421e845f0fde 0x26f40c981b90aae 0x253c59d870b0b62) (w 0x445c18a9909ee 0x1d7c2d8873a8023 0x6ee0f587068373 0x25ba0e3c3871035)))) (q (q (q (w 0x1314487437b898e 0x14ac45b852d0a02 0x1d0c48f450f9562 0x14c44a45b59706) (w 0x1afc2b082d71362 0x26f428184f70452 0x1f2c22e84590fde 0x441bd881b10f2)) (q (w 0x253c59d81c70a1e 0x11ec40d40539706 0x148c2c385930453 0x296c5c142d79706) (w 0xc6c19882288cab 0x2374245890b10ba 0x157c16b89bd11ee 0x2e0c0e3850f00a6))) (q (q (w 0x2a640088b3b129e 0x14e1818a488023 0x71e263837b0b0d 0x1cfa114c2690b0d) (w 0x1cf2134c7630b62 0x16d216bc7af0842 0xb5a1bdc81506f6 0x16d60088b8305ee)) (q (w 0x1b7a0f8c1f10e0d 0xafa338c6ef0b56 0xe1c20d88dd0802 0x442da8b3b1036) (w 0x1a6e54c8b83129e 0xafc3d7841b0e79 0x445c1831312da 0x243234ec69b0b6a)))))) (q (q (q (q (q (w 0x1ebc1c3869d167a 0x16d44a78b83102a 0x258c2c246ef8d36 0x444438b830b6a) (w 0x1caa37ec69b0dde 0x19341c2878d052e 0x11b40a980bf12fe 0x154c37e87590dd6)) (q (w 0x221c4c28333023e 0xfb44a78b8312c6 0x1c2c2d7869b0b6a 0x17ec3778011084a) (w 0x1bbc2da80110836 0x3ec32245fb9036 0x22243878b5b075a 0x15943bd46458a5e))) (q (q (w 0xe1c1ae82c10c8a 0x1c02580450092 0x106c34e831b0f5e 0x441f6894f057a) (w 0x206c2fd869b0606 0x1ebc47d8b828acb 0x1914107886e8c8b 0xccc29585270986)) (q (w 0x10a41c388a112c6 0x444a78b830f5e 0x206c2fd869b0b6a 0x16bc37b40118aca) (w 0x158400845658e06 0x16bc36f40118bf6 0x16bc3ac45b58dd6 0x231c23645af8e6a)))) (q (q (q (w 0x1e9c19980550aa6 0x16bc5bf82c106ae 0x10042b285b501de 0x2e0c208841b110e) (w 0x51c08f847b07da 0x1006008847f029a 0x14ac214807d05b1 0xb6615c82bd0a02)) (q (w 0x1e9a2fdc87512d5 0x2dfc338464580fa 0x2d6c07d86bf0582 0x140c0af82910e1e) (w 0xb64441896d0bf6 0x2e0c20087af158a 0x53408f847b07da 0xc6a16cc01108fe))) (q (q (w 0xaec15e890b12da 0x1ebc5c18b4714ce 0x100616c847f08f6 0x10a417986451055) (w 0x2e0c3d78b470802 0x4423f814d08f6 0xeb4236440185b2 0x2e0c53383330aa6)) (q (w 0x227c2ee864707be 0x51c2b280ef023e 0x2fc210841b057e 0x16bc008814d0b6a) (w 0x10045be83ed0822 0x2e0c23d847f05b2 0x102c55d895485b3 0x19542b084f70a02))))) (q (q (q (q (w 0x4439e8ae11706 0x143a200c2d9102a 0x10042c385230ac6 0x140c0af850b06f6) (w 0x205439e8ae10caa 0xb665c1801105b2 0x441c583890e79 0x24a403e835c86f7)) (q (w 0x1ba43ef44018a56 0x10f43878b3b1716 0xc0c16982c116aa 0xbd4559807d06b6) (w 0x100422c84f70d7e 0x206c3f782f70f9e 0x2e0c008837b05b2 0x1d842af846c80fb))) (q (q (w 0x227c2ed880b086e 0x16d43d7843d0b5e 0x1f42b187ae85ef 0x2d5408f80ef05ee) (w 0xafc2b282d7130a 0x116422e807d0f5e 0x2e0c16c881b08aa 0x1afa008c37b0022)) (q (w 0x195c513407d85ea 0x6840cc8ae685af 0x15441e2869885b3 0x13543418831085e) (w 0xdee2af881485ef 0x221a1e2c3cd0191 0xf3659d881b071a 0x25ea200c1c30e15)))) (q (q (q (w 0x221c59d442988b2 0x121438a442f9036 0xf342c2446d8e26 0x2cec2178b8308b2) (w 0x4438643cd9036 0xf361e68a98885f 0x142e22e814708f9 0xeb4335848511fd)) (q (w 0xd2433d84348aa7 0x1c1a2b2c2c7075a 0x1f3c55a45858f56 0x288c2c985268b5f) (w 0x16d62ab857d1122 0x19522fdc8950e0d 0x245c197833116ee 0x20540088b8309be))) (q (q (w 0xb2c01a85b28c8b 0x11ec1b08a030696 0x24c17b843d0d3e 0x195c29d843b086a) (w 0x1a0c34388310c7e 0xc242b6848509aa 0x288c2ab88ec8127 0x125c482843a85ef)) (q (w 0x19dc31f866a8c9b 0x195624282c7092e 0x13063f784770981 0x19c61a5881111f1) (w 0x13c2738093147d 0x2e0c1e685890fde 0x2a6459d8b8b075a 0x4541f1409388ee))))))) (q (q (q (q (q (q (w 0x18ec40586470876 0xc24163866b0c72 0x18ec2b086d28c77 0xd841cc805b075a) (w 0x2e2c1e6809308f6 0x2192049ca991676 0xe6402d86d50c62 0x18c623d838d0726)) (q (w 0x1fba260c4c10da9 0x1c1c260821b14ea 0x24c318806500b6 0x14bc1e680111706) (w 0x16bc54c8b3b1716 0x24e54c83cd1706 0x130636885b10d95 0x9a2318c869122d))) (q (q (w 0x6e4184855f0aca 0xcdc2b0822b0c62 0x2cec0088b8306c2 0x9a22b2c43d1532) (w 0x12b40dc855f120e 0x22dc2968ab10456 0x2cec5c1843d0aca 0x19322b2ca990436)) (q (w 0x3ec13483ad090a 0xc2414887dd06f6 0x140c0dc82c702be 0x2ac411584ad098e) (w 0x2e0c45b852d0a56 0x9a21bdcb3b1532 0x6e431d83ad0abe 0x155c2b088650456)))) (q (q (q (w 0x15941bd8361072e 0x16c38384c10436 0x2a645c1809300ca 0x158c40c40939676) (w 0x1b3a1bdc0931676 0x1c1a1cbc05b0ac6 0x19426283970b9a 0xe5a260c4550fde)) (q (w 0xdec260847b0732 0x2a641e68b830126 0x131429640939676 0x2c64095873686f7) (w 0x9405743978fa2 0x158c0c880e701ca 0x131c1128271005e 0x11f40a186f2815f))) (q (q (w 0x464374881b01de 0x3961e680930236 0x11ec3df83090371 0x18f44f1834f06c2) (w 0x2e0c16380e50bbe 0x2a642638093079a 0x158438787131676 0x39659d85631676)) (q (w 0x46c2ef863d09b9 0x14b450086e906c2 0x131c049818504e2 0x2a6459d85630ac2) (w 0xd842a941919706 0x8ac32281b90a4e 0x16d42c982691032 0x122c0c885870a82))))) (q (q (q (q (w 0x158c263855f0ac2 0xf3454c8b3b01ca 0x2bc1cb40e59706 0x2a641e687b5101e) (w 0x16bc072811f1676 0xf345c180e5023e 0x16bc5c140af9532 0x39608f8a99079a)) (q (w 0x2e0c07282a3101d 0xe4c29340e5815e 0x140c59d881b098a 0x1b220c8ca991706) (w 0xe6414a865301f6 0x443f7847b054a 0x206c0728093079a 0x6442688a991706))) (q (q (w 0x4421e82f68023 0x140c59d881b079a 0x13a008ca991706 0x13e22a87ef1122) (w 0x2a6440d85031676 0x219438a41919706 0x440c88a230aae 0x2cec40d83cd1706)) (q (w 0x93c2c340119532 0x14840af85590323 0x13c0dcc47b05ee 0x10dc1d68756809f) (w 0x275c2ed880b0ac6 0x13c27b870101de 0x13e0dc843d08ba 0x161a0dcc5991445)))) (q (q (q (w 0x11ec2908225923e 0x206c008855708aa 0xf3454c8b3b015e 0x2a6440d81b91706) (w 0x1ea20dccb83079a 0x213c21a8535087a 0xb1c1a786391016 0x8ae1d68309090a)) (q (w 0x9a607d8b890f61 0xbde0af82910e4d 0xbdc13483ad0d2d 0x13c18485610ada) (w 0x2bc07280111716 0x2a6459d881b0126 0x210a17bcb83079a 0x13c0dc82f70456))) (q (q (w 0x2e2c05780e50022 0x2cec0498a991036 0xd2a008cb83079a 0x10f431e847b06c2) (w 0xc2408c86530bbe 0x24e5128586809f 0x24d2008c011085d 0x1e6438440af8f36)) (q (w 0x6e63ef872c81cb 0x3ec115c30b0f19 0x7437486db0372 0x293c0f2835d0582) (w 0x64c0af82910e1e 0xc6c15f885d07a2 0xcc421e845f0e86 0x23742cd83031216)))))) (q (q (q (q (q (w 0x131c2be85830a46 0x143c434855f098a 0x15640c8801d8ac6 0x57c2ca81c68323) (w 0x7429381910a06 0xd843cf401d8ac2 0x441c3838b0f6a 0x64600e83870e22)) (q (w 0x6e638889871601 0x17140f78b270e0d 0x6e43d68055052e 0x9cc0c2817f1052) (w 0x5fe12782550022 0x57c14a85e30dc1 0x440bf82710546 0x140c2cd417f849e))) (q (q (w 0x1ba20c2c43d02be 0x5fc0c282710ac6 0xe2c1c3824f0f6a 0x64421e8aad0126) (w 0xcbc475401d803a 0x74386409389be 0x2c605880e6803b 0xc620bfc1510569)) (q (w 0x82428e40498092 0x2bc2e18572830b 0x192c1f141918b3a 0x10ec5828aec8373) (w 0xb0c4058449088e 0x19a446686430592 0xf8a0e3c3ad0612 0x9c621d811d068e)))) (q (q (q (w 0x24ca139c38b0a55 0xab2151c1b10432 0x7aa161c2ab0022 0x167217bc525093e) (w 0x268c596422d845a 0x130c296430b9456 0xb7601182dc8633 0x13a42d0879b11a9)) (q (w 0x7b45c081ea868f 0xe5e1bb84708727 0x2a8c3f7842316a9 0xf8e0b68ad6879b) (w 0x7bc29683530955 0x12ac17882dc86a7 0x130c0b5831903de 0xbc60a1830a85bb))) (q (q (w 0x8b2185c63f0f59 0x11c03a422d8612 0xd04385404783da 0x1c541d68a528683) (w 0x122c48b442f8e1a 0x202415f88650aaa 0x24ac54b8a71071a 0x1c5c38e84f71562)) (q (w 0x13e02d804e871b 0x1b1c08f847901da 0x6341cc870d056a 0x1bcc294852b14e2) (w 0x1c5414687090542 0x87c14f815f071a 0x167c38b871d0536 0x4440b871b0b4e))))) (q (q (q (q (w 0x1b1c23c804e831b 0x60c08f81510a5a 0x1c1c3278a45056a 0x1bcc18480f10c1e) (w 0x139c38a87090542 0x57c1c6828d0e1a 0x205c14d821f053e 0x6342d387170022)) (q (w 0x13e38d859f0e3a 0x20ac441831916f5 0x16640278879070e 0x57c1c6818d0a02) (w 0x1c7414d829f043e 0x205c2d3859f0e2e 0x1642027c71b0022 0xae403e418d8d62))) (q (q (w 0x15a41f28af480fb 0x1b1c58886f2871b 0x10de08f81510292 0x111e46e83311219) (w 0x1882224c33106ad 0x239c04883bd0072 0x2c32b83211322 0x23f43d685c50232)) (q (w 0x1e7c45282eb01da 0x2c0cc884a877b 0x23f408c827d006e 0x233430687ad0b8a) (w 0xfbc1f886288957 0x137602d86708983 0x1c6c2d3885b0e25 0x143e213871c8a03)))) (q (q (q (w 0x24ac1c181e506b9 0x4c438842d385a6 0x148644188788a3b 0x154e15a811f1611) (w 0x15562d184510f3d 0x1eb20b4c21502d1 0x15661638557970a 0x156a2b2ca6d0e35)) (q (w 0x150c35d455b89ee 0x15f627b88068ae7 0xab40ff820516d9 0xe941ee4583855e) (w 0xdbc1ba88048b27 0xd74179896286df 0xb342d942f386b6 0xab609282ac859b))) (q (q (w 0x2a321bac0111199 0x11fc1c4806f05e6 0x108c4f445a78712 0x2c722e1ca8d0712) (w 0x442f286b7070a 0x1544e081f30dea 0x17362e1838906b6 0x17942fe898d01c9)) (q (w 0x1c1c450841311c6 0x2752072c4250a9a 0x1c3c3d6864b1302 0x3941c483570582) (w 0x10942a6835b00aa 0x89c54683ed0826 0x170c2e68221043a 0x1fb41c481f30b4e)))))))) (q (q (q (q (q (q (q (w 0x169e01c85b281cb 0x27222e1c5a10f59 0x25b400e45cd842a 0x18862458a4e8c1f) (w 0x1efa1cdc8b10735 0x18020c4cab10312 0x50c23f460180b2 0x5f43d5463188ba)) (q (w 0x21f20bec1b103da 0xbfe06e80e105fe 0xb42022c0450fb5 0x23aa168c41d0846) (w 0x13dc558839104e6 0x10760a580888723 0x1d7231cc7811551 0x1f5c2c7463b9042))) (q (q (w 0x51c55e4643855e 0x28ca322c9a311a2 0x262c4c2464d866a 0x443d6464f8fd2) (w 0x19ae0d884e08ca7 0x3da338c36b0699 0xad233bc70d1116 0x239233dc151042e)) (q (w 0x1c62341c88b12fa 0xcbc1ae423d847a 0x1a4c43d432f86be 0x180607686008d0f) (w 0x1a665ae85310b1d 0x183440587fd04f6 0x110c3d880fb0bb6 0x1a7655c89fc8d37)))) (q (q (q (w 0x24c234fc3f308dd 0x2512358c3670af2 0x109c00e46bb857a 0x10e0218010803b) (w 0xe5a364c1ad13e5 0x168c56f43978b5a 0x1f617c807c8d97 0x392367c44b16c9)) (q (w 0x16ac15840e5829a 0x1b4e0e8866a8563 0x2d3a36ac90b11b9 0x4c43ea46db870e) (w 0x1bae15c89d28dc3 0x183a1c6c5630719 0x1094168460f884e 0x1bbe0968ae485a3))) (q (q (w 0x233a37ac5a11651 0x167c49746f78b46 0xb7610a82dc8dfb 0x190a1cdc2bb0735) (w 0x16c42b846438b62 0x16c62d488628ae3 0x1bfa2d5c5ab0d51 0x4415746ff8b46)) (q (w 0x176430b82af8556 0x167c2b947018236 0x1c9e2d2818c8ae7 0xe6a395c5ad1649) (w 0x11d45a5439b857a 0x1640fc878688eb 0x1cd60e885088e5b 0x209a39bc14908f9))))) (q (q (q (q (w 0x167c39841cb8396 0x3ec3a247318e5e 0xd9c274893c8e7b 0xc2e1858b2e8e7f) (w 0x1b9658d89750dc9 0x1d0e19d885902f9 0x24c29588450a4d 0xe4a293c9ed09f2)) (q (w 0x1c03a47458356 0x11141de4757800a 0xffc1fc86b0877b 0x149e29389168d63) (w 0x57a3acc7a10f15 0x199438e476190e2 0x1dd60fd80ae8ec7 0x10e23bdc4430ea1))) (q (q (w 0xd9c3a64345868a 0x262228dc51f0a36 0x2b321e5c3cb0f02 0x2824389474d842a) (w 0x6fc2fb43dd87ba 0x42617581088efb 0x3de07b83950c89 0xe241c783990735)) (q (w 0xe6e4688a3b1106 0x12bc4f186370a3d 0xc0c24189148c6f 0x18f433a8349092e) (w 0xbe429284cc8907 0x1b1c356871485f3 0x2d5a266c7170de6 0x211a292c7ad0b8a)))) (q (q (q (w 0x272438346ad833a 0x1e2e150870a8f0f 0x1e6627b88ef12a1 0x4be385812f0d8d) (w 0x1c1a3d0c215152d 0xa3438547a782fa 0x6161b581848f53 0x125a35dc6bb1105)) (q (w 0xbdc27047af92b6 0x239217bc5290a56 0x106e20d84210ac2 0x5ce0bd81730931) (w 0x1e8a3dec7bd0559 0x215413e47d187e6 0x1ce03987068fab 0x245a3dcc7b9048d))) (q (q (w 0x26ba3ebc4f7124a 0x12b44b047db862e 0xeb407d843a8fbb 0x1f9e0fc8a1e8fbf) (w 0x132c26782fd0f95 0x132e02c86d685fb 0x138a36bc7e70bc9 0x2d4a18bc31712ae)) (q (w 0x1c1a038c00300e2 0x1454393406b80d6 0x562271c9e10f3e 0x1b4c52841598c4e) (w 0x90c04784aa8c4f 0x1aa446b88fd040a 0x6d2102c5a513c2 0x13e40e7852b1662)))))) (q (q (q (q (q (w 0x6d61be8a8b0626 0x20da0e7c7ff10c1 0x28544e545a58512 0x1542f18a6a8da7) (w 0x1b4c40989cb145a 0x1694401811f0282 0xa2c0aa41418b12 0xa245b041418282)) (q (w 0x6320aac2b5111e 0x204c03f852b09ce 0x1a4c4e584c7145a 0x16940aa81410516) (w 0x72c24d41418b12 0x72e0a3839a831b 0x144c28a84ed0cc1 0x131e0d886268737))) (q (q (w 0x221a276c8cb1395 0x1bea28ac47d1146 0xd9431445e3884a 0xfec45287a3087e) (w 0x189e3d686630dc6 0x18e2330c6cd08fd 0x5345518a8d01ca 0x23f4048843a81cb)) (q (w 0x18e63d6865701ea 0x422366c303117d 0x8541a941098bae 0x5021a9c4c302d6) (w 0x7c3d541418432 0xd9c2aa401f804a 0x130e45080e2804b 0x1202369c14f0fe5)))) (q (q (q (w 0x60c50b42f385e6 0x304138472782b6 0x13ec17b4271875e 0xd7c025883285ef) (w 0xebe37383fa8097 0x257c1a382490d51 0x7bc252835c8493 0x127c27043fb8a5a)) (q (w 0x53c382449f8a52 0x148e291849a894b 0x14ea355c2b90d55 0x16cc31182350756) (w 0x13d434686890d16 0x3c0e281790a26 0x78c0ee82e90072 0x19d42f285fd1486))) (q (q (w 0xc94466884f0b3a 0x16aa0eec485154a 0x187c54a42358802 0x10e427386590a56) (w 0xeae22587e101e2 0x25ea1a3c543068d 0x7c38344f58fde 0x16862d088d6803f)) (q (w 0x17f621f84411009 0x16b638b85ad0e21 0x1802239c5a908e5 0x1b1c38a8709033a) (w 0x184a2d4c7070de6 0x1c72311c011051a 0x167c38e425384a6 0xa1c00846598e36))))) (q (q (q (q (w 0x57c11188388d13 0x1536008854d0512 0x153413689f70021 0x153631180110d12) (w 0x188c344821f04a5 0x1536008854d056a 0x15742c382f90901 0x184a17cc011056a)) (q (w 0xa34008454d8a9a 0x188e30982530abb 0x10c38d859f1421 0x168c287459f8022) (w 0x1c242cf8711102e 0x6742a686230022 0x109c40b419d8e2a 0x44213804e8a1f))) (q (q (w 0x167e02186588a9b 0x422d1c1230c01 0x1c32287c5ad0a1e 0x74437986cf110a) (w 0x1c540af871d1236 0x2b640ce865904da 0x1c82300c24f0022 0x1c3c5bd83610caa)) (q (w 0x29d42b1852b095a 0x2e2c394848f15f6 0x9b40af81d10e62 0x4412786010e62) (w 0x167c00882b515b2 0x264c15a41d195b2 0x4456c859f03a2 0x74632c8a3f0cb2)))) (q (q (q (w 0x1bca2cfc38706b5 0xa1c14c87090b46 0x89c0f986c7043e 0x1534008819d03a2) (w 0xbd41c18af4833b 0x1f4c00841d1899e 0x7f414685a8844f 0x75400887170d8e)) (q (w 0x6745b74383833a 0x261455f8514899f 0x48c1c1451582a2 0x1bcc28a86c7020a) (w 0x44150819d0b5a 0x4160ce8253099e 0x13f4443859908f9 0x122c4c2864f0126))) (q (q (w 0x94c08285610abe 0x23ac13388c48127 0x2d9c3e5889305f2 0x14bc2b0848b0022) (w 0x16044dc419d9716 0x4140498aa1033a 0x2ac1d980988127 0x26607680bb046e)) (q (w 0x58a055c23304f5 0x168c0cd81950132 0x1b1c0fe81e10e12 0x28fc38c81d5113a) (w 0x105c2af87190156 0x176c2ee85df0c1a 0x15743848b0701da 0x1c5c12986f3113a))))))) (q (q (q (q (q (q (w 0x5240a8811f03aa 0x1b7404980430022 0x4204cc6590127 0x2dba0cac0990536) (w 0x2a0c008419b8126 0x6560498659032a 0x24c008897116dd 0x67604c8195020a)) (q (w 0x271c3cc828d0c41 0x65404c819d0336 0x4140ea80110126 0x1fbc1e285ae8127) (w 0x24c0a784f71456 0x19640828b6f0022 0x6440e80e08133 0x20417d8031000a))) (q (q (w 0x1bec23e8481103e 0x9bc212814f083e 0x6600880930132 0x109c56c40938b5a) (w 0x205c00880190126 0x14f42cd40198032 0x60c2ca8a928127 0x64c0f589d913da)) (q (w 0x16b438480ed0aa6 0x109c14d815f051a 0x64383829f1212 0x15402788690022) (w 0x26600882a10de6 0x1b7202dc05b165d 0x16b438485e3135a 0x1c3c04c81ed0326)))) (q (q (q (w 0x109c14682a10ac6 0xa7c027829b02be 0x26600880190e0e 0x1c1c04c8211044d) (w 0x2204cc0110032 0x6dc0f58ad30d66 0xa3414f80190e0e 0x2dba070c0990022)) (q (w 0x1272082c54d1086 0x2ac0b085bb059a 0x1c640f5808b08da 0x16c386855f01c2) (w 0x1834339863d0e26 0x176c2ee85df1392 0xf540c981a10332 0x41436e86151232))) (q (q (w 0x2dbc28a86c701da 0x143c53d854d0e2e 0x57c37981710422 0xa7c00c87070e2a) (w 0x264008829b0542 0x266008828d0e12 0x2232070c15515f5 0x26412941058666)) (q (w 0x242425f839282ab 0x2b620b8c2b516ce 0x10c0b841958132 0x643838219032a) (w 0x264129804f0022 0xad40e4890882e3 0x4410c8171009e 0x2b62008c0190e0e))))) (q (q (q (q (w 0x2640aa80110086 0x93c13a4011809e 0x9340be87608033 0x116416a40438362) (w 0x229c3578912809f 0x266008879b11ae 0x17820aac2470e0d 0x1c1a0b8c01100ca)) (q (w 0x4435441958e9a 0x67600889f08337 0x1540d8c0111051 0x7ae0e284f08393) (w 0x89e0088af10a49 0x2962123c0f504e1 0x14bc2464253841e 0x9c629f871884cf))) (q (q (w 0x11ba11fc52f047d 0x442bd42758022 0xa7e008857484f7 0x1462166c0110aed) (w 0x442c542d58022 0xe0e008859085f3 0x11c21e2c0110b19 0x4428f446f8022)) (q (w 0x122e297848a88e3 0x2292246c0110b91 0x4434244bf8022 0x13c60088668899f) (w 0x12ea27ec0110f35 0x442f244bb8022 0x145600886bc8a1f 0x1eb228cc0111199)))) (q (q (q (w 0x442ce451f8022 0x14fe00888d88a7b 0x24422a6c01111f9 0x4436045538022) (w 0x157e29788a88abb 0x1e8a2bac52f12f5 0x14bc25845778022 0x29629780a48963)) (q (w 0x1e922bdc01112c9 0x444a6458b8022 0x164600889ee8b1b 0x1e7a2cac0110d6d) (w 0x4446b459b8022 0x168e0088a7c8b3b 0xf5a269c01109a5 0x4419043d78022))) (q (q (w 0x16a600888468643 0x153a2d6c0110ddd 0x14bc54f454f8022 0x176e0088a7e8b93) (w 0x11d22efc01115d1 0x4437044758a5e 0x178e00888a68bc3 0x1b8a214c52f0851)) (q (w 0x4450f45e58022 0x185600889228c03 0xab2057c011015d 0x14bc2ad42ad8022) (w 0x12ae00884aa8ab7 0x642310c011159d 0x442c141918022 0x156600885588b07)))))) (q (q (q (q (q (w 0x2b6a0e3c011038d 0x4455246238022 0x8b6008822c8c9f 0x1a7a1dec0110779) (w 0x442ab46558022 0x19660088af28aaf 0xb42334c52f1111 0x4418542d18a5e)) (q (w 0x1a16008872c8617 0x1a52344c01113bd 0x44292468b8022 0x1a5600887588a4b) (w 0x61231bc0110c6d 0x4428d41858022 0x1a7e0088b128a37 0x1ab2354c0110dad))) (q (q (w 0x443ba46ad8022 0x138e00884e28d67 0x189a35bc0110fa9 0x1ee438c46278022) (w 0x1b0600887e68d7b 0x1ef2367c52f1281 0x4431c46d78022 0x1b86008899c8c73)) (q (w 0x1f42124c0110491 0x440ee46e38022 0x4600883aa83bb 0x1c621d5c52f09e9) (w 0x121452a40938126 0x14be39c873309eb 0x1d9a070c21901c1 0xb5c28f46e78de2)))) (q (q (q (w 0x134c13e42d78896 0x2a1a13ec0f10896 0x1d2c269c53d090a 0x8b439046ef8e92) (w 0x1c54116870c8df7 0x1c662578a428e0b 0x32a390c0551081 0x3c430a40cb86e6)) (q (w 0x1c4409384be8e5b 0x1c6c536871d16e6 0x1cc637983ed087a 0x1b743888139097d) (w 0x1cc409cc4190822 0x1cc637983ed087a 0x1bcc1f6843d0271 0xfb421e84be8273))) (q (q (w 0x1ea23accb730e22 0x1c443ac87758276 0x29b438e475996e6 0x10f409c871b0eb2) (w 0x8642d241398de6 0x1c7438a83470e2e 0x139c1e245a5895a 0x1e6610c85290eb3)) (q (w 0x131c2458a771395 0xa7c25685a50f32 0x298c27e86a50d5e 0x1c6c1f6828d0e3a) (w 0x70c20987108b4b 0x1bcc1f6879d0dee 0x111425f47998e36 0x1c443cfc3ed0f37))))) (q (q (q (q (w 0x1c2c37981250826 0x70c2d547a38b4a 0x169438581250f46 0x1bca2d2c6f30e36) (w 0x1c4420c86e50f3e 0x16962d285ab8822 0x1c2a372c3ed097d 0x4d409b86c71146)) (q (w 0x228c44e8622826b 0x1c5c1d5871c8f47 0x1c1c1f6861b0f32 0x1c4c2d5871b0b4a) (w 0x1b7409a840f0ad2 0x1bcc09c88830826 0xeac3d1870a8757 0x220c20986dd026a))) (q (q (w 0xeae2d281390de6 0x1c6c379845114d9 0x103411a461b9422 0x1c5a3d1c70b0e36) (w 0x1e8c2ba87a595c6 0x1c2c09d87990e3a 0x16ac1d587110c36 0x1bcc09c85a50e0e)) (q (w 0x1bcc09d879e8273 0x100409a819a8757 0x104422c84130dba 0x1bcc15583ab0e22) (w 0x4ec0cd44598e3a 0x102c20687110802 0x4ee37982ab1106 0x104c36e81370f31)))) (q (q (q (w 0x11641d587110822 0x4d209bc6f30276 0x1b7444186f30e62 0x96c1e141358826) (w 0x1e741e2829f08a6 0x1bcc1f68a6314da 0x13f435786a50e36 0x4ec23a871c8277)) (q (w 0x1024064847f0e2e 0x1cc420884130dba 0x11b40c9864e8193 0xc0c18989b10e2a) (w 0x15a4197835b05b6 0x1c345838055113a 0x228c0648479086e 0x147c2e281350e62))) (q (q (w 0x4e438486f31106 0x10aa064c1370e16 0x1cac38b41358572 0x11140938274826f) (w 0x32438884fd0cba 0x1c22064c6f307da 0x27fc39684bf0eea 0x32438786f307da)) (q (w 0x4ee1e686c68273 0xccc0c283570e19 0x157c38b84e70672 0xf343f786c70852) (w 0x1a4421284231142 0x192c4c082c109fa 0x1c4438783ed0a3e 0x25fc37480c90272)))))))))) (q (q (q (q (q (q (w 0x1c3c1f6851f0c96 0xb4421741858192 0x1c2407886e90fe2 0x25fc0c2870b051a) (w 0xfb428f864b0cae 0x1c44064870f0de6 0x53c37440f18272 0x192c1f6897e8273)) (q (w 0x616064870f0a3e 0xfb438881270ded 0x1ba212dc71d0de6 0x3c40c2825b084a) (w 0x2ccc37940c98192 0x1c6c0c2c4fd0d5e 0x326078871d0192 0xec4079805f0239))) (q (q (w 0xba416483a7100a 0x192c2e2855707be 0x1a2455540f18a3e 0x8cc13186090c0e) (w 0xf6c16385390b1a 0x1c3438480f113a2 0x147c15586d30516 0x5ec28a88310d5e)) (q (w 0x150c27e86a5053e 0x1c3c06683ed0f3a 0x32421189a30826 0x121a078c8a1063e) (w 0x17a42d980f3167e 0x16ec27784ba81e7 0x3ce1e280f30cf2 0x18ac24383470975)))) (q (q (q (w 0x3cc11c86030c4a 0xba429c858d0922 0x145441886af07b6 0xa7c0bd850f0b8e) (w 0x9642a184fd0d4a 0x30406183ed0f3a 0x4764c0870e81e7 0x1c2c08e80f312fd)) (q (w 0x192c209870f01e2 0x46a078c3ed0a3e 0x2274288812900f6 0x263c10887170d8e) (w 0x246c1e282b5043e 0x1b7420081490532 0x1abc2e2829f01e2 0x147c12a85cf0d4a))) (q (q (w 0x15b42a1879d09fa 0x25fa03dc0c907da 0x1ba4078c51f0c96 0x104421280f38e1e) (w 0x1ee1f6807b0e36 0x25a41ac83151065 0xb0402a8b591316 0x221c1f685570362)) (q (w 0x1c3c06484210c8a 0x1ba436381290822 0x32420884210c8a 0xfb4079411d8dba) (w 0x52411a870a81e7 0x1c6c22e847508fe 0x72c3638129023a 0x32403d871d01e6))))) (q (q (q (q (w 0x18fc50240f38dba 0x200438a8b5906c2 0xf343f986310a3e 0x1174079814305a2) (w 0x1ee064807b0e3a 0x1c2c0998997097d 0x1c4406483ed0516 0xe452440f380f6)) (q (w 0x16cc07c8119023b 0x196c25f82e50bfa 0x171407880c10186 0x1c1a11ac51f0cae) (w 0x1b94388425b94ca 0x1072131c43d00f6 0xa6448d898f005e 0x1b7438586c70226))) (q (q (w 0x98c09681330262 0x1e0403d87110192 0xa844ac871c8227 0x13f4357871b0192) (w 0x87c15a42638e16 0x13bc119815884eb 0xf0c3cb8347096e 0xa641e282750e2e)) (q (w 0x113414f825502f6 0x1c74531879d089e 0xfb438582630542 0x1c6c03d87110192) (w 0x20c427e86af0d4a 0x145c15741598a2a 0x5ee27e86170e2e 0x1a7a065c0cb055d)))) (q (q (q (w 0x1aac20641998332 0xb944c0870f0ad2 0x1c540cc85c10c52 0x1c74065871710ca) (w 0x9742a085450a86 0x9ec14f840104b2 0x1a9430b871b0e12 0xd84155851f0c96)) (q (w 0xfb435384bf0652 0x1c4409984fd0cba 0x21dc15740cb80f6 0xd8406584ad02f6) (w 0x19740ac81330d4e 0x1c441f684fd0c2e 0x44c079870900f6 0x44e4ea87128197))) (q (q (w 0x49c091813b0e21 0xf345b4878a8267 0x4ec09986f28277 0x4cc4df86dc8267) (w 0x4ec095878a8277 0x4ba099c1330dba 0x1bca09dc1330542 0x4cc363813b0246)) (q (w 0x4ee44787608267 0x1b743888aa30d8d 0x1bcc09081270246 0x564099846482b3) (w 0x2043e280e682f7 0x9bc2b24081843a 0xe3c1e8808114f2 0x47c20987550902)))))) (q (q (w 0x20621e81330e3a 0xb1c38d84af0905 0x1c544ea87131716 0x3bc16b853d0c2a) (w 0xe241cc870d0e2e 0x10f4099871d06c2 0x48c36380810e1e 0x56424081210dba)) (w 0x206379811f02f6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(8,596749967690192573756363505693),(12,136352328261800),(14,1139547611097399374),(15,1058448726903808046),(18,4612194978516896579613),(19,846849518089030855946956030024),(31,586846450401634976841080094856),(33,1058448728514576526),(34,14027415695),(35,62266173752290751940788358),(36,121509860958363),(37,1053956125547126926),(38,15717511525130361974661126),(39,76473192207307015183794383),(41,1558357079218642970),(45,12322934004626561294353),(52,1085463728873414795),(53,79724190687278),(56,1035941726299480203),(57,113809051148334),(61,15101272179),(62,128658498511049),(64,118760209088545),(65,435806883542358030672054009992),(73,9335115480016474161266),(74,28110587807869520008265734),(76,563013181514407962),(77,534854176828936409132123234440),(80,85772310077578),(82,121510196109427),(85,1414193508872790042),(87,35737886392352),(88,65289853400915678338375816),(90,65289853400927223210492040),(91,16980074664),(98,3172948079714691530758),(99,118207768879242),(100,14563901555),(101,136354005778547),(104,13577312604388663763017),(105,4381495706021261461097490666356870),(111,4482848325663525781442146834940040),(112,76171219020313594237935776),(114,1085491219147202705),(120,63227824889878),(121,14564155507),(123,1121520013012082833),(130,8892398120348642025670),(132,8701381527835383237541511267852314),(137,933990),(142,12765664860794658086923),(151,12886081569),(153,2072609),(154,1117015867454496920),(155,1080917242789093408),(156,1013427576855863319),(157,7121235942204847161486),(158,1441218407722131481),(160,72846414716920335800066173),(170,1058448728715903022),(172,14765228065),(177,31131758528153741401669642),(180,1085463728806281351),(184,43433863675930),(185,1612345298024603689),(186,1324116017894711302),(189,15033663521),(190,1058448728514699406),(191,1013416031379914897),(194,85770296565875),(196,1139543212648169641),(197,101716906573961),(198,614091105863399060789456642216),(200,36574175408367542557081632),(202,1121528812326428718),(205,4362534944),(206,43433863675926),(209,17531121683048928624328710),(216,2147663886),(218,8892389103253648261258),(219,70730646913613845308473515),(220,1932092074401251350),(221,96768433111086),(225,136349642924089),(227,563013182521270351),(228,9596829718),(229,123709487816849),(231,1058452027854938254),(232,74962293200720958181728424),(233,138554573168781),(238,2515303550009019421672902249234470),(245,33853944816841031007215656),(248,93469629595694),(258,37782879758955349073412113),(261,33851841631294956146851856),(271,132504104632497),(274,9187577554574280851624),(275,113262181089312),(276,9187577554574280925337),(277,265735469906739222),(278,59380809195562),(282,36574249231377033937346592),(285,34456304550111119189278738),(286,842266599142613106),(287,98968060182643),(291,12766687287315572318227),(292,123617277250579846629040160),(293,15385107005820423782420),(294,102816485294234),(297,1085496714558021798),(301,7453326847636038066222),(307,15705333875),(308,369335855334293518),(309,869290946692645017),(312,15235178610),(313,1085497266461343889),(316,1414189110826254383),(317,1693419987324829752),(318,114860719424487788259008541),(329,12550733981),(335,1693419988130267224),(337,8892389095555858817184),(342,175926222979101),(343,175926222913568),(344,11806461178465904492561),(345,1288072926284922897),(347,216059672625224),(353,175926222979104),(358,1693419988130267192),(361,626470506329972302883050610859),(362,1657386792527921232),(363,563008782595235866),(364,2515296122368783587787465577086982),(366,72846304045474638944657577),(376,132506251927705),(377,8302030243050049241230),(379,72846451641924333956604074),(380,1711436585663037532),(382,74961998034796980729086112),(383,66800678634040638034854036),(384,8892123369431062618246),(386,3099408829990284967942),(389,4169428079254035374094),(395,1062978718636040331),(396,1085494517749383337),(400,53331481591834),(405,1058448728581586990),(413,8670987641421523443850),(416,13577884615423382650984),(418,12765561274708250542095),(419,563016481593237611),(425,8892371099300633370793),(439,1747449987371507729),(442,3408064),(445,1121528812326690992),(447,116562259992721),(449,208915598770268),(450,3547423),(454,8892384605152250298575),(456,9335137998015013716113),(457,1035924683063902376),(459,12987016787981905428497),(461,20771641892937597656682705808196436000),(466,3210107309380807507974),(468,4243124979158011674630),(471,29319734988387194905903110),(472,34759827421229969580310534),(474,2454453841690544221455374980022290),(476,106114214731921),(478,53330273632285),(480,2434178864865358158090130040651828),(482,208915598835820),(483,527418073891008798754985894024),(484,101716571013289),(485,1085495068377948360),(486,139103321661585),(491,436899747228770336),(494,12618608887587232473170),(497,1040445325121503367),(506,7895909108658951888924),(509,8892267506061763010702),(512,136352327991353),(515,36271058496239748084465688),(517,136903762043084),(518,119311441690777),(522,136903761952921),(523,3481903),(525,9187537018329411272911),(526,62871263855890825760309384),(527,1121502421899804825),(531,139104932995265),(532,9335169526510873321587),(535,12766200854577230307354),(539,10552551026191699140667),(547,70730646945142892467445960),(548,995409880751382726),(559,139103053611165),(561,138553499295945),(563,1585329197751664657),(566,128658296430691),(567,1585320401323032608),(568,1657386792259289136),(569,12987052816778656350240),(581,15436898419),(582,563009333223899210),(589,1049465168827113642),(591,72846488553457116522037415),(593,1049465718582927530),(594,1013424279059439769),(597,32340942624701201153998866),(600,842269347921617011),(604,11806479223652350337056),(605,931039717331005828323848421448),(606,297139463225581012236298698758),(607,53332488683552),(608,1837521980254511180),(609,68009604453651418717520008),(611,9298240006267967332527),(613,1080943082922696719),(614,1080992563899531343),(615,3579064711049474424854),(617,517973337956999210),(622,2951834876848168452113),(625,4612194978517769265184),(630,869297544768987281),(632,391858252860178502),(633,37480722275694266527842348),(634,13355960682153647923242),(638,413),(640,13873068562588591915064),(642,9187564032779745624237),(643,9335151511563212128460),(645,1139534415279661201),(647,432),(650,420),(652,416),(653,7464550728467797728579036809797680),(654,15032655889),(655,428),(656,8892344074404871397580),(657,8892398124748231794858),(658,113259361599514),(659,9335137998015013961908),(663,896338109278166472930401714218),(670,424),(671,32438948806682),(678,2147696662),(679,307045703955184262902547415072),(680,921139219441970303187357958226),(681,114860719424487788795879453),(682,563003285104230429),(683,48384350666774),(684,463919145969901590),(685,76473708761182572816007283),(686,517970587902730319),(691,1859799),(693,136354878636147),(695,111830102944390724457275474),(696,4612231007314788229152),(697,563016481593196636),(698,9335169526510537777267),(699,53332220182560),(700,61147003124512628533347499552801423432),(701,50582501416989),(702,9335137998013403193519),(705,14316114619604186431505),(706,1058448727910498350),(709,517972787932479526),(710,63779392733266),(711,208915598835809),(712,13577312602188029493265),(713,846777586449307411857102946310),(714,4362469408),(715,1135039063265132714),(717,53332488618016),(718,3959832602),(719,1085491219147604110),(720,563012079788113946),(721,43435675926542),(723,1751941487941246982),(724,3959767066),(726,6510272537),(727,1139543211977146528),(728,61149599567608196705159238151102537776),(729,213856219643910),(730,9335174032310597853400),(731,216055242899462),(732,23575750664013640577925126),(734,222652312666118),(735,224851335921670),(737,28723617905),(738,3514655),(739,3547451),(740,9298276029012974133344),(742,1085494515534741673),(744,1085497267669303441),(745,1540340481685913687),(747,3514653),(748,3383583),(749,3959685134),(751,3959685142),(752,436899746691629073),(753,6174687258),(754,1585320400450592800),(755,216057524879400),(757,3187015),(758,3579082729848245190685),(761,25390246441290881143463942),(762,3186987),(763,32038452888361113923944458),(764,164378196393990),(765,132503232192558),(766,213311766110280),(767,32039633624114613744893962),(768,238048629882912),(770,3219787),(773,3383611),(774,3416379),(775,9335174030111171772494),(776,414371851608080413),(777,128655343083563),(778,63228093325338),(782,1058448728581857446),(783,3547457),(784,1441231049958219808),(785,2147721230),(787,1837521979582971929),(788,224306009833544),(791,30830486416546749686562822),(793,68725987016736),(794,32039412254177976394006534),(795,299615645461887276137289482254),(796,4966318099),(797,8634112177563386011744),(798,3481935),(799,3514703),(801,4612208489314839298080),(803,3449175),(804,544988887400448032),(805,3514711),(806,111611974221965),(807,58830449360938),(808,1085497268139204777),(809,3506368),(810,12987052816778924843040),(811,3514715),(812,563003285574213664),(813,544988887132012576),(815,3121505),(816,1085491219214500000),(817,3514721),(818,68725986951200),(820,842266599142604915),(821,1062978719843836079),(823,195164521971718),(824,12322933991431280402446),(825,3449191),(826,3481959),(827,9187491975182486315086),(829,1013416031379906705),(831,198463056855046),(832,3416427),(833,581901340000755290431814746247),(834,292759816450031633),(835,114857251031295008038592619),(836,1711436585663029293),(837,3579064711049474424846),(838,37480832969660159670714408),(839,623996742093032377856596467912),(841,138553498763357),(842,74962256181087482048905248),(843,8053899350),(844,940939006552489660063970451507),(845,4612203985714809143310),(846,8892344070006086434985),(847,483370),(848,205060126621702),(849,172627285393437),(852,35737282281489),(853,9335169526511208890573),(854,58827831894042),(856,500954132654754361014874962027194406789152),(857,508942495779250208),(859,4612208486565657526298),(860,3383643),(861,8892389116998886039767),(862,71031291772857637833588850),(863,1053956675907190982),(864,1950094375933706257),(865,9298244509316563935374),(866,123155772473377),(868,1085496717980688557),(869,1585335794821431328),(870,1558357079889813530),(871,116010557792371),(873,1013430876330533017),(874,8486466158589753491595),(875,2398342472749400956954),(876,10552672603039532548143),(877,74962293205220159091564751),(880,2398342468351354470426),(881,544988887064903712),(883,9298276029012705771609),(884,14362542103),(885,1117025214175879373),(886,3947895998188370526225),(887,70730646877534465519370282),(888,9298275989428407902297),(890,563013732679901276),(891,563003285641101341),(893,7600896287279835201578),(894,37783396492990289057349664),(895,3925385792954751072662623437688258224564846598),(896,292760366205812750),(898,128656685760554),(908,108203325485551235583762470),(912,113812741693455),(913,9150593984536695742522),(914,2140056527769685803014),(915,8634125667475641458857),(917,508960090113040416),(922,138554371817676),(923,1013430876934512797),(926,235849203761166),(927,37783101309056311812685853),(929,8670987641421523443881),(930,8671005639326553186472),(931,1085495067438088337),(934,1121528812326477993),(937,1504245711217672239),(938,1761394),(939,113259563843727),(940,208923115102324),(941,933974),(945,138544975314976),(957,1135020362305347662),(958,32038452901873012317683722),(960,14832836817),(961,1053956125748215946),(962,1360149213027319825),(963,1040428282355720238),(964,13208413754460270542886),(966,157234122457110),(967,86447346525242053827764246),(968,1058459725644046478),(969,3449209),(970,123157785346075),(973,53332219789341),(976,9335137998015349252265),(978,131945757794336),(979,1058448728111824942),(981,1058448728514674830),(983,7261360160768925175141195976376392),(984,157234122457102),(985,1013431426757140633),(986,123158188392481),(987,1020099166546597742856454406176),(989,1013423728900579470),(991,1139543212648366288),(992,1139543212648317130),(993,105561438289947),(994,106115288629401),(995,1013424278857842841),(996,842269349062525062),(997,1085491219751624864),(998,106115288506521),(999,1085491219751575712),(1001,16980123816),(1003,9335137998015014084814),(1004,102814874558598),(1005,1058459725174530187),(1006,1612416773058781282),(1007,1558308698827866171),(1009,1630361895557636173),(1010,3099395317540793450536),(1012,1139534415280070816),(1013,1040449725382910154),(1015,139103322218696),(1016,1139534414675976345),(1017,1013430876330262681),(1018,117658147283078),(1019,4243147501553120968726),(1020,3247018808625516986390),(1021,136354475982937),(1022,3416445),(1024,1013397887357255758),(1026,213310893555784),(1029,3416411),(1030,968388282987126926),(1031,123158188490785),(1041,123155772080155),(1046,1135039063399211180),(1047,1414258938337419290),(1048,3449203),(1049,1053956125546889354),(1050,132502963200105),(1051,9298244509318241452204),(1053,224855966539786),(1054,623996742093032377854448730280),(1055,4612208486566060294176),(1057,2039894),(1060,995412079573213371),(1061,1918659564040838266886),(1062,32340684347767820887670790),(1064,138550948733084),(1065,132505379938511),(1067,129207784136843),(1068,129207784038539),(1070,1139543212648317098),(1075,6510288921),(1076,2040035),(1077,7933045819780329840787),(1078,3481963),(1079,1139540462862172328),(1081,96218677321870),(1082,1085497268072218825),(1084,1085491220020134095),(1085,1711436585461702748),(1087,1085485721589465289),(1088,9150670557827942711496),(1089,123709622509772),(1091,136904298930380),(1093,123709286916303),(1099,1135030814645682332),(1100,792727003308638254),(1101,9664061455),(1102,11678121999),(1104,123709622419609),(1105,1013430876196315281),(1109,68725986967626),(1110,15090724729618744590346),(1111,1441220604597829664),(1113,9298244509318241820880),(1114,13356005721448725102666),(1116,1558304301452484637),(1117,1288061931168702486),(1118,1558384025240453276),(1119,1558314197057093658),(1120,114363102093451),(1121,1139539913509298381),(1124,12987052816778052313120),(1129,869291496448458889),(1133,114363102478471),(1134,8486466158589753508040),(1135,130307229155533),(1136,13208413754460270772294),(1138,71032878418060948539039944),(1139,190221686227003),(1145,123709354016928),(1146,157236001480729),(1148,1288072926284955665),(1152,132506721845329),(1153,8389558369),(1162,9298240006267967611082),(1165,12953387165),(1166,111225787599529900205940815),(1168,76473745650166570851860680),(1171,1085497266998477000),(1174,1504253408134668358),(1176,12987016787981905813536),(1179,12618036865563303231567),(1180,1085491220020125856),(1181,1085473625417687185),(1183,1139544862318362829),(1185,13651108587333000814642),(1188,284744042610167870445854998534),(1189,17531343052985563827470346),(1193,101716571029674),(1194,8486479672687237652682),(1196,1711436585998639196),(1198,25995004526041467670028294),(1201,121510599155912),(1203,9298244509318241714379),(1206,1139543212648243404),(1209,32039633624114613744893979),(1211,1013430876330262673),(1212,13355924648406880313355),(1216,1540294300385599558),(1217,136353804386393),(1219,6510092344),(1223,106114953126033),(1226,96768164479022),(1227,12550152285),(1228,114859759342597481028821024),(1229,1747432393037717551),(1231,129205167022126),(1232,27179311110),(1233,123709890822301),(1234,1819489987075645487),(1235,792729753027223687),(1236,1085463728873414798),(1237,113809185431598),(1240,1035924132972314758),(1241,32039412254177976394047494),(1242,896312544523829383),(1243,79172421034033),(1245,1085463728604979342),(1249,28723388481),(1250,8597119600884155211944),(1253,12953542824),(1254,12987070839973862440977),(1255,1504315530608721934),(1256,1932107467966832710),(1258,1892466),(1259,157232310493198),(1261,968388282986668167),(1262,1085481323207401670),(1264,68723839205408),(1266,1013431426220679325),(1267,1013428677307007133),(1269,1049465171377447046),(1270,129207784546474),(1274,76170628643448889009602715),(1276,106114751766574),(1277,138548934877277),(1280,1139543212648366256),(1282,1504261104783187982),(1283,16912228445),(1285,138553297805468),(1286,1121502421430042769),(1287,623994626140594960057253593254),(1289,1085496717980590253),(1290,9298280541963685331113),(1292,1053944579802652841),(1293,299607483810517188459437834246),(1294,1378133375638200343),(1296,1139543212648267957),(1297,1085491220020134100),(1299,1558304301116940314),(1300,1013423729169260689),(1302,128104850071694),(1303,138546049294443),(1304,131955220553809),(1306,129758144315435),(1307,12483526683),(1308,8302025744398761451680),(1309,1013428127618662560),(1310,13824811023),(1312,1049437680969285774),(1313,13208386729564038815782),(1315,130305752514731),(1316,1558308698827866138),(1318,515045625596326952285665640474),(1319,9335137998015013798062),(1321,1558304300445851674),(1322,1630361895557521450),(1323,1035945026109628550),(1326,927826745054322822),(1327,72846488553454369823391887),(1328,1013431426757615773),(1329,136347831410803),(1331,69521536640073127620591777),(1332,13872496542763753201720),(1334,68727597850716),(1335,1288055334098911249),(1337,1040437628540108969),(1341,1013416030842986649),(1344,1824026575072108616),(1346,1837537373954220104),(1348,1139539912234213546),(1349,1085496716705767594),(1350,1013428677307007121),(1351,123705595469969),(1352,74961702814824861019668632),(1355,9335137998015349260457),(1357,1013430876934668495),(1358,9187577559522083152025),(1360,1121528813467697312),(1363,891425031574052344718489354278),(1367,222654258888719),(1368,1139543212648169648),(1369,1085495068646301872),(1371,1288142755608256544),(1376,138544975380512),(1377,1135043453593067613),(1379,932341891634348167),(1380,1121524412400894064),(1381,3288653839),(1384,119305401016352),(1386,11610996782),(1387,932341341542989959),(1390,1558314198265159709),(1392,1121528812259319953),(1393,62126769430560),(1395,307042983687456023622700843014),(1397,562985691509022752),(1399,10470252679),(1400,1523739),(1402,74962293200719307437891782),(1403,12322843919989092868110),(1404,563016480384884768),(1405,1135039612953886896),(1406,1139534415280079048),(1407,34457559077345613054541847),(1409,132503030800430),(1410,190222692925451),(1411,1288061931168702478),(1412,265735469906739214),(1413,10552672619530864033806),(1414,1085473625417654417),(1415,10552465453942837608470),(1418,1288131758478589966),(1423,9298086840441269624910),(1424,76171181775491893016797263),(1425,1121502421430018193),(1429,157232109068302),(1432,71335294263840300300902575),(1433,1711436585998639133),(1434,8892344067806324850833),(1435,106114617417881),(1436,13208765039629923311714),(1441,1085481321395208337),(1442,96768432914478),(1446,8670983143871089336523),(1448,9335065932723656450247),(1452,13825605647),(1455,414376249654509590),(1457,1504246261309030447),(1460,15032918049),(1461,1013428676904624273),(1464,21072666674),(1466,1277979),(1469,596757829582516449792287637680),(1475,132504104607790),(1477,2039922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573906,get4 s2573906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c244178a350b51 0x258c33d870709da 0x3bc450833d1416 0x564040850f0b8e) (w 0x48436e81230d8e 0x666099817b0de6 0x36406d898f01bd 0xcfc0cc826501ae)) (q (w 0x1b7436380811142 0x5640bd81210246 0xbfa040c6f3023e 0x1c2a06bc2bd07a2) (w 0x2063798081024a 0x2da438583b91235 0x44a06cc081151e 0x7f4387871b0c6e))) (q (q (w 0x104c212870d06c2 0x1b4c23f871700f6 0x227438882f108fa 0x246c13587070262) (w 0x3643638081023e 0x4ba06dc0d9025e 0x1f3407340df81b2 0x47c1cf80e785f6)) (q (w 0x1e0406c80df0102 0xe72090c0db066e 0x47c09082f101ce 0x1e0406f80d90102) (w 0x1472073c0db066e 0xe82090c11f0f96 0x48419b813308c6 0x39c4f286c70f02)))) (q (q (q (w 0x39e06d80d90102 0x39c28e845b0949 0x1b1c04080db01be 0x44423e40db81b2) (w 0x4c438880db023e 0x37e06c86c70102 0x104c387830b0225 0x1c5c5ac80df00f6)) (q (w 0x1b1c098871105e2 0x37e386808101b2 0x2cc445811f08fd 0x39e06f808101b6) (w 0x222c07387c71345 0x20406d80b3023e 0x364363851d01be 0x5fc14e818a8167))) (q (q (w 0x1b74040812b0e16 0x4ac38540d98166 0x1ba42ac811281b7 0x1c3403d83ed0166) (w 0x2040e5870f0712 0x1c2439e851e81bf 0x2cc04086e90516 0x14402a888301b6)) (q (w 0x36406f8089010e 0x2cc36e8081023e 0x1444c780da80a3 0x1b72028c0b30dba) (w 0x1b1a043c0b30256 0x1b7402880d98252 0xe5406c40518166 0x47c23e84811346))))) (q (q (q (q (w 0x14405986dd0102 0x144096871080a3 0x1c2a028c0b30dba 0x14404080870532) (w 0x1c2c20082c280a3 0x2fc3c687090516 0xdea040c051019a 0x171404040878436)) (q (w 0x1b7427e851f0c2e 0x51c07b8a8f0e1e 0x1ba42ef40818396 0x1c441940b380a2) (w 0x22741f089d50582 0x3c40d8864b00aa 0xa4a05fc0510a3e 0x6c402a889d02fa))) (q (q (w 0x2cc38480bf00a2 0x260c38780810dd2 0x52451c8736817f 0x116c1c08a3a819b) (w 0x3360a480cd1346 0x2ba06cc07b0ea9 0x36443c87170412 0x1202057c6c700a2)) (q (w 0x268c5308381021e 0x3343858401015e 0x1ba2057c081017e 0x1ba40d840bf8ad2) (w 0x19dc02d8842819b 0x20423e86c708ae 0xad202dc71700f6 0xd0c2c8834103e6)))) (q (q (q (w 0x1c3203cc0790e2e 0x12bc348807913ce 0x13f43528a6904aa 0x20436340798e2e) (w 0x16c38d8a6300f2 0x1c5c2e1863f00f6 0x824157405b8e26 0x51c38580798d8e)) (q (w 0x13f430b805b0292 0x16e38b80510e3a 0x36e38582090b29 0x117428587370d8e) (w 0x1ec028871700b6 0xd34162830480b7 0x288c1b083bb0696 0x2f405d863f08f6))) (q (q (w 0x1c345ac81b10a3e 0x43c36e805110f2 0x204389807b0286 0x1f3c4d140df80b6) (w 0x1ec02d80df08fa 0xacc17880be80b7 0x16c02880810d8e 0x37e28f85c50e1a)) (q (w 0x14d429d82450e49 0x10cc4d0866d090e 0xd2c04680f90026 0x23e433885db140a) (w 0x1443638b590566 0x147c31f85c50e1a 0x1b1c1b585151062 0x37c38b80810e1a)))))) (q (q (q (q (q (w 0x2ba06fc05b091e 0x11f4073c1430ac2 0xe044d1805b00f6 0x39c240410f81be) (w 0x37c087805b00f6 0x279a06fcb8b00b7 0x39e0a187f30f66 0x37e06f80af815e)) (q (w 0x1443d8808116b1 0x147a06fc0df0e12 0x37e06f810f8b8a 0x4462ec86170585) (w 0x37c028828b01b5 0x20417887170d8e 0x2d643aa80cc81b7 0x16c0408051015e))) (q (q (w 0x20602d8b8b01b6 0x3360ad81a90725 0x36e09280ef02e1 0x12ea06fc5db0e11) (w 0x16b438741138cfa 0x1c4420a86dd0816 0xeb4013412180f6 0x48e2b4870e804f)) (q (w 0x1c6c5408a630225 0x17f42f580268227 0x4962d985fc804f 0x18cc38e82a10191) (w 0x1441f6807b0e22 0x4ae11a89808253 0x1c3c206813d0db9 0x1c6c094870b0256)))) (q (q (q (w 0x13f409086470c2e 0x1c4402883ed0a2a 0x3f42ce412180f6 0x1743d840fd846e) (w 0xb9440280fd0b66 0x3c44c0843f0026 0x14543238577097e 0x3cc384851f0b8a)) (q (w 0x1c4402883ed0e1e 0x484383831f00f6 0x32409f80ca81fb 0x32e090807b026a) (w 0x1b1c1bb85750e2d 0x1441f685770196 0x324230807b0e22 0x1c7407e85630242))) (q (q (w 0x1c440288ad08193 0x2922064c0c900f6 0x4c06088050b4e 0x176c21f80fb05ca) (w 0x191c405898101e2 0x12fc28a85190aee 0x1c4402883ed0e1e 0x1c24090831f00f6)) (q (w 0x193c38a40fd81e6 0x9fc21d87910a66 0xdc01c86c70e1a 0x183407d805700be) (w 0x176c02a85191016 0xdbc2dc412980a2 0x4a42df85b30c4e 0x177c21f80bd0176))))) (q (q (q (q (w 0x14425f85770bb6 0x48403d871107da 0x3cc38480c903aa 0x2f607e84190dba) (w 0xd84065835b16b1 0x1c242ed80550aee 0x2f403d871101e6 0x16ca064c05107da)) (q (w 0xc0c1b780fd8c72 0x2c06580c90d8e 0x176c2ef8129087e 0x1c2405e84bf0aee) (w 0x1c4402883ed01e6 0x1c4205ec12100f6 0x326028870d026e 0xc12065cac10e21))) (q (q (w 0x2b0c3b240f387e2 0x4a627484d28243 0x1c1a095c1b90a3d 0x1e3c3a0412d958e) (w 0x4c64d88706825f 0x11ea070c28d01c1 0x3e408c404f809e 0x44408b413380be)) (q (w 0x1eac0be816e8223 0x56c3a241358e0e 0x4f61098706826f 0xbe209fc5df0e11) (w 0x50e22186cb0cbe 0x1a320a4c3f30195 0x5660e281fb03ee 0x18ba0adc8a31105)))) (q (q (q (w 0xfc401a80f5001e 0x3c40d8854d0256 0xb9c14f4035875a 0x2882095c4b3092e) (w 0x83c282416f8fae 0x5f61f9847282f7 0x194a0b7c16f0a4d 0x18d20bfcb630c7e)) (q (w 0x158c20d418b864e 0x6e609383bc8333 0x16a20e5c50d0b61 0x165438541fb81da) (w 0x84e4db859483fb 0x68a10ec46d0a75 0xc2452a84d50382 0x290c33a853c8383))) (q (q (w 0x13e418b81b484c7 0x277446e41b586fa 0x9ae186897884cb 0x152c05682310495) (w 0x16dc15b85e704b2 0x17da056c1670bde 0x17c1bc4167806e 0xadc2d9864100ae)) (q (w 0x8c621f84410bfa 0xc120eec1dd09a5 0x91c27883f107de 0x1714163855d075a) (w 0x91e28f86570c96 0x1652125c2c70b45 0x12fc2cd89870212 0xecc31a41099386))))))) (q (q (q (q (q (q (w 0x1dec45f85e30072 0x9be28f86570ea2 0x8e611c82570585 0x9d603182cb069d) (w 0x192213fc0fb0e3d 0xb9c092429395ee 0x10c41a4834b001e 0x15ca092c13301ea)) (q (w 0x1fac17e42998886 0x10441e589630446 0x1f2c49c8661081e 0x15041e24223870e) (w 0x56e0ad847c853b 0xd6a155c3470e39 0x2d0c38342b386fe 0x1a60348706856b))) (q (q (w 0xf0215bc21b0e0d 0x163c04c85711332 0xc8422186650c66 0x13f430b85190ffa) (w 0x5060a087068593 0x126c393818d036d 0x6de07a854c831b 0x36006800f0b15)) (q (w 0x3e01d803d0c9d 0x1c1a0d4c1a90e0d 0x2dd42a640438086 0x8d44e842d18102) (w 0x3c08c42359386 0xeb42218b5e85cf 0x2604172802685e3 0x147c25f85770c96)))) (q (q (q (w 0x8361068136804f 0x92a172cb050b65 0xec402f8119007a 0x18f44968365126e) (w 0x15dc06183850c8e 0x143c28a853d097e 0x46201ec2c70ab2 0x17141908a491366)) (q (w 0xbda17dc51f0cae 0x8d20d5c20f0356 0x2f4071423587e6 0xc8441d84c085ef) (w 0x1c32013c027006a 0x83c066403d807a 0x1d24395876a819b 0x30406182e4841f))) (q (q (w 0x1dcc1d683d70bfa 0xfc41f98723025e 0xdcc2bb412f8e1e 0xf601e820e85cb) (w 0x584269883504c5 0x71c38a420f8326 0x20456e86f2838f 0x1bca17fc71d05fb)) (q (w 0x4742ed43058102 0x1c443848af1004e 0x9e387851f0cae 0x1bca08ec7fb0191) (w 0x1c440dcc7090372 0xfcc32c854e8617 0xc561f9854e861b 0xc5e389854f0e35))))) (q (q (q (q (w 0x1a4c25f431f8e2e 0x1c5439f8716864f 0xe0a194c70d0de6 0x1d3a197c6550cbe) (w 0x122219bc9310caa 0xd142cd43398cde 0xa96152886e867b 0xa9421e86150245)) (q (w 0x48a152c4f70f42 0x2bc4152833f885e 0xc2c1ba880b0686 0x464503833c854b) (w 0x1c441a0c51f0b8a 0xdd440582a515e2 0x4c2d142a580a2 0x1bec1848241109a))) (q (q (w 0x139c281872902be 0xd0c2958ab10632 0xc6457c8b0a8633 0xa4c0f981f706c2) (w 0x9fc07a872f0c02 0x5c458787b10f2a 0x147c31f85c50686 0x143c152870700ca)) (q (w 0x3f213fc9d500a2 0x4cc38a88050612 0x10fc464851f0b8a 0x198c2f2833d0e36) (w 0x147c2e2811900c6 0x2d6410d85d081fb 0x3ec1a1833f09ee 0xdd40b8880b0e0e)))) (q (q (q (w 0x1c2407d827f0bb6 0x8cc0bb877c8437 0x2dc40fe869f0336 0x286a119c3750c1a) (w 0x8dc268871d038e 0x177c5b882330336 0x18c02f80fb02e2 0x1c2c1ba860d0bb6)) (q (w 0x144384821b0e36 0x70c156421b93aa 0x70e5ac86f3079a 0xe1c4b6887515f9) (w 0x1c342b480270852 0x8ce10d848f09ee 0x9fe2478569004d 0x9fc1c3807b009d))) (q (q (w 0x8ce10d82330e1a 0x15a438782ff004d 0x123c11983751016 0x174c1ab421b8436) (w 0x177418183610c8e 0x3ec3d882690d16 0x29341ae4233875a 0xa4e2d9858284d3)) (q (w 0x1b1c33380570c3e 0x9a41b0838b02fa 0x304061823300aa 0x3ec3fd87f70e22) (w 0x112435f4233875a 0x14410d89d484d3 0x1b8c091421b8e2e 0x1c3438d821b06ce)))))) (q (q (q (q (q (w 0x16c0e141238e22 0x16c0c2871c854b 0x143c2ed861f054a 0x48e09187090e36) (w 0x61610483770f6d 0x9fa152c0550d15 0x1c3a13fc1230686 0x1542b4835b00a6)) (q (w 0x3ec28f85db0cae 0x86c38482130712 0x1c2c028827f0246 0x304255405393aa) (w 0x96412e87150bbe 0x11744bb412381f6 0xd8c227846e8437 0xab64f0871c84ff))) (q (q (w 0x1dda0d2c5f90349 0xa7a17fc655066e 0x12aa089c11305da 0x1bba176c243011e) (w 0x2bc407e422d845a 0x147c32b87110e1a 0x3f6029848b02de 0x280218cc4450c21)) (q (w 0x220410a80451482 0x156c51082bb02be 0x122c3e08a1309ee 0x854169845e842b) (w 0x1c3a10ac48b10ba 0xc6437982150466 0x64c52787110e36 0x122c3e0830310ba)))) (q (q (q (w 0x85607e80530e12 0x193c26a863905b1 0x8ce2ef85db0016 0xebc17783d5080d) (w 0x15dc1dd8497025e 0xd7c1b088530582 0x8cc181830f06b6 0x171432b86730d02)) (q (w 0xdd419080550016 0x177c28f84850a2a 0x1db43b980fb0bb6 0x8ca097c50d00a6) (w 0xb4e26a88e7065a 0x1bb415884b30be5 0x1b441dd858b092e 0xd7c1c588530582))) (q (q (w 0xb4c181830706b6 0x15400586730d02 0x14541ba86570c3e 0x147c28785db0bbe) (w 0x18ec3af87650eba 0x10b42b742d38a1a 0xb04324865b092e 0xc0c1ad835f06c2)) (q (w 0x19cc41886810466 0x15428a83750642 0x2bc438a846d01be 0x14c169812f0e26) (w 0x85407e850d0b12 0x8dc06240fd8e12 0x3243588716825f 0x162438d87130e1a))))) (q (q (q (q (w 0x13f4348865d01fa 0xbea10ac71100a6 0x4ac3d742338182 0x14fc21f85330a62) (w 0xe401b88e70876 0x147c32b84fd0d4a 0xc42169c5150ce6 0x19c31c85cb0c0a)) (q (w 0xb4c3d280678b72 0xc840c2800b0466 0x1c5c25785db0bbe 0x14c27e871315e2) (w 0x26ca119c3430e36 0x18543ef80c10646 0x8cc38842d98016 0x1c2426880fd042a))) (q (q (w 0x23241fc85788467 0xbbe1b3872b1262 0x1c5a188c7130e1a 0xb2c056431981fa) (w 0x81c13584970fc6 0x64425784850402 0x1cac49887130e32 0x1c2410a831906ce)) (q (w 0x1e94386871b1192 0x145433984fd0cba 0x14c07e83750d02 0xc0c31c85b8815b) (w 0x754419835f0066 0x4ba019c0550686 0x9e402e812304be 0xb0401987070d66)))) (q (q (q (w 0x37c2ef88e1001a 0x19cc38a871308da 0x61428785c70a2a 0x2b4384871b0e2e) (w 0x3f4029823309fa 0x3ec1a040ad8e22 0x7aa07ec51f0cae 0x2dc2091c3c504ba)) (q (w 0x182c35c87fd0d32 0x1c72097c6170c32 0x9742fb4191815a 0x20fc01b81bf0972) (w 0x1a6c32186b7025e 0x2bac2a180fb0886 0x1c2438d84d10322 0x964091412f8e22))) (q (q (w 0x15c40cd86af089e 0x1f92091c4fd13c2 0x1a2423687130256 0x113c226825904ba) (w 0x48c35286af0ce6 0x13f428a85710336 0x14340c8871b0a86 0x2a12091c053025e)) (q (w 0x21ec12484e901a2 0x1a443b687730eee 0x1dc20c8c4fd0d5e 0x121409541eb8736) (w 0x7ac1a3876b0fca 0xf14227844d038a 0x6442a184b90ae2 0x1c744f088af02ee)))))))) (q (q (q (q (q (q (q (w 0x185c35286af0ce6 0x14c09184fd0a2a 0x1f92091c12f015a 0x1a240bb87e3077e) (w 0x66c53684b90256 0x1a9435786730d02 0xdd44f0858d0c2e 0x1d9c2a184fd0a2a)) (q (w 0x18ec3af87650eba 0x14c056812f0246 0x48e02b8118815b 0x6fc01b800b1291) (w 0x7ec45d8b070d46 0x171c28f85c50de6 0x97412c85950a1e 0x204056412f8336))) (q (q (w 0x2b638d8709025e 0x17140fd8167160d 0x8dc0d2412f8a3e 0x7640df80370016) (w 0x7ec45d8b070d46 0x143c2e3851f0b8a 0x2b6056870a82cf 0x24c20c8c1930d6d)) (q (w 0xc7a092c367024a 0xafa0d2c70f07e6 0x22020e2c37f101a 0x294c38641eb85ea) (w 0x23242c942018e2a 0x17c38887fb0642 0x1c4c38683cd058e 0x1d5438786e90a4a)))) (q (q (q (w 0x2c32584fd0cba 0x153428f85c50232 0xa4a10ac053015a 0x7ac3df423380ae) (w 0xb8c11841eb89ee 0xc6c32a817d0daa 0xd7438881eb0d56 0x1b1c1c580e506b6)) (q (w 0x1c3c37480c10466 0x15400582150eaa 0x185c32e85c50232 0x143427e851f0a9a) (w 0x70a0bec0ad00a6 0x13f430b87110102 0x70e28f85c50232 0x70c23587550239))) (q (q (w 0x2bc438d817d015a 0x69405687548387 0x2bc438d817d015a 0xf34200405380a6) (w 0x8cc0a686c682fb 0x1ba406087111002 0x2c02987550e1e 0x153430b85c50232)) (q (w 0x70c1a184fd0a3e 0x1c7438d8af1015a 0x23c01b80c480a7 0x22bc2ce85a904be) (w 0x153408c800b0e12 0x147c30b85c515e2 0x1c6c02983d509fa 0x16a4060823a806f))))) (q (q (q (q (w 0x974578854d0b3a 0x12e438482ad115e 0xdc38784fd0c2e 0x14c2c480ad0e36) (w 0x1b0c347859e806f 0x26942ca4053870e 0x13f430b84b9155e 0x69602a8118815b)) (q (w 0xde02880370e15 0x5ec0af41c38ac2 0xb2438e417b8e9a 0x3ec005832104de) (w 0x5bc38485df0bb6 0xda0f5c48b09a2 0x3cc38642158ac6 0x292401e83ef0182))) (q (q (w 0x3ec10a800b0e1e 0x7ac38485df0bb6 0x3ce0e1851f0cae 0x3cc0e1cb8b006d) (w 0x3ec217884281e7 0xdc384851f0cae 0x1c4401b8b8b01e6 0x1c745b587ee81e7)) (q (w 0x2ccc0f5cb5908fa 0x1c243798b15086e 0x1c6c02d807b0e1a 0x13f428f86af0b8a) (w 0x3f210ac56113aa 0x1c34388830b0542 0x85610a80fd8e12 0x8c60d887210aed)))) (q (q (q (w 0x9c17e814f1001 0x2fc387851f0cae 0x8542b48343091e 0x155c1608230804f) (w 0x1bcc04087110ff6 0x171438480271176 0x8542b4870f0a3e 0x1c72013c9d50ac2)) (q (w 0x6e405fc6590542 0xbc438e41b98e12 0x14401342158e22 0x8c657886ac804f) (w 0x26c2119c7070e2a 0x1c6a11bc35f136a 0x51425786dd083e 0x247413f83af042e))) (q (q (w 0x1c340648b590652 0x64c0d08303046e 0x1c542368129116a 0x1c5c38982330e22) (w 0x1a0427e86910cba 0x2c02a80270a32 0x1c4438e86590eb6 0xc2c15085df01be)) (q (w 0x1d542a18696828b 0x1dbc3b584430dea 0x51602881448343 0x10fc1ff820309e5) (w 0xe5c233847105aa 0xb4c0338377139a 0x1c6c07e84af0686 0x1a4432e870f0ac6)))))) (q (q (q (q (q (w 0xc84389800b09fa 0x147c2e281190e22 0x13440ea80270a9a 0x30412382fa80cf) (w 0x1c4c388871700ce 0x15342e281190016 0x51426880270a3e 0xc343ad406781f6)) (q (w 0x9c38987170e36 0x19e38880671716 0x16fa101c3ff05c9 0x80c31485ff0c72) (w 0x7141dd85630e36 0x1e4419082d90e1e 0x1b1c02a806100ba 0x29bc2a681190e1a))) (q (q (w 0x171432b8af102e2 0x1c5c38384d10a3e 0x51403387110eaa 0x1c3c05f830a80cf) (w 0x19e028871100ce 0xc9417483d912b9 0x162c52185770776 0xd8442984d30c9e)) (q (w 0x7bc1fd819302c2 0x1540058b5903da 0x2bc42a6811911f2 0x147c28a85c50ce6) (w 0x9c389846d0d8e 0x2fe03382190e2a 0x1d5459b86e9027d 0x13720a2c0ed0de6)))) (q (q (q (w 0x1b8a0f6c3690612 0x2e2c38d818d1202 0x9c10c87550e1e 0x1b1c0a281ed0e1a) (w 0x2fe0338715017e 0x63649d8a191235 0x1544dd820f1351 0x17140c686f3160e)) (q (w 0x86401387130a3e 0xe2c03783fa831b 0x52c1dc813a80df 0x1d5408c86e900aa) (w 0x153410c851f0b8a 0x19c05f818d028a 0x8c438340bf8e2a 0x126a05fc715017e))) (q (q (w 0x14ac2968265148e 0x5161ea88428277 0x2cdc42881910725 0x298c37e88670dba) (w 0x9c10c871d0886 0x28b20a2c1450e36 0x13dc3e98a0114be 0x19c07e81450432)) (q (w 0x9c2458af1017e 0xc0400d8ac681fb 0x9442f080e30e1a 0x1c7442882a708a2) (w 0x1b1c59b86f30432 0x15aa071c7c5161a 0x38c3744145884e 0x1c3c0a282150172))))) (q (q (q (q (w 0x83403380bd01fa 0x38e5788027017e 0x2cdc37986f70e39 0xa9452040fd8dd2) (w 0x2804558829b06c2 0x9c106821901fa 0xd8409d870c81fb 0x1fe426785590582)) (q (w 0x1d543ad87fb01fa 0x1c4c57880e31716 0x19c05f80270432 0xe2c366835a81c7) (w 0x46438686c700aa 0x195c578817114de 0x293c28f871d0b8a 0x1d5407ec7070916))) (q (q (w 0x2fc013806701c6 0x19c0dc870e80cf 0x178a033c0510e22 0x110c0688307074a) (w 0x13f434884e9117e 0x48a05fc51f0cae 0x19c38440d181d6 0xdc4565847080cf)) (q (w 0xff416788050f12 0x41a071c4af080a 0x140413080cf009a 0x16cc2db862d01c6) (w 0x54405d86c700ae 0x1fa42b186dd0e36 0x154c387871d0fe2 0x171c00582d90156)))) (q (q (q (w 0x1a9435786570ce6 0x143c2ed85d50d22 0x1bcc27e851f0a2a 0x1ec38b805b15e2) (w 0x1c2426880670e26 0x13609f80270686 0x176c44e81511519 0x35c47240ab80f6)) (q (w 0x1f143f886d3112e 0x2e43748081029e 0x4fc013820d00ce 0x62a067c04d0eaa) (w 0x23c085800b00ba 0x16842ed857b0bae 0x1b4c400843d0b86 0x1bcc38b8343029e))) (q (q (w 0x1d5437440d78102 0x13440338af101ae 0x33c383804d0e12 0x7aa026c7090bbe) (w 0x1c342ed8553086e 0x171c03d805b0de6 0x143c35785c50cae 0x1c2403384fd0a3e)) (q (w 0xce4470407b809a 0x2e2c339805f0e36 0x30c06085150bb6 0x1c343aa870f058e) (w 0x134403d87130e2e 0x177c013804d0e12 0x1541fd404d8e12 0xe1c05585db0432))))))) (q (q (q (q (q (q (w 0x1d54033804d0e12 0x6d425287090166 0x17e0268067070e 0x1bcc38e844b0131) (w 0x19c384805b15e2 0x17c013848b02de 0xe6459a405b809a 0x1d5409c852500f7)) (q (w 0x19c578805b009a 0x14438485df00be 0x16e0408066809b 0x26c202fc7850d8d) (w 0xe419804b0006 0x20043f480d90dd1 0x1c54379827d0e3a 0x195c2e386af0e12))) (q (q (w 0x147c28784fd0a9a 0x28dc1a18067009a 0x5d424b409980b6 0xb042f8846d0b16) (w 0x2ec00185bd0eaa 0x34402a800b113a 0x1bcc36386dd14de 0x4e4389871501be)) (q (w 0x14542a685c50ce6 0x28dc02680270a3e 0x2640338151029e 0x1ba2001c05100b6) (w 0x289c1e6843d02b6 0x147c16b86570e3a 0x1c5438686f305a2 0x28dc001804d00ce)))) (q (q (q (w 0x1334386409980b6 0xc02680990157 0x544055409980b6 0xc02680670132) (w 0x19a02dc05100b6 0x255203dc05b00f6 0x11fc13482f306aa 0x2661c382230f96)) (q (w 0x16c04c807b044d 0x144013804d00ce 0x5440018226804f 0xe0338027023e) (w 0x1de2013c5431205 0x4841f986cb0e56 0x1bc2026c2ff0ef6 0x1c1a02dc5770aaa))) (q (q (w 0x6bc383406782da 0x266108870680f7 0x1da055c1e70e0d 0x794383407783aa) (w 0x33e0b587068167 0x1c1a068c8730e0d 0x187438340d78946 0x38e258870681b3)) (q (w 0x1c1a083ca0f0e0d 0xcec383410b8792 0x48e51487068243 0x1c1a09cc9a90e0d) (w 0x2b5c383413b92a6 0x5165988706827f 0x1c1a0a7c49b0e0d 0x11c383415b8546))))) (q (q (q (q (w 0x5ae3358706808f 0x1c1a0b6c2dd0e0d 0x15f438341758726 0x5a60b487068317) (w 0x1c1a0c6c5cd0e0d 0x19ec383419187c6 0x6d63a18706835f 0x1c1a0dcc9a70e0d)) (q (w 0x6ac38341e586a6 0x79e35e87068357 0x1c1a038c0710e0d 0x73c38341eb898e) (w 0x7b62918706839f 0x1c1a0f7c2530e0d 0x7a4383420f8f92 0x336066870683d3))) (q (q (w 0x1c1a043c0870e0d 0x38438342118fb6 0x4de09b870681c3 0x1c1a10aca730e0d) (w 0x75407e420d841a 0x1be037870681fb 0x1c1a019c0330e0d 0x5ec38341d5846e)) (q (w 0x85e5c381ba82f7 0x7c210cc4fb093d 0x1bac234422382c2 0x89e1c3847f11e6) (w 0x183a07bc14701ed 0x14aa118c3431186 0x13e41be8313028a 0xc0c273848c828b)))) (q (q (q (w 0x1ba119c4e509c2 0xc385406f856e 0x1d2c1778768846f 0x19743af87710ee6) (w 0x86a11dc4fd0d22 0x9142c64147828e 0xae41e5893e8437 0xe1402b82e6848b)) (q (w 0xc01b40578a1e 0x1c7422184e2848f 0xc38587170e22 0x158c16c870e8493) (w 0x195c578854d0232 0x1c2438889c30b8a 0x91c1a180030e16 0x1a842a8425389a2))) (q (q (w 0xeb4060843f160a 0x177c28a883107ae 0x162406f800d1086 0x1c5438887090ada) (w 0x1c4c28f865708da 0x2e2c1248253048e 0x1584123400d848e 0x36028800d01bf)) (q (w 0xc384816703f9 0x81c121812e82cf 0x16542ce819b037e 0x2e2a097c0ed03f6) (w 0x134401b816782ce 0x3404086f30006 0x144c24b424980a2 0x1eec18182c109aa)))))) (q (q (q (q (q (w 0x82436381231356 0x14642ca86730d02 0x70c38984850a2a 0xc38587170e2a) (w 0xb82006c00d0492 0x32091c8330f06 0x2e2a006c0df00a2 0x37e001803704a6)) (q (w 0x442b1830311b9 0x1c74384870b1416 0x1bcc23d83430c1e 0xdc0a28887070e) (w 0x37c040800d0006 0x4600180370ac2 0x7438e80fb0409 0x1c54384870b017a))) (q (q (w 0x1b1c5c58003006e 0x341a1803700de 0x3602880110006 0x144008c7a50e15) (w 0x3f201bc003001a 0x1440068b8b0ac2 0x7cc13940df848e 0x1aa438e86c713c2)) (q (w 0x2f4269801d09ce 0x2e2c38980510686 0x184c12380030e16 0x158406f8715001a) (w 0x13440b340df848e 0x204379824700a2 0x212a07dc0df0e22 0x18402e80bb04ae)))) (q (q (q (w 0x8ac36b81f503ee 0x3ec30986e11612 0x1a1436380e50dba 0x1c4404086f301da) (w 0x1c24028803701be 0x3600680030e16 0x1c2a01bc96706b5 0x2ee006800301e6)) (q (w 0xbb2008c0030021 0x15342ce819b040e 0x1bcc09780ed0b2a 0x1c2c38487170102) (w 0x14400880bb0006 0x90c47c820a8023 0x16741c281bf02ee 0x143c0fd819b0b2a))) (q (q (w 0x1c2438686f301da 0x204008850d001a 0x2ada008c2370176 0xc32985c5001a) (w 0x562001c0510022 0x1fec560400d84b2 0x2ee13b80028023 0x88a06fc28d0005)) (q (w 0x1c5436387191356 0x1c4438b81850e26 0x14f433a84fd0e16 0x3b638d80df101e) (w 0x3ce3b681290efd 0x1d2207dc1290e39 0x3ec012c76f004a 0x3cc3bb40fb8e2e))))) (q (q (q (q (w 0x1c74094871281e7 0x26ac0f981ca81fb 0x1c640b081f10376 0x23400781a28253) (w 0x7a402a81190362 0x58400a81f3037e 0x12bc38c88e10a36 0xe1427e8691090a)) (q (w 0x2ec29e86750a1e 0x5638b80fb004a 0x3f2012c0fd0e2d 0x3ee38a87170326) (w 0xa07ec2870005 0xa3c001412f8522 0x5660d68002828b 0xa0b0c1b30005))) (q (q (w 0x4040014167933e 0x5de14580028203 0xa07fc0ff0005 0xa1400141a3852e) (w 0x69e05d81a6835b 0xa0d4c1a90005 0xa24001407b80f6 0x6fe14080028367)) (q (w 0xa0e1c2950005 0x212400141cb8506 0x7ee4cb800283d3 0xa102c23d0005) (w 0x272c00140d981b2 0x38e0718002840f 0xa083c1070005 0x2ec50e41218242)))) (q (q (q (w 0x82e2c280028413 0x252a111c25b0005 0x2dc001422b8176 0x8de3ec8002816f) (w 0xa0aac1550005 0x5ac001415b82b6 0x62e0c5800282d7 0xa11ec7a70005)) (q (w 0x19a400142438656 0x9263648002848f 0xa0dac1b50005 0x79c00141418282) (w 0x1c6038800283cf 0xa129c0bb0e49 0x73c00141eb83d6 0x7e00f8002839f))) (q (q (w 0xa126c24d0005 0x334001420f841e 0x3860708002819b 0xa09ac1350005) (w 0x2ec0e040038086 0x2ee05d82388087 0x1c5a0e0c0d102bd 0x84e4d5870b0426)) (q (w 0x23e04780910439 0x934048cad50381 0x8e618181d4843b 0x14d20dcc13d0371) (w 0x95e236871d14c6 0x187c12dc2af0e15 0x97e097815e84bb 0x28c2b580bd07d5))))))))) (q (q (q (q (q (q (q (q (w 0x93412383550d9e 0x59c001815509ca 0xcd404242618916 0xf1c15981c506fe) (w 0x10044d580c7005e 0x57c161807904aa 0x187c071812f0e2e 0x6fc063c1a90a1e)) (q (w 0x15ac10780df0e16 0xa60148832838b 0x712096c073025a 0x984071812d00a2) (w 0x7cc06f81fc838b 0x68c40741c5838a 0x71606f81c504ab 0x9840e281a301d9))) (q (q (w 0x1bcc45c870c81db 0x147c32b81a30e22 0x68c40785890476 0x38c076812101be) (w 0xaac38b40ed8916 0x1dbc2748298838b 0x96012871484c3 0x1c541168a2f0e2d)) (q (w 0x4a60948260845b 0x98638a81c50e35 0x3b6076848b03d6 0x1bcc0fd80ef0211) (w 0xc5a084c1a30e16 0x422132c70f07e6 0x37c12a426b81be 0x9be135871084ab)))) (q (q (q (w 0x1d54008425584aa 0x14412a80ed0023 0x24039809081db 0xd6a048c205049a) (w 0x3b438842059356 0x956518876281db 0x238400582c10065 0x1c4c23681190a9a)) (q (w 0x14f433a850f070a 0x59c27e80e9030a 0x37c385871b0e2e 0x2ce4419403381da) (w 0x4640d08055090a 0x14f433a850f070a 0x174a0c2c0710e1e 0x1540c2883307e6))) (q (q (w 0x143c1c280710232 0x61638b851f0c96 0x3a4019871501e6 0xce0b380ed0326) (w 0x1c4a079c75504c9 0x1364387830f017e 0x3cc00584e90eaa 0xe140c981190a9a)) (q (w 0x3a429e886d0a1e 0x59c38a803301da 0x2e02887170e36 0xce245826b03d5) (w 0x1c5406f81290e2d 0x19d427e86910e36 0x2fe00580330a7a 0x2fc08481850e29))))) (q (q (q (q (w 0x1c6c07680e90066 0x15408781188067 0x3ce0d281c0817f 0x1d6a094c0fd0366) (w 0xe1409481090292 0x3b407480330a1e 0x2bba005c00b0e36 0x46402a81350346)) (q (w 0x144005403381d2 0x1c4c27a870c8017 0x8b42c4823b0253 0x14f4436819302ce) (w 0x215c09041498016 0x6860bb86f2830b 0x2b0c4984015802a 0x37c00a87770e9e))) (q (q (w 0x52427e865d0e2a 0x3b4005848b030a 0x5600582550212 0x1a4432e84d10621) (w 0x4262c4871709fa 0x1c6c084804d0eb5 0x5400584fd0cba 0xfe41908afe809b)) (q (w 0x1c4c0648201062a 0x147c32b85890a9a 0x2c38d87170406 0x3b4074804d002a) (w 0x2e028800b04aa 0x1c4200ac56703d5 0x84c001400b8016 0x147c32b8a48809b)))) (q (q (q (w 0x13407480c98e1e 0x122c0b384e50606 0x68c379404d81be 0x94a084c0ef01db) (w 0x11b41d689430436 0xe406080c30e2a 0x42406481170232 0x20c428783850e1e)) (q (w 0x158c02687130a2a 0x38c09040399716 0x2e2c434804d830a 0x3260d186f88187) (w 0x3bc06481250e2d 0x158c387803d085e 0xe1432e863f0cae 0x30c28784fd0a3e))) (q (q (w 0xe60058b8b0072 0xc0c1b082050d8d 0x1c7445a8665139a 0x13f432e871508da) (w 0x122c0f5853d10da 0x8da01ec0390e2e 0x2e2a00fc0a1003e 0xa005c00b007a)) (q (w 0x45c08d80e900aa 0xe40058254807b 0x122c0f5400b80a2 0x1c4201ccb8b01be) (w 0x1140c4400b8016 0x62c097815f0382 0x11429640c382ce 0xa084cb87039e)))))) (q (q (q (q (q (w 0xe8c07483eb06aa 0x2e418184350872 0x1c3c1c286b9007a 0xfb41f986b50d5e) (w 0x150c221814305f2 0x138427284e70e3a 0x1c6c06680c30916 0x15411c411782ce)) (q (w 0xe1435c8119117e 0x1c3c32a86670cba 0x3a438e84430eaa 0x30c03881170122) (w 0x59c38d800b019a 0xeb42218232822f 0x158c3878b8b0e3a 0x30c08b816710d2))) (q (q (w 0x45e388800b019a 0x47c0ad82b50f69 0x45e0b3800b022e 0x9c4049804902a9) (w 0x217427b818b0916 0x122c026404982ce 0x139c197871c809b 0x1c6c29489fb0e1e)) (q (w 0x2e1c0a781770eaa 0x24e026804902ce 0x1c6c08dcaf90e15 0x12602480930e3a) (w 0x1fc138804702a9 0x5d42968021036a 0x85c0e7815b029e 0x860268167170e)))) (q (q (q (w 0x1c4400581170091 0x11e08b804d1716 0x4e4035823703cd 0x11c40787b500d2) (w 0x59c08b804d0042 0x1f0c07940218016 0x1922023c589025e 0x21fc493836103f6)) (q (w 0x135c26d84e70606 0x1652024c53d10da 0xb0c12c822b03fe 0x143c30f82b10092) (w 0x11b438586c700ae 0x15ac03787150e36 0x126005802101be 0x68c37987fb0f35))) (q (q (w 0x2e2a024c0490eaa 0x15e1a1801d017a 0x2c02b80490e21 0x15e275822a8093) (w 0x1a6066814f106d 0x1c6c38e81410235 0x1ae01080490016 0x1fe5c38a15040d)) (q (w 0x142419989c506ad 0x65406688370a56 0x3ce0f985948127 0x1c2c33283610126) (w 0x124035807f0e3a 0x126388800b0042 0x12408f80e10f69 0x126010800b00de))))) (q (q (q (q (w 0x1c5438688b901d9 0x84024851f0cae 0x1c74531890280d7 0xfcc1da409380d6) (w 0x232431986391156 0x1c3438e83090bca 0x13f432e87150e36 0x84024806b0126)) (q (w 0x18c456406b8e22 0x17941ee84c10b7e 0x3d407c80ef0192 0x192c27e865d075a) (w 0x143c1c2870f085e 0x158c388851f0cae 0x266402b40639716 0x4cc221817309aa))) (q (q (w 0x1c2c094819b0612 0x1c54236870d0e3a 0x143c1c2861f0e26 0x21b433a84fd0d5e) (w 0x18c03f8b8b0a7a 0x124005806b0e22 0xd72005c0510042 0x8624280370fba)) (q (w 0x130458281151159 0x70c0af40498c2a 0x121413a804280af 0x15aa021c1330612) (w 0x18e2cc847b169a 0x17ec035c14f1565 0x934022806303d6 0x13400184e502d6)))) (q (q (q (w 0x2a2049c48b02ce 0xaf428383d3037e 0xf9c1f483e51536 0x1ec3c1804b0fde) (w 0x162406387c28153 0x15406f81190166 0x147c2e2856b0152 0x2a60df800b0126)) (q (w 0x10a42908b510d7d 0xb6c02540c7870e 0x31c054820f00e6 0x2a600580930ad6) (w 0xb0a064c52f0e75 0x324070c07902fa 0x21b427e861701be 0x64c07ac7170a7a))) (q (q (w 0x100416f886a81f3 0x1a7416182bb076e 0x37c0af80c91606 0x13f430b8193025e) (w 0x15ac214853d10da 0x24c0d4820f01f2 0x295c34e40c98016 0x2cac37940f987d6)) (q (w 0x6e40b486c700aa 0x6a409781a302be 0x32407a851f0b8a 0x64c00580930152) (w 0x2c04980fb0153 0x14241c688de8193 0x2cc083852b13d6 0x14c57a80730156))))))) (q (q (q (q (q (q (w 0x2c04980c9070e 0x2652054c0a90352 0x2ae41b883d0306 0x21b40c981290e29) (w 0x2c04980a90a7a 0x32631186f28153 0x57a014c029027d 0x27e404c80f5849a)) (q (w 0x5dc0644107968a 0x2a4083c10700aa 0x1c5c03c8046822f 0x71438a40478386) (w 0x8744d580468237 0x13f430b80a904c2 0x2c049851f0b8a 0x185c0704047822e))) (q (q (w 0x10c39d40e189fa 0x1c5c07087330e72 0x171405482470116 0x14f4436851f0c7e) (w 0x11c08b800b0126 0x1c6c00580930236 0x17ec06380f88087 0x1405380a300ae)) (q (w 0x9340d6856b1106 0x2c0498429048e 0x22cc05e8878808f 0x188a045c38703a2) (w 0x22c04086f316b2 0x11c03482b71606 0x2c04980a90086 0x48c37481c88087)))) (q (q (q (w 0x1ec0b38755025a 0x1c5c1118704808f 0x11c18e80698e3a 0x57c04c8a7b01be) (w 0x64c021800b01fa 0x11e0b3807b0352 0x22e38b80e10e15 0x48a049c00b008e)) (q (w 0x1ec02187550426 0x96a053c167008e 0x1ec053812d03e6 0x59c27e8617008e) (w 0xc740c98068808f 0x24c023807b02ce 0x2acc2648b7a808f 0x1ba41e68b5880d3))) (q (q (w 0x20437982d113ae 0x1d5403dc51f0b8a 0x4bc0af8b0300d2 0x11c3aa81a902ce) (w 0xc12034c0430016 0x147c2e2811901de 0x2ac053c0550127 0x2e1c0fe40a98016)) (q (w 0x11c03480a903e6 0x242023c1670352 0x57c13881b510b2 0xc0d6824d0386) (w 0x1a413881ea80d3 0x1a60218047035a 0x22a048c0710121 0x20445e40a981be))))) (q (q (q (q (w 0x244063c00b0157 0x1a4054851f0cae 0x1a602180470016 0x53c0da807b15f5) (w 0x17ec0ba875504e2 0x9340d6809100d2 0x10e0058043008e 0xb6c1ae40478396)) (q (w 0x51c117406980e6 0x4d4068824315de 0x1cc022806280e7 0x13940f580df0386) (w 0xfaa022c48b02d6 0x29408683550142 0x1a435d86db0262 0xe1c0f6856b1476))) (q (q (w 0x13944f6816b008a 0x116038848b0016 0x1c409882db1065 0x147c2e2856b034a) (w 0x1c4014813080c7 0x3a402280628053 0x2a022c0470086 0x195c06340638152)) (q (w 0x18c022804d0a3e 0x15409c8b5880c7 0x147c2e280e90232 0x10c023804500c6) (w 0x61c0c081ba808b 0x10041fb827a808f 0x12bc02384c30dbe 0x26ac04e80790e72)))) (q (q (q (w 0x70408180a10216 0x4bc0d181c302be 0x37c38d80710086 0x1d5438781671512) (w 0x17743c980450016 0x1c5c01985d90c2e 0x228405a40338086 0x1a0c0af80190626)) (q (w 0x73c56a86e90036 0x4d406881d50416 0xf408c8055002a 0x7c0b380e90016) (w 0x43c03880430066 0x21e45058030802b 0x2840a988a10986 0x5141288aef044e))) (q (q (w 0x2e1c2fd8b03049e 0x30c545806f00d6 0x2c0b38015019a 0x48a00ac0710086) (w 0x46402a808115de 0x2c3aa807101d2 0x10c022851f0b8a 0x2fc0144015802a)) (q (w 0x444385401981d2 0x96a00fc6e90802 0x7a018c5d90c2e 0x8f40208075079a) (w 0x1d540d180b715de 0x114074800b01be 0x226200fc0150086 0x57c0d780990eae)))))) (q (q (q (q (q (w 0x73c10680fd0276 0xaa2019c1670016 0x22640ba80ff02ba 0x7f201ec167026e) (w 0x7c019803d03e6 0x82a00fc0150086 0x2aa00bc0170036 0x14942a686e9079a)) (q (w 0x1d5200dc51f0cae 0x5400d4033808a 0x7c005804301d2 0x42200ac0510066) (w 0xe4272816b03da 0x7e245801502ce 0xce06f807f0049 0x7c08380150326))) (q (q (w 0x147c32b80aa803f 0x5400f8b8a807b 0x64c0b38032803f 0x2e1c0354033802a) (w 0xe60058039030a 0x7c24580330032 0x2c06f803d002a 0x7c24580330072)) (q (w 0x2e2c00a4019802a 0x166423d40198032 0xce001801f86a2 0x13fc019801f00e5) (w 0x5ac02681eb110e 0x540b384e513da 0x2a6a00fc48b0016 0x260449083ed057a)))) (q (q (q (w 0x20cc3c182c10fde 0x5405385630e1e 0x7c28f864b0016 0x7c07d80710032) (w 0x29c01440338032 0x6400f800b0066 0x24c08a82d08053 0x2c00a85630036)) (q (w 0x6e0148019003e 0x91200fc80b0155 0xa644385810afe 0x57c1cc8a9d02a5) (w 0xce097847b0346 0x13140bd822902a5 0x1fbc22a8477010e 0x16bc2da803308ba))) (q (q (w 0x6400580150052 0x52014c01b019a 0x9342fd40338ac6 0x22ca01cc16700d6) (w 0x259a021c44700fa 0x2a8443c8a670b02 0x5401483870086 0xce019801b0016)) (q (w 0x7b443c83cf0449 0x5ac0cc803913ea 0x654019816713da 0x122c0058015070e) (w 0x6e014801b019a 0x1341ba8029003d 0x2e2c00580190036 0x34a005c051002a))))) (q (q (q (q (w 0x11ec04e824f1416 0x394050810302be 0x561c380e71142 0x55400cc0df04c1) (w 0x7e3fd89808037 0x84c02580298582 0x15a4387851f0c96 0x192c00f870e8067)) (q (w 0x6c019401f8a3e 0x49c0d0403382aa 0xb0402540398e22 0xe43da89ab003e) (w 0x55400585690066 0x5540458260803f 0x14400f801b8036 0x47200fc00b13aa))) (q (q (w 0x6c00f800b0ad2 0x6b400589d500a2 0x57a00fc1bf0037 0x2c10a824d0366) (w 0x1ba43804033803e 0x55c06e80398e16 0x54c05e87e88087 0x2a2402180458986)) (q (w 0x7cc09e87570ad2 0x15c3c3810b008e 0x154019800b0346 0x28c04f824d0006) (w 0x13600d801f048e 0x4ec02382f70071 0x3640f981cd045e 0x15a401cc1eb0952)))) (q (q (q (w 0x27c00180551356 0x6ea02bc2470146 0x57c0e680638952 0x7c02681eb049a) (w 0x4f43c340698016 0x13402b807500d2 0xc0718247000a 0xcc00f801b0016)) (q (w 0x7c109821c8007 0x70c07a40338066 0xf412a8710809b 0xc019801f009a) (w 0x7c409e87568007 0x5740678787047e 0x6c00580330006 0x2c4ea8051003e))) (q (q (w 0x1c4422886fc8007 0x1c6c38e86f30ff6 0x7940af81450037 0x59c13385690352) (w 0x12840828734803f 0xce1c38ab30a56 0x2cc02584a1006d 0x4bc00f83870066)) (q (w 0x99c00581e502be 0x7e0d4800302ce 0x4bc2b4816d02bd 0x71c38640338352) (w 0xde2b4870f0e3a 0x59c133801f0066 0xb5a00fc00b0006 0x1c7438686f301de)))))))) (q (q (q (q (q (q (w 0x14400f40338e2a 0x17ec10c81ee803f 0xc0c6824d02be 0x2bea01ec01f0016) (w 0x13412685fb01ae 0x8d4388404b831a 0x2c0258002809b 0x2c4ea803d003e)) (q (w 0x22ca00fc1cb0007 0x2a01ec2690942 0x154015404b8ad2 0x15342e280b90232) (w 0x274021402b8a3e 0x42c023800903e6 0x15402089ab0f0e 0x8dc09781c102be))) (q (q (w 0xc3fa81c301be 0x11400f800b0322 0x240508569013a 0x1044d5810b008e) (w 0x2a2409781c102be 0x64411b80df0386 0x10600f80030016 0xe410a80fd02bd)) (q (w 0x26ac0e68103013a 0x7c40dd821100aa 0x1fd42cb84a9094e 0x8dc020804b0322) (w 0x7c001800b0322 0x4f452e823c8073 0x12a410540418f0e 0x7cc01881188087)))) (q (q (q (w 0x12a40f881bb00aa 0x1040c280e9040e 0x2c001801f0072 0x7c4011802a8063) (w 0x2c0188067002e 0x5e00f800301d2 0x702011c1910011 0x37c0e1812f0426)) (q (w 0x3fc08080228057 0x5c01582608047 0x3a419f402b803e 0xc005851f0cae) (w 0x30a00bc0170056 0x8c005402b8386 0x54c44b8a908047 0xe1c0d588c1002a))) (q (q (w 0x12c54582b5031a 0xc00f800b0322 0x12c01182070036 0x5c0c680030056) (w 0x61200ac00b003e 0xc00f801500c6 0x297402140238016 0x540c28023056e)) (q (w 0x5600b800b0006 0x2bbc0f7814502bd 0x634001801500ce 0x56005801f002e) (w 0x2c011c18d016d 0xf405e847a8057 0x15a411b801b070e 0x5c00181910056))))) (q (q (q (q (w 0xe00a800b003e 0x2c00f8023002d 0x2c00a8003006e 0x158400589d500a2) (w 0x17c38b40038016 0x212005c53d082e 0x56016806d0442 0x5436c80ef117d)) (q (w 0xd8446d83030c9a 0x172434981270b36 0x147c32b85c50de6 0x5e1c489da802b) (w 0x1b6400dcb330e35 0x1abc00a856b002e 0x1bcc28f84fd0b8a 0x5640bb800902be))) (q (q (w 0x9406f800302c2 0x1b9a00ac0df0326 0x5e349871b12b2 0xbc0a580b10135) (w 0xc9c1f680170f8a 0x5640af85c9024e 0x5e0bb84fd0d5e 0x23cc48a833103d1)) (q (w 0x5c0a8838912ee 0x5e24581770de6 0x5dc36c801b0de5 0x13f4357851f0b8a) (w 0xc00a8025002e 0x273a00ac0df0326 0x224041836100aa 0x2c7a00bc64d0606)))) (q (q (q (w 0x6e34a805b1642 0x18fc00b814b0e22 0x1a5200bc6f30a3e 0x20b434985c9083a) (w 0x14400b84df03a6 0x14406440178916 0x5c0a8808300aa 0x5406f8221005a)) (q (w 0x5dc0ac815f02c2 0x64c00581610012 0x37c0c980250006 0xbc00d85c88013) (w 0x884003801700a2 0x5e37980030016 0x5c0a888d30105 0x884002800700ee))) (q (q (w 0x64c005815902be 0x37c00a800902ee 0x37c0c980250006 0x208c07783f4800b) (w 0x47c0a880f10a9a 0x2c8c1dc8a0d0dd2 0x57c00585630e1e 0x140c9800302b2)) (q (w 0x160c980df004a 0x1e06f848b0b2d 0x1a1c38a4009800a 0x2600480188017) (w 0x1a4c38b887b0e39 0x1abc50681510e2a 0xbf4387401589fa 0x5e28f86570ac6)))))) (q (q (q (q (w 0x2c26586230e05 0x5436c80170d8a 0x37c0bb81b302be 0x13f4357851f0b8a) (w 0xc0028009000e 0x1c5c0018ae30e16 0x1e571870a800b 0x1882002c0510009)) (q (w 0x165430b81f30722 0x1c2c245800309fa 0xb0a004c00501be 0x193c1928595001a) (w 0x13f430b858909a6 0x360eb86008017 0x151c30180bb0a6d 0xb1c4268001018a))) (q (q (w 0x6c4386808f0026 0x185c0f981d90e8e 0x1b1c28a883109fa 0x127438a819f0d82) (w 0x3424c84b5095a 0x14f433a846d0a1e 0x1c5400586010e26 0x143c389846d0e36)) (q (w 0x37c004870b0006 0x8c40b74009800a 0x5941928ae68017 0x105c0f184d30c9e) (w 0xb2c33f40158a7a 0x540eb858b154e 0x23400781f703ea 0x5c40ce80650b2a)))) (q (w 0x2f42368715003a 0x15b42c4850d0e26 0x2c385853d0cea 0x122c00180df0012) (w 0x9800a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(1,46),(2,131956831846515),(3,105560699953184),(4,1139537161642467360),(6,15975173127649660035104),(7,58830448975883),(8,9298276029010155413536),(16,59488064575352934304170806822050816103),(19,68727597850721),(20,103372308171035332005748823),(25,138554170261660),(26,34760380886608623366832150),(31,586846450401634976841080094856),(36,3858418221483378254511813962573870505193111575),(38,8264686343804548554784),(39,76473192207307014848250063),(40,33),(41,623996742093032377857737351310),(64,1843357),(71,13651644583309427793939),(73,15099756558),(74,28110587807869520008265734),(86,37783396267782815871025167),(87,136354543034525),(94,1777779),(98,3172948079714691530758),(101,138553498206240),(109,43435071758365),(111,2072769),(114,1085491219147202705),(118,2072604),(121,11878801440),(123,136904298438801),(126,1581237),(137,4192877678203384614502672933163984582332842065),(149,113652235457531251960594505),(177,31131758528153741401669642),(184,43433863675930),(187,1581213),(191,864735114222420015),(205,4362534944),(211,1342130966025822218),(216,2147663886),(217,1581229),(219,2147663891),(225,2072749),(238,307043890308155370335036063782),(254,12885295136),(259,1581224),(260,168229104672791),(271,132504104632497),(292,132506923581613),(293,463918595677175822),(299,111834936590387714158649426),(301,175934745739296),(302,238057152708640),(303,16979951784),(305,517972787999858726),(311,16980377632),(313,1085497266461343889),(334,208923651973228),(335,1693419988130267224),(353,175926222979104),(358,1693419988130267192),(382,1558369174517866583),(468,4243124979158011674630),(476,106114214731921),(482,208915598835820),(486,139103321661585),(512,136352327991353),(523,3481903),(566,128658296430691),(581,15436898419),(604,11806479223652350337056),(606,297139463225581012236298698758),(607,53332488683552),(638,413),(647,432),(650,420),(655,428),(670,424),(693,136354878636147),(709,517972787932479526),(710,63779392733266),(734,222652312666118),(735,224851335921670),(738,3514655),(748,3383583),(758,3579082729848245190685),(762,3186987),(768,238048629882912),(778,63228093325338),(785,2147721230),(793,68725987016736),(796,4966318099),(799,3514703),(805,3514711),(808,1085497268139204777),(810,12987052816778924843040),(811,3514715),(817,3514721),(818,68725986951200),(826,3481959),(852,35737282281489),(881,544988887064903712),(884,14362542103),(895,3925385792954751072662623437688258224564846598),(931,1085495067438088337),(937,1504245711217672239),(938,1761394),(940,208923115102324),(978,131945757794336),(1021,136354475982937),(1048,3449203),(1078,3481963),(1101,9664061455),(1146,157236001480729),(1153,8389558369),(1209,32039633624114613744893979),(1229,1747432393037717551),(1232,27179311110),(1234,1819489987075645487),(1258,1892466),(1290,9298280541963685331113),(1310,13824811023),(1329,136347831410803),(1334,68727597850716),(1346,1837537373954220104),(1350,1013428677307007121),(1355,9335137998015349260457),(1367,222654258888719),(1380,1121524412400894064),(1392,1121528812259319953),(1404,563016480384884768),(1429,157232109068302),(1477,2039922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x9cc0af818f007d 0x2e0bb87470716 0x1bca00ac75909c1 0x240c3118711015e) (w 0x1bca00bc71d14c6 0x354062817701d6 0x6604682cd053e 0x12542c683a90ea5)) (q (w 0x59400c84b30926 0x13f4352851f0c7e 0x46400b81e30e1a 0x298c38d83d50362) (w 0x105c28f85c50e3a 0x2c44d40178a7a 0x64c00b8055147a 0x298c27e86af002a))) (q (q (w 0xc389821f0e3a 0x15ac24582490012 0x5944d0400b800a 0x78c01d81a6802b) (w 0x26944cd85f5002a 0x134408c860103ea 0x147c2e2850f0e16 0x18e200ac53d082e)) (q (w 0x5e1c5835b0606 0x5402a8a3d015a 0x1aa430b86c70972 0x1c74385871b09fa) (w 0x14001800b0e26 0xcb404a400b8012 0x162a00cca6d078a 0x3c00c81650026)))) (q (q (q (w 0x147c2e281b10232 0x14f433a812b0d5e 0x29b200cc4fd0d4a 0x14c2df8711150a) (w 0x154030805d147a 0x14dc09580970032 0x11b438d8a630e2a 0x20c438982570e3a)) (q (w 0x14f428a86a50cea 0x14001800b09fa 0x139c14e400b8012 0x6e13686510b0e) (w 0x1c4416280130dfd 0x14b41b0839902fe 0x464046860103e6 0x18fc2e2850f0362))) (q (q (w 0x1aa4363851f0cc6 0x2b843868a3d0e16 0x6c38586a90d8e 0x1434124815f1592) (w 0x1c2a00ec4fd0d5e 0x14dc10482c30366 0x185c0de81630a92 0x180c28a883109fa)) (q (w 0x972000c1650002 0x2b2450a801b03e6 0x6e38e850d02be 0x4c17481790979) (w 0x7e2c5826303c2 0x3c00f80010035 0x14340d88119011e 0x143c05e871d0ada))))) (q (q (q (q (w 0x13f4357851f0b8a 0x1454418853d082e 0x638a846d0e26 0x28f444d838b0041) (w 0x1c54000801b80aa 0x2f429e8675003a 0x2400587130e3a 0x144002848b0006)) (q (w 0x1c5c07e80068003 0x77a002c0030002 0x972004c53d082e 0x2aba005c50f01fa) (w 0x15451e889b002e 0x3f43858015134a 0x1400082410016 0x58a005c0030e26))) (q (q (w 0x6c40cf8197011e 0x14f420b800903c2 0x6a004c5151062 0x5638a853d0cea) (w 0x7c38581f502c5 0x1434120856d01fa 0x95c5318018802f 0x23c00780170e36)) (q (w 0x540d881190012 0x147c2e282410e3a 0x1454418853d082e 0x5638a846d0e26) (w 0xb0426d800d0b15 0xe2c1ad835d0606 0x15451e889b0e16 0x143c120800901fa)))) (q (q (q (w 0x11b4389853d10da 0x4c24e40098e2a 0x23c00785bd02c6 0x147c2e281b10232) (w 0x1454418853d0cea 0x7640ee849c801b 0x7d44d2800d03b6 0x162400480fd0e16)) (q (w 0x1c4c2368715002a 0x14005853d0cea 0x14400082410006 0xc06f80068003) (w 0xf3402640058e2e 0x6c42b4870f0dd2 0x1c2c00186a90d8e 0x42b080df0e36))) (q (q (w 0x13c014835c8013 0x226c02a85610716 0x15a4387851f0c96 0x2f40008009147a) (w 0x37c38587a50006 0x2a5c12f40098006 0x1c2c00281c301e6 0x16000800901be)) (q (w 0x1c4401385610e35 0xc51e80930e3a 0x10d2004c0050002 0xdb430a83ef12e6) (w 0x110c31983ad05d6 0x147c32b83430cca 0x400485690e1e 0x2e26880050e3a)))))) (q (q (q (q (w 0x195c00582fd0e21 0x42b4870f0a3e 0x122005c0050e3a 0x110c1d6803506da) (w 0x123c38886650196 0x147c32b85c50686 0x1c742b4870f0e2e 0x195c00582fd0e2a)) (q (w 0x1438e87170a3e 0x400485690e1e 0x1b8c08986548013 0x1c6c38787110ff6) (w 0x1a9432b82fd14c6 0x158427e851f0cba 0x15a438780090a1a 0x424780050e3a))) (q (q (w 0x1606081b68003 0x1d54000c0510001 0x2e00089d48013 0x2e2a006c0db0de5) (w 0x10040cd400f8002 0x37c028870b001e 0x5620186328027 0x1bcc3aa88f50e1d)) (q (w 0x171400a87110102 0x1b7438d871d0a3e 0x1440008013001e 0x1c5c00380028027) (w 0x5c4218824a800f 0x1c3451e87fb097e 0x2438787110e26 0x2e007800b0006)))) (q (q (q (w 0x1c4407684450bd9 0x5600780090ff6 0x7cc0fc82730d8d 0xc385800b002a) (w 0x1c72003c00709ee 0x1c2c388871b15f2 0x1c32003c00f000e 0x1c0018081001a)) (q (w 0x394363400b8e16 0x2c0fe81f90f4a 0x1c00980030e16 0x44388400780a2) (w 0x144007800104de 0x1c2c35486c68003 0x400983cd0006 0x3dc54680328017))) (q (q (w 0x10940058007029a 0x2caa003c0010026 0x96c37986170bb2 0x1b1c02c81f90102) (w 0x3e44d8092801b 0x4003800d0e15 0x1405640078006 0x1c3c049871b0e3a)) (q (w 0xc003870b0012 0x16028800b0002 0x4c00283b9040d 0x140078002800b) (w 0x510002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h31 h55 h59 h61 h79 h91 h94 h95 h109 h119 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3964 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2573906 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1197,Z2241,Z3553⟩,⟨Z398,(R u94 Z1478 94),(R (R Z2486 u111 111) u128 128),Z3803⟩,⟨Z652,(R u98 Z1841 98),Z2793,Z3956⟩,⟨(R u82 Z999 82),Z2042,(R u123 Z3105 123),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1225,Z2266,Z3632⟩,⟨(R u65 Z443 65),(R u94 Z1542 94),(R u123 Z2628 123),Z3848⟩,⟨(R u15 Z778 15),(R u34 Z1906 34),Z2897,Z4053⟩,⟨Z1043,Z2063,(R u63 Z3266 63),Z1043⟩⟩,⟨⟨(R u65 Z231 65),Z1288,(R u45 Z2331 45),Z3690⟩,⟨(R u15 Z525 15),Z1746,Z2679,Z3885⟩,⟨Z815,(R u98 Z1950 98),Z2965,Z4077⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3328,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z317 15),Z1414,Z2375,Z3760⟩,⟨Z614,(R Z1796 u97 97),(R (R Z2748 u119 119) u125 125),Z3928⟩,⟨Z917,Z2011,(R u127 (R u123 Z3049 123) 127),Z4137⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3465,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1202,Z2250,Z3582⟩,⟨Z405,(R u94 Z1528 94),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3810⟩,⟨(R Z694 u30 30),(R u45 Z1866 45),(R Z2804 u114 114),(R (R Z4034 u27 27) u91 91)⟩,⟨(R u82 Z1009 82),Z2046,Z3177,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1229,Z2273,Z3641⟩,⟨Z455,(R u94 Z1552 94),(R u123 Z2635 123),Z3861⟩,⟨(R u15 Z782 15),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z4060⟩,⟨Z1051,(R u45 Z2070 45),(R u63 Z3270 63),Z1051⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1303 18),(R u45 Z2337 45),Z3721⟩,⟨Z547,Z1764,Z2692,Z3902⟩,⟨Z819,(R (R Z1979 u47 47) u55 55),Z2972,Z4108⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u98 Z2148 98),Z3341,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z329,Z1436,(R Z2380 u109 109),Z3765⟩,⟨Z618,(R u34 Z1802 34),Z2755,Z3935⟩,⟨Z949,Z2020,(R u127 (R u123 Z3061 123) 127),Z4153⟩,⟨(R Z1176 u95 95),(R u123 Z2216 123),Z3491,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1213,Z2255,Z3595⟩,⟨(R u1 Z421 1),(R u94 Z1533 94),Z2597,Z3826⟩,⟨(R u94 Z716 94),(R Z1875 u33 33),Z2871,(R (R Z4041 u27 27) u91 91)⟩,⟨Z1021,Z2053,(R (R Z3201 u30 30) u61 61),Z1021⟩⟩,⟨⟨(R Z190 u66 66),Z1241,(R u45 Z2285 45),Z3661⟩,⟨Z489,(R Z1631 u31 31),Z2653,Z3874⟩,⟨(R u15 Z786 15),(R u98 Z1936 98),Z2922,Z4064⟩,⟨Z1064,Z2080,(R u63 Z3274 63),Z1064⟩⟩,⟨⟨Z288,(R u94 (R u82 Z1331 82) 94),Z2345,Z3733⟩,⟨Z571,(R Z1769 u33 33),Z2700,Z3909⟩,⟨Z823,Z1988,(R Z2991 u50 50),Z4113⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u98 Z2161 98),Z3405,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z342,Z1440,(R Z2459 u47 47),Z3786⟩,⟨(R u45 Z628 45),(R u98 Z1826 98),(R Z2776 u50 50),Z3939⟩,⟨Z970,Z2027,Z3087,Z4158⟩,⟨(R (R Z1181 u95 95) u119 119),Z2228,Z3505,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1217,Z2259,Z3615⟩,⟨Z429,(R u94 Z1538 94),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R Z1900 u97 97) u109 109),(R Z2880 u55 55),(R (R Z4047 u27 27) u91 91)⟩,⟨Z1032,Z2057,(R u94 Z3223 94),Z1032⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1256 u17 17) u27 27),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3682⟩,⟨Z512,(R u98 Z1735 98),Z2665,Z3881⟩,⟨Z790,(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z4073⟩,⟨(R Z1072 u81 81),(R (R Z2115 u97 97) u109 109),Z3321,(R Z1072 u81 81)⟩⟩,⟨⟨(R u15 Z308 15),Z1407,Z2369,Z3741⟩,⟨Z607,Z1789,(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2007 u119 119),Z3004,Z4120⟩,⟨Z1132,Z2179,Z3460,Z1132⟩⟩,⟨⟨Z353,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2479,Z3793⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1837 98),Z2782,Z3949⟩,⟨(R u18 Z983 18),Z2034,(R Z3094 u59 59),Z4164⟩,⟨Z1190,Z2235,Z3524,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1198,Z2242,Z3559⟩,⟨Z400,(R u94 Z1481 94),Z2488,Z3805⟩,⟨(R (R Z666 u79 79) u109 109),Z1852,Z2794,Z3957⟩,⟨(R u82 Z1000 82),Z2043,(R u123 Z3106 123),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1226,Z2267,Z3633⟩,⟨(R u65 Z446 65),(R u94 Z1545 94),(R u123 Z2629 123),Z3854⟩,⟨(R u15 Z779 15),(R u34 Z1910 34),Z2898,Z4054⟩,⟨(R Z1044 u17 17),Z2064,(R u63 Z3267 63),(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),(R u45 Z2332 45),Z3697⟩,⟨(R u15 Z530 15),Z1751,Z2680,Z3886⟩,⟨Z816,Z1958,Z2966,Z4078⟩,⟨(R u18 Z1088 18),(R u34 Z2132 34),Z3335,(R u18 Z1088 18)⟩⟩,⟨⟨(R u15 Z318 15),(R Z1415 u27 27),(R Z2376 u109 109),Z3762⟩,⟨Z615,Z1799,(R (R Z2750 u119 119) u125 125),Z3929⟩,⟨Z924,Z2013,(R u127 (R u123 Z3050 123) 127),Z4138⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3467,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1205,Z2252,Z3589⟩,⟨Z406,(R u94 Z1529 94),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3813⟩,⟨(R Z695 u30 30),(R u45 Z1867 45),(R Z2805 u114 114),(R (R Z4035 u27 27) u91 91)⟩,⟨(R u82 Z1010 82),Z2047,(R Z3198 u61 61),(R u82 Z1010 82)⟩⟩,⟨⟨Z139,Z1232,Z2275,Z3642⟩,⟨Z460,Z1606,(R Z2643 u119 119),Z3866⟩,⟨(R u15 Z783 15),(R u34 Z1918 34),(R (R Z2909 u119 119) u128 128),Z4061⟩,⟨Z1053,Z2074,(R u63 Z3271 63),Z1053⟩⟩,⟨⟨(R u65 Z239 65),(R Z1311 u30 30),(R u45 Z2339 45),Z3722⟩,⟨(R (R Z564 u79 79) u91 91),Z1765,(R Z2695 u114 114),Z3903⟩,⟨Z820,(R (R Z1982 u47 47) u55 55),Z2981,Z4109⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3384,(R u82 Z1109 82)⟩⟩,⟨⟨Z332,Z1437,Z2435,Z3771⟩,⟨(R u15 Z620 15),(R u34 Z1810 34),Z2762,Z3936⟩,⟨Z950,Z2021,(R u123 (R Z3068 u91 91) 123),Z4154⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2218 u111 111),Z3495,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1214,Z2256,Z3596⟩,⟨(R u1 Z423 1),(R u94 Z1534 94),Z2598,Z3829⟩,⟨(R u94 Z717 94),Z1881,Z2872,(R (R Z4044 u27 27) u91 91)⟩,⟨Z1023,Z2054,Z3220,Z1023⟩⟩,⟨⟨Z194,Z1242,(R u45 Z2294 45),Z3663⟩,⟨Z498,(R u94 Z1646 94),Z2655,Z3875⟩,⟨(R u15 Z787 15),(R u98 Z1937 98),Z2932,Z4067⟩,⟨Z1069,(R u45 Z2083 45),Z3317,Z1069⟩⟩,⟨⟨(R Z298 u66 66),(R u94 (R u82 Z1332 82) 94),Z2348,Z3735⟩,⟨Z573,Z1777,Z2710,Z3912⟩,⟨(R Z824 u79 79),Z1991,Z2992,Z4115⟩,⟨(R u82 Z1121 82),(R u98 Z2163 98),Z3424,(R u82 Z1121 82)⟩⟩,⟨⟨Z345,(R Z1441 u91 91),(R Z2460 u47 47),Z3787⟩,⟨(R u15 Z630 15),(R u98 Z1827 98),(R Z2778 u50 50),(R (R Z3944 u27 27) u91 91)⟩,⟨(R u18 Z972 18),Z2028,Z3091,Z4160⟩,⟨Z1182,Z2229,Z3506,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1218,Z2261,Z3616⟩,⟨(R u65 Z434 65),(R u94 Z1539 94),(R (R Z2619 u55 55) u59 59),Z3839⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z1903 u97 97) u109 109),(R Z2881 u55 55),(R (R Z4048 u27 27) u91 91)⟩,⟨Z1037,Z2058,(R (R Z3224 u125 125) u128 128),Z1037⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1259 u17 17) u27 27),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3683⟩,⟨(R u15 Z513 15),(R u98 Z1736 98),(R Z2670 u50 50),Z3882⟩,⟨Z793,(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61),Z4074⟩,⟨(R Z1074 u81 81),Z2117,Z3323,(R Z1074 u81 81)⟩⟩,⟨⟨(R u15 Z309 15),Z1410,Z2370,Z3756⟩,⟨Z611,Z1790,(R (R Z2726 u55 55) u61 61),Z3918⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),(R Z3015 u114 114),Z4122⟩,⟨Z1135,Z2185,Z3462,Z1135⟩⟩,⟨⟨Z378,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2482 u111 111) u128 128),Z3797⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1838 98),Z2783,Z3950⟩,⟨(R u18 Z985 18),Z2039,(R Z3096 u59 59),Z4165⟩,⟨Z1191,Z2236,Z3540,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1199,Z2243,Z3564⟩,⟨Z402,(R (R Z1499 u95 95) u125 125),Z2499,Z3806⟩,⟨Z671,(R u45 Z1854 45),Z2795,Z3960⟩,⟨(R u82 Z1007 82),Z2044,Z3111,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1227,Z2268,Z3635⟩,⟨(R u65 Z450 65),(R u94 Z1546 94),Z2630,Z3858⟩,⟨(R u15 Z780 15),(R u34 Z1911 34),Z2904,Z4056⟩,⟨(R Z1046 u17 17),(R u45 Z2065 45),(R u63 Z3268 63),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1297 18),(R u45 Z2333 45),Z3718⟩,⟨(R Z536 u27 27),Z1752,Z2690,Z3896⟩,⟨Z817,Z1962,Z2968,Z4103⟩,⟨(R u18 Z1089 18),(R u34 Z2134 34),Z3337,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z320 15),Z1432,(R Z2378 u109 109),Z3763⟩,⟨Z616,(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),Z3931⟩,⟨Z936,Z2016,(R u127 (R u123 Z3055 123) 127),Z4139⟩,⟨Z1158,(R u123 Z2204 123),Z3488,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1210,Z2253,Z3591⟩,⟨(R u1 Z417 1),(R u94 Z1530 94),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3817⟩,⟨Z701,Z1868,Z2859,(R (R Z4038 u27 27) u91 91)⟩,⟨(R u82 Z1011 82),Z2051,(R (R Z3199 u30 30) u61 61),(R u82 Z1011 82)⟩⟩,⟨⟨Z173,Z1233,(R u45 Z2281 45),Z3644⟩,⟨Z469,(R (R Z1629 u30 30) u31 31),Z2647,Z3868⟩,⟨(R u15 Z784 15),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128),Z4062⟩,⟨Z1058,(R u45 Z2076 45),(R u63 Z3272 63),Z1058⟩⟩,⟨⟨Z249,(R u94 (R u82 Z1319 82) 94),Z2341,Z3724⟩,⟨Z565,Z1766,(R Z2696 u114 114),Z3906⟩,⟨Z821,(R (R Z1983 u47 47) u55 55),(R Z2989 u50 50),Z4110⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u98 Z2157 98),Z3385,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨Z333,Z1438,(R Z2457 u47 47),Z3773⟩,⟨(R u15 Z621 15),(R u34 Z1811 34),Z2767,Z3937⟩,⟨Z962,Z2025,Z3071,Z4156⟩,⟨(R (R Z1179 u95 95) u119 119),Z2223,Z3496,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1215,Z2257,Z3613⟩,⟨(R u1 Z424 1),(R u94 Z1535 94),Z2604,Z3830⟩,⟨(R u15 Z735 15),Z1882,Z2875,(R (R Z4045 u27 27) u91 91)⟩,⟨Z1025,Z2055,(R u94 Z3221 94),Z1025⟩⟩,⟨⟨(R u1 Z205 1),Z1245,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3670⟩,⟨Z501,(R (R Z1657 u95 95) u128 128),Z2656,Z3879⟩,⟨Z788,(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),Z4068⟩,⟨(R Z1070 u81 81),(R Z2088 u33 33),Z3318,(R Z1070 u81 81)⟩⟩,⟨⟨Z300,Z1394,Z2367,Z3738⟩,⟨Z575,Z1778,(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨(R Z825 u79 79),Z1997,Z2997,Z4118⟩,⟨Z1129,Z2170,Z3451,Z1129⟩⟩,⟨⟨(R Z348 u79 79),(R Z1442 u91 91),Z2472,Z3789⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1828 98),(R Z2779 u50 50),Z3945⟩,⟨(R u18 Z974 18),Z2029,(R Z3092 u59 59),Z4162⟩,⟨Z1184,Z2230,Z3517,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1222,Z2262,Z3618⟩,⟨(R u65 Z437 65),(R u94 Z1540 94),(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1904 u97 97) u109 109),(R Z2883 u55 55),(R (R Z4049 u27 27) u91 91)⟩,⟨Z1038,Z2059,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1038⟩⟩,⟨⟨(R u1 Z212 1),Z1280,Z2329,Z3684⟩,⟨(R u15 Z517 15),(R u98 Z1739 98),(R Z2673 u50 50),Z3883⟩,⟨Z796,(R u98 Z1948 98),(R u123 Z2940 123),Z4075⟩,⟨Z1076,(R u34 Z2119 34),Z3325,Z1076⟩⟩,⟨⟨(R u15 Z314 15),Z1412,Z2371,Z3758⟩,⟨Z612,(R Z1794 u97 97),Z2736,(R (R Z3923 u27 27) u91 91)⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),(R Z3016 u114 114),Z4135⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3463,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z387,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2484 u111 111) u128 128),Z3799⟩,⟨(R u45 Z637 45),(R u98 Z1839 98),Z2787,Z3952⟩,⟨(R u82 Z997 82),Z2040,(R u123 Z3099 123),Z4166⟩,⟨Z1192,Z2239,Z3543,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1200,Z2247,Z3581⟩,⟨Z404,(R u94 Z1527 94),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3808⟩,⟨(R Z692 u30 30),(R u45 Z1860 45),(R Z2802 u114 114),(R (R Z4017 u27 27) u91 91)⟩,⟨(R u82 Z1008 82),Z2045,(R Z3123 u128 128),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1228,Z2269,Z3639⟩,⟨(R u65 Z452 65),(R u94 Z1551 94),(R u123 Z2634 123),Z3860⟩,⟨(R u15 Z781 15),(R u34 Z1912 34),(R (R Z2906 u119 119) u128 128),Z4059⟩,⟨(R Z1048 u17 17),Z2067,(R u63 Z3269 63),(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1302 18),(R u45 Z2335 45),Z3719⟩,⟨Z542,Z1763,Z2691,(R (R Z3901 u27 27) u91 91)⟩,⟨Z818,Z1971,Z2969,Z4105⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3339,(R u82 Z1103 82)⟩⟩,⟨⟨Z323,Z1433,(R Z2379 u109 109),Z3764⟩,⟨Z617,(R u34 Z1801 34),Z2753,Z3934⟩,⟨(R (R Z938 u17 17) u27 27),Z2019,(R u127 (R u123 Z3056 123) 127),Z4140⟩,⟨Z1167,(R u123 Z2210 123),Z3489,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1212,Z2254,Z3594⟩,⟨(R u1 Z420 1),(R u94 Z1532 94),Z2594,Z3823⟩,⟨(R u94 Z713 94),(R u45 Z1872 45),Z2870,(R (R Z4039 u27 27) u91 91)⟩,⟨(R u82 Z1012 82),Z2052,(R (R Z3200 u30 30) u61 61),(R u82 Z1012 82)⟩⟩,⟨⟨Z184,Z1234,(R u45 Z2283 45),Z3651⟩,⟨Z486,(R (R Z1630 u30 30) u31 31),Z2652,Z3873⟩,⟨(R u15 Z785 15),(R u98 Z1932 98),Z2912,Z4063⟩,⟨Z1063,(R u45 Z2077 45),(R u63 Z3273 63),Z1063⟩⟩,⟨⟨Z261,(R u94 (R u82 Z1325 82) 94),Z2343,Z3726⟩,⟨Z568,(R Z1768 u33 33),(R Z2697 u114 114),Z3907⟩,⟨Z822,(R (R Z1984 u47 47) u55 55),(R Z2990 u50 50),Z4112⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3392,(R u82 Z1115 82)⟩⟩,⟨⟨Z336,Z1439,(R Z2458 u47 47),Z3774⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z1813 34),Z2768,Z3938⟩,⟨(R (R Z967 u81 81) u91 91),Z2026,Z3085,Z4157⟩,⟨(R (R Z1180 u95 95) u119 119),Z2224,Z3500,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1216,Z2258,Z3614⟩,⟨(R u1 Z426 1),(R u94 Z1536 94),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1894,Z2878,(R (R Z4046 u27 27) u91 91)⟩,⟨Z1027,Z2056,(R u94 Z3222 94),Z1027⟩⟩,⟨⟨(R u1 Z206 1),Z1254,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3680⟩,⟨(R Z510 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2664,Z3880⟩,⟨Z789,(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z4070⟩,⟨(R Z1071 u81 81),Z2094,Z3319,(R Z1071 u81 81)⟩⟩,⟨⟨(R u15 Z302 15),Z1406,Z2368,Z3739⟩,⟨Z601,Z1779,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨(R Z827 u79 79),(R (R Z2005 u111 111) u119 119),Z3003,Z4119⟩,⟨Z1130,Z2174,Z3456,Z1130⟩⟩,⟨⟨(R Z352 u79 79),Z1447,Z2476,Z3791⟩,⟨(R u15 Z632 15),(R u98 Z1836 98),Z2781,Z3946⟩,⟨(R u18 Z981 18),Z2031,(R Z3093 u59 59),Z4163⟩,⟨Z1187,Z2233,Z3521,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1223,Z2265,Z3619⟩,⟨(R u65 Z440 65),(R u94 Z1541 94),Z2624,Z3842⟩,⟨Z777,Z1905,(R Z2884 u55 55),Z4050⟩,⟨Z1039,Z2060,(R u63 Z3265 63),Z1039⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1285 u81 81) u91 91),(R u45 Z2330 45),Z3686⟩,⟨(R u15 Z519 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2678,Z3884⟩,⟨Z814,(R u98 Z1949 98),(R u123 Z2953 123),Z4076⟩,⟨(R u18 Z1077 18),(R u34 Z2122 34),Z3327,(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z315 15),Z1413,Z2374,Z3759⟩,⟨Z613,(R Z1795 u97 97),(R (R Z2747 u119 119) u125 125),Z3925⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3045 123) 127),Z4136⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3464,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z388,(R (R Z1473 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3800⟩,⟨Z650,(R u98 Z1840 98),Z2788,Z3955⟩,⟨(R u82 Z998 82),Z2041,(R u123 Z3100 123),Z4167⟩,⟨Z1196,Z2240,Z3546,Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
