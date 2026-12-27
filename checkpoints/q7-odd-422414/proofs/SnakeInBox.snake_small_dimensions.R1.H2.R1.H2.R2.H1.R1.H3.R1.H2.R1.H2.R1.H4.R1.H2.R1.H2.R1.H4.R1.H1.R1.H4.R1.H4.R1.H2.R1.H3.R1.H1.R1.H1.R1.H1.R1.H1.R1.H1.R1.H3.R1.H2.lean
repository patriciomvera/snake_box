import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2394460 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136901614297241) (lf 1711438234930348092) (lf 141838208024582)) (node (lf 97317584773263) (lf 12322848423588720590862) (lf 3424615) (lf 97317584773263)) (node (lf 87971601793166) (lf 66526963769369) (lf 87971601793166) (lf 87971601793166)) (node (lf 11879686315) (lf 127008828350631) (lf 11879686315) (lf 11879686315))) (node (node (lf 110511187370119) (lf 4228309023) (lf 3449251) (lf 110511187370119)) (node (lf 99516339626131) (lf 62127843434513) (lf 3187075) (lf 99516339626131)) (node (lf 88521357631641) (lf 6241804315) (lf 88521357631641) (lf 88521357631641)) (node (lf 96768768655502) (lf 15906463915) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 95118293082253) (lf 1035941177416278150) (lf 3440943) (lf 95118293082253)) (node (lf 828750302635262088) (lf 132506252353737) (lf 1179664) (lf 828750302635262088)) (node (lf 1368103) (lf 121510263619740) (lf 1368103) (lf 1368103)) (node (lf 1466419) (lf 13577380161131920359472) (lf 1466419) (lf 1466419))) (node (node (lf 113809185431691) (lf 113263389532298) (lf 3359055) (lf 113809185431691)) (node (lf 86871888846986) (lf 14295916693) (lf 1884262) (lf 86871888846986)) (node (lf 7046897705) (lf 123709823844560) (lf 7046897705) (lf 7046897705)) (node (lf 11437260579666835947542) (lf 16443408564) (lf 11437260579666835947542) (lf 11437260579666835947542)))) (node (node (node (lf 9799024774) (lf 1116994424494424216) (lf 210015311609918) (lf 9799024774)) (node (lf 6493974569610265067656) (lf 114912858267791) (lf 3408241) (lf 6493974569610265067656)) (node (lf 10671571086) (lf 15101272265) (lf 10671571086) (lf 10671571086)) (node (lf 15906250925) (lf 1908841) (lf 15906250925) (lf 15906250925))) (node (node (lf 900812294115631238) (lf 1745097) (lf 3383707) (lf 900812294115631238)) (node (lf 954862087519248530) (lf 123709085573325) (lf 3416479) (lf 954862087519248530)) (node (lf 123705863954585) (lf 1810525) (lf 123705863954585) (lf 123705863954585)) (node (lf 11215841098488869093392) (lf 1941613) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 918828891648401546) (lf 13490512009) (lf 3359031) (lf 918828891648401546)) (node (lf 972878685320454280) (lf 8855446076609906966728) (lf 113259898847256) (lf 972878685320454280)) (node (lf 100617059377319) (lf 778271) (lf 100617059377319) (lf 100617059377319)) (node (lf 12081062034) (lf 132506990739664) (lf 12081062034) (lf 12081062034))) (node (node (lf 113811198713999) (lf 14832738507) (lf 3391835) (lf 113811198713999)) (node (lf 121506572181645) (lf 16443416725) (lf 136353267253326) (lf 121506572181645)) (node (lf 15637749927) (lf 1013430876934635680) (lf 15637749927) (lf 15637749927)) (node (lf 12349530290) (lf 13872528070710125199416) (lf 12349530290) (lf 12349530290)))) (node (node (node (lf 11208351879) (lf 499765) (lf 8658034801) (lf 11208351879)) (node (lf 7674638256168252850312) (lf 114363102478478) (lf 3506545) (lf 7674638256168252850312)) (node (lf 53328528793629) (lf 14564270233) (lf 53328528793629) (lf 53328528793629)) (node (lf 11142112670088899641358) (lf 66528037642281) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 10403029131) (lf 56630151028807) (lf 3473695) (lf 10403029131)) (node (lf 30238650327059) (lf 132505178595529) (lf 3359103) (lf 30238650327059)) (node (lf 123705863938193) (lf 6510321693) (lf 123705863938193) (lf 123705863938193)) (node (lf 132503030849705) (lf 16175177933) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 25840603766799) (lf 15638143177) (lf 3391803) (lf 25840603766799)) (node (lf 2080595987) (lf 696403) (lf 1294366) (lf 2080595987)) (node (lf 127005875364007) (lf 53332287299617) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443154611) (lf 7852417075) (lf 16443154611) (lf 16443154611))) (node (node (lf 96217938911367) (lf 14027432077) (lf 3375457) (lf 96217938911367)) (node (lf 8117414157133615939724) (lf 1769682) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15637881001) (lf 1892455) (lf 15637881001) (lf 15637881001)) (node (lf 1515577) (lf 136905574121688) (lf 1515577) (lf 1515577)))) (node (node (node (lf 13745036271623) (lf 516151) (lf 3187075) (lf 13745036271623)) (node (lf 12013756563) (lf 53331750412365) (lf 3375481) (lf 12013756563)) (node (lf 18143888220177) (lf 136904298930377) (lf 18143888220177) (lf 18143888220177)) (node (lf 97318524477583) (lf 136905372803241) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 11476885643) (lf 13490512007) (lf 3195173) (lf 11476885643)) (node (lf 119307280490633) (lf 132505178595473) (lf 3473791) (lf 119307280490633)) (node (lf 1417385) (lf 6510321693) (lf 1417385) (lf 1417385)) (node (lf 797232803100295312) (lf 131957301805228) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 43432789794823) (lf 5302214667) (lf 3547567) (lf 43432789794823)) (node (lf 253979) (lf 1744981) (lf 123157516910646) (lf 253979)) (node (lf 1035927981128999046) (lf 106390194929471083827036192) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16443154581) (lf 2007157) (lf 16443154581) (lf 16443154581))) (node (node (lf 6420178585566483398790) (lf 44535523139599) (lf 3514795) (lf 6420178585566483398790)) (node (lf 86441664369572614550798358) (lf 66526963769429) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 3154468875) (lf 1612345298024710182) (lf 3154468875) (lf 3154468875)) (node (lf 11511025036863824265240) (lf 136904768684216) (lf 11511025036863824265240) (lf 11511025036863824265240))))) (node (node (node (node (lf 1138823) (lf 136901614280857) (lf 1056863) (lf 1138823)) (node (lf 114908697043081) (lf 12322848423038629232654) (lf 3457383) (lf 114908697043081)) (node (lf 10738720922) (lf 15101272277) (lf 10738720922) (lf 10738720922)) (node (lf 12684992683) (lf 127558852821158) (lf 12684992683) (lf 12684992683))) (node (node (lf 92919001391241) (lf 4228243487) (lf 3482023) (lf 92919001391241)) (node (lf 99516339658901) (lf 62128917192781) (lf 3219847) (lf 99516339658901)) (node (lf 88521357631633) (lf 1558297154291384346) (lf 88521357631633) (lf 88521357631633)) (node (lf 96218677297294) (lf 1859755) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 112710479126669) (lf 14027399367) (lf 3457327) (lf 112710479126669)) (node (lf 972865490711117960) (lf 123709085524113) (lf 136349106503696) (lf 972865490711117960)) (node (lf 30239724216359) (lf 794719) (lf 30239724216359) (lf 30239724216359)) (node (lf 450611) (lf 132507057856721) (lf 450611) (lf 450611))) (node (node (lf 87420906365063) (lf 7315497035) (lf 3457359) (lf 87420906365063)) (node (lf 85772310036618) (lf 14832836821) (lf 1966192) (lf 85772310036618)) (node (lf 11879653543) (lf 123709823844512) (lf 11879653543) (lf 11879653543)) (node (lf 11437260579116744491030) (lf 2039929) (lf 11437260579116744491030) (lf 11437260579116744491030)))) (node (node (node (lf 2617434119) (lf 1414164371881738266) (lf 1056889) (lf 2617434119)) (node (lf 7674566190327676371080) (lf 113813078204559) (lf 3441009) (lf 7674566190327676371080)) (node (lf 1318945) (lf 16711950553) (lf 1318945) (lf 1318945)) (node (lf 15906349229) (lf 66528037642343) (lf 15906349229) (lf 15906349229))) (node (node (lf 900812294652502150) (lf 1745101) (lf 3522833) (lf 900812294652502150)) (node (lf 17044108140563) (lf 132505178595533) (lf 3441021) (lf 17044108140563)) (node (lf 123705863954577) (lf 6510321749) (lf 123705863954577) (lf 123705863954577)) (node (lf 97318524526737) (lf 7584194637) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 918828892453707914) (lf 14564335817) (lf 3522871) (lf 918828892453707914)) (node (lf 1269787) (lf 8265082710607389065360) (lf 1277980) (lf 1269787)) (node (lf 127005338443943) (lf 6375989279) (lf 127005338443943) (lf 127005338443943)) (node (lf 12416622771) (lf 132506990739632) (lf 12416622771) (lf 12416622771))) (node (node (lf 96217938911371) (lf 15906480331) (lf 3473755) (lf 96217938911371)) (node (lf 6936696433977169445004) (lf 14564352199) (lf 136354475212896) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 1859683) (lf 12416589993) (lf 12416589993)) (node (lf 101167352135846) (lf 13872528070710125068344) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 13355835527) (lf 499757) (lf 8658034785) (lf 13355835527)) (node (lf 7674638256168252833928) (lf 114363102445710) (lf 3359091) (lf 7674638256168252833928)) (node (lf 18144022437905) (lf 16711884953) (lf 18144022437905) (lf 18144022437905)) (node (lf 11142112669538808283150) (lf 136905372803303) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 13624254603) (lf 56630151012359) (lf 3490079) (lf 13624254603)) (node (lf 30238650327047) (lf 114912858284177) (lf 3383707) (lf 30238650327047)) (node (lf 725166411895472272) (lf 761885) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 132503030849681) (lf 16175177901) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 43432789811215) (lf 8560262142083443769480) (lf 3506491) (lf 43432789811215)) (node (lf 2080595987) (lf 679955) (lf 123155906297886) (lf 2080595987)) (node (lf 127005338427527) (lf 106390194929471084095537232) (lf 127005338427527) (lf 127005338427527)) (node (lf 12685090997) (lf 203417436569650) (lf 12685090997) (lf 12685090997))) (node (node (lf 113810124955783) (lf 15906611405) (lf 3408225) (lf 113810124955783)) (node (lf 8117414155484147122316) (lf 1769670) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8560118009301034123400) (lf 57731273482279) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 66524279136309) (lf 136905574121656) (lf 66524279136309) (lf 66524279136309)))) (node (node (node (lf 40133852274697) (lf 516143) (lf 3326211) (lf 40133852274697)) (node (lf 14161240211) (lf 53331750412361) (lf 3408249) (lf 14161240211)) (node (lf 53328528777241) (lf 123709622395033) (lf 53328528777241) (lf 53328528777241)) (node (lf 96218744414351) (lf 1080992019110232232) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 13624369291) (lf 15503843527) (lf 3309861) (lf 13624369291)) (node (lf 119307817394313) (lf 132506252353741) (lf 3506559) (lf 119307817394313)) (node (lf 1482921) (lf 123709890928797) (lf 1482921) (lf 1482921)) (node (lf 1080961229026328720) (lf 1974385) (lf 1080961229026328720) (lf 1080961229026328720))) (node (node (lf 43433863667727) (lf 13893214411) (lf 3178821) (lf 43433863667727)) (node (lf 87421711769747) (lf 14564368595) (lf 136351656640566) (lf 87421711769747)) (node (lf 1035927981531652230) (lf 106390194929469984315408416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1499191) (lf 991349) (lf 1499191) (lf 1499191))) (node (node (lf 7600842263877932630150) (lf 12322848423588720623686) (lf 3539297) (lf 7600842263877932630150)) (node (lf 86441664369572614550798350) (lf 53332287332377) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11745468587) (lf 128108608643271) (lf 11745468587) (lf 11745468587)) (node (lf 101717107974297) (lf 7852630109) (lf 101717107974297) (lf 101717107974297))))) (node (node (node (node (lf 1204359) (lf 833265998702641304) (lf 1056831) (lf 1204359)) (node (lf 97317584773257) (lf 114912858300615) (lf 3309933) (lf 97317584773257)) (node (lf 87971601793166) (lf 16711885013) (lf 87971601793166) (lf 87971601793166)) (node (lf 11611234445) (lf 127558852591782) (lf 11611234445) (lf 11611234445))) (node (node (lf 110511187435657) (lf 178126521466952) (lf 3514795) (lf 110511187435657)) (node (lf 117108525703317) (lf 62128917192777) (lf 3375485) (lf 117108525703317)) (node (lf 123705863954589) (lf 1558297154291318810) (lf 123705863954589) (lf 123705863954589)) (node (lf 1450033) (lf 1663147) (lf 1450033) (lf 1450033))) (node (node (lf 112711552868493) (lf 14564270279) (lf 3522863) (lf 112711552868493)) (node (lf 972878685320454292) (lf 132505178546321) (lf 100065759117336) (lf 972878685320454292)) (node (lf 30239724199943) (lf 6510338127) (lf 30239724199943) (lf 30239724199943)) (node (lf 417811) (lf 132507057660081) (lf 417811) (lf 417811))) (node (node (lf 96217938927759) (lf 7315529805) (lf 3490127) (lf 96217938927759)) (node (lf 86871821664394) (lf 16443449557) (lf 2031736) (lf 86871821664394)) (node (lf 12416524455) (lf 123709823778976) (lf 12416524455) (lf 12416524455)) (node (lf 101717107957927) (lf 66528306077785) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 11208302727) (lf 1414164371210584090) (lf 1056881) (lf 11208302727)) (node (lf 7674638247921714299016) (lf 114363102478534) (lf 3457393) (lf 7674638247921714299016)) (node (lf 18144022470681) (lf 15101272217) (lf 18144022470681) (lf 18144022470681)) (node (lf 1433647) (lf 66527500755017) (lf 1433647) (lf 1433647))) (node (node (lf 900812294652559497) (lf 14228750536) (lf 3359007) (lf 900812294652559497)) (node (lf 17044108140551) (lf 114912858316945) (lf 3473789) (lf 17044108140551)) (node (lf 88521223381137) (lf 6510321741) (lf 88521223381137) (lf 88521223381137)) (node (lf 132503030849709) (lf 7584194605) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 1171471) (lf 15638077641) (lf 3211577) (lf 1171471)) (node (lf 2080612379) (lf 8855378520966094717072) (lf 123155772080156) (lf 2080612379)) (node (lf 127005875314855) (lf 1843297) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685058227) (lf 132506990543024) (lf 12685058227) (lf 12685058227))) (node (node (lf 113810124955787) (lf 14832771277) (lf 3490139) (lf 113810124955787)) (node (lf 8117288054694580748428) (lf 14497235142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15637815465) (lf 23757373539) (lf 15637815465) (lf 15637815465)) (node (lf 12349530278) (lf 13872528070709319761976) (lf 12349530278) (lf 12349530278)))) (node (node (node (lf 13356032135) (lf 499741) (lf 8657969249) (lf 13356032135)) (node (lf 10403094675) (lf 113813011087502) (lf 3391859) (lf 10403094675)) (node (lf 53328528793625) (lf 136904298930389) (lf 53328528793625) (lf 53328528793625)) (node (lf 97318524510375) (lf 136904835915945) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 10403045515) (lf 13893181639) (lf 3522847) (lf 10403045515)) (node (lf 1253401) (lf 132506252353743) (lf 3408255) (lf 1253401)) (node (lf 1008894837687255184) (lf 6510321749) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 132503030833297) (lf 15906480301) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 43433863553039) (lf 1663051) (lf 3522875) (lf 43433863553039)) (node (lf 2080595979) (lf 14295916691) (lf 1425454) (lf 2080595979)) (node (lf 127005875298439) (lf 106390194929471084095537184) (lf 127005875298439) (lf 127005875298439)) (node (lf 12416622741) (lf 203417436438578) (lf 12416622741) (lf 12416622741))) (node (node (lf 113811198697607) (lf 8707854109071898132620) (lf 3440993) (lf 113811198697607)) (node (lf 8117414157133615890572) (lf 1720518) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1400875) (lf 57731273252903) (lf 1400875) (lf 1400875)) (node (lf 66524279136297) (lf 136905573990584) (lf 66524279136297) (lf 66524279136297)))) (node (node (node (lf 84122371432583) (lf 516127) (lf 3350935) (lf 84122371432583)) (node (lf 14161436819) (lf 62128917192783) (lf 3424633) (lf 14161436819)) (node (lf 53328528777233) (lf 136904298930329) (lf 53328528777233) (lf 53328528777233)) (node (lf 96768768688294) (lf 1117020816129196200) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 86321394720907) (lf 13893165191) (lf 3326245) (lf 86321394720907)) (node (lf 119309428072601) (lf 123709085556881) (lf 3539327) (lf 119309428072601)) (node (lf 1482925) (lf 123709890863261) (lf 1482925) (lf 1482925)) (node (lf 1080961229026295952) (lf 13577380161132188991568) (lf 1080961229026295952) (lf 1080961229026295952))) (node (node (lf 87420906365067) (lf 113813212455051) (lf 3293509) (lf 87420906365067)) (node (lf 87421711769739) (lf 14832804051) (lf 1687630) (lf 87421711769739)) (node (lf 3825541159) (lf 123709890961569) (lf 3825541159) (lf 3825541159)) (node (lf 31339772698647) (lf 8121131061) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 7600842271574514024582) (lf 100948774286038799349235726) (lf 3342691) (lf 7600842271574514024582)) (node (lf 86441664369572614550765582) (lf 66526963769417) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11745452171) (lf 128108608643239) (lf 11745452171) (lf 11745452171)) (node (lf 136901614297269) (lf 1711438234930479196) (lf 136901614297269) (lf 136901614297269))))) (node (node (node (node (lf 1204363) (lf 1116994424628740264) (lf 778303) (lf 1204363)) (node (lf 114910844690577) (lf 114912858300559) (lf 3375473) (lf 114910844690577)) (node (lf 10738720910) (lf 14564368537) (lf 10738720910) (lf 10738720910)) (node (lf 12685025453) (lf 127008761233574) (lf 12685025453) (lf 12685025453))) (node (node (lf 900803498022609030) (lf 1679561) (lf 3547567) (lf 900803498022609030)) (node (lf 954862087250813074) (lf 62128917192721) (lf 3391869) (lf 954862087250813074)) (node (lf 88521357598865) (lf 1558297153620230170) (lf 88521357598865) (lf 88521357598865)) (node (lf 62125695688721) (lf 129757540335786) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 774704907479523466) (lf 15638012103) (lf 3326257) (lf 774704907479523466)) (node (lf 972878684850651272) (lf 132506252353681) (lf 1245208) (lf 972878684850651272)) (node (lf 56628540203047) (lf 778319) (lf 56628540203047) (lf 56628540203047)) (node (lf 100617462112403) (lf 132506789224625) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 113810124972175) (lf 14027432139) (lf 3359067) (lf 113810124972175)) (node (lf 121508719730843) (lf 16443482325) (lf 123159127523406) (lf 121508719730843)) (node (lf 11342766217) (lf 123709555343520) (lf 11342766217) (lf 11342766217)) (node (lf 101167352135846) (lf 13872528070710125199448) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 13355786375) (lf 1548349) (lf 1056865) (lf 13355786375)) (node (lf 7674638256168252850316) (lf 936862535504150670) (lf 3482023) (lf 7674638256168252850316)) (node (lf 18144022470673) (lf 16711885001) (lf 18144022470673) (lf 18144022470673)) (node (lf 11142112670088899674126) (lf 66527500754985) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 9597722763) (lf 1630279) (lf 3408159) (lf 9597722763)) (node (lf 30238650343447) (lf 123709085573321) (lf 3506557) (lf 30238650343447)) (node (lf 123705863938201) (lf 794717) (lf 123705863938201) (lf 123705863938201)) (node (lf 97318524493969) (lf 1639371844329504812) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 43431850270727) (lf 14027399305) (lf 3359035) (lf 43431850270727)) (node (lf 237595) (lf 1728595) (lf 100066161770526) (lf 237595)) (node (lf 100617059360903) (lf 53332555735073) (lf 100617059360903) (lf 100617059360903)) (node (lf 12148170901) (lf 132506722107568) (lf 12148170901) (lf 12148170901))) (node (node (lf 113811198697611) (lf 15906513101) (lf 3318163) (lf 113811198697611)) (node (lf 8117414157133615939732) (lf 14497235142) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416524425) (lf 1884387) (lf 12416524425) (lf 12416524425)) (node (lf 12282380454) (lf 136904835801273) (lf 12282380454) (lf 12282380454)))) (node (node (node (lf 891803995215036551) (lf 12685050028) (lf 3162371) (lf 891803995215036551)) (node (lf 12013707411) (lf 1712209) (lf 3424627) (lf 12013707411)) (node (lf 53328528793617) (lf 123709622493337) (lf 53328528793617) (lf 53328528793617)) (node (lf 97318524510351) (lf 136905372803273) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 13624270987) (lf 15503794375) (lf 3178789) (lf 13624270987)) (node (lf 48932092846103) (lf 123709085573265) (lf 3441023) (lf 48932092846103)) (node (lf 160532187676712) (lf 6510321741) (lf 160532187676712) (lf 160532187676712)) (node (lf 132503030800529) (lf 132507057627309) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 43432789794827) (lf 5302231115) (lf 3350935) (lf 43432789794827)) (node (lf 2080595979) (lf 14228807826) (lf 1490998) (lf 2080595979)) (node (lf 1035923583082487942) (lf 106390194929471084095471648) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16443187381) (lf 203416228479026) (lf 16443187381) (lf 16443187381))) (node (node (lf 113811198828687) (lf 1695823) (lf 3490145) (lf 113811198828687)) (node (lf 1302559) (lf 1777753) (lf 1302559) (lf 1302559)) (node (lf 3154485291) (lf 1612345848116068390) (lf 3154485291) (lf 3154485291)) (node (lf 66524279136281) (lf 1121530463204868280) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 110510650499207) (lf 4228309039) (lf 3416479) (lf 110510650499207)) (node (lf 86321931657363) (lf 53331750412305) (lf 3449251) (lf 86321931657363)) (node (lf 53328528744465) (lf 9150593986187708924056) (lf 53328528744465) (lf 53328528744465)) (node (lf 96768768688270) (lf 1941675) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 95118293049483) (lf 15503777927) (lf 3359023) (lf 95118293049483)) (node (lf 119309428007049) (lf 132505178579089) (lf 83572547584016) (lf 119309428007049)) (node (lf 12081004712) (lf 123160135106764) (lf 12081004712) (lf 12081004712)) (node (lf 1080961228892078224) (lf 13577380161132188991536) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 96216999387275) (lf 13893197963) (lf 3342661) (lf 96216999387275)) (node (lf 86871888846994) (lf 16443416787) (lf 1835104) (lf 86871888846994)) (node (lf 3825606697) (lf 123709622460577) (lf 3825606697) (lf 3825606697)) (node (lf 11437260579666835947558) (lf 136905641074869) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 82209907429036952849072136) (lf 12322848423588720623630) (lf 3359079) (lf 82209907429036952849072136)) (node (lf 86441664369572064459407374) (lf 53332287234073) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7315365933) (lf 128108608413863) (lf 7315365933) (lf 7315365933)) (node (lf 136901614297257) (lf 1711438234930479164) (lf 136901614297257) (lf 136901614297257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b626081a709a9 0xa42277c24b0459 0xf02278c2950486 0x12cc23f44f389da) (w 0x10b6259842c89eb 0x1a427bc2ad0521 0x13ee24f849c89f3 0x13f624e849f0915)) (q (w 0x10fa27fc3110459 0x127c23a45018966 0x140e1ac8475893a 0x1022282c38b07cd) (w 0x11c2283c4290962 0x12cc25845098966 0x143620484710a17 0x13d424c450f86b2))) (q (q (w 0x113e259844e89eb 0x4dc22e846f0875 0x108c2414511844a 0x144e0b281e88907) (w 0x1024285c50b0931 0x145e13384ee8a2b 0x12cc24345198526 0xacc116451b8962)) (q (w 0x109c21a451d855a 0x14062808486886b 0x109425dc4bb0811 0x86c26a451f8866) (w 0x88611084d08a43 0xa52291c0d901f5 0xe2c27945198a32 0x1496095810689e7)))) (q (q (q (w 0x102c1ee821107fd 0xf3c13783ca87bb 0x36006802a8a4f 0x14a6121824b05e5) (w 0x90c12082ab0459 0x14b609784de8a57 0xfe2297c2db0a2d 0x1ac004431d863a)) (q (w 0x14ce23c84768a63 0xd9a231c48f08c5 0x11e423245358582 0x119e259846688cb) (w 0x1094229453788e2 0x114625484508a73 0xa3229cc53908d9 0x12dc204453b8476))) (q (q (w 0x13fe18384fe896f 0x37a29ec4230885 0x8b206fc0e1000e 0x14fe26e80e18552) (w 0x12e22a0c21d09a1 0x6442048443091e 0x111621384448887 0x129a247c15103dd)) (q (w 0x109421945438952 0x10ce18983f4884b 0x10f22a2c45b0449 0x2220ec137083a) (w 0x1ac084443d80da 0x10f621e84dc8a8f 0x11822a4c0770211 0x152e23884618966))))) (q (q (q (q (w 0x12a4234454d8502 0x153e20584e488d3 0x10c614084630861 0x1bc12e82a90521) (w 0x68a12ec009045a 0x88c26a455182a2 0xe2c1bb422389a2 0x15560e780a88aa7)) (q (w 0xbc22abc3b5074d 0x156e183855985aa 0xf341e5824d0739 0x3f628f80fc8abb) (w 0x92e1258251079d 0x1332211c4230919 0x9bc1dc448d8666 0x13f627e83ec899b))) (q (q (w 0x125a1dfc501077d 0x12cc2494497893e 0x140609081028967 0xd6a2afc16b0371) (w 0x5c4129435b88ea 0x158624c83ec88eb 0x127420084210955 0x128625084168ac7)) (q (w 0x12522b2c30107d5 0x7040f344958952 0x106420b800083cf 0x10662a18488882f) (w 0x8b2244c3db07a9 0x109c22a42b18562 0xd6c0fb8564884f 0x113c252435b8602)))) (q (q (q (w 0xa9c0d383c0889f 0x15961c583ec88ab 0x94a27ec4fd0781 0x58c0cf42538712) (w 0x15a615a83608acf 0xfc22b2c4030ac9 0x13cc1e084e50712 0x15ae1e484e289e7)) (q (w 0x8b22b6c1f709c9 0xc0c184856f84b6 0xa1e14383610ae3 0xbc411a83030459) (w 0xd24268457385ea 0x15ba2bbc1090aeb 0xbd417882350606 0x15dc01d80090136))) (q (q (w 0x9141204287850e 0x15ee17a82f10af3 0xa1c2bec34709b9 0x15fe11a82f2850f) (w 0xa1417945818612 0x8b416d82dd06c2 0xa1a142c5810ae6 0x137c2be828504d2)) (q (w 0x4414942878686 0xbcc17a82db0a2e 0xd1c26e8287002a 0x540088295050f) (w 0xbc22c1c57d0a2f 0x127c240458586ba 0xea41df8190893f 0x138c13a84ed0716)))))) (q (q (q (q (q (w 0x58c0b48527008e 0xd7426a81570272 0x1b403b8067024a 0x100c0848103009a) (w 0x160c1438141080e 0x8ec27085730552 0x13941a384dd05ea 0xd0c26f82f10616)) (q (w 0xefe2898156808f 0x137421e80770132 0x8ec15480470522 0x160c14382f50ae6) (w 0xd0c26f834709ba 0x144e0e481e8808f 0x161e0ab813b02ca 0x16262c180470136))) (q (q (w 0xfc409e82090a25 0xb7c15a839b037e 0x9740cf82910606 0x160414385890292) (w 0x4ac004803909ba 0x26c21e81070252 0x137c1a38583008e 0x8ec14a425d8686)) (q (w 0x26c21e825d0a27 0xd1c26e8583050e 0x14ec0ab425d808e 0x27429f81e902ca) (w 0x42421e807705aa 0x137c2c0804704ba 0x13742c182870686 0xabc29f4047868e)))) (q (q (q (w 0xaa42b9425d89ba 0x11e0238574850f 0x159a29fc2150995 0xb8c11645838072) (w 0x162e1a184de8b13 0x1dc1484287850e 0x11c0ad85750b1b 0xa3a2c7c2870a76)) (q (w 0xa1c2c78011002a 0x1cc0ad42878afa 0x1344148853b0b1a 0xd1c1a484dd04ba) (w 0x1cc21e458f808e 0x160c084443d89ba 0x8ec004815b02b2 0x134421e8295002a))) (q (q (w 0xb541a3834909ba 0x162c14380470b1e 0xa1c1d2819e850f 0x8ec0ad815902c6) (w 0x1392023c015008e 0x56e1ec83db07e2 0x15f2023c0470af9 0x11e14380470516)) (q (w 0x137417a82d50add 0xdc0048047068e 0x160426f428b850e 0x89c143834304c2) (w 0x98614380370516 0x97416a830305dd 0xd0c26e84df0526 0x241308047068e))))) (q (q (q (q (w 0xa2e09e81be808f 0x11c01d82610aed 0xc0c1794047850e 0xa1e29782f284c3) (w 0x11e2be8517008d 0xfb42b283890ad5 0xf340b6839c8a2f 0x1596271852f8792)) (q (w 0xc2618183090459 0x7c40fb81ed09ad 0x15ae11e82f483ef 0x8b22b7c09b01c5) (w 0x96c14243198632 0x8222bbc58b050b 0x7bc26b45838272 0x7061ea81c10386))) (q (q (w 0xbca2bbc5770af9 0xa3e14782a90612 0x10f416a825d0519 0x15dc1a184df051e) (w 0xd24268834709ba 0xb74116428f85ea 0xfe40eb83e08afb 0x124c0e0458f87e2)) (q (w 0x85420084a50852 0x10020e0c0470806 0x126c20f84a7042a 0x1394265840307d6) (w 0x1394265833307b6 0x11c26384e503ee 0x49409482f70616 0xd24268836506c2)))) (q (q (q (w 0x124e2018516883f 0xde40ba836b074d 0x10a421f847f0326 0x13940fb84930932) (w 0xc341858273098e 0x101c1b382f70612 0x163426a822f008e 0x1342bb853b09c2)) (q (w 0x107c1a3828f09ba 0x138a0c9c34909a2 0xde60d281a7079a 0xddc1c4815b0381) (w 0x64422084210902 0xb74116827306f2 0x49417884cb059e 0x8bc203819306ba))) (q (q (w 0x14ec270858d09aa 0x1342c083290aee 0x134420f80670982 0xa3c1a384dd0692) (w 0x2742c281028327 0x51c26b81ef0132 0x1354023843d0326 0x13841a484d10b1a)) (q (w 0x15dc1a384dd0a76 0xd1c26e8291083e 0x4e40dd41938aee 0x100c27941bb837a) (w 0xe240b941bd89da 0x51c0ef837703e2 0x7240f784d70386 0x8bc02384070276))))))) (q (q (q (q (q (q (w 0xf6c1f44173851e 0xfc4272838b03ee 0x11fc24e81730736 0x122c21484210892) (w 0x131c01381bd090e 0xa5c20181070252 0x135427084e30486 0x2401c81a30376)) (q (w 0xadc023828f0512 0xb7c0848193056a 0x8f4181857305aa 0xa3c144825d0476) (w 0xd1c0c984dd0552 0xe6a013c58b0aea 0x11e1f883f502e2 0x3820b9c17d0345))) (q (q (w 0x1dc14a40e1855e 0x6ee0b281568327 0x116a0dec3bf03dd 0x70611280010942) (w 0x7de17882dd06c5 0x41212ec2c10459 0xa9c1ac410580ba 0xa3e23c84908513)) (q (w 0xdba157c4ff05e5 0x71c0f442c18702 0x102428583ea86bb 0x14341aa437987b6) (w 0xefe23484b48703 0x70612b82590381 0xb3212bc30b05e1 0x8a41b083630262)))) (q (q (q (w 0x92401542598456 0xf3a015c16f001e 0x87407c44038726 0xc5c116441f81b2) (w 0xe241e744218636 0xc6618a83188853 0x8b212ec2bb04b9 0xaee12583cb076e)) (q (w 0xe2c180850307d9 0x110611d82f4887f 0x68a224c32f0649 0xd4148445b8ace) (w 0x49c083447f8076 0xa3e14784768903 0xef223bc51f01f1 0x58c0ab448b853a))) (q (q (w 0x126e25a84088927 0x12d224ec32f0701 0x128620484a70952 0x117c11244a787fa) (w 0xf0e1e183f088bf 0x12a6258850906a5 0x834258c4270979 0x116422544b58812)) (q (w 0x13ce10a820a8897 0x7b2281c2f705e1 0x7fc1fc4509802a 0x145e18583608a17) (w 0xd5a282c5150a09 0x9bc1b045158a6e 0xb7c023456784e6 0x146e28d84088aeb))))) (q (q (q (q (w 0xff22bbc14d0705 0xfc220cc3bd0832 0x7404545858726 0x16460b4839a8b17) (w 0x1022112c45d0449 0x15341ac445d8952 0x11b623c846c8953 0x11e610584b10811)) (q (w 0xc8a258c50d06ad 0xf221dfc409077e 0x14c07d450d8726 0x164e11782808a9b) (w 0x10c6029843101f5 0x1552006c1670019 0xd2420f4555812e 0x5ce0358172883f))) (q (q (w 0xa22224c3430891 0xcec12c4289882a 0xd6e209835a84b3 0x10c224ec3430939) (w 0x104c21f44318696 0x620d8000887f 0x4da20dc437026d 0x10ec09b44378872)) (q (w 0x10e625e8408826f 0x10aa204c4b90811 0x128c21b442b88b2 0x8962378224886f) (w 0x221dc457088d 0x103c24e400188ae 0x115e06784f2888f 0x144222cc2730799)))) (q (q (q (w 0x6f21c6c38d071e 0x4c41b2438f800a 0x1002237c33d057a 0xb4c0e0449d8a86) (w 0x127624e849a85a7 0x100422b83d10645 0xf461e884008947 0xfaa25cc0110011)) (q (w 0x89424243eb8ac6 0x41a1d7c17f075e 0x4a4083448580c6 0x13ce1818362897b) (w 0x128a288c2cf05e1 0xe3a251c333019e 0x158e16b838f813a 0x11722cac01305e9))) (q (q (w 0xdac1eb445d853a 0x165e0da813e86d7 0x57c1f44599836e 0xbca0afc3910782) (w 0x1640004391846e 0x166e12382f280b3 0x91e12382430791 0xbca2cec23f05e5)) (q (w 0x2640f4459f845e 0x168e12e83648b43 0x168a2d2c3ab0779 0x90c17944f389e6) (w 0x16a616783d48b4f 0x7bc0f681cb0391 0xbca0aac1550b57 0x164a2d6c237061e)))))) (q (q (q (q (q (w 0x164e08482f3009a 0x8b22d7c3970459 0x163a182c30f060a 0xe4c2c285b185ce) (w 0xb8c13684ee8b67 0x8a41cb858e89df 0x16de1d883c88b6b 0x79a2dcc16b027d)) (q (w 0x6040dc41e783e2 0x99c13485168b77 0xe6c09d83e084cf 0xb4e16882d28b7b) (w 0xc921bec37d03d9 0xdf229bc3550a6e 0x9742db437d87de 0x128e10a84a28b6f))) (q (q (w 0xbca1efc3df07e9 0x8ec17945bf847a 0x170e1ed84008b83 0xa422e2c2690b11) (w 0x96c27b45c784be 0x14ec13583c889ef 0xa322e4c2ab0726 0xaac158428d84b6)) (q (w 0x172e0b583ce8563 0xd622bec2690af9 0xb5a147c3bd051e 0x26c22045cd85b6) (w 0x40606d81008b9f 0xf222e8c30906cd 0xc622e9c22d04e6 0xb941f045d58552)))) (q (q (q (w 0x10141ed83ea85cb 0x175e067832287d7 0xbca2ecc0db0011 0xe400445db861a) (w 0xbcc16d85188bbb 0x8b22efc56b047a 0xd842f0c33d0676 0x13e612d84f88bc7)) (q (w 0x67a2f2c1b3033d 0x5640d145e7835a 0x16dc18c445b88b6 0x1dc14945b7862a) (w 0x9fe2a5827e8bd3 0xe2c1f684f506ed 0x3c404a80f489eb 0x5660b48158812b))) (q (q (w 0x6720b4c01305e5 0x4740d4414b8296 0xf040af83570876 0x14cc27d845f0436) (w 0xeac1d685070846 0x129425684af0956 0x8541ed84010832 0xe2c17c82fd0672)) (q (w 0x6a601a800882bf 0x11a10dc5b107e1 0xfda19cc58f0b7a 0x173417943ab87b2) (w 0x8f611e856b07ef 0xa4a21dc20103d1 0x5440f64287850e 0x12b605e81348957))))) (q (q (q (q (w 0x14ac297826b0521 0x13ee04c81bc895f 0x16aa1c3c23b070d 0x12541ea454b8b0e) (w 0x77e0e181de8ad7 0x8ec28982870881 0xb6c1758518850f 0x144e11d838485d7)) (q (w 0x15e22c3c2510b35 0x15e617a82f10026 0xbc22cdc2f70b3d 0xc7c17845b1813a) (w 0x17ae17182f08b7b 0x382214c2970851 0xf022f6c3670676 0xa7414745ef8542))) (q (q (w 0x51c221428f882a 0xa7413f83588887 0x45c260427f882a 0x122a08bc4df09a2) (w 0x16c268448b882a 0x145419245f189ba 0x145620384050662 0x12e22f9c071020d)) (q (w 0x12e60cf819d006a 0xb5a2fac09b05e1 0x1c400445f785ba 0x2f408345f980d6) (w 0x26c2fc45fb85e2 0xdda2fec103020e 0x1dc0ab45ff8b3e 0x53c26a40118022)))) (q (q (q (w 0x180e0a885208c03 0x180c302c21909ad 0x7bc04c81028c07 0x11c423085928c0f) (w 0x2f426f829f06ae 0x1014081810b0252 0x13741998541080e 0x150403284c100ee)) (q (w 0x140426546098a42 0x150408485410c12 0x8640fd84d68c13 0x5ec0b5860b827e) (w 0x182a306c1a30342 0xa9c0af460b82f6 0x13940d683eb09c6 0x8540fd8201027e))) (q (q (w 0x130426f84d70666 0x49c09482190996 0x182c0cf81070242 0x18340b2860309c2) (w 0x15040f88407080a 0xdc42bc415f8a42 0xfac30184e087d7 0x86426b81ef07d7)) (q (w 0x1dc2fc80990136 0x1504290860902be 0x8601080c282bf 0x6f210cc17b0345) (w 0x7bc0cd86038c06 0x7ba304c0090132 0x182e00480990c06 0x183609a830b0411)))))))) (q (q (q (q (q (q (q (w 0x4f40f7810702ca 0x82415683048c1f 0x4f40c2860f011a 0x9040ca802b02ca) (w 0x61612281ef02a2 0xa5c15c843f09c5 0xc1426f808d09ca 0x4ac26384e10096)) (q (w 0x1632307c10b09f2 0x4d42b9835f04b6 0x9040c2860f05e2 0x101c3058151032a) (w 0xbc412280db03e2 0x41c04d82f50056 0x2404c81ef0c12 0xc0c257402b82be))) (q (q (w 0x9040d984ad0ae6 0x61617a82f1048a 0x13940c284f509c5 0x1014270813f03fa) (w 0x5940a080db03e2 0xbd411782f105ee 0x2640f781510136 0x6ac3064185820e)) (q (w 0x57c0cf8185027a 0x2640f7816501b6 0xac004809b05e2 0x2640f78603020e) (w 0x1104008402b8012 0x7bc0b2802b07d6 0x4600480990136 0xbcc120822905ad)))) (q (q (q (w 0x44003802b8b9a 0x79430181510af6 0x8242ba80e0830b 0xad417881bf027a) (w 0x12e4043813506be 0x5440c2847f09e2 0xe4003815f0c06 0xd408380dd0076)) (q (w 0x3860f281650022 0xe407081a30a41 0x163a008c011006a 0xbcc12080e18b0e) (w 0x10fa0c2c2090c1a 0x161c1ce41e58542 0xe7612e83ce86bf 0x101c202829f0951))) (q (q (w 0x10fe197835687d7 0xa7c2c9846108e2 0x40c0858407080a 0x19426084dd09be) (w 0x1302254c10900ee 0x12b6008810900ca 0xbd411783eb09b9 0x42c0a881ef013a)) (q (w 0x92c27143eb85ee 0x137427084e503ca 0x7c4203831f098e 0xb54081810b02be) (w 0x155a0f2c1090af2 0x8b4271827f04aa 0xc3c26e813f0576 0x6640f281fd07de))))) (q (q (q (q (w 0xdbc0f781650336 0xfac2bc82d5013a 0x40c085804d080e 0x137c17b810900ee) (w 0x1ac00484a9095a 0xe0a0cdc0110212 0x5ac0b8814b0746 0x5440f781cb0412)) (q (w 0x119c19983228297 0x138c1c583ed0932 0x5940cc835f073a 0xb3c04e81ef019e) (w 0x13940a5857909c2 0x101417b83030616 0x1dc0af81f1080e 0x40c09284cb0212))) (q (q (w 0x11ac24183768297 0xca427183230716 0x33c2038361073a 0x13940fe818483cb) (w 0x9042d3858703ca 0x5940a8819909c2 0x27411781ef0282 0xbc417982cf05aa)) (q (w 0x66c09284cb0296 0x19403b806b0012 0x44081810902be 0x72c0f740118a42) (w 0x1484104814f0297 0x1c40d0418582be 0x5960b581650a42 0x4fa0c2c011030a)))) (q (q (q (w 0x14840a780710432 0x440b2818503fa 0x1c606d81028023 0xfc20b2c0110c09) (w 0x18c004418586fe 0x1ec084406380ba 0x796197848c8337 0x9fe15e82c30459)) (q (w 0x164215dc36f074d 0xc7e1f983f504a2 0x30a1afc22b0595 0xe4c1e5436f804a) (w 0xfae12e83608797 0x902162c2c50459 0xfb616b82f3000a 0x137a235c03b01c9))) (q (q (w 0x57c062448d881e 0x15042fe82f08953 0x2740e444ad85ee 0xf1c0cf44af83a2) (w 0x902126c24d0736 0x4f411481bf0ad2 0x12e42fb81c905ae 0xe418084df0256)) (q (w 0x17e400484e50212 0x5240a8814f07ea 0x7a40f684af013a 0x131c00882f305e2) (w 0x12b430282f70a82 0x12b625782f08023 0x14c2008c0110a41 0x25e2548107012e)))))) (q (q (q (q (q (w 0xa41138249055d 0x9260f68149029e 0x31c2aa82e105e1 0xbdc09381210492) (w 0x7a40a7809703d2 0x57c17b860503da 0x462a080110a42 0x25e11384210a69)) (q (w 0x21e04384ff0269 0x179a093c40b0b85 0xd2c2a6424982f6 0xd261a485228697) (w 0x552147c345051d 0x10442824155800a 0xde620583788953 0x117220cc40d0831))) (q (q (w 0x8741a4445d882a 0xd26187857e843b 0x16aa22ec34508b9 0xe940d144f1829e) (w 0xdfc0ac44f58522 0xe40844159802a 0x14160b281e886ff 0x15ea291c1650a81)) (q (w 0x2640a8810900ee 0x5940f481ed013a 0x14842a08605000a 0x53c1bf80088a63) (w 0x14c42fc81a1033e 0x14c630285410a42 0x15ea2a6c1cd03d1 0x5940f48009013a)))) (q (q (q (w 0x155e12082f28aab 0x15760a881490ab9 0x12e218fc151063d 0x46c26544b98bba) (w 0x15ce2aa86048237 0x7e621b844d03f1 0x155221bc5a10205 0xfdc2bd444d800e)) (q (w 0xd822aac151029e 0x8a411582dd059a 0x13e027807e859b 0x222bac39307e5) (w 0x14da2bcc1ed029e 0x48c26580cf0662 0x101c20281070216 0x14842a080650022))) (q (q (w 0x130426e858d04aa 0xa9c14e85210a82 0x2642824537852e 0x41c2a4812501c6) (w 0xa8426e84df00ee 0x14dc29086050982 0x19429284de8aff 0x15fe29b85210afe)) (q (w 0x4222c8c06b020d 0x130415084dd08fe 0xa5c26f85910256 0x15fc290806b0a6e) (w 0x149603285248a6f 0x7a229bc5370a81 0x49a0e8c3f303a2 0x101427e457f842a))))) (q (q (q (q (w 0x14dc29881a50022 0x15e42d0854889fb 0x169e0c484cc8b23 0xdfc12f82bb0b1a) (w 0x181426e859100ee 0x15041dd85210a62 0x15ec257831e86ff 0x18140f481ed029e)) (q (w 0xdfc13b83bb0a42 0x12ac270431f86e2 0x13942908605063e 0x62415d431f8a46) (w 0xec26f812b037e 0x1684085857906b2 0x12442998109020e 0x5240ca838b0782))) (q (q (w 0x12ac0f684e10332 0x18140088407080a 0xeec2908531034a 0x4618f85410a6e) (w 0xe2c0f7815109c1 0x5ac10484fd0396 0x181400881f102be 0xc7c1f185210a62)) (q (w 0x18140a581ec8023 0x138c0d881ad027e 0x52e29885210022 0x57e290860502a2) (w 0x41c265810b0a29 0xad400484df01b6 0x17a412a803b052e 0x4427185210326)))) (q (q (q (w 0x31a0cac1090196 0x73c06e8135010e 0x5940f48591020e 0xad412182ab0052) (w 0x6b409f81b30c0a 0x148400884e30362 0x21e0ca81090a62 0x11fc00481c70a09)) (q (w 0x4fc30284dd010e 0x4427181b1035a 0x4608485310a42 0x4413b815f0ae5) (w 0x15541148240810f 0x15ec290860505ae 0x21c00380390346 0x9dc084815f0a42))) (q (q (w 0x1dc22640118022 0x57c30280110bf2 0x53c0a540118a42 0x150429086050022) (w 0x21e034808c8023 0xf820a5c33d0611 0xb9c19c415f85be 0x6561c583e882cb)) (q (w 0x1622000c0ad0001 0x2b617882f5048a 0x6fe20584a1024d 0x90e1f982e507f1) (w 0xa0a0f0c1c303c1 0x872122c4bb08ca 0x12c2141c0530a3e 0x104c28742e58826))))))) (q (q (q (q (q (q (w 0x77e00881de85cf 0x1034204431f828e 0x4423c437f8022 0x113602d84e6880f) (w 0x3bc0758043067d 0x124627684e288f3 0x160a250c0650bc9 0xcd411244af827a)) (q (w 0xa8e15185a4844b 0x139e19b833508bd 0x1072112c3370449 0xeb40f9c1f503e6) (w 0x107601e80ea83eb 0x67a27ec17d033d 0x53c0d0450580de 0x374082407580ea))) (q (q (w 0x35606a8416829f 0x145615a812906cd 0xa9e20682a7087d 0x1082059c0b3082d) (w 0x4428344178552 0x10fe1ec85a88843 0xd8a1cbc3970739 0x65218ac5a3062a)) (q (w 0x9cc11641958822 0x352125c3cd0496 0x2c405940d181a2 0x2ce17e83528163) (w 0xd941b3833d0631 0x92e171824a81ab 0xf341e783b70b5d 0xafe15f82c4867b)))) (q (q (q (w 0x5c42bb42c5867a 0xd4e02d821c82e3 0xd8a1cec14903d9 0x68426a43b78632) (w 0x62c0c383ca8a3f 0x1276197849c8a43 0xae41cc81b7079d 0x148e0d5819e836f)) (q (w 0x682298c56d098d 0x13020a4c1af0292 0xb2a29bc4dd00aa 0x36423b454184da) (w 0x15b61c983f88aab 0xff42008265075d 0xebe02180ec84cb 0x100613a809508d5))) (q (q (w 0x22a235c0030481 0x10040784573807a 0x15de0e184068803 0xc8a059c29b0165) (w 0x4fa2bcc32505a6 0x44426545838406 0xcc619884ca8223 0x131a0c0c181027d)) (q (w 0xc042744115822a 0xa7428744c98992 0x130c18084be89d3 0xd541ab84c9053e) (w 0x32c07944bf865e 0x132628385608987 0x5840fc45618716 0x69c28d85ee82c3))))) (q (q (q (q (w 0x7e61c58454834f 0x41a22ac3db0951 0x1b4143406380c6 0x1ec2e7800880db) (w 0x146e0818107006a 0x82a248c18d0921 0x44106420b8022 0x115e0088456841b)) (q (w 0x7420a7c123029d 0x103415141d183fa 0xa9e1a182a68547 0x7e2059c4130165) (w 0x74c2a641f98822 0xb3616d82cc8a9b 0x110a1cbc229072d 0x4425a421f843e))) (q (q (w 0x1276207849c8887 0x912251c0110945 0x440f04245868e 0x2ce1a280b283c3) (w 0x1272162c1b50589 0xd1c2bc43438686 0xa0e1a38282868b 0xfda1a3c22906bd)) (q (w 0x221afc5950026 0x7940df43f7829e 0xc5c2d141e589d6 0x65c148431786c6) (w 0x33410541978576 0xc240fb420b842a 0x15fa0fbc2bd04fe 0x17c27e449d8666)))) (q (q (q (w 0x45608a84d0896b 0x13020abc16702ad 0x1154271411f823e 0x48c081416789c2) (w 0x10dc0dd860688ab 0xaec2d382908377 0x5f412f806f033e 0xd0e1ed834284bf)) (q (w 0xf541f4814103cd 0x13841c5855307b6 0xf56032848083cf 0x16aa0b3c01102cd) (w 0x79a240c1ef013a 0x12dc24c8495093e 0x8bc16785070936 0x4417b82f105e6))) (q (q (w 0x4d20b3c4e302ce 0x1842e341e780ca 0x47e08f84c6892b 0x41a275c10b0205) (w 0x134227ec0350216 0x55c04641118222 0x1074088408d8926 0x7340e7810b020a)) (q (w 0x59c27241058392 0xcbc13284b082af 0xae015857a82cf 0x59a0e6c011088d) (w 0xddc1f28507094a 0x12dc24f82fd05f2 0x8bc1dd84e10022 0x5040ab82f705e6)))))) (q (q (q (q (q (w 0x59e0e685030902 0x152a0e7c09d03d1 0x13ac11143e5871e 0xd342cc81168447) (w 0x7ec08281ea883b 0x184047808d083a 0x24015803d0572 0x4441a681170216)) (q (w 0xd0a046c4eb022a 0x45c0858479041e 0x156c082c111069a 0x454088808d013e) (w 0x59c0ab822309d6 0x13f427d8008811b 0x11fa0f5c08d02ce 0x45c004802b0572))) (q (q (w 0x2340f584fb069a 0x12d2046c16702ae 0x7ae1a681170366 0x98c281838d07cd) (w 0x129c1088213059e 0xf6c0df84490646 0x36408282d9065e 0x11a4283849909a2)) (q (w 0x2404f80110936 0x13840f58111022a 0x55c0b3808d09d6 0x132c08e84c0820b) (w 0x36c0838065023b 0x7ae08584fd0012 0x14ac05f80690121 0xbd4178857b0ab6)))) (q (q (q (w 0x26404d81b303d2 0x45408b81b30972 0x42c1a6810503d6 0x2360ab808d02ce) (w 0x1411e410589ca 0x7a6002835e82cf 0x30a053c0a701e5 0x67c26a41eb85c2)) (q (w 0x88e031851a833f 0xd9a0b2c165008d 0x8e4177423d8216 0xbbe185836684c7) (w 0x2a21a1c5e106c5 0x2a606180c903aa 0x135a1a6c0270a0d 0xb74178435f8a62))) (q (q (w 0x9c06c8322883b 0xbcc0b482408647 0x45426f44478212 0x131c08684d0822b) (w 0x9b422c410d8996 0x11e61cc850a88b3 0x138a249c2a70981 0x9c21044b5881a)) (q (w 0x12e60b4858a8843 0xaba258c0270961 0x11ac17942af8472 0x137a223c44701c6) (w 0x27c06141118222 0x47e08f84de88d7 0x13ae26e829d09c5 0x17aa27dc30d06cd))))) (q (q (q (q (w 0x9c25b44fd85ba 0xefe01383be896f 0x79e08181e70211 0xfb21e4c3990791) (w 0x115a283c2f109fa 0x3e2227c49d089e 0x9c1ac40f9804e 0xd56013835486b3)) (q (w 0x3fa07dc02701f5 0x9c19240ff804e 0xd5e0138356864b 0xa02193c027064d) (w 0x9c13e4281804e 0x9ee013827a84fb 0xe0207ec02701f9 0x9c1444381804e))) (q (q (w 0xde601383788513 0x126a21cc0270871 0x9c25d449b804e 0x102601384088977) (w 0x11da221c0270885 0x9c2514477804e 0x142e01385928947 0x175a287c0270a1d)) (q (w 0x9c254451b804e 0x129e01384a68953 0x101a0dfc027037d 0x9c1734407804e) (w 0xb9601382e485cf 0x87a1bfc02706fd 0x9c2bb421f804e 0x158601385608a63)))) (q (q (q (w 0x7920d3c027034d 0x9c25f41e5804e 0x132601384c8897f 0x55a046c0270119) (w 0x9c2744157804e 0x1556013855489d3 0x67a013c0270209 0x132a02ac04d00aa)) (q (w 0x14e428d4105824a 0xfac22c8340833f 0x11662cf82808683 0x16142b681d702bd) (w 0x14e601e80ec8a37 0xbee17d82ff08bd 0xa020ebc1d70409 0x16342b142ff845e))) (q (q (w 0x158e178857d05ba 0xd5a2bbc05b0501 0xe6a14cc299065a 0x33407d439b8b0e) (w 0x15f60b5839c8af3 0x15fe28681890805 0xe3e002838f0af5 0x10e21d9c3b30795)) (q (w 0x162607f8587886a 0x24a030c0610ae5 0x15ce02180ed0172 0xcbc26f83330209) (w 0x1234185854e820b 0x162e0c884d48667 0x422124c249027d 0x13440be812501c6))))))))) (q (q (q (q (q (q (q (q (w 0x14dc029805509aa 0x137416384c1009a 0xb7c1f883c705aa 0xccc15a825d04ae) (w 0x15624684b50a9e 0x95c16a8125088d 0xccc2da82b504ba 0x111e24684b50a9e)) (q (w 0x5d410681c50381 0x8cc19382550576 0x10c422884690462 0x134410e80d9085e) (w 0xb7c1e18055088e 0x10142708257059e 0x130414b854f0666 0xb6415a84dd058e))) (q (q (w 0x42c24684b504ba 0x15428d82f080ab 0x15625a854f0666 0x97402a84fd09e5) (w 0xd8202ac4b5091a 0xccc2468055083a 0x157c03b81328383 0x716040813d0406)) (q (w 0x4fc28a81ad00f1 0x1e604081c5040a 0x6e403b80c70265 0xfd41f081d9027a) (w 0x158c09940c78102 0xa406380790402 0x8b413382910102 0xd9c2f181c10682)))) (q (q (q (w 0xe642d985070b7e 0x16d402a83610436 0x12d42a78333091a 0x1e616b82f080ab) (w 0xccc0e08055000e 0x20612382f280ab 0x148a063c5590011 0x15ac24d41b982f6)) (q (w 0x3fe02d80fe8383 0xc5a0e2c22f0709 0xd5204bc0970bc2 0x75c1fc41d9865e) (w 0xbfc1c241d787e2 0x25e0978096841b 0x129a10dc0670525 0xc2c283423187b6))) (q (q (w 0x440df42338a2e 0x154008849a848f 0xb660e1844284cf 0x93216fc40d0975) (w 0x42403b847f0072 0x4ec03b81fd0b22 0x1dc1d282908073 0x5641d2829485ff)) (q (w 0x1dc17f83c70342 0x9340ac85e8852b 0xe4c01c82950346 0xdba01cc13b00ee) (w 0x9641644159825a 0x96611382ae849b 0xeda125c4ef0495 0xa562f0846f0262))))) (q (q (q (q (w 0x12ea07ec05501f9 0x872157c0550022 0xa8414042c98b0e 0x4c415b80d485ff) (w 0xc76100831c862f 0x88607b82210b11 0xf3a193c077020d 0x43c26043338732)) (q (w 0xd72087c4cb09a2 0x36c22a41fb83f6 0x76620781d88683 0x2321b0c0110af1) (w 0x140dd408d8826 0xdbe00885548377 0x15ca013c055004d 0x8a412643a5825a))) (q (q (w 0x2361f1808c8453 0x8c2126c4110ac1 0x105427442318816 0x8a61158228876f) (w 0x39406f803101e9 0x37e01a80e48063 0x4421e1c58701f5 0x11aa1e7c10b01e2)) (q (w 0xa0c26043e389fe 0x44268805509ba 0xfc622684d28507 0x1352018c03101dd) (w 0x13bc2e940ef8a92 0x47426f42e385c6 0x6c60d88332823b 0xa52199c3b10791)))) (q (q (q (w 0x8a214ac0d50586 0xc2415b827f058e 0x99a114c46f0ba2 0xb8c2d942c388d2) (w 0x70c22742e38726 0x3240ea80c28793 0xde01b827483ab 0xf2e1e5826f0805)) (q (w 0x46e263811b09bd 0x1402201c5d90205 0x15740d0440581ba 0x103600284f08817) (w 0x104602a80110871 0x137c260828909c5 0x42c0fb83668513 0x444086830d021e))) (q (q (w 0x4ee09d828a83ef 0xa2e1b2841706c5 0xfe2209c067050d 0x107a1ccc3990b96) (w 0x4940384415815e 0x1340cc820c882f 0x6600c804e841b 0x13e207832f0961)) (q (w 0x117a114c1310451 0xe04287832b0536 0x12ec299829905f6 0x103e02a847685f7) (w 0x123a20ec0550975 0xf14266441f8396 0x163416083a70312 0x58c1c241938326)))))) (q (q (q (q (q (w 0xaa4146416382da 0xaa602a840882db 0x1162160c5350bc1 0xe24106405380a6) (w 0x102424384630782 0x8360d282a10842 0x4fc0e3c1c70b55 0x13721e2c48f02a2)) (q (w 0x130404e8441041a 0x6b40d581c909c6 0x1542a883c5027a 0x6ae2be848f0022) (w 0x15f40d581c70301 0x5c20d5c48f02a2 0x72c0bd813f0746 0x123c0d584ab033a))) (q (q (w 0x85a0b8c4d502a2 0x33c265417b8a42 0x67600884a8819f 0x7020d5c215037d) (w 0x70c0df85310642 0xd3c19241bf87b6 0xcb42a241c784f6 0x97406a41c98656)) (q (w 0xad414841cb8676 0x9ee1e484e4841b 0x101c1df84a507a1 0xf0a190c055069a) (w 0xd6202dc05500b6 0x1541aa432b80aa 0xcee02a83e6865b 0xef21a6c05507d1)))) (q (q (q (w 0x1541fe434f80aa 0xd6602a83fe86ab 0xf021abc05506ad 0x1541c043a380aa) (w 0xef602a84388703 0x128a1e0c055096d 0x15421043c380aa 0xf4602a850e878b)) (q (w 0x12c21f3c0550bdd 0x15412243e980aa 0x87e02a821e848b 0x14c2132c05504c9) (w 0x1540d343fd80aa 0xffe02a84be834f 0x55a203c0550991 0x1541b7415780aa))) (q (q (w 0xefe02a83be86df 0xb6214cc0550531 0x15411042d980aa 0x70602a81c08443) (w 0xbea164c0550591 0x1540df42fb80aa 0x6fe276858a80ab 0x10cc21d83130959)) (q (w 0x1dc14344098402 0x79600881e48843 0xbc4217c2d50b1d 0x10e614f83e88867) (w 0xf6c1ad443b89be 0xd6e27284df098e 0xe0c00d82d306d5 0x6940cc807f0032))))) (q (q (q (q (w 0xd6c1c983050a4e 0x9f42658501098e 0x119c25985430786 0x138c215842708c2) (w 0xedc23d847108e6 0x137426f832d053e 0x40c082804d0842 0x8bc08480650982)) (q (w 0x70c17882f705ea 0xc2c13d84ca8033 0x40c1788019024a 0x6e0cf84568033) (w 0x6c26581250875 0x130400c82cf0386 0x4240818065020a 0x137a00cc42109ba))) (q (q (w 0x1394299825703b2 0x115c1e482f708a6 0x26c26581c305e2 0xb200cc01901b6) (w 0x9440b180bb010a 0x41c0d08017070a 0x17e40a9823f0b3a 0xff200bc0190012)) (q (w 0x37400cc4cb042a 0x181400b85470196 0x1ac0be845a802f 0x10e426e401b8006) (w 0x1ae1e184ca805b 0x161203fc0dd0a8d 0x2840794085860a 0x25407280f08143)))) (q (q (q (w 0x1c424283f6812b 0x14cc05983448177 0xd7a059c41d08da 0x2e404540e58252) (w 0x4160c3821681e7 0xd92094c0dd0205 0x17b41b141538216 0x58c18d85e082c7)) (q (w 0xfa20cfc12f0516 0x11c41ab41d987f6 0x85e1888158842b 0x452128c30d05e1) (w 0x3b213dc10b06ce 0x14e2019c0330076 0xcc088427d825a 0xbdc2e040338216))) (q (q (w 0x172418285c08517 0xc6e18585c085a7 0xa1a0b6c16d0611 0x13bc29d4287809a) (w 0x1194157432d8b82 0x17041818518868b 0x35c07d43038476 0x2ac000405780ae)) (q (w 0x3f406980588003 0xbec02b800101f2 0x134426f84c7022a 0x600883bd086a) (w 0x90a02cc1230175 0x612055c39503fe 0xbc4179848102be 0x2ac09f83b5060a))))))) (q (q (q (q (q (q (w 0x13ac19784188177 0xe241ec856709be 0xfe41fa84e30772 0x4f41d485c10ada) (w 0x88a069c0bb03fa 0x45408f8071090a 0xd5206bc10b0236 0xfcc2a183d9065e)) (q (w 0xa3c195838908e6 0x14ec26e84eb01ae 0xec4135826f09c6 0xc2c182831309be) (w 0x2ec0fe80d305ee 0x2ee0b8818d0752 0x2b2039c0730bbd 0x1342056c33f05ba))) (q (q (w 0x34e26384c10226 0x1c00283410335 0x48c08040d781b6 0x15c05881c881f3) (w 0xf441c084250536 0x15da07ec011083a 0x5bc0624101868a 0x27c186812f08d6)) (q (w 0x47e0c681bc8227 0x4be14b81a50125 0x2820b7c0110701 0x42c03840a18a9a) (w 0x89c12785d0830b 0xa623581130052 0x642089c011081d 0x440c741918022)))) (q (q (q (w 0x3ee00880fa831f 0xde20cdc01103c5 0x4422e41c98022 0x90e00883c083c7) (w 0x10c2135c0110551 0x441a5426f8022 0xaa600883d0851f 0x91217dc01107d1)) (q (w 0x4417342458022 0xb9600882e485cf 0x69a126c0110499 0x4420341a78022) (w 0xcfe00883b68657 0x8c21a2c011077d 0x4416f42318022 0x70600881c085bf))) (q (q (w 0xc82164c0110591 0x4402a43218022 0x16e008805a80ab 0xb20dfc011037d) (w 0x440d5402d8022 0x13e008804e8357 0x2ca07fc01101fd 0x440ec40b38022)) (q (w 0x46008805683b3 0x5a02bc1cb0629 0x1734220401783b6 0xff426b41cb8b82) (w 0x85621682148697 0x936126859b0aa5 0x7b60d085b903d9 0x13521aac5f30805))))) (q (q (q (q (w 0x85410e435787aa 0xdcc1e94215865e 0x2161e58084843b 0x8c21adc41f0955) (w 0xbe42a24365865e 0x109400880b101fa 0x740ea4011855e 0xd9e1e484ca83ab)) (q (w 0x8821b5c5290bc1 0x7ac17840b18162 0x140c0e440a98152 0x106c06880b083d7) (w 0x5e40bb8143028a 0x1044222818f0322 0x8618880208163 0x34617985cd05e9))) (q (q (w 0x22604882710111 0x24626081190995 0x46608581e9020d 0x8b409f823908e9) (w 0x22a020c0430082 0x42c25c414382d2 0xda412c85e0828b 0x4640858145022e)) (q (w 0x178400f8142828b 0x51408a80d306d2 0x9ea00fc1190216 0x3a401041438232) (w 0x102010c3690bc2 0x75406480c3014a 0x50c0108117003a 0x7e08c810b003e)))) (q (q (q (w 0x434087801d0151 0x464002810b003e 0x740f4808a803f 0x44427f80430216) (w 0x46400f830d022e 0x43411480d2803f 0x7c020c1150043 0xc341a1401f8232)) (q (w 0x42c0698117021e 0x3a600f824f0232 0x7408a826104fd 0x7c08c800f01d2) (w 0x8608c8020801f 0x6840d1816b0301 0x178416b826281d3 0x30c00280a506c6))) (q (q (w 0x3c0858021061a 0x42c010830d0152 0xb5a010c00f000a 0x30c05282f1000a) (w 0x42c0888115001e 0x87a054c1190042 0x4fc0d784d50be2 0x142406084d70146)) (q (w 0x45c08881150216 0x16e2060c4e1034a 0x2240c380c103a6 0x3c0858013047e) (w 0x2a4183851d09fe 0x7c0108117022a 0xc1c16b400f8232 0x2a400782f5000a)))))) (q (q (q (q (q (w 0x25408c8021022a 0x2a427784ff04e2 0x7c01081150222 0xe08580030232) (w 0xa041d1822f04a5 0x22c049804d034a 0x3c40518104800b 0x62007c03d04fa)) (q (w 0x4bc0c840138196 0x104423284450502 0x4fc0228019855e 0x5040a680bf045e) (w 0x181c21b81bb05ea 0x42c00984d703f6 0x137402683d509aa 0x26c03382f109fe))) (q (q (w 0x41c08d811d01c6 0x4e08581030216 0x4c00fc05d020d 0x22009c10b023a) (w 0x42c0948003030a 0xd8a009c0130043 0x244263404586d6 0x40c01a856e80bb)) (q (w 0x42c02e8251097a 0x9fa010c0130042 0x135201ac003018e 0x6ac272405d8942) (w 0xca40a580898996 0x24611e830b02a6 0x24415e83090069 0x7a009c0210026)))) (q (q (q (w 0x4e01080130216 0x7da00fc2290219 0x112010c0130452 0x34c087830d0216) (w 0x3b2010c0130042 0x20c116826d0bea 0x27c085846b02b2 0xd2c0808170806b)) (q (w 0xa5c001822f0482 0xc4426880d909ba 0x9c427780f5041e 0x45404f810b09fe) (w 0xbd400980210222 0x13bc13880ed0136 0x42c04f803509fe 0x8408b8111022a))) (q (q (w 0xcbc0f140358026 0x138c26f84dd05ee 0x4c0108117057e 0x11401a8078808b) (w 0x13442888322806b 0xb0c00984df065e 0xd40098115060e 0x59401840218042)) (q (w 0x156c1978321041e 0x44408a80a50216 0x4c26880d909be 0x112412a82ba806b) (w 0xb641d4817509be 0x55c1c584d7069e 0x121c236803509ca 0x36427183c5055e))))) (q (q (q (q (w 0xacc15c829709a2 0x13fc2e084e10a3a 0x8408a8117055a 0x67c08740358026) (w 0x8401a82b701a6 0x16042f040218026 0x45c087830d06d2 0x7da01ac10b01a6)) (q (w 0x42c1b485810bc2 0x1792022c0130042 0x1e6034852f0742 0x4c01a806909e9) (w 0x138c2a981410042 0xa44149822f00f2 0xd4121849f00d2 0x4c27084e50042))) (q (q (w 0x1e62d881bc80d3 0x31426b81f1063d 0xc085809f00f2 0x1254004407989aa) (w 0x112c03480790107 0x8401a80030822 0x4c02284e10222 0x1841f1800880d3)) (q (w 0x4440348227004a 0xd4001810b008a 0x137a022c0130042 0xc342728003011a) (w 0x149c2714061808a 0x154c1bb81a50712 0xa34026822f043e 0x51c121849f09ee)))) (q (q (q (w 0x138426a806109ae 0xd41888307045a 0x4c02284e50042 0xc44183822d09f2) (w 0x4c0228021006a 0x11400f8114808b 0x7e0108013006a 0x13ea01ac0130081)) (q (w 0x11601a80210216 0x14ba030c36509bd 0xd4400240698102 0xf8c004803d09be) (w 0xc0858227004a 0x4c08b81110042 0x1a4271819d0aae 0x121c01a80210006))) (q (q (w 0xea41ed82af08ca 0x137427083c500c2 0x1602284e5003e 0xbdc188819d0ac9) (w 0xf6c03083a9000a 0x138427280350042 0xb142c14005808a 0xc4c04f855b018a)) (q (w 0xd240b281b70106 0xc4c08b81110006 0x7e08582ef022a 0x89c01283e30055) (w 0x444001801f0a0e 0xbbc08a8313022e 0xc015401f8216 0x15ec0ac83ec806b)))))))) (q (q (q (q (q (q (q (w 0xc01a809f0ab6 0x45418981170222 0x8b404d83ae806b 0x11604f855b05e2) (w 0xc01a83490106 0x45418981170222 0x1408582ef003e 0x10ca002c0130042)) (q (w 0x123c10383a706f6 0x4140c1808f00fa 0x27407581d3027e 0xbcc06280230136) (w 0xc085846b05e2 0x27c00380050042 0x78c26f401f8026 0x6cc125403585ee))) (q (q (w 0x1374194803509c6 0x2c40b04035865a 0x126426885f10676 0xf140d2817f0422) (w 0x23c0e48231048e 0xf6c01a84d500fa 0x7c17b831309ca 0x10c1398269065a)) (q (w 0xc08585e1045a 0x1c05a80210026 0x7e19480050ab6 0xfc2030c3a900c1) (w 0x914232846d038e 0x123c1a54069855e 0x9d412a806909aa 0xbd426e822f00c2)))) (q (q (q (w 0x2642e7820f09ca 0xc3418980cb0136 0x10c02280ed01ea 0x42c10b822d003e) (w 0x142ad80210026 0xc34014401f813e 0xc085801f022e 0x7e00981f70026)) (q (w 0xd12014c0210479 0x134406c80438a22 0xb5a034c0130652 0x135203cc2f1014a) (w 0x74c062407d8366 0x23c0118187027e 0x3b401880df0116 0x2401e80210216))) (q (q (w 0x45c0888003003e 0x20603480130052 0x8c049816b0191 0x62c01b808e8107) (w 0x8b4041813f020a 0x8408582f3046e 0x7c004803d000a 0x28c03481170006)) (q (w 0xa40888081014a 0x62420040378026 0x8c012813f045a 0xf3c06f808b011e) (w 0x20405180a5006e 0x45c004803d00d2 0xc08580290222 0x8e00f80210026))))) (q (q (q (q (w 0xf3c07a80df01e5 0x9608b81110216 0x40414e829b04c9 0x150c16884d109be) (w 0x32c26a8267068a 0xbd40758035045e 0xca408b810b0172 0xf6c2e2832d09ba)) (q (w 0xc4c27281110622 0x2c00c4029861a 0x137c06c80ff0166 0xbd4212822f09a2) (w 0x13402f84d5055e 0x137416b80290116 0x9419485c5065a 0xc1c00280210216))) (q (q (w 0xf418984e50622 0x444001801f0012 0x4c011830d022e 0x2e1948126800b) (w 0x150c005800f0749 0x45c088810b04ce 0x8b401080df0017 0xc4c27283070622)) (q (w 0xc34001801f0012 0x1410780130046 0xf40198274801f 0x2a00cc1170222) (w 0x2e4030801901ce 0x14107800f0116 0x2411684e5007a 0xc441898111022e)))) (q (q (q (w 0x7c011830d060e 0x8400980030216 0xbd2001c0130082 0x42002c2f305d6) (w 0xf14238836f0532 0xaa4214832a8017 0x460d684d4801f 0xaa2009c1b109a9)) (q (w 0x3a42554019854a 0x861a984dc803f 0x7e0a8835b003d 0x8e17d82790649) (w 0x109407d804d003d 0xa1c1644025855e 0x16c01284d48053 0x2c17e80fc804b))) (q (q (w 0xb5c17080308017 0x4b41788391008a 0x170411d816c8063 0x14fc2f080308067) (w 0x131c26f830d0722 0xd2c20a800b041e 0x94141843509ae 0x3dc26e841106de)) (q (w 0x1394001802901b2 0x9620584d48017 0x932014c40d09a9 0x12040e7814103e2) (w 0xc6206857b0056 0x73417c82fd04c9 0xf14252832f009e 0x4dc0ae85fe806b)))))) (q (q (q (q (q (w 0xcec17b82fd044a 0xcd4109838d069a 0x8c41ac83dd066e 0xf14252849907b6) (w 0xd201bc243093e 0xeec272803587b6 0x15c42c085e2807b 0x8a414182b50522)) (q (w 0x129407b83c30996 0x1044213846d078a 0xabc21280fb009a 0xf601e84df01b2) (w 0x117c0f9815709ad 0xa8c17c82fd075a 0x6541c58487006e 0x138c0ce83c50932))) (q (q (w 0x13941ed800b09c2 0x31404f8078806f 0x12941e184cb0a5a 0x1044213846d078a) (w 0x44c05b84c7055e 0xbdc0f8803701b2 0xf4271819d032a 0x126427283db09c2)) (q (w 0x1352005c00b078a 0xbdc021403780ea 0x8a01ec32f039a 0x137416482af08da) (w 0x2e001800a8047 0x4fa020c1fd06b9 0x16ca021c1b90292 0xbc2022c2e3061e)))) (q (q (q (w 0xf2c042830502be 0x16e18785b4809b 0x71202fc1ff0739 0xbfc030c1410712) (w 0x62034c19107ce 0xa2c0b7401985fa 0x11f40f981ea80eb 0xf4c10982cf06da)) (q (w 0xdc41ed80550912 0x15612184970386 0xf6c0ef821d0699 0x52c16040798386) (w 0x5f426a408189e6 0x1ee0c6807a8107 0x1352042c15109a9 0x66426a406580ca))) (q (q (w 0x1be03784d48117 0x135203bc07709a9 0x6342a5408d82e6 0x24610c84d4811f) (w 0x1352049c5f909a9 0x21c26a40958b22 0x27629284d4810f 0xf9204fc19709a9)) (q (w 0x6340dd40a3831a 0x2a612f84d4814b 0x1352058c18d0445 0x6342dd40b383ce) (w 0x2e612484d4816b 0x135205fc18d071d 0x141426a40398072 0x30e19384d48183))))) (q (q (q (q (w 0x6fa062c19309a9 0x5c26a40c7831a 0x6e00d84d4802f 0x35a03fc07f09a9) (w 0xd5426a40cb831a 0x35e0f684d481a7 0x1352021c04309a9 0xc426a405f80be)) (q (w 0x7e00f84d48063 0x131a06fc00b09a1 0xa9c18084c106ae 0xa5c02740e3839a) (w 0xddc260822f0436 0x11c4071814703f2 0xe2c2118483078a 0x138426f84e306fe))) (q (q (w 0x7d403c40e381be 0x112c24b84e7069e 0x6417284230932 0xdfc1e284110486) (w 0x137c27184eb0716 0x139400180e309c2 0xf1424c80788033 0x90c24b84110896)) (q (w 0x641dd803480f3 0x66272800309be 0xd9a01ac1250101 0x138403c80e501a6) (w 0x76c06f801b0032 0x1e42ed835e8037 0x13840a38553045e 0x90c24f801903b6)))) (q (q (q (w 0x1e4270401b8036 0xd7c04b836680f3 0x138c00c81db00f2 0xbc200cc4e50036) (w 0x14a00dc3f5087e 0xc2c00d40538542 0x51c0ef81f10037 0xe241d5407989c2)) (q (w 0x8bc16783770382 0x90c24f82f305e2 0xbcc11a80468103 0xbc416781c107b2) (w 0x78405784c70626 0x70c00c84110896 0x13ac0ec848a808f 0xf5c1b9804709ba))) (q (q (w 0xc4c17882cf0382 0x77c0f080af098e 0x112c1e284870386 0x6412184970822) (w 0x131a04bc4e309c2 0x77405780810626 0x138400c81c306de 0x25c057c1f109a2)) (q (w 0x130204bc4df09a2 0xf0c15384cb0246 0x25c26f84e30186 0x109c1e284a508e2) (w 0x38e157846d0822 0x39626f84eb009d 0x2bc18f40e381c6 0x39e208844b09c2))))))) (q (q (q (q (q (q (w 0x131c064801d0011 0x19c091814f01f2 0x132c26081f1016e 0xbdc15381df0336) (w 0x138c0e681470786 0x129423881c309c2 0x1044213844b078a 0x20200ec2af08da)) (q (w 0x2060ef82f703e2 0x138c26e8147067e 0x104422581c309c2 0x38c26f8097003a) (w 0x11a00ec0030032 0x1302023c4d1015e 0x14e185822900a6 0x137204bc1310529))) (q (q (w 0x82c265804700a6 0x11940e1801d09a2 0x104421384e305be 0x49403540478032) (w 0x3841f640af8186 0xc2c04e8257059a 0xb7c236801d015e 0x109c1e284a509c6)) (q (w 0x11a04ec0190822 0x352023c09d0006 0x27609281630baa 0x112c00e81c300f1) (w 0x11c12184970822 0x36401e401d8032 0xe405c403d89a2 0xa5c090801303ae)))) (q (q (q (w 0xf0c02782f70996 0x76c03b80c3039a 0x51c04081cc8027 0x70c01e80130073) (w 0x129400e84e109be 0x1044213844b078a 0x4e00c82af08da 0xaac12d809f0799)) (q (w 0x156411640478762 0x16c18280090103 0x4e0018012813f 0x16d411682dd04ad) (w 0x4c02383190ad2 0x2de0738019003a 0x27429f80cf07f9 0x640098003016e))) (q (q (w 0x36419780228027 0xc00984df09a2 0x48c03281068047 0xf0c01684cb0982) (w 0xf1425284df065e 0xabc2368411084e 0x8e00180230026 0x138426f81c30071)) (q (w 0x8c00c84110896 0xf1c28f40238006 0xb540ad82830126 0xfac16381c10282) (w 0x141c11982cf03be 0x6c02d82f103e2 0x70c011801d0616 0x90c24b84110896))))) (q (q (q (q (w 0x8a009c0190026 0x125c208844b00f2 0x4c0e180190486 0x48406940138006) (w 0x3140604019880a 0x6e01d8083011a 0x76009805509c9 0x8e26f828b0399)) (q (w 0x394016c0030026 0x75a01dc0030073 0xe642b6813f0406 0x13c0e6829705ee) (w 0x4c0ed839309be 0xee001803b003a 0xf842ba83130409 0xecc0da83470b1e))) (q (q (w 0xb401c83930afe 0x4f4009801d03b6 0xb6001803b0272 0xe6009801d0636) (w 0x119410580530995 0x70c20882af084e 0x7427184dd09a2 0xa0201dc039005a)) (q (w 0x14dc1d1819100c2 0x35414a82970922 0x5c22b84cb024a 0x121c222842708ca) (w 0x70c1e28411055e 0xb400984e309ba 0x5e01d8039003a 0xe4c2db851b04ad)))) (q (q (q (w 0x5c00e80130073 0xc0a009c003005a 0x49402b401780ee 0x46008833c803b) (w 0x35a016c01309ad 0x180401b80910276 0x41c09180db0012 0xb201bc0ef00ee)) (q (w 0x1fc01b403b82ae 0x1dc00f802c806f 0x137a00fc03b01be 0x10c09a403b807a) (w 0x2a404a820103fa 0x1dc0168107006e 0x144a01bc01f0076 0x2142e0838706fa))) (q (q (w 0xc00f8037005a 0xd242ac8338803f 0x2a401480090616 0xde01680df003e) (w 0x129401b80af003d 0xabc1e2842708da 0xc6c00540378822 0x4c00f8037099e)) (q (w 0x5c401b801f002e 0xf7c116400b806e 0x2e40fe805b060a 0x2c00bc05f008e) (w 0xc14040401f805a 0x1bc04f403780b6 0x37c0238167003e 0xae4043401f8016)))))) (q (q (q (q (q (w 0x12bc09a804b00fa 0x156c06d81ef001a 0x30c04a80090132 0x1411a822d01de) (w 0x3bc00d816700ee 0x8ac2fd85bc801b 0x3404a82350136 0x2c0b380050012)) (q (w 0x7c077801b00ee 0xa141064005805a 0x7c03b800b000a 0x2c00f8077002e) (w 0x160168171005a 0x42408f8099011d 0x132a006c0050017 0x3421e83c3082e))) (q (q (w 0x9c26f80df04ee 0xf1425282af08da 0x1cc0168411084e 0x164198401781be) (w 0xabc14585330512 0x37c00b84df00ea 0x82402480a08037 0x2f40568135095e)) (q (w 0xac40a68103051a 0x72c24081cf0136 0x110416d806d0826 0x37c00b823b0b82) (w 0x5c019801b005a 0x28c17840178006 0x130418b84ca8037 0x109c02884690786)))) (q (q (q (w 0x10441648267094a 0x1400b84d1078a 0x124a00fc0030076 0x59c271800d00ce) (w 0xabc26f8533003e 0xaea006c023005a 0xaac19983cd016a 0x19c01b825b0762)) (q (w 0x14169800b011e 0x3400b801f02ce 0xc2c00d400b805a 0x5c002802d02ce) (w 0x5c005831b0016 0x2e07280058006 0xa42d580850055 0xc4272400d800a))) (q (q (w 0x120c016800509c2 0xaa00bc4e304d6 0x17c12b839b085e 0x5c01680290616) (w 0x132a00bc00b000a 0x1426885f106c2 0x138c26884dd00a6 0x109400b80050016)) (q (w 0x37c13582af08c6 0x1401084d08037 0x31c1ba82fe803f 0xabc212801e8043) (w 0x14dc01081a6803f 0x29403140218982 0x5c016801b0256 0x542d5401b8016))))) (q (q (w 0x1405f80d10056 0x137401084e0802b 0x118c00d800509c6 0x5e00b826b0a7a) (w 0xb200dc02d02e2 0x1274265402182e2 0xae27280590047 0x1244260853700d1)) (w 0x5c06f802b0063 0x108c157846509ba 0x99c2a1826b0a7a 0xae27180050036)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123155906756687),(1,33),(2,207),(5,16107962400),(6,12282118190),(7,72844274430684240670031904),(8,9187564032779745599534),(9,55),(10,15436537903),(11,16108011552),(12,87421711753262),(13,16106504224),(14,1121528813467197597),(15,10603585568),(16,1892398),(17,25502646393),(18,74962293209700666021363758),(19,1117019163707097185),(20,12282028078),(21,16644964384),(22,182),(24,61151262878702077612366869693851099183),(26,132506251944093),(28,136905372786913),(32,136901480063123),(34,136905372786909),(38,1121528813870022832),(44,10671595665),(46,1085460979356147758),(47,136901479964718),(50,87420906364974),(53,208930431516828),(56,87971601817747),(61,7600707155339020124207),(62,132503030603822),(68,16644276316),(69,97317987409966),(71,1035928529408147503),(75,136904298438801),(83,4462655056206179551408873255616652),(85,1121523313090658473),(88,8523116425415165526063),(89,8264857503134874009646),(93,136905104351415),(101,927828944950026287),(111,2031774),(170,15503646855),(189,1121528813870096564),(212,85221950218374),(231,116010826260627),(232,136904768413877),(242,1117015863359963196),(266,436893146467786766),(281,9187514500330670375112),(302,132506252378321),(307,416),(309,424),(311,24181431293125797785845777),(321,113260302041120),(327,10551893412126692425745),(343,428),(371,544988887132012576),(394,1121528813467697312),(398,1121523865665069209),(408,10469777501),(416,87421711704209),(419,1008923428546789520),(427,87421443252270),(431,136351656902713),(459,1121528813467541680),(482,413),(501,1085491220020134100),(507,716158662213771398),(511,106394622638973023098249248),(516,16711606425),(520,432),(529,3481969),(538,3547423),(539,828762947488833683),(552,3416379),(561,3481935),(562,3514703),(566,3514715),(572,1121528812863414441),(576,14161469606),(609,8117414155483744403483),(645,12323397906179002335311),(646,1121528814205984976),(651,136904298954960),(653,1121528813870317779),(656,1121528813870096557),(659,132506722082992),(660,1712329),(661,8892366588004559020166),(670,3481903),(671,1278013),(672,8265136755452319170704),(673,3416445),(684,14497259667),(694,1121528813870317752),(701,126457931743366),(703,1121528813870252205),(706,1121530463808970968),(715,1085466478122434705),(718,15503917191),(725,12282282130),(726,16711999689),(760,113260301246479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2394460,get4 s2394460 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2394460 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x2c018809700d5 0xabc2368465002e 0x1144135853d0846 0x6c01582670a86) (w 0x2e271800509ba 0x6a200bc34107ed 0x8040818107086e 0x2e001800a8037)) (q (w 0xae009840909ad 0x1426e800101be 0x1404b82828003 0xe5c119403181be) (w 0xa3c260807d058e 0x2c01884cb019a 0x104421a84dd0002 0x134400f80df000a))) (q (q (w 0x143414b82148003 0x2c00984d70176 0x401084df0be2 0x9ba00fc00501be) (w 0x5ec117803f0986 0xbb426081330012 0x156417481fd027e 0x11e428d8297058e)) (q (w 0x145c1f5856d0b0a 0x114185859d062a 0x7c0168393063a 0x400284dd0016) (w 0x600184d101be 0xd7c2628301001d 0x2c00984d909b6 0x2c1cf8024801f)))) (q (q (q (w 0x1941ab807d001e 0x3e005800100ba 0x14fc0f28029004d 0xffc26f40138032) (w 0xf14009800508e2 0x3e000800f005a 0x3c009c0150059 0x22200cc021001f)) (q (w 0x5c00fc4df0662 0x3c016800102aa 0xbdc06e850a802f 0x32c17384630012) (w 0x130400f829f04d6 0x6400284dd09ca 0x4007802d02aa 0x2a007c4df002e))) (q (q (w 0x8c0078001006a 0xc27283c5094a 0x3e090801a8007 0x401680710019) (w 0xbcc1f78526802f 0x4429585290596 0x120409f81090116 0x10406d81cf05aa)) (q (w 0x84002800d0af6 0x74016802900be 0x5c09180030016 0x150405340178002) (w 0x4fc2bf8521068e 0x53408481d1005e 0x16ac06e83930b5a 0x2c02c8009011e))))) (q (q (q (w 0x7400780050196 0x401680030016 0x55400a4009802e 0x2600b802d0012) (w 0x2ca007c02b0005 0x14006857b0136 0x4004802d0052 0x974008400f801e)) (q (w 0xc2c0208559027e 0xb402f800b001a 0x36010800f0006 0x1c03d400f8026) (w 0x1409a80b1020e 0x1340558596800b 0xb4005839303a2 0x12003c003001e))) (w 0x55420480070072 0x2c0018001005a 0x7800d0012 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  intro h32 h55 h59 h61 h75 h95 h96 h107 h111 h117 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u29 := (R (R (R Z4050 u32 32) u93 93) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u57 := (R (R (R Z4076 u32 32) u96 96) u121 121)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have good : Claims4 f s2394460 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1430,(R u62 (R Z3200 u61 61) 62),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z387,(R Z1983 u55 55),Z3787,Z387⟩,⟨(R (R Z772 u75 75) u111 111),Z2242,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R u82 Z1103 82),Z2636,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z176,(R u63 Z1572 63),Z3333,Z176⟩,⟨Z491,Z2021,Z3866,Z491⟩,⟨Z804,(R u45 Z2283 45),Z804,Z804⟩,⟨(R (R Z1180 u95 95) u119 119),(R u117 Z2736 117),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z287,(R Z1795 u97 97),Z3539,Z287⟩,⟨(R Z612 u75 75),Z2054,(R (R Z3903 u32 32) u96 96),(R Z612 u75 75)⟩,⟨Z917,(R (R Z2380 u109 109) u126 126),Z917,Z917⟩,⟨Z1235,(R Z2884 u55 55),Z1235,Z1235⟩⟩,⟨⟨Z330,(R (R Z1900 u97 97) u109 109),Z3680,Z330⟩,⟨(R (R Z668 u93 93) u109 109),(R u98 Z2152 98),(R (R Z4073 u32 32) u96 96),(R (R Z668 u93 93) u109 109)⟩,⟨(R u18 Z985 18),(R (R Z2482 u111 111) u128 128),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z1364 u59 59),(R (R (R Z3016 u114 114) u121 121) u126 126),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1446 u96 96),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z400,Z1991,Z3827,Z400⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R u107 Z2254 107),(R (R (R Z776 u75 75) u95 95) u111 111),(R (R (R Z776 u75 75) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2647,(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1736 98),Z3341,(R Z190 u66 66)⟩,⟨(R Z510 u66 66),Z2039,Z3875,(R Z510 u66 66)⟩,⟨Z810,Z2329,Z810,Z810⟩,⟨(R Z1203 u32 32),Z2753,(R Z1203 u32 32),(R Z1203 u32 32)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1829 98),Z3572,(R Z296 u66 66)⟩,⟨(R Z616 u75 75),Z2058,Z3928,(R Z616 u75 75)⟩,⟨Z948,(R u63 (R u45 Z2398 45) 63),Z948,Z948⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R Z2906 u119 119) u128 128),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨Z336,(R u98 Z1936 98),Z3735,Z336⟩,⟨Z715,(R u98 Z2163 98),Z4112,Z715⟩,⟨(R u82 Z1000 82),(R Z2487 u128 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R Z3093 u59 59),(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u62 (R u29 Z1507 29) 62),(R u63 Z3269 63),(R u65 Z126 65)⟩,⟨Z404,(R (R Z2008 u111 111) u119 119),Z3831,Z404⟩,⟨Z781,(R u107 Z2258 107),Z781,Z781⟩,⟨(R Z1154 u55 55),Z2665,(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨(R u65 Z225 65),Z1752,Z3464,(R u65 Z225 65)⟩,⟨Z524,Z2043,Z3880,Z524⟩,⟨Z818,(R u45 Z2333 45),Z818,Z818⟩,⟨Z1215,(R u117 Z2782 117),Z1215,Z1215⟩⟩,⟨⟨Z308,(R u98 Z1839 98),Z3591,Z308⟩,⟨(R u29 Z630 29),(R u57 (R u45 Z2070 45) 57),(R (R Z3966 u32 32) u96 96),(R u29 Z630 29)⟩,⟨Z961,Z2453,Z961,Z961⟩,⟨(R u82 Z1323 82),(R u57 Z2922 57),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z343,(R u98 Z1944 98),Z3758,Z343⟩,⟨Z721,(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),Z721,Z721⟩,⟨(R u82 Z1011 82),Z2594,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1394,(R (R Z3118 u123 123) u128 128),Z1394,Z1394⟩⟩⟩,⟨⟨⟨Z146,(R u63 (R u29 Z1566 29) 63),Z3318,Z146⟩,⟨(R u65 Z449 65),Z2013,Z3858,(R u65 Z449 65)⟩,⟨Z788,Z2266,Z788,Z788⟩,⟨Z1161,Z2691,Z1161,Z1161⟩⟩,⟨⟨(R u65 Z237 65),(R u107 Z1781 107),Z3489,(R u65 Z237 65)⟩,⟨Z606,Z2047,Z3884,Z606⟩,⟨(R u82 Z906 82),(R u62 Z2345 62),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1229 u96 96),(R (R Z2805 u114 114) u126 126),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨Z318,(R u45 Z1867 45),Z3620,Z318⟩,⟨(R u45 (R u29 Z634 29) 45),Z2117,Z4041,(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z967 u81 81),Z2460,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u82 Z1334 82),Z2965,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z347,Z1962,Z3763,Z347⟩,⟨Z747,Z2235,Z747,Z747⟩,⟨(R u29 Z1037 29),(R (R Z2620 u55 55) u59 59),(R u29 Z1037 29),(R u29 Z1037 29)⟩,⟨(R Z1415 u32 32),(R (R Z3122 u123 123) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1436,(R u63 Z3235 63),(R u65 Z24 65)⟩,⟨Z392,(R Z1984 u55 55),Z3789,Z392⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u107 Z2250 107),(R (R (R Z773 u75 75) u95 95) u111 111),(R (R (R Z773 u75 75) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z184,(R u63 Z1573 63),Z3335,Z184⟩,⟨Z497,Z2025,Z3868,Z497⟩,⟨Z805,(R (R u45 Z2299 45) u61 61),Z805,Z805⟩,⟨(R (R Z1181 u95 95) u119 119),(R u125 (R u117 Z2744 117) 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z288,(R u98 Z1826 98),Z3540,Z288⟩,⟨(R Z613 u75 75),Z2055,Z3916,(R Z613 u75 75)⟩,⟨Z922,(R u63 (R u45 Z2385 45) 63),Z922,Z922⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2897,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨Z331,(R u34 Z1911 34),Z3684,Z331⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 Z2154 98),(R (R Z4075 u32 32) u96 96),(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z997 82),(R (R Z2484 u111 111) u128 128),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1367 u59 59),Z3071,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u29 Z1470 29) u61 61),(R u63 (R u62 Z3265 62) 63),(R u1 Z102 1)⟩,⟨Z401,Z1997,Z3828,Z401⟩,⟨Z777,(R u107 Z2255 107),Z777,Z777⟩,⟨(R u82 Z1120 82),Z2652,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1739 98),Z3399,(R Z191 u66 66)⟩,⟨Z513,Z2040,Z3876,Z513⟩,⟨Z812,(R u45 Z2330 45),Z812,Z812⟩,⟨Z1211,(R u62 Z2767 62),Z1211,Z1211⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1836 98),Z3579,(R Z298 u66 66)⟩,⟨Z618,Z2059,(R (R Z3946 u32 32) u96 96),Z618⟩,⟨Z950,(R u63 Z2402 63),Z950,Z950⟩,⟨(R u82 Z1316 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z340,(R u98 Z1937 98),Z3738,Z340⟩,⟨Z718,(R u107 Z2198 107),Z4139,Z718⟩,⟨(R u82 Z1007 82),Z2488,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1391 u75 75) u123 123),(R Z3094 u59 59),(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u62 (R u29 Z1509 29) 62),(R u63 Z3270 63),(R u65 Z127 65)⟩,⟨Z405,(R (R Z2009 u111 111) u119 119),Z3833,Z405⟩,⟨Z782,(R u107 Z2259 107),Z782,Z782⟩,⟨(R Z1155 u55 55),Z2678,(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨(R u65 Z227 65),Z1765,Z3465,(R u65 Z227 65)⟩,⟨Z529,Z2044,Z3881,Z529⟩,⟨(R Z824 u96 96),(R u62 (R u45 Z2339 45) 62),(R Z824 u96 96),(R Z824 u96 96)⟩,⟨Z1218,(R u117 Z2783 117),Z1218,Z1218⟩⟩,⟨⟨Z309,Z1850,Z3595,Z309⟩,⟨(R u45 Z631 45),(R u57 (R u45 Z2083 45) 57),Z3972,(R u45 Z631 45)⟩,⟨Z962,Z2456,Z962,Z962⟩,⟨(R u82 Z1325 82),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z344,(R u98 Z1948 98),Z3759,Z344⟩,⟨Z722,(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z722,Z722⟩,⟨Z1021,Z2598,Z1021,Z1021⟩,⟨Z1398,(R (R Z3119 u123 123) u128 128),Z1398,Z1398⟩⟩⟩,⟨⟨⟨Z159,(R u63 (R u29 Z1568 29) 63),Z3327,Z159⟩,⟨(R u65 Z450 65),Z2016,Z3859,(R u65 Z450 65)⟩,⟨Z790,Z2267,Z790,Z790⟩,⟨Z1167,(R Z2696 u114 114),Z1167,Z1167⟩⟩,⟨⟨(R u65 Z238 65),(R u107 Z1789 107),Z3495,(R u65 Z238 65)⟩,⟨Z609,Z2051,Z3885,Z609⟩,⟨(R u82 Z907 82),Z2368,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1232 u96 96),Z2859,(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨Z320,(R u117 Z1881 117),Z3632,Z320⟩,⟨Z645,(R u98 Z2145 98),Z4048,Z645⟩,⟨(R Z969 u81 81),Z2461,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1341,(R u62 (R u57 Z2966 57) 62),Z1341,Z1341⟩⟩,⟨⟨Z349,(R Z1979 u55 55),Z3764,Z349⟩,⟨Z748,Z2236,Z748,Z748⟩,⟨(R u117 Z1053 117),Z2623,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1423,(R u62 Z3194 62),Z1423,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1441 u96 96),(R u63 Z3236 63),(R u65 Z25 65)⟩,⟨Z396,Z1985,Z3816,Z396⟩,⟨(R (R Z774 u95 95) u111 111),(R u107 Z2252 107),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1108 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨Z185,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3337,Z185⟩,⟨Z498,Z2028,Z3873,Z498⟩,⟨Z807,(R (R u45 Z2300 45) u61 61),Z807,Z807⟩,⟨Z1182,(R u125 (R u117 Z2746 117) 125),Z1182,Z1182⟩⟩,⟨⟨Z289,(R u98 Z1827 98),Z3543,Z289⟩,⟨(R Z614 u75 75),Z2056,Z3923,(R Z614 u75 75)⟩,⟨Z934,(R u63 Z2390 63),Z934,Z934⟩,⟨(R u57 (R u29 Z1254 29) 57),Z2901,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩⟩,⟨⟨Z334,(R u34 Z1917 34),Z3686,Z334⟩,⟨(R (R Z670 u93 93) u109 109),(R u98 Z2157 98),(R (R Z4077 u32 32) u96 96),(R (R Z670 u93 93) u109 109)⟩,⟨(R u82 Z998 82),(R (R Z2485 u111 111) u128 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1369,Z3085,Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u29 Z1473 29) u61 61),(R u63 (R u62 Z3266 62) 63),(R u65 Z117 65)⟩,⟨Z402,(R (R Z2005 u111 111) u119 119),Z3829,Z402⟩,⟨Z778,(R u107 Z2256 107),Z778,Z778⟩,⟨Z1129,Z2655,Z1129,Z1129⟩⟩,⟨⟨(R Z193 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3460,(R Z193 u66 66)⟩,⟨Z517,Z2041,Z3877,Z517⟩,⟨Z814,(R u45 Z2331 45),Z814,Z814⟩,⟨Z1212,(R u62 Z2768 62),Z1212,Z1212⟩⟩,⟨⟨Z300,(R u98 Z1837 98),Z3582,Z300⟩,⟨(R u29 Z621 29),Z2060,Z3952,(R u29 Z621 29)⟩,⟨Z952,Z2435,Z952,Z952⟩,⟨(R u82 Z1319 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z341,(R u98 Z1942 98),Z3739,Z341⟩,⟨Z719,(R (R (R u107 Z2217 107) u111 111) u123 123),Z719,Z719⟩,⟨(R u82 Z1009 82),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z3096 u59 59),(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u62 (R u29 Z1510 29) 62),(R u63 Z3272 63),(R u65 Z130 65)⟩,⟨(R u65 Z437 65),(R (R Z2010 u111 111) u119 119),Z3835,(R u65 Z437 65)⟩,⟨Z784,Z2261,Z784,Z784⟩,⟨Z1156,Z2682,Z1156,Z1156⟩⟩,⟨⟨(R u65 Z231 65),(R u107 Z1777 107),Z3467,(R u65 Z231 65)⟩,⟨Z565,Z2045,Z3882,Z565⟩,⟨(R Z829 u96 96),(R u62 Z2341 62),(R Z829 u96 96),(R Z829 u96 96)⟩,⟨Z1224,(R u117 Z2789 117),Z1224,Z1224⟩⟩,⟨⟨Z310,Z1852,Z3596,Z310⟩,⟨(R u29 Z632 29),(R u107 Z2094 107),(R (R Z4019 u32 32) u96 96),(R u29 Z632 29)⟩,⟨Z963,Z2458,Z963,Z963⟩,⟨(R u82 Z1328 82),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z345,Z1955,Z3760,Z345⟩,⟨Z723,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z723,Z723⟩,⟨Z1023,Z2604,Z1023,Z1023⟩,⟨Z1403,(R (R Z3120 u123 123) u128 128),Z1403,Z1403⟩⟩⟩,⟨⟨⟨Z172,(R u63 (R u29 Z1569 29) 63),Z3328,Z172⟩,⟨(R u65 Z452 65),Z2019,Z3860,(R u65 Z452 65)⟩,⟨Z792,Z2268,Z792,Z792⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2697 u114 114),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z275,(R u107 Z1790 107),Z3496,Z275⟩,⟨Z610,Z2052,Z3886,Z610⟩,⟨(R u82 Z910 82),Z2370,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1233 u96 96),(R Z2880 u55 55),(R Z1233 u96 96),(R Z1233 u96 96)⟩⟩,⟨⟨Z328,Z1882,Z3639,Z328⟩,⟨Z646,(R u98 Z2148 98),(R (R Z4067 u32 32) u96 96),Z646⟩,⟨(R u18 Z972 18),Z2474,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1349,(R u62 Z2978 62),Z1349,Z1349⟩⟩,⟨⟨Z352,Z1980,Z3774,Z352⟩,⟨Z749,Z2240,Z749,Z749⟩,⟨(R u117 Z1065 117),Z2624,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1424,(R u62 (R Z3198 u61 61) 62),Z1424,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1442 u96 96),(R u63 Z3246 63),(R u65 Z28 65)⟩,⟨Z399,Z1988,Z3826,Z399⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R u107 Z2253 107),(R (R (R Z775 u75 75) u95 95) u111 111),(R (R (R Z775 u75 75) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R Z189 u66 66),(R u98 Z1735 98),Z3339,(R Z189 u66 66)⟩,⟨(R Z509 u66 66),Z2031,Z3874,(R Z509 u66 66)⟩,⟨Z808,(R (R u45 Z2302 45) u61 61),Z808,Z808⟩,⟨Z1192,(R (R u117 Z2749 117) u119 119),Z1192,Z1192⟩⟩,⟨⟨(R Z294 u66 66),(R u98 Z1828 98),Z3551,(R Z294 u66 66)⟩,⟨(R Z615 u75 75),Z2057,(R (R Z3925 u32 32) u96 96),(R Z615 u75 75)⟩,⟨Z935,(R u63 (R u45 Z2396 45) 63),Z935,Z935⟩,⟨Z1264,Z2904,Z1264,Z1264⟩⟩,⟨⟨Z335,(R u98 Z1932 98),Z3733,Z335⟩,⟨Z707,(R u98 Z2160 98),Z4105,Z707⟩,⟨(R u82 Z999 82),(R (R Z2486 u111 111) u128 128),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1388 u75 75) u95 95),(R Z3092 u59 59),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1500,(R u63 (R u62 Z3267 62) 63),(R u65 Z118 65)⟩,⟨Z403,(R Z2006 u111 111),Z3830,Z403⟩,⟨Z779,(R u107 Z2257 107),Z779,Z779⟩,⟨(R Z1153 u55 55),Z2656,(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨(R u65 Z221 65),Z1746,Z3462,(R u65 Z221 65)⟩,⟨Z518,Z2042,Z3878,Z518⟩,⟨Z816,(R u62 (R u45 Z2332 45) 62),Z816,Z816⟩,⟨Z1214,(R (R Z2776 u50 50) u53 53),Z1214,Z1214⟩⟩,⟨⟨Z307,(R u98 Z1838 98),Z3589,Z307⟩,⟨(R u45 (R u29 Z628 29) 45),Z2064,Z3964,(R u45 (R u29 Z628 29) 45)⟩,⟨Z960,Z2450,Z960,Z960⟩,⟨(R u82 Z1322 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z342,(R u98 Z1943 98),Z3756,Z342⟩,⟨Z720,(R (R u107 (R Z2218 u75 75) 107) u111 111),Z720,Z720⟩,⟨(R u82 Z1010 82),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z3117,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R (R Z1548 u93 93) u96 96) u126 126),Z3317,(R Z139 u75 75)⟩,⟨(R u65 Z440 65),Z2011,Z3837,(R u65 Z440 65)⟩,⟨Z786,Z2262,Z786,Z786⟩,⟨Z1158,Z2690,Z1158,Z1158⟩⟩,⟨⟨(R u65 Z233 65),(R u107 Z1780 107),Z3488,(R u65 Z233 65)⟩,⟨Z575,Z2046,Z3883,Z575⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u62 Z2343 62),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1227,Z2795,Z1227,Z1227⟩⟩,⟨⟨Z315,(R u45 Z1854 45),Z3613,Z315⟩,⟨(R u45 Z633 45),(R (R (R Z2115 u97 97) u109 109) u121 121),(R (R Z4035 u32 32) u96 96),(R u45 Z633 45)⟩,⟨(R Z966 u81 81),Z2459,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u82 Z1329 82),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z346,Z1958,Z3762,Z346⟩,⟨Z724,Z2223,Z724,Z724⟩,⟨(R u29 Z1025 29),(R (R Z2619 u55 55) u59 59),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1404,(R Z3121 u123 123),Z1404,Z1404⟩⟩⟩,⟨⟨⟨Z174,(R u63 Z1571 63),Z3331,Z174⟩,⟨Z486,Z2020,Z3861,Z486⟩,⟨Z795,Z2275,Z795,Z795⟩,⟨(R (R Z1179 u95 95) u119 119),(R u125 (R u117 Z2735 117) 125),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z281,(R u107 Z1792 107),Z3536,Z281⟩,⟨Z611,Z2053,Z3895,Z611⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2376 u109 109) u126 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1234 u96 96),(R Z2881 u55 55),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z329,(R u117 Z1894 117),Z3641,Z329⟩,⟨(R (R Z667 u93 93) u109 109),(R u98 Z2151 98),(R (R Z4070 u32 32) u96 96),(R (R Z667 u93 93) u109 109)⟩,⟨(R u18 Z981 18),Z2479,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1363 u59 59),Z3007,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨Z378,(R Z1982 u55 55),Z3784,Z378⟩,⟨Z750,Z2241,Z750,Z750⟩,⟨(R u18 Z1094 18),Z2630,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1429,(R u62 (R Z3199 u61 61) 62),Z1429,Z1429⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
