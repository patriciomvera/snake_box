import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524279136281) (lf 1843297) (lf 113260167282716)) (node (lf 936845489248256136) (lf 12953551024) (lf 7584211051) (lf 117660629778496)) (node (lf 990895282651873420) (lf 4058707078566841499662) (lf 8121147479) (lf 990895282651873420)) (node (lf 1417261) (lf 4353854988144777773126) (lf 8658034801) (lf 1417261))) (node (node (lf 11208417415) (lf 4501284810151336230954) (lf 106994141352965631956762658) (lf 13825761358)) (node (lf 117108525703317) (lf 56630151012359) (lf 4722875450107926216784) (lf 133054732320846)) (node (lf 35736342700049) (lf 44535523123217) (lf 136905641107641) (lf 35736342700049)) (node (lf 4058562945234340462606) (lf 66526963769431) (lf 3227973) (lf 4058562945234340462606))) (node (node (lf 13624270987) (lf 106115557187765) (lf 8781695141208057757862) (lf 14362001454)) (node (lf 48932092911641) (lf 13490512009) (lf 1085497268139327664) (lf 15033213024)) (node (lf 1482921) (lf 132505178579089) (lf 16846315707) (lf 1482921)) (node (lf 8855301943827363070096) (lf 136903762026649) (lf 9664118800) (lf 8855301943827363070096))) (node (node (lf 43433863536647) (lf 4362592315) (lf 1080992019110232232) (lf 15435874358)) (node (lf 10537361555) (lf 1679437) (lf 1126033512673722546) (lf 10537361555)) (node (lf 15637815465) (lf 117661972979858) (lf 1056879) (lf 15637815465)) (node (lf 16443187381) (lf 53332555817037) (lf 102264782405656) (lf 16443187381)))) (node (node (node (lf 1204363) (lf 136901614280857) (lf 4722803383716721393696) (lf 126454307012636)) (node (lf 10403094675) (lf 680003) (lf 7449960551) (lf 126456722931776)) (node (lf 10335993998) (lf 131405666967751) (lf 7986896951) (lf 10335993998)) (node (lf 15906218155) (lf 119311441748167) (lf 8657969217) (lf 15906218155))) (node (node (lf 84122371432583) (lf 103916399648923) (lf 893029) (lf 15033172003)) (node (lf 47830433718291) (lf 127008023060679) (lf 132507192107241) (lf 14362124374)) (node (lf 319523) (lf 62128917192721) (lf 136905573990584) (lf 319523)) (node (lf 62125695688721) (lf 66526963769369) (lf 3162467) (lf 62125695688721))) (node (node (lf 7453250302387237781643) (lf 103916399665309) (lf 1908841) (lf 15435874350)) (node (lf 119307280507017) (lf 15638143177) (lf 4501537042520552914994) (lf 133055940280416)) (node (lf 30239724216359) (lf 132506252353681) (lf 16846266557) (lf 30239724216359)) (node (lf 63225878437907) (lf 136903761928345) (lf 117657408552976) (lf 63225878437907))) (node (node (lf 13892706443) (lf 4228341807) (lf 4501501009324950700074) (lf 16643981366)) (node (lf 102814874558603) (lf 14832738507) (lf 16712114419) (lf 102814874558603)) (node (lf 8560118009301034123400) (lf 14564368595) (lf 1007727) (lf 8560118009301034123400)) (node (lf 65424633258023) (lf 15101305037) (lf 10201284632) (lf 65424633258023)))) (node (node (node (lf 1105927) (lf 136901614182553) (lf 123709823844560) (lf 136349911810076)) (node (lf 12013723795) (lf 1745097) (lf 7449927727) (lf 136352327729216)) (node (lf 1228942) (lf 131405532717199) (lf 2039929) (lf 1228942)) (node (lf 12684992653) (lf 118761685926086) (lf 3293443) (lf 12684992653))) (node (node (lf 756688309946753158) (lf 1126003273486450858) (lf 4353927054535982596134) (lf 16107462768)) (node (lf 118207768879251) (lf 127007486173319) (lf 132507057856721) (lf 133055269191766)) (node (lf 1400995) (lf 123709085573321) (lf 8255332459) (lf 1400995)) (node (lf 132503030833297) (lf 123709622509769) (lf 3342701) (lf 132503030833297))) (node (node (lf 112710479093899) (lf 106115557138589) (lf 132506789404841) (lf 16643981358)) (node (lf 828746454143238280) (lf 1663051) (lf 134706483585203) (lf 133056342933606)) (node (lf 92370185240710) (lf 50033618231379) (lf 15906611389) (lf 92370185240710)) (node (lf 1089973376486105250) (lf 9150593986187708924056) (lf 9664544784) (lf 1089973376486105250))) (node (node (lf 97316511015053) (lf 4722659250934311747632) (lf 13429720636300764741676) (lf 12482986042)) (node (lf 1286173) (lf 15906513101) (lf 16443662517) (lf 1286173)) (node (lf 58827831877675) (lf 14832836821) (lf 974943) (lf 58827831877675)) (node (lf 4353710854812276670486) (lf 14832738461) (lf 131951596797976) (lf 4353710854812276670486)))) (node (node (node (lf 13355786375) (lf 1116994424494424216) (lf 123709823844560) (lf 1335350)) (node (lf 14161436819) (lf 47834058006599) (lf 16040911055) (lf 123159127523406)) (node (lf 53328528777241) (lf 1071971074416656526) (lf 4722911483303528431672) (lf 53328528777241)) (node (lf 61026184060967) (lf 118761685827734) (lf 3309861) (lf 61026184060967))) (node (node (lf 10403029131) (lf 1548349) (lf 128108608643271) (lf 12482723886)) (node (lf 14429642899) (lf 1035945575462789254) (lf 1085498367919587536) (lf 868442)) (node (lf 1384611) (lf 123709085573265) (lf 8255266875) (lf 1384611)) (node (lf 132504104607889) (lf 119311441666201) (lf 83572547584016) (lf 132504104607889))) (node (node (lf 918828891648401546) (lf 12953559197) (lf 136905372803241) (lf 14362001462)) (node (lf 972878684850651272) (lf 50033081278475) (lf 1126034063570518194) (lf 16643981418)) (node (lf 12416524455) (lf 133605092925651) (lf 137454792966332) (lf 12416524455)) (node (lf 12685058227) (lf 4501428942933745811482) (lf 85772107743256) (lf 12685058227))) (node (node (lf 792713258540826760) (lf 106115557171377) (lf 132507057627309) (lf 131953878499386)) (node (lf 121508719730837) (lf 15906480269) (lf 16443416757) (lf 121508719730837)) (node (lf 58827831861259) (lf 14832803989) (lf 778303) (lf 58827831861259)) (node (lf 35737953558569) (lf 6510338127) (lf 10469359644) (lf 35737953558569))))) (node (node (node (node (lf 1138823) (lf 66524816023577) (lf 53332555800657) (lf 117658213859356)) (node (lf 936845489248239752) (lf 12953518256) (lf 7584211047) (lf 12885639232)) (node (lf 8117414155484147122316) (lf 4058707078566841466894) (lf 8121147447) (lf 8117414155484147122316)) (node (lf 7315267629) (lf 4353854988144777773078) (lf 8658034785) (lf 7315267629))) (node (node (lf 13355901063) (lf 4501284810151336230938) (lf 15436898466) (lf 14362001443)) (node (lf 954862087250813074) (lf 118211393167559) (lf 4722875450107926216752) (lf 136353267253326)) (node (lf 53328528744465) (lf 62128917192783) (lf 136904835801273) (lf 53328528744465)) (node (lf 1450033) (lf 53332287348761) (lf 3293509) (lf 1450033))) (node (node (lf 11476885643) (lf 106115557187757) (lf 1044962122311188646) (lf 737326)) (node (lf 101715094462613) (lf 14564335817) (lf 1990771) (lf 126458870415456)) (node (lf 1482925) (lf 132506252353737) (lf 16846332141) (lf 1482925)) (node (lf 1466419) (lf 136904298930377) (lf 102264245534736) (lf 1466419))) (node (node (lf 9731956875) (lf 4362592311) (lf 1117020816129196200) (lf 868406)) (node (lf 10537361547) (lf 7315529805) (lf 2007157) (lf 10537361547)) (node (lf 12416524425) (lf 133055135768722) (lf 1056863) (lf 12416524425)) (node (lf 12685058197) (lf 53332555816989) (lf 105563317338136) (lf 12685058197)))) (node (node (node (lf 1335435) (lf 106115288604825) (lf 4722803383716721328160) (lf 10469851164)) (node (lf 12013707411) (lf 811075) (lf 7449960527) (lf 12885770304)) (node (lf 10335993998) (lf 114912858267791) (lf 7986798679) (lf 10335993998)) (node (lf 12685025453) (lf 119311441748119) (lf 8657838145) (lf 12685025453))) (node (node (lf 92919001325703) (lf 103916399583387) (lf 958565) (lf 15033720928)) (node (lf 47830433718279) (lf 118210990497927) (lf 132507192107217) (lf 126458199326806)) (node (lf 352291) (lf 123709085573325) (lf 136904768684216) (lf 352291)) (node (lf 62126769446929) (lf 123709622509781) (lf 3309923) (lf 62126769446929))) (node (node (lf 86321394720907) (lf 12685107381) (lf 66528037642343) (lf 868398)) (node (lf 101715094446217) (lf 14564270217) (lf 4501537041969656250418) (lf 136354475212896)) (node (lf 30239724199943) (lf 8265082710607389065360) (lf 16443613405) (lf 30239724199943)) (node (lf 133603213615283) (lf 9150593986187843240136) (lf 9664413712) (lf 133603213615283))) (node (node (lf 13892706439) (lf 4228309039) (lf 4501501009324950503466) (lf 105565599039546)) (node (lf 12550627475) (lf 15906480331) (lf 136905641320661) (lf 12550627475)) (node (lf 1400875) (lf 14832804051) (lf 1007711) (lf 1400875)) (node (lf 4353710855362368127014) (lf 123709890863261) (lf 123155503644696) (lf 4353710855362368127014)))) (node (node (node (lf 9597689991) (lf 864792845361676440) (lf 15101296856) (lf 376867)) (node (lf 14161207443) (lf 1745101) (lf 7449731119) (lf 14362001475)) (node (lf 10335993998) (lf 131405532684431) (lf 66528440295513) (lf 10335993998)) (node (lf 15906349229) (lf 972895731106496662) (lf 3326211) (lf 15906349229))) (node (node (lf 900812294115631238) (lf 1126003273486450842) (lf 4353927054535982366758) (lf 16241680498)) (node (lf 10268893319) (lf 127008023044231) (lf 132507057856689) (lf 136353804124246)) (node (lf 1466531) (lf 132505178595529) (lf 8255332443) (lf 1466531)) (node (lf 106114751733905) (lf 136904298930391) (lf 3309941) (lf 106114751733905))) (node (node (lf 95118293082253) (lf 12953559221) (lf 136904835915977) (lf 12482723894)) (node (lf 972861642219094152) (lf 50033081294923) (lf 138005018599635) (lf 136354877866086)) (node (lf 126455045701766) (lf 63228026216531) (lf 137455329968348) (lf 126455045701766)) (node (lf 1089970077883973778) (lf 50033349713947) (lf 131951059927056) (lf 1089970077883973778))) (node (node (lf 97316511015049) (lf 4722659250934311747616) (lf 13429734148748914294828) (lf 123157785346106)) (node (lf 86322065875085) (lf 14027432077) (lf 16712114389) (lf 86322065875085)) (node (lf 32438747488267) (lf 16443449557) (lf 974911) (lf 32438747488267)) (node (lf 1515577) (lf 1008927826794610844) (lf 133051108442136) (lf 1515577)))) (node (node (node (lf 10134610055) (lf 1116998273120665752) (lf 1859683) (lf 12483584058)) (node (lf 86321931657363) (lf 56630687899719) (lf 131957436235982) (lf 126457662455886)) (node (lf 35736342732817) (lf 1071971074416623758) (lf 4722911483302723125304) (lf 35736342732817)) (node (lf 4058562945784431853606) (lf 118211594469526) (lf 3326245) (lf 4058562945784431853606))) (node (node (lf 13624254603) (lf 35738222026805) (lf 131407143526599) (lf 12885426222)) (node (lf 14429642887) (lf 14027399367) (lf 1085498367919587504) (lf 16107044954)) (node (lf 1417379) (lf 132505178595473) (lf 8255135803) (lf 1417379)) (node (lf 864788446778294416) (lf 136903762043033) (lf 85771570872336) (lf 864788446778294416))) (node (node (lf 918828892453707914) (lf 12685058205) (lf 132506789159081) (lf 737334)) (node (lf 1269787) (lf 58829979607051) (lf 1126034063570387122) (lf 133057014022256)) (node (lf 15637749927) (lf 118211795902611) (lf 134156258083004) (lf 15637749927)) (node (lf 16443154611) (lf 4501428942383386017818) (lf 10939990040) (lf 16443154611))) (node (node (lf 936828446616682632) (lf 106115490054320) (lf 15906480301) (lf 133053390143546)) (node (lf 846763051944411276) (lf 8707854109071898132620) (lf 1117027414004367540) (lf 846763051944411276)) (node (lf 102815948431499) (lf 16443416725) (lf 4722915986902753198142) (lf 102815948431499)) (node (lf 35737953558553) (lf 6376087639) (lf 10469425180) (lf 35737953558553))))) (node (node (node (node (lf 1204359) (lf 106115288703129) (lf 4722803383716721393744) (lf 10469720092)) (node (lf 5570453523) (lf 581699) (lf 7584211023) (lf 123158187999296)) (node (lf 990895282651824268) (lf 4058707078016750108686) (lf 7986896999) (lf 990895282651824268)) (node (lf 11879686315) (lf 4353854988144777674774) (lf 8658034753) (lf 11879686315))) (node (node (lf 13356032135) (lf 4501284810151336165402) (lf 16242204834) (lf 14362632278)) (node (lf 954862087519248530) (lf 127007486189767) (lf 4722875450107926020144) (lf 14362034262)) (node (lf 53330676293657) (lf 53331750412305) (lf 136905574121688) (lf 53330676293657)) (node (lf 35737416622097) (lf 66526426882073) (lf 3342661) (lf 35737416622097))) (node (node (lf 13624369291) (lf 106115557187741) (lf 1071984270166769830) (lf 15033172014)) (node (lf 119307280507029) (lf 15638077641) (lf 4501537042520553046098) (lf 15033253984)) (node (lf 98967590600866) (lf 123709085524113) (lf 16846332125) (lf 98967590600866)) (node (lf 63225610018867) (lf 123709622395033) (lf 105562780467216) (lf 63225610018867))) (node (node (lf 9731956871) (lf 4362592303) (lf 1117024664621220008) (lf 16107044918)) (node (lf 12550643867) (lf 7315628109) (lf 66528306159669) (lf 12550643867)) (node (lf 15637881001) (lf 133055269986450) (lf 1056831) (lf 15637881001)) (node (lf 16443220149) (lf 15101305045) (lf 113259898847256) (lf 16443220149)))) (node (node (node (lf 1335443) (lf 136902151184553) (lf 4722803383716452892704) (lf 131951865233436)) (node (lf 14161191059) (lf 11953940565911115726914) (lf 7449960495) (lf 131954281152576)) (node (lf 1261718) (lf 131405666967695) (lf 7986798647) (lf 1261718)) (node (lf 11879686285) (lf 119311441649815) (lf 3162371) (lf 11879686285))) (node (node (lf 110511187435657) (lf 138001260109979) (lf 1892455) (lf 15436374118)) (node (lf 47832447000599) (lf 127008023109831) (lf 132507192107185) (lf 14362165334)) (node (lf 811043) (lf 132505178595533) (lf 1121530463204868280) (lf 811043)) (node (lf 106114751766673) (lf 136903762043093) (lf 3178861) (lf 106114751766673))) (node (node (lf 95117487743115) (lf 12685107373) (lf 136905372803303) (lf 16107044910)) (node (lf 119309428007061) (lf 15638012041) (lf 134706483716307) (lf 15435907174)) (node (lf 56628540203047) (lf 8855378520966094717072) (lf 16443613373) (lf 56628540203047)) (node (lf 133603213598867) (lf 8265118743802991411352) (lf 123154966773776) (lf 133603213598867))) (node (node (lf 927820697673220230) (lf 1581121) (lf 4501501008774590709802) (lf 113262180548666)) (node (lf 12550627467) (lf 13758980237) (lf 136905641320629) (lf 12550627467)) (node (lf 32438747504683) (lf 16443416787) (lf 1007679) (lf 32438747504683)) (node (lf 4353710855362368126998) (lf 15101304989) (lf 126454038577176) (lf 4353710855362368126998)))) (node (node (node (lf 10134560903) (lf 1116998273120764072) (lf 15101296848) (lf 1335342)) (node (lf 12013756563) (lf 14228750536) (lf 16175194343) (lf 117661569302606)) (node (lf 18143888220177) (lf 1071971074416656582) (lf 4722911483303528562776) (lf 18143888220177)) (node (lf 15906218125) (lf 118761685926038) (lf 3350935) (lf 15906218125))) (node (node (lf 900812294652502150) (lf 1126003273486385306) (lf 4353927053985891008550) (lf 16644333688)) (node (lf 14429659287) (lf 963883583378350214) (lf 132507057660081) (lf 15033172058)) (node (lf 1859747) (lf 114912858284177) (lf 8255332411) (lf 1859747)) (node (lf 132504104607913) (lf 123709622509721) (lf 3252619) (lf 132504104607913))) (node (node (lf 112710479126669) (lf 106115557073053) (lf 136904835915945) (lf 12885426230)) (node (lf 972878684850667668) (lf 58829979623499) (lf 133605898215603) (lf 16107044970)) (node (lf 1384489) (lf 50033618214931) (lf 137455329968316) (lf 1384489)) (node (lf 7852171315) (lf 4501428942933745877066) (lf 133050571571216) (lf 7852171315))) (node (node (lf 114908697059465) (lf 4722659250934311682080) (lf 16175177933) (lf 126456320278586)) (node (lf 121506572230805) (lf 15906611405) (lf 16712114357) (lf 121506572230805)) (node (lf 58827831894059) (lf 14564368533) (lf 909407) (lf 58827831894059)) (node (lf 35737953558581) (lf 6510338139) (lf 136349643374616) (lf 35737953558581)))) (node (node (node (lf 11208351879) (lf 1531963) (lf 63229100089443) (lf 12885426211)) (node (lf 99516339626131) (lf 56630687948871) (lf 1974385) (lf 13825294414)) (node (lf 53328528777233) (lf 1071970524325265550) (lf 136905641238745) (lf 53328528777233)) (node (lf 4058562945784431853582) (lf 1777753) (lf 3350935) (lf 4058562945784431853582))) (node (node (lf 10403045515) (lf 35738222026797) (lf 1071984270166999238) (lf 548910)) (node (lf 963853893275631750) (lf 14564270279) (lf 1085498367919390896) (lf 16241279066)) (node (lf 1482915) (lf 132506252353741) (lf 2056435) (lf 1482915)) (node (lf 1080969475564863656) (lf 136904298930389) (lf 10939924496) (lf 1080969475564863656))) (node (node (lf 1171471) (lf 12684992669) (lf 136904835670185) (lf 15033172022)) (node (lf 50031738724379) (lf 113813212455051) (lf 1099011914909499570) (lf 136355548954736)) (node (lf 12416589993) (lf 133605092909203) (lf 1056891) (lf 12416589993)) (node (lf 12685090997) (lf 1810525) (lf 10200924184) (lf 12685090997))) (node (node (lf 7674638247921714299016) (lf 106115490054320) (lf 131957301805228) (lf 136351925076026)) (node (lf 990878240020267148) (lf 1695823) (lf 8121147507) (lf 990878240020267148)) (node (lf 94569476931722) (lf 9003002018649834406036) (lf 2056431) (lf 94569476931722)) (node (lf 66524816023607) (lf 6376087631) (lf 102265050841116) (lf 66524816023607))))) (node (node (node (node (lf 1335431) (lf 136902151184565) (lf 3579091739248066953248) (lf 123155772080156)) (node (lf 10134659219) (lf 614467) (lf 7584210991) (lf 12885729344)) (node (lf 10403111055) (lf 131405666967755) (lf 7986896983) (lf 10403111055)) (node (lf 12684992683) (lf 4353854987594686316566) (lf 8657969249) (lf 12684992683))) (node (node (lf 7305658333200028598407) (lf 4501284809600976371738) (lf 827491) (lf 1335386)) (node (lf 1237015) (lf 113812943986823) (lf 4722875450107657584688) (lf 123159664394326)) (node (lf 53330676293649) (lf 62127843434513) (lf 136905574121656) (lf 53330676293649)) (node (lf 62126769446959) (lf 66526963769417) (lf 3318163) (lf 62126769446959))) (node (node (lf 13624500363) (lf 12953559227) (lf 1071983720075411622) (lf 827438)) (node (lf 101715094462601) (lf 14027399305) (lf 4501537042520553046066) (lf 131956428636256)) (node (lf 1368103) (lf 132505178546321) (lf 16846266589) (lf 1368103)) (node (lf 63225878470707) (lf 136904298930329) (lf 113259361976336) (lf 63225878470707))) (node (node (lf 13892722831) (lf 4228341815) (lf 4501501009324950700106) (lf 16241279030)) (node (lf 102814874558611) (lf 14027432139) (lf 13724918087123332661300) (lf 102814874558611)) (node (lf 15637749897) (lf 1744981) (lf 1007735) (lf 15637749897)) (node (lf 16443154581) (lf 123709890928797) (lf 117657945423896) (lf 16443154581)))) (node (node (node (lf 89070240874630) (lf 136902151184537) (lf 123709890961617) (lf 133051376877596)) (node (lf 10403111059) (lf 1679561) (lf 7449927759) (lf 133053792796736)) (node (lf 1261710) (lf 113813078204559) (lf 7986667575) (lf 1261710)) (node (lf 15906250925) (lf 118211661586583) (lf 3187075) (lf 15906250925))) (node (node (lf 110512261243017) (lf 846779546229620890) (lf 4353927054535982596166) (lf 1335402)) (node (lf 10268893331) (lf 118211393151111) (lf 132507192074417) (lf 131955757547606)) (node (lf 1368227) (lf 114912858316945) (lf 2056315) (lf 1368227)) (node (lf 132504104607917) (lf 119311441764505) (lf 3244397) (lf 132504104607917))) (node (node (lf 95118293049483) (lf 12685107357) (lf 132506789404873) (lf 16241279022)) (node (lf 119309428007049) (lf 8560262142083443769480) (lf 134706483716275) (lf 131956831289446)) (node (lf 127004935774343) (lf 1728595) (lf 16443482301) (lf 127004935774343)) (node (lf 837768498751226002) (lf 9150562459341049888920) (lf 126453501706256) (lf 837768498751226002))) (node (node (lf 1187857) (lf 2398355985748246003744) (lf 1941613) (lf 117660227125306)) (node (lf 837755303000948874) (lf 14832771277) (lf 16443662549) (lf 837755303000948874)) (node (lf 58827026571307) (lf 14295916693) (lf 974959) (lf 58827026571307)) (node (lf 4353710855362368028694) (lf 14832803997) (lf 10201415704) (lf 4353710855362368028694)))) (node (node (node (lf 11208302727) (lf 1116998273120764056) (lf 15101264080) (lf 442403)) (node (lf 14161240211) (lf 1630279) (lf 16175194319) (lf 13825163342)) (node (lf 35736342732825) (lf 936862535504150670) (lf 4722911483303528562744) (lf 35736342732825)) (node (lf 8707709976289488486540) (lf 972895731106496662) (lf 3178789) (lf 8707709976289488486540))) (node (node (lf 9597722763) (lf 1126002723126591642) (lf 131407277777123) (lf 442414)) (node (lf 118207768879239) (lf 1035941177416278150) (lf 132506789224625) (lf 15435874394)) (node (lf 10773348927599370633250) (lf 132506252353743) (lf 8255266907) (lf 10773348927599370633250)) (node (lf 132503030800529) (lf 136903762043081) (lf 3187075) (lf 132503030800529))) (node (node (lf 112711552966797) (lf 12953559213) (lf 136905372803273) (lf 13825065014)) (node (lf 972878684850667656) (lf 58829979639883) (lf 1126034063570518226) (lf 16241279082)) (node (lf 11879653543) (lf 63228026183699) (lf 137455329837244) (lf 11879653543)) (node (lf 12416622771) (lf 4501428942933745877018) (lf 136349106503696) (lf 12416622771))) (node (node (lf 114910844559501) (lf 4722659250934043246624) (lf 16175177901) (lf 12483117114)) (node (lf 103914386186381) (lf 14832738445) (lf 136905641074869) (lf 103914386186381)) (node (lf 58827026554891) (lf 16443482325) (lf 909375) (lf 58827026554891)) (node (lf 31339772813337) (lf 6510338135) (lf 10940022812) (lf 31339772813337)))) (node (node (node (lf 13355835527) (lf 33539064487979) (lf 106993846205060452603936802) (lf 12886237248)) (node (lf 99516339658901) (lf 47834057990151) (lf 62129856716849) (lf 131955220676686)) (node (lf 53330676293661) (lf 1712209) (lf 136905641238713) (lf 53330676293661)) (node (lf 4058562945784431820814) (lf 53332287348809) (lf 3178821) (lf 4058562945784431820814))) (node (node (lf 11476787339) (lf 35738222026781) (lf 1071984270166999206) (lf 13825065006)) (node (lf 1253401) (lf 15638012103) (lf 1085498367650955440) (lf 16643981402)) (node (lf 1417385) (lf 123709085556881) (lf 2056379) (lf 1417385)) (node (lf 1080961228892078224) (lf 123709622493337) (lf 9664053264) (lf 1080961228892078224))) (node (node (lf 43433863553039) (lf 7084401006900703232156) (lf 1117024664621465768) (lf 827446)) (node (lf 50031738707987) (lf 13691871370) (lf 9224471048769685307570) (lf 136355683172466)) (node (lf 11879653513) (lf 133055269994707) (lf 1056887) (lf 11879653513)) (node (lf 12416622741) (lf 53332555817045) (lf 10200989720) (lf 12416622741))) (node (node (lf 936845489248256140) (lf 12953551032) (lf 1957999) (lf 113262583201856)) (node (lf 990895282651873428) (lf 4058707078566841499718) (lf 8121147495) (lf 990895282651873428)) (node (lf 102266058326154) (lf 1761367) (lf 2048238) (lf 102266058326154)) (node (lf 31339772715033) (lf 6376054863) (lf 105563585773596) (lf 31339772715033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b862e681a90c89 0x1b8e0d481ab0c75 0x1b8c2df81a70b89 0x4a409684308dc7) (w 0x1b9616182948253 0x129a373c4ff085d 0x121c32446e98dc6 0x124432646eb8d9e)) (q (w 0x9da375c6eb0906 0x53421a46ed834a 0x1b0c1d485ec886b 0x6ac13b46ef8da6) (w 0x1bce1dc82948de3 0x145622584ff0a29 0x1bd613282630c6d 0x15ea37bc53b0af5))) (q (q (w 0x7f40f546f98906 0x56c23246fb84c6 0x1bfe00d831a8dfb 0xc6c380c2e70dc9) (w 0xcbc19a82948e07 0x1c1614b8380866b 0x11c42d085b50b5d 0x5340cd4471851a)) (q (w 0x16be18f840c8b43 0x18322dac1a704ed 0x442383c6bb07c6 0x48c20647098166) (w 0x2dc1cc470b8652 0x14dc29c86708e1b 0x98413186528e1f 0xfd41fb86a48e23)))) (q (q (q (w 0x1a9c1fd86b48e27 0x140432047138e26 0x143c33447158ca2 0x140c32c47178a02) (w 0xc7238cc7170d66 0x140c33047038e06 0x1434369471b89fe 0x1ba238dc71b0cd2)) (q (w 0x5d40ce46e98896 0x172415685ce8e3b 0x4cc0e6800e8e3f 0xaec16183988e43) (w 0x1c9622584328e47 0x73a393c44b0a35 0x6242aa472983ae 0xda4380472b830e))) (q (q (w 0x1cbe27484da8e5b 0x105a398c2050289 0xcdc20b4733878a 0x1cde22b85248e6b) (w 0x43239cc0b50221 0x1cf6320873b816a 0x1cfe08680b50cb1 0x34a3a0c625001d)) (q (w 0x9d23a1c0b50772 0x6d4141426184c2 0x1d1e1a184168e8b 0x19ca3a4c2590209) (w 0x1a0a3a5c66b0b16 0x3a3a6c6b50b16 0x1cec38946278c4e 0x1d4630f800e8e9f))))) (q (q (q (q (w 0x3a315c62b001d 0x384071861b8c36 0xf9419882948ea7 0x104c20b875587d2) (w 0x1d6615683148eaf 0xfa43adc32b0829 0xf141df875d852a 0xf9414a475f8eae)) (q (w 0xa023b1c3e90ec3 0x1d9612b8559031e 0x1bca398c20b0e61 0xffc35246f3875e) (w 0x1a434b476787fa 0x1a434c47698c4e 0x7cc0f7476b8c56 0x1dbe19582948edb))) (q (q (w 0xfec32d47718cfe 0x140c32b47738cb2 0x186400747758d46 0x19640fe86b28eef) (w 0x58429347798d02 0x1a140fe86ca8ef7 0x1a4087477d8cba 0x195a3c0c0ed0eff)) (q (w 0x9ac31c47838ebe 0x1e0400747858ca6 0x51230cc6190cae 0x4cc11847878c4a) (w 0x1cc629f87310262 0x1c623c4c2570501 0x166a3c5c3b5078e 0x4322cac1370b2a)))) (q (q (q (w 0x1e36075859b815e 0xf1c3c7c4e90a51 0x1e4e29f857e8f23 0x90c13e81850461) (w 0x1e5e03487508f2b 0x189a3ccc0690c7d 0x19fa3cdc0ed01d6 0x9ac31d47978f2e)) (q (w 0x3b4075800e8f3b 0x195428186908f3f 0x197428186ca8f43 0x1e9623f857e8f47) (w 0x10423d3c4e909b1 0x115c3b18295067a 0x1ea6294852b09e6 0x1d8a3d5c5850d65))) (q (q (w 0x13a429247ad8686 0x16042c486908f5f 0x1d8c19e84148f63 0x1aaa3d9c68d052a) (w 0x1b2a3dac6af089a 0x1a423dbc5810b0e 0x1b2a3dcc6850b06 0x1ee63dc858b0b0a)) (q (w 0x1eee32e85830cd1 0xa023dec2e90829 0x1f0612b87bf835e 0x78c1bc80f90149) (w 0x19dc29d86b881f3 0x21c07c47c38e1e 0x1f16249867e81f3 0x185400747c78c76)))))) (q (q (q (q (q (w 0x1a041fd86828f93 0xde407a80a48f97 0x188400747cd8112 0x1b0c2c186d28c43) (w 0xfc412e81028f9f 0x12ec16284628fa3 0x160c36e47d3897a 0x12fa3dbc7b70d8e)) (q (w 0x19323eac2c30592 0x192a3ebc6d5091a 0x1f5e3eb84870902 0x1f6632083a10ca1) (w 0x19143edc48d0d89 0x1f7e158831a8fbb 0x85a3f0c1750449 0x86210bc21b0282))) (q (q (w 0x1bb210dc13f0286 0x88a3f1c5790ac6 0x50c10a47e5838e 0x1407747e7827e) (w 0x1fae0ae81ba8fd3 0x190c03387e30b95 0xfe41fa86970d06 0x196c0a686b68fc7)) (q (w 0x1fbe0e384c68fdb 0x3a3f8c3f50ed1 0x8ca3f9c0bb0172 0x6823fac1d703ba) (w 0x15e42ba87f782ea 0x1a641fe86b48ff3 0x1ff62db858c8ff7 0x5dc09b80010b2e)))) (q (q (q (w 0x1942e5417782de 0x15ac26347ff8f36 0xa0c0d1819e9003 0xdd40524803829a) (w 0x1b640fe868a900b 0x163c2c68000900f 0x163e15d82b88b1b 0x1f862bc856b0fc1)) (q (w 0x7ba404c20103dd 0x163c18c480b83f6 0x70c0f6458f863a 0x203e11c8272901b) (w 0x17d2408c1a304ed 0x1942409c1fb03fa 0x1a5a40ac67d02ea 0x1fee3fd83f507f2))) (q (q (w 0x146240bc14d03dd 0xccc14a48198402 0x15ac0e382269037 0x5340d0481d8af2) (w 0x20860358110903f 0x7aa411c1fd04ed 0x8fc1394825829a 0x20a62bc8563104f)) (q (w 0x207a415c1c703d5 0x13ea40fc5790aea 0x5340cf482d86e6 0x20c60e381ec905f) (w 0x2072419c14d0ff1 0x7942a9483582ea 0x79427d48378ab2 0x10d241cc5590aa6))))) (q (q (q (q (w 0xccc18d4435883a 0x20f625a847c9077 0x7aa41fc44f0971 0x8e413a48418386) (w 0x1b0c1fa86b69087 0x1ac3f8876a908b 0x19ca3f8c7fb05fa 0x211e075867107ea)) (q (w 0x1042424c3770ab1 0x1ac3e4484b866e 0x213e4078232909b 0x21462bc85630de1) (w 0x1292429c2470aad 0x6942e948558346 0x21660d388578c9a 0x1c9a42bc6e310ad))) (q (q (w 0x1492393c5710ac6 0x1ba425386910892 0x216e0ba819a8dd3 0x1a4242ec4b90d19) (w 0x12640a9485f8402 0xa8c1d5829490c3 0x1a0a431c39b072a 0x219e33f886587fa)) (q (w 0xe62434c3f50d05 0x1a12435c3b10546 0xab418e486d90d2 0x12643ac486f8932) (w 0x19fc19887708eb3 0x21c622585168ee3 0x43a439c3ab0825 0xab40a948758086)))) (q (q (q (w 0xeac30f839110ef 0x21e63e582fd0ee2 0x21e401080250725 0xbf43e587710756) (w 0x84012839a90f3 0x21f61b8829490f7 0x21fe1778723072a 0x54a43cc87910d9)) (q (w 0x1f2c43c87590c3e 0x7401283169103 0x219c43c88811107 0x2206151831490f3) (w 0xc643ac806b02a5 0x1a0c1fe867f0ee2 0x22162be87cb0c3e 0x1e5e33f806b0f2d))) (q (q (w 0x1e5c18e802510ed 0xd6c34183fd0cfe 0x1f2c30f857d110a 0x21842bf487990f2) (w 0x840128398910b 0x1a0c1fe867f110a 0x21e43e5861f0756 0x1d64441815290f3)) (q (w 0x1f2c30f867f0ee2 0x21e6436886510f2 0x943e5861f10ed 0x109421e487790ce) (w 0xe6c0ad835d10c2 0xff433f87f302a2 0x10400788770d06 0x54c3e5861f10f2))))))) (q (q (q (q (q (q (w 0x56c0a848838c3e 0xe441ac8425087a 0xc6c3b883ab02a6 0x21dc3e5861f05fa) (w 0x218443486851106 0x54e30f88650cfe 0x21ec396c72d0731 0x8443b88790f96)) (q (w 0x804393486182a6 0xecc43cc5e30d22 0xe744348685076a 0x125c1cc86890d1a) (w 0x1f2c430831b0932 0x8400e88770caa 0x112442e415382a6 0x219a42ec51b0e4e))) (q (q (w 0x584231415382a6 0xa52430c4b9097a 0xdcc209487786e6 0xeac1d8829490f7) (w 0x221610086549107 0x1a12443c2af0735 0xfd417482e7082a 0x2226022868305be)) (q (w 0x222e2bc85711011 0x44a446c3c30529 0x14fc33548899112 0x195422386891066) (w 0x15fc1cd835d084a 0x1740a9861f0d16 0xfec3408311061e 0x222431d82fd0f2e)))) (q (q (q (w 0xe62187c8670d06 0xc4618b832b1106 0xed41d988790ca9 0x125c208868d073a) (w 0x1dc43ac83150d12 0x1a14188879706b6 0xc3c1fd868107ea 0xe6c34183fd0cfe)) (q (w 0xc4634183fb0d02 0x220a419c36b0529 0x21a4342886787d2 0xc463e583110732) (w 0x22142b8856310b9 0xecc17a85e30d22 0x105c1ce8883076a 0xc4c18787590d12))) (q (q (w 0x10541fe83110cfe 0xc3e34183fb0d02 0x44242ec0950219 0x158c374430f861e) (w 0x1a3418f86e30aea 0xc3c19b83390d12 0xab41d5886306da 0x19fc19583110ee2)) (q (w 0x21b443287cb061e 0xc460a68430861f 0x84a218c1c70991 0x112429544c982ba) (w 0x15c40f7843303e6 0x222a219c5790aea 0x75c10946e9829a 0xfd420b868490cb))))) (q (q (q (q (w 0xb7418b48698d06 0x19fc434838d1106 0x187c3f983f50d0a 0x1a0c05c83fd0f2e) (w 0x5942304869861e 0x1a44436c5250a52 0x111c43cc6890dd2 0x187c18384250c76)) (q (w 0xcc418780a702a6 0x126443c4153866e 0xdb40a9831d0c76 0x1e5c053839106b2) (w 0x2d42f186550172 0x1dc41d58331061e 0xff433f8869066e 0x54e34183f50d0a))) (q (q (w 0x10ce18780a70865 0x10ca30fc1610a55 0x18ea219c63b029a 0x29c21986910dd2) (w 0xab434485e3061e 0x1dc41d58153052e 0x1a1405a865510d2 0x1a0c1fe83f50cfe)) (q (w 0x106c2334153861e 0x54e0a987ca861f 0x1c72219c3310edd 0xc523b8c5790aea) (w 0x1d023e5c497066e 0x3a434c62707f6 0x1ba431645db8bb6 0x22161b5839090f3)))) (q (q (q (w 0x105c20983090866 0x3c43c86350766 0x12643e485db0eee 0x29c31383fd0c42) (w 0x20ca43cc0b9016a 0x104c444c3310656 0x222e1c7838b062e 0xc2620b83090721)) (q (w 0xe341d58433062d 0x43c022888b0612 0x1c7435c488b80d2 0x15e42ba805f0352) (w 0x19c42e5864307fa 0x1462447c3fd0d76 0x73c448c4db09c6 0x224e2be85710ac6))) (q (q (w 0x225614181dd0501 0x225e0a08143037e 0x1a82449c8930d45 0x80444b88931062) (w 0x19b432b85e50d46 0x15e42b8879f111e 0x207435048998016 0x19b406e81751126)) (q (w 0x203411b481d8cae 0x80434e881d101b 0x195c2f286a30c02 0x15e42b886970f32) (w 0x1e6601f800b0afa 0x15f42bc85711019 0x17a435f8201111e 0x3f43cc83fd0cb6)))))) (q (q (q (q (q (w 0x43c01f88970146 0xcfc19e889905e6 0x2e405a80a7081e 0x222c14a83b3073a) (w 0x1e661d888790756 0x1fc0d9803500f5 0x1ff42cf480d80c6 0x10522cfc28d0002)) (q (w 0xec43cc87fd8ec6 0x1a8441a866c8f33 0x207632b869d0c7e 0x190c35e88350ce1) (w 0x20741fe865b0d72 0x18c08780db0f3e 0x10ec1bb834d09ae 0xbbc15b8295092a))) (q (q (w 0x105c20983910576 0x222c005857d0f32 0x76413f479990f2 0x1afa3cfc729039e) (w 0x6fa40ec6a307fa 0xa0413f815d0436 0x43c06d8224906b 0x1a740ba877100ba)) (q (w 0x1a7c31f81a90cda 0x223c2bc856b0b8e 0x1ebc41a8239048e 0xa541a282c50686) (w 0x104c1b582ef06c6 0x222c3cc838b082e 0x1dc605a80b910f2 0x1e661ca836b0825)))) (q (q (q (w 0x3a43cc883052a 0xcfc03641398272 0xf4186872310f2 0x105c1d887fc861b) (w 0x444086830d10f3 0x57410c430d8ee2 0xa523b8c28104fe 0x18c087488b8686)) (q (w 0x224e12a8104911f 0x226632d83fd0cad 0x190c33887e10d71 0x19b43f0869c9137) (w 0x1f8644d83fd0c7e 0x226e2f283fd0bd1 0x8e406d80e50fc1 0x227612380ee8fc3))) (q (q (w 0xcf444b87710fc2 0xecc0868003082a 0xed400280651106 0x444035801f0732) (w 0xec43b1830d0176 0x2ec088801f0732 0xbbc209430d861a 0xa4c1e787e1882e)) (q (w 0xfec34a4897851e 0x21a244fc7670d2e 0x228644f806900d6 0xcc420b82bd062d) (w 0xdcc23e85529147 0xcac452c57d052a 0xc5c3b187570eca 0x3c02288a30572))))) (q (q (q (q (w 0x1894450810f0afa 0xc3444f84970932 0x1ba41de86b28c4b 0x229e44f83170866) (w 0xc1e16f83070f79 0x14a40b288a308c1 0x1ba41bb86b30a4a 0xc5c45384330826)) (q (w 0x2cc3b985e7060e 0x1aac31280030046 0x227c24b84990c82 0xc344508111014e) (w 0xc343ab889e8c4b 0x6a422584a68f7b 0xce41de85cb0d7e 0x15d42b1831f0866))) (q (q (w 0x1adc24b86bb0c86 0x227c24c862507f6 0xc5a3dec7bd061a 0x189c02288a30572) (w 0x8c18383169147 0xfec3de88a30006 0x228408781110c4a 0x1896186889f0932)) (q (w 0x444338805d0ff1 0x53435c808f01d6 0x12643b986430d6e 0x1ef6186889f0c4a) (w 0x172c3fcc1a9033d 0x1ef4087805d00ce 0x190c35d86b7029a 0x1dcc24b85790aea)))) (q (q (q (w 0x1ef6186889f0932 0x17403387f90b91 0x1abc2bc8575021e 0x1904355814d092e) (w 0x12643b987bd07f6 0x1fda3fcc30d113e 0x3ac088866f00ba 0x1aac0a687f9011e)) (q (w 0x1ef41fd86ad0c82 0x12643b985790aea 0xc36186889f0c4a 0x1896087808f0221) (w 0x1ef6141818b04fd 0x104a3fcc3270949 0x154a450c4150586 0x12ac14a88a386e6))) (q (q (w 0x19c2453c57d067a 0x180a454c66f07f6 0x1ada455c6a501ba 0x190a456c6ab07f6) (w 0x17a2457c64107f6 0x1aea458c5e707f6 0xad2459c6af07f6 0xca420648b5857a)) (q (w 0x22e60348110916f 0x982386c6f30e19 0x157413948bb847e 0x14dc32548bd8ada) (w 0x14940b28528917f 0x230e29b86ba9183 0x231617782f700f9 0x161436383b30db9)))))))) (q (q (q (q (q (q (q (w 0xcfc20a48c78b16 0x232e27e857a9193 0x233629d835307ad 0x233e16982d90b3d) (w 0x234616282bb0889 0x15ea469c58504e5 0x6d425d48d58b12 0x1214191830091af)) (q (w 0x64160803491b3 0x237622684be91b7 0x167a46fc57d1071 0xa521a8c35506a2) (w 0x22321aac3c5077e 0xcf4445459f877a 0x223616b846c9117 0x238622583a90a35))) (q (q (w 0xd2471c53d0aa5 0x2396041807f0026 0xc62473c2ad0735 0x15ea474c045007a) (w 0x19c18d48eb8926 0x23be033811091db 0xe12478c3230941 0x18c08448f3815a)) (q (w 0x46407185f891eb 0x23e61d4840891ef 0x17e247dc25904fd 0x155c47ec3e3049e) (w 0x169414648ff87ba 0x24060ca81048b4b 0x1b9a28ac5150c99 0x31c03c46e78896)))) (q (q (q (w 0x241609282729207 0x1922483c4b10a49 0xa7417f45158a2a 0x99c12386389213) (w 0x8c1ca490b8c76 0x494204490d8722 0xc6400f8314921f 0x244e18f84049223)) (q (w 0x206248ac11f0811 0x5941414819874a 0x44400980d2922f 0xadc1c849198166) (w 0x19c2df490d921a 0xc5448882b89237 0x247e19184a4923b 0x1042436c3b310d9))) (q (q (w 0x161c47849218766 0x248e14e838091e3 0x249617a82f10821 0x14aa493c3230809) (w 0x24a622a843f02b2 0xad2495c50f0c6d 0x24b621e843f004a 0x1bf621e86fd088d)) (q (w 0x238a497c44d0a49 0x18543f9493189d2 0x19143b189308c2b 0x168c14647f38b0e) (w 0x60e0c18470851b 0x1022238c1271235 0xa7421745a3873a 0x14ec06e83d89237))))) (q (q (q (q (w 0x24d613386389267 0x13bc49bc3e511c5 0x24ee1ee85529273 0x24f620a8371082d) (w 0x242e31b86f51215 0x12ea49fc16504f9 0x1d8c47149418892 0x251615683909287)) (q (w 0x4424a3c44d0971 0x19424a4c10d007a 0x7ec13b45158a2a 0x1fcc2c086509297) (w 0x108e09a84228fe7 0x10920a8c12f02a1 0x4cc0e94425826a 0x5f6098817c83a7))) (q (q (w 0x73a0e8c13303a1 0x4c40bf41cf8266 0x1ca6099872882ff 0x213242bc26d10ad) (w 0x1624463484d80d2 0x10ae21584e6918f 0x1082239c42908e5 0x4b420f4421825a)) (q (w 0x107e02b87d0825b 0x1cc2273c5870e15 0x4cc3cf470b848e 0x1e7e2c388b68e63) (w 0x5da3e8c5091001 0xa1c46741778256 0x200620788a6850f 0x1032453c58b0811)))) (q (q (q (w 0xa241a848b787f2 0x233e2c188e086a3 0x15ea470c3a311e5 0x164400048f38a1e) (w 0x62c980008b23 0x4da2c9c597026d 0x16dc2d441378b32 0x16462d385908b2f)) (q (w 0x2146c5a70519 0x4bc00740018b3a 0x4f609e800e825f 0x3a09ac135001d) (w 0x4cc00741318262 0x4ee09d800e8267 0x3a2ccc62d001d 0x18c4007459d8c66))) (q (q (w 0x16a62fb800e8b4f 0x3a2dbc635001d 0x16f400745f78c5e 0x1e0038144801f) (w 0x512005c00b0289 0xa2c210400d801a 0x4b6145812c828b 0x4b20a2c4270289)) (q (w 0xbc441e412d884e 0x108628186fa8517 0x2002213c3f911b1 0xfec46645bd8686) (w 0x18be27f88ce8c5b 0xc52318c50f11c1 0xb5c4844633852e 0xdcc1bb84128c6b)))))) (q (q (q (q (q (w 0x18d624486348df7 0x104a400c4890af5 0x23361b5883d86d2 0xc7c19b86350c7d) (w 0x23661338636919f 0x108c470c53d09ad 0x15fa37dc2950df6 0x233437d49098a7a)) (q (w 0x236431c46fb852a 0x2c0038132919b 0x253629b857a91b3 0x126a4a7c2d707a9) (w 0x15fc20a833d0656 0x1bee29e86fb07d2 0x43c086801b0179 0x254e28f827c92a3))) (q (q (w 0x5f24aac04302f9 0x61e11b8233030e 0x19324abc009012e 0x1fce178833d0fe6) (w 0x13824acc47510c1 0x25324adc4d906da 0x10dc2bf495d8916 0x257e1bf87150a4a)) (q (w 0x15fa4b0c7d70af5 0x122c2bd4963892a 0x259e02082de92cb 0x15fa4b4c31b062a) (w 0x22924b5c3910876 0x1bd431d84130eca 0x15fc24a829507ca 0x257c2bd496d8df6)))) (q (q (q (w 0x14dc245896b0c82 0x167c38a857a92bf 0x14dc245895f0756 0x122c280857a92bf) (w 0xa5c17f496b8c96 0xc7c4b586410722 0xdcc27584110ca2 0x14dc16b896d12be)) (q (w 0xf94325848b0c86 0x15fa4afc6fb052a 0x25b631f896b8932 0x135a4afc6fb12be) (w 0xa541f2895f10f6 0x155c0c9847c90f7 0x21ea49bc93712bf 0x20f614a83e5107a))) (q (q (w 0x25ac31f83fd0c85 0x8ca41ec6fb107a 0x8c088487b81ca 0x192a4b7c8b5003e) (w 0xdc07e497192ca 0xa024b9c0e3021e 0xcdc20a497584aa 0x20f629e883c92ef)) (q (w 0xd824bcc09306c1 0x78c051497b8132 0x43407e8101010e 0x25fe1f588c892fb) (w 0x12f24c0c03f02f9 0x140c2bd48119022 0x3400387c89307 0x8140d789858016))))) (q (q (q (q (w 0x261e13f82810416 0x26260e1834f09b5 0x1562187c46f061d 0xfa420a82f11216) (w 0x10524c5c83d1217 0x25824c6c93105e2 0x10543258537067a 0x262c41e83e90e2a)) (q (w 0x1c5641e83e9131a 0xcf43eb89830c6d 0x242c328864b0a6e 0x36c1ed490b907a) (w 0xfa448584149317 0xbc4490490b907a 0xfa438a890b1262 0x140c31b4715907a))) (q (q (w 0x14f438a490b92e2 0x25c612385588e2b 0x1564228818b0375 0x125423a84b9097a) (w 0x263e11c88d2931b 0xe6a38ac7150c85 0xc6c42680b906ba 0x18fc24c832b055a)) (q (w 0x1c5432188af07fa 0x24da38ac6fb107a 0x258c14a83e509de 0x1ff237dc53d0df6) (w 0x1bee38a86fb0fe6 0x1c560d182390501 0x26123f9c4970afd 0xf5a41ec207041a)))) (q (q (q (w 0x122448d484d81ba 0xc15c831a9237 0x264e16f89918082 0x14cc2bd4995923a) (w 0x266623784a0932f 0x21524cdc70b04fd 0x93c2ab485588de 0x267e242857a933b)) (q (w 0x22924d0c7610825 0x15fc2ab85530326 0x229614a83730ec2 0x26824d1c5331195) (w 0x233c32448a5914a 0x10542bf84950c96 0x3741ed48cf8c82 0x192c2fc863905ae))) (q (q (w 0x233a4d2c259048e 0x1d8414a89a10756 0xd4c49148a5914a 0x248e0328110919f) (w 0x9da4d3c41d08cd 0x14d42bd49a983e6 0x229645286429357 0x26b620983ab115d)) (q (w 0x22963b08295114a 0xbfe24582d705fd 0x2a4143898b0219 0xe0c14f8299014e) (w 0x13f430986470702 0x18fc32083530a5e 0x17741ce865106ce 0x26841d588a5077e))))))) (q (q (q (q (q (q (w 0xa1e37d864f052a 0xa0c13f818b037d 0x192414d85a48533 0xb6c16a86fd0002) (w 0xf6c14b80a90156 0x18f432383810706 0x29c08640018c26 0x1094000838301b6)) (q (w 0x194427e83670c96 0x17741ce857d0a5e 0xeac3208353077e 0x1bec32782951342) (w 0x229420a8287066e 0x232c32840018ec2 0x600086428153 0x43b089ad0529))) (q (q (w 0x6bc12182808003 0x41de89a08157 0x26a42944001852a 0xa6e4af8552850f) (w 0xef4209429f89e6 0xb6e29983d485ab 0x31608680c501f9 0x41408080890145)) (q (w 0xf6e00f839a86cf 0x229a2d2c94f0c95 0xd3c4a74613823e 0xf7447e85588ec3) (w 0x232e493864c914b 0xe5247ec2d7134d 0xfc414a495f816a 0xd3c1ea49a187de)))) (q (q (q (w 0x16562ca85b09353 0x20e42d8c3711145 0x26b612c82809147 0xe641c8809306c5) (w 0x10f24d8c2a9135f 0xaa424a89b3889e 0x36c1a783d6936b 0x26e60108150936f)) (q (w 0x9644ddc1b90501 0x18ec2df85f9137b 0x26fe09281230232 0x270610582051309) (w 0x270e15f82bb0971 0x271625e82c50975 0x12fa4e3c0b50731 0xd6426b49c98372))) (q (q (w 0x19424e5c53d09de 0x13c426c490b9216 0x273e0d98984939b 0x1d9413f828304a6) (w 0x47c08e863b0b7e 0x18ec4e085dc93a3 0x270608f811913a2 0x128425382e50305)) (q (w 0xaa41c841838896 0x1286297857e85cb 0x274622382bf087d 0x9ca4e9c3230819) (w 0x22fc32149d583e6 0xacc1cc48bf9216 0x8d40ec81d29217 0x2c43e449d7846e))))) (q (q (q (q (w 0x222c20a49d9816e 0x255e04c895693b7 0x8cc4eec18512a9 0x35c07c80d893bf) (w 0x21cc4ed40f984fe 0xa4415d89ae90e7 0x26c614889b093c3 0x35c06c80870149)) (q (w 0x279629b864293c7 0xa0a4f3c2d70601 0x2ec48549e98372 0x27b6191840a93d7) (w 0x177403181230b7d 0x43439e810f0c2a 0x940a8473d8c82 0x27be23a8552804b))) (q (q (w 0x9621f80250879 0xa524f8c4570529 0x10f24f9c3b7075a 0xaf449649f588a6) (w 0xf0414a49f7887a 0x83c14149f98792 0xdc417786e493f7 0x27f6107852a8dcb)) (q (w 0x110c010815902a1 0x27fe154852b0732 0x280627a824b0aad 0x8c411a809503a5) (w 0x265e4cb864e9407 0x2612502c15d0a55 0xa4c0004a0789ea 0x14cc4b240018522)))) (q (q (q (w 0x2596321864b0c9e 0x2594504c5090c6d 0x14fc45249658c9e 0x96c12e8984914b) (w 0x2826504864e9417 0x233a465c44d1195 0x159c1ea48cf8a0a 0x283e4948024941b)) (q (w 0x135a465c8cb0c91 0x143431b4a119352 0x2724487863a9427 0xc9432685bf092a) (w 0x1924202831f0646 0x272609288a6921f 0x190250ac1b10981 0x282c2fc492b9256))) (q (q (w 0x285e1ee83e30aae 0x232e32488cb08aa 0x15fa506c34f1419 0x24ec23a8a198936) (w 0x10b421184d7141a 0x14f432582d705fa 0x964482863a885b 0xf8c2ab85f90472)) (q (w 0x149c48781f307ba 0xeec2ee842d1196 0x22fc274839d13e6 0x155a216c9650a7a) (w 0x10b449548cb8326 0x47c31d442d8c8a 0x282c4c285f904ae 0x26642aa490583ba)))))) (q (q (q (q (q (w 0x15bc191840b120a 0x112446085290a7a 0x22fc4b284e90a4a 0x11342118a10920b) (w 0xb5c2b389050c9a 0x13a4292853d0c96 0x230450b88bf12ca 0x259421684e90a7a)) (q (w 0x10b63218645117e 0x241627681cb09b5 0x192c245842d1299 0x93c1f9442d8c86) (w 0x14f427489310aaa 0x24ae23b8554921f 0x24ee26b897b09b1 0x15ea4bdc24304f9))) (q (q (w 0x283631b89998a1a 0x115c29e82fd1431 0xf0c274852508a6 0x22fc4b2842d0df6) (w 0x18ce1688632885b 0xf5245fc067021d 0xe74319c3810c66 0x1f5c226864892cb)) (q (w 0x10f2508c64b0912 0x44250bc499055a 0x16fc47b80670c2a 0xe0230ac1230e7a) (w 0xaf448e473d86a6 0xdfc30a48f7862a 0x18fc1dd85dd0812 0x18561ce8645085a)))) (q (q (q (w 0x15ec489847f12c9 0x1854320850706a6 0x1914216863f0a66 0x1856321839d0c9e) (w 0xa5c324841d085d 0x14a24b2c3150eb2 0x1bfc1cc44f789ee 0xdb414a46ff855e)) (q (w 0x132c0ea842a9433 0x13cc14a41d5898a 0x286e02980fa8857 0x28442448a0f0c91) (w 0x265c23f864b084a 0xa5230ac6151412 0xb14292429f853e 0xca408e840a932f))) (q (q (w 0x185630a86429423 0x26ba50ec8010c95 0xc6250fc2910546 0x27642ee4a21807e) (w 0x27661ce83a90732 0xc6c511c01d02a1 0x1264156844702b6 0x18fc512c425142e)) (q (w 0x10143224a27885a 0x542513ca27063e 0x56c51389d90006 0x19141568a17088e) (w 0x126421286150ca2 0x18ca4ecc42d0c7e 0x18fc24c864b0a62 0x13f43218353085a))))) (q (q (q (q (w 0x10b44b646339226 0x193c31986409227 0x194432289d90fb2 0xd3c1cd46338c2a) (w 0x2006400864892db 0x13f432585310c66 0x185632786150ca2 0x18ce12b82531309)) (q (w 0x266a4ecc29107e5 0x18cc2ab4a27848e 0x28ae107827e9453 0x244a516c2e910f9) (w 0x6b438549138a7a 0x28be123827f0502 0x28c61ac84eb09ad 0x1852509ca130c91))) (q (q (w 0x2582489ca131226 0x244e325891313ca 0x11343ac82eb0971 0x206a4f2c32d092e) (w 0x1a418c481b865a 0x220619988809427 0xe52519c1b51309 0x2443944a3586ba)) (q (w 0x28e62d88294946f 0xc6a51dc4971211 0x259e156875912ce 0x28f614782930795) (w 0xc7451fc045021d 0x290e16483ca9483 0x73a522c2a312d1 0x114446b4a4783b2)))) (q (q (q (w 0x292e0e682369493 0x10b431f8a3b1225 0xba441946158c2a 0x17e412c89869227) (w 0x1774093811d0c76 0x114c29249bf937e 0x293e1b48362949b 0xab41cc80931289)) (q (w 0xc7c47685be94a3 0xab4326840d0f3e 0x10b431f86410932 0xdcc4a2479f8c8a) (w 0x12c414a855b06da 0x56c5058a25065a 0x1094223843d136a 0xf8c2fc83dd0f3e))) (q (q (w 0x126432286150c86 0x1904216863f055a 0x25c04788e68f3f 0x1e7c50e8648936b) (w 0x190c504864f0a66 0x100c1d381828f3f 0xe640ad89b88307 0x12641568447087a)) (q (w 0x192c2128801073a 0x18fc3208a090f3e 0x190c3278533085a 0x10f416486fc874f) (w 0x1134382843c8807 0x262c081479f8932 0x282c2ad84fb03ce 0xa4c23a82d105da))))))))) (q (q (q (q (q (q (q (q (w 0x10f44b4831508a2 0x109432786430a66 0x17e41ee87050932 0x14cc4b0879f07c6) (w 0x190c1a984250c2a 0x19141d3864f0a0e 0x20e2382c42d0c7e 0x1c123cfc29308ea)) (q (w 0x192c40086450b5e 0x193c1d385070a66 0x14cc4b045af8c86 0x1094507844d0e0b) (w 0x193c216863f0932 0x192c20e81d492c3 0xa342d989610c92 0xe741d087d9073e))) (q (q (w 0xdfc28383530b5e 0xf841ef8533074e 0x191431e86470c86 0x27d20eac64f0c2a) (w 0x542146c499054a 0x24240ea439f82ae 0x138c2748514874f 0x1bac4a6818287c3)) (q (w 0x191c31e86490c9a 0x60e30a864507be 0x96c1efc35d039d 0x155c47f84d709b2) (w 0x17e40ea853d07ba 0x108c322861507c6 0x194427f81828a2b 0x19240ea84e907c2)))) (q (q (q (w 0x24ec149847c8307 0x238c2ab851504ba 0x126424b84230306 0xf74216863f074e) (w 0xf8c2fc81d50a7a 0x60e32286150c86 0x6fa0eac3530705 0x96413f82810416)) (q (w 0x49c2ee863b0eca 0x193a1d3c5bf0246 0xf863218a090e0a 0x42a28ac6f3138d) (w 0x57c50545af81c2 0x12c080807f00f6 0x24241f045b391d2 0x156c0f381048c7b))) (q (q (w 0x6c40db8a0b130a 0xb7c23a82ed097a 0xcec03383190b66 0x190c1f185f90c7a) (w 0x10b431f861507ba 0x18f44df85bf0c8a 0x18ea2d9c6450306 0x18f608f89c10eca)) (q (w 0xa042ab81e1139d 0x191e12c876504fe 0x38c3e484710e11 0x4942ee88bf01c2) (w 0x18f42fc86470c76 0x125c31e85f9074e 0xf740c185b30afa 0x10b431f86450c2a))))) (q (q (q (q (w 0xe9e15e89688307 0x130c2838a1f0c81 0x1904283870488e3 0x14cc05481830766) (w 0x2a632786430fae 0x18fc0c180010eb9 0xa3c1d345b3885a 0x2a424b85b30c2b)) (q (w 0x18fc0c180010866 0xa9440040a9885a 0xf8424b864b12d2 0x10443b183e908e2) (w 0x10cc32785330152 0x60c216863f0002 0x2832054c9090c86 0x14dc24c864908fe))) (q (q (w 0x10b431f80a90c96 0x125c30a40a98c86 0xf86319827e8307 0x12f425c81610a46) (w 0x152441e827e885b 0x10b6216847188ee 0x162c31d85830ca2 0x14a22d9c5870c9a)) (q (w 0x16cc41e861589ea 0x12e40b081af130a 0x162c31d8471097a 0x161c32685830ca2) (w 0x116428e8a288b67 0x18cc27a85568c7b 0x12fc23b81b5130a 0x155231ec63d0972)))) (q (q (q (w 0x147414a863305ea 0x191e1b882c908b2 0x152c23b883d0a4d 0x18ec31e86470972) (w 0x19342c186510b16 0x10aa382c5b30b0e 0x18cc2ac855708ea 0x14b23aec45708b2)) (q (w 0x6d441e898509ea 0x1f6625c84bf08ee 0x12f42aa81af140d 0x20f413e48018c66) (w 0x18cc40084770966 0x1c14400c7d908b2 0x19442c5863b0b66 0x16ce2c3864d0b06))) (q (q (w 0x148c22c863304f9 0x13d42ad4705896e 0x235c0d78633130a 0x11c437287050976) (w 0x116431982808e0b 0x6bc41e48ff896e 0x1c1447f84bb0a56 0x235c31948ff88e2)) (q (w 0xdcc29349618ab2 0x11d423b8295107a 0xb0c372875d12c2 0x160c328858b0c76) (w 0x25862d985870c9a 0xbbc2aa83770529 0x12c422c875d0c66 0x13d42aa475d858a)))))) (q (q (q (q (q (w 0x235c0d78633130a 0x153413e498b8976 0x11dc41e852d1373 0x25843ae898b096a) (w 0x162c31d85b311fe 0x161c32685830ca2 0x254c2aa44b58c8a 0x116425484af0c66)) (q (w 0x13d429344a98afa 0x6bc0da883d130a 0x20f44dc85268b67 0x149247fc5b308ee) (w 0xf624a9c5530dca 0x17e431c80dd07c6 0x1b942ac8259048e 0x25862c5863b0aba))) (q (q (w 0xa541a989e10c81 0x15641ee82ef05b6 0x2584295820d0c66 0x254c27484f30c9e) (w 0x12a42d988ff0982 0x12d42be864b05ae 0x161c31d86510c9a 0x190c322858b0b06)) (q (w 0x37431644a98c7e 0x16ce1e18762896b 0x12a447fc417082a 0x254e05485810ca2) (w 0x18cc4b0c1610505 0x26e6291851d0ab6 0x24b4324c8cf0c91 0x193c320863f084a)))) (q (q (q (w 0x1bec17889b9125b 0xb0c2cf83b30dca 0x1d8c20949b9873a 0x162431d89b91383) (w 0x2a432685810ca2 0x14942a28412938f 0x15fc05485810ca2 0x254c4dc89c7058a)) (q (w 0x16042c486510c76 0x2a425486430c9a 0x12e4226864892a7 0x1bec23a86410c9e) (w 0xe741e1859f0766 0x26e62a585248c93 0x10443b184570972 0x12a431f86430c92))) (q (q (w 0x271e16487fc8c93 0xf524e7c4f10aad 0x108c26f49f58aba 0xd3c1a9864f12c6) (w 0x152c13f81d713ea 0x190420a83dd0a8e 0xb5c4418633130a 0x192c23a8477036a)) (q (w 0x18ec4e384b9097e 0x271e05486510b0a 0x105a4fac4f10aa9 0x18fc3218649138e) (w 0x19264a980a90952 0x12c42ad89170c65 0x161431d892d096e 0x167c1b983ab0ca2))))) (q (q (q (q (w 0xf9419e80a9073a 0x24b61a186fb1116 0x271e44583e50825 0x222c1f2892d0825) (w 0x12a432189530c92 0xd4c16d46498152 0x28ca4a9c2d7125b 0x13c42a584c1035e)) (q (w 0x19044a9864f1276 0xf943b183b10592 0x192c211841507ba 0x160431d864d092a) (w 0x15f447f86510b0a 0x18fc05484a90c92 0x2a425484170c86 0x15641a989a492a7))) (q (q (w 0x167c1d982f10c82 0x16042c486510c76 0x16f437d864d0c9e 0x2a42ae82c30dca) (w 0x13a44cb49a58afa 0x104a503c6fb132f 0x254c321863f134a 0x282605484a90c92)) (q (w 0x278432083530b49 0x193c50483dd0ec6 0x254c4d2855d140e 0x18fc05484a90c92) (w 0x271c32645a58c86 0x26942d286510b02 0x18fc254864912a6 0x18f2254c6430152)))) (q (q (q (w 0xbd425c442d885a 0x60c32385a5852a 0x18f624b842d06e2 0xa54174896511ed) (w 0x12e4224844d08ae 0x18f429e84710c9e 0x157c21683710c96 0x19442c5863b0ac2)) (q (w 0x161c32684970b06 0x101e1f18406885b 0x13cc2ab82590bf2 0x1c142df8295137e) (w 0xcec19683330dca 0x190c1ce842d063e 0x160c328858b0c76 0x10b62c3864d092e))) (q (q (w 0x6bc41e86151309 0x1f642388459097a 0x18cc2ad463d9002 0x18ca238c4711182) (w 0x1d742ab852d041a 0x29c0f6447188e2 0x1902323c87f0c67 0x18dc0e386470c5a)) (q (w 0x193c31c81f301ba 0xf7429e853f0a52 0x14b423b883c8c5b 0x17e4316875d1316) (w 0x13cc23883ef06d6 0x18f41968333052a 0x19443268497085a 0x162c2c185870c76))))))) (q (q (q (q (q (q (w 0x12a432180a90abe 0xbd44a388f6885b 0x167c3b1875a88e3 0x1914254862d8786) (w 0x25dc3264639885a 0x18e432884a90b02 0x1d8c21686450152 0x160432683370306)) (q (w 0x12a405486390ca2 0x12a43ab842d0c8a 0x10f2054c42d0c8a 0xcac2cf442d889a) (w 0x18e6106852a8953 0x155231ec51d0971 0x7842aa4647831e 0x192e0f285268c93))) (q (q (w 0x1946164816108c9 0x1c160108093025d 0x195a3adc5370cc5 0x1c6a3aec6630916) (w 0x1dda3ecc719055a 0x80c334480181c2 0xe641b487028407 0x200243fc887055e)) (q (w 0xfdc206480181c6 0x69c13a49538746 0xfac1f3829492cb 0x26962a089629317) (w 0x26aa309c3e30c25 0x2c3bb49ab8a0a 0xf942ac49bf801a 0x282629e8962940f)))) (q (q (q (w 0x239a1cfc01d073d 0xbac4b44a0b86ba 0x198c2468636941b 0x26fe00389be941f) (w 0x28761b9836909ad 0x198a512c36906c1 0x155a514c6650902 0x14fc2ac4a3383b2)) (q (w 0x2956072810e94a7 0x295e15e80230571 0xb7a4bcc36912f1 0xf742ab42e785ce) (w 0x3b4075877694b3 0x297619c841494b7 0x6cc52fc20b0505 0x298e102827e94c3))) (q (q (w 0x6b44ba4a6584a2 0x299e134857a92eb 0x236a534c1cd0465 0x29ae03d807f02be) (w 0x29b612a8251137d 0x29be08080890209 0x20c0b382cd11c9 0x72c27684d8859b)) (q (w 0x8c4076817c91cb 0x29ce0c584bc94e3 0xf620eac50703a9 0x82c4df4a7585ae) (w 0x5d42344a77840a 0x29ee0ed81d294f3 0x1c161c887050731 0x29f6048801b0265))))) (q (q (q (q (w 0x11b253fc14d1015 0x148c2314a8182ea 0x111422484a69507 0x15d42bc819e950b) (w 0x2a260fd8272950f 0x2a2e11f85790ac6 0x221c546ca4f0731 0x2ec3154887855e)) (q (w 0x211c0768713151f 0x2a463398111021e 0x73a549c0910265 0x2a5627084d703b6) (w 0xc6a173c2e70635 0xaf415b472d8e5a 0x2a661cd8395152f 0x252a54dc4b70a49))) (q (q (w 0x202a54ec5790ac6 0x2902405c5710af2 0x2e43134a4180d2 0x26d43f84a9f8176) (w 0x290454f8111021a 0x1c4c3fd82ad0932 0x111c0ad81509543 0xcec2e54aa3887a)) (q (w 0x2a960d381a50d76 0x42c04b80e30c4d 0x181403380b512be 0x49408f85cb0bd2) (w 0x25c3f84aa7824e 0xeec08883951553 0x17a435f80b50e9e 0x1d3e38981fb03fa)))) (q (q (q (w 0x38c3388a8b0c09 0x2d454f879b0bd2 0x9b43f18111021e 0x172c1c688ee8fc7) (w 0xabc3f18127154e 0x2aae09285e8954f 0x1f8e05d80b50fc6 0x4440868aa90735)) (q (w 0x1fec3a78aa70fc6 0x1aea3a7c6b50e26 0x59435f84bf0e4e 0x1f8e0f9820d02ba) (w 0x1aea543c1a9150d 0x5343f18a870e8a 0x15d42bc88028fc7 0x53454348038c86))) (q (q (w 0x68c54184be950f 0x200c54386bb033e 0xc4c185839d0fc6 0x25c1cd83950546) (w 0x19c54f85cb021a 0x15e402e80690fe2 0x53438987fb0aea 0x54c55088450c86)) (q (w 0x1db23f1c65b0e9e 0x190c0a685710af2 0x1ae2401c111014e 0x200c14181a310b6) (w 0x43c05d879b0ce2 0x1d3c0a987e30222 0x2a84422865b029a 0x1c4c2ba85790c86)))))) (q (q (q (q (q (w 0x68c42d86c48e9f 0x19142ba85790506 0x1db43a783f51522 0x15e405d80b90ed6) (w 0x1fec17e87130ae2 0x1d3c1fa8645029a 0x200e0ba86c48fc7 0x9fc11c885b844a)) (q (w 0x36c42381ef03e6 0x1f8c088810d0fe2 0x5342b585710af2 0x1f8e3a783f50c8a) (w 0x19142b5857910b5 0x7ac0e386c890b7 0x8e413f81f30a7a 0xe6c189857f10b6))) (q (q (w 0x1fc406d8847012e 0x1f8c0538111021a 0x1fec2b88579029a 0x1d3c1fa86450e26) (w 0x2e44da810c8fc7 0x2a0e05d811090b7 0x290442d87f10c56 0x1c4c3fd8499055a)) (q (w 0x197242dc74f07ea 0xfd442d88450fc6 0x45c54547e38e9e 0x17ac32e80e30c0e) (w 0x2a4405d80b50c56 0x1c4c3f88111021e 0x1f8c0a9874f07ea 0x69408d88ba8fe3)))) (q (q (q (w 0x211c07085cd0c0e 0x2e4088810d00ce 0x1c4c3fd85630fe2 0x54c3a783f50c8a) (w 0x48442847138fc6 0x1b1c19d85cc8e9f 0x19ca3f1c1a7034a 0x12643ef47f19006)) (q (w 0x1fee05c810c8fbf 0x176a401c2c90889 0x111a422c5e70172 0x5d42d04847855a) (w 0x216e1568aa290a3 0x155c2aa82f507e5 0x8a626c82291177 0x239a4a5c1a71295))) (q (q (w 0x1cb6156886f0e5a 0xe62543c1a30335 0x882545c2c9057e 0x7c54b4a9182ea) (w 0x111a54bc39b072a 0x2912550c01d003e 0x2f2553c28f0e46 0x1b0a554c0030012)) (q (w 0xa9c41d4aad829a 0x113421f483b892e 0x2ac60e18220955f 0x10ca54ec1211539) (w 0x189a559c41707ce 0x17a255ac0af0166 0x227c3898a9d0ebe 0x2ad40884ab787f6))))) (q (q (q (q (w 0x2b44054ab980ce 0x2adc2e58ab91162 0x236a405c3fb113e 0x12fc040831b02ce) (w 0x22cc0338ab9092e 0x6940d38aa50b96 0xfec44f880b0346 0x236e04788689017)) (q (w 0x444087831b0046 0x2a96389830d113e 0x15e4552805d033d 0x2ade14181a30aea) (w 0x22c4404c0ad1011 0x15e425483550d7e 0x1c4c19583fb0ae2 0x227c3898757113e))) (q (q (w 0x44446d810e9577 0x2ada46dc30b0562 0xfec40586831576 0x2a1446d889e9017) (w 0xc7c24c85750ac6 0xfec19c85cb0352 0x227c38983371166 0x202c0a3814d115a)) (q (w 0x15d603587de8ac7 0x158c3fec7fd0e25 0x1264152880291b7 0x534456814711b6) (w 0x158c20b889f1016 0x14fc2a945638e26 0x202e23d85589007 0x158e1fd85630cb5)))) (q (q (q (w 0x1c4c316c62d0ead 0x20a608d882891b7 0x1812542c2a50ec5 0x1e6c07088a91052) (w 0x444086806b0ed2 0x22c23b4c89f0ece 0x6943b48ab5153a 0x1dcc2b181f307f6)) (q (w 0x29ac18b476982a6 0x85c2cf82e905ee 0xce455c8417082a 0x1c4c3b485cb00ce) (w 0x85e2b183fb113e 0x8c3b4c2df0639 0x2a94047832b0c4e 0xfec44f8111021e))) (q (q (w 0x20a63898217061a 0x1bf423e89430849 0x1afc10d8727115a 0xe741df83730952) (w 0xfec219832b03e6 0x1c4c19b88b30662 0xc341858757113e 0x1d8a185c89f0e26)) (q (w 0x105c20a83e9074e 0x85c18688290616 0x85e2b1889f0e26 0x2a185c2e905bd) (w 0x2aa408844a9832e 0x227c10b8069017e 0x158e15e82b8842f 0x17a444f875f0e25)))))))) (q (q (q (q (q (q (q (w 0x43a10bc3fb042e 0x85c457472781c6 0x20a622b84b8842f 0x1e7432a48a9892e) (w 0x197237ac6f50f3b 0x161c4e948b3955a 0x29ae50e893a93a7 0x23c254ec0e50219)) (q (w 0x57429348f1890a 0x196c28786a4954b 0x2ad605a8212955b 0x16724b8c53f12e1) (w 0x186a55bc00b000e 0x1c2c55cc00b000e 0x82c4df8267001a 0x1c3134abb840a))) (q (q (w 0x9ac49a4abd8016 0x15e42b683d8926b 0x2b0616b8662957f 0x1e2455d4ac3957e) (w 0x2aee1f1865a8f13 0x18da55cc00d1571 0x74a562c26704d2 0x2b1e11a822f0a82)) (q (w 0x29400983c501a5 0x2cc00081110df6 0x19144528a108003 0x14fc11881d30002) (w 0x39432187c90bf2 0x15e42b28ac701da 0x16fc3c689870c9a 0x26140c2818f035a)))) (q (q (q (w 0x16fe1ee85588003 0x208432b826b1585 0x196c059853f0b7e 0x1e3456380db14b6) (w 0x9ac53b8185031e 0x9e456287850002 0x610582050f12 0x1d422dfc36b06c5)) (q (w 0x1936003800b001a 0x1a0a000c0010de9 0x107444646fb85ae 0x3ac07687508f0b) (w 0x1a0c1a986808f13 0x261e4e882b4914b 0x1a02133c2670ca9 0x8c2508c689053a))) (q (q (w 0x15dc1824ac383ba 0x74c1184ac98af2 0x2b361268a029597 0x13ea567c36b06c1) (w 0x1cac0be48499092 0x99c335472b8afa 0x2b0e0eb8ac284cf 0x2b4619283290d3d)) (q (w 0x19cc07680eb0c55 0x17e408c85dc95a7 0x15e42b683d695ab 0x18441d485d895af) (w 0x1afc1d485e895b3 0x2b7644584be95b7 0x99a56fc3270605 0xf8c2fe42678e22))))) (q (q (q (q (w 0x9a432947118ce6 0x1fea134c935119a 0xbcc0824ae181c2 0x3ea571c3eb082a) (w 0xd7454c4ae581c2 0x1fee07587fa95cf 0x2ba6103820d000d 0x20f2575c2470501)) (q (w 0x83410389bf04d6 0x2bbe0e9823295db 0x8c426a84430935 0x148c1b185410afe) (w 0x7c1cd839906d2 0x2ec4108111073e 0x9ac3e44af18ff6 0x2b1c0768af114b6))) (q (q (w 0x2ac3fd8281030a 0x9a45768243040e 0x1fd45774aed8dea 0x190c135865a95df) (w 0x1f2413587768c87 0x1914135865c8f93 0x29a62a08a6895e3 0x6fc0f084ad0aa9)) (q (w 0x444032821b0432 0x2bce0ae853f0176 0x3b4087803f0469 0x1f24579857e95eb) (w 0x91c29f828115ea 0x1fec57686f50002 0x6140be47c984d2 0x2bce24a842295db)))) (q (q (q (w 0x8ba57bc1d7045d 0x9ac3204af982fa 0x2aa40be4afb8cb2 0x2b5e1a98ad695fb) (w 0x2bf457fc53f0461 0x1f24000814303ae 0x43c53e822e95fb 0x43c53e82329603)) (q (w 0x2c0e274864694fb 0xa040ae8219130a 0x2612582c6f50002 0x8c4140815d030a) (w 0x29f40478b0503a6 0x1f2455486f50a7e 0x1552583c00115fa 0x17c1814b0989d2))) (q (q (w 0x8b458481d29617 0x63c5808aff011e 0x57410c89bf030a 0x2bf4583826b0502) (w 0x1f240008aa90dea 0x8bc0488ac6845b 0x6bc56f866495fb 0xc0a56fc5790aee)) (q (w 0xc862bc85770642 0xb6416983510701 0x29641d28321157e 0x1c57481e10cd2) (w 0x15e42b9829d15be 0x197c30b80010bbe 0x86a008c15d0022 0x44b181bf1606)))))) (q (q (q (q (q (w 0x61456542d382ba 0xf5a16ccae9040e 0xb6410c81e114b2 0x1984169866706a6) (w 0x1bd42bc856d0022 0x36c00087c915f6 0x57432d8a5b01d6 0xa7456440118b82)) (q (w 0x198c22382d70cc2 0x442be8541084a 0x7400f80650cae 0xa04088882100ba) (w 0x1f2457d86f5045a 0x1bd4123865b14b6 0x434123822c8023 0x4637a80110433))) (q (q (w 0x2c140a1817d1585 0x9ac37a80ed048e 0x2b5c327422d8022 0x36c3e48afb045a) (w 0x14fc008864304d6 0x20f40f0882c85a7 0x1d942ab8413045a 0xf8c578853f048e)) (q (w 0x190c2fc82d307ba 0x4413586f501ca 0x4410c86f48023 0x86657a8a7c8023) (w 0x1bd413f82470de9 0x17c2e040118022 0x35c40280d0845b 0x9fa169c0b30056)))) (q (q (q (w 0xbd423e42d98482 0xd462ab85550643 0x57c06843d783c2 0x190e123827e8c2f) (w 0x3ec07f82f700b1 0x201610682828cbf 0x29a42a0809709b5 0xc861908556907b)) (q (w 0x90429f83d704fd 0xcfc1a2829487af 0xbbc3b183f294b3 0x129a534c3771342) (w 0xa4c1a544a7890e 0x29f601680d28697 0x20fa55fc24704f9 0x29a42ac483f892a))) (q (q (w 0x125425d4a698aaa 0xff44d14ac9889a 0x213629d884c9597 0x12f4260849508c5) (w 0x13d4125855495af 0x25543fa4adf8a7e 0x100438989c892ab 0x2c06445841095e3)) (q (w 0x149a418c0ad1061 0x8342934b0383ba 0x13d4581855a960b 0x2c1e1a382949607) (w 0xada586c505085d 0xade1b189af000a 0x1192587c25b0aad 0x125c25f4b118592))))) (q (q (q (q (w 0xae417489689627 0x156a58ac57d123a 0x1e9a58bc9a104ba 0xb1423247a78a7a) (w 0x2c6e16b86ac9633 0x2c761d083a50bd5 0x2c742fa83a30d95 0x1a9c1d485e6963b)) (q (w 0xa44149834c963f 0x2c7458f86b29643 0x2c7e1f1884c963b 0x2c8e1c882bf1219) (w 0x1d1a592c2c70065 0x17da593c28f06aa 0x81c574800b001a 0x14f45844b29841a))) (q (q (w 0x196413186809613 0x11c651684709657 0x2cb60da81af137d 0x2cbe33283230cad) (w 0x129a598c03b00b5 0x26fa599c65d0b0e 0x10ca59ac1ad0366 0x105a59bc4150756)) (q (w 0x29640df4b399106 0x12342bd4b3b9116 0x2cfe246871c967b 0x2d0611f811f04e9) (w 0x2d0e05780b30eed 0xa2a10bc37f042d 0xc34389428b831e 0x25e61c58978861b)))) (q (q (q (w 0x28022dfc0970b7d 0x12544a34a018a7e 0x292624a8a48928f 0x2362525c5411495) (w 0x150447248d9801a 0x22a619988a891cb 0x248a0eac3fb03a9 0x12644234b458166)) (q (w 0x18d61fe8634908f 0x233a4f0c2c313c1 0xedc4d848cf87fa 0x1cf6283873c968f) (w 0x27b20c1c2c30305 0x14e453c49ed8b0e 0x18c61fb863094f3 0x216a4a5c2631295))) (q (q (w 0x50c1eb485b8932 0x2066287881887af 0x2032169c14105a5 0x161c4cf480d8006) (w 0x2d26132819c933f 0x10321c0c3ff0701 0x14f449b4b4b8b06 0x2d3613285b4926f)) (q (w 0x2042533c53b14cd 0x14fc11448118b0a 0x2d3e1fa84088453 0x1cf2440c4971101) (w 0xfe44f6473d87f6 0x20f60e6883c93db 0x259a53cc48d14f1 0xfd430949678932))))))) (q (q (q (q (q (q (w 0x274e1fc89d28c27 0x252a396c4990e59 0x14169494b8b12 0x2d46245888c85a7) (w 0x25721fcc3f9133d 0xfec496495d87fa 0x24b62c48b4c87f7 0xfdc14e83251615)) (q (w 0x267e0f0827c87ef 0xb7a4bdc21b12f5 0x6c1ed4b0b808a 0x1b9e24186e687b7) (w 0x197a5a6c25304fd 0x24128809d01c2 0x1926324827e813b 0x197e103864b04fd))) (q (q (w 0x44c3f4c0030fd1 0x2d56168846696a7 0xe025abc2c9082d 0x25c2704b59853a) (w 0x2d7608c85fe96b7 0x274621f89d108c9 0x2d7e447803900f5 0x20ea5b0c44d0a4d)) (q (w 0x108c49d483b80d6 0x1734193869896c7 0x2c00685b696cb 0x261c2234b67800e) (w 0x273629e89cc930f 0x16a5b4c36d0729 0x23c57c4b6b85f2 0x11dc2ac4af98012)))) (q (q (q (w 0x11dc424892a96db 0x2dc61f5888296df 0x1c005800d0269 0x2dd6006812e96e7) (w 0x102a5bbc41d0995 0x14fc2aa4b79823e 0x21f2424c84916f7 0x2df61ca839b057a)) (q (w 0x2dea234c41d08d1 0x3e2190c53f0642 0x2dfe141841302be 0x2dca216c57d0859) (w 0x2c162938b05040e 0x2e0629f824b0465 0x2e0e56280110bc1 0x105a5c2c2130a51))) (q (q (w 0x2ec4224b878766 0x342ed484586fe 0x136a5c4c0070016 0x17da5c5c54112ae) (w 0x2e36006800b000e 0x2e3e00680070261 0x3400580070c41 0x1a6c0a686569723)) (q (w 0x2e5656282249727 0x123420e850d0621 0x124424686cc8623 0x233646680a8972f) (w 0x29e25cccac5167d 0x2a445c64b9b883a 0x71c29a8ac5130a 0x2adc1238ab90472))))) (q (q (q (q (w 0x345b988d90f4e 0x26fc13f825304ae 0x2e7613f825304ae 0x11aa5cfc4e90a4d) (w 0x2e8629c8175091a 0x17f433984070ce1 0xb5c35a44078e26 0x14e41124ba38d32)) (q (w 0x2b141358652844b 0x1f9629a87e4974b 0x2e745d3c1b51009 0x2ea63b18418973b) (w 0x2bfa5d5c4950049 0x5344154aff848e 0x2ae45d6c26b0a1a 0x16643d38ab715fe))) (q (q (w 0x26fc0f981330262 0x2e74103820d16e6 0x2ec61238b7a975f 0x8341038007175d) (w 0x81c106800b173a 0x834103800d173a 0x11345d54baf973a 0x8345b98baf1767)) (q (w 0x81c4c28b9d040e 0x2e763e08b9d041a 0x19da5d7c05f0d41 0x1b425dac5350a62) (w 0x14240f64bb78a1a 0x5d43314bb9838e 0x160c4d14bbb8ca6 0x167431586270b6e)))) (q (q (q (w 0x1c389848d158a 0x2e3455c800b001a 0x7844168413130a 0x235c25d855b035e) (w 0x14f429f857d173a 0x2ef62c1857a930b 0x2eac3348bad0da5 0x7cc21286df0cfa)) (q (w 0x23e62c188f8977f 0x2f0638986730bc2 0x1b0c37787cf0811 0x23e42f946ef8e26) (w 0x17ba5e1c7130d92 0x2f0c5cd86c511f2 0x1bbe3898bc10dde 0x2adc47ccb9b0b31))) (q (q (w 0x340038b8d1572 0x2eac37782050016 0x1c4c4668bbf084a 0x18ac1f186268ddf) (w 0x2e6c3044bc18b52 0x1c441f1860f0c16 0x19c45cd86b69787 0x1b0a5e2c6b90d7a)) (q (w 0x2f0c36286c91736 0x10945d58bc50e22 0x18aa388c713119a 0x2f0e005800d000e) (w 0x181c08a85eb040a 0x4740074bc58b9a 0x340038bc78b52 0x4642dc4bc98016)))))) (q (q (q (q (q (w 0x2e6c2fe4bcb823a 0x2f2c307860b0c12 0x2f145e482051756 0x233421287110dde) (w 0xe402c46ef8e26 0x23e202cc10501fe 0x2ae455b812f087e 0x2c0068007171a)) (q (w 0x2334377805903be 0x6e414584150e26 0x166237842502ba 0x195a377cac51055) (w 0xa02388c66313ce 0x261423b847500b2 0x14f429f857d173a 0x20ae2a484ba80b3))) (q (q (w 0x3a47cc57d04f2 0x1c2cc49858016 0x2efa4f3c00b001a 0x23345d28b97177a) (w 0x2efe38d84010e26 0x19cc36288510d85 0x21465cb8ba50cba 0x945df87ad0c8a)) (q (w 0x235c25d84b90346 0x2e7447c80590a8e 0x109429f857d0a5e 0x20ac13e40598a7a) (w 0x2ada415c0590afa 0x2c07748f9801a 0x67402e8625021e 0x9641298ab902ea)))) (q (q (q (w 0x6bc1f08b9704fe 0x16441581a3036a 0x2d345c64ab78a7e 0x2eac1f08ba5156e) (w 0x16429e84250a7e 0x16641581af036a 0x10043368325080d 0xf862fe85c3023a)) (q (w 0x2732203cac50445 0x5745e1482b8396 0x2ade0a68808939b 0x18e25a6c01b0219) (w 0x13d43dc463988aa 0x10c61a98430977f 0x2f16284850f0d61 0x1d616380750065))) (q (q (w 0x12a601f80370951 0x1b8e42c86e30d19 0x2cfc331814d0d99 0x123434e4859833e) (w 0x5740de4b3f8926 0x16242c286dc837b 0x8241088b90979b 0x2f46186857e979f)) (q (w 0xc0a5e9c1ad0501 0xc6a181c29d091e 0x1ac1538317060e 0x14ec1ec43078866) (w 0x43c071874097ab 0x86610c810c97af 0x14cc3524bd981ca 0x2f7607288be97b7))))) (q (q (q (q (w 0x166a073c0e70e81 0x38c4474bdf81c2 0x2f8e1228bd897c3 0x15ea5f2cac504e5) (w 0xce420b4be7958a 0x104c1f38a5897d3 0x25fc1aa8beb882e 0x2fbe16b846697db)) (q (w 0x2fc6270895b06c1 0x101a5f9c0af0b5d 0xcac1aa4bf59156 0x73c048885c97ef) (w 0x14ec3524bf983b2 0x1bde56286f697f7 0x2b725a0c58b1681 0x1e443bc4bfd88ae))) (q (q (w 0xb544ed479183e6 0x1f9656287e497ff 0x104c20a83bf14b1 0x14d40e38bf49803) (w 0x14f427485569807 0x26ae24489aa980b 0x301e3b183c30e8d 0x9fa604c1f304fd)) (q (w 0xa2c2ad4c0b83c2 0x12142524c0d882a 0x303e103827e894b 0x251a608c2570f0d) (w 0x7a41104c13863e 0x123435641e98336 0x26665628998982b 0xa520f4cac503d1)))) (q (q (q (w 0x305e25e87d505ea 0xbdc166c2cd0981 0x10542cf83c705ea 0x1abc2e48349082e) (w 0x30660d181a7034a 0x1ac260dcac503d5 0x2b141104c1d8dde 0x15ea60fc1c70443)) (q (w 0x30542bd4c21978a 0x1904612cac51847 0x30a60ba86ac984f 0x1db259ecac51679) (w 0x68c0888283014e 0x2b140d0819b00ba 0xfac2cf476d82ea 0x1a92615c415082e))) (q (q (w 0x4b43e840df81be 0x5cc06f85910b56 0x71c31186930442 0x14342c58be6825b) (w 0x1a9c3898bfb0922 0x190433786590d02 0x1f464b186ae8b57 0x30b629e8641090e)) (q (w 0x1c4c3378ac50af6 0x19bc60e86a70b16 0x6641384c1d8cb2 0x2b1460e857b158a) (w 0x162c38986410cde 0x1c645fd86ab0d4e 0x19bc34087790b56 0x307623a82948333)))))))))) (q (q (w 0x24bc56487d506d2 0x68c0d386af092a 0x136c356817503d2 0x7a6274853d0386) (w 0x7a4548ca910d59 0x1aac32c8ac517ce 0x1a9c2c586ab185a 0x7a633786410e26)) (w 0x19bc0f48bc51849 0x162c38986410cb2 0x16ac0cc8bfb0d4e 0xccc6810cde)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12416393279),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1531967),(18,1071984270166999208),(44,138004884422849),(58,941344690694856838),(78,7121258458552978268304),(84,6308741166),(85,132504104689837),(98,8117544759873340907660),(111,963817603216924691),(115,64684431138816591129526358),(124,8154433764214355206280),(148,531485236149411875),(150,160144956642656788094392401914481341266394063399247878),(151,91819019944070),(152,94018043199622),(153,98416089710726),(154,124804368777350),(155,14905419600110310195234),(156,92918531571846),(157,95117554827398),(158,99515601338502),(162,194621209362531),(168,11275657350),(169,12885680192),(187,2170465435547780508135207559380998),(190,11544125578),(191,12483649674),(193,132505715466441),(195,1126002723126460554),(204,8265105220907735629884),(222,1080969476101775532),(231,102266662445202),(232,133053390684339),(233,133052988022930),(234,517963990832963606),(257,1116928445541433369),(267,778327),(268,137451571470490),(269,136351858401432),(272,549472143847866410),(274,3947882487940049616922),(276,604188189753744407067167522971),(278,648561780674912271),(304,4722659249834732945440),(307,12886425663),(308,1523775),(323,616567892008685805612539707424),(325,15906513073),(326,1121523315976560841),(332,1080970025790406800),(333,1126034063369142476),(335,9224493565118152016072),(347,599232500218713724553526886600),(358,72846488431829688402452620),(361,828755250638954631),(362,136904298954965),(364,106115422945461),(365,4243174525901812154442),(370,1040450275608510665),(371,8781582535822331199626),(383,3948026620171965292614),(385,3800452665383265624078),(387,8301989710103244259463),(388,8818557095911009960143),(389,14832722058),(390,16040599647),(391,8744779075131332714570),(392,4243233079294842822703),(400,1099010263091732652),(410,116562259992721),(421,8265100726655300206736),(424,1126034063368880300),(426,123709622419609),(435,66498742345067553988214924),(448,4353827965996922167366),(463,11879637135),(467,8781627574567988461769),(491,131954348875957),(493,118211594018951),(495,8966086009753687195827),(496,62266542601589535667847226),(507,33249260505578484384784401),(508,4501537040870077489214),(509,517964540790104138),(513,74962256325246109492125894),(515,549472143847866394),(527,923333041904107668),(528,544971292731129894),(529,1884387),(530,1982691),(531,508960089509019662),(533,136905641001160),(534,9261387053816065310918),(536,302093037177474007727421743159),(537,123709286916303),(538,292188609947429303470743019567),(564,36876480744838482845556778),(568,41377110018846246454928697825976492232),(569,1639371844329504812),(592,1949819),(594,4722875449006535335984),(595,4722875446807511826479),(596,71333560143779537324466315),(602,4243165518152532975645),(612,864792845361750168),(627,4169401061505165893649),(635,1121515068766748853),(650,118211191816345),(689,1035947225669755014),(698,127007553347719),(710,14351864145614343323654),(711,71939572733228475556675718),(712,14942159955973048975366),(713,14315123789751604543522),(714,13466573562360965169186),(715,3187043),(716,1035908187906162790),(717,10336018579),(718,1089951383434608754),(719,136904298930380),(720,33249260347934903160397866),(721,8006463442074871758880),(722,72846562326917117336223944),(723,1080944184179867760),(724,702641815480746012),(727,86321730314382),(728,137454792941781),(729,136904298963161),(730,38689795484596856347287584),(731,1116972981198831736),(734,1085498916937081041),(735,133055739748507),(749,684627416971264024),(763,80273610948714),(777,436899197540114461),(778,136903694680245),(779,6789199049178161004692),(780,842253403660337206),(781,837749804301860922),(783,1121515066820534441),(784,927821796849270862),(786,1204366),(787,80273610948698),(789,1008886590141939808),(790,16711950543),(791,4464621029226963206169),(792,436896997308817433),(793,5571448169104933314610),(794,3948067152569081397327),(796,1121523315305357481),(798,75264672261105151725215952),(801,12953542840),(803,1126034059879129261),(804,1126029662168252597),(805,1121523863249158325),(806,864790096045736000),(808,1117024664621359281),(815,136904768495797),(880,1008885488952279089),(881,1080969473349263407),(882,14832836817),(883,544997684231815238),(884,36573806500493921026777110),(885,16108011631),(886,38688024583651682209234961),(887,4353949547791953354790),(888,38689795484596856347164689),(889,119311441690777),(890,1572927),(891,4722897968105123438651),(892,38690127764709004070862910),(893,864749957629435968),(894,74962256325246109491986630),(895,8781623074816718921863),(896,119311240405195),(897,8781627576767011668110),(898,972895730300936330),(899,1080949679992873053),(900,10268819591),(901,869297544836251801),(902,968386083359498375),(903,12483256427),(904,62263738417238016719765518),(905,1835103),(906,12952510513),(907,16643973207),(908,16644751479),(909,16644882551),(910,33249407921889691860066318),(911,7637848342013284106256),(912,1094477525801844870),(913,118211527385238),(914,36574359983911165934223398),(915,10537255051),(916,102266997989522),(917,134156459008138),(918,1040449725315334286),(919,1126036812349456562),(920,106115355795602),(921,123709018415257),(922,132506252411087),(923,1121530463808848073),(924,14429659278),(925,14429667481),(926,517963990832963654),(927,84672663699510),(928,963850593868234838),(929,968384431072116872),(930,132504104665257),(931,132506252411081),(932,990898031430893708),(933,1008911882130563130),(934,123158188269658),(935,4169392038360845066257),(936,864771402066083904),(937,837755852756664378),(938,123709890896079),(939,15101264079),(940,1040449725382910154),(941,8255135798),(942,13825335350),(943,15101190297),(944,63775338472162517446254671),(945,15101305032),(946,137453719003309),(947,14362075215),(948,8781582536372087013514),(949,8264798949191549976654),(950,477880522534601031487230173222),(951,1013426478418354376),(952,1116998823077904536),(953,14362075190),(954,136353267245134),(955,80273610948662),(956,1117010368217661497),(957,1121530459983323305),(958,1117015865775882297),(959,13892796555),(960,13893066891),(961,123705326420022),(962,302092130261712345671345496106),(963,963869287847886934),(964,864793943195304000),(965,123709622001783),(966,12550611091),(967,136905506881720),(968,73450545540297775303540793),(969,1949883),(970,9224241334399545000109),(971,864771402401169472),(972,1013428677844312214),(973,102814740168794),(974,12885426239),(975,9224489062619445690573),(976,136352327721024),(977,136354475204704),(978,2048111),(979,136905506963634),(980,1121528813467664568),(981,1117010363989803073),(982,132506252452049),(983,136905507012824),(984,136352327802993),(985,8301989706254349369408),(986,9187528005075795230806),(987,136355549806721),(988,136354475802753),(989,136354475286582),(990,12953518253),(991,132504104698029),(992,16174817453),(993,1523835),(994,927847083804196911),(995,113262583472192),(996,14429921343),(997,1085491219147604166),(998,121508115734677),(999,1117019166458519654),(1000,1126026914797846614),(1001,74962293218737005958398120),(1002,1085498366644265136),(1003,1966191),(1004,136353335009399),(1005,123152752181295),(1006,15033294944),(1007,1040445877024571527),(1008,15101264077),(1009,67707557569739948162424879),(1010,517946946456313882),(1011,136352328261805),(1012,102265051635847),(1013,864792845160382608),(1014,126449877377063),(1015,36876591452328370553446455),(1016,1008908577555210283),(1017,16779190479),(1018,1126002723596443802),(1019,33249407921889691792883726),(1020,38689795687284129889910801),(1021,14429937811),(1022,13960282207),(1023,842258352066740240),(1024,86322065752118),(1025,134156258083003),(1026,136902151110825),(1027,1116998267818156087),(1028,36574359866791184122036249),(1029,1126020866880536749),(1030,62871522186868501603516555),(1031,6973445756352803045408),(1032,4888650045273050160951217225138208),(1033,1116976274834137143),(1034,1116994970223206443),(1035,35667111987164711735386134),(1036,4722911482202070376473),(1037,132505379938511),(1038,136353267253343),(1039,3800457151388492054542),(1040,13892763783),(1041,38690090632502035633012768),(1042,35667111987164711735410735),(1043,38688024583653332080656413),(1044,9187564047075276095689),(1045,133605830910133),(1046,1117027414004408500),(1047,33249260347934903160397838),(1048,292188609098676389906676637721),(1049,121510196510920),(1050,9150666030585996312720),(1051,137454792966325),(1052,9224489062619110146260),(1053,132505044328583),(1054,1099011912359174291),(1055,1085497268072218825),(1056,6604465837232668205094),(1057,6973445756352802979872),(1058,968357492902936600),(1059,1040455773166624934),(1060,75567014400975748170473652),(1061,1085491220020134095),(1062,3468402267056396263453),(1063,5071065444290491484731816502820896),(1064,8486511182483948961839),(1065,1126034062026743995),(1066,8744553898448700424272),(1067,131951059542065),(1068,69517293190793009358561294),(1069,1040455773166624902),(1070,12013715603),(1071,9150449786876590481433),(1072,74962293218737005958660296),(1073,8302003222551797006486),(1074,864792845294567576),(1075,123709890961623),(1076,963850593868234847),(1077,1013428127551529110),(1078,75264635363109005894017224),(1079,1040449725315760270),(1080,38690090871222506590363704),(1081,132506252443863),(1082,11476779147),(1083,134704738697416),(1084,15101255888),(1085,1126003273486450845),(1086,121510599164104),(1087,8781618566815152193671),(1088,1085485721589465289),(1089,123709622509772),(1090,995414279334830278),(1091,8929192519404828639367),(1092,1013431426354913487),(1093,132506252378321),(1094,36876296263881448235851818),(1095,10335953035),(1096,5071204103247183447985966744797240),(1097,8117436682278578323596),(1098,12953493680),(1099,1117016417008984216),(1100,13825204278),(1101,113259898986520),(1102,7121294478553769984138),(1103,14362984543),(1104,15101296841),(1105,9224489062619110146265),(1106,963875881091752000),(1107,3579091739248066830368),(1108,1121528814205788361),(1109,963856087936098331),(1110,126458199326815),(1111,14362075182),(1112,117657945497624),(1113,1035951066040360999),(1114,977398780709625990),(1115,4722803380417381130272),(1116,13892763787),(1117,9224471038323385139356),(1118,553978492321464352),(1119,13892796561),(1120,136905573990569),(1121,131949650641003),(1122,8154384215269987958920),(1123,1080983222009995329),(1124,123709823754385),(1125,1126034063167815853),(1126,12483018798),(1127,4243215057748501389391),(1128,1071983718934585510),(1129,4464404833902378024992),(1130,36876591438814822623879230),(1131,8892402629997260972201),(1132,98968060395688),(1133,16711802975),(1134,9187564047074940551344),(1135,9150675063077240275156),(1136,134156727894226),(1137,134156727976156),(1138,1121529913046163637),(1139,1040449725517127830),(1140,1071971074416271499),(1141,38690127764698557099524143),(1142,1071971074416623761),(1143,13892763793),(1144,508966138500882511),(1145,38690127728669760617431095),(1146,84672462856331),(1147,71939572746743123132670154),(1148,1089970077414260850),(1149,12953518237),(1150,302092130261716851470801526863),(1151,16711950544),(1152,8744747586222053105812),(1153,55919313100224310939861132),(1154,9224493566766748229813),(1155,9187577559523492823249),(1156,1990894),(1157,1040450275608019079),(1158,8486475169637500305608),(1159,75264598451603160558043323),(1160,1071971074416656519),(1161,121510196502728),(1162,38689205319407381657427997),(1163,128106058088617),(1164,118757524668551),(1165,35667259750294327170621519),(1166,71939572733229025648525512),(1167,38689795687284131098124336),(1168,1121520017039089872),(1169,10067517575),(1170,130307229155533),(1171,38689795628729639025442895),(1172,9187550532427432263849),(1173,1126034063435989165),(1174,508942495779250208),(1175,1121530463808970968),(1176,136905507045596),(1177,3468402267055859392541),(1178,12482764855),(1179,73753441195099822891901132),(1180,133606502310101),(1181,9224471048769685340372),(1182,15101239504),(1183,1049444828667314345),(1184,1085498367919128681),(1185,1099011915580711112),(1186,1040450275608510671),(1187,1121528814205984976),(1188,1228939),(1189,4169256924873861890073),(1190,38689980154724318236598334),(1191,36876185524866912287866959),(1192,117658080182418),(1193,4722803379867624931353),(1194,9224214311702067773611),(1195,137453114974355),(1196,74962293218733705947357384),(1197,1126033512673747122),(1198,4722897966455654572094),(1199,118761685926041),(1200,128106058154153),(1201,16779190503),(1202,38689795484596856615723040),(1203,1040449725382910156),(1204,1071971074416672966),(1205,16779108559),(1206,118210788769875),(1207,119311374598343),(1208,129757137608891),(1209,120956816359563),(1210,106114483200145),(1211,132506252443855),(1212,14564352151),(1213,9150454358104169881752),(1214,8117522241875204046988),(1215,123708816728209),(1216,11544125583),(1217,38690127778218153081290807),(1218,54408008319304680359378960),(1219,71939609680763667063554182),(1220,1126034063569346611),(1221,123709890822301),(1222,619042865946708587192140693648),(1223,6973414231155411451936),(1224,589328979830612178112788103307),(1225,589328979830612178112855236808),(1226,71939572733229025648541896),(1227,1121529912375255241),(1228,38690127728674708889493559),(1229,869298094726283417),(1230,1126034062026694813),(1231,1103488024195801264),(1232,14832697501),(1233,38690090857708407898202174),(1234,133606837903547),(1235,36876480744838482845556810),(1236,7785075489943191248970),(1237,38689869460746878073684027),(1238,12953452701),(1239,1089989871509602502),(1240,1089998117913944265),(1241,8892402627248079315142),(1242,1040449725315375251),(1243,7785224124124191490139),(1244,1121526614914212056),(1245,132504104698001),(1246,132504104444049),(1247,98967590600758),(1248,15101264072),(1249,1085498367919333575),(1250,1085498367919333552),(1251,132506252411089),(1252,3579091739248066830361),(1253,133605831139541),(1254,8264974609920868843616),(1255,1126033512270889141),(1256,74962256325246109491724454),(1257,508960090113040416),(1258,6825871803763126665248),(1259,9224462010780346433682),(1260,1008927826257715356),(1261,132506252443860),(1262,11879669915),(1263,9224218816401005486251),(1264,133055337078985),(1265,65289816507438526236926088),(1266,9187564043225576104141),(1267,1035926881885814886),(1268,132504104665233),(1269,127008090284167),(1270,508960090381475872),(1271,1126034063436251341),(1272,1121528814004502732),(1273,136903762043084),(1274,1126033513344630965),(1275,71939646596776410427867342),(1276,136903761952921),(1277,136902151110809),(1278,1121523865061171353),(1279,75264192600716640591208649),(1280,136903963140277),(1281,9224462011331243311274),(1282,1121523865061040297),(1283,1126029664315941052),(1284,16309428455),(1285,8966158069548157419667),(1286,8781717646560535863494),(1287,909366),(1288,8486466149785069477952),(1289,1071971074416656523),(1290,8892393620597372199057),(1291,1044962122311327951),(1292,134704336044232),(1293,6936754980772325261457),(1294,1126033512673779925),(1295,1089989871509561545),(1296,8781587041621250498699),(1297,11275657359),(1298,119311374639250),(1299,106115422847129),(1300,16107036726),(1301,136902151209113),(1302,121510599155912),(1303,106115422691473),(1304,9224493566767822201045),(1305,1126034062026645683),(1306,1094493471136465043),(1307,102266997989527),(1308,1126029663778996424),(1309,16309428431),(1310,1117015867454570701),(1311,13624262795),(1312,130855776862347),(1313,9150634522432981614804),(1314,8781618567368733720777),(1315,103916332540050),(1316,1085497268072095913),(1317,1094477525197996179),(1318,1121530463137759433),(1319,133055471313042),(1320,1040450275608486035),(1321,129757137567931),(1322,12550643854),(1323,1035947225669755031),(1324,123709286916241),(1325,102814740168758),(1326,123709823770769),(1327,106114684625049),(1328,106114214731921),(1329,106115490029721),(1330,106115020071065),(1331,38689980154717171209429039),(1332,1126029663242092732),(1333,9224471048769685364950),(1334,869298643206905910),(1335,990895282651816076),(1336,9224218816401005445275),(1337,8892402629995650326701),(1338,36876185524866912287842330),(1339,869296444452053046),(1340,486447590205251631),(1341,134706416214162),(1342,7969898747490334834833),(1343,292184981509560804576304766998),(1344,36876296263881447094837295),(1345,14429569159),(1346,1040455223813464263),(1347,6530642832140206948390),(1348,38688024583653881769361433),(1349,128107534688406),(1350,8929192521607073153170),(1351,8265109701964690702432),(1352,529875212224760240690902220847),(1353,98416425255046),(1354,9224466535823135162514),(1355,8486470663288824971407),(1356,8486470663288824971398),(1357,9187577559522083479729),(1358,12550643862),(1359,118207634554970),(1360,1071983720074961031),(1361,1071983720075411590),(1362,1121530463204548777),(1363,1071974922707345558),(1364,117657945956491),(1365,684600475714592801),(1366,14362271834),(1367,9187564047074940698790),(1368,6604483851631446155306),(1369,1013431426690441373),(1370,7932964744540468871319),(1371,299617156619161784526542594073),(1372,837768498281513018),(1373,53332555513885),(1374,810742502202163290),(1375,106115422945456),(1376,50033081278518),(1377,1126002723596443818),(1378,516155),(1379,6936818043812565958802),(1380,1121528814205984944),(1381,38690090857708407696777278),(1382,9224462010781017677994),(1383,121510397894802),(1384,1080977166776803345),(1385,1008891537675518010),(1386,702645111263445025),(1387,74962293209714411527602344),(1388,9150287705671201398812),(1389,1116976276981891161),(1390,8892402627797768110256),(1391,136905036882101),(1392,14429692051),(1393,1013422628717961364),(1394,846763051541749900),(1395,73450730012249808406995078),(1396,1121502422503882887),(1397,12953542832),(1398,11879669898),(1399,75566792796825545541370002),(1400,436899747295928345),(1401,16175194339),(1402,137451571470475),(1403,6936818046562083356826),(1404,6936818042713188524179),(1405,14362001471),(1406,6936818043812565958807),(1407,106115422896298),(1408,1085491220020134100),(1409,1121526065158389941),(1410,9187577554575019221164),(1411,1085484072456257681),(1412,136905507045564),(1413,13691871387),(1414,4243246590093725286470),(1415,1126034062026645661),(1416,1117024664621359272),(1417,1085495067505451184),(1418,621515421110313504439887528070),(1419,1099008064873668765),(1420,1117024664621293736),(1421,963820353808359499),(1422,1117015867252736089),(1423,3579091738697908314141),(1424,1080981022584717456),(1425,8597218685024632193230),(1426,941344690761965702),(1427,132506252288153),(1428,1121502422503882858),(1429,117660629778495),(1430,1085473625149415478),(1431,1080977166776803382),(1432,918845935957803149),(1433,67704015330998237478125615),(1434,869293696008462390),(1435,1013430877001801935),(1436,123709488234700),(1437,8301989711201145553064),(1438,38690127764705704931713071),(1439,13825335343),(1440,3578961118364252373021),(1441,84122774093878),(1442,10268844167),(1443,1121529363626123465),(1444,4058576456583313965070),(1445,4464548966684519170080),(1446,10335936647),(1447,4722803382617142657056),(1448,4501487493027436552234),(1449,837755302665371783),(1450,7489927593561005318242),(1451,128108205834441),(1452,4353895520541424107599),(1453,9224466535820987424915),(1454,7084252339176946802713),(1455,936828446616674440),(1456,1121530463808970936),(1457,9224471048769953775828),(1458,8265069165717538734161),(1459,1116991675178483832),(1460,1103500670391722134),(1461,1067447680156934282),(1462,1126032412759261357),(1463,75567014400978496949485741),(1464,1013431426757615773),(1465,124806650757288),(1466,6641602578041531351174),(1467,36876591447820373215297586),(1468,38689205319407381120557085),(1469,134156257820859),(1470,995413729243398294),(1471,8302007716804031750297),(1472,102816485359770),(1473,10201063448),(1474,75264635255001721095913624),(1475,136904298914000),(1476,810742502202212376),(1477,1099011912291991699),(1478,98967590600810),(1479,810742502403670154),(1480,927840490828922958),(1481,1035941169227751463),(1482,549472143847800858),(1483,15435948079),(1484,481917598943272974),(1485,4243237584543737667631),(1486,16712081601),(1487,136905507012792),(1488,486447588594638895),(1489,1008919573410086987),(1490,12482764847),(1491,136905372475561),(1492,123709555343560),(1493,1085495069049110696),(1494,4243215040154167599151),(1495,8929151935873978343439),(1496,134156257861819),(1497,1121528813870399656),(1498,12483256435),(1499,1089997561647743031),(1500,4243030392569445408790),(1501,102258205646891),(1502,36876702141797263219605566),(1503,1103505066894467201),(1504,8264843986837359870045),(1505,1008905284121591904),(1506,133055269232695),(1507,47153494062834282639663137),(1508,54408008319310177917214753),(1509,684626314707345437),(1510,136355549028417),(1511,9187406391946964574286),(1512,16778797151),(1513,106115489964177),(1514,3468402267055859392538),(1515,7895913608963064643670),(1516,137451571470493),(1517,117655999504470),(1518,113812004118673),(1519,10537345171),(1520,10537279627),(1521,137451907014813),(1522,4722659249834733010976),(1523,4722915986902753198139),(1524,123709555335313),(1525,123709554925713),(1526,123705595469969),(1527,36876296268389996135407695),(1528,9224466535823403532434),(1529,86321931640974),(1530,64683287283020095793094706),(1531,1013429227197423769),(1532,12685099187),(1533,117655999266875),(1534,75264524673634614730367152),(1535,136905372737756),(1536,123709823328401),(1537,64683287251494898401501239),(1538,136905506914492),(1539,136905372737757),(1540,12953550905),(1541,134703127953589),(1542,1099002018902016177),(1543,136902151209141),(1544,7896075762191700394070),(1545,1121528814205984849),(1546,117655193960495),(1547,72846562277375322411892912),(1548,75263934269661439043444783),(1549,4353697344563486015526),(1550,132507057684680),(1551,4501523500931586908202),(1552,599227661268389418215655587895),(1553,529877026941907456214394454063),(1555,64682254265369562526171195),(1556,963817603217088555),(1557,136904298856605),(1558,1094501717406244950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9c2c58713184d 0x2fec38c86810cde 0x29e435641e98cde 0x11bc1f7893b0836) (w 0x14f42748b09180a 0x16ac5e28c228b57 0x1a9c2c58713158a 0x2fec11f86030472)) (q (w 0x19bc340819903d2 0x30420ccc6410cb2 0x234441f41e984a6 0x309c33745ab892a) (w 0x160c38c88d18e26 0x2fec608c6a70d66 0x266432c4c238cde 0x2e743578587090e))) (q (q (w 0x309622a8b049333 0x29e2613c25703d2 0x309c5848c2f88de 0x1aac3d38c278836) (w 0x309a618c6ad09d2 0x2b145584c2789d2 0x190433786ad02ea 0x1a9c0cc89991862)) (q (w 0x308c33786410e26 0x19643378ac51842 0x161c32084870e26 0x6646118b9d0d5e) (w 0x26663378bfb0d4e 0x1c4c5628bbd0d65 0x2ac6248850d0d4e 0x50c610c099039d)))) (q (q (q (w 0x308e23e87a709ae 0x2e7435785870af5 0x1c4c3378ac51562 0x124428681990d4e) (w 0x155a558c6410cb2 0x309c6114c3189de 0x2c2460286ad05ea 0x1904337853d09d2)) (q (w 0x6645ce89990472 0x266655886ab1822 0x2e74357858711a1 0x66635381991822) (w 0x19640cc89991789 0x2f9a0ccc66f17f6 0x1d8a468c4910b0a 0x105c20a80810596))) (q (q (w 0x17241a4881f00ba 0x68c0d381a50d5e 0x2b14356817504e2 0x1aba40fc8d10b0a) (w 0x23460cd81a713b6 0x1ac429e855709de 0x124456281c7043e 0x180c1f68239029a)) (q (w 0x105240fc81f047e 0x207c21049998692 0x69c3e8481f829a 0x14f42c28ac504e2) (w 0x207c35581c70d62 0x1acc38c86810ef2 0x19bc32c86410332 0x304656282709563))))) (q (q (q (q (w 0x19045628ab11521 0x2b144684a918cde 0x165c0a28a7891a3 0x1ab446881490b26) (w 0x15642ab846f09de 0x87c358853d185a 0x1aac31186a9038e 0x1acc38c8779103e)) (q (w 0x8f411c86590c82 0x8fc30183ed0476 0x664340866f1522 0x5146178558843f) (w 0x227a0a2c4c30a7a 0x23461f686af12ee 0x27440a0882d0825 0xfb42ac855b0afa))) (q (q (w 0xdd4480847c92ef 0x104c1788355079e 0x12744bb84151142 0x1aac0a2842511a2) (w 0xfb42108147103e 0x2f9c32c86b30e32 0x10840a485930b2e 0x180c10f86ad091a)) (q (w 0x8e411e823f0476 0x1a043bc85851522 0x196433786230d52 0x1c6435981990c82) (w 0x124461686aa828b 0x2f445f3421f8c82 0x71c358823b8a7a 0xdc460b423d8cb2)))) (q (q (q (w 0x5344b186aa86eb 0x160435786ad0eda 0x71c358853d047a 0x87c38c86b30cb2) (w 0x196433781c70d62 0x1aaa11ec1450c82 0x30a41104593904a 0x1abc4b185928b2f)) (q (w 0x1964562823b0b02 0x165c11c8c090a7a 0x1acc320866f043e 0x87e11e81450e32) (w 0x8ee5628c29044d 0x68c14082591155 0x36c087805d033e 0x19620cfcc15158a))) (q (q (w 0x15ea2c9c7191836 0x2b143af86950ece 0x139409b4597982a 0x1f9406f812d0b22) (w 0x8840ba817302da 0x188c354869317ce 0x1ac438c86b30cb2 0xc3422240df982a)) (q (w 0x105c16482bd17ce 0x30343b183e51676 0x86c0ae878703c2 0x37c11c827f0502) (w 0x52c0a486ab0b2e 0x19642c98147029a 0x37e3208c150e32 0x432096c19f080d)))))) (q (q (q (q (q (w 0x88c56280db0c66 0x4de38c8659158a 0x30341f688ab0475 0x5740d7878703c2) (w 0x4dc11c827f0502 0x190406f85810d5e 0x8e420340df8d66 0x7cc47d8c091156)) (q (w 0x51411e821f01be 0x180a06fc1990cde 0x8e411f8c0507da 0x7ec3c885e6826f) (w 0x1d8a0a2c6810cb2 0x104c0a4c8ff058a 0x52e27483c70a4a 0x48447f83490b91))) (q (q (w 0x1624357816d84de 0x5140a585e71822 0x30643378ac5026e 0x190434080df0332) (w 0x156c27a80a2826f 0x2b8c17982f114de 0x104c2cf83c7077a 0x8fc30183ed1856)) (q (w 0x2c9c4e041458472 0x5b42f3414b878e 0x30442c486af0296 0x5143208c19158a) (w 0x104c1f68bf48297 0x52c0fd85e7078e 0x4dc35881c7028a 0x66432c866f0d02)))) (q (q (q (w 0x2934211413781be 0x1d8c1f2893b0b3e 0x1e1c5848c0508f6 0x14f4103820d03d2) (w 0x11545b1414589d2 0xef41f48c0503d2 0x5143c78b9f0b3e 0x37c0cc853d09d2)) (q (w 0x14842094145826e 0x300a0b6cc0d0297 0x5ce358865904b2 0xaec0cfc4250885) (w 0x9fc0b68763058a 0x53435581730502 0x23fc0e3812d028e 0x1aaa096c6b10cb2))) (q (q (w 0x1bbc0a3814d033e 0x5b43b182c50576 0x4b411c828104fe 0x1ac432c8bc511fe) (w 0x22ac11c87e4825b 0x4b40f988fb04fe 0x37c09b81450d62 0x66432086590cde)) (q (w 0x4b612981ce81bf 0x37e3378bfb01bd 0x27c209bc2d717a9 0x51625e84bf08f2) (w 0x5140b6c341160d 0x7840ee8554828b 0x66627e86b082e7 0x2e7c60282c91341))))) (q (q (q (q (w 0x165423941e98f1e 0x88e22584a6843f 0x23da11dcac51355 0x167c209423d96aa) (w 0x112e20a833f04df 0x23fc22583450ec5 0x139602f8b4888f3 0x1cca064c0c900f5)) (q (w 0x46c3014591868a 0x16560fe82728b27 0x165e28085070dbd 0x208a311c1c30841) (w 0x27b436a4633834a 0x64c0c58ac88d27 0x1bbe24086ba8d53 0x1d9e24584810d3d))) (q (q (w 0x2b442e383230ba5 0x1de6248869a8edb 0x142c33047918926 0x23ac3bc481f8a1e) (w 0x7ec45e47798af6 0xdc416483cc9157 0x12fa45ec5290a4e 0x6de19d8459036e)) (q (w 0x80e40982030bbd 0x204e409885f0bc5 0x217e2f2848b0bdd 0x2a4468cb3f0af5) (w 0x2406226852a91d7 0x25de2f182650bb9 0x14a24d5c00b171d 0x24ea4e8c4f50412)))) (q (q (q (w 0x14dc36b49f189d2 0x11d42ac4a798a66 0x20ba548c9a1052a 0x55c012482f8922) (w 0x182c1f18b4e9563 0x16d60fe85b495a3 0x1a82583c5370d89 0x247a59dc69d0a62)) (q (w 0x14dc34e491f834e 0xf742d14b498d2e 0x13960d284e48b47 0x1a7a5a7c24d16d9) (w 0x17025aac493090e 0x6945b1c5d703fa 0x17125c7c27504e6 0x16b25fac67f00be))) (q (q (w 0x1fac295458d8b1a 0x1a9c2c586808b5b 0x2db612e8b6c97f7 0x300e34b80dd0c01) (w 0x8fc604c0dd080d 0x180430986969823 0x305e0ab84ba8c27 0x30662fd85030c21)) (q (w 0x29e435c85310d79 0x39e07480e68a63 0x2616003800d1309 0x1b6253cc4f30a51) (w 0x16142da4c1b902a 0x308e29d86b48b6b 0x309e08f81270b75 0x6662cb81990d65))))))) (q (q (q (q (q (q (w 0x165e1b8837901a5 0x196a461c8c30da9 0x194084475b8eb6 0x7f435141098166) (w 0x143432c4c298cae 0x27b2355c81f0d56 0x342d44c2d87c6 0x149a617c00b000e)) (q (w 0x23d2619c21108aa 0x342d348f581c6 0x180261ac00b000e 0x38c2fb4c37823e) (w 0x30ee04c87289873 0x2dda61ec4d709b2 0x14dc1a981c70a0e 0x30fe29b868296ef))) (q (q (w 0x15ea620c24d11b1 0x13b42934c438f42 0x311e1f185fe988b 0x12ea624c475128d) (w 0x6144d54c4b8326 0x34284859c989b 0x313e4df80070016 0x314628485050cc1)) (q (w 0x2ede6288bb70ccd 0x132a629c25716dd 0x2ae21e9c46d07a6 0x2e7436c4c558366) (w 0x1c6c2bd4c578daa 0x19b429c869c98b3 0x95c1298b7298b7 0x1afc281865a98bb)))) (q (q (q (w 0x95c1298b6698bf 0x50c129835098c3 0x1b6429b86be98c7 0x1b3429b86b698cb) (w 0x2fc646c8bf098cf 0x198a634c1e509b1 0x1b52635c6530a72 0x298a636c67902ea)) (q (w 0x2e944664c6f84a6 0x140c5de4ba58022 0x15ea638c6570d46 0x90c5e94c7398be) (w 0x31de0d7827c98eb 0x31e62f881250d19 0x31ee2f4853b0bc1 0x31f633285030db9))) (q (q (w 0x31fe2ef850d0bd9 0x2fc60068b7317e1 0x1a8a55ec00d1579 0x29d2640c5e50752) (w 0x26ac57f4a758a6e 0x179c09185c89907 0x176409185ba990b 0x4646174bcb9796)) (q (w 0x95c5e94c879712 0x322e0d988049913 0x1802646c9ed0d75 0x1832647c5e50232) (w 0x8d2648c5f10232 0xde40514c9381ca 0x9ea64ac0fb0202 0x23643d34c97835a))))) (q (q (q (q (w 0x287422e83cc9933 0x19e222ecb9f0f1e 0x314a64dc6d50a72 0x14f422e4c538286) (w 0x325e12a8c9688bb 0x327627e84ff0da1 0x1bf264fc5050dbd 0x1bf615684031362)) (q (w 0x25b6053829712d9 0x327664e8c9f0da5 0xab44a2836d135d 0x32861568398993f) (w 0x2dd263bc25718ed 0xf425bac00b000e 0xe6c15e843b1396 0x191c1a84ca3872a))) (q (q (w 0xab424c87028c8f 0x20b45b484fa994b 0x1d645068ad696d3 0x22d2506c2ad092e) (w 0x6fa45ac023071a 0x23a409d4ca7831e 0x17c41d186ae9953 0x1dfe071877e9957)) (q (w 0xe8e2ec83a30c05 0x110a656c063147d 0x312c140444389aa 0xf40774c4b835e) (w 0xd2657c10d0222 0x32c603c807f058e 0x4323dfc2550f7d 0x17c3514cb381c6)))) (q (q (q (w 0x2ebc2ea4cb58bae 0x2c2e1748b0a975f 0x1d25b5c19516d5 0x2d442240758026) (w 0x89e5628226908b 0x2412112cac50449 0xffc18149058a82 0xbfe1fe82fe8607)) (q (w 0x6da1fac3f5163d 0x2e7462941b7892e 0x2c7e29b8b5087ff 0xfda57cc09115f1) (w 0x50c04e43f78926 0x2d461058b7e813b 0x24da376c2650dd9 0x14fc0c3493787ca))) (q (q (w 0x2dbe0a18b6e96ff 0x2122404c5031011 0x14cc21848498a7e 0x2e2e0e68b8a8863) (w 0x2ff259ec5391679 0x124c48f4bfd8522 0x18ce1328632923f 0x1392417c26b105d)) (q (w 0x9ac2da4c538926 0x87e214821e8b6b 0x1462214c50b1235 0x124c0ce45198b06) (w 0x216656288589237 0x208a138c26504e1 0x12343fb4cb784c6 0xc1e14883068fef)))))) (q (q (q (q (q (w 0x2ee25d2c5791749 0xff453a4bb9958a 0x24de277893694eb 0x247a218c50f0861) (w 0x1614319491f8b12 0x2d065628b408c67 0x32da42ccb9710b1 0x6c40a24cb78b0a)) (q (w 0xc1e0018306828b 0x2a321a5c2910695 0x320a546c3db003e 0x15f425e4c8391b2) (w 0xa0265cc47716de 0x2d4c54c4cbb895a 0x11242604a99952e 0x32f629a85c296a7))) (q (q (w 0x32fe2e1853b0b95 0xf3a660cbe10c55 0x1b21e7c417127a 0xd5420b4cc3807a) (w 0x331e1df89da998b 0x330c0864cc98826 0x20b46064cc38222 0xe9c1e74ccb8826)) (q (w 0xc9c18143a7882e 0xe9e44b83a6879f 0x19be33783a10ce5 0x225e20b8b2501b1) (w 0x2c9633b84890ce9 0x213256ccad90c0d 0x1bf2203c4071312 0x10ec1cd46fd8932)))) (q (q (q (w 0x296444187989313 0xb9414a433f867e 0x1e66245869a85cb 0x1afa337c66f0cf9) (w 0x308c3394ccd87c6 0x334606e8a74999f 0xfb412c8ccb0501 0xa0414585589997)) (q (w 0x334e1f68259082a 0xc0a66ac76310e5 0x48c2e24cd78646 0x19ac09285e099b3) (w 0x3376075810c99b7 0x44a61fcc3f0d15 0x93c5ec4cdf80ce 0x3ac07285a899c3))) (q (q (w 0x1a2a672c0ed19c7 0x144c25345398a72 0x178a289c1a70af6 0x14ec3134ce799b2) (w 0xd6426d46278c36 0x103424f827699d3 0x14e629c866a893f 0x15ea623cc470d05)) (q (w 0xb403d449f893e 0x3ac07685b699d7 0x33be14e86a099db 0xc72023c0471441) (w 0x33bc3684a21892e 0x1712368c1d5070a 0xa521fbc67f07ee 0xbac430495992b2))))) (q (q (q (q (w 0x33be4b48315051e 0x33c6149832d12b1 0x28ca5bfc13316fd 0x284433f41db83b6) (w 0x1e663cc86cc9423 0x1a7218ac81b0629 0x1e663cc8489091e 0x28ce022803d0b1d)) (q (w 0x16e25adc09516b5 0x338a679c127024a 0x338e3c480ed023e 0x19fa67ac11f0b51) (w 0x1a3c341868b0f0a 0x17fc08e85c48f0b 0xff434d4c27984e 0x144434cf78d6e))) (q (q (w 0x2a360028a8c910f 0x33e635d83fd0d3d 0x172a67dc49719dd 0x28cc0874cfd87fa) (w 0x33a62778ce89467 0x218a67fc0410635 0x218e195843306b2 0x256250fc3b1143d)) (q (w 0xcdc1d983ab0762 0xff43384d01892e 0x4d44234d038cda 0x34161568a510e0a) (w 0x228a67eccfd0b8d 0x341e1d9888305e2 0x259a684c3591289 0x1d8a4b3c75905d2)))) (q (q (q (w 0x8e41104d0b8546 0x343e02f8b989a1b 0x248a688c11b0b71 0xff435c49238176) (w 0x34563b187129a27 0x16ea689cd130d39 0x28d22ddc1170242 0x34442ec4a358172)) (q (w 0x345e00182de9a23 0x1af268cc0b31041 0x105a1fec6a107fa 0x346e38987fd0762) (w 0x346c1d34d1d913e 0x34743fe87130e66 0x25240758868874f 0x1ba40538307021a))) (q (q (w 0x1acc45888ad115e 0x1ccc68d877301be 0x85c68e83a70932 0x16a183c7fd0e26) (w 0x16e03d8081031a 0x13621d3c121001d 0x1ba629488c110ca 0x27da3b9c2391511)) (q (w 0x236c44f47fd889a 0xc1c38984170766 0x345448489e0860f 0x226a432c307113e) (w 0x33e467e85150e9e 0x34541a183450576 0x2194186815303fa 0xbbc3898899113e)))))))) (q (q (q (q (q (q (q (w 0x2782186c81d060e 0x103c1868d15132e 0xc3644f83070e26 0xd0e44f88730e25) (w 0x1d3e44d83b50825 0x33f45348121131d 0xeac4418a5905e2 0x14f45e881530826)) (q (w 0x1c4c44f83070af2 0x54e40e88990402 0x100c1c682b31985 0x1b9c4b684ca8af3) (w 0x15e467b841d1772 0x15f429f8d03038e 0x104c1d58d0714b2 0x8040a9842507fa))) (q (q (w 0x227c183856b0ae2 0xd0c67c881d1132 0x1d3c3898d13061a 0x54e186889f0e26) (w 0x54c1a1c3b30825 0x54e186889f0e26 0x54c18688a10e25 0xdac1bb84dc82a7)) (q (w 0xc1c3aa8712861b 0x220c20943fd82a6 0x1c4c0a983070656 0xdcc3ab43fd87fa) (w 0xcac1f2853f0536 0x54c219833701be 0xff418382170e26 0x3ac07685a682a7)))) (q (q (q (w 0x6ac08d8276842f 0xc1e44187568357 0xdac1bb894510d9 0x5d45ca43fd8766) (w 0x15c6076888e8ad7 0x44a2bcc06910dd 0x2ec41046e780d6 0x35c0ef80a48e27)) (q (w 0x27843b1474f81a6 0x20762dd8d108eab 0x260a432c5030cc5 0x54c2bd486982a6) (w 0x226e40986549133 0x227e3b384850da9 0x246a456ccb70cf9 0x6c1cc48af82ea))) (q (q (w 0x140c4ae48b1803e 0x1954286868891b7 0x260e0a9894e92db 0x10224c7c1531885) (w 0x171c2f28c810246 0x25724cbc1530d32 0x49c2e34bd18a1a 0x1a0a621c6990cfe)) (q (w 0x174267bc5cb024e 0x9446074cf9824e 0x17a408b860499fb 0x341e0a989329a07) (w 0x25b663f812512d9 0x17ba555caab0d05 0x1022688c68b024a 0x219436c4d1382a6))))) (q (q (q (q (w 0x3456426860a90cb 0x1a0c2e5817518a5 0x33e667c86c49a37 0x33cc2f581210b99) (w 0x1ae4245869699e7 0x347e0a98be69a3b 0x348633f848f0d11 0x348e34c8a750d89)) (q (w 0x29b653689bb0b81 0x196a692c1b91129 0x227c34e4d278a1a 0x2b142bd87678ece) (w 0x26a4172489f82a6 0xd161a284169353 0x17da694c1a9105d 0x33443064d2b80c6))) (q (q (w 0x2f842fb4d2d8daa 0x34c615d84169a5f 0x34ce34d850d0cad 0x34d6366850d0cc5) (w 0x34de292843909ad 0x135c26c820707bd 0x14343324d398a52 0x187c4024d3b8d9e)) (q (w 0x14342e0461f841a 0x34de69b83909a7b 0x2d454b89b70219 0x20ba4dbc1530e72) (w 0x75c13f4a9780be 0x349e69386b69a7f 0x1a7411f81750449 0x89633f8c030c02)))) (q (q (q (w 0x54c562895d1a29 0x345651a8a949807 0x35061f2888b082d 0x54c10e82251199) (w 0x317c4c18864844b 0x8743e18be69307 0x8743e1898302a6 0xe441a782250ece)) (q (w 0x1452112c4170576 0x8924c1c7330576 0xfb43b183dd1a82 0x19fc2c286a2844b) (w 0x1b6406e81369a87 0x4de0a985850c22 0x54c09b884d0bfd 0x1afc2c28682826f))) (q (q (w 0x4dc1a78d149a8b 0xfb41ee89630846 0x2f343464137843a 0xaac38647b18f62) (w 0x351409b87b08557 0x4de29e82251a86 0x1e8c3d0811f1831 0x22644a78864844b)) (q (w 0x1ad456d84088e1b 0x27242f24adb82a6 0x2f3668886c49393 0x233459f8a0918b1) (w 0x1ee410e87c3158a 0x2f9a62cc153026e 0x344610e87c30eea 0x351e0a987670f72)))))) (q (q (q (q (q (w 0x31f460c8c2d0f45 0x227e3dc889f1a93 0x1b143038ba31265 0x1f0c44f493382a6) (w 0x233244fcd47043a 0x1ad435d8b41034e 0x87444f86830c0a 0x47c35a489f82a6)) (q (w 0x347a6a3c6830c0a 0x8743e1889f044a 0x316409b87670f72 0x145464089c8913f) (w 0x1a6433f89a10552 0x32060a983f107ba 0x352e63e89ed0f45 0xd3c3dc83dd0e19))) (q (q (w 0x32041f883ef05ca 0x1c360a98ac50ece 0x1454555caab15b5 0x1c3435a89a10552) (w 0x1ee410e87c307ba 0x227c1f88c59026e 0x2b1438d88988e1b 0x1d9c09b87b90f86)) (q (w 0x4de10e870d18b2 0x34a386cc8d0d69 0x1bda44fc09b0162 0x8fc5f246f782a6) (w 0x276614789d895b7 0x18125f2c11b0b95 0x149262cc683023e 0x2ad20a4c4e90292)))) (q (q (q (w 0x10e445d839903ba 0x1e3c39487a719d2 0x28d427488c10a4a 0x108c39484d8956b) (w 0x1e3c2748a35156a 0x14f409b8149043a 0x13641ae8728956b 0x268422984231646)) (q (w 0x1e3c10e853d156a 0x4de09b84e90a4a 0x2ad62c3858b0d19 0x32066798ce70d09) (w 0x22ea646c50d0cb9 0x272c3b1812d825a 0x108c26b835d09b2 0x14f409b821d1412))) (q (q (w 0x339c3a389d899cf 0x1edc3d18d1e99cf 0xe4421d8d149a9b 0x2f2c6a5857a9a9f) (w 0x2b143db89971a9a 0xe6405a880d02a6 0x73c26c843b026a 0x22ec17782f704a6)) (q (w 0x27ac6a7836b07e6 0x8743d287c307ba 0x265e4848a350a7a 0x108c4e5812d09b1) (w 0x87429e8a35132e 0x4b609b8ce70ec6 0x2c7a4cbc1531a21 0x300c4328d1182ea))))) (q (q (q (q (w 0x1f0c562899718e6 0x1a7a4cbc153043a 0x1b52601c6a30b02 0x1aea639c6d90b02) (w 0x34446a6c6bf0b02 0x23344cb8c0318e6 0x73c1a784d90836 0x28d420b82bb0722)) (q (w 0x54c631821d0f4a 0x265e17284228f4b 0x339c09687a513b1 0x4b629e813707ba) (w 0x1e9612c8cbb1211 0x4b409b82590aaa 0x191c1404cbb8a7a 0x32ec096825919cf))) (q (q (w 0x1a8a096c53d026e 0x130265dc6990b06 0x2d9a49fcad7127e 0x1dc2688cbc30b06) (w 0x87451a8caf016a 0x4b4278854f026e 0x265e4cb8d149a9f 0x43416080f501a5)) (q (w 0xfc43b880b50a2a 0x160c36242c19342 0x87446681751836 0x160c35a4d1582a6) (w 0xb0409b4d518d7e 0x4b46a784f10a9e 0x1b4c2c086ce825b 0x2d44068a9e8583)))) (q (q (q (w 0x221414a4a9f995e 0x108c17a84530872 0x230469c8c5d1612 0x4dc09684e90a4a) (w 0x2042096c21d0a7a 0x30dc33f413783fa 0x14ec3dc8be6910b 0x87443388cd167e)) (q (w 0x10225f3c153025a 0x2f9c0a987b9044a 0x219c1ce83dd1266 0x24543024be7825a) (w 0x1ee45f386830d6a 0x4b41ce83dd10ce 0x2b144ae491582a6 0x1b0a5f3c6c50d32))) (q (q (w 0x1b2c5f384ff12c6 0x24541f687b90a7a 0x87446888cc986f 0x54c56287b90a76) (w 0x25b420448d187da 0xe741ee89630de6 0x54c1f687b907e2 0x4b429e8c3711a2)) (q (w 0x1bcc55548d1922a 0x1ee4468896d8d6a 0xf7448a83ed07e2 0xf7449948d1825a) (w 0x2f9a555c12d10ce 0x23443d88be78f46 0x19fa61bc91507da 0x1bcc63c83f91392))))))) (q (q (q (q (q (q (w 0x27260a9839d0812 0x54c3ba892718f9 0x1ec41ce83dd124f 0x4b456283dd1392) (w 0x24541f888d10f62 0xfc44b68c370a76 0x23443d8891507da 0x1dc2468c12d07ba)) (q (w 0x96447d87a502e6 0xfc4379853d02e7 0x1e96468812d1556 0x1e9443387b717cd) (w 0x26245ad47a5825a 0x2424657810d06ba 0x14ec4db821d016a 0x14f41ee89d907a2))) (q (q (w 0x1e94200812d06e2 0x14f44688173122b 0x4b448a83f10de6 0x2b14493857a922b) (w 0x10043db87670a76 0xe741ee891502a6 0x2a623d2c7a5025a 0x282454f80b506ba)) (q (w 0xfe408e86bb0b96 0x2b141ee8c5f0812 0x160c37288d1073a 0x8743e186bf0d6a) (w 0x27641e886050d2e 0x219c1b883f305ee 0xf460a9812d0f4a 0x317c1fc81730d75)))) (q (q (q (w 0xf441f886f30d6a 0x874562853d0f86 0x4b4433869711a2 0xecc49941738f4a) (w 0x135c0ec83de87a3 0x251c21183df8f4e 0x14f427488bb043a 0xdc41f982f505de)) (q (w 0x1e9609681730766 0x1014442832318f1 0x1e940a98ab50812 0x5cc1e883bb073a) (w 0x10223d2c3dd025a 0x101a468c153191e 0xc8c648440781ba 0x54c4688409080a))) (q (q (w 0x161c696869e8813 0x309421144098812 0x1e945ce840891a3 0xeec1ce83dd07a2) (w 0x1a0a1e8c12d02e6 0x4641ce83dd114e 0x1ad41dd85e90c0a 0x4b40b983b307a2)) (q (w 0x1154693440982a6 0x2af41fc820d173e 0x2e7463182570d76 0xf4434b86b50812) (w 0xdc4562853d1176 0x5cc274812d0766 0xedc4d0821d0f86 0x101a096c12d02e6))))) (q (q (q (q (w 0x17ea0b9c1530a76 0x15c42dc43d18a1a 0x101e08b811b0bb6 0x16a4076888f0b75) (w 0x2072204c4070bb2 0x102405d811100ca 0x9944b244098ff6 0x2b5c48b84c08f4b)) (q (w 0x173c0a685c0922b 0x19dc46d8652924f 0x61a46dc67d0cda 0x14c0be49658e42) (w 0x2f4432e496d8096 0xf524c4c6c50d86 0x39439d43d582a6 0x272664686c2936f))) (q (q (w 0x43a138c20304e1 0x54c2054a999302 0x243254fc76d0817 0x1de2555c36b06e2) (w 0x534332477982a6 0x23045c24be78d9e 0x24161b58377120a 0x1d825c2c9ed0cf1)) (q (w 0xf744cb86770f86 0x219c1f283e90ce2 0x4b4336853d02a6 0x1d2c13388da8ec3) (w 0x19dc5e88674932f 0x17f408f85a297a3 0x2e122d1c1530ce6 0x17f408f85a3125e)))) (q (q (q (w 0x1d2c335867307ba 0x27cc52645a389d2 0x2f442d183f11342 0x99c3a5899709d2) (w 0x1d84329866d0ce2 0x24d446d45a3825a 0x19f42c186530ce2 0x236e3b0812d0ce6)) (q (w 0x34e24cbc7c911f5 0x1fa5c2c525086e 0xbdc02e8c8918aa 0x27cc372842707c2) (w 0x2f444848b85073a 0x19c433b82d7126a 0x14f42748c630cda 0x4b45ce86790b0e))) (q (q (w 0x27cc5268bd0970b 0x2e141f889a1132e 0x13a45ce86790b0e 0x19b433885a311b6) (w 0x4b43b086730ca6 0x195c13188ea8b47 0x19fc6a1877502a6 0x18cc2e547619692)) (q (w 0x236e4338d408c67 0x1b54203c4071295 0x23ae305868b0bde 0x1a0c35d84070bd1) (w 0x27ac475895d0c0a 0x140c0a980a91306 0x253a203c6f50f62 0x101c35f86d918ca)))))) (q (q (q (q (q (w 0x219c172834f06ba 0xf941f483dd0ec6 0x54c2d188db0ec2 0xb5c43389a885cb) (w 0xb9432d86630a6e 0x1d841f283e907ba 0x45c37842e582a6 0x182c36a85ef0ba2)) (q (w 0x1aec0d585ca880f 0x6ae203895d0c0a 0x101e341895d0d15 0x260c40983450356) (w 0x219c3b187b107d2 0xb9438d876111b6 0x196c4a686628357 0x236c3d887670356))) (q (q (w 0x440a982e50e36 0x54c5de41ab8b46 0x1bc64d285a285cb 0x1d9c34c8b4918e1) (w 0x27b4362476182a6 0x1ee41ee895d0daa 0x182c08f86c491b7 0x236e3dc88db12ba)) (q (w 0x23ae0a98c650af5 0x1aec35a832316f1 0x1ee41ee88db0c0a 0x101e3dc840702a6) (w 0x1d8420382251a95 0x89637881ab07ba 0x2d24351877505c9 0x54c4a644078d32)))) (q (q (q (w 0x1ee45a4857a8de3 0x15ee0a9871b0f32 0x2b5c2e881670105 0x208c0d181a50982) (w 0x2a417b82f505de 0x257434586d902a6 0x182c08f868a8ec3 0x26243b0895d11b7)) (q (w 0x2dfa3b0c71b0f72 0x260403280631496 0x59c09f88c50ffe 0x6942608ad70b96) (w 0x1ad408f88230346 0x1d8430286bf0d06 0x2764054857b0b46 0x272c1f982ef05ea))) (q (q (w 0x8940d587b90846 0x2574331416782a6 0x1ee42bd81670cb6 0x59e0d582250e36) (w 0x1a4a0d2c7b91311 0x1c6c3dc81a512ba 0x236c0d2457b8e1a 0x351c38d87b912ba)) (q (w 0x1e640b384070af6 0x441ee81ab044a 0x221434c41678b46 0x93c29e8bd8834b) (w 0x25ea0b3c5a302ce 0x6ae12383510c8e 0x8962f785370bd1 0x91c0d584f10ee1))))) (q (q (q (q (w 0x2bfa0d5c53d12c6 0x119415983db0886 0x1c2c105813b030a 0xa0413f8af5073e) (w 0x258c0d587390f1a 0x14f42d18167048e 0x6d40d78c828357 0xfcc17782f5127e)) (q (w 0x108c555849b1056 0x6ac12387631212 0x20d20d5c5a302ce 0xd144b1828f1306) (w 0x101e123828f1106 0x20ac14789830ee1 0x6ac4ec84070846 0x59c2d1853d048e))) (q (q (w 0x14f42d1816717c6 0x6ae1d9814882cf 0x8a437489790219 0x2bcc555822989ae) (w 0x2764274853d092a 0x101e0b385a31212 0x4e2221c3711209 0x58c03e806300ca)) (q (w 0x10dc5b98b9f037a 0x2ad45e58a9e837b 0x231c67986ec8af7 0x7cc2bd86850b9a) (w 0x10dc0de8b9f0a4a 0x54c24d80a909d2 0x24245c584070452 0x22ec126824b07ba)))) (q (q (q (w 0xfcc17b82ef09d2 0x59c0d585a30886 0x310445d41bd8a7a 0x14f42118aab0f4e) (w 0x27640b384e90b46 0xbde5b98c988453 0x34dc1b588bb049a 0x1e3c46082090452)) (q (w 0x14f40d581bd0776 0x1bd40b384e90b46 0x2e741238ce68357 0x13a42d1853d0356) (w 0x3a407d41ab82ce 0x2a2c15580c30266 0x6543d386e9039a 0x115c0f483210846))) (q (q (w 0x93c4f9852508a6 0x339c4d083f109d2 0x26844f9852508ae 0xfbc1f6824f121e) (w 0x59c27481ab07e2 0x253a061c53d0b46 0x1b7a074c1530a6e 0x19a20b3c5030a12)) (q (w 0x6560b3866709fa 0x6ae351848b0db1 0x6f64c58b711361 0x139a0f4c1530819) (w 0x54c1ec422982a6 0x10160a9840487b3 0xe1a1c2c1530709 0x54c1c1438782a6))))))))) (q (q (q (q (q (q (q (q (w 0xc060a983008707 0x229a182c1530609 0x54c479440782a6 0xb6e0a982da881b) (w 0x2a2221c1531345 0x54c53340a982a6 0x15ee0a9884c89cf 0x1c422d1c1531695)) (q (w 0x54c466469382a6 0x1c460a98bd48e1b 0x8ea3b0c1531679 0x54c46a423b82a6) (w 0x1be60a986f88fff 0x127a368c1530da1 0x54c289449f82a6 0x161c5ce86da82a7))) (q (q (w 0xecc238859e8a27 0x105419b84970e6a 0x26e44254471866e 0x11c41e1882908ae) (w 0x23e2238c497066e 0x149429584f502ba 0x2ff44148457031e 0x2b433348238786)) (q (w 0x17cc4a386bd0da2 0xe742cf83c708ea 0x1d8c49086b11752 0x1b46238855f1046) (w 0xb5c180805f0151 0x15942b086d70d7a 0x175418f84710d42 0x13da238c6d10692)))) (q (q (q (w 0x16f44e344f7840e 0x11c623885bd91fe 0x15fa368cc1d1261 0xe0a411c4d715e6) (w 0x2b41c2482b8abe 0x104c1e186d0909b 0x13a439b86d0910b 0x13b40ae8bf08e6f)) (q (w 0x115c0c785250a56 0x2212414cbfd1052 0x130216ac47105aa 0xc18544c98992) (w 0xc2e2be8b15123a 0x20a2442c0dd1729 0x2bcc44587630b3e 0x13a41f283e91276))) (q (q (w 0x115c3b148298a7a 0x13a441483b30a4a 0x229e3f082949053 0xb56238882905a9) (w 0x672462c0ad1055 0x59a463c5650ac2 0x6c54648cd973a 0x221c00d82e691ab)) (q (w 0x2edc5e282ad0932 0x109455148878006 0x2edc5e282ad0932 0x2edc2bc8887910e) (w 0x22c46824579978a 0x1b6c11485d491e7 0x1b2418a85f3065e 0xecc1d683bb13e6))))) (q (q (q (q (w 0xab424c8167073a 0x2f145db88870eb2 0xcbc2bc88f2865f 0x2edc5e2888710de) (w 0xc8c20b86c8865f 0x1cc4fd4579863e 0x2d439c80d70532 0x2b32039c20f0776)) (q (w 0x1d5420b48878a7e 0x59c2128bb28eab 0xf42ce4905976e 0x257c088810d012e) (w 0xeec5db89eb016a 0x1672487c167178a 0x1c9c08880bb0172 0x1a8435e8c2d0c1e))) (q (q (w 0x24fe02e8bc5065e 0xa5c2088b21135d 0x1af45a382ff0ec6 0xc9c1d986a10dae) (w 0xcbc3508bb700de 0x59c49f86c9093a 0xbfc36b494d978a 0xdac35e8391052e)) (q (w 0x15e420b841314b2 0x1b241d9894d0baa 0xcbc3508167127e 0xd0c3644579978a) (w 0x2f141ee86bd07c6 0x18c03c434382ce 0x313c2ce804d035a 0xcfc01a84f70172)))) (q (q (q (w 0x187c4d88295069a 0xecc3f0841713d6 0x2f14487832f176e 0x27b4364403582ce) (w 0x127419786a1006a 0x22bc33d43438686 0x313c0c2864f110e 0x1b5c140820d0346)) (q (w 0x183c67e825911f6 0xcbc35085730686 0x2a21a1c1670af2 0xd0c34785731296) (w 0x104a1a1c90f0be6 0x1b2430783b3037a 0xd20dec125022e 0xd0c0de868f093a))) (q (q (w 0x2f145db890f0be6 0x25d4627403582ce 0x17543078cfd1916 0xd436481230232) (w 0x59c1a181bd0d1e 0x2f1448785f3176e 0xd446686da806b 0x22dc23a8c12837b)) (q (w 0xd0e2af839d13e6 0x13de01a89050db5 0x1a8421283431251 0x6f43478125065e) (w 0xd436d8bb7092a 0x243c2f98bc502ce 0x57456e41bd89ee 0x7845ce84f30426)))))) (q (q (q (q (q (w 0x1b241d9892f1202 0x1b6c24a844d037a 0x2f145db890f006a 0xcf4624403582ce) (w 0x6f616b830082cf 0xcbe19883fd0865 0x1bb21a1c36d06c5 0x24b405443fd8242)) (q (w 0x15e61ba841689ef 0x14ac29484571431 0x175654584608b3b 0x29ca2f9c49511b9) (w 0x13cc49748cd88ee 0x251c0c785f291bb 0x157c0a981e8920b 0x54e2b3856f0ae6))) (q (q (w 0x226201ac0350ccd 0x124c44c490f890e 0x6e448189e8927f 0x1c413c80fa9207) (w 0x253e2c08898929b 0x2a24bdc3ed0829 0x11fc44c4981890e 0x2b14008867a9307)) (q (w 0x265e01a88991313 0x5944d1c5510981 0x2cc44b49a98506 0x1f3406949c781aa) (w 0x14c444c4a198826 0x29361f689989497 0x299e02580e301f9 0x1ffe24382650ffd)))) (q (q (q (w 0x144e2c185130dbd 0x2c7a37dc6fb0601 0xc9c1804a738836 0xf74074868a9517) (w 0x2a7e5858316951b 0x2aae05d80b90ea1 0x87a299c5331131 0xf520fbc1f703fe)) (q (w 0xd4c1fa41ff87ba 0xfd60ee855687ab 0x2b360c581910105 0x2c562af855d0989) (w 0x1952239c58d08e5 0x15ec2ff458d815a 0x2d1e18f82fe967b 0xc6403e803b16d5))) (q (q (w 0x19342c58bc28077 0x4045378ca880fb 0xb740244a6f87e2 0x4ec3cb804991d2) (w 0x7dc5cd42dd85fa 0x1fec32a874b175a 0x1a2c34785e305ba 0x125c24e861d0d12)) (q (w 0x21420fbc18105c2 0x1dac02442dd8ff6 0x7dc2c582dd0276 0x23340c68a6f13c6) (w 0xcc03e81850152 0x11645df86ff052a 0x2404294881b08ae 0x15943d4878f0a56))))) (q (q (q (q (w 0x1260d1849705fa 0x212c1f48a450ec5 0x7de24b87b9066e 0x212c4148a1f0ec5) (w 0x14945df807c85bb 0x22a422b861d88ee 0x7dc3f580488ed7 0xc6402e885891d3)) (q (w 0x2a4174874b143f 0x23a4466855b16f6 0x147c4f281a30aca 0x1dac14a84750972) (w 0x206c24b82dd02ba 0x3072024c1f70092 0x12458984bd08ae 0x12624b81f71036))) (q (q (w 0x2ad436385890d09 0x10440a489ae91d3 0x342c47487b10866 0x12447484330822) (w 0x5263ab88e88093 0x1f8e2c587e310a1 0x1a243478bad0ca9 0x159405487e310a3)) (q (w 0x2334126874b03e6 0xb7424b81dd00fa 0x272c27985291182 0x5240fb88dd0846) (w 0x2eb432e47e38092 0x2142522c6c30d92 0x2a4428ca450b16 0x155c29f8a458e96)))) (q (q (q (w 0xb742b2836b14df 0x272c279852903e6 0x5240fb88dd0846 0x1a3c5dc8654956b) (w 0x1b245dc865c9697 0x1d2a5a5cb4b0b16 0x7cc24b8b4b0f26 0x2ad41ca80a70a52)) (q (w 0x237421189cb0fc6 0x5240fb82dd09e6 0x23340dd40498092 0x156c1748a1e83ef) (w 0x116405481bb119a 0x12f425c81a30a3a 0x27cc40d847513ca 0x23a424b83ad0aca))) (q (q (w 0x1f216ec0490766 0x1f8e56f8b7b049a 0x11643f182dd0e95 0x206c23a84b90a3a) (w 0xeb4474849713e6 0x156a16ec0490766 0x14f40a188cd105a 0x12e4228898d0376)) (q (w 0x1d8c14a8475097a 0xeac1d8849712b2 0xb743dc87b1066e 0x161433540498092) (w 0x20fc67741bb8cfa 0x125c19b87631386 0xb763dc87b11096 0x263634785850dbd))))))) (q (q (q (q (q (q (w 0x137e1a7835309be 0x2cf42c2857b0c21 0x212c6a283ed07ba 0x1a3a50fc7b10f72) (w 0x87406f83531276 0x184259ecd450846 0x70c59e85851822 0x87406f8a1f09be)) (q (w 0x35141f283ed0aba 0xfa44b482a50846 0x1ee419b884b0ec6 0x8d226fc7b1092e) (w 0x1e2411a4a1f99da 0x137c0dd8a1f0b0a 0x151c2a8854b0092 0xfa416e8969054e))) (q (q (w 0x1ee419b884b0ec6 0x5f2153c7b1092e 0xb7423b82a7008e 0x1ee43d88337092e) (w 0x1b2425a8606808f 0x12d434742a78b16 0x11643f142dd8bfe 0x1a2250fc4bb09bf)) (q (w 0x1a3a59ec6c30b16 0x1aea5a5c6db0b12 0x22942c486af06a6 0x2a165428968914b) (w 0x2de61538d070bfd 0x2e16362858b0d15 0x1a1434783d50bfd 0x3742b580a887ab)))) (q (q (q (w 0x2c5c1ea858b0c0e 0x14f429481dd00fa 0x287c22c874b0fe6 0x125c2b2855d0976) (w 0x2a6c3a6804917f6 0xccc196829509e6 0x8e419b8b85008e 0xcb414a84f3120e)) (q (w 0x280a2b5c0470666 0x26841534ba99586 0x2c242ad874b07ba 0x2a6c24b8907143e) (w 0xccc196829509e6 0xf744d082dd066e 0x287c584855b0e96 0x125c54d856b120e))) (q (q (w 0x13cc3a6804917f6 0xcdc199832d052a 0x57458942a7808e 0x115c4ca42dd88b2) (w 0x12f42f98b1308ea 0x77403e456b892e 0xc2c2ad4907919a 0x1134259851f0aaa)) (q (w 0x12e2185c56b08ae 0x125c483830b0c3a 0x11c15382dd0092 0x22a422b89b88c3b) (w 0x11c30e884b0ec6 0x19742c586548c3b 0x2656259852a9097 0x156441b88cd00f9))))) (q (q (q (q (w 0x7d410f8b9a9373 0x18a4364865d03f2 0x2ddc32a41f58b16 0x2a442881f50d1e) (w 0x1d2c27a807d0302 0x2cf44dc853f0a52 0x10445fd874d170a 0x264416f82e105d2)) (q (w 0x251c25c891d08b2 0x18743c789951152 0x127424b82a70ad6 0x52402380490aca) (w 0x7cc2b28a44808f 0x606104852c8293 0x7d6364858b0d1d 0x7e63d883c311d1))) (q (q (w 0x82636c85850d15 0x1ee424b82dd120d 0x11c0c181f8854f 0x18761a988c485bb) (w 0x125c02489631239 0x18a63dc833705ba 0x1b7a347c73d0d1d 0xe7434785850e7a)) (q (w 0x1f2c14b8d45008e 0x14fc02480df0f72 0xa52314c6290a7a 0xcdc1de891d02ce) (w 0x1fac5b04167892e 0x241423a829506e6 0x125c48e856b128e 0x12402382dd0c52)))) (q (q (q (w 0x1aa40ec8bf08d1f 0x564602853d09b6 0x113421e8445084a 0x1cf40fa444596c2) (w 0xe7422282971412 0x1d340248bfb092e 0x206c1b483730dca 0x7ec32e4445808e)) (q (w 0x162c2f580a910a2 0x1f8c1eac74b07aa 0x159409f8477162e 0x1d340248bfb05ba) (w 0xf523e5c04706e6 0x1f42ad87e304b6 0x159429384590962 0x15242bf43d597f6))) (q (q (w 0x77403e815d0976 0x7cc2918a6f118b 0x125c2b287cb07aa 0xcb44fc86e50e9a) (w 0x1a3c222881b06e6 0x12402382dd02ce 0x111421188e10c52 0x1a3c40d837306d2)) (q (w 0x11c024862902ce 0x1dbc474416785ba 0x1a3e05681d48c53 0x23a41de862911fd) (w 0xb7402381670f62 0xd4c20e8b1482cf 0x1aec36786d50c53 0x1a2a48ec5890d5e)))))) (q (q (q (q (q (w 0x1a0434186890c52 0xba42a984e3123a 0x27c414a8b4b05d6 0x1ec44748423077a) (w 0x11c024857d092e 0x19aa314c16705ba 0x138c2a9853f1502 0x2d2c1a9841d098a)) (q (w 0x23a42cf82eb1262 0xb442b0855f0aba 0x28b434180490d02 0x247616e804702ce) (w 0x147422c81f70ab5 0xcb423a856b0972 0x28ca0fbc0470092 0x7dc16f80030082))) (q (q (w 0x1a240248629123a 0xb740238167145a 0x33c419b89928ad7 0x15ac48ec7b90f62) (w 0x18a40b382dd0092 0x15ae2b2868b0152 0x59c16e80491239 0x18a40fb491d8c52)) (q (w 0x11c2cf82dd145a 0x31b24c9c167123a 0x131423684e31006 0x10741a986d50152) (w 0x1aec36786d51696 0xbac49889930d5e 0x157c2ae8a2d0b3e 0xb7402485650ac2)))) (q (q (q (w 0x15ac2c4816705a2 0x2312401c91d008e 0x11bc2ad83d50a46 0x7d43e5841d08ce) (w 0xdcc1b483c111c2 0xb442b0855d0e02 0x124474891d0c52 0x59c5168b3d0e9a)) (q (w 0x1b1421182dd008e 0xf06401856b0b16 0xf044c881f705bd 0x247440188e9145a) (w 0xb7402380490c52 0x10451f404982ce 0x11144a3847505be 0x1240b387b911d2))) (q (q (w 0x1ec419b893c8093 0x7de0248047077a 0xf0634185890d75 0x1dba1eac4150091) (w 0x1260fb804905ba 0x59c0248a2d07a9 0x178a023c04705ba 0x1aba024c5f10b12)) (q (w 0x28e20b3c6810b12 0x27cc11e41f7907e 0x11d423785610aba 0x108c3d381f5083a) (w 0x2d8459e8b8503b6 0x1f45df8557054e 0x6dc24b89b908ee 0x10543dc804711d2))))) (q (q (q (q (w 0x2efc2ab82a70a52 0x6dc4dc847700fa 0x10543dc88e9092e 0xce447441db808e) (w 0x23a211ec0470676 0x1eac34042dd8fe6 0xa540fc834487ab 0xb741f283e90fe6)) (q (w 0x76e11e804703b6 0x23a43d8823d11fd 0x11160f9885085bb 0x1ee43a589470a52) (w 0x151c2a280a917d2 0x14f429f80470aca 0x15ae16e823d03b6 0x2efc29482a70ab5))) (q (q (w 0x15f425e81b100fa 0x10443dc81b703b6 0xb74023823d0ad6 0x77c55a837c854f) (w 0xa5429285290616 0x11d42a4854300fa 0x6dc3b582a708ee 0x11c2b584110f72)) (q (w 0x6de16e823d03b6 0x27cc14b873d17f5 0x8f42be847512d2 0x7d43a681b7073a) (w 0xb743dc81db0a7a 0x158c68b88f6854f 0xc62185c96913e6 0x11b416882fb00e2)))) (q (q (q (w 0x2a420e81750616 0xa9c25e8947167a 0x1ee43a58b8503ea 0x11c2b285610aba) (w 0x76c2be853d0a7e 0x26640db82dd047a 0x1c72023c2dd008e 0x1d2c5c280a900ba)) (q (w 0x28b43b181a30632 0x6dc0c1804706ea 0x76c2be853f05ba 0x11e2b28561047a) (w 0xfc4499858b0f09 0x15842ae89f3025a 0xf743a687b9008e 0x1a62038cb8502ea))) (q (q (w 0x6de023867f0b16 0x10742b0855f085d 0xd5c0e484ca83b7 0x11ca0e4c55f0aba) (w 0x724446817902e2 0xa8409485610aba 0x15842af81db050a 0x10740db88e9093a)) (q (w 0x1b042c586868253 0x1124094846682e3 0x27cc17084750972 0x157420e88cf17f6) (w 0x1ee4474839d0ac2 0x27ba094c1b705ae 0x287449d89f3025a 0x4a40fa84e90a7a)))))))) (q (q (q (q (q (q (q (w 0x23a43dc80470e9a 0x4a659e8b850846 0x1ee425c851d09bd 0x13a4535412d91d2) (w 0xe743a688cf03ea 0x5e65fd81b70f72 0x4b40e4c47513e6 0x4a43a5853f0846)) (q (w 0x4a647487b9167a 0x27cc4fb8a090849 0x4a4226894708ea 0x4a647487b9008e) (w 0x1ee43d38c3b11c1 0x149c0f98851025b 0x2a457984950f72 0x76e3a5856511d2))) (q (q (w 0x8f63dc8aa50fc5 0x5e44f9807113dd 0x2cf4579857d0f72 0x159447480a9092a) (w 0x2e6c0fa41798e96 0x1ee43a5817909d2 0x2a45c28495167a 0x5e62b288e90252)) (q (w 0x10742b0855d17dd 0x2e140db874d050b 0x7d44748495167a 0xa8609487b909d2) (w 0x23a425784ad0479 0x1ee426f84c0847b 0x8f40e482a791d2 0x15f43dc81790542)))) (q (q (q (w 0x4a424a8b3d15e6 0x27c45bc417991d2 0x1d3403882d717f6 0xa541ee83f10e96) (w 0x14741648553054e 0x2bcc0db87b90982 0x2a45c28495167a 0x11bc2d8856511d2)) (q (w 0x1c6094857d02f2 0x23a4257823d03b5 0x157c2ae87ee8393 0x7d420e874b1096) (w 0x162c2e641db967a 0x212a11ec05f17ea 0x159405485610b42 0x125459e80710346))) (q (q (w 0x2fea150c8e90252 0xb8c03089f30606 0x71410f817705c2 0x13142638289010a) (w 0x6dc24e855f0aba 0x2cf40fa841d02e2 0x1594054816f0256 0x221c03e81551096)) (q (w 0x13a40ed82a102d6 0x23a424a8b8509c6 0x5e403881c909ea 0x8f2030c7b90252) (w 0x2e12038c1b7008e 0x2160db8565115e 0x1d32094c7fd1679 0xc7c0db8561037a))))) (q (q (q (q (w 0x4a2095c061170a 0x6dc1ce84ab119e 0x11c3a683ad17f6 0xda41b988e103ea) (w 0x1ee4474806102da 0x16c42168b3c8253 0xe0414b8129053a 0x157c47081f506a6)) (q (w 0xeb45fd8373073a 0x5b41b4874d0f72 0x1860db88e900c2 0x1842128a090845) (w 0x2a4474812b00e2 0x167c10440618aca 0x167c6a1412980c2 0x2632095c061008e))) (q (q (w 0x167c369415588e2 0x5be03086890b0a 0xf520b8c1c71811 0x32d41804177919e) (w 0xc020bcc5610b0a 0x351416b817917ea 0x15841de812b0252 0xd2419e831f008e)) (q (w 0x4ae03085650152 0x4ac030840f13b5 0x5e62c685e28257 0x16142fa80ad0cd1) (w 0x24f403041c582f2 0x80c44d41c98256 0x80e11f87e483b7 0xa5444182c913ed)))) (q (q (q (w 0x8241f484148413 0x15f40e48061008e 0x5dc0b7421f8256 0x87c4ac828f0762) (w 0xe742be84251a8a 0x1840aa81c90256 0x35120bbc0471a86 0x220c0b783d5119e)) (q (w 0x11c6a18061073a 0x87e1f4879e82df 0x8f633485850ca9 0x5bc21284950411) (w 0x7240238177043e 0x23fa0aac06102aa 0x55603081550256 0x5be030812b0829))) (q (q (w 0x5de36985850d11 0x12540fb830f0411 0x72409585610aba 0x4a46a282d70a7a) (w 0xb546a1816f07d2 0x11c03081550986 0xa740e283848253 0xf141ea812902ee)) (q (w 0x350c0b7876310ce 0x157c0aa84c305aa 0x4a6030839d008e 0x14f4498830f13e1) (w 0xfa41d985610aba 0x7e43d883bd052a 0x1b3a095c0610252 0xe7441541558b12)))))) (q (q (q (q (q (w 0xb5c0958b4b06a6 0x1843d883b302ce 0x554344412b8252 0x19942c4817882ab) (w 0xecc0b3812b015a 0x1843d883c70092 0x296420a40498252 0x4ae21b842280c3)) (q (w 0x12609480490781 0x11c33f85890d3d 0x1242c486d482df 0x1a2a0bbc12902de) (w 0x5dc094816f0092 0x4a61f684128093 0xc9c0bbc2ff0d15 0xd144d785c5052e))) (q (q (w 0x11c3b183e50186 0x1a0c34688e90092 0x71647480490826 0x72634183531519) (w 0x104a0fbc4e30861 0x59c47480490392 0x23a20e4cb4b038a 0x5da0fcc0490826)) (q (w 0xc9c34180471422 0x250a0bbc68d0b8a 0x114c3b1829f124a 0x14f43d784e902ee) (w 0x23a43d880490392 0xd144e04177838a 0x7260e38226838b 0x12447481c502ed)))) (q (q (q (w 0x82602f830082ef 0xbfc36a421f85ae 0xa260bb85890782 0x34a150c0e90da9) (w 0x229415042a7814a 0x55422987af1696 0xf743d88289053a 0x59c0fc83c10ec6)) (q (w 0x5dc2c4804911d2 0x106c21781548513 0x1ebc4f8844908a6 0x1ec42b0855f0a7a) (w 0x7e402483e50ec6 0xb5c16d42a191d2 0x16241e083dd0daa 0xa845a588a502ee))) (q (q (w 0xb5c1fd417783f2 0x58c00b80308543 0x1ebc29582cf033e 0xa5c14e815508a6) (w 0xa2418f873302ee 0x1d8c3d88049038a 0x5e0b388e903f2 0x5c06189e111fd)) (q (w 0x1ec447481f90ec6 0x152c2644017808e 0x212c53f8b3c8063 0x162c2b2855f0bd6) (w 0x2434053874702ab 0x124023895f072a 0x15fc24a85650152 0x16f41ea4167802e))))) (q (q (q (q (w 0xd3c2bf816717f6 0x1a220b3c01706a6 0x157c3458963086a 0xa5c2b280a90ac2) (w 0x19540bbc0490722 0xd3c00b81670d02 0x2c8c292416786a6 0x24a45d541f9925e)) (q (w 0x150c4e1890d089a 0xe442be804703f2 0x76c5dc42898092 0x29c144823d0376) (w 0x37c212895f072a 0x5c02481670a7e 0x59e1a984c3069e 0xc20ddc7471381))) (q (q (w 0x1ea44458b010a3e 0xc627984f50092 0x153c4868a69128d 0x5da11ec1f90a8a) (w 0x8f40aac9b102aa 0x130c2b285450152 0x7e4018884b014e 0x1241ca895f008e)) (q (w 0x29c261815482ef 0x7e4018884b072a 0x15940548049008e 0x1aa40b687ea8063) (w 0x24344a389011592 0x13cc4af85590062 0x5dc024804703f2 0x14f427488228063)))) (q (q (q (w 0x6ea0aac2d503ea 0x1ee40bbc0170092 0x5c1a7816702aa 0x59c0bb874c82cf) (w 0x5de22280a882cf 0x1ebc2b284950a56 0x29a20fcc7b90092 0x1d2a11ec4b91386)) (q (w 0x153c11e81f9030e 0x26429289af0a8a 0x16fc1af83630012 0x1ee402487af06d6) (w 0x255c0fc874a847b 0x15f42a984f306c6 0x8f43dc80490f5e 0x62c0b685ac83f3))) (q (q (w 0x1242a9855909e6 0x22bc0b680708513 0x14943a58b8509e6 0x68c05482890a7e) (w 0x8f40fc84b90976 0x1ee400b80490aca 0x8f615b835e83f3 0x8f414981770b39)) (q (w 0x11c2b2853f0e96 0x7e422684570092 0x5de3dc8931002e 0x154a144c4f30479) (w 0x11c498828902ee 0x7e422684570092 0x8f20bbc7b9002e 0x2bcc48342898a7a))))))) (q (q (q (w 0x1e3c0618b0913e2 0xa541778289047a 0x1164226817706d6 0x12402381f908ae) (w 0x1e3a0bbc7b9002e 0x4b63dc8049025a 0x280409689a703e9 0x2cf421184f306d6)) (q (w 0x1164226829500fa 0x5c2b0855d08ae 0x4b65c282d70f72 0x1243d7828503e9) (w 0xaa41af41f58f72 0x237424a843d052a 0x1ebc21281f5167a 0x11dc23a8b85025a))) (q (q (w 0x5c024817708de 0x258a096c74d0f72 0x920bbc92f0a86 0x14ac0ae8495084a) (w 0x130c0bb8ac9089a 0x1ee4096815502ef 0x2c320fac0170092 0x1f414e818b16a6)) (q (w 0xc42ac883717f6 0x2cf45c2841d0ac2 0x1ee4096815503ea 0x10a45fd41f9802e) (w 0x15f425c84491646 0x1074024804703f2 0x5540fa8b3d170a 0x7e600b87b9025a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12416393279),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1531967),(11,131954281291855),(18,1071984270166999208),(24,5071218967898970188737292761309299),(26,16241320050),(29,4827800332119499195876286886166664),(35,13893107841),(36,14564196481),(44,138004884422849),(45,62871669594184056575180936),(48,123709823811729),(56,8265006115323828887567),(57,9187559530828378996889),(58,114910240563337),(62,8265006135117924860033),(66,67706930029140328996790286),(78,869294244422115472),(84,507950),(85,132504104689837),(97,133605495595214),(98,8117544759873340907660),(100,65591900248762061748813964),(111,14362820694),(115,7896048723000072126550),(116,481935743771099215),(124,8154433764214355206280),(132,84672664182919),(148,15101264029),(149,16040927459),(150,1008922327893680207),(151,91819019944070),(152,94018043199622),(153,98416089710726),(154,124804368777350),(155,4888650045273050160951217225130016),(156,92918531571846),(157,95117554827398),(158,99515601338502),(162,9187564047073665196177),(164,73148498597870853594488961),(165,1121531012490952889),(168,11275657350),(169,299617459219596615550576746528),(170,9187564031679159869554),(179,105561773989967),(182,132505379938449),(183,131954281291854),(184,36876480659243698424832029),(185,619043773083218630849585438749),(187,1121528813870317683),(188,864774697177841687),(190,11544125578),(191,12483649674),(192,9187577554574280925337),(193,132505715466441),(195,1126002723126460554),(202,16644980855),(204,136355683942519),(207,1089998668676251814),(210,8265069192108703334433),(213,136353267253359),(219,123158188269646),(221,16175079640),(222,4058765631409378418702),(226,15101264017),(228,4501523500381562552346),(231,102266662445202),(232,133053390684339),(233,133052988022930),(234,517963990832963606),(237,136352327991353),(244,576514084523606048),(250,1040454672110854223),(251,9039422560108445917239),(252,584375406506102155705257566287),(255,995362593965752394),(257,4243043903368260198426),(260,4058644027621966733329),(267,1080966725309087856),(268,137451571470490),(269,136351858401432),(271,33249408052505628006277137),(272,549472143847866410),(273,38690090848697359412887599),(274,10201554968),(275,549471593488007194),(276,508960090112598033),(278,648561780674912271),(285,576523981403512891),(304,4722659249834732945440),(307,12886425663),(308,1523775),(311,136904298954956),(312,74959009202801906993725487),(323,616567892008685805612539707424),(325,15906513073),(326,1121523315976560841),(332,1080970025790406800),(333,1126034063369142476),(335,9224493565118152016072),(336,4243233072696968011855),(339,534854176681254366302696521864),(341,968386083560824967),(352,1117024664419311718),(358,72846488431829688402452620),(361,828755250638954631),(362,1121528813466951794),(364,106115422945461),(370,4501550554418611232830),(371,8781582535822331199626),(379,1121529909959033000),(384,495439944778072078),(385,463918595744325646),(386,495439394686681102),(387,123709488226508),(388,8818557095911009960143),(390,1094498969097773234),(392,4243233079294842822703),(394,8892402616801443791046),(400,1099010263091732652),(407,75264487721597473333584079),(410,116562259992721),(415,1013428127685329041),(417,134706416476306),(418,123709555286161),(421,1008923428546789520),(424,1126034063368880300),(426,123709622419609),(435,66498742345067553988214924),(442,8892402621749917253808),(449,531473140380483606),(451,531472590289027094),(463,11879637135),(465,7895909108658951888924),(467,44131105699797613446176793),(487,4169428079254035374094),(488,85769893765148),(489,20273120544812656402614583542491201563),(491,131954348875957),(492,549489738181591066),(493,118211594018951),(495,619045284278066755054643683514),(496,62266542601589535667847226),(506,1126034062026678453),(507,510089329938044392780948045871),(508,4501537040870077489214),(510,4722659247634904195089),(511,1126032963924402349),(513,74962256325246109492125894),(514,576514084792107088),(515,436899747295928352),(516,7932942210597533524001),(517,576514084792041504),(518,4722915982503162921015),(527,923333041904107668),(528,544971292731129894),(529,1884387),(530,1982691),(531,508960089509019662),(533,136905641001160),(536,4280162589091381600311),(537,123709286916303),(545,4722911481653858361406),(549,136904298954897),(558,616567590146598210915469172888),(564,36876480744838482845556778),(572,16711950481),(591,21270122678718304475071195484671901728),(592,1949819),(594,4722875449006535335984),(595,4722875446807511826479),(596,71333560143779537324466315),(602,4243165518152532975645),(626,4058639516323945988113),(627,4722897968104921849903),(635,508942496181977120),(649,1089977221353717857),(650,118211191816345),(652,4464643554371925901368),(664,1982587),(665,4722897970854976249918),(668,105565599522880),(689,1035947225669755014),(696,12550545547),(698,127007553347719),(700,8892402623949208944816),(701,414381199000559645),(711,71939572733228475556675718),(712,123708548259985),(713,7895909072372920229905),(714,38690090632502035968614432),(715,995412625906122888),(716,1035908187906162790),(717,10336018579),(719,136904298930380),(720,33249260347934903160397866),(721,544988887132012576),(722,72846562326917117336223944),(723,1080944184179867760),(724,702641815480746012),(725,1085497268072161446),(727,86321730314382),(729,136904298963161),(730,4464621008333423632416),(731,1116972981198831736),(733,702640711069343769),(735,133055739748507),(746,8855486620552029077654),(749,684627416971264024),(761,1121528813870252208),(763,80273610948714),(777,7600761173242425229377),(778,136903694680245),(779,6789199049178161004692),(780,842253403660337206),(781,837749804301860922),(782,38992100843584694522404889),(783,136903694753961),(784,927821796849270862),(785,806210858115325990),(786,1204366),(787,837749804301860987),(789,1008886590141939808),(790,16711950543),(791,4464621029226963206169),(792,436896997308817433),(793,43525794023552192283533344),(794,3948067152569081397327),(796,1121523315305357481),(798,75264672261105151725215952),(801,12953542840),(803,1126034063368880305),(804,1126029662168252597),(805,1121523863249158325),(806,864790096045736000),(808,1117024664621359281),(815,136904768495797),(823,9150593984536695742522),(839,4243161012903638130713),(841,7600554004360494235662),(852,1121528813870096557),(853,15436791927),(872,9187573055922724569288),(880,1008885488952279089),(881,1080969473349263407),(882,14832836817),(883,113809789468807),(884,619045284278066755054710816920),(885,16108011631),(886,4722659247634904252433),(887,131948845293658),(888,4722897968105995853886),(889,119311441690777),(890,1572927),(891,576525630872182843),(892,4722915986902954598462),(893,58032498107127562383130638),(894,74962330121229603585056975),(895,8781623074816718921863),(897,8781627576767011668110),(898,972895730300936330),(899,1080949679992873053),(900,10268819591),(901,869297544836251801),(902,1523758),(903,12483256427),(904,414381198463688730),(905,14430101639),(906,12952510513),(907,16643973207),(908,16644751479),(909,16644882551),(911,7637848342013284106256),(912,1094477525801844870),(913,118211527385238),(914,36574359983911165934223398),(915,10537255051),(916,102266997989522),(917,134156459008138),(918,1040449725315334286),(919,1126036812349456562),(920,106115355795602),(921,123709018415257),(922,132506252411087),(923,9187573055922724602068),(924,14429659278),(925,14429667481),(926,517963990832963654),(927,84672663699510),(928,963850593868234838),(929,968384431072116872),(930,132504104665257),(932,990898031430893708),(933,1008911882130563130),(934,123158188269658),(935,65289816381322892860866696),(936,864771402066083904),(937,837755852756664378),(938,1089994819714613463),(939,15101264079),(940,1040449725382910154),(941,1007670),(942,13825335350),(943,15101190297),(944,576525630670594095),(945,15101305032),(946,137453719003309),(947,16107815023),(948,8781582536372087013514),(950,1080977169931051089),(952,1116998823077904536),(953,57126467636042162480873497),(954,136353267245134),(955,80273610948662),(956,69520835262927376312942639),(957,1121530459983323305),(958,1117015865775882297),(959,13892821131),(960,13893066891),(961,123705326420022),(963,963869287847886934),(964,864793943195304000),(965,123709622001783),(966,12550611091),(967,136905506881720),(968,126457662529583),(969,1949883),(970,9224241334399545000109),(971,864771402401169472),(972,15436726383),(973,102814740168794),(974,12885426239),(976,136352327721024),(977,136354475204704),(978,4722875425365692899360),(979,136905506963634),(982,132506252452049),(983,136905507012824),(985,8301989706254349369408),(986,9187528005075795230806),(987,136355549806721),(988,136354475802753),(989,136354475286582),(990,12953518253),(991,132504104575133),(992,16174817453),(993,1523835),(994,927847083804196911),(995,113262583472192),(996,14429921343),(998,121508115734677),(999,1117019166458519654),(1000,1126026914797846614),(1001,74962293218737005958398120),(1002,1085498366644265136),(1003,1966191),(1004,136353335009399),(1005,123152752181295),(1006,15033294944),(1007,1040445877024571527),(1008,15101264077),(1010,517946946456313882),(1011,136352328261805),(1012,102265051635847),(1014,126449877377063),(1016,1008908577555210283),(1017,16779190479),(1018,1126002723596443802),(1019,3947882487389488463886),(1020,38689795687284129889910801),(1021,14429937811),(1023,549504033309073455),(1024,86322065752118),(1026,136902151110825),(1027,1116998267818156087),(1028,4464503913093844484121),(1029,1126020866880536749),(1030,62871522186868501603516555),(1031,6973445756352803045408),(1032,4888650045273050160951217225138208),(1033,1116998270905163831),(1034,1116994970223206443),(1035,35667111987164711735386134),(1036,4722911482202070376473),(1037,132505379938511),(1038,702645114417717281),(1039,15436013655),(1040,13892763783),(1042,35667111987164711735410735),(1043,38688024583653332080656413),(1044,1121529914053107933),(1046,1117027414004408500),(1047,463901001410535438),(1048,292188609098676389906676637721),(1049,121510196510920),(1050,9150666030585996312720),(1051,137454792966325),(1052,9224489062619110146260),(1053,132505044328583),(1054,1099011912359174291),(1055,1085497268072218825),(1056,6604465837232668205094),(1057,6973445756352802979872),(1058,118207634554904),(1059,1040455773166624934),(1060,9150675061424751337652),(1062,4353827965996116664345),(1063,5071065444290491484731816502820896),(1065,1126034062026743995),(1066,8744553898448700424272),(1067,131951059542065),(1068,1035860353109843982),(1069,1040455773166624902),(1070,12013715603),(1071,113259899117592),(1072,74962293218737005958660296),(1073,8966131047950527881366),(1074,16643973226),(1075,123709890961623),(1076,4722915988552020377655),(1077,1013428127551529110),(1078,75264635363109005894017224),(1079,1040449725315760270),(1080,38690090871222506590363704),(1081,132506252443863),(1082,11476779147),(1083,134704738697416),(1084,15101255888),(1085,1126003273486450845),(1086,121510599164104),(1087,8781618566815152193671),(1088,1085485721589465289),(1089,123709622509772),(1090,4501415414540529909789),(1091,1089973926241869994),(1092,1013431426354913487),(1093,132506252378321),(1095,10335953035),(1096,5071204103247183447985966744797240),(1097,8117436682278578323596),(1098,12953493680),(1099,557138306461838821665126088838),(1100,576527830432464958),(1102,7121294478553769984138),(1103,7969961800084342595720),(1104,15101296841),(1105,9224489062619110146265),(1107,123709555376328),(1108,1121528814205788361),(1109,4538191809097368862745),(1110,74960263297668294092652576),(1111,32341680539510592244146190),(1112,118761685377159),(1113,1035951066040360999),(1114,119310837670039),(1115,4722803380417381130272),(1116,13892763787),(1117,9224471038323385139356),(1118,75264635291046463315312792),(1119,13892796561),(1120,136905573990569),(1121,16107135088),(1123,580990743364321294),(1124,123709823754385),(1125,1126034063167815853),(1126,1085498366040187053),(1127,4243215057748501389391),(1128,9187577551823958278313),(1129,4464404833902378024992),(1130,133055336538247),(1131,8892402629997260972201),(1132,98968060395688),(1133,864776897476436001),(1134,1121528813870317781),(1135,9150675063077240275156),(1136,134156727894226),(1137,134156727976156),(1138,1121529913046163637),(1139,1040449725517127830),(1141,9150161587290858438718),(1142,1071971074416623761),(1143,13892763793),(1144,508966138500882511),(1145,8523368657784717566090),(1146,86321730297995),(1148,1089970077414260850),(1149,12953518237),(1150,302092130261716851470801526863),(1151,16711950544),(1152,1121528813870317752),(1153,72844901764127625510502540),(1154,1121528813870252205),(1156,1990894),(1157,1040450275608019079),(1158,8486475169637500305608),(1159,4722915986902954262575),(1160,1071971074416656519),(1161,121510196502728),(1162,74962293209714411527741616),(1163,128106058088617),(1164,118757524668551),(1165,2914864813214439653390),(1167,4169450602749730758703),(1168,1121520017039089872),(1169,14429593735),(1170,130307229155533),(1171,1035907082286850064),(1172,9187550532427432263849),(1173,1126034063435989165),(1174,508942495779250208),(1175,1121530463808970968),(1176,136905507045596),(1178,12482764855),(1179,1094506665947603148),(1180,133606502310101),(1181,9224471048769685340372),(1183,4722915986900672561199),(1184,1085498367919128681),(1185,1099011915580711112),(1186,1040450275608510671),(1187,1121528814205984976),(1188,1228939),(1189,4169256924873861890073),(1190,477900774514168514617399189647),(1191,4501550554418812665918),(1192,117658080182418),(1193,4722803379867624931353),(1194,9224214311702067773611),(1196,74962293218733706215817416),(1197,1126033512673747122),(1198,4722897966455654572094),(1199,118761685926041),(1200,128106058154153),(1201,16779190503),(1202,9224466514378899931270),(1203,1040453024387563727),(1204,1071971074416672966),(1205,16779108559),(1206,94018781454477),(1207,119311374598343),(1208,129757137608891),(1209,120956816359563),(1210,106114483200145),(1211,105563317329944),(1212,14564352151),(1213,15101198493),(1214,8117522241875204046988),(1215,123708816728209),(1216,7584211006),(1217,1076430687873974334),(1218,810742502202146832),(1219,71939609680763667063554182),(1220,16241279039),(1221,123709890822301),(1223,74960484942359143194820670),(1227,1089941486756053102),(1228,132506252443793),(1229,869298094726283417),(1230,1126034062026694813),(1231,1103488024195801264),(1232,14832697501),(1233,8892375600151548895408),(1234,133606837903547),(1236,72845935029516825448022185),(1237,98967590625448),(1238,12953452701),(1239,1089989871509602502),(1240,1089998117913944265),(1241,8892402627248079315142),(1242,1040449725315375251),(1243,118210050629785),(1245,132504104698001),(1246,132504104444049),(1247,98967590600758),(1249,1085498367919333575),(1250,1085498367919333552),(1251,68010047175517434285293712),(1252,126458870554720),(1253,133605831139541),(1254,8264974609920868843616),(1255,1126033512270889141),(1256,136903694655641),(1257,508960090113040416),(1258,6825871803763126665248),(1259,9224462010780346433682),(1260,123160135016604),(1261,132506252443860),(1262,11879669915),(1263,9224218816401005486251),(1264,133055337078985),(1265,65289816507438526236926088),(1266,9187564043225576104141),(1267,1035926881885814886),(1268,132504104665233),(1269,127008090284167),(1270,508960090381475872),(1271,1126034063436251341),(1273,136903762043084),(1274,1126033513344630965),(1276,136903761952921),(1277,136902151110809),(1278,1121523865061171353),(1279,75264192600716640591208649),(1281,9224462011331243311274),(1282,1121523865061040297),(1283,1126029664315941052),(1284,16309428455),(1285,8966158069548157419667),(1286,5030634338627948937990485013037224),(1287,909366),(1288,8486466157489234174016),(1289,1071971074416656523),(1290,8892393620597372199057),(1291,1044962122311327951),(1292,68010047157495888950247560),(1293,6936754980772325261457),(1296,1085481323207377038),(1297,11275657359),(1298,119311374639250),(1299,106115422847129),(1300,16107036726),(1301,136902151209113),(1302,121510599155912),(1303,106115422691473),(1304,9224493566767822201045),(1306,133605160050835),(1307,102266997989527),(1309,16309428431),(1310,1117015867454570701),(1311,13624262795),(1312,130855776862347),(1313,9150634522432981614804),(1315,103916332540050),(1316,1085497268072095913),(1317,1089941486487584830),(1318,132506251927697),(1319,133055471313042),(1320,1040450275608486035),(1321,129757137567931),(1322,12550643854),(1323,1035947225669755031),(1324,123709286916241),(1325,102814740168758),(1326,123709823770769),(1327,106114684625049),(1328,106114214731921),(1329,106115490029721),(1330,106115020071065),(1331,990878239617589387),(1332,1126029663242092732),(1334,8892199930625599651856),(1336,9224218816401005445275),(1337,1022375945392742442),(1338,481935743771074586),(1339,869296444452053046),(1340,136903694917816),(1341,134706416214162),(1342,7969898747490334834833),(1344,36876296263881447094837295),(1345,14429569159),(1346,71939609676263915861434572),(1347,6530642832140206948390),(1348,38688024583653881769361433),(1349,4169459600053044912142),(1351,8265109701964690702432),(1352,9224457520926627954845),(1353,98416425255046),(1354,9224466535823135162514),(1355,3800385093794521276433),(1356,11544125594),(1358,12550643862),(1359,8154397743114857177230),(1360,1071983720074961031),(1361,1071983720075411590),(1363,1071974922707345558),(1364,117657945956491),(1365,968379483135492160),(1366,14362271834),(1367,9187564047074940698790),(1368,8781695141208057585831),(1369,1013431426690441373),(1371,299617156619161784526542594073),(1372,837768498281513018),(1373,53332555513885),(1374,98967590600794),(1375,106115422945456),(1376,50033081278518),(1377,1126002723596443818),(1378,516155),(1379,6936818043812565958802),(1380,1121528814205984944),(1381,38690090857708407696777278),(1382,936852637952909448),(1383,121510397894802),(1384,47152829808888300381601824),(1385,1008891537675518010),(1386,702645111263445025),(1387,74962293209714411527602344),(1388,9150593952648576835612),(1389,4722659249284775673885),(1390,8892402627797768110256),(1391,136905036882101),(1392,14429692051),(1393,1013422628717961364),(1394,846763051541749900),(1395,73450730012249808406995078),(1396,1121502422503882887),(1397,12953542832),(1398,11879669898),(1399,75566792796825545541370002),(1400,436899747295928345),(1401,16175194339),(1402,137451571470475),(1403,6936818046562083356826),(1404,846779545826812051),(1405,14362001471),(1406,6936818043812565958807),(1407,106115422896298),(1408,1085491220020134100),(1409,1121526065158389941),(1410,9187577554575019221164),(1411,123153557487707),(1412,136905507045564),(1413,14832722075),(1415,1126034062026645661),(1416,1117024664621359272),(1417,1085495067505451184),(1419,1099008064873668765),(1420,1117024664621293736),(1421,963820353808359499),(1422,1117015867252736089),(1423,481939042305957930),(1424,1080981022584717456),(1425,8597218685024632193230),(1426,126456320352314),(1427,132506252288153),(1428,1121502422503882858),(1429,117660629778495),(1430,1085473625149415478),(1431,1080977166776803382),(1432,918845935957803149),(1433,67704015330998237478125615),(1434,869293696008462390),(1435,1013430877001801935),(1436,123709488234700),(1437,133054732394574),(1438,1035951072483483750),(1439,13825335343),(1440,436884901942657053),(1441,84122774093878),(1442,10268844167),(1443,941311152100073542),(1444,13825433678),(1446,10335936647),(1447,1126032412759253165),(1448,1013428676367556761),(1450,131955220668463),(1451,128108205834441),(1452,4353895520541424107599),(1453,1126033512673271955),(1454,7084252339176946802713),(1455,936828446616674440),(1456,1121530463808970936),(1457,1116971876787626000),(1458,8265069165717538734161),(1459,1116991675178483832),(1460,9150688575523980214422),(1461,130302598029450),(1462,1126032412759138461),(1463,9224489062619445428397),(1464,1013431426757615773),(1465,124806650757288),(1466,98967590600871),(1469,134156257820859),(1470,995413729243398294),(1471,842257802512646278),(1472,102816485359770),(1473,10201063448),(1474,123158188269674),(1475,136904298914000),(1476,810742502202212376),(1477,134156727574675),(1478,98967590600810),(1479,614061785537713993934566711328),(1480,927840490828922958),(1481,1035941169227751463),(1482,549472143847800858),(1483,15435948079),(1484,481917598943272974),(1485,4243237584543737667631),(1486,16712081601),(1487,136905507012792),(1488,486447588594638895),(1489,1008919573410086987),(1490,63),(1491,136905372475561),(1492,9224462011331243352234),(1493,1085495069049110696),(1494,4243215040154167599151),(1495,8929151952371149299727),(1496,134156257861819),(1497,1121528813870399656),(1498,12483256435),(1499,16242229367),(1500,517946396499173398),(1501,102258205646891),(1504,8264843986837359870045),(1505,1008905284121591904),(1506,133055269232695),(1507,47153494062834282639663137),(1508,54408008319310177917214753),(1509,702645114417979425),(1510,1008911879848673313),(1511,9187406391946964574286),(1513,106115489964177),(1515,7895913608963064643670),(1516,137451571470493),(1517,117655999504470),(1518,113812004118673),(1519,10537345171),(1520,10537279627),(1521,137451907014813),(1522,648567828726947869),(1523,1080990361922691111),(1525,123709554925713),(1526,123705595469969),(1529,86321931640974),(1530,7600923328665922953231),(1531,1013429227197423769),(1532,12685099187),(1533,1008923977161121878),(1535,136905372737756),(1536,123709823328401),(1537,1117024662808698958),(1538,136905506914492),(1539,136905372737757),(1541,134703127953589),(1542,1099002018902016177),(1543,136902151209141),(1546,117655193960495),(1547,8892402629997260775591),(1548,136349911801884),(1549,136351925076011),(1551,4501523500931586908202),(1552,116010960453811),(1553,123153557487675),(1555,864776900026572833),(1556,1117005962520567865),(1557,136904298856605),(1558,4169401059855294529565),(1559,810742502202245148),(1560,1126033512271093948),(1561,1121530463137374361),(1562,1080962878159519856),(1564,707150363447312490),(1566,9224471048769685110969),(1567,12885909568),(1569,8265069192107898028065),(1570,1121529913448792245),(1571,864776896872423488),(1573,1085498367650832557),(1574,98967926169768),(1576,15436013683),(1577,355820107844632593),(1578,58337533795946528882434106),(1579,106110926061674),(1580,864776896872398881),(1581,113262180917326),(1582,124807523311784),(1583,16643973210),(1584,1116998823144915064),(1585,1126034063368921269),(1586,16644006008),(1587,15436046438),(1588,9224466535821725835442),(1589,12483256374),(1590,1080966172666880043),(1591,12953493657),(1593,136355549028458),(1594,106115422855313),(1595,132504104665261),(1596,8855301930079440609313),(1597,102264782938136),(1598,136355548946544),(1599,126454038716440),(1600,1008911879848984609),(1601,869297544500707496),(1602,7895891089862395871265),(1603,54408008319310178454085665),(1604,12953428113),(1605,136902151053457),(1607,7600761203479598972961),(1608,8855139800492855271457),(1609,1126003273486385309),(1610,56826155056903920744022156),(1611,869295894763380881),(1613,131953878589552),(1614,136355684073591),(1615,9039994594235594236111),(1616,1040450275608486038),(1617,5030639292806548086613194419929238),(1618,8523373161384681005198),(1619,1080994214576455824),(1621,8855401009271242760281),(1622,13624287371),(1624,53198934853679317580349574),(1625,10537320587),(1626,9150512881256066572303),(1627,544971292731113504),(1628,74962330125720556278251693),(1629,1117015866715676750),(1630,837748703783444496),(1631,102264246067216),(1632,8264848490437457002592),(1633,113259765170310),(1634,123709018439833),(1635,1085491220020142233),(1636,132506252443801),(1637,9150675055377772871837),(1638,1116958684795871261),(1639,123157785567328),(1640,3948017612972643278877),(1641,137454054547613),(1642,132506252402888),(1643,4169428084752130891790),(1644,7084198295981418356761),(1645,7084387477404552478753),(1646,12550586515),(1647,113809789468817),(1648,16778748061),(1649,7084391982655930638369),(1650,102814740168732),(1651,1126034063368921276),(1652,1126033511935549618),(1653,7674750842310646415500),(1654,1116995522328051832),(1656,74962293218733705880248520),(1657,1008889889078911009),(1658,47153494035810483368894497),(1659,864770299802632225),(1660,1008885488482263073),(1661,9150670554527931424966),(1662,136902151151773),(1663,8781587041621317828747),(1664,8892366595151921602767),(1665,702645110793838625),(1666,8523368657784717525126),(1667,414381198463688733),(1668,8966158070098450620623),(1670,851247403742150698),(1671,3947959048583220944913),(1672,9150593965844059193473),(1673,576514084792107040),(1674,1117015861547720747),(1676,13892788359),(1677,58033752485730072190738479),(1678,13825335386),(1679,576527830432464955),(1680,1035941176878686272),(1681,8265069139327850340378),(1682,132504104640657),(1683,15436013658),(1684,4169428061659701846030),(1685,657605269786771562),(1687,707145415577878634),(1688,123709555286215),(1689,126457662595150),(1690,15436013674),(1693,131956831346800),(1694,79172823998480),(1695,106115490029747),(1700,614090803299569466091246313504),(1702,136355549028442),(1704,136354475286618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c8c11ec63517f5 0x11e59e8049008e 0x2a40a280710109 0x14940d1807d09e6) (w 0x1d2c02384bb1606 0x1242b2857d0a7e 0x11e18f87b9002e 0x11c018c0310479)) (q (w 0x2cf43a681f9063e 0x4b40aa81f5170a 0x1d32023c0170f72 0x7d45c28b3d0062) (w 0x5c3dc812d02aa 0x14fc0a4852a8063 0x1302038c7b90092 0x1c4018831f140a))) (q (q (w 0x7d4024804708b2 0x1ee409681550986 0x2e1416b81ff002e 0xc63a681670aba) (w 0xc423788fd1709 0x4b40aa81f5167a 0x15842ae87b90e9a 0x222c4a34031802e)) (q (w 0x5c0dd8030808f 0x109449440178092 0xc622c87af092a 0x2c5c2be84f30289) (w 0xc02038c47716da 0x2374023407d863e 0x7cc5d680a8808f 0x6dc0dd816e810b)))) (q (q (q (w 0x18fa00bc049002e 0x11c2e38c430dda 0x19fc5c88477028a 0xc424a88dd002e) (w 0x24040f9892f09ea 0x11d41468294808f 0x206c482894716e6 0x237401884f5008e)) (q (w 0x5c44c4047925e 0x4b628588988093 0x1a1433988270c0d 0x1bd40544145802e) (w 0x14bc5cb80488293 0x14f45db853f04ce 0x55602381490fe6 0x22620b3c2651131))) (q (q (w 0x73a0b7c52f0f32 0x2f3c04c892b049a 0x1ba426b84d913a2 0x98c0b7878f09d2) (w 0x55432b8d330cfe 0x22620b7c017008e 0x195c699867f04c6 0x1e6400b804702aa)) (q (w 0x2cea0dbc04702aa 0x5540db842302de 0x2b0c2944047808e 0x30a433f415589ea) (w 0x6de126880a82df 0x12f20fac4851515 0x22620fcc33b092e 0x164c34041ff8e32))))) (q (q (q (q (w 0x179a11ec2410492 0x46c08a868114c6 0xd244d489988493 0x82c2f381190d4e) (w 0xa0c12287870c06 0x6e463a89bb112a 0x2934301426781be 0x1a0409281170d4e)) (q (w 0x1e343a0426784ce 0x1d02142cb4517c2 0x37c3c68b450ae2 0x99e13382898bce) (w 0x1a9c09282850bcd 0xa2608b8288850b 0xb2c3a0806500f5 0x1b943b180eb16d6))) (q (q (w 0x7142ab8b8115ea 0x7840eb853f0aaa 0xa3606f824104fe 0xa3452a80e51299) (w 0x90413f81df112a 0x25b4117428d81be 0x3940ef81d701f6 0xa3435381190c06)) (q (w 0x90413f82050bce 0x6cc575422f81be 0x37c63a822f0f0e 0x8bc1448680845f) (w 0x190411c82708513 0x9c450d8af884e3 0x167c0d38741010e 0x25fc5f5864100ca)))) (q (q (q (w 0x2fb452a888f153a 0x37c00b82670d5e 0xa24301822f0d02 0xa2430180df01ca) (w 0x1a041448603050a 0x2f5a043c22f01be 0x172408e860317e6 0x8be04386a7190a)) (q (w 0x37c133c245158d 0x8bc3a0803d007e 0x4743018bdf14ca 0x32142e481270d02) (w 0x37a117c0870d4e 0x9c6059810d01ca 0x4746428603045e 0x8be04385c90d4e))) (q (q (w 0xd540c783e912e1 0x298c1058a190f0e 0x37c117828104fe 0x1e1c10582d2850b) (w 0x37c142823d0486 0x2cc088810d0026 0x9c4301811b0d02 0x295211ec0870b92)) (q (w 0x37c138c0e5169a 0x8f42f381150c06 0x25f211ec0870b92 0x2bf408642859642) (w 0x313408a860301ca 0x172410782070bce 0x9fc0ae80df010e 0x3b456342898502)))))) (q (q (q (q (q (w 0x37c11e878d0e82 0x9fc0ae8771189a 0x2f2144c2890502 0x180c073810d013a) (w 0x9fc14482050492 0x37c11e80870b92 0x332204ec0df048e 0x7d2073cb271316)) (q (w 0x39c35786a51636 0x1d0402e80690d2a 0x179c301878d14aa 0x37c34081210236) (w 0x1724117823d013a 0x78410a4087810e 0x6c069409d8a42 0xa4041808101e6))) (q (q (w 0x114424a84be8103 0x7d604d80fc81e7 0xa9a117c9ed0d29 0x317a11ec2910586) (w 0x143c33142499a92 0x77432542898d5a 0x11bc1268b08851b 0xa1e0438286854f)) (q (w 0x19645e285410431 0x21c42142b781be 0xa1a167c5730abe 0x301427483e90b3e) (w 0x1c642b9855f05a3 0xb6e1678659178a 0x15fc3578499045d 0x15043558087134a)))) (q (q (q (w 0xf8c06f8659178a 0x180c55682db0d4e 0x37c16782b701ca 0xa9c56f8786845f) (w 0x1ed425182a788de 0x311215bc44908aa 0x8345cf42cf840e 0x2f1411786810e32)) (q (w 0x1fe42e442db8cb2 0xb6c3c382a718ea 0x15fc35784990d2a 0x15bc2af82cf134a) (w 0x2f142a087190d56 0x8bc34080df0cb2 0x9041218786845f 0x157c15b822e8487))) (q (q (w 0x143438c86ab0ade 0x8be06f8659178a 0x1abc0d388050d01 0x15042b980a912c6) (w 0x68c06f8659178a 0xa9e3558719045e 0x17240d38c750d01 0x37c054822f0352)) (q (w 0x1aac3c387d10ae6 0x37c32c8bc50a82 0x15043e842b7854e 0x90c103827c85b7) (w 0xadc16d81a70d02 0x8bc0d182a70152 0x15cc3558719178a 0xd42117c65901be))))) (q (q (q (q (w 0x13b40a1849d0a82 0x90e06f824b01be 0x91c00b87a50d01 0x37c04382390c82) (w 0xade2748320854f 0xa9c06f813f093a 0x15042748ce685b7 0xb76153849d01be)) (q (w 0x13a43c789f91179 0xa1c4fc821285c3 0x2c2416882f505c2 0x1a040d384e9180a) (w 0x2bec32082dd002e 0x90e12182db054e 0x1a92143c22f1131 0x160411782a78de2))) (q (q (w 0x2bec35684810d66 0x1a92121c24305a3 0x21c49642db8a66 0xb6c321801685bb) (w 0x19042438afb045e 0x90e06f82430d62 0xb6e60085910ec5 0x90c0f982dd0c81)) (q (w 0x63c5848ba885bb 0xa04170c53f030a 0xb4410682070f0e 0x37c16e8681048e) (w 0x2bec14342438486 0x50c27a8350850f 0xf942278adc85a3 0x7f446942dd8ec6)))) (q (q (q (w 0x190460a828685c7 0xc6a143c6b117b6 0x226217dc441073e 0x255456142ff891a) (w 0x14fc1ff827f0a7e 0x90c35780df048e 0x2bba185c287002e 0x5f413e80090086)) (q (w 0xc2c3c38a03036a 0x5c29f83ff048e 0x90c35780df050e 0x6d457580de850f) (w 0xc2e3c382430d5e 0x90c35780ab01bd 0x136c41e8ace8487 0xc2c0e584f110a6))) (q (q (w 0xa1c2a082470486 0x1234153424381be 0x5c59586410d5a 0x2e02117c22f0486) (w 0x8ca121c24b14e2 0x124444c428794e2 0xc2e24885a0854f 0x15045798c69050d)) (q (w 0x194a187c1cb0286 0x31321abcac50022 0xd7e140827f02ba 0x1221bec3e31a0d) (w 0x2004086438184da 0xf0654f810e870b 0x105c52b83d5882a 0xf521fdc4990222))))))) (q (q (q (q (q (q (w 0x105c08883fb071a 0xc6c15e8a2c87ab 0x2b433243198632 0x10463de801687f7) (w 0x10a633e81fd0cd5 0x1f4a216c05d105d 0x2132217c13f08ee 0x19c39c4435874a)) (q (w 0x5740f088f8887b 0x324a220c28104fe 0xb2c43e4445849e 0x21ea22cc0d101aa) (w 0xe744e94467849e 0xdd6372837488db 0xd2238c6eb1131 0x121644c84738a0e))) (q (q (w 0x9ba173c2e70639 0x2cc2137c98b12fe 0x14fc0db42ed85da 0x125455741b787d2) (w 0x12ae132879c8947 0x1b1a257c0171132 0x11cc52544c59956 0x13261de8a78898f)) (q (w 0x132e3b68b650d8d 0x135e001804d1961 0x14ca26fcad50c89 0x1ad4353849308e6) (w 0x226227ac6990d92 0xb5c03e44fd89fa 0x142e27f86f880fb 0x19ca28ecc9d1131)))) (q (q (q (w 0x150e60d8d150b06 0xf322a4cb9d1975 0x17cc1b987d51116 0xf3624a8b611202) (w 0x22622b1c38d0ac5 0x13a4323456b974a 0x16045b345718a7a 0x160c2eb458d986a)) (q (w 0x60c3b145918b9a 0x164e19b8757082a 0x50c443459d9722 0x15b42ae85948b43) (w 0xc5624b83148b5b 0x14622d8c1f303d5 0x82c13d45bd8742 0x14dc46d45c98366))) (q (q (w 0x2c1c35a460398b2 0x14bc23386028c53 0x14bc233463f8f86 0xb6c2e846418f86) (w 0x182c08b811b0bde 0x18fc314868b0c82 0x89416d85ca8c83 0x1a0c30281170236)) (q (w 0x18a4320853708ce 0x18fe3e1852f0c7e 0x91c57f89df0501 0x18fe3e1852f0c7e) (w 0x214a289c513002d 0x13a447046418a7e 0x11e5ce80468c87 0x119a222c53f0889))))) (q (q (q (q (w 0x152400b44678a7e 0x192e14989368a93 0x1e9232cc53d19d1 0x14fc5f145898b12) (w 0xc2e135830a8d0f 0x1c9234acac50fed 0xa3c15546a58906 0x135e09f84d68557)) (q (w 0x14ca353cac5115d 0x140417246b18a0e 0x55629f815485cb 0xb721c0cac50701) (w 0xb1c11e42dd892a 0xb860c582e0847b 0x33c2111c5810445 0x15044b246b3892e))) (q (q (w 0x9961328b8e8d83 0xa0a17dc49905f5 0x162c24f46cf8346 0x1ba600b898e893f) (w 0x2122c2c5851131 0x5c13a4085958a 0x8c2b1427584da 0x1a9627f86a48ac7)) (q (w 0x1ba2285c5810a15 0x3cc50646e98f3a 0x82c10280068ddb 0x1bd61398c3e8de3) (w 0x17da37cca89187d 0x1dcc61f47018a6e 0x224238ecaff0462 0xe941008383069e)))) (q (q (q (w 0x5f40c48b0918ca 0x159c2ae852f0456 0x8943ad80ad0a62 0x1574297871d01da) (w 0x8943ad856d0c7e 0x8e412386f8874b 0x8943ad83a50466 0x18fc2b6855d0a5e)) (q (w 0x3ac380879a874b 0x157429b8ad08df3 0x115421147018c7e 0x9341158a988e3b) (w 0xe8438086328457 0x2a43ad84670c7e 0x3b437c8b450ada 0x31941d2852f0466))) (q (q (w 0xd543e689c68c67 0x18cc31481b70ab2 0xa1c09f826d0fce 0x8cc07686f9168a) (w 0x14c458483a50a5e 0x18cc1408c3e8c67 0x14bc11582870312 0x18ce29b86cc8313)) (q (w 0x14bc0c2822b050d 0x14bc0a182428457 0x90c11581888487 0x15744ea82d28313) (w 0x30fc233863f0ada 0x1c1d2823915fe 0x1be4118824d0486 0x14bc0c4823701da)))))) (q (q (q (q (q (w 0x92c5b941898f86 0xbd4584422b849a 0x114c11582950aae 0x155a121c4e908aa) (w 0x2a9c4ac422b8456 0x1d6a1d2c4971036 0x15b427b470183fa 0x1f0c21189a51186)) (q (w 0x1c96380863f0a62 0x1d062b3855d10e1 0x1d1e5298477050d 0xe94061880f0a5e) (w 0x157405d87411186 0x14c432c863f0ada 0x62411787010a22 0x8da1d2cc670f86))) (q (q (w 0x8de29781310df2 0xe9411b80ed109d 0x18fc2b6855d0a5e 0x230a11bc7c30e02) (w 0xd7411b89a509ee 0x1c9426c84e109c6 0x18fc2b6852f0f86 0x1c042988189045e)) (q (w 0x182c29b8604846f 0x1cac278835e874b 0x1f0c12385310f26 0x14bc1198aff0086) (w 0x1f0c11b8c3f048e 0x8de10d87948087 0x157411c82470de9 0x13860f987c30ada)))) (q (q (q (w 0x138460283f11175 0x1ebc5cf89f30766 0x1e9c27484230486 0x18fc02187c318ca) (w 0x14bc0c4822f0cb2 0x329438240438a62 0x211c55082ad0006 0x17c0d0424390b6)) (q (w 0x13de22d84c089c3 0x18fe2eb85810ba5 0xb3237ac253139d 0x1a9a0c8c1910326) (w 0xdc64a42cd8346 0xa0427d86468df3 0x1c063b2825707ca 0x1c1630885810c19))) (q (q (w 0x1c9633c85810cf9 0xf3a395c05f0ba5 0x346c34b43cf80be 0x28dc26d47418d72) (w 0x1d3666d86728e97 0xacc2238021072d 0x114460b843e8ed7 0x1dbe46585528edb)) (q (w 0x23623b9cd3d0b9d 0x1e9c60289310326 0x10a621486528f0b 0x1e1e2ac885504f9) (w 0x1e56329850d0ce9 0x24c21e8c3d10c11 0x155a3cfcc050326 0x13c458747a598c2))))) (q (q (q (q (w 0x5344238c668f53 0xc1c06147ab828e 0x234a3dac3e90f63 0x30fc11c824f0b76) (w 0x296417889710ab2 0x14bc4338883082a 0x89410083ab0ada 0x31943e1875b076a)) (q (w 0x1ed429847b98766 0x1fb23dac7b90826 0x3192319c14d0c66 0x8e430187370b2a) (w 0x155c4ce829b187e 0x14bc1ac84d10c82 0x10c3ad856d0aba 0x1ed431487c30a62))) (q (q (w 0x30fc30185ac8b2b 0x1d6c11c8247049e 0x12b424d45ad8f86 0x7f461f8793157e) (w 0x1cde3e1875b03e6 0x31942d6855903da 0xaa415182bf0f5e 0x70c2b3856d0a5e)) (q (w 0x29c3da86290eb6 0x10c2ca8391072a 0x10ec48447b98a62 0x1ee414a89cb0846) (w 0x165629885950722 0x24c42d6c5ad18c9 0x1ee63da86290a62 0x126c3e5c7ab0151)))) (q (q (q (w 0x16b23e8c75b0ada 0x23643dc854d1182 0x14c402181cb049a 0x15363da86290f86) (w 0x243405487ab03e1 0x1d6c0e185670ada 0x16b60218395014e 0x7cc0fe8787187d)) (q (w 0x1d645a4832303da 0xe5446180a70b5a 0x133c17582f108ea 0x155c2ac8c6509a2) (w 0x1654147854d180a 0x15a42b6855d0a5e 0x10c3ad81c30ace 0xbae3da86290a62))) (q (q (w 0x180a2a6c46f123d 0x15a63e1852f17b2 0x135621184d51289 0x1f0c301824f0ad1) (w 0xbd45d88c3e8ad3 0xa8c632829503fa 0xe541cc878f09a2 0x7c40f580a703e6)) (q (w 0x1d6c0e185670ada 0x30c26a89cb0f86 0x1f2c298804305d6 0x15b417580c309aa) (w 0x7c629880430eb6 0xbae46185b518c9 0x18a45a4846d03e1 0x82c3b8446d8f6a)))))))) (q (q (q (q (q (q (q (w 0x91c46c84e904fe 0x14bc2b487650c82 0x1f0c29880430396 0x1656319875a89ab) (w 0x16544b1846d1185 0x14bc06180a909aa 0x1ed431485310ada 0x125c21187d088db)) (q (w 0x11b6250846d0932 0x70c2b3856d0b61 0x135613f80430eb6 0x7ec63283bb0449) (w 0x30fc2b4892d03fa 0x7c43da86290eb6 0x1f0c12384d48b5b 0x15b42d680a889ab))) (q (q (w 0x135623688c309aa 0x25c4632873703d5 0x70c2b3856d173a 0x30c24a846d0eb6) (w 0x1f0c02184d5092e 0xedc36841eb8a62 0x7ac61f842118ca 0x2bcc24b89cb0186)) (q (w 0x10c3ad81c309aa 0x242423681f10a62 0x1e7402441eb8a62 0x108609181e88093) (w 0x199a236c48d1a3d 0x278a26ac6530a6a 0x27e44fe456d805e 0xdc437285a48b5b)))) (q (q (q (w 0x198405685ec8b4b 0x17321c1cb590706 0x309c30386850236 0x1a34191867e8b63) (w 0x25c04a872e8c07 0x494611874c8c67 0x7a2333c53918f6 0x33fc44047378996)) (q (w 0x1e1e24b82a31036 0x12e227ec53109f9 0x2a23d5c57d0a8e 0x1d8a3dcc577172e) (w 0x50410583550ada 0x15b61f483e507da 0x11820a5c14b0ab5 0x11f2230c2c5096e))) (q (q (w 0x9bc12f47cb924a 0x9e40ee853f0382 0x58428f855b0aa6 0x70426488a68383) (w 0x706229844d0ec6 0x9be33c84810ced 0xfa41f284530529 0x105a264c41304f3)) (q (w 0x118609f84c908c2 0x1a5c33684310cad 0xf6416b86d68993 0x2c2431686a08a3f) (w 0x37428f818b031e 0x183c35e853107ba 0x63c584841307da 0x168433d451f8316))))) (q (q (q (q (w 0x63c58481850a3e 0x6142d0451f8316 0x154e0c5818f1612 0x2b1432d88310bd1) (w 0x10c42fd47d1896a 0x149427187d10c0a 0xfb41ee81f3041e 0x2c2423984610826)) (q (w 0x1184295818b031e 0x260c2bf47d18a3e 0x104c29285450a62 0x62c0c78b0908e6) (w 0x1f442308017158a 0x132407486768a8b 0xf741a984e30c5a 0x104c23085530a4a))) (q (q (w 0x3a42d0867081d3 0x2c240c2851f0a8a 0x3a6117818b031e 0x3a44d78d310ec5) (w 0xf940c5818f1612 0x1d7c06140e98826 0x3a4209821b0eaa 0x14720c2c18b04fe)) (q (w 0x1d8c29889b10f72 0x104c0748185002e 0x61620983e90f62 0x34a230cc3f1131) (w 0x1c42069c0d703be 0x3a43b840d785ae 0x13260a182570502 0x230228ec477107d)))) (q (q (q (w 0x22ac112451f89d2 0x151659f80a88a4b 0x1dc2079c1b501e5 0x7ec341455384b2) (w 0x22c07e47118bd2 0x1d5628f82f681fb 0x9f2230c01708c1 0x2c6420b47b182b2)) (q (w 0x10468247d19622 0x10637f87590636 0x1b2a1fac1e107e9 0x47c2fa85d705b6) (w 0x175a3e9c1170236 0x2b9a3eac6cb024e 0x72c1af47e3800a 0x8ce2a08233046a))) (q (q (w 0x17ca11ac20705b1 0xbda16ccac905e2 0x30143c7851f03ba 0xd641d783948be7) (w 0x14f41f78c308fcf 0x1fb661e85288fd7 0x178a3f7caf116b9 0x1fde2ec85eb023e)) (q (w 0x1fbe3f78125188d 0x1a143fcc1170c0d 0x84a3f7c7f70fde 0x63c09f81430502) (w 0x262c20a41938326 0x5c09686888ffb 0x17ca096c6810f3a 0x30fc09645f38f3e)))))) (q (q (q (q (q (w 0x55c5d9412d9a42 0x177a340c4a31592 0x78c08048039456 0x12e004804b0146) (w 0x1a22210c3250841 0xe842d142a7854e 0xa9e00b82a69017 0x117c23182c90e69)) (q (w 0x1de03b80fa88bf 0x203e17782e91221 0x97a411c81b19f5 0x315a12fc5570ede) (w 0x105a413c0170b06 0xa74352433f867e 0x54e0a981668d4b 0x4656280110bf9))) (q (q (w 0x59e20a8bf70825 0x20ae05d80b90b6d 0x20c6523854f09b5 0x1cb241ec0c30825) (w 0x35c36c472d80ce 0x2ec42d40d78cfa 0x2a542be84029087 0x922201c38b116a)) (q (w 0x104c60c87a30232 0x8bc061871b0806 0x1a8c28480350a1e 0xdf43d142498a06) (w 0x33b433e824910e6 0xb5c393810f1832 0x17d442186a30186 0x2ec05a80b91056)))) (q (q (q (w 0xd4287822f0222 0x1b6462f871b0a12 0x205458f42498a06 0x11443786a30a06) (w 0x44405d882b19da 0x8bc124841b021e 0x1b6462f871b0a1e 0xc9c0de42498a06)) (q (w 0x1a8c06180610bae 0x8bc2b7864b12d6 0x1b6462f871b0a1e 0x14f4124805d0a06) (w 0xdf624e8509006a 0x1a44158a0b0b6d 0x109c3d1440380d6 0x1a8c16b805d06fa))) (q (q (w 0x8bc38d82490806 0x317c28186d90a1e 0x31f21bec509006a 0x142401a837d1412) (w 0xa5c182437d8e36 0x20ac2db835d0736 0x1742b7806500c6 0x92420186a305ae)) (q (w 0x8bc28480350e36 0x140c62f86d90a1e 0xc7c49084ca8807 0x2114091800e8b6f) (w 0xc0240ac0b90176 0xdf42b7849d0b6e 0x143c11782fd0186 0x1b42180c509006a))))) (q (q (q (q (w 0xeb41db84950b4a 0xd4287822f089a 0x1eba2dbc37d0a12 0xd41be85b7089a) (w 0x27cc3d745b78a12 0x128a16cc44d05b2 0x21fa251cb7516e6 0x211c42d8a230042)) (q (w 0x20ae4b380c28043 0x20ac40d86e51a11 0x1d2c294482b8186 0xd421186428e97) (w 0x212e2db871b0a12 0x1bfe40789f30dfd 0x16643c389131425 0xd741ac881b0dfe))) (q (q (w 0x8bc06184971096 0x143428480350a1e 0xe5237fc5b70e36 0x13ae1ac84eb0e96) (w 0x1bfc28485f30069 0x1b423a5c5b70e36 0xedc2848035075a 0x1bfc287822f0e96)) (q (w 0xf7a2dbc5b70e36 0x108c1efc4e90a7a 0x8bc2848035043a 0x22ea368c71b0a1e) (w 0xeb43688c051342 0x14f4287822f076e 0x1c6c284803509d2 0x108c3f646d18802)))) (q (q (q (w 0x14f410e86d10dff 0x1c6c284803509d2 0x1b0c1d986fe8da3 0x8bc29e84e90da2) (w 0x87428480350a1e 0x239a368c50d0e36 0x134c09a874b8172 0x15fc03580690486)) (q (w 0x1c0e15684990e06 0x10dc16781cf0e5d 0x2e41c5857f152a 0xd410e837d0da2) (w 0x1e1e287822f0a12 0x1e1a407c55f0e6d 0x1e1e28480350a7a 0x15f42238aa1025d))) (q (q (w 0x73c26e84d90712 0x43408880e301c2 0xd7404a84dc8713 0x434088803d01de) (w 0x1e1c10e8389012b 0x8bc28480350da2 0xd41be84e90a1e 0x33f404a43898a12)) (q (w 0xdf410e838909da 0x8bc28480350f0e 0x134c2bf40958a1e 0xe2621c84370736) (w 0x111e284853d0069 0x2c1202bc0571125 0x10ec1cd84cd0f3e 0x30c1c484470afe))))))) (q (q (q (q (q (q (w 0xd43818787012a 0xdf41d686d10a12 0x184a04ac50f045e 0x344c3838c4711e2) (w 0x97c237828d0892 0x14f42748931180a 0x16dc10e855f0186 0x143c117837d073a)) (q (w 0x2562848035012a 0x1a409a835d0e95 0x1cda12fcca500d6 0x2e41c4c13517c2) (w 0xe742db855f0176 0xeb412f80950766 0x143c11786d106fa 0xe2221dc509006a))) (q (q (w 0x157c269839b0566 0x2541d9839d0b6e 0x1b441be83ad04be 0x142401a850f045e) (w 0x16dc40743898876 0x2541d9839d11ea 0x1b441be83ad04be 0x142401a850f045e)) (q (w 0x19439b44478876 0x53c2938163004e 0x1e7c3d48b7308aa 0xecc1ce85b70abe) (w 0xeb412f80c3012a 0xe6c266838906fa 0x1b4422381350566 0xd4287822f0876)))) (q (q (q (w 0xbe407e40278a12 0x30c29e89310e5e 0x97c4f9809501c2 0x9c1ae837d075a) (w 0x142401a850f045e 0xf7c60240278da2 0x126412140958186 0x1b441d6809501fb)) (q (w 0x8741be8027029f 0x143c1178509006a 0xd410e814e804f 0x143c117837d0a12) (w 0x2e8c54080a8829f 0x1b140a7841b04be 0xd42b3856f0ae6 0x9c1d686d10a12))) (q (q (w 0xdf4287822f0766 0x53e16b8300804f 0xe260e9809119b9 0x9061c482411a7d) (w 0x1b5a1c4c531132d 0x262401a8899091a 0x1b6c2438388806b 0x303c1af43898c9e)) (q (w 0x10ee57f824707bf 0x9041c485810dbe 0x77c07d43898db6 0x1b7c31686c8888f) (w 0xd2266c5810a26 0x134e32780358a62 0x14fc12383ff050d 0x1b22120c2410712))))) (q (q (q (q (w 0x228a1c4c5130b26 0x341c02c846f07ba 0xa0c47c81651742 0x110460644dd912a) (w 0x9644d687bf07da 0x6e45d786a68883 0x1f0426e86a10346 0x1a8416a82d70376)) (q (w 0x1b24220860f0712 0x1b5c35e867b0a26 0x2d4216ac2410c9e 0x22143074389878e) (w 0x5d4298823904b2 0x193c33d86bd0dae 0x2ebc16644418482 0x13341408c890d42))) (q (q (w 0x9fc106820711f2 0x160436f86d70882 0x19ec32782d50db6 0xd632780350482) (w 0xd601a801709a5 0x105a120c5790829 0x70423242cd8632 0x7060c289b10f96)) (q (w 0x7060e083b30ca1 0x43a16ac3b31621 0x3742ff44418df2 0x13363718b9888cb) (w 0x13fc2f784890ad5 0x179468085f10b02 0x7ac2f683b30bea 0x211c1cf86ec89a7)))) (q (q (q (w 0xec426184250dfa 0x10cc2698ca50766 0x24221cfc5e50756 0x21cc2f844dd8932) (w 0x137626e80348a27 0xe7e2f284d3073e 0x16e2104c3270411 0x122c16b820900c2)) (q (w 0x134e27e80348413 0xeac3b182090bd1 0x12542f885dd0bde 0x14fc1d8839f0afe) (w 0x144c245894e8413 0xecc2fa85df0a06 0x31ec5c1839f0bde 0x8261d887630412))) (q (q (w 0x122c27ec1eb1131 0x160427f839f0bde 0x17b41d985f50be2 0x1a52104cb830412) (w 0xec466a439f829a 0x2262104c2090a27 0x82420945679706 0xc36211830c8adf)) (q (w 0x17922b9c2090375 0x178c0d382af152e 0x15cc2f885df0732 0x177410489eb0bda) (w 0xabe42280eb0bb6 0x1b4528882f0bd9 0x178c2ee81a7000a 0x177c02e85730be2)))))) (q (q (q (q (q (w 0x211403782af0226 0x22c42ed406f8412 0x824157811300de 0x1fec2ed406f908a) (w 0x1be03785b91246 0x1424089c83d0069 0x43c03485df09fa 0x121c00b8b830412)) (q (w 0x3b42b985f10bba 0x9e43d7406f80de 0x12042f742798be6 0xe061c085e2855f) (w 0xe0463f886f1079 0x176411f87e5006a 0x36c02280e318f6 0x17842f185df021e))) (q (q (w 0x15cc2f882af00de 0x1a9c2f743818412 0x1a42f285dd10ae 0x15cc1c0805d00c6) (w 0x1be03785e10bc6 0xe0603788450219 0x12062ed80970729 0x13f603788450221)) (q (w 0xe0427e88b10901 0x1be104806f108a 0x15cc12383d70ee1 0x554641438180de) (w 0x91c1ef861f0992 0xe04037820902ab 0xf5e104883c8703 0xf7e17789e10699)))) (q (q (q (w 0x15bc1ef83450ec5 0x105c2b9820907ae 0x82420b43d78412 0x9e427486fe8903) (w 0xcbc20944fd8a7a 0x15cc10483d70902 0x17a415786f6865f 0x17c42c083810bc2)) (q (w 0xcbc2fa85030ae6 0x164c42f42af8bbe 0x177424685ee865f 0x248c57085da8703) (w 0x12c53343d797c2 0x14bc67086668097 0x862240c26d0fee 0x866072824f0a7e))) (q (q (w 0x177c1eb840d0bcd 0x12041c0858b1706 0x33cc2f5826d0fee 0x17d45ce85f08703) (w 0x17ba240c5830b0e 0x31fc2b3456f94ea 0x159c24885dc8acf 0x15bc2f245678bda)) (q (w 0xf8c240856710de 0x36c65685eb0bd2 0x18c08780ed18f6 0x17ba2b3c9230bb6) (w 0x19c2f283d905ae 0x178463d811101ba 0xf8c2b387fb0172 0x17ac1c085e30bb2))))) (q (q (q (q (w 0x161c32e45678bd2 0x12042f5456f8cca 0x91c1af85a08903 0xb843b845738286) (w 0x50c123827f0502 0x1d8c059823c8af3 0x8c466280eb0e42 0x2bd4119835f0af2)) (q (w 0x14fc0db86870eca 0x6de2b98143048e 0x13bc1e589190e41 0x1f341188b7b13b2) (w 0x8cc1af820f031e 0x1d9413f828115ea 0x50c123853f0d0e 0x63e2bc81b70ae6))) (q (q (w 0x2e740c78247056d 0x91c1af8a02836f 0x91c21d8d3f0a7e 0xfec2f841b7836e) (w 0x2b0c4ee87f48463 0x6dc13f82810ee2 0x63c4cd82470a7e 0x161c3f8418f848e)) (q (w 0x1c342a18b9d18da 0x8ce2c38826836f 0xade36a8b9d002d 0x8ba1e5c5130375) (w 0x6ec1ce83cb0c3a 0x1ae433182330d8a 0x258c40b86cc87f7 0x14f41e5822f015a)))) (q (q (q (w 0x157c10083fb006a 0x8cc36286630aca 0x6ec3b18cc687f7 0xfec2f7843b964e) (w 0x8cc36282b71836 0xf2c0c742b78daa 0x5c36a82330d8a 0xecc0aa42b7856e)) (q (w 0xfee0c78a2b02ab 0xecc4b74513848e 0x17c42c8639033e 0x55c0b085d1173e) (w 0x9fc1298b8d0366 0x1a7436782830822 0x1b1424e8c730c5a 0x52a0abc0170466))) (q (q (w 0x13241408ca7081e 0x83459482571912 0x5c289867702ae 0xadc24e8c7311fe) (w 0xa620abc2330d8a 0xf1c16d84130ada 0x12746398157041e 0x5c11986c5056e)) (q (w 0x6de0db801682af 0xc7c1a4821f0b85 0x164c3368561082a 0x6c036421f8ce2) (w 0xade086810f1552 0x1fa4661808f0179 0x6e44d140bd856e 0xd5416480bd1376))))))))) (q (q (q (q (q (q (q (q (w 0xfa41f68763081e 0x164c1e581bb043e 0x55c0ba80170e4a 0xd4150822e843f) (w 0xb1415d87af135e 0xf943b1840f0ce2 0x6f433842a187ba 0xa8422585c300be)) (q (w 0x18b447f866d063e 0x55c0ba8561043e 0x5d61da818482af 0x72c0ae8c830af2) (w 0x2bfc13f82811752 0x55c29f8247031e 0x55e0b580170aca 0x1a8c65a83030da5))) (q (q (w 0x2b0c0ae8c82830b 0x14fc123827f0502 0x280a0dec0170156 0x91c16882810ae2) (w 0x6dc0de87b70a7e 0x55e0b5801702ae 0x19a20dbc5410069 0x1f3a0dec6650b02)) (q (w 0x120400b41cb904a 0xa862248310843f 0x66a119c2330d89 0x66e0d185650ac2) (w 0x236215bc1a3118d 0x6d40d7827f03ae 0x21743944311802e 0x10cc1ea4411946e)))) (q (q (q (w 0x1dc40ba870a87ab 0x5c0c7856504fe 0x9fc0eb841107f6 0x245764175802e) (w 0x191c1688a0314f6 0x7420ebc5710a7e 0x1edc2b881d7181e 0x5d6188801702ea)) (q (w 0x72a0e8c2a10f9d 0x1eec2b2855f092a 0x75e14080168397 0x6415a417582ea) (w 0x91c5fc401982d2 0x19f20b4c175002e 0xd20bac6730b06 0x157460f42a1983e))) (q (q (w 0x270c2a3857e856b 0xfa43b1849712d2 0x2bcc2a584d88623 0x2f21fdc3750982) (w 0x75401a83fb0372 0x8bc0c78059015a 0x6ec1ce88670592 0xc4432b86970bca)) (q (w 0x5a400b8763198a 0xc463d683ed07d2 0x6ec0c783550179 0xcf41a48cd30796) (w 0x5c02c8593082a 0x9642ad433d8622 0xefc1b984b1017a 0x6ec20a89db031e))))) (q (q (q (q (w 0xc4400b89990796 0x155a188c593067a 0x344414a825309f2 0x5c5ce847708ea) (w 0x20dc0c58d10867b 0x5c5ce8559097a 0x2c4c21282fa86e7 0x344422782a50dea)) (q (w 0x3cc1b98477067a 0x3ce24b8017173a 0x9f217dc0590fe5 0x114417d43739a1a) (w 0x2141b942fb802e 0x5c0da855d038e 0xdce4848034810b 0x5c5ce87bb010a))) (q (q (w 0x14fc1238286810b 0x1f3c042817507f7 0x5a40ab813f05f6 0x2e741888549092e) (w 0x14fc3a34085802e 0x1046278803485f7 0x11bc23b8b9b1a22 0x2e7463087a50ab2)) (q (w 0xccc67d444b802e 0x16415fc463057e 0x152411987cf0896 0x21463082fb02ea) (w 0x5c5ce831102d2 0x7de0fb87ba8897 0x9f41028b1d0e79 0x1afc0fb855b0966)))) (q (q (q (w 0x7de00b822f173a 0x7dc68881af1971 0x31842ba8aa3052e 0x1644848035173a) (w 0x7de00b84970042 0x7dc231c4b70501 0x5c5ce8c6100b2 0x1564199833c83ef)) (q (w 0x242421281f701e6 0x318417d81750896 0x5c5ce849702d2 0x3ce04283110a92) (w 0x7de18887f30a91 0x9fc3e082051a21 0x187217dc017173a 0x8bc3dd821f163a))) (q (q (w 0xcce1298d10843f 0x5c5ce82fb0f82 0x5c12b833285f7 0xafc010821e8667) (w 0x16435a8035084a 0x160c17d81f70a7a 0x152424b808501e6 0x21600b8b9d0622)) (q (w 0x2eb40f9819b04f9 0x1c4c42d87cf029a 0x1eec199854902ae 0x109400b8b9d0622) (w 0x87c6a840f38986 0xbec00b8b9d01e6 0x28ec2a440f38622 0x8dc143419b8622)))))) (q (q (q (q (q (w 0xd407981750a7e 0xccc0b482fb0336 0x3ce00b8b9d0622 0x1eec46b8a4903a1) (w 0x10fa0cdc017173a 0x6d424b84510f62 0x11a43e741d1802e 0x1574237855103a2)) (q (w 0x5c5ce82330ac2 0x3cc51d8425006a 0x55c1888549010a 0x3cc51d80350336) (w 0xc441198549092e 0x5940e588d6810b 0x5c0da827d03e6 0x130c4248175038e))) (q (q (w 0x50400b8b9d0f76 0x12f44e28a6881e7 0x5b427085908337 0x9f40b284c10397) (w 0x14f42ac855506ee 0x15942b080f3006a 0x29243e7814d036a 0x3ce00b8b9d0f76)) (q (w 0x5342b285610395 0x116c48a414d8f76 0x5a44ad814d0982 0x29243e78423036a) (w 0x5c5ce8157010a 0xad43dd414d8afa 0x53448b88d682cb 0x8e40da8165006a)))) (q (q (q (w 0x214079824702ea 0x3ce00b8b9d02ae 0x5362b0855d08d5 0x55c0a682d71aa1) (w 0x11bc0a6c233010a 0x3ce00b8b9d01e6 0x53600b8b9d0299 0x17c0eb81b90b21)) (q (w 0x14f44fa4165802e 0x72e0ab82b682eb 0x214079833302ca 0x34420e8c017173a) (w 0xccc1ff8555133e 0x35420fbc017173a 0x7dc2be84bd00fa 0xccc0b285610986))) (q (q (w 0x86a03ec017173a 0x5d46888c7705f6 0x11bc0e8807d006a 0x8cc0798333029a) (w 0x1f60428017173a 0x1b4079c0ef021d 0x6bc00680070016 0x30c0c781d70372)) (q (w 0x5c2ac817507da 0x343c55c400b8a7a 0x24220a6cb8d130a 0xbf403e800b095a) (w 0x2f2005c1d7010a 0xbf44bd8a630796 0x5a4143814d0516 0x11dc0d184b300b2))))) (q (q (q (q (w 0x21403e81d70372 0x192427d414d802e 0x5c0b2ca070aaa 0x5d4231805882eb) (w 0x5340058017173a 0x2e740b2417580fa 0x1d8a0b2c01700fa 0x59402c84170592)) (q (w 0x5d4005807d002e 0x1f40ba8415029a 0x21cc1df80bc8017 0xbf44cc841313b6) (w 0xf746688abc80b3 0x2e3455c8c2f00b2 0x91c12c825704a6 0x1f404280170016))) (q (q (w 0x1d8c44584f68017 0x6d403e83e50aa2 0x2f202cc0170016 0x6d44cc8a5f10e6) (w 0x1f404282fd002e 0x5c12c82470016 0x2c0da81d700b2 0x55c463400b802e)) (q (w 0x1f64ef8afe80b3 0x161c33940858afa 0x72c0eb414d8cf2 0x5d62b8803482cb) (w 0x4ae3d3812b173d 0x72e11081c7006a 0x74661a85871785 0x5340e8820d0395)))) (q (q (q (w 0x5a40ab855d0ade 0x95c12382390016 0x72e00b816504a6 0x51c0d18019033d) (w 0x15942b081a1033a 0x18e409583b30786 0x5c0b48157041a 0x662be81cb12d6)) (q (w 0x31744df87a70541 0x55c2ae80191572 0x95c123823902d2 0x6600b816504a6) (w 0x26fc5c6839f13cd 0x6a45f3412b9572 0x15840d0819d124e 0x297400581570aca))) (q (q (w 0x4ac10685270a9e 0x91c00580190936 0x5c0b2825304ae 0x8344b040198396) (w 0x94c12b82470256 0x4ae00c801702ca 0x1f8446485230531 0x11542298763053e)) (q (w 0x2c0e580190256 0x353200cc0170afa 0x51e5ca812b81ba 0x96400c87250e0a) (w 0x15740b28239048e 0x660058157002e 0x55c2ae81470e49 0x15f43db8cd30e0a))))))) (q (q (q (q (q (q (w 0x75a0a3c00b002e 0x21600b8247010a 0x281c02f83d51805 0x75c0d68ca70c7e) (w 0x6402e8017027e 0x1edc04281470472 0x596005857d02d2 0x68600b8c0b0b19)) (q (w 0x75c00b815d04fd 0x8e40b283510342 0x2c0b48085028e 0x83413f40858afa) (w 0x22720a3c085002e 0x2aa42be801719a6 0xecc312810f0222 0x6402e861f078e))) (q (q (w 0x51e0a38085002e 0xd20b2c25305a1 0x26fc5b987a70392 0x36c0b28c831572) (w 0x5c2ae8147021e 0x15f4005816902ae 0x51e042801900ba 0x132414085210c8d)) (q (w 0x1ef400b820f04ae 0x2142be800b002e 0x6cc0e84147828e 0x7420e4c017035a) (w 0x5c64481c9100a 0xa0412b81d08393 0x1b0a0e5c017100a 0x17c34c84990616)))) (q (q (q (w 0x55c2c386e10b9a 0x5940e4856f0032 0x2140a380170afa 0x5940e541d18016) (w 0x2140a380170afa 0x307c0a641cb8016 0x2f9c54381ca83ef 0x174c02f869f0932)) (q (w 0x51c0b281c903a2 0x15842be8019010a 0x2c0ab80170aca 0x1f629f807c8033) (w 0x89a042cab1087d 0x15842af855d07a6 0x43c02e8058828f 0x71c11381a301b6))) (q (q (w 0xd40ab855d029a 0x5a403e800b0ae2 0xb3405e4059802e 0x3a41f6840f0766) (w 0x2c65381bf0ab6 0x1dea0b2c05d0032 0x59600b8165041a 0x57429080e9037d)) (q (w 0x5a403e816504fe 0x2c02c80171456 0x52c2d980e882cb 0x3a60ae8ca7037e) (w 0x15942b081650339 0x261a0a5c1a302ae 0x2ba45ba862d0382 0x81c18589e7010a))))) (q (q (q (q (w 0x52c0d681b304fe 0x68c2b8842500b2 0x2c0ab80170aca 0x16600b82810032) (w 0x11e40eb80e904fd 0x2c00b80590ade 0x18b4687865680b3 0x194c23c85c10352)) (q (w 0x2c2b786630cca 0x3a600b8059048e 0x104c1e383b30179 0x2f4107852c8297) (w 0x1d8c1ef840f058a 0x91c484814b0a9e 0x18b447f801704b2 0x2f602c80190016))) (q (q (w 0x1e9c27488d105ed 0xd405e81f68297 0x5a40ab855d0296 0x94c12b82390016) (w 0x3a400b8059048e 0x5340a582a0817b 0x2c0b481570aba 0x91c12982570472)) (q (w 0x166074801700b2 0x16602c84790179 0x318a05ec01906e5 0x89a074c53d09e2) (w 0x55c2ae87050256 0x4fc1fd8725038e 0x6f405e801702d2 0x504665800b00b2)))) (q (q (q (w 0x2c02c87b7002e 0x51a095c0bd0986 0x353416081c7083a 0x55c29f80250e4a) (w 0x109463981bd0032 0x1edc3e880bd0986 0x66095800b00b2 0x9fc0d081e10e01)) (q (w 0xa0432387b7002e 0x94c2c64025802e 0x9200bc01704ae 0x5c05e84c30032) (w 0x2e00580590256 0xd200bc62501e5 0x75411740198e5e 0x1661038614804b))) (q (q (w 0x2a205ec431045d 0x7fc005c5650016 0x4ae56083d881e7 0x51e32b8b350459) (w 0x23aa0a5c00b1131 0x1f8c01a414d8016 0x5961f48a8482af 0x5e20b4c00b127d)) (q (w 0x178a0bcc0ad0702 0x48c2ed419d8702 0x6f6005840c8343 0x7060c6818b06cd) (w 0x170a0e3c0b30275 0x2ae433681ad00be 0x1f613f807d02ba 0x2ae402f81b30b85)))))) (q (q (q (q (q (w 0x72612382570cda 0x43c0c78b5b1529 0x1f439c84cf09a2 0x14f40e4805d0ee2) (w 0x170c5e98c5480fb 0x72e0e4866d00be 0x2ac170807d0c8d 0xd7c0ae8ba91906)) (q (w 0x7240e5853f04fe 0x1cac34f407d843a 0x7260a1807c8157 0x17c0e48cbf1131) (w 0x9ac0d681af16aa 0x7260058143028e 0x9ac5aa8c5b1131 0x6bc0e4807d0016))) (q (q (w 0x5d20e4c143028e 0x1740e482490a12 0x6bc0a181470316 0x1a6411485e48393) (w 0xecc1dd80ab0b8e 0x18e40da81b3073a 0x13b45b080e88157 0x8bc0558b91040e)) (q (w 0x195c69987750a1e 0x11343b940ab8392 0x17c16780e90372 0x6e407441cb8156) (w 0x17c0e5837d0b82 0x5745cf41cb8156 0x17c0e4898502c2 0x72c0a380ab06fa)))) (q (q (q (w 0x2dcc03e80948157 0xdf411780ab0366 0x7240e581470a1e 0xb5418f8b3280fb) (w 0x14a422482c9101a 0x1ddc0f2828d0072 0x248c088827f011e 0x6e439c8665021e)) (q (w 0x17c0a082070b82 0x14241178657028e 0x1f401a819508e6 0x15aa03ec05d0346) (w 0x2c3bc408f8016 0x2ae0058868812b 0xd20b0c4d90069 0x130c27d41c989b6))) (q (q (w 0x74626184248397 0x74a0ebc00b04ed 0x130c1b141d38986 0x7a600581e883ef) (w 0xd20ffc00b1a25 0x13a401a42078a7a 0x86e2778034841b 0x145a10fc00b0a35)) (q (w 0xd6401a42218016 0x8a62618364844f 0xd2116c35d0069 0x2c205423389a2) (w 0x9260058404846f 0x9ca0e6c1cd0069 0x2c13042738016 0x9de261882c84c3))))) (q (q (q (q (w 0xd213ec00b116d 0x238c01a42879262 0xa3626188de8517 0xd214cc9390069) (w 0x130c41c42a18c96 0xade26189ae856b 0x206215fc00b12b9 0x2c68f42c18016)) (q (w 0xb3e4a18034859b 0xd216ac00b0885 0x130c4f042e19462 0xc2e49d803485f7) (w 0x16fa188c8e50069 0x2c27343338986 0xd6600584a6867b 0x2dba1aec7a70069))) (q (q (w 0x2c2401a435f8986 0xd96261884886c7 0xd21b3cb9f0069 0x2c565439f9716) (w 0xf56005876087a7 0xd211dc00b0475 0x1e3c01a43d9980a 0xffe00586f687f7)) (q (w 0x32720ccc4c30331 0x130c5b444058986 0x10362618cb88817 0xd2207c4c3193d) (w 0x328c01a441d88ba 0x110e32c8034884b 0xd2225c4c311a9 0x2d6c01a445190c6)))) (q (q (q (w 0x656261819488ab 0xd2061c0c30069 0x28d401a417382e6 0x1176360803488b7) (w 0x67a231c00b0d61 0x190c01a419f8986 0x11ae3d7803488d3 0xff2239c8290069)) (q (w 0x2c56d43fd8016 0x99600582648903 0x1292253c00b12a5 0x2c29944a58016) (w 0xc3e1878034895b 0x1216261800b0909 0x275a258c4c30a61 0x130c52744b38986))) (q (q (w 0x130c00584f4896f 0xd0e2618342899f 0xd2268c4c30b41 0x18cc01a44d98f3e) (w 0xbde17b803489b7 0xd2270c7550069 0x1e1401a44e78dea 0x135626184d489d3)) (q (w 0xd2236c00b08d9 0x130c26344ed8a3e 0x20ac01a44c78016 0x13c6504803489df) (w 0xd227ac7eb0069 0x20c401a425f84be 0x13e6005890e89ef 0xbfa238c00b08e1)))))))) (q (q (q (q (q (q (q (w 0x2c0a942ff8016 0x13ee2f9803482a7 0xd2275c4eb0069 0xb6401a45138fce) (w 0x145e3f6803485b3 0x292a210c00b0841 0x134a28dc00b0986 0xd2005c4c30016)) (q (w 0x9e401a430d861a 0xf7e26183de84f3 0xd2261c4fd0069 0x2d8c2e2403581d2) (w 0x134e5aa814a81d3 0x52a27ec12519b1 0x3842d845058a0a 0x147e088810d00ce))) (q (q (w 0x1e72291c47f0295 0x3334365426384c6 0x14c63cc814a8a5b 0x52a299c2630295) (w 0x1d9c0a5453d8a12 0x150e628814a8a83 0x19da2a3c50d0295 0x52a245c66d0916)) (q (w 0xafc32b4549832a 0x154659f814a8a97 0x15762bb848d0151 0x1a2a2a5c54b0cc5) (w 0x1bbc35c455f857e 0x81c297853c8ac3 0x14fc3388ac50ac2 0x11ec58b45618cb6)))) (q (q (q (w 0xe06092838088f7 0x11ee4df847b0bf5 0x19922b2c9231981 0x11b4054456b8a7a) (w 0x1424562852f0adf 0x4642fe85fb0c16 0x81c29f8bcb0ace 0x15bc2fe45718802)) (q (w 0x4629f852f0022 0x14bc2e18ac50add 0xf4c336456f8a7e 0x9a423686710cfa) (w 0x15bc033870d0aba 0x14fc2978011023a 0x52a008c207032a 0x15be1ab83d3941e))) (q (q (w 0x25c1ca83bb0021 0x2d4086803d01de 0x462b8853f0e72 0x29dc23189e90fad) (w 0x17040088c8901be 0x17ec08c811d0bbe 0x194c562865b040e 0x1f5c0a540118a7e)) (q (w 0x29942b9cb2d0ae3 0x14fc3298ac50a5e 0x29b4514814a8aeb 0x14bc2ba85df0246) (w 0x57429f8653158a 0x15d612c827f0502 0x2b845f089230eed 0x160609185c10af3))))) (q (q (q (q (w 0x200c53281950ae5 0x2b14103852f0bbe 0x15ce12c853f0ca6 0x160406f85070ae9) (w 0x4412c82810ae6 0xe12008c2070a7e 0xe165f08b451686 0xe0408f85c10bf6)) (q (w 0x10040088655024e 0xb5616a86688023 0x158a2b9c4630cb5 0x41c18c8a9f0932) (w 0x158e1f48a3c8633 0x7a22bac3e303fd 0x2aec0ff4581864a 0xecc32e8119073a))) (q (q (w 0x160e2fd83bb0bbe 0xd5c50784ad0cb5 0xb32256c583032a 0x160e32984d5032a) (w 0x15ca2c3ca0f0a91 0x15ce1178357141e 0xb6c2e044ad895a 0x16363c5856e8b17)) (q (w 0x164614a82f312f9 0xd5c50783bd05a9 0x2ec01242d58cb6 0x11240cf4025814e) (w 0x8bc46783590cc2 0x7c05481a90896 0x170418f8111003a 0x195c4ed866500c2)))) (q (q (q (w 0x9420a82d50866 0x12b41ab865b1002 0x105416a8591073a 0xfb42c684ad1142) (w 0x18f200ec4b1095a 0x962ac855b0afa 0x8da0cfcb410bf5 0xdec0e542d587ba)) (q (w 0xe4c046874e86b3 0xf9415d82c70e86 0x2d437281290ec6 0x1b9415d8398811b) (w 0x1d439c42bb816a 0xde42cb80d502c6 0x1b9405a82bb052a 0x46432e42bb85de))) (q (q (w 0xe4e4d087630bf6 0xb9440089eb045d 0x23b203bc6e500ee 0xfe432b82a50932) (w 0x198403b85790e32 0x77c24386690a16 0x2cd4332863719fa 0x1a1c14089bb18d6)) (q (w 0x17042fd88fb04b2 0x49409181190caa 0x52a03bc39306ae 0x1c640c782a598d6) (w 0x11e41a28a0f10ce 0x45c08a86550b82 0x1dc32e83ed0bf6 0x1de1ab85df0726)))))) (q (q (q (q (q (w 0xa0c13f82531669 0x4aa1c9cc8914ee 0x1e0c32d8c6b01ba 0xe4c2e0811d0cba) (w 0x1dc1ee818f0ca6 0x46c2c5865c8257 0xfa459c43bd823e 0x170415d811d0cba)) (q (w 0xef432a812b0726 0x242c400412b80ee 0x1cfc33080b50772 0xca41728223045e) (w 0x18dc0d18665090e 0xa0463586690f82 0x964343820f14ee 0xd5c093865511f6))) (q (q (w 0xfb432e89a100ee 0x1dda15dc12b0bf6 0xee444f88f50556 0x1dda155c02d016a) (w 0x142e47a8a7d0136 0x26842858be11685 0x2cc07a8a7c8a17 0x4264d0850b0212)) (q (w 0x283c1e482e50cd1 0xd5c10c8c6b0212 0xaac11783ed0cba 0x17ec15d85c11342) (w 0x195203bc0770256 0xe142fd83bd0726 0x18425682a08213 0x46432e8999038a)))) (q (q (q (w 0x4242ef80770bf6 0x41417c847c8257 0x2cd40f081df0ab6 0x322447d82811376) (w 0x7415041df84b2 0x197409480611332 0x1dc0ef8655024a 0x42609581090bbe)) (q (w 0x14840f080cd0aa5 0x9642098c0d15c6 0x1d940e58206819b 0x200c5328a7708f6) (w 0x57412c80f10bbe 0x1972078c293051e 0x1dc0788123019a 0xa0447d81090b82))) (q (q (w 0x21dc60640cd84b2 0x3c612c88a10826 0x29dc3b280110cc5 0x3c432e81230bbe) (w 0x96447d8281019a 0x4608485c100ee 0x864507878b0549 0x48432e85df0252)) (q (w 0xd5c0088655024e 0x198a008c1090b82 0x68c31b81470d4e 0x1d943298a770506) (w 0xed46378207031e 0x59c3c18413095a 0x46c2ef865d0caa 0x442fd8115023a))))) (q (q (q (q (w 0x4603b81090b82 0x1c2203bc0cf0105 0x3e4163803300ea 0xe241e3820f082e) (w 0xa4c1bc8458819b 0x3c60ee8214819f 0x23a084c75b0295 0x51e10c812b98d6)) (q (w 0x2ce20aecb370825 0x5744c583eb0662 0x104113843282bb 0x1ff2020c4990722) (w 0x10444183b10656 0x1c6438d81950fb2 0x1642020ca0f028e 0x43a0a3c7fd020e))) (q (q (w 0x51c38c80bb1002 0xeac1d88b710736 0x17434941478e32 0x196c3fe8111063e) (w 0x283c020814712f2 0xc120a3c7190762 0xb5c0a38297141e 0x42a020c0410cae)) (q (w 0x196a0eec05d1002 0xe340ee86630082 0x1c6438d81470566 0x283c1ab81088083) (w 0x39415240418082 0xfac3fe82f3018a 0x1041aa878b078a 0x1061ab8129141e)))) (q (q (q (w 0x167c37282f1050d 0x10609480411856 0x106020801d0251 0x52a062cab30825) (w 0xbc45294109891e 0x1db20a3c24f12f6 0x18a40a541dd892a 0x2eac59f844f0ec6)) (q (w 0x66c0d782630292 0x153c0ee8207092a 0x77e3ee814a83bb 0x206c13181650c52) (w 0x12540cd81dd035e 0x5962a7821b040e 0x77661f813718c9 0x123436c81370d15))) (q (q (w 0x26842d881dd0296 0x6c40d7883f0292 0x81c24a819b1036 0x1004106854f0436) (w 0x52a09bcba502ca 0xc94074416583ba 0xe842de85a302de 0x1a143be8810850f)) (q (w 0x21040c44287850e 0x98c3be88b30296 0xa961a38a148313 0x52c68e84310915) (w 0x5401981b103f2 0x12c411780d501b2 0x4fc0a1821504c6 0x1d340bc8bb8802b))))))) (q (w 0x2d3a00ac22f002a 0x118c67b40338a7e 0x2c2c18a8b3f099e 0x16c40a4855b01f6) (w 0x270c0d8818b031a 0x1f041178477138a 0x2ab8522 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12416393279),(3,98967590600839),(5,66528171900990),(6,98967590600851),(7,657604719695413264),(8,442401),(10,102033386252904027143960609565957167557822886000718616777697189921),(11,102265051529354),(12,1126036810134601842),(14,123709621690422),(16,8781690634858913194152),(18,75264524664624667032158396),(19,977346544041123872),(24,1121528813870317737),(25,132505916629165),(26,131954348826738),(29,4827800332119499195876286886166664),(32,15100780598),(33,1458299),(35,136905372663886),(36,864758206584176704),(37,66498742205441671552966795),(43,8117490736470296862868),(44,136903694753973),(45,62871669594184056575180936),(48,123709823811729),(55,1013428126544494616),(56,75264524592556074924744849),(57,9187559530828378996889),(58,114910240563337),(59,65591900392890994256912524),(62,7600927850411183169551),(64,534852967607865303783185719431),(66,1071984270166999217),(67,14362001441),(70,1013431426623348889),(71,8188248174),(74,8486430082507760713775),(78,1103501218603802792),(84,507950),(85,549505682375163959),(94,7895728944332489056311),(97,121510464962674),(98,123709555335325),(100,65591900248762061748813964),(102,9187491980132503199888),(103,995412627986522262),(105,972877035583225992),(107,74960263545384967711875098),(111,14362820694),(115,132506251927705),(116,1116998270368292880),(120,1116998273389240488),(121,1117010363520237630),(124,8154433764214355206280),(126,1040455773166665935),(132,549504032638099518),(137,1013428677844254834),(148,15101264029),(149,102262501130294),(150,1035945575865385024),(151,91819019944070),(152,94018043199622),(153,98416089710726),(154,124804368777350),(155,333516767363113377857185609656745025486903),(156,92918531571846),(157,95117554827398),(158,99515601338502),(162,554655172902083275097735888928),(163,1013430876196266141),(164,1572910),(165,67078129041470),(166,1116958686205296702),(167,356562701026769150240463708174),(168,11275657350),(169,2474753587291223978450729214271520),(170,9187491976833968595096),(171,8486470661086043594866),(174,123709488226461),(176,1126034062429274226),(178,337600155806741832585205799319458086838304),(179,123709823770777),(180,549504031027347503),(182,132505379938449),(183,1117005970171084857),(184,36876480659243698424832029),(185,619043768323958659832521121821),(186,1121528261228503154),(187,1121528813870317683),(188,67706930132738514058747927),(190,11544125578),(191,12483649674),(192,9187577554574280925337),(193,132505715466441),(194,614087780320883600218724630575),(195,1126002723126460554),(196,41210733378196402337334442228542005295),(199,14362878139),(200,72845455328593169156866193),(201,130304544448664),(202,16643973235),(204,136353804116083),(205,9224457535222695035056),(206,1008911879848075288),(207,5755821035899322810416),(208,45944568216195854193926161),(210,8265069192108703334433),(213,136353267253359),(219,16845856882),(221,16175079640),(222,549499633517707319),(224,66498742309037108775592088),(226,15101264017),(227,779206858309255306),(228,1126034061355532402),(229,1117027411990839411),(230,102816350888050),(231,102266662445202),(232,1859699),(233,98968060182643),(234,517963990832963606),(235,292768064398032928),(237,136352327991353),(238,41210956519377665110498757545296322592),(239,1008873394659917886),(244,53332220182560),(245,1761403),(248,14497276027),(250,8117274542246364078220),(251,116562393710707),(252,1085497266461343889),(255,53332488683552),(257,4243043903368260198426),(259,2056306),(260,1013429227599626264),(262,16712114290),(267,1080966725309087856),(268,1532061),(269,16443416690),(271,545000433077911608),(272,545000433883349048),(273,4464621029225822289967),(274,10201554968),(275,118211795902578),(276,117661905338483),(277,9224471039973189443752),(278,118211661160562),(279,1753174),(280,1080947480969535511),(281,134704335839346),(282,136902151200949),(283,53332488618016),(285,63229100089403),(286,63173790476715710720688274),(288,1085498367181193392),(289,8781690634858913235151),(292,53332488683600),(303,69823841881953629843873906),(304,292766965087731744),(305,12885418039),(306,9150233614644433772576),(307,58337570689430827004280978),(308,1523775),(311,131953878491194),(312,12550643847),(313,292768064666533920),(314,292768064666468384),(315,1117027412326383731),(316,1121523315909525618),(318,436897547735916576),(322,4868323061667661309640852731199628),(323,1520415935891463930422535629525560268158023300222357585952),(324,14362271850),(325,134156258082930),(326,9150661550628016914547),(332,129757473316978),(333,1126034063369142476),(335,9224493565118152016072),(336,131956496572530),(338,8892393620596902437009),(339,69520318727069512034140207),(341,332155637935977108422569975008096533594145),(343,123709487775768),(346,9224489059319501455475),(347,972895731240714355),(351,531483586009358398),(352,544999332425162777),(358,67078129041467),(359,1099008066551611506),(360,1126036812147949749),(361,828755250638954631),(362,121502545084448),(364,9187564043225575850098),(365,15100747921),(366,1085494518890602672),(368,9224493557421235150962),(369,4464404833902378016800),(370,4501550550019692224574),(371,1071970524056371338),(373,74962255807240881402404896),(374,111611974221965),(379,1121495274805854322),(381,118211527385203),(383,549504032906395695),(384,43525720340166386731376654),(385,463918595744325646),(387,123709488226508),(388,8818557095911009960143),(389,9224471039423031181426),(390,1035949424625729650),(391,1085498914386649202),(392,1121520564580032626),(394,1085484072322023622),(396,8154438276061863305367),(400,1099010263091732652),(407,1085491215455871000),(409,121510196109427),(410,116562259992721),(414,531485235276636207),(415,1013428677843796113),(417,134704335569011),(418,123709555286161),(421,1008923428546789520),(424,1126034063368880300),(426,123709622419609),(428,1117027409843101811),(430,136904365719666),(431,9224489062066132721779),(433,136905036890226),(434,9150648013438640881779),(435,136904768422002),(441,1949810),(442,1085498366912831664),(446,16643973175),(448,1008889885924794401),(449,69518842969512725629780047),(451,531472590289027094),(463,134152969150578),(465,7895909108658951888924),(466,10469990428),(467,44131105699797613446176793),(480,995409880751325326),(485,16175079639),(486,75264524642103368145567896),(487,4169428079254035619857),(488,126454307151900),(489,67078128648246),(490,64878367170607),(491,968360241749172248),(492,136903963148402),(493,118211594018951),(495,72543703606147162779549811),(496,62266542601589535667847226),(506,137453718937781),(507,510089329938044392780948045871),(508,4501537040870077489214),(509,136903694680178),(510,292764765258981393),(511,64878568759355),(513,136349173604407),(514,136354877857907),(515,436899747295928352),(516,7932942210597533524001),(517,9150688560678224183411),(518,74962293083602625234313331),(519,9039945046393288777843),(520,16443154546),(526,616562452138032819956683571314),(527,923333041904107668),(528,436897547668365329),(529,1884387),(530,5030629386868123869389555626066034),(531,508960089509019662),(532,1116998273186873401),(533,136905641001160),(534,644071375254192175),(535,9150670558927454077101),(536,4280162589091381600311),(537,123709286916303),(538,4464643538427195088921),(541,16175079577),(542,118211392774289),(544,56826155056903920744022155),(545,118211795632242),(546,12550750365),(547,6936809037162194616460),(549,118207097659507),(552,8302003222002040750194),(554,1126024162059640946),(556,8154379716068944035988),(557,118761685409906),(558,842257801975742578),(559,9150634525732053311656),(560,864756007023673406),(561,517974436394754110),(562,7084252335878412132379),(563,12550815901),(564,136904365981810),(565,136904768684146),(566,549504032906371119),(568,1080990362594361406),(569,1121528813467705458),(572,16711950481),(576,292766415130460189),(578,549502383840485438),(591,2474746159650508610282520186388512),(592,1949819),(593,9187564043223227007144),(594,508966136890122288),(595,436896997979717657),(596,71333560143779537324466315),(597,12885418031),(598,119307481538614),(599,864758206584176687),(600,1007731),(601,9224214303453918412915),(602,4243165518152532975645),(603,119311172780147),(609,1121520016770416754),(610,8855446079355061403737),(611,63229301284926),(612,1013428676367589528),(613,1080987069696835665),(614,72542633375179229123436558),(616,102815948423283),(617,8855364963981951746095),(618,102262836715574),(619,6494033120253912924299),(620,136903963025522),(621,1126036806443360370),(622,15503843442),(623,1008892088638881825),(624,1121515066552057970),(626,4058639516323945988113),(627,1126020866075172978),(628,9187496483181502464114),(629,75567051177358762083565682),(630,136903694557298),(631,1085494518622118002),(632,16175128690),(634,117110606110834),(635,75566018132654741121024114),(636,549504033309048879),(637,136903963377778),(638,864770299802165273),(642,549502383840616510),(649,968391028141899890),(650,118211191816345),(651,75567051303465599165218930),(652,4464643554371925901368),(653,64878904459326),(654,1085494517749588141),(655,8265073695707928616993),(657,131399827767358),(658,5608364176900025147424),(662,1117015860944019485),(664,1035941172181123134),(665,864758206584176695),(668,105565599522880),(670,549502383840280631),(672,1080977168454828094),(673,1035894992222928958),(674,13825335358),(675,549499634591449143),(676,1116959785515597886),(677,927806400531775542),(678,8744265651027836411951),(680,927808601366970415),(681,1116998822540845208),(686,909419),(687,7084081199093578727486),(688,16846291034),(689,1117014218187129037),(690,8265109705263225643104),(691,67707778701016043375304728),(692,105561371451425),(693,8854986657764559667262),(694,1013431425146626201),(695,8188248118),(696,131949583581246),(697,14362239030),(698,436899197539844125),(701,414381199000559645),(704,436897547668422673),(705,1116994969887686710),(706,4501550554418610970686),(707,1116959785515204662),(708,508942496047685664),(711,71939572733228475556675718),(712,66498742439654141279289496),(713,16175079631),(714,126452091969575),(716,1035908187906162790),(717,10336018579),(718,8892344052411752841294),(719,136904298930380),(722,8892402627797499715784),(723,1080944184179867760),(724,702641815480746012),(725,1085497268072161446),(726,1121523864255864985),(727,86321730314382),(728,1008911880117420065),(730,4464621008333423632416),(731,16174211127),(733,702640711069343769),(734,4464643554371925893176),(740,869298093518168209),(746,8855486620552029077654),(763,80273610948714),(769,8855365002463449587776),(779,6789199049178161004692),(780,842253403660337206),(781,837749804301860922),(783,136903694753961),(784,927821796849270862),(785,806210858115325990),(787,837749804301860987),(788,15033393248),(789,1008886590141939808),(790,16711950543),(791,4464621029226963206169),(792,436896997308817433),(794,3948067152569081397327),(796,1121523315305357481),(800,134155184119995),(806,864790096045736000),(815,136904768495797),(823,9150593984536695742522),(832,1121528814205984994),(835,12953542813),(839,4243161012903638130713),(850,4464621029226292305958),(851,3947959048583220944910),(852,1121528813870096557),(853,15436791927),(857,9150670554527864299720),(872,126451823632439),(881,1080969473349263407),(882,14832836817),(883,113809789468807),(884,1116998268892332096),(885,16108011631),(888,869296444452053127),(889,119311441690777),(893,58032498107127562383130638),(899,1080949679992873053),(900,10268819591),(901,869297544836251801),(902,1523758),(903,12483256427),(904,864774697379110967),(905,14430101639),(906,12952510513),(907,16643973207),(908,16644751479),(909,16644882551),(910,136904835883177),(911,7637848342013284106256),(913,118211527385238),(915,10537255051),(916,102266997989522),(918,1040449725315334289),(920,106115355795602),(921,123709018415257),(922,132506252411087),(924,14429659278),(925,14429667481),(928,7600923328667667882031),(930,132504104665257),(932,990898031430893708),(934,8265006138415116664865),(936,864771402066083904),(937,837755852756664378),(939,15101264079),(940,1040449725382910154),(941,1007670),(942,13825335350),(943,15101190297),(945,15101305032),(946,137453719003309),(947,16107815023),(948,8781582536372087013514),(949,71939609680764767179522183),(951,137455329837229),(952,1116998823077904536),(953,126453501845520),(955,80273610948662),(958,1117015865775882297),(959,13892821131),(960,13893066891),(964,864793943195304000),(966,12550611091),(968,126457662529583),(969,1949883),(970,126456320417850),(971,864771402401169472),(972,15436726383),(973,102814740168794),(974,12885426239),(976,136352327721024),(977,136354475204704),(981,1130536013192208592),(985,8301989706254349369408),(986,15101255803),(988,1884271),(991,132504104575133),(992,16174817453),(993,1523835),(994,927847083804196911),(995,113262583472192),(996,14429921343),(998,121508115734677),(1001,1116958682647896093),(1002,9150593946049359388705),(1003,1966191),(1005,123152752181295),(1006,15033294944),(1007,1040445877024571527),(1008,15101264077),(1010,517946946456313882),(1012,102265051635847),(1015,8265006121922442493985),(1017,16779190479),(1020,8264843959344669401113),(1021,14429937811),(1023,549504033309073455),(1026,136902151110825),(1027,1116998267818156087),(1028,4464503913093844484121),(1029,544988887064903712),(1032,4888650045273050160951217225138208),(1033,1116998270905163831),(1034,7932780074412939157537),(1037,132505379938511),(1038,702645114417717281),(1039,15436013655),(1040,13892763783),(1041,9150670554528199860422),(1047,463901001410535438),(1049,121510196510920),(1050,9150666030585996312720),(1053,132505044328583),(1055,1085497268072218825),(1057,1040455773166624919),(1058,118207634554904),(1059,1040455773166624934),(1069,1040455773166624902),(1071,113259899117592),(1072,74962293218737005958660296),(1074,16643973226),(1075,123709890961623),(1077,1013428127551529110),(1078,75264635363109005894017224),(1079,1040449725315760270),(1081,132506252443863),(1082,11476779147),(1084,15101255888),(1089,123709622509772),(1092,1013431426354913487),(1093,132506252378321),(1095,10335953035),(1099,557138306461838821665126088838),(1104,15101296841),(1108,1121528814205788361),(1110,74960263297668294092652576),(1112,118761685377159),(1116,13892763787),(1117,9224471038323385139356),(1118,75264635291046463315312792),(1119,13892796561),(1121,16107135088),(1124,123709823754385),(1126,1085498366040187053),(1142,1071971074416623761),(1143,13892763793),(1145,8523368657784717566090),(1146,86321730297995),(1149,12953518237),(1151,16711950544),(1153,72844901764127625510502540),(1154,1121528813870252205),(1157,1040450275608019079),(1165,2914864813214439653390),(1169,14429593735),(1171,1035907082286850064),(1173,1126034063435989165),(1174,508942495779250208),(1178,12482764855),(1184,1085498367919128681),(1186,1040450275608510671),(1187,1121528814205984976),(1188,1228939),(1189,4169256924873861890073),(1192,117658080182418),(1199,118761685926041),(1201,16779190503),(1205,16779108559),(1209,120956816359563),(1210,106114483200145),(1211,105563317329944),(1212,14564352151),(1214,8117522241875204046988),(1216,7584211006),(1218,810742502202146832),(1221,123709890822301),(1228,132506252443793),(1230,1126034062026694813),(1232,14832697501),(1237,98967590625448),(1241,8892402627248079315142),(1242,1040449725315375251),(1243,118210050629785),(1245,132504104698001),(1246,132504104444049),(1247,98967590600758),(1249,1085498367919333575),(1250,1085498367919333552),(1252,126458870554720),(1254,8264974609920868843616),(1257,508960090113040416),(1260,123160135016604),(1261,132506252443860),(1265,65289816507438526236926088),(1266,9187564043225576104141),(1268,132504104665233),(1271,1126034063436251341),(1273,136903762043084),(1276,136903761952921),(1277,136902151110809),(1279,75264192600716640591208649),(1287,909366),(1288,8486466157489234174016),(1291,1044962122311327951),(1292,68010047157495888950247560),(1296,1085481323207377038),(1297,11275657359),(1298,119311374639250),(1299,106115422847129),(1300,16107036726),(1302,121510599155912),(1303,106115422691473),(1311,13624262795),(1312,130855776862347),(1313,9150634522432981614804),(1315,103916332540050),(1322,12550643854),(1324,123709286916241),(1325,102814740168758),(1326,123709823770769),(1327,106114684625049),(1328,106114214731921),(1330,106115020071065),(1337,1022375945392742442),(1338,481935743771074586),(1345,14429569159),(1351,8265109701964690702432),(1352,9224457520926627954845),(1353,98416425255046),(1358,12550643862),(1361,1071983720075411590),(1364,117657945956491),(1365,968379483135492160),(1371,299617156619161784526542594073),(1372,837768498281513018),(1374,98967590600794),(1378,516155),(1380,1121528814205984944),(1382,936852637952909448),(1383,121510397894802),(1385,1008891537675518010),(1387,74962293209714411527602344),(1388,9150593952648576835612),(1392,14429692051),(1394,846763051541749900),(1396,1121502422503882887),(1401,16175194339),(1403,6936818046562083356826),(1407,106115422896298),(1408,1085491220020134100),(1410,9187577554575019221164),(1419,1099008064873668765),(1422,1117015867252736089),(1423,481939042305957930),(1426,126456320352314),(1427,132506252288153),(1431,1080977166776803382),(1436,123709488234700),(1439,13825335343),(1442,10268844167),(1443,941311152100073542),(1444,13825433678),(1450,131955220668463),(1451,128108205834441),(1454,7084252339176946802713),(1455,936828446616674440),(1462,1126032412759138461),(1464,1013431426757615773),(1469,134156257820859),(1470,995413729243398294),(1471,842257802512646278),(1473,10201063448),(1475,136904298914000),(1476,810742502202212376),(1478,98967590600810),(1480,927840490828922958),(1481,1035941169227751463),(1483,15435948079),(1484,481917598943272974),(1486,16712081601),(1490,63),(1491,136905372475561),(1496,134156257861819),(1497,1121528813870399656),(1498,12483256435),(1500,517946396499173398),(1501,102258205646891),(1504,8264843986837359870045),(1505,1008905284121591904),(1507,47153494062834282639663137),(1508,54408008319310177917214753),(1509,702645114417979425),(1510,1008911879848673313),(1516,137451571470493),(1518,113812004118673),(1519,10537345171),(1520,10537279627),(1521,137451907014813),(1522,648567828726947869),(1523,1080990361922691111),(1530,7600923328665922953231),(1535,136905372737756),(1539,136905372737757),(1548,136349911801884),(1552,116010960453811),(1558,4169401059855294529565),(1559,810742502202245148),(1561,1121530463137374361),(1564,707150363447312490),(1567,12885909568),(1569,8265069192107898028065),(1571,864776896872423488),(1573,1085498367650832557),(1574,98967926169768),(1576,15436013683),(1577,355820107844632593),(1580,864776896872398881),(1586,16644006008),(1587,15436046438),(1589,12483256374),(1590,1080966172666880043),(1591,12953493657),(1594,106115422855313),(1596,8855301930079440609313),(1598,136355548946544),(1600,1008911879848984609),(1603,54408008319310178454085665),(1604,12953428113),(1605,136902151053457),(1607,7600761203479598972961),(1608,8855139800492855271457),(1610,56826155056903920744022156),(1611,869295894763380881),(1613,131953878589552),(1616,1040450275608486038),(1619,1080994214576455824),(1622,13624287371),(1624,53198934853679317580349574),(1625,10537320587),(1627,544971292731113504),(1630,837748703783444496),(1631,102264246067216),(1639,123157785567328),(1640,3948017612972643278877),(1643,4169428084752130891790),(1647,113809789468817),(1649,7084391982655930638369),(1650,102814740168732),(1653,7674750842310646415500),(1654,1116995522328051832),(1657,1008889889078911009),(1658,47153494035810483368894497),(1659,864770299802632225),(1660,1008885488482263073),(1662,136902151151773),(1665,702645110793838625),(1666,8523368657784717525126),(1676,13892788359),(1678,13825335386),(1681,8265069139327850340378),(1682,132504104640657),(1683,15436013658),(1684,4169428061659701846030),(1685,657605269786771562),(1687,707145415577878634),(1690,15436013674),(1693,131956831346800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7c15dc25d13b1 0x72c155857d051a 0x11dc0a180150522 0x6ec3e082630b6e) (w 0xd7c15d82b4802b 0x52a146c29108ee 0x288c2d582b5972e 0x5242ad80f5021e)) (q (w 0x27140d8818b0b62 0xa440e5828d0afa 0x16dc23b813f0286 0xaee3e082630962) (w 0x16c41a081b115ad 0x50c0e58295162e 0xbc63e08477027e 0xbce34887d30c21))) (q (q (w 0x16c40a481f90aa1 0x156c58b818b060b 0xaec178837906f6 0x12c42db8477002a) (w 0x560dd87c104c6 0x16dc15dc5510291 0x6c40fc82630962 0x2c5c198c5b108ee)) (q (w 0x138c0dd87c108ee 0xafc34d4347802a 0x16ac36686b71046 0x43c02e8a23105e) (w 0x16c40a4855b01ea 0xaac0d181b10316 0xa342be89c51386 0x5427183470522)))) (q (q (q (w 0x16dc23b813f0376 0x156a00ac7c104c6 0xb24161835f0f56 0x9dc23b8b1704ba) (w 0x62c1af40f58286 0xa5416487ab0982 0x11dc37283710ac6 0xa464458a42851b)) (q (w 0xcba155c7c10661 0xd241aa87c70b76 0xa4414982ab066e 0x62c25d88cd0296) (w 0xa343b7855b0afa 0x50c00a827701ea 0x98c25885b708ee 0x9341b240158f82))) (q (q (w 0x11dc00a828d8286 0xa4658e87ee802b 0x14ca155c7d50d21 0xafe0d781490926) (w 0x14e46678127197d 0x20fc24886888587 0x49c14a881b0296 0xcbe10385550436)) (q (w 0x270c18d842d0d85 0xc6e14a881b107e 0x52c41f84910b9d 0xc6c19782951036) (w 0x86c2db82bf1886 0x5423b82070aaa 0xb0c0a482630346 0x11141618523035e))))) (q (q (q (q (w 0x50c0d78c4d04c6 0x15641f885b7027e 0x6be00a820708ee 0x1f740cd84950311) (w 0x52423b82070b6e 0x66e23f819a8313 0x6240cd85690295 0x16dc0d7828104c6)) (q (w 0x541038477045e 0x5fa0c4c7c10b62 0x14c0cb8be117b2 0x27641a08ad68337) (w 0x11dc0cd41af87e6 0x6c40d781b1040e 0x86c2ac813f0312 0x5423b82070aaa))) (q (q (w 0x2b5c5ab84c08313 0x6be1f482948337 0x30fc15fc1170449 0x60c3cc814b074a) (w 0x105c0d7851d164e 0x98c0c483ed1116 0x15642aa821b0f82 0x5410385b708ee)) (q (w 0xa64445819a8307 0x2b5a0c4c477027e 0x4fc0c88acd005a 0x33c148402d8316) (w 0xdac27b81c90122 0xb40b6821b0516 0x62c10a81890b62 0x60c126825d04ae)))) (q (q (q (w 0x4fc0a18015040e 0x45c342401588ee 0x6743f78ad90752 0x3541b7895e819f) (w 0xb3206ac0b50de6 0x3540b641838c4e 0xb41a082f3019e 0x85412e84770b62)) (q (w 0xb609f814304ae 0xb2067c11b001d 0x1f04299402d8796 0x6261e5801481ab) (w 0xdcc2ac84970185 0x270c15b4191840e 0x4120cdc3ef1342 0x3d40cd855b06b2))) (q (q (w 0x50c0d8818d0b62 0x11dc0c8835f0afa 0x4ec25484d68337 0x4fc0a1895f0172) (w 0x103c3b5834b042b 0x156c13b836d0816 0x8541ca421b8286 0xdd41b585b10ed6)) (q (w 0x744178821b07de 0x66c20689c5085e 0x11dc0c8835f0afa 0xb40c487c10323) (w 0xf2c0c84015802a 0x6464a4813a8313 0x65c029833d18b1 0x5bc0a4817f0926)))))) (q (q (q (q (q (w 0x16dc23b81b103f2 0x204c3c684290012 0x3fa0bfc7c1002a 0x26c070841f08b2) (w 0x204c0f9817f0b62 0x3fe3e080150efa 0x2db42718431040d 0xb920bfc4770ab6)) (q (w 0x268441d819b8f8e 0x86429c842902fe 0x16c41558cf7024e 0x624117826301d2) (w 0x2d1400a87c10efa 0x1f0440980ff0322 0x21d40cb40ff802a 0x11dc0d88063009a))) (q (q (w 0x5fe248814a809b 0x14e44d085ab054d 0x864071804f0202 0x13407485b1024e) (w 0x2bc09d814902a2 0x11dc09f80ff0166 0x1df440982630b6e 0x204c21d87c1002a)) (q (w 0x66a026c0150f82 0x16c40fe81f90a72 0x11dc21d82f30efa 0x98c0c5825d049a) (w 0x8bc00a82571026 0x19ca00ac04d005a 0xb633585fd023e 0xc12026c1690291)))) (q (q (q (w 0x2e7413185b708ee 0x9343e1818b04ba 0x301c5ff404f802a 0x13e00a804f01ff) (w 0x1e641b184b10a65 0x16c40d881f91592 0x16dc00a8b9d009e 0x115c152410188ee)) (q (w 0x5444d0807082a3 0x11b40a4407188ee 0x2e740388cf902a3 0x12c409385c30313) (w 0x1c410c847706c6 0x5408085b7009e 0x19ac0a8868a80e3 0x11dc1b184b100e2))) (q (q (w 0x2e7402781010432 0x19ca038c5b7002a 0x86403886850312 0x12c45ce85b70202) (w 0x5423b804f06c6 0xaea00ac01501fe 0x98c2db80251036 0x156c27984b1173a)) (q (w 0x2eca012c47706c6 0xbf4298804f827e 0x16dc0e88025008e 0xd8c2588b9d04c6) (w 0x14c2012c25d08ee 0x97423b83630962 0x13a038c04705fa 0x16dc038810183a2))))) (q (q (q (q (w 0x98c12e847706c6 0x22a42984071973a 0x1c437289051342 0xd8c13184b1004a) (w 0x9742db8477173a 0x26ca038c0f5004b 0x15f40e889a11386 0x11dc012825d06be)) (q (w 0x1f1c0fe8bb881eb 0x62605389450a66 0x19dc3368b471021 0x98c0c4866b0852) (w 0x34740a54189928a 0x12c41ca89450312 0x19bc28c418984c6 0x10a42f080e70ce6))) (q (q (w 0xa342db82c10862 0x156c01284e30f82 0xdfc23b825d01ea 0x4a42de86b48323) (w 0x16dc0c8868303fa 0x156c27180710f82 0x4a623b825d01ea 0x8bc1c882970311)) (q (w 0xa3400a85b70252 0x1c41af87c10afa 0x940a181cb06da 0x11dc12e80f50ab6) (w 0x25140d5814a8253 0x1afc33e80bd04c6 0x138c0e5836d0252 0x16dc0a180f50ab6)))) (q (q (q (w 0x1f0423b828d0962 0x1c6038802504ba 0x98c03882b50291 0x1c62db84b10f82) (w 0x30fc11781fd0b79 0x52c05ec1eb0c52 0x138c2ac83ed0b6e 0x97403882070aaa)) (q (w 0x5245cb826308ee 0x16dc0a48b97029a 0x13c2012c263004a 0x963e0802500e2) (w 0x182c34584810ced 0x3d62ae814a80e3 0x16dc07a412984c6 0x112410f414d84c6))) (q (q (w 0x14bc3e0814c8313 0x5344038070829b 0x14fc3e08025002a 0x19dc06e820280e3) (w 0x9435c860b0d16 0x536103853f0f82 0x14bc3e085b702a1 0x2c940a5414d829a)) (q (w 0x744038804f029a 0x16dc297853f040e 0x352027c7c104c6 0x522038c4b10b6e) (w 0x3563e08071172e 0x19aa0a6c4650d05 0x5120a8c42904e6 0x1afa0a2c263046e))))))) (q (q (q (q (q (q (w 0x8dc3be40dd81ba 0xc7c1ee82dd028a 0xd7c0c58495119a 0x3540128101051a) (w 0x11dc00a87c1009e 0x5bc11086a2828b 0x1c424981488323 0x9940a440718f82)) (q (w 0x6440fc87e5029a 0x5143b784e300e2 0x62c25d844902a2 0x4041af828d0472) (w 0x16dc23b80d5092a 0x1f041318025002a 0x7f41104071809e 0x35406e861081ab))) (q (q (w 0x7fc1ce851681bb 0x424023410195e6 0xf74106810106ea 0x10ba080c4d90f86) (w 0x1f0413185b70a46 0x184429682368213 0x311c11b4145863e 0x542db814501aa)) (q (w 0x12ec22487c1004a 0x42424a84bd063e 0x354342414588ee 0x12ec22481450d96) (w 0x16dc23b8109092a 0x11fc16641098f82 0x51623b8363119a 0x51437284230a2d)))) (q (q (q (w 0x42456484d9041a 0x13c2db84770f86 0x35a084c21d00e2 0x8740c88741050e) (w 0x35e25c84490292 0x35c09b84390629 0x6c413180150b6e 0x12e417483dd0f82)) (q (w 0xbbc43084ef045e 0xfcc03889d906c6 0x62c2ac855506ee 0x9402784770212) (w 0x35c06e814c81af 0x1f042db84b90892 0xfcc177807106c6 0x1564012855506ee))) (q (q (w 0x13c23b81090316 0x16dc10e87c30a46 0x319206bc7c104c6 0x376131814b017a) (w 0x4263e085b708fe 0x19f40c5894101a9 0x16dc23b80330ab2 0x1f0c07a4137809e)) (q (w 0x1b620a2c2630cee 0x52c224855d01aa 0xfcc17781dd0972 0x5141268b7b06ee) (w 0x9400a85b708ee 0x42409b87c104c6 0x30fc07a40d581ae 0x98c2db80d50d16))))) (q (q (q (q (w 0x40433940d58f82 0x1aa4126818b0cea 0x11dc06b80d506c6 0x1f0413180150b6e) (w 0x19d206ac071009e 0x62c12686a90202 0x35c214827281af 0x35e126866b0ce6)) (q (w 0x2b5c18f801505a9 0x62c01289d9027e 0x138c23b828b1256 0x426027807101aa) (w 0x1f0c08481290d89 0x354271892b049a 0x4262db87c1009e 0x35c35a81730c0d))) (q (q (w 0x24ac23b828b07ba 0x18240b986b68253 0x42435481290202 0xf74126818b01ae) (w 0x354271828b1256 0x9400a85b708ee 0x1c402787c104c6 0x35e23984d881ab)) (q (w 0x16dc080c7b90295 0x4a63e0810984c6 0x4a209bc51d0ec5 0x87406a81370f86) (w 0x35423b82991116 0xb24260412980e2 0x62c4458b0115ae 0x13c09f81290ab2)))) (q (q (q (w 0x35406b84770532 0xcc0a8412980e2 0xb8c230403381ae 0xcc3b1883f0f72) (w 0x16dc00a82630252 0x35423b82991116 0x204a09bc7c100e2 0x4dc34882730e66)) (q (w 0x11dc14c87631116 0x354094803301ae 0x543e0826300e2 0x1d8c41f81088067) (w 0x15642aa83771116 0x11dc0198239009e 0x1f0461f40d58f82 0x188c02140d781aa))) (q (q (w 0x35406b859518ca 0x222c3b1883f0292 0x13c2ac855506ee 0x11dc019823906c6) (w 0x61206ac7c100e2 0x8bc192814b017a 0x16dc35980c302de 0x1df40a484e304c6)) (q (w 0x201c2ae81b101d2 0xfcc1778ad70f82 0x276409f855506ee 0x94027855901aa) (w 0x11dc019823906c6 0x12540b240bd80e2 0x16dc403855d017a 0xbbc3e08263002a)))))) (q (q (q (q (q (w 0x3542aa837707e6 0xd8c012804f0ab2 0x1c423b80330472 0x15742de86d8817b) (w 0x77411785330fba 0x35e131849509de 0x2f406b8b9701b9 0x3541f982ef0292)) (q (w 0x15541b184e306ee 0x1c401982390ab2 0x5401287c1009e 0x36200ac4770b6e) (w 0x17ba012c6f10052 0x141c2588b8301ea 0x1f7409185d08053 0x26ec49a84c70aba))) (q (q (w 0xa4008818f04b2 0x752019c3ed010e 0x15dc4c086bb098a 0x23c0438011015a) (w 0xa428384b10066 0x752019c3ed010e 0x5e45dc87110182 0xa43a68011010e)) (q (w 0x8641f68033010e 0xc5c65682de8053 0xa541518067066a 0x2f8449187508067) (w 0x1a1427e804f95c2 0x1c601483ed033a 0x26ec05484f90b4d 0x9642588be11246)))) (q (q (q (w 0x23ec3e48ae10a12 0x30640a862a817b 0x30206aca830222 0xfb406a8b7d07b6) (w 0xfbc57081f707e2 0x2f60148011017a 0x1c9c01b84470881 0x2b8447d80bd01c6)) (q (w 0x2a3a05ec2590052 0x142402640c18172 0x1a640088ac50962 0x49410c80330e9a) (w 0x2f40ce807119e6 0xfb41f783f10052 0xce09287f88053 0x6740198b5d0d09))) (q (q (w 0x1363ce855e8067 0x13433f80670781 0x167c15e88830332 0x4542e2834514b2) (w 0x17fc2f187630d06 0xa401983e907ca 0x2aa401c810a809b 0x118a038c05b00f6)) (q (w 0x18042fc84930956 0x2d7c02d407b80ce 0x1774249846280b7 0x1ec08b85e512ee) (w 0x2964043805b00ce 0x207401981c50596 0x1d8c68181c51106 0xf941f4804d103a))))) (q (q (q (q (w 0x131a026c0290066 0x2e943868067167e 0x220c0388087031e 0x1d8c0e28a590596) (w 0xfa41f2804d0052 0x181408a85e880b7 0x12d42e140718b96 0x1ee08a8087031e)) (q (w 0x1ec05ec2fb1671 0xfa402683dd0ec6 0x2f203dc02900e2 0x149a05ec76307d2) (w 0x9fc308854f08a6 0x1ee45dc81f30402 0x2b42fe8ac50a7a 0x1d8c05e8087031e))) (q (q (w 0x134258801100f6 0x178203dc02900b6 0x21c0c783530af6 0x1c403d82af0bb2) (w 0x13401483dd00b6 0x324427c84de80b7 0x5a426f407b9a4a 0x17f44778ac5191e)) (q (w 0x46428487fb0172 0x1e40b18282817b 0x1ec64381b300f3 0x3b401c85fd158a) (w 0x2f42d48063021e 0x322400885091246 0xe8c347407b8232 0x12c4302807b010e)))) (q (q (q (w 0xa402d80110232 0x12d435a407b809a 0xf74043818f0ce6 0x1ec303804d017b) (w 0x348a06bc02900b6 0x304477810d01b6 0x11b436240d98d6a 0x4428484df01bb)) (q (w 0x18c0878ad301d3 0x35c49184b101b2 0xa402d83dd00f6 0x178425a85e880f7) (w 0x17642b38087031e 0xa402d83dd00f6 0x454303404d809a 0x1345e585cd0bd6))) (q (q (w 0x181a014c02900b6 0xf6c569405b817a 0x1ee05a810d0e72 0x14d428480dd0c89) (w 0x2d4086833300f6 0x16e008802900b6 0x1b9418c87e507c1 0xe7406d87cd01a2)) (q (w 0x1a4265824880f7 0x43408780af178e 0x6d407c839d00f6 0x94c5e482d302be) (w 0xa0c11c8257048e 0x4401483dd04fe 0x14f203dc5b100b6 0x2f243e087d70962)))))))) (q (q (q (q (q (q (q (w 0x1ec10582050002 0xa42d8801100b6 0x1ee5d2857080b7 0xdf40a540bd8f82) (w 0xa402d84b1019a 0x167206bc01104d6 0x15b40df40d9836a 0x2f406b849301b2)) (q (w 0x334008837d18de 0x1c34014805b0962 0x30bc0b88ab881af 0xa0452f8239157a) (w 0xdf463780bd01ae 0x16c25880cd0022 0xdf405e8a270052 0x12c401480cd0022))) (q (q (w 0x46c61740bd80b6 0x2a066c64d130a 0x84400082f30a8a 0xf1401789e30eae) (w 0xf9401480cd035e 0xd42005c0bd00b6 0xd42017c14101e2 0x504017889703c6)) (q (w 0x7840f38896805f 0x2c9c01740cd8282 0xb1c06980b3019a 0x2f40d783c50e66) (w 0xa402d800b07ca 0x15843b38462805f 0x21c3af8b27005e 0x6040088263011a)))) (q (q (q (w 0xb1c06980b3019a 0x6bc1e28733058a 0x16c00583e5017a 0x5ec0e3400b8052) (w 0x50c3c684d1047a 0x12c4269402f8e66 0x141c000802f0e1a 0x234163808713c6)) (q (w 0xf143998b270ebe 0xa40058143035e 0x122000c05b07ca 0x1a2a005c63b0926) (w 0x18ec249805d0df6 0x1e5c03285c5064e 0x1a2c0a786828053 0x18c32a8c3f0016))) (q (q (w 0x1743cb80290ea2 0xa650785428017 0x141c0ca89f3045d 0x161a017c4b10ade) (w 0x251c01440498962 0x1974191866508ea 0xc7c01784b1003a 0x16e07e8c508053)) (q (w 0xbc14981d107a6 0xa432b82690962 0x7a42b982690092 0x7432e8011073a) (w 0x12600889d28053 0x195c0e8805b0a35 0xa4c54886650092 0x283c00e865d051e))))) (q (q (q (q (w 0x93c29f8573073a 0x2e9401784ad0052 0xa667a8750803b 0x3c31581270ea1) (w 0xae01580d0805f 0x8da024c3b512bd 0x10c0a5405b87c6 0xa4c2be829a811b)) (q (w 0x3365d28470817b 0x105a06bc6d10f29 0xb7a06cc1671112 0x37655483610526) (w 0x372078c29306c1 0x25ac06640dd8126 0x81c06e81eb0fe6 0x3741c5838f056e))) (q (q (w 0x1ddc286859881eb 0x1a451f40f99a0a 0x24c07a80f901fb 0x3d606e838b0176) (w 0x402084c85b18a1 0x89c0e881091086 0x2ec5d281eb01ea 0x3f416f40dd81ba)) (q (w 0x24c06e80b501e2 0xc7400d8aa281bb 0xe3c1c3822e81e3 0x3d61a780a7052e) (w 0x8a407a84fb0e2d 0x24c1c7822f159e 0x1a409a40f592f2 0x1264078831d0036)))) (q (q (q (w 0x3c606e80f50126 0x166428684910119 0x2a40498a930eee 0x148a046c0f1174a) (w 0x1a418e80fd974a 0xd82080c0dd01ea 0x7c41198acf017a 0x64c5d841098086)) (q (w 0x13b418884e10426 0xd74394820d07f6 0x1c6c35580b507f6 0x288421181090202) (w 0x25e40498069063a 0x3c607880dd01ea 0x2b3c1b0836d0179 0x1ac05d831d1442))) (q (q (w 0x37404980f1011a 0x125c14d408d81ea 0xdac14983430afa 0x2f6049808d03ee) (w 0x23cc07c817f0b31 0x2ec05e831d00d2 0x2a404684b10452 0x2e9406e897901ea)) (q (w 0x12c42a1408d8126 0x2f60fb80c28127 0x276a06ec20b0e89 0x3c6149828f1316) (w 0x16dc5628ccf03bd 0x328207ac6730cba 0x27cc07cc945011a 0x3e2084c9e50203)))))) (q (q (q (q (q (w 0x8fc13041178766 0x13ec4f789f28253 0xd3209bc20d040e 0x1d7c0a3841501ce) (w 0x39e1f688a105b6 0x195209bc0c3026d 0x5163ce86890a8e 0x7fa0a3c4b10a91)) (q (w 0x19c01d41498752 0x107438e83668077 0x53646488828297 0x1c6c257414f8826) (w 0x13ea0a8c6eb04da 0x1e64047415f87ba 0x24e5d2809282c7 0x7fa0b2cba503d9))) (q (q (w 0x19044ce8c790e0e 0xe740db820d0776 0x5be0db896a82cf 0x1b720b3c0c302cd) (w 0x2e9433284930156 0x5c417e816682e3 0x2e9405486c71186 0x5c618f824882cf)) (q (w 0x12120b9c491011d 0xeec22d4179974a 0x23a0bdc37d0a12 0x326c166417f8ece) (w 0x6063eb850f0cf2 0x2e9405486eb0679 0x1410b86790d76 0x1abc0bd859b136a)))) (q (q (q (w 0x81c26d41858cca 0x1410b81808323 0x6062cd81850cca 0x2e9464d850f0a81) (w 0x2e9464d8540830b 0x85c0c286af02f6 0x604332859b000a 0x6160fd83fc8303)) (q (w 0x6f20c9cba5156d 0x2e942634197974a 0x6610380188333 0x75a0cdc3f10e91) (w 0x2e9413a41ab974a 0x6c65d281ee835f 0xfe20decba504e5 0x2e9405441bf974a))) (q (q (w 0x71e5d288088153 0x127a0e5cba51235 0x2e942c241d5974a 0x2ae5d280aa83af) (w 0xbfa0eecba509f1 0x2e9428d41df974a 0x5a65d2816883c3 0x2520f1cba50a91)) (q (w 0x2e942b54095974a 0x7b65d2850483cf 0x3ca0f7cba50a79 0x2e942a540f3974a) (w 0x51e5d2814683e3 0x23a0fbcd3b0199 0x230c04741fd83d6 0x84605d810c8407))))) (q (q (q (q (w 0x59210ac0fd0afd 0x30c27d41658386 0x5bc46181f68387 0xecc63e817e82df) (w 0x5bc34f88c302ce 0x1a7c249820282cf 0x13ec0548c7d02de 0x59e0b780c302ce)) (q (w 0x139a0b7c4010701 0x14fc4ce41f7840e 0x2f605e8ace8407 0x10d20f6c48903d9) (w 0x14fc115421b8a02 0x7060a181c0843f 0x64a110c50908d9 0x207c1c1419389fe))) (q (q (w 0x8ae00484408453 0x8ba119c17901bd 0x3144047417982f2 0x31445cb81e0847b) (w 0x9265da808e847f 0x12fa12ec7c3011d 0xe7413e41898312 0x6f611c81bc84c3)) (q (w 0x1752131cb3f011d 0x5d2132c46b09da 0x3a134c259173a 0x26f43eb41a18342) (w 0x2f342ae81190c16 0x1744200855d017e 0x17da05fc1230aba 0x1dfc05f85ef17be)))) (q (q (q (w 0x34642f7426b8aba 0x9ae05f855d04d6 0x2e42139c4930151 0x2d543df8a6501ba) (w 0x9ac42f80a90926 0x9444c2426b817e 0x15742e8427584aa 0x4742ae860a84ef)) (q (w 0x147a135c26b04ee 0x1dfc68c800f015e 0x2a424985c70b62 0x100413580bf033a) (w 0x346428f875084ef 0x1f1a13ec7c71172 0x2cc05787510efe 0x16c413b812704fa))) (q (q (w 0x2fc200826b033a 0x9f60b4862084ef 0x23a0c1c1830c35 0x2fc04742838d56) (w 0x1dc412385fc850f 0x30c30281f70a76 0x46405f86110156 0x2f40e440ab8022)) (q (w 0x1cc427a841107ea 0x23ec34382590aa6 0x78410380ab15c2 0x2ae008837d017e) (w 0x181467283ff0bf9 0x2f2c0338923021e 0x441be8119017e 0x248c0c140bd8156))))))) (q (q (q (q (q (q (w 0x60e3bf8ae117ba 0x72600788151041 0x2fc570877f0306 0x2f4008837d0246) (w 0xeb427540ab8156 0x60e368808e817b 0x2e439881ef0031 0x8743e188ef011a)) (q (w 0x2b843bf81c88517 0x1d4c2fe41c99796 0x248c145810f19ca 0x2fc00881c900ce) (w 0x72605581190246 0x17f463a8235190d 0x39413342359916 0x2b844ba89ab1572))) (q (q (w 0x322c08c823519fa 0x14240f042358156 0x33f428482f684cf 0x322c0088975050e) (w 0x2ac11a821d0f86 0x8743e182868517 0x174213428d846a 0x1a9a147c0b90222)) (q (w 0x32c40d180a900fa 0x16a4031810f0072 0x183430582d7051e 0x323c302828d0b6e) (w 0x248c64582350516 0x72405581190022 0x4443938814846b 0x1efc0da84a28517)))) (q (q (q (w 0xb5c18085d305b2 0x14243b985cb0ba2 0x41c1ca428d99fa 0x70464a8227075a) (w 0x9d44c28281031a 0x2012083cae119fa 0x784061810704d2 0xa2c02e828d017e)) (q (w 0x8d45e581c90b8e 0x2ae00881230156 0x2fe20085671795 0x9ac083c2670021) (w 0x48e05580bf07ae 0x68412a803d0455 0x2b8430f88b11712 0x2fc67e83d70516))) (q (q (w 0x1ac0d0418d8156 0x3dc0cd41c18efe 0x2054574810d04fe 0x28c4b980570342) (w 0x33f40c683ad13e6 0xa2c0e081230186 0x2ac05f83d715c2 0x81c1fa855280af)) (q (w 0x30c02b80a391f6 0xf5c14581230382 0x15e05580bf15c2 0x1592055c2af0bd5) (w 0x208431540bf95c2 0x3de570877f0182 0x30401b84470455 0x96447d810d021e))))) (q (q (q (q (w 0x5d406180a28247 0x964140844b01ea 0x38c31580d501ee 0x15c05f8ae101ca) (w 0x18aa06ac0570246 0x8743fd8ad3111e 0x104445d40f59246 0x333c0748443040e)) (q (w 0x3a639880570ce6 0x322414089cd04fd 0x173400480f501d2 0x2ac06a8607022a) (w 0x94c5e1400980ae 0x32c2074c1b3035a 0xe400480e900f2 0x17344918063021e))) (q (q (w 0x2ac06a8607022a 0x644212400980ae 0x1e604b815706e6 0x2a403c82210d89) (w 0x304315810d11de 0x3d43398ccf0012 0x181c08a85cd1246 0x15c055801101aa)) (q (w 0x714433814c8013 0x17f2060c00900f3 0x290206ac5c3022a 0x1802074c5c70e3e) (w 0x3a408a860910de 0xdfc23f84930922 0x3a6022803d01c6 0xdf207bc86f0305)))) (q (q (q (w 0x48e209808f0766 0x3de0f780f70186 0x3da0a6c37d011d 0x1c406a80e90a76) (w 0x44071803d008a 0x2406080570156 0x30c65f8122808b 0x43c03480090022)) (q (w 0x2ac0608115008a 0x32f40f7407180ae 0x2ac008811500e2 0x5fa038c0c100ae) (w 0xdf406a86050a76 0x21cc1d583b30b22 0x30c20988a1082a 0x1a403880570156))) (q (q (w 0x240608045021e 0x2dc44be40718022 0x142412440d58756 0x1a459f801100e2) (w 0x117a022c045021e 0x169451681b50eb2 0x21cc12083b10766 0x1a619b8735092e)) (q (w 0x1c62e981150c19 0x2443c832b060d 0x1b43f4821081d3 0x11406080e9002e) (w 0x3c412c8834802f 0xf7a022c3b31106 0x105c1f380c31116 0x5c0ae80450826)))))) (q (q (q (q (q (w 0x20d200bc0c10012 0x30400b8511048e 0x30c2588262808b 0x44281878110e6) (w 0x844036810e81d3 0x48e225806c81ef 0x2ec007811519c9 0x1fec07b81230222)) (q (w 0x3a403488730186 0x30402b80ab008a 0x175a022c009002e 0x2ac0aa8611022a) (w 0x2400b80c100ae 0x2bdc1154045808a 0x57413f806d007e 0x2954072824504e2))) (q (q (w 0x5c0608009008a 0xdf40bf40098152 0x1163e1817e802f 0x1cc202bc4b10129) (w 0x2c4186857f036e 0x10cc07c80d90612 0x105c20980c308a2 0xac0034069876a)) (q (w 0xe6a015c0b70de2 0x3464189800f045a 0x16a204ac0b50e72 0x8b4315811d07e2) (w 0xc4c04a839b0a2a 0x1cec39c803d1a32 0x2405a806906e6 0x23ec05240698186)))) (q (q (q (w 0xae002802b0de2 0x11542cc8d290b4d 0x1fcc24c80950846 0x7dc054802b00da) (w 0x144c1b980690eca 0x17405a8011040e 0x2439d8739007a 0x20bc38a87e48057)) (q (w 0x216c57f85990c36 0x2a409a813103a6 0x297c105861680d3 0x1a2006c089001a) (w 0x1ce401e805d1a32 0xb4a034c73b01b6 0x1b4378800711f6 0xf405a800d00d2))) (q (q (w 0x156a003c73b0e72 0x1cc140840b194e 0x1c09f82570f82 0xfc45be4007816a) (w 0x4400383330002 0x2463780b50e76 0x11b42fb40018056 0x532003c5090a6a)) (q (w 0x73c003835d0c4e 0x2cfc00681350c36 0x19c5178c890152 0x4463780011246) (w 0x1cec39c803d016a 0x2cfc0fe40018012 0x261da8a18800f 0xdf400081691885))))) (q (q (q (q (w 0x4400082c30152 0xae1dd88b0801b 0x242d889b70019 0x1ac00980650002) (w 0x2605d810d0056 0x27408282f90ab5 0x27c12d89a101a2 0xee437983b50b62)) (q (w 0x4004814101a6 0x2600980650176 0x361cc84b70735 0x1a242e781270d85) (w 0xae06b808e8027 0x2605d80090221 0xacc05d80050019 0x1024005807080d3))) (q (q (w 0x30c07282af10e6 0x2084088810d1902 0x2ec00280011246 0x1a9c34540718012) (w 0x1b8c02e87970cd6 0x171c35385d08113 0x1b8c04481210b86 0x17415788730152)) (q (w 0x20840888c810186 0x2ec00280011246 0x1a4038c0710012 0x104c199810c80d3) (w 0x15a044c0bb072e 0xecc20280a900d6 0x194640801f0112 0x2603480010012)))) (q (q (q (w 0x20742e281150bfd 0x2ec0048110803f 0x5ec047400980e2 0x694249801100af) (w 0xcc2d880a900ce 0x2d4088800101de 0xb32032c0010066 0x124c004862b02f6)) (q (w 0x401980a9034a 0x1a402b802880d3 0x337c00881a50926 0x2a4016800900ca) (w 0x401980b50b62 0xa403181108053 0x401980b50b62 0x2a2016c0bf0053))) (q (q (w 0x5bc555405784c6 0x9f2032c001016a 0x2a4284895f06b6 0x440048513075e) (w 0x5bc027406980ca 0xa4000806900e3 0x1a60148be1005a 0xa4044cbe100c9)) (q (w 0x5cc054402d805a 0x1cb42d7859901ae 0x19c016809591ea 0xa4008800900d2) (w 0x440048094805b 0x12a034c08900ce 0x134061404b81c6 0x12e05a80650096))))))))) (q (q (q (q (q (q (q (q (w 0x136014800100e1 0x23a032c0e103e9 0x4d41ae80110806 0x2a400486210926) (w 0x23d402a80650266 0x8842fb40718012 0x19430d801100e2 0x1a400488f500aa)) (q (w 0xf542fb40558152 0x30c57085090c36 0x2402680a900aa 0x1a402588f50022) (w 0xaa026c029005a 0x124c28a82950552 0x1d44310816f0152 0x44004800115c2))) (q (q (w 0x1a402588f500d2 0x2fc0268029005a 0x2b84017402d8052 0x2d465980010012) (w 0xa401680011902 0x30c17d898a8053 0xb644180c50826 0x2d402487231065)) (q (w 0x13600f82ae8097 0x104c000802d0096 0x14406a404b9106 0x1d42028c3b501c6) (w 0xed41048051074e 0x41f58ae10832 0x7c10440518012 0x13202ac001076a)))) (q (q (q (w 0x15420b404d8002 0x1540288b3880ab 0x1ce403a8a1880a3 0x1bc42283b50e76) (w 0x3c09e81390242 0x2b8400480010ea2 0x1cec439828480ab 0x1941f5804a80cb)) (q (w 0x38c3bf8727006e 0x122025c05100aa 0x43401e80ef012e 0x12c02680b50e72) (w 0xed419f40498052 0x9cc310404b816a 0x12403c802880a3 0x1261dd84fa8053))) (q (q (w 0xa202ac489011d 0x30c032402983d6 0xdc1be8509170e 0x223c05a804d021e) (w 0xa4076810d0022 0xde0548b5503fa 0x4ec09087391711 0x3c036813d0272)) (q (w 0x401487fb0ea2 0x1114204400f8012 0x1d44098800f0096 0x1fec0048001006e) (w 0xfb420440378052 0x1d44007804b1332 0xa43fd80090002 0xb459c400f806e))))) (q (q (q (q (w 0x43405a804d01e2 0xdc00780ed111e 0xe9c422400f8052 0x1e043a88a9d17ba) (w 0x401487fb001e 0x12c067402d8012 0x1d4401684090b52 0x24000800f0f02)) (q (w 0x432007c0290ff6 0x16c405a80f519c6 0xa400480010066 0x4940274009801e) (w 0x26dc0ce8c81017e 0x4014800f0012 0x1fec09884448003 0x265f08a9d0176))) (q (q (w 0x2a436881730b31 0x186c3bb862710b6 0x13a2007c923026a 0x1424061813d0272) (w 0x23c09a87770806 0x2f84313800f00a2 0x26004892315c2 0x63a007c1fb0361)) (q (w 0xa62b487c30002 0xb608680af1a5d 0xb407180e10bed 0x47c305802d968a) (w 0x10043458bcd19f2 0x12e00d8d2a806f 0x5b434e81bf0da9 0x29845c6404d866a)))) (q (q (q (w 0x13e01b825104aa 0x81413d81b900f5 0xa240148053171a 0xdc02785c90002) (w 0x23bc02580c880a3 0x325c0128c388097 0x12c0df869c804b 0x3ec08280250dca)) (q (w 0x2e340dc809f0daa 0xa240148c9704f6 0xdc02785c90002 0x1b9403b402580a2) (w 0x20401e85f68097 0xf74025817100fe 0xe8402880fb020a 0x4043820f0db2))) (q (q (w 0x941028b8d035a 0x12e01b804f0b92 0x284065804d0105 0x8145c681ad0096) (w 0x41448029004a 0x14401b804f0b92 0x9404d8ae4804b 0x17ba012c04f00a2)) (q (w 0xa240148025050e 0x9dc04740258002 0x41448029004a 0xa24014807a804b) (w 0x44401c89030002 0x174401b8063021e 0x182c08c85ef023a 0x23bc02b4037804a)))))) (q (q (q (q (q (w 0x2d1401b85f7015e 0x17bc00082890052 0x182c08e85d10232 0x31c01d4025804a) (w 0x27a419d81f911de 0x2a43eb8b3f0372 0x7ac0c7402988fe 0x1ae41ff808f0cee)) (q (w 0xa60168029006f 0xa24432861f00e5 0x198c1ce80290b6e 0xb430583e303fe) (w 0x2e32014c0250d72 0x3743318c6f002a 0x940f483290daa 0x1a7200ac0290ba2))) (q (q (w 0x7945c6402d8b02 0xe613f85290c3e 0xee01e80970bed 0x2d44af873b1216) (w 0x62c01c403d8e72 0xe610789fb04fe 0xf435683a10db2 0x5600a87b9073a)) (q (w 0x257c39d88b10075 0x1b641d086ad0e72 0x23a01cc39d0072 0x5610e87c3002a) (w 0x346401dcb3f0151 0x1e040164037806e 0xe401b878d0bee 0x174401280150cee)))) (q (q (q (w 0xeec01e40158052 0x5469a828910ca 0xa60c787c2802b 0xa2016c1650085) (w 0x74412f402983d6 0xde07c83ad0486 0x34d45cb84a1011d 0x23a01bc0a9006e)) (q (w 0x1f5a01bc0370512 0xde2508037173a 0xdc24c8d3501f9 0x16dc33140378052) (w 0x2f8c02d860a8073 0x1ae43318509036e 0xe436a8323004a 0x8da01ec0370d3a))) (q (q (w 0xf433b802702be 0x142401c86d50646 0xdc34e8663004a 0xdc59f8029011e) (w 0x11fc1b940378152 0x804432808f1772 0x542f780370db2 0x1a1c30540398cc6)) (q (w 0x1a7201cc0390cee 0x38c2fb87130842 0x2b84004810d0ba2 0xe405380ad0d5a) (w 0xea4331860b0052 0x542f780370db2 0x942ba86b88073 0xe401b86d90752))))) (q (q (q (q (w 0x62200ac0150bde 0xc7c0d5847f0346 0x75436a81e903ae 0x142400a868b004a) (w 0x284431840378962 0x804016808e8073 0xf60148c3e805b 0x14dc047404b811e)) (q (w 0x13e0cc822e809b 0x14612b81750501 0x14e33284830cc1 0x6ba02bc26f011d) (w 0x1962ab805b8472 0x21a034c197045d 0x4bc423406d832e 0x1c60ef868a80df))) (q (q (w 0x37a039cb5502a5 0xe741d0807581f2 0x1fe514808e80ef 0x15633080550cc5) (w 0x122040c71b011d 0xedc4ff40498186 0x22621184688107 0x8ca037c13500dd)) (q (w 0x1b204ac01d01f2 0x943ee406d8002 0x5436240258aba 0x25e0f68660802b) (w 0x332029c053011d 0x264398409b8f86 0x1ba04ec35d08d2 0xda4520839b0172)))) (q (q (q (w 0xab4389885b04be 0x142406f849901f2 0x52037c0d70a1e 0x1bc04fc08f0aba) (w 0x141c03a406f8f86 0x31ac03f4075803a 0x286211809c80ff 0xdca052cc510e36)) (q (w 0x1fc052849900ea 0x156635805480ff 0x31ac00a809706e5 0x25e037807f092e) (w 0x25c6358075013d 0x1fc24b837300de 0x197c251406f80de 0x1fe5d3844d1896))) (q (q (w 0x25e00a855d04cd 0x28e47d820b0145 0x2c1200bc7c3002d 0x834050843700a2) (w 0x146103857f013a 0x25c028806f002d 0x2761be825c802f 0x81c4b18799173a)) (q (w 0x1fe24a807e8143 0x25c03780a1002d 0x25e3ae812a802f 0x2a40d4807d1731) (w 0x322412b85c10502 0x65402c8639137e 0x194c332809718a2 0x78a03ec01d002a))))))) (q (q (q (q (q (q (w 0x1d74635807d173a 0x26fa03ec06f002e 0x1d946168c190146 0x37c061865b008a) (w 0xd402886691016 0x2cbc3328657040e 0x258c04040358cba 0x1d746358207173a)) (q (w 0x1bc00b807d006a 0x11614e821a806b 0x1be1ae8c2108d1 0x130a015c7c30055) (w 0xecc03c841307be 0x35c04d407d970e 0x26e1d98112812f 0xd43e1859302c5))) (q (q (w 0x43a04bc09701ae 0x404340a180ba 0x21c287825c810f 0x114c21585288147) (w 0x83c2d689f9014b 0x2ae0008950814f 0x5e00b80110069 0x25c01481ef09b9)) (q (w 0x30c43940358146 0x29c1e387e0812f 0x7bc04d80688147 0x5c04e87c3006a) (w 0x5c2c987d7006b 0x195a01ac0350076 0xf743ab865b19a2 0x1042fd84ad0826)))) (q (q (q (w 0x1c6c02a403b8cc6 0x18d432d4055806a 0x195c03e831f045e 0x198400b862d11fe) (w 0x2e7401a866300aa 0x17c0e5405580aa 0x1c6403c85c10352 0x2eec32b865b03e2)) (q (w 0x199402a80a909ba 0x5c01a86530076 0x125401d837280bf 0x5c01a865300be) (w 0x13244df403b80aa 0x12b431c80a300b2 0xec03f80510082 0x5e00b803500aa))) (q (q (w 0x23b201acbe50c09 0x294295403b8676 0x2ed403d405193f2 0x76416840558a12) (w 0x166103835d00de 0x1c3c33b405f80aa 0xecc034405780ae 0x1be02f842304f2)) (q (w 0x22b203ec1170135 0x19ac33c80a9034e 0x1f0c0ee407f802e 0x28e12f80f88137) (w 0x162411c854d06c5 0x2f4051866d014b 0x108c04d850f045e 0x154103807f00be))))) (q (q (q (q (w 0x2a433c80170cd6 0x97c121407f8ce6 0x126408080f90526 0x16d4037867c8137) (w 0x19ac13780550f86 0x1fc0548679002e 0x21c287805680df 0xdf403d405780de)) (q (w 0x15426e406f8f86 0x1fe037805f0846 0x143c01381c3045d 0x1a7c58f86ba804f) (w 0x9c0ee86d518da 0x1543e1805700fe 0x2a4037805f0836 0x9e3e187d700da))) (q (q (w 0x1562e8811b0c15 0x6ec59383bf0f65 0xdc1b94057893a 0x1b6403b86d9100e) (w 0x2e5c2468b3f0fb6 0x2a400b809d08fe 0xee24b803a80bf 0x2a404e8593167d)) (q (w 0xf3202fc02700be 0xc40ac805113e6 0x1a045d9808508ea 0xc62268495087e) (w 0x143c1178109026d 0xac01881d1011e 0x1ee402f87c3004e 0x17c0e880308057)))) (q (q (q (w 0x12541b9802b004e 0x14c013c0270056 0x992015c7c318a2 0x8ec3294051811a) (w 0x14e01386610cc6 0x17e02e80670999 0x9c33084910101 0x254036c7c30152)) (q (w 0xdcc054848d004e 0x12640138c6b0cc6 0x291c168406f80da 0x16e02d83d880ef) (w 0x13ea03fc4870465 0x21b2042ca25159e 0x11a4185808d10d6 0x83410382a10846))) (q (q (w 0xac02c806e812b 0x1dc0e7402b8846 0x164042801880b3 0x166037809b040e) (w 0x6604680910031 0x64400c805f0215 0x198c047807500b2 0x1f0c01380170ca6)) (q (w 0x2a43eb802b00de 0x11c00e83728033 0x9c037849705fa 0x69c09440198032) (w 0x20a015c0410bf6 0x9c32e404188a6 0x1704004819e808f 0x194c5aa8bbb09ca)))))) (q (q (q (q (q (w 0x6405481a70cae 0x9c33280170caa 0x9c33284d500fe 0x1952004c0470152) (w 0x212023c027002e 0x22421181610132 0x54a02cc207041a 0x9c597866918d6)) (q (w 0x2a4023801916aa 0x9c052865680bf 0x2a402380090032 0x1974013866500be) (w 0xac3294009804e 0x2401380170caa 0x2601386650152 0x5e40e801f0bc5))) (q (q (w 0x2601380110011 0x1d7200fc0270b05 0x7e00f8019004e 0x24013801d02ed) (w 0xdcc00ec01f00a6 0x7e004806d092a 0x7c00e81370011 0x640f8401d8032)) (q (w 0x29cc018402b804e 0x198c5dd802b0d56 0x2432d80a9003a 0x9c00c8657003e) (w 0x6604284688013 0x2200ec21d0011 0x92c004401f8f26 0xae0768008804f)))) (q (q (q (w 0x22023c0e50011 0x14fc004405381d6 0x1b6127800880bf 0x22037c2470011) (w 0x9340044075839a 0x1fe3c6800880ef 0x22041c6190011 0x1e6c00440858e16)) (q (w 0x24652d80088113 0x2200ec01d15a5 0x1fec00440998f12 0x27619080088137) (w 0x22053c39f0011 0x33b400440af96fe 0x2de10b80088163 0x2205ecbe30011))) (q (q (w 0x117400440bf830e 0x31618780088183 0x22063c4b30011 0x87c00440c988ce) (w 0x33e10180088197 0x22068c18f0011 0x338c00440d38432 0x35e5ee800881ab)) (q (w 0x2206cc7810011 0x59c00440dd81ce 0x7606a801c8013 0xe92022c0450449) (w 0x12c403d40d5857e 0x285c0ad802080f7 0x52010c499108e 0x77433240df83be))))) (q (q (q (q (w 0x9e01382d081c3 0x18e0878063015d 0x196a057c1ef0121 0x195c32e85fb185a) (w 0x12c40f3808f0a12 0x396159800c81c7 0x32073c49b003d 0x14c05782b30176)) (q (w 0xa7c17c8558801b 0x26840e9808b0206 0x3407180c900da 0x744258822f0082) (w 0x664073805f004e 0x74c0a1817c801b 0x1a32020c0bf018e 0x126400f400b8016))) (q (q (w 0x36049800d00db 0x32045c57d05cd 0x94083800d8fae 0x262006c147001a) (w 0x2c404880b70b6a 0x363eb800c804b 0x3e5c9800f0bc9 0x340e880310479)) (q (w 0x22a057c1470962 0x1ac37380410046 0x392001c003000a 0x1da2011c0bb00a6) (w 0x125c3ef82b1065a 0x2a459f80ae8117 0x74442d8b968163 0x2ee05880af0152)))) (q (q (q (w 0x201c36c83a1006d 0x2e5c3ed86630062 0x3405d822f03a2 0xc05480af091a) (w 0xac2fb40038162 0x22c5cb403180a6 0xc015803100d6 0x2a4057848d0162)) (q (w 0xfc0634003801a 0x32045ef802e801b 0x43c00d80670b62 0x24a00dc0d9021a) (w 0x5424681d10042 0xbe05880030152 0x8bc28384b1013d 0x102001c003005e))) (q (q (w 0x314c2e0400d801a 0x78428486550cae 0x31c0b580a9167e 0x5e4001807900be) (w 0xbe0548b3f0962 0x12c4017809b02f1 0x8fa017c0a9167e 0xbc05481d10042)) (q (w 0xde0ef85f68063 0x198a018c031009d 0x1a2c2f785d1030a 0x22fc0548031091a) (w 0x36401b4031805e 0x8bc28384b1005e 0x1fc08680b50166 0x32017c0a90062)))))))) (q (q (q (q (q (q (w 0x43408780b900be 0x242006c02f01a2 0x3144284822f0046 0x12c404780238a0e) (w 0xbe0548b3f001a 0x36006802300f5 0x3401785930005 0x3649680088007)) (q (w 0x13a2003c0070151 0x8340a588bd0196 0x30c13084fa8047 0x180c00180010cfe) (w 0x1c2017c003026e 0x2a401787a103d6 0x129c342402f8d0a 0x1406040318bc6))) (q (q (w 0x3204023888f0156 0xe2002c0030066 0x14018860309e2 0xbc11786550006) (w 0x20ba017c5e30d0a 0x1292018c6e317ea 0x11bc37185c5064e 0xf0c3b182cf00c2)) (q (w 0x19fc10682a104f2 0x81c2bf849b0d1a 0xbc07f80a90006 0x2c04c810e805f) (w 0x2a43e2804a806f 0x32017c02f0f42 0x2a401780030002 0x30c032403983b6)))) (q (q (q (w 0x69c0008207041a 0xfe05480030012 0x6f404e4041805e 0x8c0f98213027e) (w 0xbc103820d004e 0x10602080050006 0xb436e40398072 0x24b433285f10462)) (q (w 0xe41178719000a 0x2a45aa804103b6 0xc09b4005805e 0x13b41ce8228805b) (w 0x8c2348213069e 0x15fc0628af3045e 0xc278802d040e 0x2b40074023800a))) (q (q (w 0x2a401185e50cae 0xbc01686ab045e 0x3e002800309e2 0x8e002800309e1) (w 0x2cfc011871b03f9 0x2d22011c00f0152 0xb66338c65008a 0x2cfc00184f1011e)) (q (w 0x13c40b140398152 0x8bc38c80390eb6 0xc002800f0046 0xc00680a8800b) (w 0x8e4292808e801b 0xf0c287876307b2 0x2cfc01f8279045e 0x81c2bf80a90936))))) (q (q (q (q (w 0x3e002802f0006 0x1423c80d3002d 0x1d8c02d400f801e 0x4400182790786) (w 0x3c0548665034e 0x142bf802f0936 0x1407f8003040e 0x230c4a58224800b)) (q (w 0x382007cb3f011e 0x3438c800f0eb6 0x140ed802f0152 0x34c06a808e801b) (w 0x1c640548b3f005e 0x36002800d0002 0x14003c71b000d 0x3e006800309e2))) (q (q (w 0x8bc047802d0eb5 0x1c6c0548b3f001e 0x14006800309e2 0x363178690800b) (w 0x17c436e8be7038d 0x64c348400f8cca 0x5e2f186550d12 0x8e11781db125a)) (q (w 0xf42016c06d0009 0x101c1ee83e3019e 0x5143ff89c91a4e 0x2540f58265073a) (w 0x141068469011a 0x108c00480a90fae 0x1a22017c003005a 0x76c2f18685001a)))) (q (q (q (w 0x360ed80a9125a 0x1c6c00687b503b9 0x2a4004802d005e 0x125c00f400d8006) (w 0x36002800d005f 0x34001802d00b1 0xe4011800e8073 0x3411780a9005a)) (q (w 0x340178004801b 0x18b44b58016801b 0x81c05480d30066 0x340438003000a) (w 0x6c0238032801f 0xce418c8110802f 0x207403388bf14ba 0x5c00780d30eae))) (q (q (w 0xf62002c005001a 0x12006c0030186 0x1bc006400f8052 0xc103857f0932) (w 0x1400a848d00d2 0x22ea006c00f0152 0x81c170806f041a 0x5e0018207017a)) (q (w 0xa0c0068423000a 0x54246800f001a 0x12006c0a9000a 0x341be80a901be) (w 0xc03e400d801e 0x15fc23f8069002b 0x30a011c003040e 0x2e1c17084130866)))))) (q (q (q (q (w 0xa0c00182070766 0x15fc23f80230846 0x852011c003040e 0x8c1be8003040e) (w 0x15fc04b849a8047 0x12014c003040e 0x8c006402d81a2 0x2cbc11b400d801e)) (q (w 0xf8c2bf84f10932 0x2f42fd865d0cb6 0x19a2007c003040e 0x3c21180170292) (w 0x17ec2ef865b07c6 0x19740018207017a 0x14068800d000a 0x53c0378834801f))) (q (q (w 0x25ac27880150186 0x14001800f040e 0x3a00ac00501a2 0x20a007c0150052) (w 0x26c00782fd0e26 0x1600280d1001a 0x1600280010059 0x641dd80510091)) (q (w 0xc1ae846900ea 0x3e211800d800a 0x1400183c704f1 0x5e06e8004802b) (w 0x18a446180a51691 0xc05483730932 0x8e00184f1007a 0xf405482eb0eb5)))) (q (q (q (w 0x8e00184f10046 0x10dc17a89f908d5 0x136403b801906c6 0x29c24c82f70092) (w 0x8342bf80271866 0x9e0018005040e 0x2d1405b888f0b4d 0x28c01040298302)) (q (w 0x1f5c01186e88043 0x2cbc039402d804e 0x7741be87a30cd2 0x2d400485130042) (w 0x8c00280030152 0x8c01680f3004e 0xc27880270fae 0x6c68c801c8013))) (q (q (w 0x2d1400e80628037 0x2403f80d30b62 0x3e0078009800a 0x1664310805d19ad) (w 0x1fc5a2888f021e 0x223c315822f000a 0x195401886888043 0x1fc01280628047)) (w 0x9600280a9168a 0x1a342e283290445 0x1b8c34286890d22 0x4f)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(1,115),(2,152),(3,136354878644430),(4,15503982784),(5,1080969473484251200),(6,136905305669858),(7,136905305620672),(8,442401),(9,8486511185785705512993),(10,16711999713),(11,1843357),(12,1121520566391685234),(13,1008920128870621217),(14,1008911880050229281),(15,238),(16,4665508870662616149446668481249393),(17,72544035606998742894903343),(18,1117024661869305888),(19,614090803521236679886153187375),(20,131951664177264),(21,1269899),(23,1974479),(26,702640712747327521),(27,1080969473484177472),(29,132505044304017),(30,1007680),(33,1458299),(35,1286299),(38,64878568890459),(42,702640713821069345),(43,1085491218140569664),(49,84672194420870),(55,1581245),(63,1253523),(64,136354877882478),(66,106115288629401),(67,704545),(68,10402971738),(71,8188248174),(80,1261583),(83,16375767154),(84,46),(97,121510464962674),(102,131956831371382),(104,1753281),(105,157),(107,13892821137),(108,1695883),(127,16712081633),(137,1013428677844254834),(150,1035945575865385024),(155,1121528812796493938),(157,95117554827398),(168,9150666050922531528751),(259,2056306),(262,16712114290),(279,1753174),(305,113257885909039),(365,15100747921),(374,111611974221965),(377,1116998271174115361),(385,463918595744325646),(487,4169428079254035619857),(507,510089329938044392780948045871),(529,1884387),(541,16175079577),(542,118211392774289),(613,1080987069696835665),(622,15503843442),(632,16175128690),(711,71939572733228475556675718),(714,126452091969575),(728,1008911880117420065),(763,80273610948714),(784,927821796849270862),(785,806210858115325990),(850,4464621029226292305958),(881,1080969473349263407),(900,10268819591),(908,16644751479),(909,16644882551),(941,1007670),(943,15101190297),(946,137453719003309),(968,126457662529583),(1017,16779190479),(1171,1035907082286850064),(1338,481935743771074586),(1439,13825335343),(1442,10268844167),(1504,8264843986837359870045),(1569,8265069192107898028065),(1586,16644006008),(1627,544971292731113504),(1653,7674750842310646415500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568379 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x31942ca86230eb5 0x9c066802d8086 0x2a4007871b004a 0xa4002400f8012) (w 0x145a28020804b 0x245a28025003a 0x3c03f801b0002 0x11c0504001800a)) (q (w 0x16c462184cb0606 0x21c00d80010026 0x60048005001e 0x29d2007c0030031) (w 0x2242fb86211782 0x34c03180db0056 0x4e002807f168a 0xae409d82ed19d5))) (q (q (w 0xec19d80d90b1e 0x19c21e80d7092e 0x145a2807f0026 0x3a009c0010012) (w 0xc09b820d014e 0x3e00484230002 0x1a22003c009000e 0x8bc016868507ee)) (q (w 0x24009800f000e 0x2a43c8808f0152 0xbc004800f0e36 0x3fc24d40018002) (w 0xc10380150afe 0x2a402b8022800f 0x4002875f05b6 0xdc00587088013)))) (q (q (q (w 0xed4089400b80fe 0x1d6a007c0050006 0x2c1318c65196e 0xc05484f10dc6) (w 0x1c16d800f0e32 0x4e00080050ebe 0x4b4016843b02a1 0x1d7c003800f0026)) (q (w 0x3e00280010152 0x2c02a804d0069 0x21c287800309e2 0x5c16d800f0022) (w 0x173a005c001000a 0x174c49385c70d4a 0x18241e786008023 0x44043811b0c1a))) (q (q (w 0x2400282db010e 0xbcc0548b3f0016 0x3c0008007002e 0x1d7c00280010876) (w 0x212000c0050002 0xc103827f0eca 0x30c000806f000a 0x1600080d10006)) (q (w 0x81c3f9800d0101 0x1374211803d08fe 0x9b4001801f000a 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h79 h80 h87 h91 h95 h97 h109 h111 h114 h117 h123 h126 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1404,Z2435,Z3949⟩,⟨(R Z404 u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z2808 63),Z4068⟩,⟨(R Z721 u80 80),(R Z1982 u167 167),(R u63 Z3024 63),(R Z721 u80 80)⟩,⟨Z1076,(R Z2191 u171 171),(R u63 Z3269 63),Z1076⟩⟩,⟨⟨(R u65 Z128 65),(R Z1469 u157 157),Z2512,Z3994⟩,⟨Z498,Z1765,(R Z2880 u184 184),Z4111⟩,⟨Z794,Z2018,Z3113,Z794⟩,⟨(R Z1155 u151 151),Z2229,Z3635,(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z233 65),Z1527,Z2643,(R Z4023 u87 87)⟩,⟨Z584,(R u98 Z1829 98),(R Z2911 u128 128),Z4133⟩,⟨(R u82 Z907 82),Z2053,(R u127 Z3163 127),(R u82 Z907 82)⟩,⟨Z1234,Z2265,(R Z3901 u91 91),Z1234⟩⟩,⟨⟨Z319,(R u63 Z1557 63),(R Z2696 u114 114),(R Z4044 u91 91)⟩,⟨(R u79 Z645 79),Z1905,(R Z2964 u123 123),(R u79 Z645 79)⟩,⟨(R u82 Z1009 82),(R (R Z2112 u97 97) u109 109),(R u63 Z3234 63),(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),Z2331,Z3924,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1436,(R Z2458 u176 176),Z3955⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1668 1) 34),(R u63 Z2817 63),Z4073⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1990,(R u63 Z3031 63),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1109 82),Z2198,(R u63 Z3273 63),(R u82 Z1109 82)⟩⟩,⟨⟨Z172,Z1479,(R u34 (R u18 Z2560 18) 34),Z3999⟩,⟨Z516,Z1780,Z2886,Z4116⟩,⟨(R u18 (R u1 Z833 1) 18),Z2031,(R (R Z3120 u123 123) u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1192,Z2242,Z3765,Z1192⟩⟩,⟨⟨Z244,Z1532,Z2647,(R Z4028 u87 87)⟩,⟨Z600,(R u98 Z1839 98),(R Z2935 u185 185),Z4138⟩,⟨Z922,Z2057,(R u126 Z3212 126),Z922⟩,⟨Z1254,Z2269,Z3907,Z1254⟩⟩,⟨⟨(R u79 Z341 79),(R u63 Z1568 63),(R Z2722 u181 181),(R Z4048 u91 91)⟩,⟨Z652,(R u98 Z1936 98),(R u126 Z2992 126),Z652⟩,⟨Z1021,(R u98 Z2145 98),(R u63 Z3238 63),Z1021⟩,⟨Z1356,(R u126 Z2369 126),(R Z3930 u109 109),Z1356⟩⟩⟩,⟨⟨⟨Z88,Z1440,(R (R Z2482 u111 111) u128 128),Z3959⟩,⟨(R u65 Z446 65),(R u98 Z1736 98),(R u63 Z2824 63),Z4077⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2000,Z3071,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R (R Z2217 u111 111) u123 123),Z3325,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1495 u95 95),(R Z2616 u179 179),Z4010⟩,⟨Z542,Z1791,Z2897,Z4121⟩,⟨(R u82 (R u65 Z862 65) 82),Z2042,(R u63 Z3135 63),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1224,Z2254,Z3817,Z1224⟩⟩,⟨⟨Z282,Z1538,Z2680,(R Z4032 u87 87)⟩,⟨(R Z612 u80 80),Z1852,Z2948,Z4155⟩,⟨(R (R Z964 u87 87) u91 91),Z2065,(R u126 Z3223 126),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z1283 u91 91),Z2275,(R Z3913 u117 117),(R Z1283 u91 91)⟩⟩,⟨⟨Z382,(R Z1628 u160 160),(R Z2778 u62 62),(R Z4055 u109 109)⟩,⟨Z671,(R u98 Z1943 98),(R u126 Z2998 126),Z671⟩,⟨Z1032,(R u98 Z2154 98),(R u63 Z3242 63),Z1032⟩,⟨(R Z1367 u155 155),(R u126 Z2375 126),Z3936,(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1444 u91 91),(R (R Z2487 u80 80) u128 128),(R Z3984 u91 91)⟩,⟨(R u65 Z452 65),Z1751,(R u127 Z2849 127),Z4105⟩,⟨Z790,(R Z2008 u111 111),(R Z3094 u188 188),Z790⟩,⟨Z1136,(R (R Z2221 u111 111) u123 123),Z3495,Z1136⟩⟩,⟨⟨(R u65 Z225 65),Z1500,Z2623,(R Z4018 u87 87)⟩,⟨(R u79 Z551 79),(R Z1796 u97 97),(R Z2906 u128 128),(R (R Z4128 u109 109) u117 117)⟩,⟨(R u82 Z901 82),Z2046,(R u63 Z3139 63),(R u82 Z901 82)⟩,⟨Z1228,Z2258,Z3895,Z1228⟩⟩,⟨⟨(R Z296 u66 66),(R u126 Z1542 126),Z2691,(R Z4039 u91 91)⟩,⟨(R Z617 u80 80),Z1867,(R Z2960 u123 123),(R Z4160 u117 117)⟩,⟨(R u82 Z998 82),Z2093,(R (R u126 Z3227 126) u128 128),(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),(R Z2300 u173 173),Z3918,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z400 u80 80),Z1643,Z2795,Z4061⟩,⟨Z716,(R u98 Z1950 98),(R u126 Z3010 126),Z716⟩,⟨Z1043,(R u98 Z2161 98),(R u63 Z3246 63),Z1043⟩,⟨Z1399,(R u63 Z2390 63),(R Z3943 u87 87),Z1399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1413,Z2446,Z3950⟩,⟨(R Z405 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z2811 63),(R Z4069 u109 109)⟩,⟨Z722,(R Z1983 u167 167),(R u63 Z3025 63),Z722⟩,⟨(R u18 Z1089 18),(R Z2193 u171 171),(R u63 Z3270 63),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1470 u157 157),(R (R (R Z2537 u97 97) u114 114) u117 117),Z3995⟩,⟨(R Z509 u66 66),Z1777,(R Z2881 u184 184),Z4112⟩,⟨Z795,Z2019,Z3117,Z795⟩,⟨Z1182,Z2230,Z3639,Z1182⟩⟩,⟨⟨(R u65 Z237 65),Z1528,(R Z2644 u123 123),(R (R Z4024 u87 87) u109 109)⟩,⟨Z594,(R u98 Z1836 98),Z2912,Z4135⟩,⟨(R u82 Z910 82),Z2054,(R u126 Z3208 126),(R u82 Z910 82)⟩,⟨Z1235,Z2266,Z3902,Z1235⟩⟩,⟨⟨(R u79 Z328 79),(R u63 Z1560 63),(R Z2697 u114 114),(R (R Z4045 u91 91) u117 117)⟩,⟨(R u79 Z646 79),(R u34 Z1917 34),Z2965,(R u79 Z646 79)⟩,⟨(R u82 Z1010 82),(R (R Z2115 u97 97) u109 109),(R u63 Z3235 63),(R u82 Z1010 82)⟩,⟨(R u82 Z1331 82),Z2333,Z3925,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1437,(R Z2459 u176 176),(R Z3956 u117 117)⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1669 1) 34),(R u63 Z2820 63),(R Z4074 u117 117)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1991,(R u63 Z3035 63),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1113 82),Z2200,(R u63 Z3274 63),(R u82 Z1113 82)⟩⟩,⟨⟨Z175,Z1481,(R u34 (R u18 Z2561 18) 34),Z4000⟩,⟨Z521,Z1781,Z2888,Z4118⟩,⟨(R u18 (R u1 Z836 1) 18),Z2039,(R (R Z3122 u123 123) u128 128),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1202,Z2250,Z3773,Z1202⟩⟩,⟨⟨Z275,(R u126 Z1533 126),Z2652,(R (R Z4029 u87 87) u117 117)⟩,⟨Z605,(R u98 Z1840 98),(R Z2938 u185 185),Z4139⟩,⟨Z934,Z2059,(R u126 Z3220 126),Z934⟩,⟨Z1268,Z2270,(R Z3908 u109 109),Z1268⟩⟩,⟨⟨(R u79 Z344 79),(R u63 Z1571 63),(R Z2724 u181 181),Z4050⟩,⟨(R u79 Z656 79),(R u98 Z1937 98),Z2994,(R u79 Z656 79)⟩,⟨Z1023,(R u98 Z2148 98),(R u63 Z3239 63),Z1023⟩,⟨(R Z1363 u155 155),Z2370,Z3931,(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1441 u91 91),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3981 u87 87)⟩,⟨(R u65 Z447 65),(R u98 Z1739 98),(R u63 Z2826 63),Z4081⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2003,Z3079,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R Z2218 u111 111),Z3327,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1496 u95 95),(R Z2619 u179 179),Z4012⟩,⟨(R u79 Z543 79),Z1792,Z2898,Z4122⟩,⟨(R u82 (R u65 Z864 65) 82),Z2043,(R u63 Z3136 63),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1225,Z2255,Z3848,Z1225⟩⟩,⟨⟨Z287,(R u126 Z1539 126),Z2681,(R Z4034 u91 91)⟩,⟨(R Z613 u80 80),Z1854,Z2955,Z4156⟩,⟨(R (R Z969 u87 87) u91 91),Z2076,(R (R u126 Z3224 126) u128 128),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z1285 u91 91),Z2294,Z3914,(R Z1285 u91 91)⟩⟩,⟨⟨Z385,(R Z1629 u160 160),(R Z2779 u62 62),Z4056⟩,⟨Z702,(R u98 Z1944 98),(R u126 Z3003 126),Z702⟩,⟨Z1037,(R u98 Z2157 98),(R u63 Z3243 63),Z1037⟩,⟨Z1394,(R Z2377 u109 109),Z3937,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1445 u91 91),Z2488,Z3986⟩,⟨Z486,Z1754,(R (R Z2855 u87 87) u117 117),Z4108⟩,⟨Z791,(R Z2009 u111 111),(R Z3096 u188 188),Z791⟩,⟨(R Z1151 u151 151),(R (R Z2222 u111 111) u123 123),Z3496,(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z227 65),Z1501,Z2632,(R Z4019 u87 87)⟩,⟨(R u79 Z556 79),(R u98 Z1826 98),(R Z2907 u128 128),(R Z4129 u109 109)⟩,⟨(R u82 Z902 82),Z2047,(R u63 Z3140 63),(R u82 Z902 82)⟩,⟨(R Z1229 u87 87),Z2259,Z3896,(R Z1229 u87 87)⟩⟩,⟨⟨(R Z298 u66 66),(R u126 Z1545 126),Z2692,(R (R Z4040 u91 91) u109 109)⟩,⟨Z618,Z1872,(R Z2961 u123 123),Z4162⟩,⟨(R u82 Z1000 82),Z2094,(R (R u126 Z3229 126) u128 128),(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),(R Z2302 u173 173),Z3921,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z1653 u80 80) u95 95),(R u126 Z2799 126),Z4062⟩,⟨(R Z718 u80 80),Z1955,(R Z3015 u114 114),(R Z718 u80 80)⟩,⟨Z1057,(R u98 Z2163 98),(R (R u63 Z3247 63) u191 191),Z1057⟩,⟨Z1400,(R u63 Z2394 63),(R Z3944 u91 91),Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1432,(R Z2456 u176 176),(R Z3951 u109 109)⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1663 1) 34),(R u63 Z2814 63),Z4070⟩,⟨(R Z723 u80 80),(R Z1984 u167 167),(R u63 Z3029 63),(R Z723 u80 80)⟩,⟨(R u82 Z1103 82),(R Z2195 u171 171),(R u63 Z3271 63),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1471 u157 157),(R (R (R Z2539 u97 97) u114 114) u117 117),Z3996⟩,⟨(R Z510 u66 66),Z1778,(R Z2883 u184 184),(R Z4114 u109 109)⟩,⟨Z796,Z2020,(R (R Z3118 u123 123) u128 128),Z796⟩,⟨Z1190,Z2233,Z3641,Z1190⟩⟩,⟨⟨(R u65 Z238 65),Z1529,(R Z2645 u123 123),(R Z4025 u87 87)⟩,⟨Z595,(R u98 Z1837 98),(R Z2933 u185 185),(R Z4136 u117 117)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2055,(R u126 Z3209 126),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1239,Z2267,Z3903,Z1239⟩⟩,⟨⟨(R u79 Z331 79),(R u63 Z1562 63),(R Z2699 u114 114),(R Z4046 u91 91)⟩,⟨(R u79 Z647 79),(R u34 Z1922 34),Z2969,(R u79 Z647 79)⟩,⟨(R u82 Z1011 82),(R (R Z2116 u97 97) u109 109),(R u63 Z3236 63),(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R u126 Z2367 126),Z3928,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1438,(R Z2460 u176 176),Z3957⟩,⟨(R u65 Z441 65),(R u34 (R Z1729 u2 2) 34),(R u63 Z2821 63),Z4075⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1994,(R u63 Z3036 63),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2205,Z3317,(R u82 Z1114 82)⟩⟩,⟨⟨Z185,Z1492,Z2594,Z4006⟩,⟨Z522,Z1789,Z2889,(R Z4119 u117 117)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2040,(R Z3123 u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1222,Z2252,Z3810,Z1222⟩⟩,⟨⟨Z276,(R u126 Z1535 126),Z2678,(R Z4030 u87 87)⟩,⟨Z607,(R u98 Z1841 98),Z2946,(R Z4153 u117 117)⟩,⟨Z935,Z2060,(R u126 Z3221 126),Z935⟩,⟨Z1280,Z2271,Z3909,Z1280⟩⟩,⟨⟨(R Z349 u87 87),Z1606,(R Z2726 u181 181),Z4053⟩,⟨(R u79 Z658 79),(R u98 Z1938 98),Z2995,(R u79 Z658 79)⟩,⟨Z1025,(R u98 Z2151 98),(R u63 Z3240 63),Z1025⟩,⟨(R Z1364 u155 155),(R u126 Z2371 126),Z3934,(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1442 u91 91),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3982 u87 87)⟩,⟨(R u65 Z449 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z2837 127),Z4103⟩,⟨Z788,(R Z2005 u111 111),(R Z3092 u188 188),Z788⟩,⟨(R u82 Z1121 82),(R (R Z2219 u111 111) u123 123),Z3328,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1497 u95 95),(R Z2620 u179 179),Z4014⟩,⟨(R u79 Z545 79),(R Z1794 u97 97),Z2901,(R Z4124 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2044,(R u63 Z3137 63),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1226,Z2256,Z3854,Z1226⟩⟩,⟨⟨Z288,Z1540,Z2682,(R Z4035 u91 91)⟩,⟨(R Z614 u80 80),Z1860,Z2958,(R Z4158 u117 117)⟩,⟨Z970,Z2077,(R (R u126 Z3225 126) u128 128),Z970⟩,⟨(R u18 Z1297 18),(R Z2297 u173 173),Z3915,(R u18 Z1297 18)⟩⟩,⟨⟨Z386,(R Z1630 u160 160),(R u126 Z2793 126),Z4059⟩,⟨Z704,(R u98 Z1948 98),(R u126 Z3004 126),Z704⟩,⟨Z1038,(R u98 Z2158 98),(R u63 Z3244 63),Z1038⟩,⟨Z1395,(R u63 Z2385 63),Z3938,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1447,Z2499,Z3987⟩,⟨Z491,Z1763,Z2859,(R Z4109 u117 117)⟩,⟨Z792,(R Z2010 u111 111),Z3111,Z792⟩,⟨(R Z1153 u151 151),Z2223,Z3613,(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z231 65),Z1502,(R Z2641 u123 123),(R Z4020 u87 87)⟩,⟨(R Z562 u91 91),(R u98 Z1827 98),(R Z2909 u128 128),(R Z4130 u109 109)⟩,⟨(R u82 Z903 82),Z2051,(R u127 (R u126 Z3151 126) 127),(R u82 Z903 82)⟩,⟨(R Z1230 u87 87),Z2261,Z3899,(R Z1230 u87 87)⟩⟩,⟨⟨Z300,(R u126 Z1546 126),Z2693,(R Z4041 u91 91)⟩,⟨Z628,Z1882,(R Z2962 u123 123),Z4163⟩,⟨(R u82 Z1007 82),Z2106,(R u63 Z3232 63),(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),Z2329,(R Z3922 u87 87),(R u82 Z1325 82)⟩⟩,⟨⟨Z402,(R (R Z1654 u95 95) u128 128),(R (R Z2802 u114 114) u117 117),Z4063⟩,⟨(R Z719 u80 80),Z1958,(R u63 Z3019 63),(R Z719 u80 80)⟩,⟨(R (R Z1072 u87 87) u117 117),Z2166,(R u127 Z3254 127),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1401,(R u63 Z2396 63),Z3945,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1433,(R Z2457 u176 176),Z3952⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1666 1) 34),(R u63 Z2815 63),Z4071⟩,⟨(R u79 Z761 79),Z1987,(R u63 Z3030 63),(R u79 Z761 79)⟩,⟨(R u82 Z1107 82),(R Z2196 u171 171),(R u63 Z3272 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z139,(R Z1473 u157 157),(R u34 (R u18 Z2551 18) 34),(R Z3998 u109 109)⟩,⟨Z512,Z1779,(R Z2884 u184 184),Z4115⟩,⟨Z797,Z2021,(R (R Z3119 u123 123) u128 128),Z797⟩,⟨Z1191,Z2240,Z3756,Z1191⟩⟩,⟨⟨(R u65 Z239 65),(R u126 Z1530 126),(R Z2646 u123 123),(R Z4026 u87 87)⟩,⟨Z599,(R u98 Z1838 98),(R Z2934 u185 185),Z4137⟩,⟨Z917,Z2056,(R u126 Z3211 126),Z917⟩,⟨Z1248,Z2268,Z3906,Z1248⟩⟩,⟨⟨(R u79 Z335 79),(R u63 Z1566 63),(R Z2721 u181 181),(R Z4047 u91 91)⟩,⟨Z650,(R u98 Z1932 98),(R Z2991 u62 62),Z650⟩,⟨(R u82 Z1012 82),Z2117,(R u63 Z3237 63),(R u82 Z1012 82)⟩,⟨(R u82 Z1334 82),Z2368,Z3929,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1439,Z2472,Z3958⟩,⟨(R u65 Z443 65),(R u98 Z1735 98),(R u63 Z2823 63),Z4076⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1997,(R u63 Z3037 63),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2211,Z3318,(R u82 Z1115 82)⟩⟩,⟨⟨Z187,(R Z1494 u95 95),(R Z2615 u179 179),(R Z4008 u117 117)⟩,⟨(R u79 Z539 79),Z1790,Z2892,Z4120⟩,⟨(R u82 (R u65 Z859 65) 82),Z2041,Z3124,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1223,Z2253,Z3813,Z1223⟩⟩,⟨⟨Z281,(R u126 Z1536 126),Z2679,(R Z4031 u87 87)⟩,⟨Z611,Z1850,Z2947,Z4154⟩,⟨Z953,Z2064,(R u126 Z3222 126),Z953⟩,⟨(R Z1282 u91 91),Z2273,Z3912,(R Z1282 u91 91)⟩⟩,⟨⟨Z353,(R Z1627 u160 160),Z2753,Z4054⟩,⟨(R Z669 u109 109),(R u98 Z1942 98),(R u126 Z2997 126),(R Z669 u109 109)⟩,⟨Z1027,(R u98 Z2152 98),(R u63 Z3241 63),Z1027⟩,⟨(R Z1366 u155 155),(R u126 Z2374 126),(R Z3935 u117 117),(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1443 u91 91),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3983 u91 91)⟩,⟨(R u65 Z450 65),Z1746,(R u127 Z2840 127),(R Z4104 u109 109)⟩,⟨Z789,(R Z2006 u111 111),(R Z3093 u188 188),Z789⟩,⟨Z1126,(R Z2220 u123 123),Z3488,Z1126⟩⟩,⟨⟨(R u65 Z221 65),(R Z1499 u95 95),Z2621,(R (R Z4017 u87 87) u91 91)⟩,⟨Z547,(R Z1795 u97 97),Z2904,(R Z4127 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2045,(R u63 Z3138 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1227,Z2257,Z3866,Z1227⟩⟩,⟨⟨Z293,(R u126 Z1541 126),Z2690,(R Z4038 u91 91)⟩,⟨(R Z616 u80 80),Z1866,(R Z2959 u123 123),(R Z4159 u117 117)⟩,⟨(R u82 Z997 82),Z2083,(R (R u126 Z3226 126) u128 128),(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),(R Z2299 u173 173),Z3916,(R u82 Z1316 82)⟩⟩,⟨⟨Z395,(R Z1631 u160 160),(R u126 Z2794 126),(R Z4060 u117 117)⟩,⟨Z705,(R u98 Z1949 98),Z3007,Z705⟩,⟨Z1039,(R u98 Z2160 98),(R u63 Z3245 63),Z1039⟩,⟨Z1397,(R u63 Z2388 63),Z3942,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1452,Z2511,Z3988⟩,⟨Z497,Z1764,Z2869,Z4110⟩,⟨Z793,Z2011,Z3112,Z793⟩,⟨(R Z1154 u151 151),Z2228,Z3632,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z232 65),Z1503,(R Z2642 u123 123),(R Z4022 u87 87)⟩,⟨Z565,(R u98 Z1828 98),(R Z2910 u128 128),(R Z4131 u109 109)⟩,⟨(R u82 Z906 82),Z2052,(R u127 (R u126 Z3154 126) 127),(R u82 Z906 82)⟩,⟨(R Z1231 u87 87),Z2262,(R Z3900 u87 87),(R Z1231 u87 87)⟩⟩,⟨⟨Z310,Z1547,(R Z2695 u114 114),(R Z4042 u91 91)⟩,⟨Z637,(R (R (R Z1903 u97 97) u109 109) u117 117),Z2963,Z4165⟩,⟨(R u82 Z1008 82),(R (R Z2111 u97 97) u109 109),(R u63 Z3233 63),(R u82 Z1008 82)⟩,⟨(R u82 Z1328 82),Z2330,(R Z3923 u91 91),(R u82 Z1328 82)⟩⟩,⟨⟨(R Z403 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2806,Z4067⟩,⟨(R Z720 u80 80),(R Z1979 u167 167),(R u63 Z3023 63),(R Z720 u80 80)⟩,⟨(R (R Z1075 u87 87) u117 117),Z2170,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1402,(R u63 Z2399 63),Z3946,Z1402⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
